import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136904298930329) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 2080612379) (lf 134156727894226) (lf 2080612379) (lf 2080612379)) (node (lf 16308920467) (lf 14362001438) (lf 16308920467) (lf 16308920467)) (node (lf 56630151012359) (lf 2031840) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 109961364504713) (lf 15101206689) (lf 109961364504713) (lf 109961364504713)) (node (lf 1315106069726691362) (lf 3350935) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 101167352037526) (lf 128654538260526) (lf 101167352037526) (lf 101167352037526)) (lf 58829174300683)) (node (node (lf 927820697673220230) (lf 127558852821190) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1400875) (lf 95667175669776) (lf 1400875) (lf 1400875)) (node (lf 32989308600346) (lf 128655343566906) (lf 32989308600346) (lf 32989308600346)) (lf 44535523155985)) (node (node (lf 47832447000599) (lf 129758144315562) (lf 47832447000599) (lf 47832447000599)) (node (lf 96768768688294) (lf 133051108442136) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115221553312) (lf 2031811) (lf 106115221553312) (lf 106115221553312)) (lf 48384350765126))) (node (node (node (lf 1204363) (lf 6174621722) (lf 1204363) (lf 1204363)) (node (lf 8117414157133615890572) (lf 2007157) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548473) (lf 2031646) (lf 1548473) (lf 1548473)) (node (lf 8486430125394151096454) (lf 133056342933606) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 13624270987) (lf 106994141370980030466244642) (lf 13624270987) (lf 13624270987)) (node (lf 56628540203047) (lf 3195205) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953526455) (lf 12886392886) (lf 12953526455) (lf 12953526455)) (lf 14027432139)) (node (node (lf 3025491222364862709779) (lf 1908841) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 58827831894059) (lf 15033565200) (lf 58827831894059) (lf 58827831894059)) (node (lf 103366643761306) (lf 14362869846) (lf 103366643761306) (lf 103366643761306)) (lf 1728595)) (node (node (lf 118207768879251) (lf 15906717900) (lf 118207768879251) (lf 118207768879251)) (node (lf 26941189333009) (lf 12886179868) (lf 26941189333009) (lf 26941189333009)) (node (lf 1630403) (lf 133054732320846) (lf 1630403) (lf 1630403)) (lf 14564384979))) (node (node (node (lf 2582715319200744800263) (lf 1843407) (lf 2582715319200744800263) (lf 2582715319200744800263)) (node (lf 106113677893777) (lf 136905641238745) (lf 106113677893777) (lf 106113677893777)) (node (lf 1098981675520901268) (lf 2031651) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14564270279) (lf 16644980850) (lf 14564270279) (lf 14564270279))) (node (node (lf 15944059559947) (lf 133056612294850) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005875364007) (lf 3309923) (lf 127005875364007) (lf 127005875364007)) (node (lf 136901614297241) (lf 128655075131446) (lf 136901614297241) (lf 136901614297241)) (lf 15906611405)) (node (node (lf 12013756563) (lf 16712016073) (lf 12013756563) (lf 12013756563)) (node (lf 128654538793098) (lf 85772107743256) (lf 128654538793098) (lf 128654538793098)) (node (lf 106115557187741) (lf 2031808) (lf 106115557187741) (lf 106115557187741)) (lf 63227757748243)) (node (node (lf 963870386017198226) (lf 15839396016) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1466419) (lf 126454307012636) (lf 1466419) (lf 1466419)) (node (lf 11953940565911115726914) (lf 126458199326806) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 48934106505241))) (node (node (node (lf 11208417415) (lf 15101305041) (lf 11208417415) (lf 11208417415)) (node (lf 123708011454609) (lf 136905573990584) (lf 123708011454609) (lf 123708011454609)) (node (lf 30790016876566) (lf 113261375242286) (lf 30790016876566) (lf 30790016876566)) (lf 1663051)) (node (node (lf 43433863553039) (lf 57181517660198) (lf 43433863553039) (lf 43433863553039)) (node (lf 126455515504774) (lf 3342697) (lf 126455515504774) (lf 126455515504774)) (node (lf 136902151184537) (lf 117660227125306) (lf 136902151184537) (lf 136902151184537)) (lf 44535523139655)) (node (node (lf 10537345173) (lf 59380809351210) (lf 10537345173) (lf 10537345173)) (node (lf 26391433527334) (lf 102264782405656) (lf 26391433527334) (lf 26391433527334)) (node (lf 106115288670369) (lf 1835203) (lf 106115288670369) (lf 106115288670369)) (lf 16443416787)) (node (node (lf 7969822190145161576596) (lf 63779392733234) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550856883) (lf 12214255646) (lf 12550856883) (lf 12550856883)) (node (lf 1745101) (lf 1835109) (lf 1745101) (lf 1745101)) (lf 136903762043033)))) (node (node (node (node (lf 1138823) (lf 136903761928345) (lf 1138823) (lf 1138823)) (node (lf 3959660571) (lf 134156727894194) (lf 3959660571) (lf 3959660571)) (node (lf 1515699) (lf 1835038) (lf 1515699) (lf 1515699)) (node (lf 56630687883271) (lf 16241279077) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 2730307288387953983499) (lf 1013430876934635680) (lf 2730307288387953983499) (lf 2730307288387953983499)) (node (lf 1368103) (lf 3178789) (lf 1368103) (lf 1368103)) (node (lf 100617260679318) (lf 133052584837166) (lf 100617260679318) (lf 100617260679318)) (lf 129206509478091)) (node (node (lf 927837190414786698) (lf 127558852821158) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 32438747504683) (lf 100065222246416) (lf 32438747504683) (lf 32438747504683)) (node (lf 32438948806682) (lf 16644522042) (lf 32438948806682) (lf 32438948806682)) (lf 15101206733)) (node (node (lf 30238650327059) (lf 129207784521898) (lf 30238650327059) (lf 30238650327059)) (node (lf 96768768688270) (lf 16644243480) (lf 96768768688270) (lf 96768768688270)) (node (lf 581699) (lf 117661569302606) (lf 581699) (lf 581699)) (lf 48384350765078))) (node (node (node (lf 1597579) (lf 5503533082) (lf 1597579) (lf 1597579)) (node (lf 17044242358287) (lf 136905641320661) (lf 17044242358287) (lf 17044242358287)) (node (lf 2007225) (lf 14362001443) (lf 2007225) (lf 2007225)) (node (lf 7047028807) (lf 16644882534) (lf 7047028807) (lf 7047028807))) (node (node (lf 11476885643) (lf 133606435250403) (lf 11476885643) (lf 11476885643)) (node (lf 56628003266567) (lf 3293509) (lf 56628003266567) (lf 56628003266567)) (node (lf 16711622839) (lf 117659958689846) (lf 16711622839) (lf 16711622839)) (lf 14832738507)) (node (node (lf 10403111059) (lf 1621353596925313064) (lf 10403111059) (lf 10403111059)) (node (lf 58827026554891) (lf 126453501706256) (lf 58827026554891) (lf 58827026554891)) (node (lf 1548349) (lf 1835200) (lf 1548349) (lf 1548349)) (lf 5839167571)) (node (node (lf 118209782161559) (lf 15906709681) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783057) (lf 113260167282716) (lf 106114751783057) (lf 106114751783057)) (node (lf 1663171) (lf 16644685902) (lf 1663171) (lf 1663171)) (lf 972895731106496662))) (node (node (node (lf 10134610055) (lf 1761487) (lf 10134610055) (lf 10134610055)) (node (lf 123708011454621) (lf 136905641107641) (lf 123708011454621) (lf 123708011454621)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (lf 14564335817)) (node (node (lf 24740957921293) (lf 827491) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005338427527) (lf 3342691) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953526425) (lf 16644489270) (lf 12953526425) (lf 12953526425)) (lf 15906480269)) (node (node (lf 14161240211) (lf 136355080093896) (lf 14161240211) (lf 14161240211)) (node (lf 128655344099466) (lf 10200793112) (lf 128655344099466) (lf 128655344099466)) (node (lf 12953559197) (lf 14362001475) (lf 12953559197) (lf 12953559197)) (lf 133605092925651)) (node (node (lf 963870386017198214) (lf 15570960560) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 32439284424723) (lf 133051376877596) (lf 32439284424723) (lf 32439284424723)) (node (lf 1646787) (lf 128657222615126) (lf 1646787) (lf 1646787)) (lf 136903762043093))) (node (node (node (lf 13356032135) (lf 15101304993) (lf 13356032135) (lf 13356032135)) (node (lf 1008894837687255184) (lf 136904768684216) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 30239925518358) (lf 117659421818926) (lf 30239925518358) (lf 30239925518358)) (lf 5302231115)) (node (node (lf 43433863667727) (lf 57181517430822) (lf 43433863667727) (lf 43433863667727)) (node (lf 126456052375686) (lf 3187075) (lf 126456052375686) (lf 126456052375686)) (node (lf 33539064487979) (lf 15033909306) (lf 33539064487979) (lf 33539064487979)) (lf 43985767284750)) (node (node (lf 1237015) (lf 130307900334251) (lf 1237015) (lf 1237015)) (node (lf 26391433527310) (lf 12886147096) (lf 26391433527310) (lf 26391433527310)) (node (lf 106115490054320) (lf 16241279043) (lf 106115490054320) (lf 106115490054320)) (lf 16443449557)) (node (node (lf 1269787) (lf 63228495937586) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 12482723870) (lf 12282388627) (lf 12282388627)) (node (lf 116561924391106) (lf 15436873830) (lf 116561924391106) (lf 116561924391106)) (lf 136904298930389)))) (node (node (node (node (lf 1204359) (lf 8265118743802991411352) (lf 1204359) (lf 1204359)) (node (lf 3959676955) (lf 134156727763122) (lf 3959676955) (lf 3959676955)) (node (lf 1548467) (lf 15435874334) (lf 1548467) (lf 1548467)) (node (lf 8486466157489772093634) (lf 2031717) (lf 8486466157489772093634) (lf 8486466157489772093634))) (node (node (lf 11476770955) (lf 1859683) (lf 11476770955) (lf 11476770955)) (node (lf 30239724216359) (lf 3326245) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515577) (lf 16644423726) (lf 1515577) (lf 1515577)) (lf 129206375243915)) (node (node (lf 927837190414786694) (lf 127558852591782) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 58827026571307) (lf 113259361976336) (lf 58827026571307) (lf 58827026571307)) (node (lf 103366643826858) (lf 1597632) (lf 103366643826858) (lf 103366643826858)) (lf 15101206729)) (node (node (lf 30238650327047) (lf 1941613) (lf 30238650327047) (lf 30238650327047)) (node (lf 96768768655502) (lf 10469228572) (lf 96768768655502) (lf 96768768655502)) (node (lf 680003) (lf 15034073166) (lf 680003) (lf 680003)) (lf 48384350666774))) (node (node (node (lf 106662426919046) (lf 761885) (lf 106662426919046) (lf 106662426919046)) (node (lf 106113677893785) (lf 16712114419) (lf 106113677893785) (lf 106113677893785)) (node (lf 2007229) (lf 1835043) (lf 2007229) (lf 2007229)) (node (lf 7047094345) (lf 133056611369066) (lf 7047094345) (lf 7047094345))) (node (node (lf 13624369291) (lf 128658297348290) (lf 13624369291) (lf 13624369291)) (node (lf 56628540137479) (lf 3318163) (lf 56628540137479) (lf 56628540137479)) (node (lf 106115288719513) (lf 15033876534) (lf 106115288719513) (lf 106115288719513)) (lf 15906480331)) (node (node (lf 12013723795) (lf 16712016103) (lf 12013723795) (lf 12013723795)) (node (lf 129205167055019) (lf 133050571571216) (lf 129205167055019) (lf 129205167055019)) (node (lf 4094124061) (lf 15436611686) (lf 4094124061) (lf 4094124061)) (lf 7718232147)) (node (node (lf 118209782145171) (lf 15839592656) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460911) (lf 117658213859356) (lf 12953460911) (lf 12953460911)) (node (lf 1728707) (lf 15034138710) (lf 1728707) (lf 1728707)) (lf 1777753))) (node (node (node (lf 11208351879) (lf 15034138830) (lf 11208351879) (lf 11208351879)) (node (lf 106113677861009) (lf 136905574121688) (lf 106113677861009) (lf 106113677861009)) (node (lf 31339772796967) (lf 12886327342) (lf 31339772796967) (lf 31339772796967)) (lf 15638077641)) (node (node (lf 25840603766799) (lf 860261) (lf 25840603766799) (lf 25840603766799)) (node (lf 100067236438150) (lf 3211625) (lf 100067236438150) (lf 100067236438150)) (node (lf 16711688377) (lf 12886425658) (lf 16711688377) (lf 16711688377)) (lf 8707854109071898132620)) (node (node (lf 14161436819) (lf 1925227) (lf 14161436819) (lf 14161436819)) (node (lf 4094042157) (lf 95667712540696) (lf 4094042157) (lf 4094042157)) (node (lf 106115557171361) (lf 14362894422) (lf 106115557171361) (lf 106115557171361)) (lf 963886882651390098)) (node (node (lf 1253401) (lf 1990771) (lf 1253401) (lf 1253401)) (node (lf 63225878470707) (lf 16644276252) (lf 63225878470707) (lf 63225878470707)) (node (lf 1679561) (lf 133055269191766) (lf 1679561) (lf 1679561)) (lf 136904298930391))) (node (node (node (lf 7305658333200028598407) (lf 15101272273) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 352291) (lf 3162371) (lf 352291) (lf 352291)) (node (lf 101167352135846) (lf 15033810990) (lf 101167352135846) (lf 101167352135846)) (lf 7181295691)) (node (node (lf 96216999387275) (lf 56631426072614) (lf 96216999387275) (lf 96216999387275)) (node (lf 7046766631) (lf 3219847) (lf 7046766631) (lf 7046766631)) (node (lf 32989308665898) (lf 12483076154) (lf 32989308665898) (lf 32989308665898)) (lf 43435675926542)) (node (node (lf 30238650343447) (lf 129758144512202) (lf 30238650343447) (lf 30238650343447)) (node (lf 26391433494542) (lf 117657945423896) (lf 26391433494542) (lf 26391433494542)) (node (lf 106115490054304) (lf 16241942642) (lf 106115490054304) (lf 106115490054304)) (lf 1761367)) (node (node (lf 17044376608787) (lf 134706483716307) (lf 17044376608787) (lf 17044376608787)) (node (lf 16308953267) (lf 1572894) (lf 16308953267) (lf 16308953267)) (node (lf 1630279) (lf 15705309290) (lf 1630279) (lf 1630279)) (lf 136903762026649)))) (node (node (node (node (lf 1597575) (lf 6174687258) (lf 1597575) (lf 1597575)) (node (lf 85772310036618) (lf 133605831098546) (lf 85772310036618) (lf 85772310036618)) (node (lf 2007219) (lf 16241279006) (lf 2007219) (lf 2007219)) (node (lf 7896134315035445444742) (lf 128658296356966) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 11476787339) (lf 63229100089443) (lf 11476787339) (lf 11476787339)) (node (lf 30239724199943) (lf 3178821) (lf 30239724199943) (lf 30239724199943)) (node (lf 31339772715033) (lf 102266795671606) (lf 31339772715033) (lf 31339772715033)) (lf 927853687049044106)) (node (node (lf 1187857) (lf 127008761233574) (lf 1187857) (lf 1187857)) (node (lf 32438747488267) (lf 117657408552976) (lf 32438747488267) (lf 32438747488267)) (node (lf 103366643826842) (lf 13825998926) (lf 103366643826842) (lf 103366643826842)) (lf 15101206673)) (node (node (lf 47832447049751) (lf 15906726093) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 811075) (lf 128656685744206) (lf 811075) (lf 811075)) (lf 47834259308566))) (node (node (node (lf 1105927) (lf 1843415) (lf 1105927) (lf 1105927)) (node (lf 123705863938201) (lf 16712114389) (lf 123705863938201) (lf 123705863938201)) (node (lf 2007189) (lf 16241279011) (lf 2007189) (lf 2007189)) (node (lf 7047159881) (lf 16644915306) (lf 7047159881) (lf 7047159881))) (node (node (lf 13624500363) (lf 133056343859394) (lf 13624500363) (lf 13624500363)) (node (lf 100617059360903) (lf 3162467) (lf 100617059360903) (lf 100617059360903)) (node (lf 136902151184567) (lf 126456051843126) (lf 136902151184567) (lf 136902151184567)) (lf 15906513101)) (node (node (lf 14161207443) (lf 15638257865) (lf 14161207443) (lf 14161207443)) (node (lf 102266259726474) (lf 16644177936) (lf 102266259726474) (lf 102266259726474)) (node (lf 12953559227) (lf 16241918066) (lf 12953559227) (lf 12953559227)) (lf 5839151123)) (node (node (lf 963853893275631750) (lf 15839592624) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953460881) (lf 15033663516) (lf 12953460881) (lf 12953460881)) (node (lf 1859779) (lf 14362124374) (lf 1859779) (lf 1859779)) (lf 48934106603545))) (node (node (node (lf 13355835527) (lf 15101305049) (lf 13355835527) (lf 13355835527)) (node (lf 123708011454617) (lf 136905574121656) (lf 123708011454617) (lf 123708011454617)) (node (lf 30790016974870) (lf 13087653934) (lf 30790016974870) (lf 30790016974870)) (lf 15638143177)) (node (node (lf 43432789811215) (lf 57181517660230) (lf 43432789811215) (lf 43432789811215)) (node (lf 126456052433063) (lf 3309929) (lf 126456052433063) (lf 126456052433063)) (node (lf 16711622809) (lf 12482797626) (lf 16711622809) (lf 16711622809)) (lf 1695823)) (node (node (lf 15944596496403) (lf 59380809351242) (lf 15944596496403) (lf 15944596496403)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (node (lf 106115557105825) (lf 1835075) (lf 106115557105825) (lf 106115557105825)) (lf 14564368595)) (node (node (lf 119307817394325) (lf 63779392733266) (lf 119307817394325) (lf 119307817394325)) (node (lf 63225610002451) (lf 11677319198) (lf 63225610002451) (lf 63225610002451)) (node (lf 1745097) (lf 16644751446) (lf 1745097) (lf 1745097)) (lf 136903762043081))) (node (node (node (lf 13745036271623) (lf 15101272225) (lf 13745036271623) (lf 13745036271623)) (node (lf 811043) (lf 3293443) (lf 811043) (lf 811043)) (node (lf 101167352135830) (lf 126455514972206) (lf 101167352135830) (lf 101167352135830)) (lf 5302214667)) (node (node (lf 113811198713999) (lf 128108608643239) (lf 113811198713999) (lf 113811198713999)) (node (lf 7046897705) (lf 9663922192) (lf 7046897705) (lf 7046897705)) (node (lf 32989308665882) (lf 126456320278586) (lf 32989308665882) (lf 32989308665882)) (lf 1712209)) (node (node (lf 47830836387863) (lf 129758144512170) (lf 47830836387863) (lf 47830836387863)) (node (lf 25841342136334) (lf 15033630744) (lf 25841342136334) (lf 25841342136334)) (node (lf 106115489988768) (lf 2031683) (lf 106115489988768) (lf 106115489988768)) (lf 48934106587207)) (node (node (lf 32437673631771) (lf 133605898215603) (lf 32437673631771) (lf 32437673631771)) (node (lf 16308986035) (lf 13825064990) (lf 16308986035) (lf 16308986035)) (node (lf 56630687948871) (lf 16242180210) (lf 56630687948871) (lf 56630687948871)) (lf 136904298930377)))))
set_option maxRecDepth 65536 in
private def p1640691 : Prog := (q (q (q (q (q (q (q (q (w 0x8f21c9c03501b5 0x2a406c43958152 0xe6606480da872f 0x23e046808f0695) (w 0xa6a1cdc24d04dd 0xd64006439d83f2 0xe860fc8298873f 0xa921d1c2a702e1)) (q (w 0xa62150c0a10542 0xac0a242a5851a 0x3b40ad43a5828e 0xea6115825e874f) (w 0xdc21d5c1cd040d 0x43414c43ad849a 0x4b404b815d0402 0xec60dd8318875f))) (q (q (w 0xece0b4816f048d 0x9c4137819504a5 0x53c07c8144832b 0x64c0cb8272876b) (w 0x53406481408327 0xede07a813e832f 0xee60818109028d 0xa8c14ec2bb0539)) (q (w 0x32c050c0a10002 0x3c408d40c5818a 0xa8e07881168197 0xeee1a180c90649) (w 0x45a1dec05d022d 0x94c136411781ea 0xf060ff817a877f 0xa6a0c8c19102f5)))) (q (q (q (w 0x36a1e1c2950216 0x89412b43c58072 0x48e05c812284af 0xf1e0b0810902bd) (w 0x5c4000829d054d 0xa9e07980a0853b 0x5020e2c1c502f5 0x42414c43c980fe)) (q (w 0xf3612682728797 0xa721e7c08d02b9 0xf0214ec1cf0396 0x70c0e243c183f6) (w 0x6740408208838b 0x41c086814487a3 0xa04083828687a7 0xf5e07e828287ab))) (q (q (w 0xa621ecc0ef02c1 0xf0418e43db8206 0xc94145828507b6 0xf7e0bf81e487bb) (w 0xf760bc831707b9 0xb9a1f0c151079d 0x25c0ae43e3841a 0xf9e0f6829a87cb)) (q (w 0x47408f80190171 0x79602f81e48173 0xf741f4c26702f5 0x4d414c43dd862e) (w 0x764192831507d7 0xc5c133817b03ae 0x13c08f43dd87ba 0xfbe067826287db))))) (q (q (q (q (w 0x61a1ebc28d07ad 0xfc612082430036 0xa121f9c24d0529 0x5c21fac28d01fa) (w 0x2f412542ab8556 0xefa05ec237047a 0x87c0ae43bf8386 0x4d41428299020a)) (q (w 0xfde18e8315051a 0x8da1fcc0370375 0xfdc19243fb82fe 0xff611583d487ef) (w 0x81a1ffc24d04d9 0x6408e44018102 0x4bc14c4403823e 0x8be0b7822e880b))) (q (q (w 0x6120eac16d03a9 0x5a40c3418582d2 0x69e0b581a6830f 0x92a0c4c1690311) (w 0x27c1144235846a 0x27604e80c4813f 0x2062c1650539 0xaa40b84001853e)) (q (w 0x8a615d82ae82e3 0x20b8c2bd02e1 0xab41554001855a 0x8cc0b3809e8497) (w 0x59e0b7822c813f 0x79a119c16f0019 0xb54189817f00c2 0x84409c812f0632)))) (q (q (q (w 0x72419283150532 0xc7c0e9831b03ae 0xc5c1fb817b03b2 0x92414a83be83a7) (w 0x8940f0823703da 0x74c0e483dd0506 0x6f214ec31f07ee 0x66410581e70116)) (q (w 0xf7414e827d04ba 0x75402a82f70392 0x5fc1fb81d302f2 0x83c18d82110632) (w 0x19c0f3408b863e 0x42c08f41998626 0x61c1418247016a 0x754002804f00aa))) (q (q (w 0x83c10881a702f2 0x8ac1d4825d005e 0x22e1ee83f70116 0xa040ea80550505) (w 0x34601580d08417 0x13e002804f0245 0x78a091c085027d 0x764143427d80c2)) (q (w 0x8b41ea41d98506 0x662116c08b062e 0x7240ea8055009e 0x5fc0e98179045a) (w 0x84418d831905ee 0x9b2027c31f041e 0xa2c1f9419984d2 0x75610683d083a7)))))) (q (q (q (q (q (w 0x572116c28d052d 0xa760a982878266 0x9b41f8826504ad 0x3041e94257849a) (w 0x51c0688144853f 0x74e0fd81d28553 0x13c18b817b064a 0x67412b83248557)) (q (w 0xc5c10782110632 0x70c027808b0642 0x734200408b8556 0x4940ae425785ee) (w 0x81e04182068557 0x9da143c14f050d 0xada13bc2250512 0xa3c14c424b8496))) (q (q (w 0xab61068400851f 0x2d2157c22b04b9 0x6e12182410036 0x2d60fb81f302f5) (w 0x7ce10181fd02f5 0xf0a0fbc13902c1 0x99c13641fd84a2 0x90e09c829a8407)) (q (w 0xa52101c1c50405 0xa341f942b7851a 0xade12882b68577 0x57215ec12f02b9) (w 0x7340f14313821a 0x472190c05f062f 0x4d414b43bf81e2 0xf760ac829a87a3)))) (q (q (q (w 0x95e049825705cd 0xb9e18c817f0761 0x22c16a83210645 0xc6c0f681ff0402) (w 0xc9418e82f7041e 0xb0401b82e685ab 0xc6411181bf038e 0x6fe126831f05ee)) (q (w 0x6fc04983e304ad 0x934128804f0646 0xc6c108831505aa 0xa6a027c31d041e) (w 0xc4c14c41bf826a 0x86c12bc135038f 0xc7418a81bf009e 0x56a027c32505aa))) (q (q (w 0x43414b41bf81ce 0xb0611282388437 0x98a16ac0c101b5 0x75c14042e78456) (w 0x80c1e042f783b6 0x3fc0a2420383f6 0x97c0d681a68627 0x54c0ae431584c6)) (q (w 0x52402881448633 0x65e041819680a3 0x37218fc19d0411 0x13400643218146) (w 0xc9605881208647 0x2821d8c0a90475 0xefa1f1c0c3018e 0x2a41bd43bf8146))))) (q (q (q (q (w 0xfde142837e87e3 0x2821f4c19307d1 0x98a018c0310066 0x82a019c25f035a) (w 0xec15f40a183d2 0xd416241ad8072 0xcb20d6c1ad05fe 0xbdc050426387e2)) (q (w 0xf6c14140a18502 0x6bc13440a18142 0xd2215fc26f04e6 0x512162c34d02fe) (w 0x9ca17bc1030212 0x66c06243db838a 0xbdc0ae40c5833e 0x6407242f7829e))) (q (q (w 0x474009c3230026 0xac0a340198242 0xae083810d07a6 0x34e072802701a5) (w 0x5ea13dc1cd04f5 0xa6a127c267049e 0x9c0704323825e 0x76c1f4402781ca)) (q (w 0xfa614d82bf052e 0x56a200c13907c9 0x1fc09f44078252 0x5bc1184409829a) (w 0xa76046829c8463 0x10e02180030089 0x116038800500e5 0x97412f802f034d)))) (q (q (q (w 0x1ce06980e080e3 0x9a2069c153080d 0x33a0bac25302ea 0x97c12e802f805e) (w 0xea401782ae834f 0x94e094815c805f 0xdb212fc24d052d 0x662134c37f062e)) (q (w 0x9c20ccc26d0366 0x8341d541b38442 0x12e0258146855f 0x53c1da80d1028d) (w 0xea6035811e81a3 0x21a1d5c20d05e9 0xb60288149005a 0xa6a028c0f901a1))) (q (q (w 0x7b418b40d1849a 0x5d60ba82be8293 0x6a036c06d023d 0xd406e42bf849a) (w 0x92e12582348817 0xb76033805d05b9 0xc9e19380c90661 0xb7416b805f0655)) (q (w 0xcc605480dc85af 0x103619980a90715 0xb22207c03b01b9 0x37401a841181de) (w 0x56c181841381ce 0x28c18e810d0696 0x10560858107023a 0x9e41bd8225057d))))))) (q (q (q (q (q (q (w 0xdfc20780f50152 0xe040ad828d01ce 0x42c08682890696 0x9e618e8415065a) (w 0xa2619d829f01b5 0xa7e1e782ad05dd 0xc7401d82790511 0x434085815b01ce)) (q (w 0x9341f3826884f3 0x2a41bd8381051a 0x9e41b282130826 0x42c0ad8415065a) (w 0xcea13cc31d021a 0x294060814507c6 0x18c03280dd01b6 0xde41ab803504f2))) (q (q (w 0xcb418e8107061a 0x3bc16480e7082a 0xc0c086810b02b6 0x45a032c34b00c7) (w 0xd8a13cc32b05ae 0x68c13042898422 0x48c18041a384ce 0x24c076815e863b)) (q (w 0xf340e981c4879f 0x5600a80ba87c7 0x3b407180e107c6 0xdb40a080c106ee) (w 0xdb205dc08506aa 0x52c0a682ed079e 0xd2419c83010176 0x87c08683ca8177)))) (q (q (q (w 0xe9a1e5c3a702c2 0xbb414e8279024a 0xc0418e814b029a 0xce41ba832b01ea) (w 0xc76084816084f3 0x2ee1a480bb04f1 0xfaa13cc0ed078d 0x40c1d343cf851a)) (q (w 0x9441ed43e3820a 0xf9609983e487cf 0xf6a1f5c22b057d 0xdc41aa83ad03a6) (w 0x8f40c5823486ab 0x6c40bd418b8472 0xbc135801a8363 0x3d409e42358456))) (q (q (w 0x53403f83b68473 0x104e101829a87b7 0x37c07380a906a9 0xa2220ac32b01b6) (w 0xc0420a82898076 0xae404f818a882b 0x3a41aa82a10566 0xc2c1b780dd01ce)) (q (w 0x294153418b84ea 0x29606180c7014e 0xb1c15cc099078d 0x29406e80e70316) (w 0xcac185836f06a6 0x48e09180c90186 0xd520c5c40105ad 0x46c0548371046a))))) (q (q (q (q (w 0x48c0a5813b0316 0x3241b983010656 0xd241b68377082a 0xa2405d831b0672) (w 0x2ec1b683010636 0x62c15581168177 0x53417680930656 0x3d4042813f0296)) (q (w 0xc04195837706ea 0xd2419c836d0176 0x48e09a815c8177 0xeda09dc2d70601) (w 0x9c009418b8296 0x4e0588325023a 0x47200cc0270031 0x9ba11ac1050212))) (q (q (w 0x3b405c426f87d2 0x62144c12f049a 0x79a003c007015e 0xca00cc16302ca) (w 0x5fc1ca40af8456 0x5960f9829882c7 0xab40e680ff06fd 0x44207fc30305de)) (q (w 0xe9c031829900ee 0x23407f8381029e 0x18e1a581330696 0x77416b806105a5) (w 0x3fe16a814480ef 0x1a4029818903d5 0xec2002c087000a 0x5a4120405382fe)))) (q (q (q (w 0xeec1c7406982de 0x16602c8078810f 0x1e609e83bf01bd 0xfba088c0f504f5) (w 0x2e0b7800b02d6 0xa0a065c0cb0289 0xbd20b4c105021a 0x5ae1a1838f032e)) (q (w 0xe620c4c1f70701 0x39c07782c90072 0x8a0c4c33b0312 0x29c01882a70342) (w 0x37c06a80f301d2 0x1fc0a0814301b6 0xbbc1648303035a 0xc341bc808d012a))) (q (q (w 0x624064836506ae 0xd94027834b0676 0xd2a011c32d06fa 0xc0a011c023050e) (w 0x8c04682ef03aa 0x8e1a5836506fa 0x1e2018c09507b1 0x6fc1cc40798192)) (q (w 0xe403cc0790296 0xe609680310592 0x13c01c80510675 0x8c1b2837d0696) (w 0x4fc05280dc8047 0xa74177807f0282 0xd5c196833b0606 0xc40d68379061a)))))) (q (q (q (q (q (w 0x39c0ae814b009e 0x8f201cc34b02c2 0x27c115837b0302 0xa9c15082b302d2) (w 0x37407380e902b6 0x31c06180a506fe 0x5340a0813f076e 0xd5c186837904aa)) (q (w 0xb24177833b065a 0xbbc181807f06ca 0x23404a81ad0676 0xd2c02780230072) (w 0x51a011c34b0266 0xac1268251000a 0xe740fc814f020e 0xe041f082150742))) (q (q (w 0xd2c099834b0046 0x4141d48214800b 0x8e1a58005025a 0x48405181ad01b9) (w 0x254027821500d6 0x8c0ad80e702ba 0x161a58005025a 0xa74177814d0281)) (q (w 0xcec18180c9010a 0x8e1a5804f06fa 0x3040d181650701 0x4cc08680850282) (w 0x2c0a5833b0606 0x2e002834b0046 0xdfc06e83eb07e1 0xb2407381cd006a)))) (q (q (q (w 0x4e4018815b053e 0xc0c1a5804f0702 0x84c05d800b065a 0xa1a005c023000a) (w 0x84c005836d00c6 0xdfa005c34b000a 0xab40e481cd07ea 0xe04181829d05de)) (q (w 0x14109800b06da 0x8ac05c40058696 0xc8a005c3d701fa 0x41405c4023849a) (w 0xc608980768057 0xf9a01cc04d0095 0xa02025c17302ee 0xa2414b404d82da))) (q (q (w 0x1460978105021a 0x4a00cc01906a5 0x652031c0b10766 0x9e4027407782ea) (w 0x2c60948318814b 0x782061c0e70641 0xfb2063c347058a 0xb141a3405580aa)) (q (w 0xc6018813a81ab 0xa9206dc1530245 0xab417f40e982b2 0x2a416140f385d6) (w 0x56420941138596 0x93412082730462 0x7941ef817d0712 0x17c108836906ba))))) (q (q (q (q (w 0xd3c183809705c2 0x4b60ef82ac8243 0x9340fe81870489 0x2f400883890146) (w 0x31404f800f003e 0xdc187838303aa 0x17c0f381dd06d2 0x5c41d182b50452)) (q (w 0x4b40de81bb0382 0xe0c0f681f103de 0x264166803706b6 0x25c170821106d2) (w 0x3e090834f060e 0x3c008c20f06e9 0x8040f282e0801f 0xda40bf825703da))) (q (q (w 0xc1c1a782110022 0xa6c101838c8023 0xe241268135063e 0xc1c10680810022) (w 0xd3c108836906ba 0x24c06d400f801e 0x3e1a7800f05e6 0x7ec008c135051d)) (q (w 0xd3c007835d038a 0x7e0b7804c801f 0x99c0b3810304bd 0x35411b834c806f) (w 0x982026c22503ea 0x8cc0d281b5004a 0x2dc0218045003a 0x3b401080fd0202)))) (q (q (q (w 0x8440c2804d01de 0xffc13681670492 0x7141e0803704e2 0x7fc0fa82850502) (w 0xbe200ec01f0402 0xeb2010c2d70062 0x840f1832b0662 0x3b4144808b035a)) (q (w 0x7fc0fa81ed01de 0xd22012c0e70402 0x99c1388025018e 0x7b40b382030422) (w 0x961e081c503ea 0xd2416d827d0651 0x93412f83d10256 0x7d40f6827f004a))) (q (q (w 0x740e4801f0402 0x13a00ec1f50416 0x5bc0e2402581da 0x76146801c8063) (w 0xc401bc28d0415 0x7a018c223041e 0x9441ee401f851a 0x3a413840438096)) (q (w 0x7c021817b04ce 0x59a00fc0310442 0x7c10780370576 0x7240f3401f803a) (w 0x40c09b82850042 0x8941fd40318256 0x82c1a68249006f 0xd2414683f3052a)))))))) (q (q (q (q (q (q (q (w 0x84400f8347041e 0x4c416d401d803a 0x7e033805f0652 0xa040e482fd03ce) (w 0xd1c1a6817f006e 0x9240e980110692 0x83c1458299052a 0x3c00e81fb0422)) (q (w 0xa340188298803b 0xd241a3834d02fe 0x9b414581b08063 0x9340184037852a) (w 0x86410b82b7006e 0x74007820f0422 0x3c1e78031868a 0x2e2007c01d042e))) (q (q (w 0x4bc0118405020e 0x8e10f8298803b 0x540714037821a 0x4d41e5401581c2) (w 0xd8c0e680f28087 0x12e0e681e6808b 0xdc1d3404d82fe 0x7341068206806f)) (q (w 0x72045c2e505f6 0x87c00ec12f006e 0xfcc13b8240806f 0xc5c0f381ed02fa) (w 0x77412680370042 0x2de00781cd012e 0x1140bf82ad05e1 0x79c10881cd03ba)))) (q (q (q (w 0x3c04581cd016e 0xab416840b78126 0x22c0e680b700be 0x22e00780970126) (w 0x22c107801d0175 0x7d401b80ba803b 0x3fa00ec08b003a 0x39c108804f035a)) (q (w 0xde04c801d02b6 0x53c01b81070045 0x10a00ec135003a 0x1b200ec01d01da) (w 0x24037402381f6 0x6bc13040038006 0x7240e683f68013 0x5f412082c4806f))) (q (q (w 0x9340e680c68087 0x83c1a483510062 0x1b61a581ed0422 0x3541a4804b0061) (w 0x83c1088351049a 0x23c02c404b8696 0x16c02f801f05b6 0x83c1a482fd0096)) (q (w 0x12e1a5835100da 0x73402582ad05d1 0xd2417e83510062 0xc2025c34b041e) (w 0x83c1a48351055e 0x10c0f340598696 0xd241a78231039a 0xd2c1088347041e))))) (q (q (q (q (w 0x16417440438096 0x43c0cc808880b3 0x85c10e8203021a 0x16e14d8297043e) (w 0x7c02182030785 0xd44018827500b6 0xd2417e834500b2 0x7e025834b041e)) (q (w 0xd141a883b900b5 0x21419a807b0096 0xbf400f808105d2 0x934034401f8696) (w 0x10e0bf83f88063 0x12e08681050509 0x1ba02cc0930161 0x83c1d783f500aa))) (q (q (w 0x15607e811f0806 0x8b202dc1090435 0x141024069826a 0x1be1e9825e80db) (w 0x7403dc14f0245 0x7c1bb836d0113 0xb04050408b8176 0xac404f8236811f)) (q (w 0x67c0628001031a 0x8ea000c1cf033a 0x53c1f2409f8156 0x2ae00783908143) (w 0x22058c10302b5 0xe41cf40098352 0x3e4201811f074a 0x34a01cc129029e)))) (q (q (q (w 0x854035809b01da 0xbbc01b82ac80d7 0xf8c1d38153021a 0x4a4035821306da) (w 0x7b420240378606 0xdb40bf838103ca 0xfc00683650046 0x50406080e3007a)) (q (w 0x52c086837b00fe 0x56c00982ef05be 0x3ac0488095000e 0xe419d8303006e) (w 0x47a003c3590252 0x4a413c800707c6 0x7b407e8268800f 0xe0412f84050172))) (q (q (w 0xc0c032836d00be 0x84c094800505be 0xec03c400d800e 0xcec181837d06ca) (w 0x4a40038039009e 0x8bc0d3400d801a 0x69c13584068027 0x97c14b822f0056)) (q (w 0x1941c081290016 0x1e0068039000e 0x102407881290239 0xc24049834305ea) (w 0x8d40ae400b8702 0x1541b5400d8252 0x4a402c804506d2 0x8e0038211041e)))))) (q (q (q (q (q (w 0x200ec01d003d 0x53c00f40018372 0xde126826e8057 0xe617a81d5071d) (w 0x7240e6804b0155 0x17c0bf81e7080e 0x8c171838b06ee 0x1c1078309012e)) (q (w 0x4a4031403d81da 0x21a01ec0ed007a 0xc06f80cf062a 0x8d408f80a3047e) (w 0x4a4203802b020a 0x83c04b81b704e6 0x13c01d80070442 0xe1848023007a))) (q (q (w 0x30405183b50015 0x8c1678393081e 0x13c00383090132 0x2005c0e7007a) (w 0x79c0de81cd013e 0xddc02f804302fe 0xe1417182cf0716 0xc124835f0622)) (q (w 0x26404b800b04e6 0xec0038221041e 0xc24011803d009e 0xc22001c2790003) (w 0x8c001804f0076 0x2e04182f48007 0x4240b080c30019 0x94c00080a50006)))) (q (q (q (w 0x1440b040018002 0xe000812f057a 0x1c001801d0001 0xe01880368003) (w 0xe02003c05d0231 0xf3c00f400d841e 0xa3414281e90047 0x98c0274037801a)) (q (w 0x7c08d83e3049a 0xe8414b82df00ba 0x3c407e8103065a 0xc0c006828d006e) (w 0x6ac038400d841e 0x90a01bc22304ba 0x83c045403d83e6 0x60c056823c807f))) (q (q (w 0xe6c0d783cc8087 0xd04113833e808b 0x1560a7831280a3 0x166177800f05e9) (w 0x57404983db05e9 0xf9417183bd024a 0x3d404283b70296 0x2a401a80de80bf)) (q (w 0x196055837e80c7 0x1ae05f818f0495 0x32a03cc3b700c9 0x20e05480df0182) (w 0x80400f8139038d 0x132042c37d003a 0x84404583670042 0xdf400f8001041e))))) (q (q (q (q (w 0x8c404282bf070e 0x406b800f04ea 0x35c043837d003e 0x134044838e809b) (w 0xcea026c37d003e 0x7a042c04d0192 0xa8c0a2408785ee 0x21e06080868113)) (q (w 0x7a048c135003d 0x1ec00f4095838e 0x3dc021809c80f7 0x18408c811b024e) (w 0x2a40648337067a 0x4e410080948087 0x3c00f804305b2 0xfc064833f0686))) (q (q (w 0x9d411882bf00a2 0x21c1938343001e 0x32406b801f0002 0x1ec1c04043809a) (w 0xd0a021c043010a 0x1340648085003a 0xac0a240518086 0x14406083bd01e2)) (q (w 0x144060805480f7 0x74401f4055803e 0x27402b807d0092 0x39c06e80a7022a) (w 0x154032802b02b6 0x41c0809305ea 0x1440928043006a 0x1ec093804d003e)))) (q (q (q (w 0x2a4037837a807f 0x5440ad80e701ba 0x49401f801d0136 0x14402180c100f6) (w 0x1d401a8047003e 0xd7c00e8356806b 0x741bc403f8086 0x10c01f8035070a)) (q (w 0x1600282de806b 0xfe021801d01ae 0x7c1c0809705c5 0xd60218035007e) (w 0x7c0a7841102b5 0x22201fc051006a 0x7c01f812502aa 0xfe02180c100a2))) (q (q (w 0xfc04c801d059d 0xd6021801f006a 0x7c000801d0665 0xfe00f8001065a) (w 0x22c02e820f0009 0x10c01f803500ce 0x1600f800101ae 0x14021801d0611)) (q (w 0xd40028302806b 0x7c000832c800b 0x97c1bd8397006b 0x39c1c08135020e) (w 0xb3a01fc005003e 0x7418480438726 0xfc081815d008f 0x39c002801f01de))))))) (q (q (q (q (q (q (w 0xfc058801e807f 0x7c0008332807f 0xfe082803e8093 0x93415f80690461) (w 0x1c16f404d8002 0xc0c0ad81250272 0x7c1c080350152 0x1c0738396800f)) (q (w 0x7a003c035000a 0xf24177404d809a 0x7c0a781530676 0x1341bd80070296) (w 0x35c00283810606 0xb3c0318308800f 0x7a026c01d0092 0x14003804d063a))) (q (q (w 0xcfc11c832e809b 0x3c13a8231057e 0x52c002801f0002 0x35c003804d0056) (w 0xd0c0058140809b 0x7c015804d02a6 0x7a026c14b000a 0x136003804d0572)) (q (w 0x24c00e82a902d5 0xfc06b801f02be 0xc1201fc04d000e 0x1401f80e70726) (w 0x3c13a8231057e 0x35c00f8001000e 0x9d411882bf0226 0x35c0008007001e)))) (q (q (q (w 0x13600f803f01de 0x134054839305f1 0xfc07780e70226 0x9d411882bf000a) (w 0x7c0008007001e 0xfc07380d901ae 0x39c1e2404d800a 0xfc07782cf000a)) (q (w 0xdaa002c04d003e 0x134002803f8422 0x9ac0094005800e 0x5740a7805b049a) (w 0x1406b8135078e 0x1e0078275003e 0x4441a14013803a 0x9840328225005a))) (q (q (w 0x11c06080af0066 0x99c13880e702ae 0x24c04c8049000a 0x4107808b0442) (w 0x5a4058402d803e 0x1c4127826b03b2 0x7c000822b0036 0xbd200dc00501ae)) (q (w 0x6a019c1cd055a 0xb61088361005a 0x10341ef806b0231 0xab410481cb0336) (w 0xe1417a83ab0102 0xe2c024801f0002 0x194016838b00a6 0x22c04980190066))))) (q (q (q (q (w 0x7c000820f0042 0xc24108836b0092 0x8941ea40198026 0x5fc0f381c902c6) (w 0x99c01b402d8092 0x8440f6801b0386 0xff2019c0050456 0x83c04581e30392)) (q (w 0xcc002801f0002 0x22c016838b06c2 0x7c000820f0042 0x4c00c821106d6) (w 0x39c07780428043 0x7c06083c7003e 0xbdc02f8342805b 0x641848049005a))) (q (q (w 0x7c009802100ca 0x66050801e8027 0x52c005802f00f1 0x12406b83e5053a) (w 0x7c00280190686 0x2c0c540218026 0x641a183e5053a 0x6c0328049003e)) (q (w 0xd8401082670422 0x192005c013000a 0x7240e6822507aa 0x5fc03381e702c6) (w 0x1241c5836b0612 0x2c10782110116 0x25c003801f0002 0x5ea003c01f0026)))) (q (q (q (w 0x912005c01103fa 0xdec01880d10322 0x1c01a80a30152 0x4e20583028023) (w 0xd640054019800e 0x62005c01f000e 0x39c07782c90022 0xa4c0ed829104de)) (q (w 0x1c00f83590016 0xdec05480128017 0x3041c983028023 0x9b400380050012) (w 0x39c002800b04ce 0x4340ad80ef0592 0x2600f80070122 0xd4004824d0021))) (q (q (w 0x56c07782c901ce 0x7c0038091021a 0x2404882968013 0xdec054808e8017) (w 0xd4004809104be 0x460058249000e 0x46008814900c9 0xd94015803b0105)) (q (w 0x35c10981a70606 0x8bc0038035000a 0x24412f837b04ea 0x141338009000e) (w 0x140068064800b 0x4008808b016a 0x16003801f06b2 0x2c128817900d9)))))) (q (q (q (q (q (w 0xc0a005c00701ae 0x2c1d082df00ba 0x1c0048091006a 0x18416f400b800a) (w 0x2c05a81f30116 0xd6401a8001000a 0x24414c8007003e 0x1600383810012)) (q (w 0x92003c20f05b9 0x292004c01f000a 0xe02005c01f000a 0x3d402c4011807e) (w 0x24c0a0813d00fe 0x2c0248381003e 0x19417380388027 0x10408d802901ea))) (q (q (w 0x38407180b30146 0xd0c00980c1002a 0x3b4000814b029e 0x2640498005009e) (w 0x1241c08007003e 0x4e00881b70016 0x45c12d828300c9 0x42c1f1834300e6)) (q (w 0x49408c80a301c2 0xe040038013074e 0x1402780ed0092 0x8941234019803e) (w 0x33403b838f04b2 0x30402080170032 0x28c07080e5004e 0x4c1d381250232)))) (q (q (q (w 0x1402780ed04ca 0xe04003801f0132 0x440db800b0092 0x1402780ed0366) (w 0x1e0058381003e 0xe040038097078d 0x14027801f01da 0x4d40b040078612)) (q (w 0x2c00e83028023 0x400a4013800e 0x7c002804f01da 0x46409280028003) (w 0x11401e82df00ba 0x4c0038001049a 0x13c07680e10146 0xd6401a801f000a))) (q (q (w 0x400e80108003 0x7c002804f01da 0x8c0034001800e 0x406082388007) (w 0x1c005801d006a 0x44015833a8023 0x56c0a5800300ca 0x13c00f80ed0122)) (q (w 0x1c005801d000a 0x244025815a8007 0x64c007820503ae 0x1c13a8003003e) (w 0xac1e4833a8007 0x2340ad82ef0296 0x3c00183030122 0x406080070016))))) (q (w 0x34004801f04ea 0xac11c833a8007 0x24401a815b0296 0x1c00f800b003a) (w 0xc03280010182 0x7c002804f01da 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640691 : (runProg 5 (evenMask 217) (s1640691,get4 s1640691 0) p1640691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h45 h62 h64 h79 h90 h95 h109 h119 h120 h123 h125 h126 h128 h143
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u55 := (R u64 (R u63 Z3234 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u31 := (R u64 (R u63 Z3236 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u137 := (R Z3403 u207 207)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2268,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u45 Z622 45),(R (R Z2959 u123 123) u125 125),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u90 Z1271 90),(R Z3970 u79 79),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z1765,(R (R Z4139 u48 48) u60 60),Z1765,Z1765⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u111 Z2470 111),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z3328,(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R Z1392 u95 95) u123 123),Z4029,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z1868⟩,⟨⟨(R Z348 u79 79),(R (R Z2641 u119 119) u123 123),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1023,Z3900,Z1023,Z1023⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z4060,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩,Z2015⟩,⟨⟨Z522,(R (R Z2750 u119 119) u125 125),Z522,Z522⟩,⟨(R (R Z1177 u95 95) u119 119),Z3937,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z4100 u60 60),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R (R (R Z2191 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z723,Z2965,Z723,Z723⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z3979 u60 60) u79 79),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1795,Z4155,Z1795,Z1795⟩⟩,⟨⟨(R u65 Z233 65),Z2513,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z935,Z3633,Z935,Z935⟩,⟨(R u90 Z1421 90),(R Z4035 u32 32),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u98 Z1932 98)⟩,⟨⟨(R Z429 u137 137),Z2647,(R Z429 u137 137),(R Z429 u137 137)⟩,⟨Z1038,(R Z3909 u48 48),Z1038,Z1038⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4068 u32 32),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2064⟩,⟨⟨Z542,(R (R (R Z2804 u86 86) u114 114) u126 126),Z542,Z542⟩,⟨Z1188,(R Z3946 u32 32),Z1188,Z1188⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4111,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u111 Z2197 111)⟩⟩,⟨⟨⟨(R Z113 u131 131),(R u127 (R u111 Z2416 111) 127),(R Z113 u131 131),(R Z113 u131 131)⟩,⟨Z817,Z3111,Z817,Z817⟩,⟨(R u90 Z1337 90),(R Z4013 u60 60),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u98 Z1827 98),(R Z4165 u60 60),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z249,(R (R Z2539 u81 81) u114 114),Z249,Z249⟩,⟨Z961,Z3773,Z961,Z961⟩,⟨Z1430,Z4045,Z1430,Z1430⟩,(R u98 Z1948 98)⟩,⟨⟨(R u65 Z449 65),(R u120 Z2690 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z3918,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1529,(R (R Z4077 u32 32) u60 60),Z1529,Z1529⟩,Z2080⟩,⟨⟨(R Z561 u79 79),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1235,Z3955,Z1235,Z1235⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4118,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,Z2232⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u111 Z2463 111),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z823,(R (R Z3120 u123 123) u128 128),Z823,Z823⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z4022,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,Z1852⟩,⟨⟨Z310,(R (R (R Z2616 u55 55) u59 59) u179 179),Z310,Z310⟩,⟨(R (R Z966 u81 81) u84 84),Z3800,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1439,Z4054,Z1439,Z1439⟩,Z1959⟩,⟨⟨(R u90 Z497 90),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z3924,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1649,(R Z4086 u48 48),Z1649,Z1649⟩,(R u98 Z2151 98)⟩,⟨⟨Z614,(R (R (R Z2934 u59 59) u61 61) u185 185),Z614,Z614⟩,⟨(R u90 Z1262 90),(R Z3964 u79 79),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u98 Z1739 98),(R Z4133 u48 48),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2269,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 Z628 45),(R (R Z2960 u123 123) u125 125),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z3972 u48 48) u79 79),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1766,Z4147,Z1766,Z1766⟩⟩,⟨⟨(R Z218 u133 133),(R Z2487 u128 128),(R Z218 u133 133),(R Z218 u133 133)⟩,⟨Z917,Z3488,Z917,Z917⟩,⟨(R (R Z1393 u95 95) u123 123),Z4031,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z1881⟩,⟨⟨(R Z350 u79 79),(R (R Z2642 u119 119) u123 123),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨Z1025,Z3901,Z1025,Z1025⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z4063 u60 60),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,(R u120 Z2051 120)⟩,⟨⟨Z524,(R (R Z2752 u119 119) u125 125),Z524,Z524⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3938 u60 60),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z4103,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,(R (R (R Z2193 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z735,Z2994,Z735,Z735⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3995,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u34 Z1802 34),(R Z4156 u60 60),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u65 Z237 65),Z2525,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z936,Z3639,Z936,Z936⟩,⟨(R u90 Z1424 90),Z4039,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u98 Z1936 98)⟩,⟨⟨(R u65 Z443 65),(R (R Z2673 u56 56) u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1039,Z3912,Z1039,Z1039⟩,⟨Z1500,(R (R Z4070 u32 32) u48 48),Z1500,Z1500⟩,(R u45 Z2065 45)⟩,⟨⟨Z548,(R u120 Z2898 120),Z548,Z548⟩,⟨Z1216,Z3949,Z1216,Z1216⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z4112 u60 60),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R Z2220 u123 123)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 (R u111 Z2425 111) 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z819,Z3113,Z819,Z819⟩,⟨Z1341,Z4017,Z1341,Z1341⟩,(R u98 Z1836 98)⟩,⟨⟨Z261,(R u34 (R u18 Z2551 18) 34),Z261,Z261⟩,⟨Z962,Z3774,Z962,Z962⟩,⟨(R u90 Z1432 90),(R Z4048 u60 60),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u98 Z1950 98)⟩,⟨⟨(R u65 Z450 65),(R (R Z2697 u84 84) u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z3919 u79 79),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u90 Z1538 90),Z4081,(R u90 Z1538 90),(R u90 Z1538 90)⟩,Z2093⟩,⟨⟨(R Z563 u79 79),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1247,Z3958,Z1247,Z1247⟩,⟨(R u98 Z1730 98),Z4119,(R u98 Z1730 98),(R u98 Z1730 98)⟩,Z2252⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u111 Z2465 111),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z825 u79 79),(R (R Z3122 u123 123) u128 128),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z4023,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩,(R u45 Z1854 45)⟩,⟨⟨Z320,(R (R (R Z2619 u55 55) u59 59) u179 179),Z320,Z320⟩,⟨(R (R Z967 u81 81) u84 84),Z3866,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1452,(R Z4056 u48 48),Z1452,Z1452⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨Z512,Z2733,Z512,Z512⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z3925 u32 32),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4097,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u98 Z2157 98)⟩,⟨⟨Z618,(R (R (R Z2938 u59 59) u61 61) u185 185),Z618,Z618⟩,⟨(R u90 Z1264 90),(R Z3965 u79 79),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z4135 u48 48),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩,Z2261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2271,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 Z634 45),(R (R Z2961 u123 123) u125 125),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z3975 u79 79),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z1793,(R Z4149 u60 60),Z1793,Z1793⟩⟩,⟨⟨(R u65 Z226 65),Z2488,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z922,Z3496,Z922,Z922⟩,⟨Z1394,(R Z4032 u60 60),Z1394,Z1394⟩,Z1888⟩,⟨⟨(R Z351 u79 79),(R (R Z2645 u119 119) u123 123),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z1027,Z3906,Z1027,Z1027⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4066 u32 32),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u120 Z2054 120)⟩,⟨⟨Z529,Z2753,Z529,Z529⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3940 u79 79),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z4105 u48 48),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u62 (R u45 Z2339 45) 62),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z815,(R u90 Z2995 90),Z815,Z815⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z3999 u48 48),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u34 Z1811 34),Z4159,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2537 u81 81) u114 114),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z937,Z3756,Z937,Z937⟩,⟨Z1426,(R Z4041 u48 48),Z1426,Z1426⟩,(R u98 Z1937 98)⟩,⟨⟨(R u65 Z446 65),(R u120 Z2678 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1064,Z3915,Z1064,Z1064⟩,⟨(R u62 Z1510 62),(R Z4073 u32 32),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u45 Z2076 45)⟩,⟨⟨Z554,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z554,Z554⟩,⟨(R u120 Z1217 120),Z3950,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z4115 u48 48),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2223⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u111 (R (R Z2430 u79 79) u109 109) 111),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z820,(R (R Z3118 u123 123) u128 128),Z820,Z820⟩,⟨Z1343,(R Z4019 u32 32),Z1343,Z1343⟩,(R u98 Z1837 98)⟩,⟨⟨Z308,(R u34 (R u18 Z2557 18) 34),Z308,Z308⟩,⟨(R (R Z964 u81 81) u84 84),Z3794,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 Z1433 90),(R Z4050 u32 32),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z1955⟩,⟨⟨(R u65 Z452 65),Z2700,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u18 Z1087 18),Z3922,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1644,Z4082,Z1644,Z1644⟩,(R Z2112 u109 109)⟩,⟨⟨Z565,Z2912,Z565,Z565⟩,⟨Z1248,(R Z3959 u60 60),Z1248,Z1248⟩,⟨(R u98 Z1735 98),Z4121,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2255⟩⟩,⟨⟨⟨Z139,(R u111 Z2466 111),Z139,Z139⟩,⟨(R u18 (R u1 Z836 1) 18),Z3317,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z4025 u48 48),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u45 Z1866 45)⟩,⟨⟨Z329,(R (R (R Z2620 u55 55) u59 59) u179 179),Z329,Z329⟩,⟨(R u18 Z974 18),Z3868,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z4057,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩,(R (R (R Z1984 u47 47) u55 55) u167 167)⟩,⟨⟨Z518,(R (R Z2747 u119 119) u125 125),Z518,Z518⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z3929,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4098,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2170⟩,⟨⟨Z619,Z2946,Z619,Z619⟩,⟨(R u90 Z1265 90),(R (R Z3966 u32 32) u79 79),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z1746,(R Z4136 u48 48),Z1746,Z1746⟩,Z2265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z2964 u123 123) u125 125),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z3978 u79 79),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1794,Z4153,Z1794,Z1794⟩⟩,⟨⟨(R u65 Z232 65),Z2499,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z934,Z3632,Z934,Z934⟩,⟨Z1402,Z4034,Z1402,Z1402⟩,(R Z1900 u109 109)⟩,⟨⟨Z353,(R (R Z2646 u119 119) u123 123),Z353,Z353⟩,⟨Z1037,Z3907,Z1037,Z1037⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4067 u32 32),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u120 Z2057 120)⟩,⟨⟨Z531,(R u120 Z2782 120),Z531,Z531⟩,⟨Z1182,Z3943,Z1182,Z1182⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4109,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,(R (R (R Z2196 u47 47) u59 59) u171 171)⟩⟩,⟨⟨⟨Z88,(R u127 (R u111 Z2414 111) 127),Z88,Z88⟩,⟨Z816,(R u90 Z3007 90),Z816,Z816⟩,⟨(R u90 (R u82 Z1334 82) 90),Z4011,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u34 Z1813 34),(R Z4160 u60 60),(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2538 u81 81) u114 114),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z960,Z3765,Z960,Z960⟩,⟨Z1427,Z4044,Z1427,Z1427⟩,(R u98 Z1943 98)⟩,⟨⟨(R u65 Z447 65),(R u120 Z2679 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z3916 u60 60),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u90 Z1527 90),(R Z4076 u32 32),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u45 Z2077 45)⟩,⟨⟨(R Z560 u79 79),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u120 Z1228 120),(R Z3952 u48 48),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z4116,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2227⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u111 Z2462 111),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z822,(R (R Z3119 u123 123) u128 128),Z822,Z822⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z4021,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,(R u98 Z1839 98)⟩,⟨⟨Z309,(R (R (R Z2615 u55 55) u59 59) u179 179),Z309,Z309⟩,⟨(R (R Z965 u81 81) u84 84),Z3799,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u90 Z1436 90),Z4051,(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z1958⟩,⟨⟨Z460,(R (R (R Z2721 u55 55) u61 61) u181 181),Z460,Z460⟩,⟨Z1129,Z3923,Z1129,Z1129⟩,⟨Z1646,(R Z4085 u48 48),Z1646,Z1646⟩,(R u98 Z2145 98)⟩,⟨⟨Z604,(R (R (R Z2933 u59 59) u61 61) u185 185),Z604,Z604⟩,⟨Z1251,(R Z3963 u79 79),Z1251,Z1251⟩,⟨(R u98 Z1736 98),(R Z4122 u60 60),(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2257⟩⟩,⟨⟨⟨Z146,(R u111 Z2468 111),Z146,Z146⟩,⟨(R u18 (R u1 Z840 1) 18),Z3325,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z4028,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u45 Z1867 45)⟩,⟨⟨Z336,Z2624,Z336,Z336⟩,⟨(R u18 Z985 18),(R Z3897 u79 79),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z4059,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩,Z2011⟩,⟨⟨Z519,(R (R Z2748 u119 119) u125 125),Z519,Z519⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z3931 u48 48),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4099 u60 60),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2172⟩,⟨⟨Z621,Z2958,Z621,Z621⟩,⟨(R u90 Z1268 90),(R Z3969 u79 79),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1763,(R Z4138 u48 48),Z1763,Z1763⟩,Z2266⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640691 ok1640691)
