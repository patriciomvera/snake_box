import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2573949 : Store4 := (node (node (node (node (node (lf 90119) (lf 63225610018867) (lf 139104127639725) (lf 138552827412566)) (node (lf 10403094675) (lf 9150418326558640242840) (lf 7986798647) (lf 10403094675)) (node (lf 103364630364308) (lf 126457663250566) (lf 3187075) (lf 103364630364308)) (node (lf 8560118009301034123400) (lf 16711852185) (lf 13825064995) (lf 8560118009301034123400))) (node (node (lf 11208417415) (lf 12416622771) (lf 1080992568866095278) (lf 136355548954736)) (node (lf 47830836387863) (lf 12953559221) (lf 2072701) (lf 47830836387863)) (node (lf 35736342732825) (lf 51682348712006) (lf 136349106503696) (lf 35736342732825)) (node (lf 4094042157) (lf 128658297348258) (lf 113261375242286) (lf 4094042157))) (node (node (lf 13624369291) (lf 100617327796375) (lf 134706483716275) (lf 13624369291)) (node (lf 118208171532423) (lf 4362592303) (lf 974943) (lf 118208171532423)) (node (lf 1482921) (lf 47834460741651) (lf 138548666662936) (lf 1482921)) (node (lf 11879702699) (lf 15503777959) (lf 136351656640566) (lf 11879702699))) (node (node (lf 96216999387271) (lf 106115288719541) (lf 139104664576181) (lf 96216999387271)) (node (lf 10671595675) (lf 12953551024) (lf 3326245) (lf 10671595675)) (node (lf 8486285992611741450374) (lf 1761367) (lf 100066161770526) (lf 8486285992611741450374)) (node (lf 62126769446929) (lf 549498535348551754) (lf 16107044931) (lf 62126769446929)))) (node (node (node (lf 1204359) (lf 100617462112403) (lf 139104127393965) (lf 16241279077)) (node (lf 14161207443) (lf 12685041819) (lf 576527280676700264) (lf 14161207443)) (node (lf 87421510402190) (lf 15772262603) (lf 85771570872336) (lf 87421510402190)) (node (lf 10994736873683535806474) (lf 1720522) (lf 15436374118) (lf 10994736873683535806474))) (node (node (lf 40133852274697) (lf 16443187381) (lf 62129655578672) (lf 138555109113976)) (node (lf 87421443301523) (lf 12685058205) (lf 139104664527037) (lf 87421443301523)) (node (lf 352291) (lf 1695947) (lf 10939990040) (lf 352291)) (node (lf 12685025453) (lf 860261) (lf 131953073193006) (lf 12685025453))) (node (node (lf 918828891648401546) (lf 100617260679318) (lf 134156727894194) (lf 918828891648401546)) (node (lf 7896026202252887867526) (lf 4228243487) (lf 8658067577) (lf 7896026202252887867526)) (node (lf 30239724216359) (lf 16309199059) (lf 100066027552796) (lf 30239724216359)) (node (lf 792729753094504590) (lf 62129454243913) (lf 117660629778496) (lf 792729753094504590))) (node (node (lf 113810124955787) (lf 106115288719513) (lf 1135043461982863540) (lf 113810124955787)) (node (lf 1286299) (lf 680003) (lf 3277107) (lf 1286299)) (node (lf 3288670247) (lf 4353854987594686316566) (lf 117658348077086) (lf 3288670247)) (node (lf 106114751783081) (lf 15906726091) (lf 13825253454) (lf 106114751783081)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 1974479) (lf 133056342933606)) (node (lf 15944596496403) (lf 12617924778) (lf 16712114409) (lf 15944596496403)) (node (lf 87421510402190) (lf 15772246155) (lf 100065222246416) (lf 87421510402190)) (node (lf 11745452171) (lf 68725718556701) (lf 16241279011) (lf 11745452171))) (node (node (lf 2885804043) (lf 65424767508519) (lf 1990771) (lf 2885804043)) (node (lf 118208171548823) (lf 16980091037) (lf 16980476092) (lf 118208171548823)) (node (lf 1400995) (lf 13893214353) (lf 113259898847256) (lf 1400995)) (node (lf 1433647) (lf 531481937547378758) (lf 105565330604086) (lf 1433647))) (node (node (lf 25840603766799) (lf 66524279136309) (lf 68727597867123) (lf 25840603766799)) (node (lf 252219172996694024) (lf 4722659250934311747616) (lf 8658034753) (lf 252219172996694024)) (node (lf 100617059377319) (lf 133605092909203) (lf 128653330300956) (lf 100617059377319)) (node (lf 62125695688749) (lf 136904835915945) (lf 131954281152576) (lf 62125695688749))) (node (node (lf 7600842263877932630150) (lf 136901614297241) (lf 8121147507) (lf 7600842263877932630150)) (node (lf 10671579275) (lf 1736908) (lf 3342661) (lf 10671579275)) (node (lf 11879653543) (lf 1761493) (lf 131951999451166) (lf 11879653543)) (node (lf 132504104607919) (lf 15772442795) (lf 133054732320846) (lf 132504104607919)))) (node (node (node (lf 10134560903) (lf 8929043885775664726162) (lf 1925295) (lf 133056611369066)) (node (lf 954862087250813074) (lf 11946770586) (lf 8389615731) (lf 954862087250813074)) (node (lf 18144022437905) (lf 15906480331) (lf 126453501706256) (lf 18144022437905)) (node (lf 1417261) (lf 1859683) (lf 16912769148) (lf 1417261))) (node (node (lf 10403045515) (lf 4353710854812276670486) (lf 63228563054643) (lf 10403045515)) (node (lf 100615985488019) (lf 139101174472877) (lf 1056831) (lf 100615985488019)) (node (lf 1384611) (lf 1679505) (lf 128653061865496) (lf 1384611)) (node (lf 279249568330465294) (lf 15638257891) (lf 126456051843126) (lf 279249568330465294))) (node (node (lf 43433863667727) (lf 31339772715033) (lf 68727597867093) (lf 43433863667727)) (node (lf 828746454143238280) (lf 106115557171377) (lf 3350935) (lf 828746454143238280)) (node (lf 127004935774343) (lf 1745107) (lf 138548935098396) (lf 127004935774343)) (node (lf 62126769446959) (lf 136355549880488) (lf 13825065027) (lf 62126769446959))) (node (node (lf 3422724115) (lf 136902151184553) (lf 7986896999) (lf 3422724115)) (node (lf 3394471143134332141588) (lf 98530627489893313900199942) (lf 3162467) (lf 3394471143134332141588)) (node (lf 11879653513) (lf 1761433) (lf 11678277678) (lf 11879653513)) (node (lf 132504104607913) (lf 1941613) (lf 128657222615126) (lf 132504104607913))))) (node (node (node (node (lf 155659) (lf 63225610002451) (lf 130307900154029) (lf 15435874405)) (node (lf 12013707411) (lf 9150449853405433495704) (lf 7986667575) (lf 12013707411)) (node (lf 103364630364300) (lf 7047028807) (lf 3219847) (lf 103364630364300)) (node (lf 1400875) (lf 2039961) (lf 13825761358) (lf 1400875))) (node (node (lf 13355901063) (lf 12685058227) (lf 1974385) (lf 138554572243056)) (node (lf 47832447000599) (lf 12953559213) (lf 70926889492573) (lf 47832447000599)) (node (lf 35736342732817) (lf 51682348711950) (lf 138548129792016) (lf 35736342732817)) (node (lf 11879686315) (lf 133056343859362) (lf 117659421818926) (lf 11879686315))) (node (node (lf 13624500363) (lf 101167352135846) (lf 134706483585203) (lf 13624500363)) (node (lf 118209782210711) (lf 4362592287) (lf 974911) (lf 118209782210711)) (node (lf 1482925) (lf 12470512450370236071954) (lf 86871887822876) (lf 1482925)) (node (lf 11745452199) (lf 1044962122311188646) (lf 138550679928886) (lf 11745452199))) (node (node (lf 96217938927759) (lf 101717107974297) (lf 139104933028053) (lf 96217938927759)) (node (lf 10671595675) (lf 12953518256) (lf 3162407) (lf 10671595675)) (node (lf 8486322021408760414342) (lf 531476438915366982) (lf 105563719991326) (lf 8486322021408760414342)) (node (lf 106114751783085) (lf 549498535348551722) (lf 16643981379) (lf 106114751783085)))) (node (node (node (lf 1335431) (lf 133602945179827) (lf 1080994218401956012) (lf 16912449637)) (node (lf 12013756563) (lf 12684976283) (lf 4722911483303528562744) (lf 12013756563)) (node (lf 10671571094) (lf 13758980235) (lf 86871082516496) (lf 10671571094)) (node (lf 11745468587) (lf 1720474) (lf 15704809578) (lf 11745468587))) (node (node (lf 92919001325703) (lf 12685058197) (lf 70376328364080) (lf 92919001325703)) (node (lf 100615582834835) (lf 16980091061) (lf 16980541676) (lf 100615582834835)) (node (lf 417827) (lf 13893198023) (lf 95667712540696) (lf 417827)) (node (lf 15906250925) (lf 958565) (lf 133052584837166) (lf 15906250925))) (node (node (lf 918828892453707914) (lf 1515577) (lf 134156727763122) (lf 918828892453707914)) (node (lf 1253401) (lf 1581121) (lf 8658067569) (lf 1253401)) (node (lf 30239724199943) (lf 14295916691) (lf 105563585773596) (lf 30239724199943)) (node (lf 1450033) (lf 62129454243881) (lf 12885729344) (lf 1450033))) (node (node (lf 96217938911367) (lf 136902151184567) (lf 1117027414004367540) (lf 96217938911367)) (node (lf 10671579283) (lf 811075) (lf 3309875) (lf 10671579283)) (node (lf 3825541159) (lf 14430134423) (lf 10604027934) (lf 3825541159)) (node (lf 97318524493969) (lf 15906726059) (lf 126457662455886) (lf 97318524493969)))) (node (node (node (lf 89070240874630) (lf 16308953267) (lf 1974447) (lf 136354877866086)) (node (lf 29139004497941) (lf 12617924762) (lf 16712114361) (lf 29139004497941)) (node (lf 18144022470681) (lf 1053955576194228362) (lf 105562780467216) (lf 18144022470681)) (node (lf 15772016811) (lf 6376054863) (lf 16241680498) (lf 15772016811))) (node (node (lf 5033517067) (lf 4353710855362368127014) (lf 67627817787443) (lf 5033517067)) (node (lf 100615582834823) (lf 106115557138589) (lf 1056891) (lf 100615582834823)) (node (lf 1466531) (lf 1974479) (lf 117657945423896) (lf 1466531)) (node (lf 26941189349415) (lf 531481937547378726) (lf 12214362166) (lf 26941189349415))) (node (node (lf 43432789811215) (lf 35737953558569) (lf 66528306159701) (lf 43432789811215)) (node (lf 10268893333) (lf 4722659250934311682080) (lf 8657969217) (lf 10268893333)) (node (lf 96218610196615) (lf 16309182611) (lf 131951865233436) (lf 96218610196615)) (node (lf 35737416622121) (lf 136905372803241) (lf 133053792796736) (lf 35737416622121))) (node (node (lf 216190375440793608) (lf 106115288703129) (lf 8121147495) (lf 216190375440793608)) (node (lf 1302683) (lf 1630279) (lf 3211591) (lf 1302683)) (node (lf 12416524455) (lf 16711868629) (lf 133051511095326) (lf 12416524455)) (node (lf 106114751766673) (lf 15772246187) (lf 136353267253326) (lf 106114751766673)))) (node (node (node (lf 10134610055) (lf 3825639475) (lf 1892559) (lf 136355146301546)) (node (lf 954862087519248530) (lf 1548349) (lf 8389615723) (lf 954862087519248530)) (node (lf 35736342749209) (lf 1941709) (lf 128652524994576) (lf 35736342749209)) (node (lf 3288703019) (lf 63229100089443) (lf 100067235512366) (lf 3288703019))) (node (node (lf 11476787339) (lf 101717107957927) (lf 4501537042520553046098) (lf 11476787339)) (node (lf 118208171532435) (lf 139101174472861) (lf 1007735) (lf 118208171532435)) (node (lf 1417379) (lf 1974417) (lf 131951596797976) (lf 1417379)) (node (lf 279249018239107086) (lf 15504007367) (lf 128655075131446) (lf 279249018239107086))) (node (node (lf 87420906365067) (lf 66524279136281) (lf 139104933028083) (lf 87420906365067)) (node (lf 1269787) (lf 106115490054320) (lf 3178789) (lf 1269787)) (node (lf 100617059360903) (lf 16443416787) (lf 10603487262) (lf 100617059360903)) (node (lf 62125695688721) (lf 1925227) (lf 14362001475) (lf 62125695688721))) (node (node (lf 3422740499) (lf 136902151184537) (lf 7986896983) (lf 3422740499)) (node (lf 3394471143134332141580) (lf 118211393151111) (lf 3342697) (lf 3394471143134332141580)) (node (lf 15637815465) (lf 16711868569) (lf 12215148598) (lf 15637815465)) (node (lf 132504104607889) (lf 68727060930667) (lf 131955757547606) (lf 132504104607889))))) (node (node (node (node (lf 9518817198302440800262) (lf 11289920812058490978322) (lf 139104396091597) (lf 15704342629)) (node (lf 10403111059) (lf 9150449853405299277976) (lf 2039929) (lf 10403111059)) (node (lf 103364630315148) (lf 1663051) (lf 3277179) (lf 103364630315148)) (node (lf 58827026571307) (lf 136353804877976) (lf 14362632278) (lf 58827026571307))) (node (node (lf 13356032135) (lf 16443154611) (lf 70376328364136) (lf 136355683172466)) (node (lf 30238650327059) (lf 12953559197) (lf 70926889492541) (lf 30238650327059)) (node (lf 35736342700049) (lf 51682348679182) (lf 85772107743256) (lf 35736342700049)) (node (lf 12684992683) (lf 133056612294818) (lf 126455514972206) (lf 12684992683))) (node (node (lf 15944059559947) (lf 101167352135830) (lf 133605898215603) (lf 15944059559947)) (node (lf 118209782145159) (lf 4228309039) (lf 778303) (lf 118209782145159)) (node (lf 98967590600866) (lf 14430150867) (lf 10940022812) (lf 98967590600866)) (node (lf 11745452175) (lf 1908841) (lf 12885450816) (lf 11745452175))) (node (node (lf 113810124972175) (lf 136901614297269) (lf 139104933028021) (lf 113810124972175)) (node (lf 10537361555) (lf 581699) (lf 3162411) (lf 10537361555)) (node (lf 8486322024707295297670) (lf 531476438915366934) (lf 10603749406) (lf 8486322024707295297670)) (node (lf 97318524526737) (lf 549498535348355114) (lf 16912449603) (lf 97318524526737)))) (node (node (node (lf 1204363) (lf 12148170899) (lf 1974507) (lf 128658296356966)) (node (lf 14161240211) (lf 12013887643) (lf 576527280676700216) (lf 14161240211)) (node (lf 10671571086) (lf 15772278987) (lf 10939924496) (lf 10671571086)) (node (lf 11611234443) (lf 1654938) (lf 16107044899) (lf 11611234443))) (node (node (lf 92919001391241) (lf 16443220149) (lf 70376328331312) (lf 92919001391241)) (node (lf 87421443301511) (lf 12684992669) (lf 139104597409980) (lf 87421443301511)) (node (lf 811043) (lf 13893197967) (lf 100065759117336) (lf 811043)) (node (lf 12684992653) (lf 1892455) (lf 136351119769646) (lf 12684992653))) (node (node (lf 1171471) (lf 35737953558581) (lf 133605831098546) (lf 1171471)) (node (lf 31337759285257) (lf 35738222010417) (lf 8658067521) (lf 31337759285257)) (node (lf 56628540203047) (lf 16309215443) (lf 113260167282716) (lf 56628540203047)) (node (lf 35737416622125) (lf 108807751456828358694338600) (lf 126456722931776) (lf 35737416622125))) (node (node (lf 113810124955783) (lf 101717107875993) (lf 1135041812513849524) (lf 113810124955783)) (node (lf 10671579283) (lf 11953940565911115726914) (lf 3178821) (lf 10671579283)) (node (lf 3825606697) (lf 14430036119) (lf 126454441230366) (lf 3825606697)) (node (lf 132503030849705) (lf 130307900137643) (lf 128656685744206) (lf 132503030849705)))) (node (node (node (lf 4765048839) (lf 133602945163411) (lf 1925351) (lf 138553901154406)) (node (lf 46731190542357) (lf 12617859226) (lf 16712016057) (lf 46731190542357)) (node (lf 18144022470673) (lf 1679437) (lf 113259361976336) (lf 18144022470673)) (node (lf 15771984011) (lf 6376054815) (lf 16644333688) (lf 15771984011))) (node (node (lf 9597722763) (lf 4353710855362368126998) (lf 67627683438643) (lf 9597722763)) (node (lf 118207768879239) (lf 139101174472885) (lf 1056887) (lf 118207768879239)) (node (lf 1859747) (lf 1695889) (lf 10201374744) (lf 1859747)) (node (lf 279249568330498086) (lf 531481937547149350) (lf 113261912113206) (lf 279249568330498086))) (node (node (lf 43433863553039) (lf 35737953558553) (lf 68727329415253) (lf 43433863553039)) (node (lf 101715094462601) (lf 4722659250934043246624) (lf 3162371) (lf 101715094462601)) (node (lf 100616656707719) (lf 1089988771796639890) (lf 133051376877596) (lf 100616656707719)) (node (lf 62125695688745) (lf 136355549880550) (lf 136352327729216) (lf 62125695688745))) (node (node (lf 97316511015049) (lf 136902151184565) (lf 8121147479) (lf 97316511015049)) (node (lf 1269907) (lf 56630687948871) (lf 3293523) (lf 1269907)) (node (lf 15637749927) (lf 14430150809) (lf 136350046027806) (lf 15637749927)) (node (lf 132504104607917) (lf 129207851638955) (lf 138552290541646) (lf 132504104607917)))) (node (node (node (lf 11208351879) (lf 7852171315) (lf 1892527) (lf 138554169589866)) (node (lf 1237015) (lf 35738221977629) (lf 8255332459) (lf 1237015)) (node (lf 35736342749201) (lf 1679501) (lf 131951059927056) (lf 35736342749201)) (node (lf 4094009387) (lf 106994141370980030466244642) (lf 105564793733166) (lf 4094009387))) (node (node (lf 13624270987) (lf 101717107957911) (lf 4501537042520553046066) (lf 13624270987)) (node (lf 118209782145171) (lf 9298023808193998979228) (lf 1007711) (lf 118209782145171)) (node (lf 1482915) (lf 131955221430416) (lf 133051108442136) (lf 1482915)) (node (lf 97318524510375) (lf 15504007335) (lf 131953610063926) (lf 97318524510375))) (node (node (lf 96216999387275) (lf 66524816023605) (lf 136905641320629) (lf 96216999387275)) (node (lf 87421711769747) (lf 106115490054320) (lf 3227941) (lf 87421711769747)) (node (lf 127005875364007) (lf 2007253) (lf 10940039198) (lf 127005875364007)) (node (lf 62126769446957) (lf 67627280850987) (lf 15435874371) (lf 62126769446957))) (node (node (lf 5570453523) (lf 136901614182553) (lf 7986896951) (lf 5570453523)) (node (lf 103914386186389) (lf 127008023044231) (lf 3285391) (lf 103914386186389)) (node (lf 12416524425) (lf 2040021) (lf 12885426211) (lf 12416524425)) (node (lf 8855234388183685070992) (lf 139104396091627) (lf 133055269191766) (lf 8855234388183685070992))))) (node (node (node (node (lf 1138823) (lf 12282405043) (lf 139104396091565) (lf 16107044965)) (node (lf 12013723795) (lf 12685041835) (lf 66528306077753) (lf 12013723795)) (node (lf 1302559) (lf 13893214411) (lf 83572547584016) (lf 1302559)) (node (lf 58827026554891) (lf 14161633435) (lf 15435874339) (lf 58827026554891))) (node (node (lf 13745036271623) (lf 12685090997) (lf 576522881959002160) (lf 138554706460786)) (node (lf 47832447049751) (lf 16980123837) (lf 4722929499901061333052) (lf 47832447049751)) (node (lf 319523) (lf 423381800648753166) (lf 86871619387416) (lf 319523)) (node (lf 15906218155) (lf 827491) (lf 128654538260526) (lf 15906218155))) (node (node (lf 24740957921293) (lf 101167352037526) (lf 134156727894226) (lf 24740957921293)) (node (lf 7895918115861830975622) (lf 4228309023) (lf 576527830432333886) (lf 7895918115861830975622)) (node (lf 1368103) (lf 133605092925651) (lf 95667980976156) (lf 1368103)) (node (lf 11745419407) (lf 66528037642343) (lf 113262583201856) (lf 11745419407))) (node (node (lf 96217938911371) (lf 106115288719529) (lf 139104664330421) (lf 96217938911371)) (node (lf 10537361547) (lf 614467) (lf 3244331) (lf 10537361547)) (node (lf 1384489) (lf 531476438915268630) (lf 113260301500446) (lf 1384489)) (node (lf 132503030849709) (lf 15906726115) (lf 117661569302606) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 16308936883) (lf 1974503) (lf 131956831289446)) (node (lf 14161436819) (lf 103366039781530) (lf 576527280676601912) (lf 14161436819)) (node (lf 10671538318) (lf 13893197963) (lf 95667175669776) (lf 10671538318)) (node (lf 15772000427) (lf 14094516378) (lf 16107462768) (lf 15772000427))) (node (node (lf 92368641532038) (lf 1499191) (lf 16175177905) (lf 92368641532038)) (node (lf 100615985504407) (lf 16980091053) (lf 16980541628) (lf 100615985504407)) (node (lf 1368227) (lf 1695949) (lf 105563317338136) (lf 1368227)) (node (lf 15906349229) (lf 57731273252903) (lf 138550143057966) (lf 15906349229))) (node (node (lf 43431850270727) (lf 31339772813337) (lf 2007157) (lf 43431850270727)) (node (lf 252219172996694036) (lf 4722659250934311747632) (lf 8658034801) (lf 252219172996694036)) (node (lf 88859811120682653817520134) (lf 14430134419) (lf 117658213859356) (lf 88859811120682653817520134)) (node (lf 26941189365777) (lf 136905372803303) (lf 128655746220096) (lf 26941189365777))) (node (node (lf 113811198828687) (lf 136901614297257) (lf 1135043461982617780) (lf 113811198828687)) (node (lf 10671579275) (lf 1745101) (lf 3195205) (lf 10671579275)) (node (lf 7046897705) (lf 118211594469526) (lf 128653464518686) (lf 7046897705)) (node (lf 106114751783057) (lf 15772442827) (lf 131955220676686) (lf 106114751783057)))) (node (node (node (lf 9597689991) (lf 16308920467) (lf 1925327) (lf 131957099724906)) (node (lf 99516339626131) (lf 103366039781530) (lf 136905574121656) (lf 99516339626131)) (node (lf 35736342749213) (lf 1679563) (lf 117657408552976) (lf 35736342749213)) (node (lf 8633859947400709554314) (lf 6375989279) (lf 16912449571) (lf 8633859947400709554314))) (node (node (lf 11476770955) (lf 4353710855362368028694) (lf 67627683307571) (lf 11476770955)) (node (lf 118209782161559) (lf 106115557073053) (lf 1056863) (lf 118209782161559)) (node (lf 10773348927599370633250) (lf 1974477) (lf 126454038577176) (lf 10773348927599370633250)) (node (lf 279249568330498062) (lf 531481387455791142) (lf 117659958689846) (lf 279249568330498062))) (node (node (lf 25840603750407) (lf 66524816023607) (lf 68727329415221) (lf 25840603750407)) (node (lf 12416393365) (lf 4722659249834531618848) (lf 3285391) (lf 12416393365)) (node (lf 127005875314855) (lf 522468140014780436) (lf 136349911810076) (lf 127005875314855)) (node (lf 35737416622097) (lf 131957033582760) (lf 138551351017536) (lf 35737416622097))) (node (node (lf 792713258540826760) (lf 106115288604825) (lf 8121147447) (lf 792713258540826760)) (node (lf 1269899) (lf 47834057990151) (lf 3318163) (lf 1269899)) (node (lf 12416589993) (lf 2040023) (lf 138549069316126) (lf 12416589993)) (node (lf 106114751733905) (lf 1062978719843958954) (lf 126458199326806) (lf 106114751733905)))) (node (node (node (lf 13355835527) (lf 4094107701) (lf 1695919) (lf 133057014022256)) (node (lf 30238650343447) (lf 68723839311901) (lf 1702428837122293866) (lf 30238650343447)) (node (lf 18143888220177) (lf 1695823) (lf 133050571571216) (lf 18143888220177)) (node (lf 7315234859) (lf 133606435250403) (lf 11677491246) (lf 7315234859))) (node (node (lf 11476885643) (lf 101717107859607) (lf 4501537041969656250418) (lf 11476885643)) (node (lf 100615985488007) (lf 4362592311) (lf 1007679) (lf 100615985488007)) (node (lf 1417385) (lf 1728595) (lf 136349643374616) (lf 1417385)) (node (lf 97318524510351) (lf 127008828350631) (lf 133053121708086) (lf 97318524510351))) (node (node (lf 87420906365063) (lf 66524816023577) (lf 139104664576213) (lf 87420906365063)) (node (lf 87421711769739) (lf 12953551032) (lf 3260709) (lf 87421711769739)) (node (lf 127005875298439) (lf 1745045) (lf 95668115193886) (lf 127005875298439)) (node (lf 62126769446953) (lf 59930564976683) (lf 15704342595) (lf 62126769446953))) (node (node (lf 10134659219) (lf 9150449853405433594008) (lf 7986798679) (lf 10134659219)) (node (lf 86321998758028) (lf 117661570228358) (lf 3252619) (lf 86321998758028)) (node (lf 15637881001) (lf 1745049) (lf 12886237248) (lf 15637881001)) (node (lf 1466419) (lf 139104127639757) (lf 136353804124246) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ae0ed81e10b39 0x18ac28781d90a25 0x18b60f085208c57 0x10b2317c4730761) (w 0x1440db46318c56 0x18d60eb82d48c67 0x122231bc14d076d 0x166a31cc3c708e6)) (q (w 0x91231dc2c1057e 0xc341c4463d82e6 0x190618b82f08c7f 0x6d2198c33105e1) (w 0x84c1484643829a 0x191e0ec82d48c8b 0x19262d882c70ac5 0x192e23984750bed))) (q (q (w 0x192c309847f0bfd 0x16b423a85a28c97 0x11d424185c08c9b 0x17fc23b85b68c9f) (w 0x11dc2dc464f8c9e 0x1204309465188e6 0xe32328c6510b82 0x85c00946538072)) (q (w 0x30c08846558266 0x1966114846e8caf 0x123a32dc1d90369 0x11cc264865d878e) (w 0xe2c1ac86408cbf 0x116c2254661871a 0x199616182d28cc7 0x43a333c2730289)))) (q (q (q (w 0x161400946698162 0x15ec03380128cd7 0x7e4171466d8b36 0x19c62cc80128cdf) (w 0x13c2339c57f0025 0x19d627082ed09b2 0xdfc33bc32f05e1 0x12c40d582e08cf3)) (q (w 0x9dc333467b8572 0x19f6183838c8ccf 0x16721bac37505e1 0x171a33fc5c7083e) (w 0xe5430046818cee 0xe542f346838aee 0xe542e446858ace 0xe4c2b446878ac6))) (q (q (w 0x4a342c685072e 0x1a2e076868981e2 0x18a2346c6410711 0x16d2347c60108ea) (w 0x16c2348c5f308ee 0x15a2349c5c90906 0x4a34ac5610906 0x2bc06c46978af6)) (q (w 0x78c170469984d2 0x17fa34ec2b90d37 0x1a7e2e485b704ae 0x512350c4830b85) (w 0x166c351c2a103d2 0x168a2bdc1a90af6 0x1a8e0d485850d46 0x1a9607780690219))))) (q (q (q (q (w 0xa8c15385990ccd 0x16bc0f181448d4f 0x135c27446a98b32 0x16ba26bc4df040a) (w 0x512354c6a903d2 0x4cc14846ab8b0a 0x512333c6670262 0x11d42ba45998b32)) (q (w 0xe0c32746ad8ad2 0x11dc2ba46af86f2 0x136427046b18ac2 0xafc2b044d9826e) (w 0x1ace033810c89c3 0x19cc16280ef0b3a 0x2a408546b58b62 0x1ad635a86b781d6))) (q (q (w 0xa422c2c5850d11 0x1a2615182dd0346 0xa4235cc2a70525 0xec14c46bb807e) (w 0x44235ec0ef021a 0x19c2d046bf81e6 0x4cc12446c180d2 0x19c08846c3825e)) (q (w 0xb142ce46c581de 0x19cc15f86968d8f 0x174a364c0ef01d6 0x1752365c5d508e2) (w 0x174a366c5b108ee 0x1122367c5c908f6 0x3b408546d188b6 0x1b5626485768da7)))) (q (q (q (w 0x1b5e26684c90ba9 0x1b662fa83330c45 0x1b6e26784d30ba9 0xf3e2fd83cf0bed) (w 0x1b7615c81f505c1 0x1b7e2af83950b45 0x20604080fd0135 0x1a64085835f0456)) (q (w 0x3f613482df015e 0x1a662d083970abd 0x131a370c30f0711 0xb042af46e38932) (w 0xb242ce46e58ac6 0x17ca372c6e50586 0x17fa373c575072e 0xb52374c575072a))) (q (q (w 0xc942f346eb8586 0x15e400946ed86ce 0x1b0e36180128af3 0x4a377c3670b91) (w 0xe6c2b745838b06 0xb240dc46f18ae6 0x58609781608de7 0x1bd623f84790bf9)) (q (w 0x1bde15082070521 0x2ac37cc2110489 0x1bf6228848c8df7 0xb4237fc0a3046d) (w 0x50413f4701853e 0x50c140427f8506 0xec03b4283827e 0xd141784037806e)))))) (q (q (q (q (q (w 0x1c160ff843c8e07 0x1c1e17081cb036d 0x1c2606080bb0025 0x1c2e11082270525) (w 0x65a386c0f30219 0x1c3e1498299034a 0x136c26ac50109a9 0x61c388c137000a)) (q (w 0x11442ba4713830a 0x1c5e14d84a68e2b 0x173a04dc35f0135 0x15da38cc61b04ae) (w 0x7fc11c47158e2a 0x1c7622784a68e37 0x8d238fc255046d 0xa6c168472183fe))) (q (q (w 0x95412b853e8e47 0x166c12b859c8e4b 0x1ca6079838a8e4f 0x1232395c14d046d) (w 0x4d41d1472d84b6 0x1cbe036810e8747 0x10f2398c25705a9 0x12ba399c4ad089e)) (q (w 0x12aa39ac44f0536 0x95c2b1473787fa 0x1cee1fc842a8e73 0x6da39ec03b0219) (w 0x1a2c1c7473f83b6 0x3d41a7838e8e83 0x1d161ae846a8e87 0x8d23a3c14d0371)))) (q (q (q (w 0x1d2e12d8749813e 0x12aa3a6c0f50715 0x11aa3a7c4b1045a 0x1d4625884ab045a) (w 0xd5221fc33f087d 0x99c16e475386b6 0x10be217840a8eab 0x8ca3abc4bd0875)) (q (w 0xa6c169475983fe 0x1d7607982988eb7 0x15e23afc44f0919 0xe3a3b0c06d00de) (w 0x4c43874763861a 0x12ba3b2c2990e1f 0x75c28e4767854e 0x6c40ec87698b52))) (q (q (w 0x1da631587688ed7 0x197626084b70cb9 0x19ca3b6c44f0915 0xe34046876f81e2) (w 0x1dce34387718712 0x1dcc03680210d7d 0x17241c985c70d0e 0x1dd623784488ee7)) (q (w 0x1a1a3bbc25b0ba9 0x5923bcc021021e 0x44405c841f0836 0x15fc3bc868b0026) (w 0x171c3b9830f0d0e 0x171c19685c90726 0x5963b985c90726 0xc1c3b9c37105e1))))) (q (q (q (q (w 0x1dee1c381108ef3 0x10aa3bec34d071d 0x18f40b0477f87f6 0x1e061b886808c7b) (w 0x5923c1c3c70915 0xdba3c2c31f0f02 0x1d043c3c021004a 0x1e142e383970ac6)) (q (w 0x5923a0c1650afe 0x1d063408741068a 0x158c3c4c0f30719 0xc023a0c741072e) (w 0x943a083c10656 0xcae3bc85c6804b 0xdbc05d8563072e 0x943a08165069e))) (q (q (w 0x1dca012c57f0026 0x1d0401281650616 0x5943bd8786804b 0x94010801d0e82) (w 0x1e142e383970ac6 0x5961ae82f0804b 0x158a17dc2fb06dd 0xf062e3839701e6)) (q (w 0x3d434382fb0ce5 0xf04020838701e6 0xe5c08885628783 0x1a1a195c32b0782) (w 0xcae1e0832b0222 0xf14318432d865a 0x12dc20783c30ba2 0x4fc1424025804a)))) (q (q (q (w 0x114425585d68783 0x17341cd8757089e 0x1ac2e783a5004a 0xc6418485d500be) (w 0x1dcc1bb85d30ce6 0xdbc19f834d069e 0xcac01e857f0982 0xe4c2e483970ac6)) (q (w 0xe2a012c32d0b8e 0x1a2c0098631869e 0xf42bf8025003e 0x17241cb85630656) (w 0x9619685c70726 0xfdc195c4150745 0x158c0128788865b 0xe241a28681072e))) (q (q (w 0x1cbc3b84681804a 0x172434383930b8e 0x8d2012c0250d02 0xe5c3c046818496) (w 0x942bf87090ac6 0xe2c02083888aff 0x96012836b0afe 0x10b22bfc3c7084d)) (q (w 0xca42e3468b8396 0x1e2401285c90726 0x1092012c0250d0e 0x3cc085468787f6) (w 0x1d0631e82488e13 0xb82294c5290025 0x7f43abc2e3044e 0x13b23b8c1410286))))))) (q (q (q (q (q (q (w 0x9c176800509aa 0x34404a80910052 0xe82002c11f019e 0x11ba04ac41d0832) (w 0x25422440d1845a 0x4a26ac7710446 0x5dc14041398272 0x42a140c2e105be)) (q (w 0x432276c0f306d6 0xc5c3b9477180b6 0x13b6276877b8712 0x1c223c0c2130491) (w 0xbbc1c247858182 0xd7420584aa8f17 0xf1c216478d85e2 0x1e460ed81b88f1f))) (q (q (w 0x2241c547938a2e 0x3b43cbc10b0f2b 0x160c1c9866a8f33 0x1e7610982988f37) (w 0xb7a33ac675026d 0x12c23cfc2e30352 0x3cc33047a18536 0x1e961ae84aa8f47)) (q (w 0x1e9e2d083930b45 0x3223d4c45b0955 0x1eae1c7877d0112 0xb423d6c3090719) (w 0x14423d7c4bf0966 0x135c09b47b180a2 0x1ece10e843309af 0x1ed625e84bb06c9)))) (q (q (q (w 0x131a3dbc2130899 0xe7c22347b988e2 0xe2402083128f77 0x133438047bd8716) (w 0x894221846a8e03 0x1f0626882d08f7f 0x131a3e1c0f30525 0xfd414c47c589a6)) (q (w 0x126c1fd83e087eb 0x1f261bf82f08f8f 0xbc23e5c37d05e1 0x8b414847cd866e) (w 0x45429247cf844a 0x84c22447d18a0e 0x1f56071810c8fa7 0x1e723ebc29b0529))) (q (q (w 0x7dc17147d9832a 0x1f761e283b08fb7 0xd9a3efc2bb05bd 0x9b412347e185ea) (w 0xb7a3f2c1550fc7 0x13c417647e7854a 0x1fa6163859a89e3 0x18ba31cc6390b51)) (q (w 0xb1c3a447eb878e 0x18e631c85a48e93 0x1eba3f6c2f50641 0x92c24547ef822e) (w 0x1fce12582e28fe3 0x90c122802102c1 0x1fde05083668feb 0x1fe616382130b35))))) (q (q (q (q (w 0x157a3fdc3190711 0xa9c37247fd81e6 0x200613382428fff 0x91a401c0890489) (w 0xb1c3fe480584d6 0x132c3d485ae8ffb 0x20261848388900f 0xbc2405c17507ad)) (q (w 0x894237480d9012 0x18ba407c447089a 0x484168462f85ea 0x1222409c25f1023) (w 0x20561e38473099e 0xc9240bc0530645 0x3dc1c7481980a6 0x207617a83b09037))) (q (q (w 0xe22406c35d1019 0xfbe406844707de 0x18ba3fcc7f90abd 0x1fa42af462f878e) (w 0x203607986e48fd3 0x42a40fc45f0955 0xe40874821810e 0x97c3e048238216)) (q (w 0x209e12a82d4904b 0x1e9c17a847f06c5 0xfbc19f834d0b46 0xfbe20b85a10b4a) (w 0x201e40384cf0b59 0xe921d0c1350741 0x4cc10c43a5826a 0x65e09881968433)))) (q (q (q (w 0x1da20b1c12f02c5 0x1a43b047698596 0x25609a80948ec3 0x20323fec2c50ff9) (w 0x4a40c4480d8596 0xf361d483cc8313 0xd0a102c12b0409 0x49c0a7434385d2)) (q (w 0xbe617282f8829f 0x1f92096c12d0739 0x1a9c333439d8166 0xeae1d587b28fcb) (w 0x1c4a35ac6b50c91 0xb1c11a47138252 0x20661cb88188f67 0x1bba414c483098d))) (q (q (w 0x4f426a46ef804a 0x1bb634286ec89ab 0x4da26dc4db026d 0x137c09b44dd89ba) (w 0xbb627782ec826f 0x13e224fc505093d 0x140427144df8a02 0x139628084e489c7)) (q (w 0x1372176c50305d9 0x13f409b44dd89fe 0x13be27b84f4826f 0x4a097c12f0025) (w 0x4d4009413d827a 0x4c60988012826b 0x4a099c1330025 0x1574009413b8276)))))) (q (q (q (q (q (w 0x13de2c4801289eb 0x4a27cc5930025 0x151400944fd8b1e 0x14062ca801289ff) (w 0x4a281c58b0025 0x2c0a240138a1a 0x3e00781448017 0x4b2008c0110289)) (q (w 0x1efa096c3a705d6 0xc6c217414586b6 0x10be1538666874f 0x13521d5c12b0755) (w 0x10541f744d5845a 0xb36166848a87df 0x14161a4835d088d 0xfbc1d0850d85e2))) (q (q (w 0x3c00581328a8b 0xcdc19784208abb 0x162e00d80c88b13 0x1d022c7c03f032d) (w 0x65a2c9c0090112 0x2343b24595834a 0xfbc2c44667801a 0x201c2d445458a8a)) (q (w 0x16522c4c31b066e 0xe3414c82930616 0x166c3fe86608f7f 0x11241ad844c900f) (w 0x20b605387b29057 0x20be1f7831f0f79 0x1682418c25f05a1 0x20be2a2882f0836)))) (q (q (q (w 0x12ac25781af0815 0xbc41a4882e9067 0x20d61cc87c6905f 0x37c086803501fd) (w 0x2fc05c8134906f 0x1fc11580989073 0x1fe08580ff0206 0x15e204cc03b032d)) (q (w 0x20ee00780110016 0x91241ec7230961 0xd9241fc2150172 0x15e40af8781013a) (w 0x201c261884181ee 0x168c1a9833f071a 0x201e18b8389069a 0x1512421c3050645))) (q (q (w 0xa9c2584807900e 0x131c24d85af108b 0x20bc40383ef0b4e 0x1c9c08b86ea908f) (w 0x3a4420855f0a8e 0x211c315859d01e6 0xd4c2d1864d0a8a 0xe342d4833f069a)) (q (w 0xc5c18d83370712 0x19362d6882f0672 0x1c9e38080e90a8d 0x46c2a380e30abd) (w 0x97c39385478242 0x125c14d871c8e4f 0x10940e583c505ba 0x103c2d483fb0856))))) (q (q (q (q (w 0x131c241859b04d6 0x1dfa38ec5a70936 0xce419b85a90ed2 0x1e72420c5af0b4e) (w 0x1672387c2130e1e 0x1c762d7871d1082 0xd34420c3170711 0x2843da84c6908f)) (q (w 0x212e18d87a89093 0x193442385a30e3a 0x20bc2a283ef100e 0x193620d87a687df) (w 0x30438ec2fd06dd 0xc1c34c80ed0af2 0xd341c583890616 0x151441783ef0c9a))) (q (q (w 0xfbc2c4882e87df 0x10ee1cd843a87df 0x20ea2a2c0a106c9 0xb84257822902ee) (w 0x1b943ff867b05be 0x2fc05c85788b13 0x1a661ad84ae8c9b 0x201e16887350919)) (q (w 0x1692417c3290711 0xca43de8815082a 0x21361c485a908a2 0xcf4427c05f021d) (w 0x102c2bc863f017e 0x1624255867b01da 0xfbc2d5884d0b5e 0x166c1c4804106ba)))) (q (q (q (w 0xe2c406859d0ffa 0x16262d682f106b2 0x169419987ed0b41 0x168c1c48305081e) (w 0xbc42c4837106b2 0x169c24e84c68b13 0x11c43fec63f0fdb 0x213612582d4901b)) (q (w 0x1b8a428c40d0f79 0x21562d5885388e2 0x18e622884150c71 0x18e631c87670b5d) (w 0x12bc14d854705a1 0x151e12f87270b5e 0x1ef42a386390b39 0x151e23887fd0716))) (q (q (w 0x1ef439b88530b5d 0xd742958547101a 0xbc42c4835906fe 0x151e1f785ab0b5a) (w 0x43a2c4c3fb094d 0xca43d34639817e 0x151c1b883590712 0x1a2c171432985e2)) (q (w 0x121e12584870a8f 0xb8c16f81a903f9 0x1224243848e8e4f 0x129c14d82de890f) (w 0x1ff615182e08f4f 0xdf4194480d83ea 0x92c380432985e2 0x215e231883290a7)))))))) (q (q (q (q (q (q (q (w 0xcfc42cc3050711 0x164e047859290b7 0x3fa42ec22d0961 0xdba42fc10b01a6) (w 0x1e943a84861803e 0x218e23084488f4b 0x2d41b7420b8416 0x31438e486585fa)) (q (w 0x13ee26c84fa8e3b 0x3dc433c3110719 0xa64157819690d3 0x21b6153829490d7) (w 0x21be25784430525 0x862438c0e90525 0x21d614a88738446 0xa2425848778532))) (q (q (w 0x1184107844890f3 0xe34046835490f7 0xbbc184880910fb 0x199e047866690ff) (w 0x63c14a488186aa 0xdc43e648838546 0x16b442a85ae910b 0xbbc3a8485587de)) (q (w 0x215419488878636 0x2226202875090ab 0x234445c3130719 0x22363de8355001a) (w 0x2152447c2130485 0x1cd4168485587de 0x224613582dc8e6b 0xe22449c4050955)))) (q (q (q (w 0xdcc1784895867e 0xe061c082f086e7 0xe2244bc27b05c5 0xabc258487d90fa) (w 0xaac25748998802 0xa2c1fb489b88ca 0xc243d683ff0962 0xa540458218913b)) (q (w 0xcac44e489f8522 0x11ec43f87ec8657 0x21543e583770b46 0x84412447ed8b56) (w 0x2286177832890ab 0xa42451c4090961 0x1132452c213031e 0x6bc25748a786a6))) (q (q (w 0xd343fd83729153 0x22b610982929157 0x12b23d4c8ab0f51 0xa8c16e48ab880e) (w 0x22c610987f4915f 0x4323f6c3ef0fd9 0xd6443e406580ca 0x5ec1eb463f8c7e)) (q (w 0x22d6183887c9167 0xbc245bc4010959 0xbbc45a485790ae 0xb8c0bc802e9173) (w 0xbc41ff87509177 0xbb617684f2917b 0xb7a279c2a70521 0x3dc3ec48bf84d6))))) (q (q (q (q (w 0x230e227844a9183 0xe2a462c2170531 0x1d401748c78512 0x232e18c84b09193) (w 0xbc2444c2ef1111 0xbbc20548cd8636 0x234605c810a919f 0x1ef2469c37710f9)) (q (w 0xff446ac2f106b2 0xdf43e648d7880a 0x13242d485ad11b3 0x235c3d248db8996) (w 0xc5c43e48d787de 0x23763e5837706fa 0x16b446b84cf0b51 0x236c2d783ef11ba))) (q (q (w 0x10442d448d78fda 0xdf41f788b491b7 0x22d646b87cb06ee 0x236a46fc32f0f95) (w 0x235c45a85ad099e 0x6ac25647ed8fda 0x1fe63fc85aa916b 0x125c46bc35d08d9)) (q (w 0x2386116849691b7 0x412471c17103f9 0x22409748e581ae 0x64414a48e78042) (w 0x23ae0c181b691d3 0xa62476c25f0b81 0x65414c48ef8326 0x23ce0ec82d291e3)))) (q (q (q (w 0x7360e681d309b5 0xb4a0e9c0f3071d 0x88c14c48f5822e 0x3c34b48f7852a) (w 0x12c247cc00b0022 0x2a408848fb8562 0x88c25748fd81da 0x18fe186863e91ff)) (q (w 0x24061c6808d0711 0xb8a481c20f0521 0x9cc16f490584ee 0x24260d584b0920f) (w 0x1174224490b8352 0xa8447c490d841e 0x22c148490f8546 0x6b40244911852a))) (q (q (w 0x23e2024c0ff0202 0x81207fc27304ee 0x6e20d6c21d09d6 0x784216421d828e) (w 0x21c00d813289d7 0xecc0d983e29227 0x12f426084b7084e 0x245611182bc8367)) (q (w 0x90414c49178352 0x246e04381329233 0x1b4a1dbc39b076d 0xc041b746d38176) (w 0x247e1a6844c923b 0x21da490c19d0e21 0x57412349238322 0x249e1ac82fa924b)))))) (q (q (q (q (q (w 0xa5414c82a10431 0x14cc05d85289253 0x24b6078810c9257 0xbe2497c4e509b5) (w 0x209a176c2e505da 0x5341da42f983b2 0x24c60fa88ae876b 0xc02499c0550371)) (q (w 0x165200fc36f003e 0x6da2cac2930076 0x11b424b493583b2 0x3b40448110926f) (w 0x24ee071838c9273 0x24f605f80b90cd5 0x322435c86b0525 0x246a49fc007001a))) (q (q (w 0x91c1218941817e 0x251612f85329287 0xf8a34cc6990715 0x130421d49478736) (w 0x37c086443b897a 0x114023871081bf 0x11e1cd843c808b 0xe32388c45b0fa5)) (q (w 0x12ac1f484af0512 0x142a4a4c45b0892 0x14524a5c05500b2 0x25364a5856700a2) (w 0xc924a7c3770d09 0x1b1c2d8495185ea 0xb142b0463b8c76 0x120c1b246c78592)))) (q (q (q (w 0x3840854953814e 0x255e269862292ab 0xc9a4acc34d088d 0x256e2f7860f05ea) (w 0x158a4aec1d90b8d 0x1fe24afc5c700b2 0x13e23fcc2c9020e 0x2a4b0c00f0016)) (q (w 0x15724b1c1e903c6 0x1d724b2c1e903c6 0x157400584f50262 0x23e41638011001e) (w 0x259e13b827304d2 0x25a6056806b021d 0x58e0e4841d02c5 0x24424b3c7fd12cd))) (q (q (w 0x2a40758109037e 0x19c099828e8213 0x4244b4810d037e 0x4427a410981e6) (w 0xb1c0848963001e 0x9cc13481e311f2 0x4264b382d904ee 0xa52363c6c70fd1)) (q (w 0x68c36387e981e6 0x68c3f4496b9076 0x25ac16280ff12db 0x259c16c81090d8e) (w 0x3fe13b827304d2 0x1382084c0ef0529 0x13d2270c6490586 0x1926008800b001e))))) (q (q (q (q (w 0x84c2b987150915 0x259e2ba84c30972 0x25ae26184b90915 0x113c38a84490ae5) (w 0x15d41e3896712d6 0x12b41fc842492cf 0xabc3b684b912df 0x15b42b883c712ce)) (q (w 0x192420e8413012a 0x92c26184b90aea 0x9b413882630dca 0x19ca3b6c0ff09c2) (w 0x12e43c149718022 0x10742e649738986 0x9c42ea824b12e6 0x1db416184e10dca))) (q (q (w 0x1074372497581fe 0x17341e3896e92ef 0x12e44ba844f12ee 0xb0c27082710baa) (w 0x25c24b7c0ff0eda 0x17424b8c00b001e 0xabc4b789758826 0x1db416189710dca)) (q (w 0x3fc270826304da 0x56c059824892df 0x1124415865892ef 0x11443e985d292f3) (w 0x17342e88973089e 0x175c20e8413012a 0x1db416185d512de 0x92c37284e104e2)))) (q (q (q (w 0x1ac339476d81fe 0x25ee057878092df 0x130c25f87050491 0x174c1cd8451015e) (w 0x25ee2ea85cd12f6 0x104c0b0801d0d7d 0x174c22889730ba2 0x2bc4bd823b12f2)) (q (w 0x12843b6824b04da 0x17541ed83a10b9a 0x25a435a497b81fe 0x3fc3b6897b0c76) (w 0x25ee05686be8d6b 0x58c03386b70ce5 0x25c40d281a912d2 0x1ad4138827d0c76))) (q (q (w 0x1ad63b680ff044e 0x71447e897b0261 0x1ad43b687e90322 0x11a35ac0ff0c76) (w 0x25ba4b4c5d308a2 0x2bc124496f80ce 0x12fc3c0896892f7 0x17544bd81ff0986)) (q (w 0x1db435a8271015e 0x1afa4b4c0ff0b9a 0x1adc4b7497b815e 0x1ad44bd801d02c2) (w 0x25a40b980ff0eda 0x1dbe075876e8d6b 0x23424b4c7090ed9 0x18ea4bdc2490116))))))) (q (q (q (q (q (q (w 0x25bc31d497d883a 0x3fc4b480af0152 0x2bc4be497f8eda 0x3fc35a897f021e) (w 0xbd42e446b58eda 0x106431d497d8b9a 0x1ad42e78969015e 0xa4235ac76d01fe)) (q (w 0x22644b84969844e 0x106431d826304da 0x25fe07f86b50bae 0x18ea4c0c2af113d) (w 0x260e10888fd038a 0x25c44c2c1a70961 0xa4c4c1821904da 0x1ad42eb876d052a))) (q (q (w 0x260e3b680f301fe 0x260c4c3c229095d 0x260e07f86b50bae 0x1dbc145806b0391) (w 0xa6435b82189313 0x5cc136863b1312 0x175c157897102ee 0x1db44c182270d6a)) (q (w 0x2b4339498b81fe 0x7140c888fd0222 0x18ec4c4898b131b 0x25c40bb826d02e6) (w 0x1db44c18227055e 0x1ad607f86b50bae 0x2bc387803b0221 0x4324c1c98d0c76)))) (q (q (q (w 0x23143ce863b12de 0x25fc3b680ff1306 0x3fe3b680f30d6a 0x51435ac8a90955) (w 0x2316085876c9153 0x4324bfc06b0221 0x2bc05680a90cda 0xafc160876d118a)) (q (w 0x8844b440ff81fe 0x5dc0b981c8918b 0x3fc079876c92d3 0x11a6258846881ff) (w 0x1b0a4c1c06b0d85 0x262e061898981da 0x262a4c6c0950891 0x263e085898b81e2))) (q (q (w 0x264620e841f1239 0x2472082c31d0209 0x3044bf435186a2 0x264c31881309327) (w 0x1b0a4cac19101e6 0x56c12449978186 0x25bc15f866c9333 0x1b22336c1b100d6)) (q (w 0x19b4087810d0182 0x260c08746c98da6 0x246c148496f8186 0x30c077816305b2) (w 0x43c08689690182 0x246c14c4163932a 0x1ac03380f30216 0x25ba0b1c99502c6))))) (q (q (q (q (w 0x58c36480c31046 0x3cc4c941638da6 0x25be04782988d93 0x195a4c1c3190ee5) (w 0x864149499381e6 0xb1434b499b8e16 0x267e4cb899d8af2 0x3bc086803b0529)) (q (w 0x103420783a09343 0xa643d582189347 0xec01e80ff0e16 0x3bc08580c3021a) (w 0x1b4c0b18785133e 0x16dc16285a28f0b 0x43448982928f57 0x22d622d88b49227))) (q (q (w 0x16d24cfc45b0959 0x3cc36349a585ea 0x26a6044874c934f 0x26744d5c03d0719) (w 0x42c086801b0f2e 0x268448947978d8e 0x26764d5810c9227 0x3623cbc9a70f2d)) (q (w 0x26e056802b0136 0xb7a4d0c06b0e19 0x26843cb49a78542 0x26b60e088c49343) (w 0x15ee16f857b05c5 0x6c44d7c52d0eda 0x26c64d084e10f2e 0x1db417189a712c5)))) (q (q (q (w 0x13844d882c70a4e 0x13824d0c7971342 0x19224d8c76d05c6 0x7a40f189b3934e) (w 0x1e5c293876d1362 0xb1c4d7476d89c2 0x1e5c0d884e10eda 0x26be09982988edb)) (q (w 0x6fe1718067037e 0x1e5c07f866d01e6 0x14a24d8c70d0d6e 0x26c43cb80670f32) (w 0x4324dac9a10eda 0x24b429449b781d6 0x26d44d0876d1362 0x1db63b689b5136e))) (q (q (w 0x268632482c711f1 0x6fa336c66d0219 0x1ac08580c902c6 0x4343b680cb0f2e) (w 0x32e07987970cda 0x58e15088c505bd 0x15c2065c7990195 0xb8a0dfc5bd058e)) (q (w 0x12e4253466d84f2 0x26c61fd876d897e 0x13843cb81b10af5 0x1e5a4dac2c70196) (w 0xa8417089b5135a 0x19824dac0cb09c2 0x16fc4c689b78512 0x16e44b9844f08a2)))))) (q (q (q (q (q (w 0x19b42e0824b083a 0xb844878413037e 0xb1c065879709c2 0x13843cb81b10af6) (w 0xb822bdc2c70196 0x13842bd85c3054e 0x26822bdc2c70196 0x26d42bd81e303d2)) (q (w 0x15ee06584e10f2e 0x268415089ad05bd 0x1e5c27081e303d2 0x10542b7490f8196) (w 0x15bc1e386869343 0x12e420e84190ada 0x104c0df85750aee 0xa9c15086490cda))) (q (q (w 0x15ec48782e10546 0x32e3cb80cb09c2 0x7ac0a980610391 0x15ee19c82f0837f) (w 0x79e0f681e70c91 0x235c0f6c80b092d 0x202e0ec857e8f2f 0x1cda487c2a705b9)) (q (w 0x12b242ec3fd10ba 0x243a4d6c4650556 0x1bc421e49b584f2 0x26ee20986e49373) (w 0x1a1a4dec0e90715 0x5fc1ec46878996 0x25e4122417f892a 0x1256265858887b3)))) (q (q (q (w 0x90a4dfc26b115d 0x3b446849c184d6 0x270e13382e281db 0x2e44bd49c583d2) (w 0x271e177833c92f7 0x19224e4c0bd09e9 0x25324e5c1f903ea 0x15b24e6c3330676)) (q (w 0x3bc4c449cf882a 0x1be24c4c0c30cae 0xbd41db49d18172 0xa540c8891a93a7) (w 0xafc2e449d58526 0x9ec3f349d78b6e 0x276e0c987ce93b3 0x27760fc81f511f1))) (q (q (w 0x277e0f981f711f1 0x27863e6857b03f9 0xe9a233c46705e1 0x30c49e43a78356) (w 0x1dfe265877e927b 0x6b22aec0110ab9 0xe544a941ad8866 0x278e056884e92a7)) (q (w 0x202a4ccc0c51331 0xafc17c480b899e 0x24d6160893485f3 0x1ee204dc1410135) (w 0xe5c40b49e58992 0x15161ca8544902f 0x209a4f3c2c1036d 0xe543fb4827857e))))) (q (q (q (q (w 0x27a61c987e08fef 0x191a469c37d11a5 0xe5442449eb8582 0x121e26784869093) (w 0xbe2491c00d1245 0x2404d42f989a6 0x279624c89e48137 0x27a24f6c4750a89)) (q (w 0x134c4f549ef88fe 0x27c60d3840a93d7 0x27ce15382a108dd 0x1dd24fac283115d) (w 0x6c43047759056 0x25c06e810090c3 0x107c2da40978566 0x27de13082dc8203))) (q (q (w 0x27e613382611075 0x27ee2fa82f50c29 0x23424fec01b048d 0x5740f640dd81ba) (w 0x236046844c93ff 0x1f82500c06b09f9 0x18a2262c4c50986 0x42a3f0c615078e)) (q (w 0x13c0394a03815e 0xf3627d83cc809f 0x4ba27dc3bd0891 0x912502c94302b6) (w 0x15d2503c497044a 0x28261e283c7092e 0x282e30883c70c49 0x1e3e2e6878f0ba9)))) (q (q (q (w 0x258c007801109ed 0x984506c1e903c6 0x442804a0f8b9a 0x9ac508c00b001e) (w 0x284e0bb81e304c2 0x28562e7877f0bad 0x180250bc0671259 0x91250cc5fd08a2)) (q (w 0x8ec1484a1b8f0a 0x287e0fa89be943b 0x272e4e582c91075 0xa4a510c0850525) (w 0x50c37b8a238b1e 0x9844d34a258542 0x28a620986c7144f 0x9123aac1f90ea9))) (q (q (w 0x7e44e54a2b816e 0x272e514841303ea 0x99c4fc82c90c91 0x104c36382e3101a) (w 0xa424e5c9cb1452 0x84c4bc47f98ff2 0x1dd40ab83a09453 0x28be109888f145b)) (q (w 0x28c62b682c90b49 0x16ba3b6c29b0ed9 0x22aa519c5770592 0x1232234c40708d2) (w 0x10b2455c4c30972 0x84c2368497078a 0x12e445085a90d12 0x1a260e5826b0286))))))))) (q (q (q (q (q (q (q (q (w 0x5c40bd888f126d 0x269c41d49378282 0x12e44508689126e 0xd541c5468984d6) (w 0xddc12182110512 0x2284236849702ea 0xfbc150826b0972 0x22444df82a11076)) (q (w 0x16242d343ef8d12 0x1a2625f84b9082a 0xfbc2d687f31155 0x1a223f9c9cb0d8e) (w 0xb7c4e585a90536 0x72c25c842c8d13 0x1a242d48a31078e 0x16b4455824b0fe6))) (q (q (w 0x28cc4e586c707de 0x22c40b8888e87df 0x1fce1fd84268d13 0x28c641d89f9134d) (w 0x27e251ac1f703e6 0x28de17182e10546 0x11443fc4a35946a 0x27e416c85ad0346)) (q (w 0x11442d547f984d6 0x5c449b888f0b5a 0x28d451b87f90e4e 0x28cc2af88a107de) (w 0xfbe4e584b90d8e 0x157e13580951451 0x1404338845112c1 0x1fe6005800f0022)))) (q (q (q (w 0xe449bca1d0391 0x1fe40f187fc9467 0x157c133826b04c2 0x1a6c1f7455f87de) (w 0x25cc27e469b8546 0x3c008850109ee 0x4409a47fd8016 0x1ff24b9c00b001e)) (q (w 0x99c2af869b083a 0x272c125826104d6 0x81c2ae43ef87de 0x1a6e008812e8abf) (w 0x1ff60e186f7001e 0x187a457c1e3115d 0xb7251ac62308a2 0xa8437b8a37837a))) (q (q (w 0x28e620e85b88def 0x9e451dc1e905b9 0x28fe20e83a0947b 0x3e404880930089) (w 0x3a41c6404581f6 0x24e22789588123 0x26ea07cc0f70531 0x26ee2b880fb9396)) (q (w 0xa642af82ad0529 0xaa4103828e9483 0x7cc0fb855e9487 0x223c0108244948b) (w 0x157c1224a478426 0x90a524c02102aa 0x292e324855f04ca 0x125c0ba879f1365))))) (q (q (q (q (w 0x10543f9856e9367 0xf1425c842307ae 0x1b923f9c17b0396 0x15c20f3c9cb03ce) (w 0x12b42bb81e70fe6 0x5ec52581a90356 0x9ac16e8243040e 0x13d23f9c6e50546)) (q (w 0xa6400d80850072 0x10741eb4a4d8492 0x15da3f9c13f0fe6 0x142c15781e10efe) (w 0x62c01c805d052a 0x13ae275850a949f 0x84452784f500c2 0x26fc2b78563149a))) (q (q (w 0x62c25c81c90832 0x26fe2b884b90d16 0x12fc3bf87330aed 0x15bc1cd85710986) (w 0xa442b6873383fe 0x6ac0e58419083a 0x19142b9814303ce 0x6a40c581e309c2)) (q (w 0x71c3998a4c949f 0x10ac1fc8423038a 0x1dfc2bb87110ae6 0x25427084190ade) (w 0x10b41e385750dca 0x1cce25c856303c2 0xfec25f86f107c5 0x8a42244a518ade)))) (q (q (q (w 0x292e1378a4a94a7 0x12ba52ac1a71089 0x19ec3244a57828a 0x92c4554a5984c2) (w 0x19142b987150aea 0xb82455c26b0546 0xa8c52c88ab0346 0x2942455c2610c92)) (q (w 0x70c2af8a4b12f2 0x106425081830316 0x15b42098571012a 0x25e645586e5083a) (w 0x72238bc7170c89 0x12e438b4a4b949a 0x10642b783fb097e 0x1db238bc4130ae2))) (q (q (w 0x1c14148476d87f6 0x1c5c2b986f10eda 0x104c2b884c3097e 0x10742b684190ade) (w 0x7843bf47058dca 0x13d4030850b0e2f 0x8ec52781c91466 0x158c14882951222)) (q (w 0x10642b784130ae2 0xc543e5476d8dca 0xf241e584d909e2 0x156c2b2823b137e) (w 0x15c42b686e50ad6 0x3d427a41998332 0xa64525815b01ee 0x115c3b681a90332)))))) (q (q (q (q (q (w 0x113c3e9857308aa 0x23144b386490e0a 0x10742b8856d12f2 0x1b941258413012a) (w 0x19220ccc4a11156 0x142a1e4c227055e 0x28cc27a80610e66 0x104c5278571126e)) (q (w 0x62c20e82950ada 0x22ac37282110abe 0xf2e0cc85770792 0xa440c589870c91) (w 0x6642bb83c90796 0x15a20ccc8ab0dca 0x113c4b543c9898a 0x2541258967095e))) (q (q (w 0x15d420e856d078e 0x1b94209857104de 0x7a1e5c19904ce 0x1bc43178569087e) (w 0x7fc109823d0ae6 0x130c25f8a4b0392 0x159c20c817702e6 0x15d420e856d083e)) (q (w 0x1b94209857104de 0x272200fc19904ce 0x92404e83c91332 0xf2c00f8191050e) (w 0x107420f856d0ace 0x6640b982670dca 0x6661a68860803f 0x12bc25888cf08d5)))) (q (q (q (w 0x7e00f80ca8793 0x19143e5831911a5 0x27f21e5c4b10196 0x10743ff4455803a) (w 0x17427544578796 0x5ec0e4801b09ea 0xa9c2b184b9078a 0x91c04388d90ae2)) (q (w 0x19243ff81510486 0x32c1e582ab055e 0x10644dc44d9803e 0x13ae2b984c3097e) (w 0x13c61bb8383018d 0x90c0ff888f09d5 0xabc32487ff02a2 0x113c22b856d0556))) (q (q (w 0x32c00f84d9092e 0x84c46b43cb8796 0xe0c0638245140e 0x7c22bc49706ee) (w 0x11b226cc3cb0196 0x90a236c213040e 0x235c23681431492 0x1364523849706ba)) (q (w 0xf2e1e580cb003e 0x57c0f689cb0dc9 0x5ec336446d82b6 0x1b944e587f30c92) (w 0x12442368243040e 0x22ca26cc0cb003e 0x136420e81c903ce 0x11542368243040e))))) (q (q (q (q (w 0xf2c24880cb003e 0x7c278824683cf 0x1b920f3c1e70196 0x79c248801f1366) (w 0x39c521446d8796 0x7c20989fe89b3 0x32c1e5846d0922 0x3dc27a41e783ce)) (q (w 0x1e5c0ab86488797 0x7c4e582a30542 0x21414c446d8196 0x844317c24509d7) (w 0x79e065801f03ce 0x32c108801f0c5d 0x1c1610882908c5f 0x90c12280210795))) (q (q (w 0xa64317801f0196 0x1db622a84f48e67 0x15c23f9c9b70e65 0x114414d89cb1362) (w 0x15d41e389ba90c3 0x24241e448ab83ce 0x233e0ed850a9167 0x1a2c3f9801f05b9)) (q (w 0x3ec2b884b90ac6 0x106437240fb9156 0x3ec16589b90d17 0x130c25f873303fe) (w 0x32c3f986450ae6 0x7c01c876c81f7 0xf1424447338196 0x57c12380230786)))) (q (q (q (w 0x15d400f84c30972 0x32c07d856d03ce 0xe9431782950796 0x105406587f30c8a) (w 0x109a011c0fb0ada 0xfe420a856d1412 0x243c0e588b3095a 0x81c227801f0972)) (q (w 0x15cc01187150522 0x32c3f981e70c8a 0x20742b440fb8846 0x7240ad8241123a) (w 0x1ccc4598a570ace 0x81c31784c3083e 0x1bc42ba83c70846 0x10742b682910d16))) (q (q (w 0x1c5414a80fb0dca 0x32c32285730046 0x8e4dd87f303ce 0x914010808509e9) (w 0x7c01f828d0486 0x15d207dc0230196 0x15dc2b9846d10c2 0x79c22b8a2e83cf)) (q (w 0x8427a81950ade 0x19240ba87ff048a 0x6940e186e50542 0x90c01180fb0526) (w 0x159a0f3c01f0196 0x65c2b48417098a 0x15b40f3800d017a 0x1b94150864902ae))))))) (q (q (q (q (q (q (w 0xa4c0e1809d034a 0x32c00f8243048a 0x238a0f3c0fb0046 0x272c16e81a3148a) (w 0xf2e14381c30dca 0x8c0f3828705bd 0xbd43ee4457803e 0x6437885690302)) (q (w 0x157c2b68567018a 0x70420e841f13aa 0x115c372818b0326 0x84c14383cb048e) (w 0x7c26180fb03ce 0x91200fc0230196 0x5741214023817a 0x91c0ab855e81f7))) (q (q (w 0xf4c46d41e7848a 0x115e06282468797 0x2682236c2f50acd 0xf4446d44898936) (w 0x96c37f462f84f2 0x1cce15582928dff 0x1db601f80430ef9 0x1f761b080c11255)) (q (w 0x2c00780110a51 0x3c00585028fe7 0x62c48847ff8022 0x440058130903b) (w 0x99c4b9877490c3 0x2c2c148ab84d6 0x16d2469c011001e 0xb7a471c5eb029a)))) (q (q (q (w 0x1443794909854e 0x24de22d84969257 0x19b24b3c4110f79 0x118c3e6496b83f2) (w 0x10143e544638956 0x1542f8446388c6 0x29c04f853292f3 0x14b405085b69343)) (q (w 0x2c27b49a19342 0xb7a4d8c00f0022 0x444b049b3856a 0x26de0a686f292c3) (w 0x26e62e0814d0c25 0xc9a4ddc34d0715 0x29c11b49bf872e 0x6d401889209393))) (q (q (w 0x76416749218372 0x27f63ac829093ab 0x282602c82f5137d 0xb42521c14d0dfd) (w 0x6c0854a45822e 0x293608d82d09497 0x29241234a4f84aa 0x296605c8a0494a3)) (q (w 0x1baa52dc0590de5 0xb0c00f4a5d83ae 0x2986164801e94bf 0x298e23e84830bf9) (w 0x18ae3b5862b0ba1 0x1dae26984d10c41 0x299629b811b0ad9 0x1912533c1ef05c1))))) (q (q (q (q (w 0x112a534c2a3031a 0xd741c24a6b8426 0x2541f8819694db 0x29c60f982e094df) (w 0x15a21e0c1430781 0x244c0854a7380a2 0x62253ac0e11227 0xc60da81b90062)) (q (w 0x19253bc0630fa9 0x394335406581c2 0x298c1cf85f694f3 0xd4c3a64a7b8902) (w 0x18e031810c94fb 0x1f2253ac2a514e9 0x2a0628b8a7f8672 0x2a02541c4130bf5))) (q (q (w 0x2a0608d8533023a 0x1aaa542c4150bf1 0x9dc3554a87856e 0xace1598a869513) (w 0x1aaa543c41b0bcd 0xb7c0f481e30442 0x1e0c2fb4a8b85c2 0x2a3618d87c88f07)) (q (w 0x1a7a547c4d305a9 0x116c2574a918706 0x2a5615c86aa9527 0x1a1254bc40f0bf5) (w 0x9d416f4a99882e 0x2a7602c81ba9537 0x12ba54ac2b51529 0x26842b44a9f88be)))) (q (q (q (w 0x16420885e69543 0x2a960fa85fa9547 0x14ca546ca8d0f49 0x16dc548c2551522) (w 0xe941e14aa78b92 0x14439f4aa9882a 0x7b411287969557 0x8a411384ac83db)) (q (w 0x2ab623885fc895b 0x12ba557c29b0cc9 0x89c1214ab188ca 0x8544534ab38446) (w 0xf1c166857e914f 0x1f2a166c4d108e6 0x1544f34ab58672 0x2ade091854e93cf))) (q (q (w 0x2ae623a847b0c49 0x2902398c1d70e61 0x69415e4abb81d2 0x4ba55ec2930532) (w 0x75c3324abf81ee 0x126c24c86189583 0x2b1617a86369587 0x2b1e311840f0c29)) (q (w 0x19c2564c4831059 0x126c2e14acb81ee 0x120c23f85b8959b 0x1c94476852c959f) (w 0x1c943bb852e91db 0x268405185268eef 0xb042954ad186c2 0x3c4304ad38a5e)))))) (q (q (q (q (q (w 0x20b612b882c90c3 0xa4256ac2570c8d 0x12742f84ad791d6 0x288c1484ad98bda) (w 0x279e0eb89e69447 0x2b6e29082570a21 0x90a56ec55f1445 0xb043394adf825e)) (q (w 0xa7c3114ae18af2 0x12642fe4ae38aa6 0xed617a83b495cb 0x2b9e0a3824b048d) (w 0x1fd2574c18f113d 0x39c53c4aeb8abe 0xb443238ae294f3 0x3c2af873295c7))) (q (q (w 0x3dc07a858295db 0x2b7e0998ade95df 0xb3a557caaf0961 0x8c452d4af18496) (w 0x2bce16182d50463 0x2bd617282e7137d 0x20b256ac4d115a9 0xb406c482d88ea)) (q (w 0x2bde24e8572805b 0x2ab655c8aad0bfd 0x2ae61d0815f0269 0x185a4e7c481139d) (w 0x2b1257cc6230936 0x83c1494ac58906 0x73626f81cc95f7 0x137e2da82570be5)))) (q (q (q (w 0x16da350c6a10c01 0x2bf656785f70902 0x1bd42fb847b0c21 0x2bfe16082d28deb) (w 0x2c062ba84730ad9 0x3c005801109f9 0x181c2f086749607 0xf4c49b46758b1a)) (q (w 0x1c6e38d8290960b 0x2182220c441092d 0x11e42dc4b078346 0x7e42ae4b0988fa) (w 0x17f424e85f89617 0x2c3e15c8468961b 0x25ca588c49d0c39 0x12ba589c2b9056a))) (q (q (w 0x233c2b84b15856a 0x2c5e1168448919f 0x2c662e184770c51 0x2c6e2b7849b0aed) (w 0x7f258ecaad098d 0x158258fc1410286 0xc1440b49cf939e 0xc4618881389643)) (q (w 0x1882591c2a314e1 0x2842592c5bd08ee 0xb7c0f981f704c2 0xbd43074b2785c2) (w 0x2bde57b856e9653 0x157c595c86109e5 0x29c615c8a70965b 0x5c40bd888f11b5))))) (q (q (q (q (w 0x19ba597c2670282 0x27944b0466f84ce 0x17ec23a86209663 0x28445148b309667) (w 0xa5259ac59912e6 0x29842634b3781c2 0xb6e0f982da9673 0x1fda59dc41b0de9)) (q (w 0x50c5874b3d85ea 0x2cfe15188a4961f 0x189a5a0c01b0f01 0x131c588cac31622) (w 0x11061dc84409687 0x203a1b6c36d0785 0x15744554b458a0a 0xefc1b74b4784c2))) (q (q (w 0x5045168800877f 0x22ae13088aa945b 0x9ac51483bd0741 0x2d2610982450f02) (w 0x2cc62cc8b311421 0x2d2e23884730c21 0x24725a6c4790c49 0x279430f4b4f882e)) (q (w 0xc641c64b518c46 0x2d562068b1096a7 0x2d2e5a58b4d0c25 0xf0a512c2071449) (w 0x2d443104b4d82fe 0x99c0a083ca96a3 0x187c23886208797 0x2d6623c860e96af)))) (q (q (q (w 0x2c34d4b5b8c3e 0xae445b469b801e 0x10241ad87bc916f 0xd6e25784b108d6) (w 0x164c1338a470261 0xfc410587b710c2 0xa4c01f8421167e 0x82e15386450426)) (q (w 0x164e1538a550c89 0x2d76008812f1381 0x15fa5afc7b90c4d 0x28d40234b6187f6) (w 0x2d2a51ac61f0c2e 0xef43ba4b63881e 0x1054109888f144a 0x2d9e5888b3896cb))) (q (q (w 0x2da64b086e30b31 0x16625b5cb4b1671 0x18025b6c9610932 0xa8c16d4b6f8932) (w 0x2bae4988aea85b7 0x15a25b8c4170a61 0xc3c56f4b7388f6 0x183c23f85fa96eb)) (q (w 0x2de60d8842096ef 0x250a02dc05b1259 0x213a496cadf02be 0x4ec5a34b7b817e) (w 0x7cc5984b4784ce 0x148402a85f296fb 0x25e64bc851e96ff 0x18aa50dc0c31435)))))))) (q (q (q (q (q (q (q (w 0x2c43ee462b8362 0x1f762418a7a8163 0x254253dc22f15a1 0x118c58749518726) (w 0x281e1328a0695a3 0x2722510c0871441 0x11d424649c98906 0x18be0a0862e961f)) (q (w 0x15fa527c2bf149d 0xb0431a457f899e 0xf2e23183ca8c6b 0xf321f7ca6107dd) (w 0x50c23443a98752 0x11a623b86fe879b 0x1d1a37fc2c10e61 0x4745604731858a))) (q (q (w 0x297608e8a5c8e8f 0xb3a560c2c515a9 0xb140dd4ad58582 0x2e0e1cb84c69703) (w 0x123a5c2c2c50471 0x9ac46d4b8788e6 0x28be0a08a2e9713 0x11251ac4731469)) (q (w 0xb1c4e44045823e 0x2e2e22f88329393 0xed237fc4d10dfd 0x98437b43b588fe) (w 0x2e361648b828def 0x1c2251acaf91469 0x2e40984b8f8186 0x28d43074b91817e)))) (q (q (q (w 0xbbc4454a358c42 0x26ba445c38b06aa 0x234400d89ab1722 0x26be079810d0216) (w 0x2caa5c9c1a710c1 0x2c7c4fb4b2b8aba 0x2dd41c649f7856a 0x2e560d1819696eb)) (q (w 0x26ca4e1c1f71385 0x115436149b384c2 0x42c087803913a2 0xfe42bf4b978186) (w 0x2d9e5568b669733 0x15dc2a089fb0fed 0x2ce424c8417082a 0x10b25b3caad16ce))) (q (q (w 0x2b0c20a8b9b9416 0x147c30f81db098e 0x2ab45308b670c4e 0x17f424c8b1c9587) (w 0x2b0e5308ac30c02 0x1b8e30086e30bf9 0x15043fb841713f5 0x2c4424c840f0aee)) (q (w 0x2c765618aad1672 0xbd45b3c4170be1 0x131c588840f0c22 0x2c742b9853d0fee) (w 0x1b8c5618aad14c2 0x15b2371caad14c2 0x126c28d446d88da 0x76c3bf4b1d8a46))))) (q (q (q (q (w 0x2e7e3a284ae973b 0x65a5d0ca25054e 0x1914149803f14aa 0x2e8e1538a558426) (w 0x21225d2c05512a1 0xfec2bf4849867e 0x2e9e4e8892c8aff 0xb8a5d4c78b0679)) (q (w 0x9a407e810f00ea 0x43c00b802f015e 0xbe33780af01fa 0x1f8203ac03900e1) (w 0x14225d5c48f13ca 0x1f442934bad8232 0x15dc08985588fa3 0x2b0e4d78ac2975f))) (q (q (w 0xb7c170826116f9 0xa845b44b7d9386 0x270c5568b7d0546 0xa8c1508a1096d3) (w 0x29845b48ac296fb 0xa844b04ac3935e 0x190443e4b698546 0x2b0e561837f1763)) (q (w 0x1b8a5d9c2611661 0x20345d982e303f6 0x26bc5308ac30cde 0x1f440898bac83f7) (w 0x234c421887c8dc7 0xa8419989cd06fe 0x27361bf87cc9087 0x19bc17181a91085)))) (q (q (q (w 0x2b0c0fd826905be 0x3c5ae41fb935e 0xa84597855d0016 0x5ec5c4400f8352) (w 0x3c17148438282 0x7ee0fd826b117e 0x1d608780750215 0x10045c9855f09e5)) (q (w 0x2e7a200c4b11166 0x7ec15381fb1366 0x26bc15388be935f 0x68c45541fb83f6) (w 0x10b24d7c2130c8a 0x26bc16f4ac38fc2 0x2cbe0fd89af85c2 0xb645aecb650d11))) (q (q (w 0x2eb659781fb0362 0x84c5dac2a31155 0x7ec5d682e3176f 0x1e2c2864b2f965e) (w 0x6c41d084210cf2 0x190422283888a1b 0xe741bf82ff0786 0x106c0bd89c31752)) (q (w 0xb8c0b888010a1a 0x2cb217fc1fb04ce 0xa9c32282e10346 0x2cbc17f850d9366) (w 0x111444e42ff83f6 0xe741888389067a 0x5c440082151752 0x105c13389c305c6)))))) (q (q (q (q (q (w 0xc4659781fb05fe 0x17bc2f988150bd5 0x184c5bf8950888b 0x1116222848d113b) (w 0x11142ff87830bf5 0x7f445b844f0c96 0x117c4f041fd8362 0x92c0fe81f3095e)) (q (w 0x105420b82df05c2 0x6c459781fb05fe 0x19041fb41fd8622 0x157441584490952) (w 0x7f415c8b1310c2 0x26cc0fd82ff0622 0x20ac3e641fd965e 0x19bc4d1855d05ff))) (q (q (w 0x2cbc4d981fd0dba 0x84409941fb83f6 0x1694228881483fb 0x16ac2d485ad0b5e) (w 0x123c5d58a0a8623 0x12a62288540888b 0x17aa36ec3ef098d 0x16245814783882e)) (q (w 0x16263ff87f90b32 0x2c4414d82a10546 0xa84151883a8ff3 0x1fe620c87f8916f) (w 0x2c0a188c1fb0621 0x284c50786a90cbe 0xb2c16f824b04c2 0x7a43fc81e303d2)))) (q (q (q (w 0xca2188c1fb0622 0x7ec3c58311083a 0x7ec4508bb08623 0x10642bf87fe8cbf) (w 0x7a458181cb141a 0x10744f0c1a90542 0x1aa432f81e916fa 0xc4413482df0542)) (q (w 0x1fe44fc426983f6 0xb8417182a304ce 0x2d42134c1fb04d2 0x104c5184311888a) (w 0x9a440684458cde 0x2d7417141fb83f6 0x223a134c9af176e 0x28a432fc7750dee))) (q (q (w 0x7ec1098269012a 0x104c51687f483f7 0x10341d082131452 0x16945b085a684d3) (w 0x16be2d485ad0b5e 0x1bde5a58b971671 0x1b723fcc1fb1622 0x7ec5888b4b171e)) (q (w 0x16be0e585af0ff2 0x561d9801505d9 0x1622176c78514c1 0xb8c14d82a304ce) (w 0x16bc588875705c2 0x16263c283ee8767 0x16be5cd84991585 0x187c36ec4990c45))))) (q (q (q (q (w 0x26be24c86288ff3 0x1fe237bc6f703f5 0xb8c0e586f70b5e 0x1bde07989128b5f) (w 0x2daa4fcc1190a41 0x28362d782d90dee 0xfdc507c3090ee5 0x28345b681a30356)) (q (w 0x9840fd83b30746 0x7ea1d1c5af04ce 0xa8c59a43b3971e 0xe8c1d98a6105c2) (w 0xe8e2d7826104ce 0x151e2d483c70a8d 0x16942a383b307dd 0xe8e1d187ed0b5a))) (q (q (w 0x84c1d08a250ee9 0x8c460812e8a8f 0x2cfc4558a47111e 0x7ec1d182130a8e) (w 0x56c03389888747 0x1e141088247140a 0x206a2d4c0c31436 0x27845be443f887e)) (q (w 0xb8c15081e90d52 0xfbc1d181b105be 0x2d2c58884c70766 0x28a4109865e8767) (w 0xe8c20c83a10766 0xece40487728747 0x1ee44b043ef869a 0x16262c487ec8b5f)))) (q (q (q (w 0x1dd44b98a69168d 0x28945b280c5017a 0x84c20e8b49145a 0xd341c4465f882a) (w 0x5ec1b681e68f73 0xb8c0d4872702ae 0x270c2d7436d85be 0x6a45cb8a6106da)) (q (w 0x2c4416f82a105c6 0x7ec1d18415074a 0x22dc0fb836c8b5f 0xe942d782e305be) (w 0xdb60fd83a3082a 0x16be29e81130aa9 0x11c440dc77f0c31 0x2cc2455c1cb1686))) (q (q (w 0x2d7c45582e10546 0x2c44133826116a2 0x10541b6858905da 0x7ec32f81fb0746) (w 0xdb61d1841d0746 0x105430d8b9d0a41 0x2df22c4c5ad0c42 0x18a42c48b271386)) (q (w 0xe8c20e836d0746 0x9841768b3086db 0xa842ae42ed972e 0x272c5d982df0fea) (w 0x19bc406844505da 0xdb4207836d03f6 0xdb4207836d04d2 0x10020fdc36d0826))))))) (q (q (q (q (q (q (w 0xb8451382df04ce 0x65a134c1fb054e 0xa4c01f84170b26 0x9a410986450416) (w 0x2baa105c1fb054e 0x1d541e68b2d04c2 0x103452a4269854e 0x7ec153820b04d2)) (q (w 0x9a63fd84b08417 0xa9c1708a271165 0xbb60fd820b0832 0x70c0c588011659) (w 0x84c32283a110c6 0x82c20982ed0832 0x142a105c1fb054e 0x1b8c3e88543023e))) (q (q (w 0xdb65cc84b085db 0xb7c45982670a19 0xe8e4d982a705c2 0xaec17083a70961) (w 0x82c20a83a2879b 0xe8e105840f03f6 0x2e5a200c2110045 0x6f414844458f0a)) (q (w 0x2e1a0dec55f0486 0x97c4f5450d878e 0x223c0e187ce8abb 0x2544c68a290eea) (w 0x18f43c045898426 0x28a456f45938426 0x18f442a465f826a 0xabc576463d8422)))) (q (q (q (w 0x64407c46e3852a 0x2bb23e8c2130f0b 0xbc2371c6e3031a 0x84409847f58cfa) (w 0x150a400c2950526 0x13f2073c0ef01ce 0x22de07b88ab81ea 0xa621a3c3470895)) (q (w 0x174a460c1930422 0x2d2a4c4c5cf093a 0x10c1c649cb8f3a 0x28163f4880113c3) (w 0x200a400c8e91001 0x89447f4803811e 0x23fe4be85c691d3 0x14f2506cae50c01))) (q (q (w 0x1832509c539093a 0x23250dc611093a 0xd64178408d8116 0x28c618289be945b) (w 0xddc079841b0d09 0x29a6415867694ab 0x295420b8ac38742 0x295607986850426)) (q (w 0x2954572c8b90f95 0x29561bb80f30d0a 0x2bae52a80bf0215 0x2bb62b783950bf1) (w 0x107c20b870f15c9 0x29540038aeb0d0a 0xd641aa470f86ee 0x2b9605f870894ab))))) (q (q (q (q (w 0x1a0a575c5050ced 0xfec0d9457f8afe 0x2bb43788ba10d06 0x106c2b683c70dbe) (w 0xe542b886e90d0a 0x1c3c5d185468de3 0x2b94342841b083e 0xf1c1cd81b28a8f)) (q (w 0x17dc2fe85fb07f6 0x151c5d086f10d06 0x1ba420f841b0dbe 0x1a142088aed0e1e) (w 0x2bac34241b395ca 0xabc1b6454795ca 0x22e438786e90f1a 0xe542b881d90ada))) (q (q (w 0x2b9436f86850822 0x7642bf81b3004a 0x1ba41ca85710ada 0x1a142088aed0e1e) (w 0x2b9436f81b3004a 0x1f244a289ea86db 0x1b7c45c85691502 0x1a1438786e9004a)) (q (w 0x151c1b685fb15ca 0x2b940d986850822 0x28a452340258742 0x106c20f80248367) (w 0x1a1420b8ae50d0a 0xd343bd402595ca 0xc6c3a8436d804a 0x15c42ae85268a8f)))) (q (q (q (w 0x15b41cb85ea8aff 0x1bc644387728dbf 0x1dee1b680250e1e 0x94443c32f0ee5) (w 0x92c32e8a34928b 0x56c4cc824703fe 0x1c3c37380c50842 0xe5c2f7465d8dbe)) (q (w 0x251432e4ae58ae2 0xdb61b680250ef6 0x197601280c50e5d 0x1974210806b1325) (w 0x14c21b6c02506da 0x9232ec527072e 0x91a1b6c36d110a 0xe941e1840f02fe))) (q (q (w 0x57c38e82fd069a 0xdb601280c506da 0x292414684030659 0x123a201c0c5048a) (w 0x12dc123872f8496 0x1cbc201477b8982 0x2b9437383c70ef6 0x1eb418484170dbe)) (q (w 0x1c3c26084b70ee6 0x94062836d07de 0x1dcc07987ac8807 0x1034012836d0806) (w 0x961b6841506da 0x2baa1b6c3ff0955 0xe4c2c144038742 0x10821c9c025127a)))))) (q (q (q (q (q (w 0x229c1c980f10d66 0x1c3e20186850742 0x1082397c1910531 0x1b143cd477b8806) (w 0x100c342870f0ef6 0x100e01283a1114e 0x3c43ec470f882e 0xe4e34280b90726)) (q (w 0x9410a84190e81 0x854411879a842b 0x100c38786850726 0xe5c2c14215804a) (w 0xd343db439389ea 0x15dc1cb85f48807 0x100c1d983a08e1f 0xd1a10ac215069a))) (q (q (w 0x26a4063434788be 0xece34288b90f92 0x100e335839509e9 0x1d062fb83950ad9) (w 0x1dee2fd83950ae1 0xece01282150765 0x2052453c0250c79 0x1ba41ca85730e2a)) (q (w 0x1a1420f88a68e2b 0x3d4108886a914f 0x264e1cd87c6928b 0x9420183b3114d) (w 0x100e3a988328767 0xc3c453c0f70719 0xece1d98685061f 0x94098813309e5)))) (q (q (q (w 0x2dc1428ade95cb 0x1b0c0128139027a 0xddc01283b315ca 0x1de448e4ae58766) (w 0x240605e834f1202 0x2b961d9802515ca 0x264a575c36b0711 0x19c43618aeb060a)) (q (w 0x13dc012850309fa 0xecc10a802509f2 0xecc012890115ca 0x264e20b83929203) (w 0x264c05e834f169d 0x240648083b3004a 0xdac3b987fb0f49 0x50c0d7835a9327))) (q (q (w 0x1ef41a287510816 0xc3c4a7899286b7 0x264e10a83b31202 0x24741a2854706b5) (w 0x240418780251326 0xc3c4a783b3042a 0xc3c480435b9202 0x253e18583888a8f)) (q (w 0x17c24c9c36b0ee6 0xe5c2f64ae5872e 0x2b942b94aeb8ade 0x24044c983b295cb) (w 0x1b9c228843a9327 0x264c48e833f06ee 0xd6c38783b3004a 0x1b7c575821515ca))))) (q (q (q (q (w 0x85648088690a8e 0x2e7a1adc4bd07c1 0xece3d28143035e 0x1e941d9863f0815) (w 0xc6443e43e19172 0xfa420544bd85de 0xd3c01e86c287d3 0x262c48e8111071a)) (q (w 0x1e8c10a45478186 0x18fe078838a842b 0x104410a46df94aa 0x1e6c078899c9203) (w 0x3b6342802501da 0xc2c45340f19202 0xcdc3b980f08f37 0x85620d80f1842a))) (q (q (w 0xe4c480c34f0e99 0x253c3de43938f36 0x1a141c98772923b 0xddc3784393804a) (w 0x85610a83928de3 0x8540618025131d 0x96078841b01da 0x942b083970b69)) (q (w 0x1e9437e870e804b 0x1b9c32e831b04b6 0x12dc1bb83790ee6 0x9457286850982) (w 0x3b642087bc804b 0xd6a078c3950ae5 0x9210ac3fb0736 0x1144078435b910e)))) (q (q (q (w 0x92078c6831432 0x216c21d43938836 0x1dec38a85fd042a 0x3c434180250666) (w 0x3c61ad8aed0dd2 0xd6c07883930e81 0x3c420b802481e3 0x3c446f802481e3)) (q (w 0xd6c19983e081e3 0x215a10ac0f1004a 0xcbc0788215082e 0x3b2012c0250666) (w 0x941a683890ef2 0x19dc1a4882e81e3 0x3c60788685004a 0x8dc10aca7b1541))) (q (q (w 0x3c41f7802486b7 0x20d2012c0f11532 0x48c28340f1860a 0xe56060884e8727) (w 0xe5e1b883ef1179 0xf8617783490f79 0x10ee09081250a11 0x4421c9c3930a49)) (q (w 0x49400944b7927e 0x3ac07784fc8983 0x963d180248cbb 0x2b52341c0e30cc1) (w 0x1b408846858536 0xe4a374c0c10dcf 0x11dc2dd43938876 0x131e01284c68dfb)))))))))) (q (q (q (q (q (q (w 0x188a387c7770b61 0x188238ac4cf0992 0x14223a0c4c90996 0x158a284c11d022e) (w 0x1dee2a5852f0226 0x186a417c11b0a49 0x1bf601283a30dfa 0x1d2241ac481098d)) (q (w 0x11cc2e6484183fe 0x76c398484f8baa 0x17ac24085b490b7 0x132c26685d0929f) (w 0x183c24085bc931f 0x267624085109327 0x20ba53dc7150c51 0x11cc307482f822e))) (q (q (w 0x1b6c3b585d09533 0x1dae54c86208db7 0x2a662f984cf0bdd 0x2a8630984cf0c1d) (w 0x175a572c1f70cd9 0x1b5e36b862909a2 0x141a575c62b0efd 0x484091852900b6)) (q (w 0x39c3b8843a95db 0x41c576852509fe 0x149c09085428877 0x43c02f83928a4b) (w 0xe4e369843b0182 0x10ee3bd882f0a49 0x14964a6862b036d 0x1dee2ac81170bad)))) (q (q (q (w 0x29ea417c2c111e5 0x19543b247418e82 0x57c062878091e7 0xfc072813094f7) (w 0x16c2072c645115a 0x2bb64af85cd0e62 0x175a56ac8ed15a9 0x4c24abc98f12ae)) (q (w 0x5342de498f8322 0xeac2454b138c1e 0x144c31589328757 0x150c091850a8917) (w 0x22b401f86449267 0x14262848932964f 0x24ce23b847d0c49 0x24cc2df84710b81))) (q (q (w 0x266405e8130965b 0x941b14b2f8492 0xd9e012836686c7 0xd921b4c02506d1) (w 0x941914365804a 0xc9601283248647 0xc9a190c0250641 0x944f24327804a)) (q (w 0x20a6012882893cb 0x256a3f6c0250fd9 0x943e2495b804a 0xc4601283108f8b) (w 0x7ea1d1c0250745 0x9410541fb804a 0x82e4a88610804b 0x8564d082150ac1))))) (q (q (q (q (w 0x12d4598c0a306cd 0x2ce60a68b84966b 0xc8a59fc3771761 0x2d1e1c48b43860a) (w 0x288259ac2f51669 0x292406380110542 0xf2c2af82451382 0x145a008c26b143e)) (q (w 0x12e40db43cb94e6 0x2c0c26585989383 0x29ce13c8275143f 0x243c1538275113d) (w 0x9d40c586aa9693 0x180448789b51692 0x76411889ea936b 0x2d2614d882e8463))) (q (q (w 0x298a5a7c41d0fd9 0x1bd2499c93306ee 0x2d762078b5186ee 0x2cea5afc1db169d) (w 0xe0c29e4b3b86ee 0x53c17b832496c3 0x6dc0ce84db09c6 0x1994375816b043e)) (q (w 0x18240ec805914b6 0x24cc26184b50b22 0x2cec2f88b5d0c3e 0x87e1d685fd0ae6) (w 0x15cc10f811b16c1 0x87e2618b4f06ee 0x2acc0e5814714b5 0x16ac13588bf05c6)))) (q (q (q (w 0x24cc2df85d3083a 0x15cc59d85f1043e 0xb8c0d4896085ef 0x2cee13589c3117e) (w 0x174a007c2a7001d 0x24cc2df821f117e 0x10b41e28b89054e 0xbdc59d851f16be)) (q (w 0x130c25a821f0ba6 0x2d7430f89330b7e 0xc6c258421f96a2 0x1d259dc2f105ef) (w 0x5fc123892502be 0x24cc2df821f16ba 0xe45d3407596a2 0x5fe135810b021e))) (q (q (w 0x258420487a115fd 0x125c0ab85ab11ae 0x1f2c25a8247124a 0x187c0f08075140e) (w 0x5fc2e9812516ba 0x24cc2df821f16a2 0x21341c1853d0a3e 0x12d428f81e1024a)) (q (w 0x14f45ae861f0986 0x2d440bf85d30706 0xce449985bf043e 0x16c27c40758f96) (w 0x16fc05f80b902ff 0x40a0f0c21f1266 0x155407387d5006a 0x2e427c8107053e)))))) (q (q (w 0x2cea073c29b017e 0xa6c0738627138e 0x2d7430f84b5105e 0x14f40f0851f024a) (w 0x24cc2df8075015e 0x2d442618b4f043e 0x22fc00782e280eb 0x1d42e980e784d6)) (q (w 0x2d4420d89330b7e 0x1d45c78aac80eb 0x2ab2081c9330b7e 0x2d8a0f0c07506f2) (w 0x21f80ea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16616891573866337339903824486547464202),(5,98967590600839),(7,1121502422772408497),(8,616567288468500581928249049240),(9,657604719695413264),(10,160630559239963965466895492805472524238919),(15,10603716638),(17,968375087236792467),(18,1117019164378587264),(22,6789163011584847675537),(23,1085473625350594713),(24,90068884550283068271067174),(27,792727552393306248),(34,136128234229114510654125435729395507666950),(35,36876591452328371157786674),(36,7526978731887322857610),(39,2914801754021549899783),(45,10671497355),(49,96217939001489),(50,113810125070481),(58,136905438978162),(63,7822135645915600584844),(64,954867036932235413),(70,133605830647955),(72,1654941),(73,133605831139445),(74,1859759),(75,869294244556415123),(76,1053937981860438159),(77,6789163014883785252999),(88,968361341193633816),(101,1491007),(104,1135043461982617789),(110,100615985537171),(111,87421711663243),(114,1094478075826249862),(115,16711688375),(118,15705194702),(120,1022428724232855659),(124,11946770571),(125,1040432681274720431),(126,869295344068010120),(127,12416393279),(128,100067302817846),(129,133051578245234),(130,112712559599764),(132,103365502820491),(150,194621209395299),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,14794739135668052885538),(156,92918531571846),(157,95117554827398),(158,99515601338502),(162,136355885244595),(167,10847144912192706764806),(176,1035923583082487942),(177,12953493674),(178,2007244),(191,8928940284290255601778),(196,1342130966025822218),(203,1053937981860438154),(204,133605092352135),(214,1819521877274943506),(217,9298276039463032774791),(222,56826302747962746659504296),(223,788223404620783751),(230,107295856132375647535620130),(233,14094516383),(240,133051175592050),(243,1040432681274671254),(246,623997044361407791257462661287),(253,1135043458492719232),(254,100617327558790),(258,1378164161628233746),(261,8929260022267720097806),(266,963870386419859479),(268,1089971177462849682),(270,752135225852944398),(271,133057081172082),(280,294663884419202946561789394975),(308,139102315454652),(319,1116998273120780440),(320,9150454358654328406168),(321,1116994424628682904),(345,7896075762190894997590),(358,36574286196933771584348221),(365,106115221528721),(374,711654513233231905),(379,16980222140),(380,4169256924873861890073),(381,968389382498336903),(383,133606837862578),(391,1695883),(392,41875712504042078660114793305878282296),(400,5302206534),(401,5302206478),(402,5302173710),(403,43435675926542),(404,112161864024110),(405,139104463184077),(406,1090000867967975594),(408,14228775057),(417,1522279351851835410),(419,1139544310817661106),(424,73450730012249808406995078),(429,4340886313113935565579879809736742),(433,64877025181766),(434,64877025181718),(435,64877025083414),(436,531472590289027094),(438,139104597401805),(441,16711868620),(442,14430077081),(448,16711778457),(457,7932816109807967150113),(458,118208171483271),(459,139104865837271),(462,100616656593031),(464,15705358563),(465,136352395354240),(466,16242262243),(467,15906717873),(468,297137347494716228791800496162),(469,21270142968557059777838713513854697490),(473,139104865894573),(474,3837386685927263756335),(475,4353949574183386660902),(479,8523418197380820164758),(480,1116998273120706712),(484,626472622208523650349258932396),(485,7895918111459421577231),(486,139103925969053),(487,9187528005075795230806),(492,76171477315281164491440278),(496,133606367994062),(500,1080994216388681900),(503,16309379287),(506,1058470720626376858),(512,118209849516179),(513,626470808745980219519321866386),(535,1139516821013364889),(541,864778000343957537),(543,61055882634895298021572658),(544,9187573050425635963059),(546,118209782210623),(554,101167351849095),(555,968375087236694151),(561,16980582641),(563,139104664256693),(564,4464503913093844484121),(566,8486430102296889712670),(579,869261256455757928),(580,1040418383730794526),(581,594269252609342146939411882022),(586,4612235521361185693756),(591,1801508028924444778),(596,9297843626821280489496),(598,139104060121269),(603,64684246680382504472526987),(606,133056813514957),(608,44131105699797613446176793),(610,463918595677085718),(611,70376932425790),(618,8966198589848968142992),(619,282280554021248159845097685010),(620,824258249020907659),(621,14315123789751604543522),(622,14647165183078376472610),(623,9150512902143969075257),(624,105565331374143),(625,3186983),(626,3186987),(629,97867944616083),(630,1761439),(631,3318099),(632,1121483178768482438),(633,139101174382762),(634,711649014735487006),(635,1035908187906162790),(636,1089951383434608754),(637,1099011915244781735),(638,1080944184179867760),(639,702641815480746012),(640,1116972981198831736),(641,1053922586415644778),(642,16309305557),(644,711654512695713825),(646,576527280341049400),(658,594273485620954057568667689002),(660,684627416971264024),(674,531472590288707609),(675,8486470661088258285702),(686,4464621008332886638617),(687,100617327837352),(700,783706608773414958),(701,1736849),(703,594258977035212479503878324254),(705,927821796849270862),(706,7895922621110390145110),(708,1135043461848162479),(709,7896026202252887867535),(711,1053937981860438171),(713,8966153548354129412230),(714,8633877962898730598543),(716,1135006073687965820),(724,968374536943951935),(727,8928926776787827171359),(789,1080969473349263407),(790,9150233644884560453681),(791,9298280542513239957673),(792,14429667475),(793,2287612463763440263185),(794,4722659247634904252433),(795,4353895526037841174575),(796,100615985414279),(797,105565331505215),(798,8486326528305781694598),(799,14094164107),(800,1736907),(801,3800308532600855978026),(802,133603280740522),(803,38689795484596856347287584),(804,810742502202261534),(805,136354878636151),(806,6752292044734167334958),(807,136353804632183),(808,136354878374007),(809,13557162123),(810,133602676392070),(811,968374535870169230),(812,1135043461982617785),(813,4169256928722152669222),(814,1080951332146298992),(815,76171477315257522508087430),(816,154),(817,1139547611231568050),(818,4722659249833994616863),(819,128657021845651),(820,118208171548814),(821,963850593868234838),(822,136902151110825),(823,132504104657065),(824,1134987379708313724),(825,864771402066083904),(826,594245071879327059109264850984),(827,1736911),(828,1695897),(829,16980123821),(830,13893214362),(831,105558351282222),(832,6825826766117115674646),(833,1302685),(834,6973445756352400326703),(835,68727060914280),(836,8966153548904489427118),(837,129205502459967),(838,1736914),(839,1135043459901522039),(840,1117005969500332110),(841,963875885588340800),(842,963870386419589150),(843,819735405792378934),(844,139102516641946),(845,98967590600871),(846,139101174358189),(847,9150548936445525671993),(848,1135024766056366199),(849,7896075762191498395694),(850,13892837515),(851,869298644347723900),(852,9298028306845622304814),(853,963869287847886934),(854,1117010365936230430),(855,12215066743),(856,1116992773750186014),(857,96217939001483),(858,16980541613),(859,10671562899),(860,139101174382746),(861,103366039658635),(862,11946680459),(863,10671538318),(864,716150965162065966),(865,824241204979908742),(866,96217938968715),(867,100067236364351),(868,118209245339783),(869,1117025761380720704),(870,1116998272918937664),(871,1089988770453708864),(872,1139547611231699122),(873,14429708435),(874,1134993976173994014),(875,138555109671041),(876,138546787516494),(877,136355549544577),(878,1135039055748030576),(879,1089988768239337611),(880,14094557323),(881,1139511322314227851),(882,105564794503231),(883,932332544376094855),(884,968387730009702535),(885,4722659247634971361311),(886,64685132119574646190424078),(887,7896071219552027410454),(888,16980525271),(889,216198623187427342),(890,133056343752823),(891,1540255),(892,101167351906451),(893,101167351931027),(894,9150639008984205287530),(895,4464404830053214715921),(896,4611978786491785805853),(897,14430134476),(898,103366375325843),(899,7121289923269847498766),(900,1302678),(901,12416622746),(902,1302670),(903,9150449851754151936057),(904,1139547611231699127),(905,2170465435547780508135207559380998),(906,138554572284025),(907,563012083009462289),(908,9150639008432972570679),(909,56825785946331477040218134),(910,1040449725516931207),(911,35665710034614558912618518),(912,6604465837232668205078),(913,6973445756352803045408),(914,1116976274834137143),(915,8855306451275415355536),(916,1720479),(917,35667111987164711735386134),(918,4722911483303528161305),(919,97868280184971),(920,463901001410535438),(921,139100369076378),(922,76469280984065059636838432),(923,139104597450987),(924,7084261359569871495198),(925,130300718751792),(926,94018915745931),(927,4169243409676597600270),(928,138555110064257),(929,14430060691),(930,136355885498548),(931,4722659249833927499793),(932,4353683833214512390169),(933,36574359754197344811474969),(934,1720467),(935,16980476085),(936,1139547061408858324),(937,1103514963975757970),(938,1085473625686335657),(939,12953493680),(940,6604465837232668205094),(941,6973445756352802979872),(942,11946770591),(943,1103452285571088440),(944,932332543839166510),(945,129206710821018),(946,1053940181017772170),(947,16980541633),(948,1080959577744744497),(949,1117024664419229808),(950,133605092581515),(951,864778550032515136),(952,87421510361227),(953,1761484),(954,9298276039463032750258),(955,1116998270905163831),(956,14430101707),(957,9298023790048297885727),(958,133605092835482),(959,68727060914224),(960,133602945056918),(961,129208052138062),(962,11946811531),(963,118211594215559),(964,1654943),(965,136353804820632),(966,1139542662825214124),(967,74961887183142420008665136),(968,4169243409676329164814),(969,529881862313000388621442007054),(970,10336002195),(971,623997044361407791257462669479),(972,1302675),(973,1679499),(974,133602945089690),(975,12953518253),(977,159),(978,139104865894636),(979,58337459774754462762958956),(980,139104933011671),(981,963870387493060671),(982,15772262554),(983,553978492321464352),(984,6715263390866586460175),(985,4353683833214512390166),(986,67625804251158),(987,133605831098551),(988,16309215434),(989,1099011915513651410),(990,128656954998988),(991,1053955024693346458),(992,4464404833902378024992),(993,12617924767),(994,549504033309073470),(995,563012083009732682),(996,1671321),(997,2040012),(998,1974484),(999,16443154602),(1000,133602945130635),(1001,134156727894199),(1002,10671595662),(1003,11409768509),(1004,1094503914349478027),(1005,106115221495953),(1006,1058470721364090935),(1007,139101174431901),(1008,9298276032309361516649),(1009,824251651682672790),(1010,869296444452053116),(1011,12953518237),(1012,12617859231),(1013,544997684231815238),(1014,11677450286),(1015,4538191809097435963421),(1016,6825871834553210798184),(1017,810742502202212376),(1018,14228775066),(1019,531472589483401241),(1020,1135040163111460976),(1021,15906521293),(1022,58337423092961339440947334),(1023,1053941280395296874),(1024,846777347004907654),(1025,116010826260627),(1026,1121502422369616022),(1027,626436349969273613564577775648),(1028,15772303565),(1029,4464621031976145002543),(1030,16174817453),(1031,9298276039463033012434),(1032,38688024583653881836445721),(1033,38690090632502035968401433),(1034,66528239034471),(1035,43435675607057),(1036,43435407171601),(1037,8929278042715355750448),(1038,103365838479507),(1039,139104530301141),(1040,98416962257043),(1041,10671538315),(1042,4464404833902377828377),(1043,4722659247085215547417),(1044,576527828351696951),(1045,133605831123122),(1046,4464503914743112024095),(1047,4722875425365692899360),(1048,38690090632502035968426009),(1049,1139544862251368652),(1050,576527829425438775),(1051,87421711712395),(1052,1022417731398590602),(1053,810743601982406702),(1054,76473265530324576801062944),(1055,1094475876803010707),(1056,6604465833934066016281),(1057,76171514204247570341306537),(1058,16980476097),(1059,16309215437),(1060,63775559882627147557494809),(1061,139104933011661),(1063,1117019164310954048),(1064,132505245696204),(1065,6825858292964244324381),(1066,100616455241875),(1067,1139547611030438092),(1068,1720395),(1069,4169428061659701846030),(1070,139104396075189),(1071,716158662750707852),(1072,98967590625448),(1073,1139544311555596466),(1074,1040449725516685447),(1075,15771844747),(1076,1925259),(1077,9335106441478050889866),(1078,139101174317210),(1079,1139544310549020826),(1080,12617924765),(1081,1089975025887764626),(1082,8929043885225304866962),(1083,1089971176791556242),(1084,139104060072091),(1085,139104530219189),(1086,133055269994698),(1087,133056679297229),(1088,8929278091650200658094),(1089,129205569691802),(1090,1974487),(1091,1761487),(1092,1139547061408899277),(1093,73148646126795141430788234),(1094,8929278091650200617164),(1095,133603012305062),(1096,1121502422705299632),(1097,139104597450957),(1098,1654867),(1099,136902151110809),(1100,16980467885),(1101,16980582581),(1102,614087780320883600218724622383),(1103,1089974476131958954),(1104,117109666349102),(1105,139101979771053),(1106,1094503914685259949),(1107,1654923),(1108,1139547059328016557),(1109,1080949131982192752),(1110,133603280740506),(1111,106115221545133),(1112,8966153548904489402536),(1113,626472622208523650349258932401),(1114,9335174031207529062573),(1115,131951798304880),(1116,133055269953741),(1117,869295892817059974),(1118,1139547061408850132),(1119,136902151209143),(1120,1058446529491320979),(1121,133604757094517),(1122,12416622762),(1123,14094409907),(1124,797229502619000966),(1125,139101979893948),(1126,1941716),(1127,8855148803289835233310),(1128,100615985512595),(1129,927840490828922958),(1130,15705161932),(1132,2040049),(1133,9298280542513306992820),(1134,2040050),(1135,2040015),(1136,1121523863249158325),(1137,8486430115490425069607),(1138,846778445308567692),(1139,116009685147786),(1140,16980025523),(1141,770149624362426382),(1142,1116992773347090489),(1143,129204563075226),(1144,129204562903179),(1145,8966171557803494293638),(1146,38688024583653881299591197),(1147,12148097178),(1148,819754099772031030),(1149,16980476061),(1150,87421443268750),(1151,8486466157489234174016),(1152,1761427),(1153,133603280724138),(1154,106114684625049),(1155,106115490029721),(1156,16980123832),(1157,16979992749),(1158,136905506963637),(1159,139101174431920),(1160,12617859219),(1161,12617769114),(1162,9298023808193931870364),(1163,9298023808193931911324),(1164,824252201505603735),(1165,98416425255046),(1166,128656954998923),(1167,133605831139506),(1168,1115127104774152607910333941118177508008804358),(1169,1089971177127100555),(1170,1040432681274695830),(1171,968391031765778567),(1172,8929093426470473384082),(1173,216198623187427345),(1174,8523224525001234464906),(1175,11031603344631304355874),(1176,132504104665261),(1177,16241319991),(1178,508942495175229454),(1179,1139547611231748280),(1180,116009148244110),(1181,13557293213),(1182,824246153117778006),(1183,963870386017198219),(1184,824257148771033226),(1185,828762947891486858),(1186,9335106444226829901962),(1187,4501523527323087593514),(1188,1139547611231772898),(1189,711647911263723535),(1190,927828394320977935),(1191,1035941176207663182),(1192,56630687948814),(1193,47834259185695),(1194,10671595670),(1195,138554572800129),(1196,134156727894231),(1197,72544035606954758604668942),(1198,7600923311624432263215),(1199,7600923336362504347663),(1200,1089970077414260850),(1201,869293696008708231),(1202,7121253958802984001682),(1203,132506856341708),(1204,833262149740863630),(1205,136905372475561),(1206,103365972697247),(1207,116009886498963),(1208,864790096045736000),(1209,124806650757288),(1210,105564861235264),(1211,824256600088977543),(1212,8929151952371149299727),(1213,100616455315603),(1214,8486466149785069477952),(1215,788217356300238983),(1216,9335142472474495918250),(1217,15906562251),(1218,139100838797483),(1219,139100838895797),(1220,1089999765570019392),(1221,968374535870177414),(1222,134156727500975),(1223,96218744242310),(1224,968389380350853254),(1225,1080990366620901488),(1226,118209245438111),(1227,7932924197847889428614),(1228,968374537145409671),(1229,8929070910122409279634),(1230,819734305005428752),(1231,1139547611231781052),(1232,963870386016215063),(1233,1974499),(1234,7600878270131204579382),(1235,12953518261),(1236,1237139),(1237,10335936651),(1238,139104932954293),(1239,1135043453794582643),(1240,1035926881885814886),(1241,139101174423733),(1242,5050919218972932671962930429788246),(1243,3800277003555106447374),(1244,9150620988537844391975),(1245,16309215386),(1246,1720477),(1247,355825057190371342),(1248,580990743364321294),(1249,106115154387089),(1250,106115154436265),(1251,131955691208848),(1252,391843957598109727),(1253,9150620989090956525687),(1254,1974425),(1255,1058445978594369566),(1256,101167351980179),(1257,35667554911710304667295782),(1258,38689795484596856615796783),(1259,963875885588070463),(1260,136902150955161),(1261,134705946468527),(1262,8892199938323725557814),(1263,7121262966551994310710),(1264,11476877451),(1265,87421443252359),(1266,68727597850686),(1267,355820107844632593),(1268,531481386717667350),(1269,508942495779250208),(1270,544983389170819097),(1271,56630687948822),(1272,1080994218401956011),(1273,1117027411990945981),(1274,9150454355355390812312),(1275,76473413397076021429518480),(1276,9150233644879191466009),(1277,9298194954321929101383),(1278,56825785946331477107466278),(1279,75264635363083714307678375),(1280,72542006253456163523870832),(1281,100615985512601),(1282,846777345931165830),(1284,3800421135787424604191),(1285,9150675058121249792105),(1286,1135040161366630486),(1287,15772344523),(1288,1116991675178483832),(1289,1089999762885664792),(1290,9298212961023118802992),(1291,11745353867),(1292,9298249001915302977622),(1293,1089999768120156262),(1294,846778447053537447),(1295,9298239976027773534337),(1296,12617703571),(1297,1053945678844510380),(1298,1053948427959181486),(1299,12953510069),(1300,9298276039463032791223),(1301,968375087236792473),(1302,1728716),(1303,76171477315285562605101225),(1304,914274159763382286),(1305,465521374342761220692191174795),(1306,623996742129952889802278699058),(1307,7121289990348647784615),(1308,100067303014454),(1309,869298094524981417),(1310,1121502422705234089),(1311,15705333935),(1312,824252201572737178),(1313,299617156619161784526542594073),(1314,38688024583653881836462109),(1315,133603012305031),(1316,828762948294205575),(1317,87421510344839),(1318,38688024583653881836462105),(1319,4722659249834464370713),(1320,828762948294066311),(1321,1094498966681591986),(1322,133055269986450),(1323,1139547059328090291),(1324,6789226074074862772362),(1325,355810761995763743),(1326,4722659247634904244241),(1327,10603733055),(1328,10603716655),(1329,133055269232695),(1330,8486213926217247629345),(1331,106115489980561),(1332,133605831073970),(1333,134156727763127),(1334,136355885269144),(1335,124806113878154),(1336,139101174341777),(1337,76171514195240371220742273),(1338,12953313437),(1339,96217939026065),(1340,963856642323038294),(1341,1094501717473943687),(1342,1990803),(1343,1253521),(1344,963817603619627039),(1345,117659489140822),(1346,127007955173462),(1347,127007955009614),(1348,64684652625860011387723862),(1349,7896075761641877528662),(1350,139104865894553),(1351,4169256928722756698144),(1352,64684615718809380858568759),(1353,139104933011644),(1354,9335016377732847435862),(1355,127007955222614),(1356,1117024662808698958),(1357,136902151209141),(1358,2914864812664348262431),(1359,139104530112700),(1360,1117024664419311718),(1361,8892294461130415529999),(1362,7896075755594160406614),(1363,963875885588070457),(1364,1089998668676251814),(1365,4169243409676597714961),(1366,136355683942519),(1367,76473265530324575861342239),(1368,139104932561077),(1369,103916131229862),(1370,2039953),(1371,7895909072372920229905),(1372,8634098644228005576842),(1373,100616723824797),(1374,9298023803246062305434),(1375,91819623989382),(1376,4464621008333423632416),(1377,1094503367748214962),(1378,3800470679781707800623),(1379,138546787516518),(1380,391843957598208031),(1381,1134992328047509628),(1382,1135007169910759478),(1383,126456051982423),(1384,1139543762806513837),(1385,864786796167815192),(1386,614073271218727776875576688687),(1387,6936777446536545427470),(1388,1089999766509543502),(1389,9150404794861318774800),(1390,8633923003843008102568),(1391,828762946549137542),(1392,7084333430913241235519),(1393,5111761478491907553588130760482848),(1394,136902151053457),(1395,100615380738087),(1396,8929282580954163347629),(1397,72542633375189128352456751),(1398,569514684835354546158457716783),(1399,113260100632654),(1400,6825871803763126665264),(1401,2596443082875446996613553537155103),(1402,43435205845006),(1403,1089999763288317982),(1404,1135039063197180016),(1405,133603280724122),(1406,126458199982199),(1407,4722659249833994739744),(1408,1117019162029252638),(1409,1080962878159519856),(1410,9335174031211085889705),(1411,98967926169768),(1412,126456051982451),(1413,8892199937224146821292),(1414,1089999767046414422),(1415,576527280542244920),(1416,138554707361915),(1417,8855473083357954695207),(1418,139104597057717),(1419,1094498966950027442),(1420,1135043457754038391),(1421,1135035759562022942),(1422,1135035758622498832),(1423,1080963428250927248),(1424,111605732073489),(1425,12953428113),(1426,1117024661198004336),(1427,133603280740491),(1428,8855473044873370263623),(1429,1139516820677820584),(1430,136355683680375),(1431,64986515114354248252702858),(1432,531472589483597849),(1433,1117024663345487984),(1434,4759723889612741337113),(1435,103365502820509),(1436,4353895502396998934550),(1438,4353895519991131004953),(1439,16712089812),(1440,1094475325906215047),(1441,13623746574),(1442,1135043461848514770),(1443,14093508622),(1444,6973445782741283364896),(1445,136355684073591),(1446,8855477611152610369702),(1447,15502655534),(1449,15906480282),(1450,138554707419259),(1451,1117025764601946224),(1452,1080990362393010288),(1453,1090003066655006832),(1459,133056678477902),(1460,1089977225380692082),(1463,1135024762096869462),(1464,129202817450008),(1465,963857189662777374),(1466,7637780809462840443014),(1467,1080990368768385136),(1468,1080992568866095151),(1469,100615985438855),(1470,1116998823144915064),(1472,247723820847513614),(1473,4722915986900672561183),(1474,4353679326865904680982),(1477,9335147007963584700620),(1478,4722915986900672438303),(1480,824252750724522122),(1481,130304208887976),(1482,1053939631262097546),(1487,1139547061408465076),(1490,463918595676954641),(1495,9297870667660967288857),(1496,16242098388),(1498,76171292622640105196544178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573949,get4 s2573949 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573949 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d2c26189eb169d 0x97c08185730236 0x16fc25a83a30ba6 0x14f403a86251266) (w 0x1d610f861f03c2 0x187a011c2090045 0x24640e441038826 0x31a0f0c19101ee)) (q (w 0xea2063c007001a 0x2b9c0dc416f82de 0x87e31786108413 0xea605680a909f1) (w 0x25823d0c1f712c1 0x2582426c27704e6 0x1e84171402d805a 0x235e26584c68f43))) (q (q (w 0x26f2499c4cf098d 0x1fa503c57b06b2 0xdc4573c31d01c6 0x14f408c85730ee6) (w 0x12259dca070a3e 0xe141af883701c6 0x14f408c85730f16 0x12659d8a070a3e)) (q (w 0x2b9a071c32d0c31 0x4642b987cb06fa 0x124503851f0a7a 0x15ec1ac87288093) (w 0x147c2d7857306bf 0x14f40248555023e 0x16be13a89a68093 0x2da24d3c9cd0091)))) (q (q (q (w 0x1dfc0714a07827e 0x19045cf861f0c4e 0x72c13d814306fe 0x269c02481a30356) (w 0x38e3cf8a0705c2 0x21cc478c0ef11e1 0x38c42682df0152 0x206c02483a9015e)) (q (w 0x213417181cb0c4e 0x269c30f804901c6 0x1241c18049151a 0x36400b88c88153) (w 0x36200bc9610456 0x5c0a081790102 0x2a4087810b06fe 0x38c42682e305be))) (q (q (w 0x1f9c2aa40178092 0x15cc0fb851f022a 0xb7c5b482e3002e 0x147c08a85548103) (w 0x213416c81f3020a 0x2a602480d70f92 0x155408a8a7f0a3d 0x15cc05482e1056e)) (q (w 0x124040884d002e 0x12618d832c802f 0x217a040c87f1621 0x155408e8573063a) (w 0x1f2453f851f0246 0x155407080170ba6 0x147c08e85730246 0x2a600b85d314fe))))) (q (q (q (q (w 0x147c08d8a770ae5 0x14f40908555024a 0x38e00b85d30152 0x16ac0ec833b0c3d) (w 0x14f4092851f01c6 0x38e00b85d30152 0x1f2c3d284d30e75 0x147c19c833b0c3e)) (q (w 0x174c054853d024a 0x1054505422b802e 0x1f2c3bf842d0c32 0x147c19c833b0c3e) (w 0x1334054853d024a 0x8ac31380170ba6 0xfcc14c401781c6 0x12cc39a8b0e8153))) (q (q (w 0x201a071c25f097e 0x1fb2115c4bf0966 0xb043e242b78832 0xea65188388865b) (w 0x174a266c059137d 0xb3a2aac2c10ece 0x189429e829b04be 0x7641be837f095e)) (q (w 0x15561ae855509a6 0x187c39b835912cd 0x1556177835d0aaa 0x7ea39ac29f105d) (w 0x298455541fb8706 0x2543db4737820e 0x10744a885cc8e77 0x29844f7867e8f8b)))) (q (q (q (w 0x3fc29780a10b9a 0xcfc53540a18ac6 0x13ae10884ea900f 0x1b9240dc41d12f9) (w 0xa34445485f883e 0x130c37748c98422 0x1b9442f85c71036 0x14c3e246ef813a)) (q (w 0x1bbc12347c58a26 0x1bbe27086e502a2 0x14c1918305114d 0x171c2b181eb0a26) (w 0x10fa029c6e5083e 0x17341cd84c3097e 0x14c0e4803d083a 0x19cc34585cf0322))) (q (q (w 0x174c12181ff0802 0x54412380c5111e 0x14e27086ef0dca 0x90448b89ab0391) (w 0x2aec14c86e31002 0x1c02984e101ee 0x7220f5c6e50322 0x17544d5841313fe)) (q (w 0xe6c21e844f08a2 0x175c48b84190b9e 0x3dc3718a411002 0x173400384c3097e) (w 0x7ac12281ff124a 0x138437281910ba6 0x84c07c41eb80a6 0x1b940c881eb01f3)))))) (q (q (q (q (q (w 0x23041d041eb89c2 0x57447380850f6e 0x10f6523888f0ce6 0x10fe20080c50ce5) (w 0x19ca345c24709c1 0x7ac345815b0df2 0x1f12345c4e10dca 0x157c46481c903ca)) (q (w 0x6c20c85c90ac6 0xc7c4d4867302b6 0x56c12186e509c2 0x10f421f89a90ce6) (w 0x138437281eb0d16 0x14e530867f00a6 0x9140ad8211025d 0x28402941e5848e))) (q (q (w 0x25d2050c6e5083a 0x130c25c848f078e 0x1754029824b0dca 0x173405085c906ee) (w 0x194a029c6e5083a 0x26ac33940a1807a 0x14c05f876f1352 0x2fc3b7810d0196)) (q (w 0x201a0f5c0530196 0x26ac099443d889e 0x28140d282990422 0xa1c124443f81e6) (w 0x194e137824489c3 0x14c07981eb0215 0x255c46c86d680a7 0x1a2e218887e83d7)))) (q (q (q (w 0x1b6a36bc8c5113d 0x229a372c41111be 0x2142377c1970086 0x1f341ac83370dca) (w 0x14bc05185b08dcb 0x1c3e476870e8df3 0x1dbe37288dd0db5 0xbc23e2c3b90741)) (q (w 0x1b9436d837d1096 0x1b8a0f5c76f03d6 0x127426346db81de 0x1dbe23f84c68dcb) (w 0x131a403ca5f00a5 0x18ec3f6481b83d6 0x212e08d88268c77 0x171a42fc2571391))) (q (q (w 0x132c2fa48c189be 0x228e15788a29193 0xab416881170a99 0x201c263454d8536) (w 0x99c51d48dd83d6 0x245c0de82dc922f 0x2adc2e441bd915e 0x14ca48bc2a10552)) (q (w 0x48c08f85c9120e 0x24965408568920f 0x1adc4f1805b0cd5 0x289c35549578ad2) (w 0x1bda4b3cb231386 0x3a438549758542 0x25d42b481130a9e 0xa8416f82730a66))))) (q (q (q (q (w 0x279422585fc92eb 0x19ac044857b06ba 0x42c3b8805f1236 0x17fc4b380cb021a) (w 0x44c2b482a70c02 0xb84152854f0cda 0x7dc17182770a66 0x259e59189750d56)) (q (w 0x12c335805f00ed 0x1e2c4b380ef01d6 0x153c29981130ad2 0xb8c152827702fa) (w 0x1aac0fb866d05c2 0x14ca025cb2312ea 0x1724090811712ae 0xa6c56a40778096))) (q (q (w 0x7643358a210b46 0x168c02f893d0f96 0x1f543b889550672 0xcec2fd8a7714fe) (w 0x153c02585c903d6 0x12c2e4892500ee 0x1724070892482fb 0x12c03b854f02fa)) (q (w 0x1de05689548097 0xc7415288e50fcd 0x4742e4817d8f92 0x12c28b80770ad2) (w 0x15a4056870880ef 0x145c03b854f022a 0x292c3ea40778096 0x133c55240e181c2)))) (q (q (q (w 0xc762ff83a30d56 0x4642a780e10ad1 0x145c03b8533023e 0x271c03f40778096) (w 0x37c01c803500d2 0x47c2a780dd0cd6 0x12c28b80fd0a66 0xb8c0bc866f00ee)) (q (w 0x5f4299403584ce 0x15a408a81190a9e 0xd60258517006a 0xbc1c1874103f5) (w 0x45408f85690a66 0xd41598a950a9e 0xc72017c04b0a2e 0xb7c45f826704c2))) (q (q (w 0x227a017c02f05c2 0x9d43558b07116a 0x133c26585ff0c02 0x2cdc2b4403582ee) (w 0x2c1c08f81190a9e 0x145c13d82750a66 0xb8416f81770096 0x1adc084866a80d3)) (q (w 0x29e414a407f80ee 0x1fc2b481150a9e 0x12c28b8281160e 0xb7c0bb802f00ee) (w 0x322034c06905c2 0x29e42b4810b012e 0x241c299854f0232 0x145c16f806904e6))))))) (q (q (q (q (q (q (w 0xbe01780770096 0x17ec3bf87ad0bf1 0x72c0fc87c901de 0x14cc35b89050cd6) (w 0x180408a811f0ad2 0xa8c153854f0d56 0x145c01782a5122e 0x20da017c0770096)) (q (w 0x1adc085866b01a6 0x14cc2a7856914f2 0x17240928123023a 0x12c28b8077005e) (w 0x12e4f585c8805f 0x267a034c22711c1 0xfe41fd8601055e 0x2a1c25a8af280ef))) (q (q (w 0x1fe2db8afd005e 0x25e0cb8099096d 0x34e03f89130ad1 0x130c25a802f0eb5) (w 0x37407980d281bb 0x1aaa03fc07f0ad2 0xfec03b8601135a 0xf3c213807787f2)) (q (w 0x2d3a069c3c507a2 0x1fe57e84c300fe 0x1a8422783fb0f4d 0x12d413c8937092e) (w 0x193c20785fb0976 0x16dc531807f0b92 0x1dc215407f95fa 0x12d420785fb00fe)))) (q (q (q (w 0x16dc531864f15fa 0xa8415186aa80ff 0x12d4069807e81bb 0x298c240864f15fa) (w 0x1fe57e8a850b6e 0x17ec0ec866d0b91 0x72c26187ed081e 0x107457e864f00fe)) (q (w 0xd4c09840d395fa 0x38620e8afc81bf 0x76c2e48b230a2d 0x3843f6807f03b2) (w 0x2bf43558a970986 0x1a451140fd81a6 0x1a61078143079e 0x172406e827505b9))) (q (q (w 0x24343ee806903b2 0x34c07087ed01fa 0x298c240807f0396 0x1a62db84c30c9e) (w 0x60c300849b07c5 0x83c22e8291095e 0xe7c2fc80770732 0x131a03bc141121a)) (q (w 0x34e300807f8936 0xa8415581eb13ae 0x24341cf85f900ee 0xabc069407780d2) (w 0xa8c0f585f90d56 0x126c24a40d3827e 0xa9c24b8601089e 0x1722070c29b04f2))))) (q (q (q (q (w 0xf4407081eb105e 0x10542fc80d30d56 0xa6c20e87ab0b46 0x1de03b8069005e) (w 0x235a069ca930c01 0x1eac03480e18936 0x16dc10a823481fb 0x3f4069410980d2)) (q (w 0x107420a80770bf2 0x34e03484c680ef 0x126c03b85ff099e 0x3f630080cb0bf2) (w 0x6dc0cb81cb13e9 0x13cc1498183007e 0x14cc12d874903fe 0xa9c2ff80690b6e))) (q (q (w 0x1cda0bec5690b46 0x76c263842b07ba 0x8a433d86aa83f7 0xb8416f84af02ee) (w 0x168a07ec0fd054e 0x1724017841d13d6 0x105403b80fd0d3e 0x3f60ec884a80ef)) (q (w 0x432159c0dd05bd 0xc7647e89e30b0a 0x131a159c1f70565 0xacc17143cf961a) (w 0x117615386008567 0x168c159870d0795 0x209c2994495809a 0x1542f38679096f)))) (q (q (q (w 0x7640f5802f0a2e 0xc7425b454f8b92 0xcd42f3431d805e 0x153c18e856900b2) (w 0x12540f585c903b2 0xc762d185b7009a 0x16dc2e481d90e61 0xcd618e82b30b46)) (q (w 0x7ac265845d05bd 0xc7419a879288bb 0x168c3d585b7029a 0xcd624c84c6863b) (w 0x1dc2fe87ab00d2 0x117622e831d0bee 0x131a24ac415079d 0x23ac44f44b7941a))) (q (q (w 0x180448782a7163e 0x145c1e581db08ba 0x1e8c2d187ab0846 0xacc18e85f700ee) (w 0x117601789ea8567 0x12522a7c08f0431 0xacc0f587ab00d2 0xace18e85f700ee)) (q (w 0xacc125845d0b45 0x117659187e4863b 0x1e4224ac9850dad 0x128422e85170796) (w 0x1dc2fb814d06b6 0x168c3d580690b6e 0xc742e482b30496 0x105c377435b820e)))))) (q (q (q (q (q (w 0xf2e2d180590bce 0x1c1a22ec1cb05c1 0x168c3d582830796 0xacc1ad86d70306) (w 0xa0e18e85c9054e 0x9e413a8b0705c1 0xacc1ad86d70506 0x9d618e85c9054e)) (q (w 0xd6c13a84950fc9 0x172415384a10566 0xa9c37b4275863a 0x9d42b4831d0b92) (w 0xa0e1398a8884eb 0x5342fb8077096d 0x168c3d580690b6e 0xc7613a86010996))) (q (q (w 0xc742d187ab0369 0x1a44fe85b6836b 0xc74159824b0f56 0x6d622e81b50306) (w 0x8dc04e87090429 0x92c3d580690b6e 0xacc0da82a30506 0x1dc4f285fc8507)) (q (w 0x17fc141814d0bee 0x6d416c80dd0cda 0xacc2d187ab0b6e 0x92c02582750c02) (w 0x12e01785a30566 0xb540ef81dd0755 0x1ec36885ff078e 0x18042fe802f03fe)))) (q (q (q (w 0x17dc2fc83a10936 0x131c11982370832 0x113c16685fe80f7 0x2a4403d41b587f2) (w 0x1a42db85fd00ee 0x17244eb81eb0096 0x77620c804a80f7 0x1ec2188419079d)) (q (w 0x1a402581eb13ae 0x17e424e80d280f7 0x26d401a82de84eb 0x133c30085ff054e) (w 0x9d201ac04b0996 0x1ec21880350196 0x386070860084eb 0x32c2fc8069054e))) (q (q (w 0x294c583428380f6 0xb7c170829102ee 0x1dc1d082831516 0x1ec02582750bfa) (w 0x2e0a03dc04b0832 0x7740348b0d006a 0xe2213ac5b7058e 0x4243f2827b1152)) (q (w 0xb74343824b0c02 0x83c2fb8963075e 0x2064182827500ee 0x107c28b85e7102e) (w 0x7fc045866b00c2 0x7742fc807b0096 0x15a42db82c70072 0x9d40e2829084eb))))) (q (q (q (q (w 0x1fc416e42758096 0x133c1e3886103d2 0x12bc2ff844f08c2 0xe842fb80690da2) (w 0xa440c581dd00ee 0x17e403480e10096 0x16dc2b482c703ba 0x83c4b281c881c3)) (q (w 0x12c070828d0116 0x1ee13a807b028e 0x1ec5868035098d 0x1a42db8569058e) (w 0xa4a01ac0f303ba 0xd602580351516 0xd4351866d01b9 0x1a1a025c04b0362))) (q (q (w 0x286403b85f7078e 0xfec02585ff094e 0xa9c30084cb0936 0x7742fc80350536) (w 0x275c0f580d2806b 0xd4553404b806a 0x12bc0da84b080f7 0x1ec168829b1526)) (q (w 0x2c3430080770bee 0x7ac017804b0936 0xf6c01a85c913ae 0x12e1448b52806b) (w 0xd601a81dd0bf1 0x10341e740779506 0x1eac01a85fb00d2 0x23642ff407b80ee)))) (q (q (q (w 0xff42c740d38992 0xb7c25688c50e16 0x18041538ad100ee 0x7ac01a85fb01a6) (w 0xfc4cd40dd80f6 0x7e40cb82dd001a 0x12c4355889f07fa 0x180456882a701ba)) (q (w 0x1dc03d81eb01a6 0x25a03dc0350bf6 0x5f206ec197007e 0x168c06e85691546) (w 0x103413b84630f56 0x17ec0fc82a705ba 0x1fa408440dd806a 0x374153829103fe))) (q (q (w 0x92c13b84130f56 0xa9c35581f905ba 0x17ea06ec0350bf6 0x1d9a070c035101a) (w 0x38406e810988c2 0x2c1434f40dd80f6 0x1ec01a85fb0496 0x1d6451140e181ba)) (q (w 0x1c8c4eb80690b6e 0x21ec0a686ab01c2 0x103c20689a30bee 0x16dc01780770b46) (w 0x7ac03d80350bf6 0x1de06e85c913ae 0x1dc15784070961 0x1fa03bc0350bf6)))))))) (q (q (q (q (q (q (q (w 0x103420985f90f56 0x1dc30080d300d2 0x288a01ac0350bf6 0x50c20689a3162e) (w 0x1b542ba4069841e 0xd3c1a6821880ef 0xb7c0bb8b0680f7 0xb2c40d40d385c2)) (q (w 0x3863cf81ea81bb 0x24440bec0f709f9 0x22aa0dac15b1002 0x56c40081b50322) (w 0xaac1578b02836b 0x6d60a881b503bb 0x157c58182270489 0x214c122427582a2))) (q (q (w 0x19742b88807022e 0x6d4311815b0512 0xab42a982a30ba2 0x2d6c263428384ea) (w 0x442166c7f90567 0x1e741668807087e 0xa8c0d281eb0506 0x6d40ae815b04ea)) (q (w 0x9d40ad880084eb 0x131c0f687408507 0x1fe40ae8b5b0476 0x6d60da82750c8a) (w 0xb360f5826b0e81 0x62c148818b0369 0x1aec45541b584ea 0x9d40a881b50abe)))) (q (q (q (w 0x1c120dac15b0506 0x2074581431d946e 0xd6e0a8831d04c2 0x13f401f8a1d0379) (w 0x19740da880706b6 0xfe0ad82750506 0x17428e41b5848e 0xb440e5811d0392)) (q (w 0x1762e881eb059e 0x1740dec26b0745 0xb3202ec29b0496 0x15c213ac1eb054e) (w 0xfc13a86c500ba 0x185a141c1b50322 0x107420c8b5b0dca 0xb3e01f87810c3e))) (q (q (w 0xb344b28a3310d9 0x92410382cf03d6 0x644006803f0506 0x6f44034283836a) (w 0x6d414184b90d8a 0x99c1518b02836b 0x21545004283844e 0x6a40d281c9059b)) (q (w 0x89c0da803f1606 0xfc1668968859f 0x201c16784e1036a 0x6d40f2803f0506) (w 0x13f2166c7e90507 0x6d4108828d12fe 0xfc40382cd0492 0x259444883a2859b))))) (q (q (q (q (w 0xb341248211040e 0xa0e01f84b90506 0x10241898a570711 0x12c420c841f1606) (w 0x1d0448782a704ce 0x8444b281b50746 0x6d601f8805040e 0xaca166c8b31469)) (q (w 0x185c24e82b3883a 0x7ac14187810c3e 0x6d620c803f036a 0xa0e131826d1605) (w 0xfe01f81b50491 0x2fc27e865d0e5d 0x23720dac03f0172 0xe414c42cf84ce))) (q (q (w 0xcfc2a285fa86b7 0x127430f844d123e 0x107404a876b059e 0x6d42b884190c2e) (w 0x2c0c29d803f047a 0x64446242cf8506 0xebe424873a8757 0x201c46e849d0c3e)) (q (w 0x2e442fd8b330ae2 0x185c1d588c5165e 0xb3c13081eb0832 0x14ec01f823d047e) (w 0x9bc58142838506 0x2932141c28304ca 0xa442b888070536 0xfc11e824b036a)))) (q (q (q (w 0x17440f582830316 0xb3e138853b04d6 0x201c059805d09f9 0x15c413a82a30782) (w 0x6d414884eb059e 0x8fc11e82830316 0x6d6121805d807e 0xa640da815b02f9)) (q (w 0x1d020bec03f09d6 0x2372012c025054e 0x106430b849d16ae 0x9620e80250c3e) (w 0x17401286b31285 0x84c144803f0482 0x259446e402582fa 0xa4401c80ef0392))) (q (q (w 0xb340e44039852a 0x127401c891b0036 0x2d5c20e84190c2e 0x7fc10382410c3e) (w 0x13ac01282910c8a 0xe843db4025807e 0x64c447815d11ce 0x314445417d8322)) (q (w 0x90c108891b051a 0x6440be841f0386 0x17401f80250326 0x5f427584fc804b) (w 0x6d602e803f148e 0x185c0da86e50c3d 0x2f406284fc8387 0x7ac40381c2847f)))))) (q (q (q (q (q (w 0x8fc2fd847b0832 0x6d60da861f007e 0x27fc18e822d1605 0x246c27e824302a2) (w 0x17401288af007e 0x28f414381c88387 0x90c103855f12ca 0x70c00480210036)) (q (w 0x9402e803f115e 0x70c52c81b48387 0x27fa0dac05d007e 0xa3c3718797045a) (w 0x17401f824102a2 0x1c32e879d004a 0x70e0da8191083a 0x5ec24b87531239))) (q (q (w 0x107c14a81a91606 0x90c20c81c9040e 0x1974033879d0386 0x9402e803f0186) (w 0x6d40c8800d000e 0x185c24e80468387 0x187c3078b5b0832 0x223c227824303fe)) (q (w 0x19b446e404780ba 0x125c30b817b093a 0x10745ad80470832 0x94447861f0386) (w 0x201c159404780ba 0x157c3fc88af03d6 0x6d414480470dc6 0x174121888f0386)))) (q (q (q (w 0x345ad8038808f 0x187c30b849d0322 0x6d40238419083a 0x1741218207111e) (w 0x6d40c8835a8073 0x11e01c803f0482 0x11c01f81e10369 0x136447a8552808f)) (q (w 0x11c0e581a91606 0x15c40da81910536 0x17440f5803902a2 0x64414881c3100e) (w 0xe401f8241036a 0x27fc3e78b02807f 0xe40a8803f115e 0x17401281b50322))) (q (q (w 0x154408b85ce804b 0x175408b85568073 0x174c5608624807f 0x65443a40478b7e) (w 0x134398405d91e2 0x70e028885a836b 0x187a0f0c0751719 0x29c1b4423f865a)) (q (w 0x187c46c862484eb 0x7a141c4cb0992 0x27c38f428f858e 0x82e10585fc8567) (w 0xb3607a86670715 0x18a115c4bb0455 0x884069406381e6 0x9543a442cf85be))))) (q (q (q (q (w 0x2d2425f8ad6863b 0x22f21adc1d90966 0xffc1c043ab86fe 0x12fc1594381935a) (w 0xf5c46d42b38976 0xb7a1e5c2070426 0x14921e7c10d0512 0x7643bf43d7900e)) (q (w 0x150424c853c87fb 0x117623d8074887f 0xe2418c81ab07d1 0x295446341ab8962) (w 0x84411e80c505ba 0x17d21f4c21303fa 0x3b224ac523102e 0x210c1e5841b082a))) (q (q (w 0x31405f801114aa 0x84c0fe82110166 0x6aa1e5c3e9047a 0x8441e584af0ea6) (w 0x31410980bf0022 0xfa400781fd0166 0x4622e84c6801f 0x201c0f583fb0bf2)) (q (w 0x168a0d5c1eb084e 0x1bd422e81d9083a 0x7ac0d584c70d9e 0x442fd41ab900e) (w 0x201c0f580c50426 0xf2e0fe80bf001e 0xf2c0d580110c01 0x2fc007880703d6)))) (q (q (q (w 0xf1458881fd018a 0x81c11e821311b6 0x6ae4638268801f 0x3c3e582ef06aa) (w 0x7f406282110426 0x9a643f87ca801f 0x3a024c3170091 0x84c0fe80c504d2)) (q (w 0x15c40ec8562801f 0x3e46c800e84d3 0xf4c24b835d0f99 0x3c00384f08797) (w 0x84436f43d38422 0x84c00783d30186 0xf4e1608052801f 0x16aa1f4c1eb098e))) (q (q (w 0x109e30f85d3065a 0x117631181d90bad 0x2dd2253c95d0bdd 0x191a256c00701ee) (w 0x1c2c43044b78236 0x103c2de44d982e6 0xc0e181842489c3 0x1496083828f098d)) (q (w 0x4322c2c22f0195 0x3cc00f458f8132 0x2e43b0810c8b6f 0x16842db810b0b36) (w 0xe8a2cdc585003e 0x32c1e984b901ce 0x161408045a18b36 0x107c2d041018b42))))))) (q (q (q (q (q (q (w 0x71c42a85828b0b 0x168400f86bf00d6 0x1afa0e3c5850202 0x6c400f81c70d82) (w 0x285c2c141c78b42 0x4040e380bf0172 0x7e2c2801f0b42 0x91445781510abd)) (q (w 0x12e41d14101848e 0x7c08388070196 0x41c40380cb01ce 0x5c4393401f803e) (w 0x133c508417185c6 0x26cc53881c79606 0x17ba2c2c7411386 0x119458a45a19192))) (q (q (w 0x2844264859888cb 0xa0e14186268b6f 0x191e1d184c90be5 0x90c0a8815b0ff9) (w 0x9ac4578101001e 0xe8c20f8a988203 0x19141d941018202 0x99c0e382a7130a)) (q (w 0xe8c3a0858513ee 0x243c3448b9e84d7 0xa9c4fb841b04d6 0xe8c54c87410b0a) (w 0x3c12341018202 0x406073810084d7 0x104432343b3881a 0x17d232ec10101ce)))) (q (q (q (w 0x40432e866f8822 0xa9c3aa8adc8cbb 0x40449883b30cba 0x7c4487865c8767) (w 0x234a1d9c1010766 0x404568865d8822 0xece1d9826704c2 0xecc20886470be9)) (q (w 0x288a1d9c0e70202 0x1dd44f984f3130a 0x268c51284491056 0xecc109840d0826) (w 0xbfa080c10101ce 0x2d0217fc2131346 0x69451043b3803a 0x69426c464789d6))) (q (q (w 0x4c2344c79d09b3 0x175234fc6451442 0x1a8e0f582d1161e 0x2243238a6f0f6d) (w 0x22b2355c00d09d6 0x84c12282490d12 0x2541de85928d13 0x1aac1248689011a)) (q (w 0x1a12355c2130012 0x17bc2e3864503b2 0x1fb41d0841707e2 0x7ac00f8095077a) (w 0x91412582ff0202 0x17421f8c2130492 0x18ac57f8685942a 0xfdc21d84210662))))) (q (q (q (q (w 0x6cc138838701e6 0xa2c15782ad035e 0x20ac34481eb0536 0x2c0af87ed0f6e) (w 0x9140b984490452 0x29a20d7c2130492 0x229421083878426 0x5cc0af800b035e)) (q (w 0x91422482290492 0x40400f8abf0426 0x92434486ab05fe 0x2bba0d7c21307e2) (w 0x1a240d7815b083e 0x291a0d7c2130492 0x159c2a68aef0496 0x2af40f5801f0b8e))) (q (q (w 0x50c1578213055a 0xe841c343f18202 0xfc420b83878836 0xabc1568abd01e6) (w 0xfc610981010286 0x2acc4c684fb02c1 0x1e721fbc141045a 0x3cc3ce81310e7a)) (q (w 0x15360d786ab017e 0x13fc0ec81170cc9 0x160c20f80e90fda 0x7c33984fd09ea) (w 0x3dc355810103d6 0x19962a682ff0536 0x6441d08a690841 0x19943ce81310fb2)))) (q (q (q (w 0x199610982ff0d56 0x7640ab8af1111d 0x1fb42f785c711a6 0xfdc332841d0836) (w 0x84c08081eb003e 0x199617f83f10536 0x171a21ec43d0a89 0x7ac00f85ef13aa)) (q (w 0x2b0a2a2c24b0202 0x1fb42a284170836 0x15165238213003e 0x9bc08d87c10be5) (w 0x19fc46985670a62 0x89c2a281b1083e 0x199452380b30496 0x7c14d83f10a9a))) (q (q (w 0xfc60d782ff0202 0x131c2c480e30be5 0x11fc430811b04de 0x159c29885e70452) (w 0x107c4c6867f0bd6 0x7c0d8841d0316 0x1914109810103d6 0x2fc06280b3148e)) (q (w 0x6bc1f88b270d3e 0x1dd41f584b08a8b 0x4fc1378a2314de 0x191459382130282) (w 0xa145378a5287d7 0x105c469454d8782 0x12dc29845e79446 0xe1c2f785c70ace)))))) (q (q (q (q (q (w 0x153413285e7114a 0x92c2a287ed07d6 0x1a7c52380b3017e 0x6bc1f88b270c8a) (w 0x7ac00f821305fe 0x280c29c41af8202 0xe1e08b81210ade 0x1a6417888cb0719)) (q (w 0x2cf21f5c8ad1622 0xd7441943f18976 0x86225bcb111172 0x1516021886b11d2) (w 0x3cc3c4866710ee 0x199c2a245e78e52 0x26022a2c38b071a 0x179c58846658286))) (q (q (w 0x22243b945e78826 0xc2c2aa888c8ccf 0x1fb4333888b114e 0x104c20882cd097e) (w 0x179c1f582a71312 0x151a33fcb1101e6 0x1ca4440865708aa 0x258433f826f0aaa)) (q (w 0xa9c15582af1312 0x2c4407985e707d6 0x103c25f84130fda 0x118c58845478822) (w 0x155607b84f888c7 0x2c444448a2d0751 0x1fb42a38af700b2 0xbd423184bf0826)))) (q (q (q (w 0x286c2088ad9161a 0x1c0c3de43a9881e 0xea420884631112 0x1bc458843a99622) (w 0x27c4332840a88c7 0x262412b883c8a8f 0x215c2a38625108a 0x5c1d484bf0966)) (q (w 0x2c422f3c5bf1622 0x6fc4b046658ea2 0x19fe25882af0516 0x205c28f8665135a) (w 0x222c394830515ee 0x12f41aa887d15b2 0x1c2f382ef1172 0x2aba2f3cb110012))) (q (q (w 0x1ca44c48af703b2 0xbbc25e8355108a 0x5c1d4861f0966 0x2112332cb110012) (w 0x199442b80470a8e 0x187c25f85e70fda 0x11e58880170752 0x14456c83310a3d)) (q (w 0x11a198c2ef00b2 0x314493404788c6 0x12ba25bc4b708c7 0xbbc23587510096) (w 0x2582025c999040e 0x81c025826f1146 0x1c062899903ca 0x19fa025c0471622))))) (q (q (q (q (w 0x2bdc40b851f0e9e 0x12f443e80f3060a 0x1c177804b1116 0x107c56c8b110012) (w 0x1ef41a284028097 0x2c4400483a905e2 0x12f2025c04b083e 0x100e58888450de2)) (q (w 0x57c17e8b4d048d 0xd6a2a3c0c50842 0x2bdc14485e780b2 0x222c25e80f30962) (w 0x187c1d28ad90a8e 0x2400380170752 0x12c3f680471622 0xe962018989097e))) (q (q (w 0x295c249840914a1 0xd6c14484af0962 0x3cc1c48af70662 0x22e433e8307018a) (w 0x5c1d4861f074a 0x12c3f680471622 0x12e2018989097e 0x12c17884b711aa)) (q (w 0x13e2023c3a9008e 0x51414c404b928a 0xe343cd80431066 0xfaa198c0f70716) (w 0x187c00b84b31692 0x6c402580f70752 0x1bba1d2cb11008e 0xfae0068877031a)))) (q (q (q (w 0x11c1f582cd09f1 0x15521d2c3a50362 0x11c1d283eb81ea 0x6c40258544874b) (w 0x2c441d285d310da 0x21b44f0804707d6 0xfac58883a50ba6 0x514419404b808e)) (q (w 0xf44b48247001e 0x107c48e879b071a 0x644371829902a2 0xfac1d48b111246) (w 0x12fc02587ed008e 0x24e413a8af6874b 0x107450d81c505ea 0x2404586833f0976))) (q (q (w 0x22432985bf0532 0xa4c157873312c2 0x12fc02587ed1622 0x2b6427c838b011e) (w 0x11ac02383eb074a 0xe2c04787330696 0xfac58883a509f2 0xe2c1a587f5008e)) (q (w 0x11c1f583a509f2 0x20cc25e84aa8097 0x24041d48b110096 0x11e02383a509f2) (w 0x2512025c26b0485 0xdcc3a9426b801a 0x2b7c256891d0f36 0x29240ba849704d6))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc137804b02a2 0xaac023849d055e 0xd641c541759622 0x229c18580f7111a) (w 0xc2c33383308617 0x9ac25681751622 0x204c509434b9622 0x12cc1a58139073a)) (q (w 0xa9c4c4829b097e 0x154415582af0ffe 0x12740ba861b0562 0x9ae588826b008e) (w 0x2bda1a5c8251425 0x26241c3811701e6 0x2c441588551054e 0xc2a1c3c047093a))) (q (q (w 0xd141c5430b861e 0x9b44088a12874b 0x12fc259826b0496 0x1ffc15389890536) (w 0xac42a882ab055e 0x9ae023849d1622 0xa6c25f84b31061 0x5d430d82a71312)) (q (w 0x11c24e8b11070e 0x14e405b87e28753 0x1ffc13581510752 0xaac023849d055e) (w 0x1bec09c426b9622 0x9b4135830b073a 0x11c24e82af0ffe 0xe1c1a58b110556)))) (q (q (q (w 0xa9c4c4829b097e 0x12740ba861b1622 0x9544084175808e 0x262414d84bf0966) (w 0x2c441588551054e 0x11c24e81750b76 0x14e45468b1082eb 0xe0c023849d02ea)) (q (w 0x11c24e81750a72 0x1ac05f8110808f 0x554137804a82eb 0xd743788bb082ab) (w 0x2c4402384af04d7 0x994131854c808f 0x1914593814104c2 0x5f41224261808e))) (q (q (w 0x191451182610617 0xfda130c143008e 0x11c1308227148e 0xd2e1b285f884c3) (w 0xe1e14589e10ec9 0x1fbc2e782a71769 0x140c2b78a470496 0x3dc07a80f30aa2)) (q (w 0xe1c3ce829b01d2 0x3dc2814387808e 0x11c523824509d6 0x6a43ff439d8516) (w 0xecc0ad89690392 0xe7407b80f50a06 0xe1c13080470516 0x173c5268538873b))))) (q (q (q (q (w 0x92c133826d0ade 0x6440be87ff1722 0xe74344879d0316 0x12fc259829b070e) (w 0x15ba1c3c261008e 0x14e45c885f9075e 0x5441368781165e 0x12cc0c5830b0ffe)) (q (w 0x2c9c13084bb097e 0xc2e02383870c8a 0x187407487010aa1 0x173c142811b133e) (w 0x14e41258047097e 0x1a7c2b780b3037a 0x2c9c45684b31722 0x4021cec0470c8a))) (q (q (w 0xea60c184bf153a 0x185c02c84110bd9 0x173c25f865b0376 0x1e040a381830752) (w 0x4fc32281a7073a 0x12fc18587ed1446 0x9860238261070e 0x22b413080f30add)) (q (w 0x912130c047070e 0x2c9c1308a470d3e 0x1a7a130c047070e 0x191c0cb430b964e) (w 0xe8409a815d09d6 0x57602388e70f6e 0xc2c145888f13c2 0x3e40238245148e)))) (q (q (q (w 0x291c447824502ba 0x291433940f9808e 0x19c427a84ff054e 0x12cc07980e901ee) (w 0x1a8a0aec29b097e 0x14bc2e4826f087a 0xe1e12582d112e2 0x10ec1c382d10ac5)) (q (w 0xa6c12582a7055e 0xb445da85d6870f 0x2c6c2ac85410226 0x12ec25f84b3070e) (w 0x92c130849b008e 0x2fc074829b01f2 0x13ac0ae80c50166 0x11c322879d118a))) (q (q (w 0x3e412582610936 0x1664137858882bb 0x148a1c3c007032e 0x1fb452e8ae30676) (w 0x12cc2eb83870316 0x2c6c023824b097e 0x15321c3c541175e 0x6f41c3814104ca)) (q (w 0x98424d84b301d2 0x11c003815d01f2 0x65a130c0bf0166 0x1c0a18863012a) (w 0xc6c2054387808e 0x1c0cb84130962 0xe760ae828b04c2 0x12cc1ce81bd0781)))))) (q (q (q (q (q (w 0x267a0dec0b301f2 0xe1c0de81551726 0x574023828b04c2 0xe3418b8312837b) (w 0x1c0de8765083e 0x6443558130837b 0x9860ae8047037a 0x9843b2876d018d)) (q (w 0x6f4185815d0516 0x27840984261808e 0x9b414582610172 0xc2c11381a510c2) (w 0x3e4023815d037a 0x112424983d882bb 0x3d4097815f0742 0x1a243c080f901ee))) (q (q (w 0x15c20dec04702ba 0x2e4c258426193d6 0x4bc00582af0c8a 0x3dc07a8ab910f6) (w 0x5743c081730d12 0x3e60de80f9008e 0x247c1a683bf0741 0x6f63af844a82bb)) (q (w 0xc4e22f83490895 0x11a1a4c4bb06c5 0xac443843138626 0x158c08a8512870f) (w 0x10ec53f85090a96 0xe1c15387a3073b 0x12c422f88cc870f 0xe1e0238387095e)))) (q (q (q (w 0x9cc5118a6705d9 0x34c0d180e901e6 0xb7c17082930522 0x7a424d87fe8347) (w 0x146a1d4c1b10d52 0x44c08f8b1b00c6 0x15443ff82770a72 0xebe15282a30542)) (q (w 0x47c5d780630a45 0x126c2ac86a70a82 0xa841d482e3075e 0x1d921d7c2a50546) (w 0xf6607983bf80b6 0x150408f8baf0a46 0xfae15285590d4e 0x47c58d83d90a35))) (q (q (w 0x1ffc13b85390226 0xe1c1f5849b0aa2 0x9de15282a30542 0x3cc14c85950219) (w 0x146c08a8b1b07b3 0xe1c2a887ff03ee 0x4541ec857687d7 0x15642cc81f70a46)) (q (w 0x9dc17183eb0936 0xa8415182a5075e 0xefa0d1c1a3070e 0x15dc29180f300c6) (w 0x4e2031c1170246 0x42c01d801b0f32 0x29fc29142778faa 0x46c08e83af8a82))))) (q (q (q (q (w 0xa642cc82771636 0x156407482a9055a 0x68c1c385d700c6 0x9de074866080c7) (w 0x1adc4f1805b0a05 0x48c58d85390a36 0x9dc2a881170242 0xe1c031849b0b9e)) (q (w 0x126c338405b8346 0x166c3f640638a06 0xf6622d8446877f 0x7aa034c41300d1) (w 0xbbc5c543eb8b0a 0x100e269882e87ef 0x190a204ca7303d5 0x2431e443d858a))) (q (q (w 0x12b6370891c893b 0x219a25bc4b50df9 0x134c39a44ff81e6 0x1516160865a8a13) (w 0x201a2a3c48304e9 0x131400f454b81e6 0x153616481b6898b 0x8da2aac2c90375)) (q (w 0xb243194585858e 0x3f626980fc8b13 0x1721d5c3830755 0xb04571405d801a) (w 0x122e029848a8583 0x131a188c7150621 0x7ac16944d189a2 0xb0e16184d38596)))) (q (q (q (w 0x1432204c4090e81 0xddc1cb450d899e 0xc462428310872f 0xe22cac05b0525) (w 0x1654074877b0936 0x68c02d87c31636 0xe0c30d4039870e 0x293c29c82d104ae)) (q (w 0x18742a885bb053e 0x3e425f84b30b9e 0x33a02dc0e90072 0x4dc274820500f2) (w 0xb540d0829d02d2 0x293c159809f046a 0x12cc1c1854104aa 0x11c21884bb097e))) (q (q (w 0x3a42ac85d70072 0x126c2e1860b0b2e 0x6f203cc0f900b6 0x1f44a940cf869a) (w 0x5a409b84e9040a 0x33c01a89c91592 0xb5416881a1053a 0x182c03c862904ae)) (q (w 0x175c2ac85c30b2e 0x12fc259805b0936 0x11c21880f90976 0x27ca02dc0e90072) (w 0x92c03cc2df06ba 0xcfc225844f091a 0x11c259862906ca 0x5a625d80a700b6))))))) (q (q (q (q (q (q (w 0x1f2c19c88590929 0x11c22683a10836 0x68e19f89528343 0x146a0b4c1690342) (w 0x1f2c19c83891642 0x11341d0841b0bda 0x5a424d8953067e 0x230c58741a1808e)) (q (w 0x12cc125834b067e 0x29c1b080470976 0x1e422541bd8c36 0x126c0d081bd0346) (w 0x1e602d804702d2 0xe2a0b4cacd0b75 0x3e40b480790346 0x68620e876480f3))) (q (q (w 0x68e0238a3f123d 0x1f3c1ae837708dd 0xd3422580f7172a 0x1e401a81a3008e) (w 0x10c3b241bd81f2 0x68c023877d0532 0x27cc32c82dc8087 0x10c0de835d06ee)) (q (w 0x1e401a834d0896 0xe2a021c04701f2 0xd41a6804300b6 0x10e02380f900f2) (w 0x16e25d84b30e59 0x11c4ca876d0ec9 0x10c58d80f30532 0x68e056897e80f3)))) (q (q (q (w 0x163c079819100c6 0x3cc14c87c3034a 0xe2a0dec0431636 0x3cc02381bd06a6) (w 0x11320dec0431636 0x6f404b8047147e 0x1e43e181a501f2 0x10c58d80f30532)) (q (w 0xa763ea8abc840b 0x18c159c06b0219 0x25c0c8820506a6 0x1f0c0d28047037a) (w 0x10c58d80f30532 0x18a2021c0f900f2 0x602031c61b0936 0x107420981c107aa))) (q (q (w 0x3e413f82af10c2 0xa4c15382990e66 0x44400c80210086 0x6453786d08033) (w 0x10c14982af008e 0xd8406482990322 0x4443ca811101f2 0x8606f838a8033)) (q (w 0x644023801900d6 0x25a00cc0f30532 0x3cc3e18299055e 0xd8402180f90032) (w 0x1f0c157858e8033 0x1e607982990086 0x1e40c881a30041 0x6402380f30532))))) (q (q (q (q (w 0x13cc08480d28033 0x860218047054e 0x1e615782ab12e5 0x3e42ba89530b81) (w 0x12ba04bc33f0032 0x37e22d83d100f2 0x68e0238a930085 0x1e413e82150f69)) (q (w 0xe8406f89370346 0x11c19f80970da2 0x641b0804301f2 0x37e20d87bc812f) (w 0x92c1dc802b0301 0xb440ac853f0396 0xa6c03c8a4f05a6 0x29f43fd81350962))) (q (q (w 0xe425f84b3095a 0x3e42e080190aea 0x11341d080210baa 0x198c225845f05e2) (w 0xae0238043012e 0x3b203cc70f0919 0x1ce42b04097863e 0x10c01c822a81db)) (q (w 0x8407c85b10056 0x56604b833f12a6 0xe40ac822b0ac5 0xac01080190086) (w 0x10740fd87ec82b3 0x12cc1a482f50b72 0x16e427084bb097e 0x121456d834905ea)))) (q (q (q (w 0x95c2dd8a7f04ae 0x12143878097067e 0x84015815901da 0x16c20c0c0f90032) (w 0x564076818112a6 0x6407c8097067e 0x1a3204bc02b0042 0x254c19f844b08be)) (q (w 0x3e42d88043008e 0x137c11541598042 0x1214021803901f2 0x5660ac80970056) (w 0x5620c0c3130085 0x1fb20acc1810cee 0x159c20f841104c2 0x25c0ac856301da))) (q (q (w 0x6401c80f9097e 0x33a00cc02b0042 0x3e400c80350976 0x4d2010c4b3008e) (w 0xdd43cd890110ca 0x1c3c1a6891f0742 0x11c07c8019006a 0x8601082cb090a)) (q (w 0xd1c4f980d309e5 0xd41a6844b08c2 0x10c02380f90032 0xdbc05a80788057) (w 0x12b448083bb0ce6 0x247c1d084bb0966 0xd41a6844b089e 0x121401580470032)))))) (q (q (q (q (q (w 0x37a010c02101f2 0x1e61a687b91196 0x15d42f985e70c41 0x1ca420d840f0fda) (w 0xe8401585d5083a 0x12fc1a6891f0cc6 0x6401a80430072 0x86010804701f2)) (q (w 0xae3d289830719 0x40418f840d11a9 0xe8c3a087cd05de 0x1484267851c8073) (w 0xcdc1ac88508087 0x51412140978f9a 0x99c4e284ab02e2 0x271c0e3831b0d1a))) (q (q (w 0x26cc04b83eb067a 0xe8c080831f0cf6 0x132429040398072 0x192c26340cf8a46) (w 0x3e610e804a81bf 0x154a01cc0e70071 0x1852073c5590996 0x148c3008101974a)) (q (w 0x2e9430741598996 0x5660ac851d0bf6 0x5c62b6847f0ad1 0x60606280bd0275) (w 0x201c0d1c0390195 0x70623b84c6837b 0x1552102c99d0a31 0x27c2c2421d80b2)))) (q (q (q (w 0x15d2133c14d0457 0x95c31040ed81da 0x15d213ec5bd0ba2 0x60c2a6427f8afe) (w 0x15c402c85ee8527 0xc4e59485ee85a7 0xc6e2dc80a70ad9 0x11a19bc40d008d)) (q (w 0x10640234347882a 0x254c4d2831a8693 0xd8c236836506c6 0x149c12f85748637) (w 0x91451580c30697 0x65c32243878496 0x291c2c943a3964e 0xa9c158843a8773))) (q (q (w 0xfae02384c687ab 0x117e0238471098d 0x1742230c3390ee5 0x82237c1eb0f1e) (w 0x1256564848d83fe 0x137e01c82bb0501 0x13a62d8811d0a21 0x37a28cc8a30f95)) (q (w 0x201c09d841b08c6 0x7ac07983310f7a 0x226402388a30072 0x51414a8911080e) (w 0xabc25881a70522 0x50c35a851908d6 0x37c4c2864481bf 0x541d840df855e))))) (q (q (q (q (w 0x69e57585d0802b 0xd465a583510c95 0xec6023820f0041 0x622203c0c30215) (w 0x135c27280038006 0xa8457d446389b6 0x1466150890288d7 0x158228dc45b0ecd)) (q (w 0x105c1f544e989d2 0xe40f583ea8aa3 0x105c18f801f035e 0xc7c0d7841b0dea) (w 0x14fc08d85748aff 0x164e32583e88b1f 0x15fa2cac03907d1 0x84c010457f86ee))) (q (q (w 0x166e20b8597808e 0x155c24c84711265 0x9e013804e8aaf 0x1f40d684ef0685) (w 0x9cc1518ae8809f 0x210203ec039109a 0x1d440d41ad84b6 0x16a41054273808e)) (q (w 0x9cc15f85bf083a 0x174c026806f0be2 0x1e142df8b910222 0x174c21382bf11de) (w 0xa6421184bf00ea 0x13e2037c1a3037a 0x1842105c06b00ce 0x1afc20e809d098a)))) (q (q (q (w 0x16a410885fd0416 0xf4c15f85ab0b7e 0x82e0de806f0ba6 0x23c43b89951115) (w 0x16ac20c89230716 0x82c01c85bf058a 0x7c18f806f037a 0x16fc079828e80df)) (q (w 0x1bc2a5806f0072 0xe42df406f8206 0x1bc2d582c507a6 0x40e3b1804680df) (w 0x8640dec22105bd 0x9ce01c820b90e6 0x9ce13980eb1041 0x87a19bc337098d))) (q (q (w 0x8e41538b69029a 0x96c125862505be 0x1bc03a809f0e92 0x36210fc0390b7e) (w 0x11c49943439176 0x203444186250c3e 0x14f41a1884d04f6 0x16ac0378075043e)) (q (w 0x24139857303fe 0x87e04180870116 0xb21a1cb231099 0x1e82016c34305b6) (w 0x1bc03a868105b6 0xe42df853d013e 0x834041821f005a 0x9cc2b981ff010e)))))))) (q (q (q (q (q (q (w 0x1f22016c0390416 0x1f448483790102 0x1d426784c7008e 0x288a03ec62500de) (w 0x82e1538ad1081a 0x1d419b420d805a 0x189c264821f80de 0x189403e861f041a)) (q (w 0xb7c3ed8b6880fb 0x26a106cb23109a 0x26e1518b69109a 0x184407781b50219) (w 0x2da404d862f09f2 0xb7c35b81cb054e 0xe42df85ab112e 0x26e03e827b13b2))) (q (q (w 0x2da431789b70c21 0x225c16f81cb054e 0x14413d80390b7e 0x83428f809b0ae6) (w 0x118a03ec5ab00fa 0x8dc0e881d50436 0x164437985550472 0x26e03780750c12)) (q (w 0x26c0a683470c21 0x27c263804707b6 0xe42df806f00ea 0x1e8c2b9409b8a7a) (w 0x187c03e85ab0136 0x26e54d80d280fb 0x189431384f3054e 0xb403e84cf0996)))) (q (q (q (w 0x134386407d8c3e 0x18920e8c07d036b 0x15420eac4cf11be 0x187c0ea806f00ea) (w 0x7442b980590be2 0x87c03ec5ab00fa 0x13e22c804e83a3 0x756037807507d5)) (q (w 0x1f40e8820b0505 0x5342c2402d805a 0xb40f581d480fb 0x16ac03a823f081a) (w 0x18d20e8c02d0ba6 0x16ac01685d303d6 0x16ac03780f88417 0x97c2df862501f3))) (q (q (w 0x25e4105824b04aa 0x4942d581d7082e 0xb42e9853d0a3e 0x10344f5861e83af) (w 0xb42e980170b56 0x1640ec80f8802f 0x166c20685f10c3e 0x97c312824b0b56)) (q (w 0x14f400b82550b7e 0x16aa07cc02d0ba6 0x2d9c01681eb03c2 0x2dec0bf40f981f2) (w 0x16fc07c857313a2 0x75c00b824b04aa 0x75401685d30a7a 0x20200bc02d03d6))))) (q (q (q (q (w 0x11c3e483790756 0x131a00bc01703a2 0x1d406e402d8f5e 0x107400b40dd80de) (w 0x189c15a84b081f3 0x78c30f89610efe 0x3742e981f103d2 0x11c00b81cb074e)) (q (w 0x143430f40dd8c32 0x258433684130c4a 0x1d5c07c86110d3a 0x5fe00b82e30496) (w 0x17f20e8c4130621 0x74431283770ede 0x3e4308806f00ea 0x5c171824b008e))) (q (q (w 0x206c06e817f0506 0x1064023806f00ea 0x12a440a4017802e 0x1de43dc406f917a) (w 0xfe43a840758a62 0x150400a87eb0606 0xf1c40a845108a6 0xc541b08535099e)) (q (w 0x14fc23983710ee6 0x104429d801706ee 0x14dc03a80170736 0x14c420d85390a62) (w 0x1bc00b401596e2 0x14dc1b883ef0a7e 0x103429d406f86ee 0x14b2037c41500de)))) (q (q (q (w 0x14ac56982c50072 0x11dc03f4075883a 0x117c00b40dd899e 0x3e41a68b4681f3) (w 0x5fe267852700b2 0x3cc0e8c9bb0055 0x14ec295853f02fe 0x1bc03a841d081e)) (q (w 0x1e020bfc377002a 0x34453584fb06d6 0x84c3558529164e 0x14b44f2801714f6) (w 0x14ec0bf854101ba 0xddc29f8371081e 0x1d603a806f0a72 0x205206ec37703a1))) (q (q (w 0x14fc03783a10126 0x14ec03a853706ee 0x3743fd88788127 0x841d8821300f6) (w 0x14ba06ec06f0ee6 0x201a0bfc2bf0346 0x14b401c84210b52 0x1bc00a831f02fe)) (q (w 0x133c23984c700ea 0x11c1bb853f0a76 0x1bc03a85370126 0x24e56984c6802b) (w 0x104c42280dd03d6 0x11cc3b984051112 0xddc29f80750a6e 0x11cc04940dd802a)))))) (q (q (q (w 0x132429c849b0a6e 0x24e209853f0a82 0x11cc04981a3098d 0x126c00a80750a6e) (w 0x1504264806f0a72 0x561bb853f01ba 0xfa2037c77d10ed 0x247c00b40758596)) (q (w 0xe4069889e8127 0xa9c0de82a70a36 0x34c04d829081a7 0x60c38d409b854e) (w 0xa02069c14d0aaa 0xa9c01c82df130e 0x92c564409b8136 0x14ec05185bc81bb))) (q (q (w 0xf2411284ae82ff 0x10bc16f41bd9446 0x26e153867b0136 0x5244e4816d0371) (w 0x25e199809683a3 0x186a0eac09b03d5 0x75430e84c911b2 0x75430e41d78c2e)) (q (w 0x1c20ebc1d70996 0x42c086893f0036 0x242c59541e18072 0xb8436b820f02ee) (w 0xe415384f305be 0xbbc18303d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1342130966025822227),(2,16616891573866337339903824486547464202),(5,98967590600839),(7,136901480046743),(8,1089941486755831870),(9,657604719695413264),(10,14429650968),(11,1982578),(12,128654806835287),(15,639039),(16,15704932475),(17,968375087236817043),(18,131953677688944),(19,2914801754022086844423),(21,1139547061408686234),(22,38689979952037593711312928),(23,14362001441),(24,90068884550283068271067174),(26,14362787926),(27,792727552393306248),(28,1581239),(31,9150449837458353037343),(33,1117024658647949328),(34,136128234229114510654125435729395507666950),(35,16242262139),(36,133056679223466),(37,136901547188390),(39,37783470306999178252410931),(41,12885426239),(45,554009282405130265),(46,8929282577654084747403),(49,1135043461243691128),(50,113810125070481),(52,16309428405),(55,7933009778886803931282),(58,67078128672815),(59,1135043456143466526),(60,9335147004664848507068),(61,968389930576674995),(62,35667111960142563678347286),(63,576529479699882046),(64,1135040161367302267),(70,133605830647955),(72,1654941),(73,124259243802738),(74,1859759),(75,241),(76,1053937981860438159),(77,2072769),(80,1171595),(84,129206240821402),(88,968361341193633816),(99,963857191877664907),(101,1491007),(103,1135043455203942416),(104,1135043461982617789),(105,3813385190467912888512620777357326),(110,833213763510747167),(111,16980041901),(112,12349448321),(113,76469096534650815879839769),(114,1094478075826249862),(115,1135039057962737692),(118,9150449851754554531870),(120,1022428724232855659),(124,1089999761275035710),(125,1040432681274720431),(126,4169256924873861881881),(127,12416393279),(128,76170812696489732251967505),(129,1089986572437373051),(130,112712559599764),(132,139104529948853),(150,194621209395299),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,14794739135668052885538),(156,92918531571846),(157,95117554827398),(158,99515601338502),(162,136355885244595),(167,10847144912192706764806),(170,136901479964807),(172,623994323835474659699786899503),(174,8966171580345093513366),(176,1035923583082487942),(177,12953493674),(178,2007244),(180,1135035761172635702),(183,297137347494716231541116469282),(184,1035945572643561502),(186,824254949747802247),(187,16979599403),(190,8965946382771337650327),(191,8855256894083166822423),(192,968374536809668746),(196,1342130966025822218),(203,1053937981860438154),(204,133605092352135),(208,1053969318344343690),(209,1581119),(211,72542633375189127949451311),(213,139102315454643),(214,6604479378817808588825),(215,16308953166),(217,9298276039463032774791),(218,1302543),(222,626472622208523650349258883244),(223,788223404620783751),(224,576527830633398327),(225,4169428061659701960721),(227,9150666023438097121409),(230,107295856132375647535620130),(232,26296424220607145314607118),(233,14094516383),(234,2072705),(235,15704531050),(238,1139542659805020272),(240,529900603615079837267882344592),(242,828762948495392906),(243,1040432681274671254),(245,1572993),(246,623997044361407791257462661287),(253,316948317538182061841331773457),(254,100617327558790),(258,1035927979517992976),(260,55313890549845913808265230),(266,963870386419859479),(268,1089971177462849682),(270,355810211904405535),(277,4353683833213707083801),(280,294663884419202946561789394975),(304,72541378640769807959719966),(307,35667111960142563678347289),(308,8855301933373747224606),(309,16980549874),(314,4353823459647710224415),(315,157),(318,9150666030035837517881),(319,614090800864581204273308893214),(320,9150454358654328406168),(327,10603716663),(329,770141927713792014),(334,76169410996191742607442062),(345,96217939001479),(347,15771090990),(352,623994321104969183787210891296),(353,292766964349403167),(358,15704899731),(359,106115490013355),(361,8855364983772758269967),(374,711654513233231905),(379,16980222140),(380,4169256924873861890073),(381,968389382498336903),(383,16309428407),(389,1094478075826200710),(391,1695883),(393,8855473096552094556231),(397,69520835506141547400454226),(398,4353724365611158724633),(400,5302206534),(401,5302206478),(402,5302173710),(403,43435675926542),(404,112161864024110),(405,139104463184077),(406,549504033309073455),(408,1139547061274624139),(410,576529479699947582),(420,16241778811),(421,9150296712868308394014),(424,74961887246204911702032503),(429,53801737380835625999269902),(431,1302673),(433,64877025181766),(434,64877025181718),(435,64877025083414),(436,531472590289027094),(438,139104597401805),(441,16711868620),(442,14430077081),(448,1139547610694459545),(451,74961333740315296645193758),(457,7932816109807967150113),(458,118208171483271),(459,16980467927),(462,105563720744993),(464,15705358563),(465,8966171565502022140076),(466,14430150810),(468,623992509081533072059217051771),(469,139104463184025),(471,138546786795536),(472,15704957051),(473,133602944868487),(474,3837386685927263756335),(475,4353949574183386660902),(476,8966153548904489402518),(479,95662746484766),(480,1116998273120706712),(484,626472622208523650349258932396),(485,136905372401833),(486,139103925969053),(487,869295895166050446),(489,12885418031),(490,1139514620178006049),(491,72543150100214118355427370),(492,1139547611231699154),(496,133606367994062),(500,105561304514607),(501,1089999761275011134),(503,16309379287),(504,4538362960728226521113),(506,1058470720626376858),(507,1139544312495554773),(510,563012083009462319),(512,118209849516179),(513,508942496047685664),(515,118209782210714),(516,1135039059909247105),(541,864778000343957537),(542,463901001410535466),(543,1135040157205880856),(544,9187573050425635963059),(546,118209782210623),(554,101167351849095),(555,968375087236694151),(558,9298239982621621100591),(560,1761425),(562,139104932602037),(563,139104664256693),(564,4464503913093844484121),(565,133603616268442),(566,8486430102296889712670),(567,9150666050927229141040),(579,869261256455757928),(580,1040418383730794526),(581,72542633375163836296192038),(582,15704481843),(586,8633630217082751082527),(590,1035928531287326867),(591,1801508028924444778),(595,8855365002462174257199),(598,15705194635),(603,1117021363401318506),(606,133056813514957),(608,44131105699797613446176793),(610,56630687817750),(611,70376932425790),(614,355825057190502431),(616,549505682912059454),(617,292768064666468384),(618,8966198589848968142992),(619,282280554021248159845097685010),(620,851282045875576986),(621,14315123789751604543522),(622,14647165183078376472610),(623,9335169500119573962904),(624,127005807738934),(625,3186983),(626,3186987),(628,7084369466307731963937),(629,100616723685523),(630,1761439),(632,1121483178768482438),(634,711649014735487006),(635,1035908187906162790),(637,1099011915244781735),(638,1080944184179867760),(639,15771885707),(640,1116972981198831736),(641,1053922586415644778),(642,16309305557),(644,4612194960922563051549),(646,66528037625912),(652,133603616268458),(658,576527830432014367),(674,508942495175229478),(675,391858252256043039),(677,12886171711),(678,216198623455862798),(679,1089987120515678387),(682,211692274780987406),(683,74959156763271189135605788),(686,4464621008332886638617),(687,100617327837352),(700,783706608773414958),(701,1736849),(703,16711803063),(705,927821796849270862),(706,4353683833213707083798),(708,216198623455862801),(709,7896026202252887867535),(711,9150296712871999447073),(713,9150621006134862889007),(714,100613502189615),(715,15704973435),(716,1135006073687965820),(717,13893034107),(720,1135039061318180942),(724,968374536943951935),(727,16711688373),(731,9298276004824792498305),(755,440743832623868508477413654559),(789,1080969473349263407),(790,9150233644884560453681),(791,9298280542513239957673),(792,14429667475),(793,2287612463763440263185),(794,4722659247634904252433),(795,4353895526037841174575),(796,100615985414279),(797,105565331505198),(799,14094164107),(800,1736907),(802,133603280740522),(804,810742502202261534),(805,136354878636151),(806,6752292044734167334958),(807,136353804632183),(808,136354878374007),(810,133602676392070),(811,968374535870169230),(814,1085466477786890318),(815,76171477315257522508087430),(816,154),(820,118208171548814),(821,963850593868234838),(823,138554639351886),(824,1134987379708313724),(825,864771402066083904),(826,594245071879327059109264850984),(827,1736911),(828,1695897),(829,16980123821),(830,13893214362),(833,1302685),(834,9298240005715928809520),(835,68727060914280),(836,133602944958614),(837,129206979240051),(839,1135043459901522039),(840,1117005969500332110),(841,963875885588340800),(842,963870386419589150),(843,819735405792378934),(844,139102516641946),(845,98967590600871),(848,1135024766056366199),(850,13892837515),(853,16308953235),(854,1117010365936230430),(855,12215066743),(856,1116992773750186014),(857,96217939001483),(859,10671562899),(860,139101174382746),(862,11946680459),(863,10671538318),(865,824241204979908742),(866,96217938968715),(867,100067236364351),(868,118209245339783),(869,1117025761380720704),(870,1116998272918937664),(871,1089988770453708864),(872,1139547611231699122),(873,14429708435),(876,138546787516494),(877,1139511322314268811),(878,1135039055748030576),(883,932332544376094855),(884,968387730009702535),(885,4722659247634971361311),(886,64685132119574646190424078),(887,128654538801323),(888,16980525271),(889,216198623187427342),(890,133056343752823),(891,1540255),(892,7084369463005371957271),(893,101167351931027),(895,4464404830053214715921),(896,4611978786491785805853),(897,14430134476),(901,12416622746),(903,1116998272919207993),(904,1139547611231699127),(905,2170465435547780508135207559380998),(907,563012083009462289),(908,9150639008432972570679),(910,1040449725516931207),(912,6604465837232668205078),(914,1116976274834137143),(915,8855306451275415355536),(916,1720479),(917,35667111987164711735386134),(920,463901001410535438),(921,139100369076378),(926,94018915745931),(927,4169243409676597600270),(928,138555110064257),(929,14430060691),(930,136355885498548),(931,4722659249833927499793),(932,4353683833214512390169),(933,36574359754197344811474969),(934,1720467),(935,16980476085),(942,11946770591),(946,1053940181017772170),(947,16980541633),(948,1080959577744744497),(952,87421510361227),(953,1761484),(954,9298276039463032750258),(955,1116998270905163831),(959,68727060914224),(960,133602945056918),(961,129208052138062),(962,11946811531),(963,118211594215559),(964,1654943),(966,1139542662825214124),(970,10336002195),(972,1302675),(973,1679499),(974,133602945089690),(977,159),(978,139104865894636),(980,139104933011671),(982,15772262554),(983,553978492321464352),(984,6715263390866586460175),(985,4353683833214512390166),(987,133605831098551),(988,16309215434),(989,1099011915513651410),(990,128656954998988),(991,1053955024693346458),(993,12617924767),(994,15705383139),(995,563012083009732682),(996,1671321),(997,2040012),(998,1974484),(999,16443154602),(1000,133602945130635),(1001,134156727894199),(1002,10671595662),(1003,11409768509),(1007,139101174431901),(1008,9298276032309361516649),(1012,12617859231),(1013,544997684231815238),(1014,11677450286),(1017,810742502202212376),(1019,531472589483401241),(1021,15906521293),(1025,116010826260627),(1027,12886196287),(1028,15772303565),(1029,4464621031976145002543),(1030,16174817453),(1031,9298276039463033012434),(1039,139104530301141),(1041,10671538315),(1044,576527828351696951),(1045,133605831123122),(1046,4464503914743112024095),(1049,1139544862251368652),(1050,576527829425438775),(1052,1022417731398590602),(1053,810743601982406702),(1055,1094475876803010707),(1058,16980476097),(1059,16309215437),(1061,4722659247085215539225),(1063,1117019164310954048),(1070,139104396075189),(1071,4464503914743111925791),(1072,98967590625448),(1076,1925259),(1078,139101174317210),(1079,1139544310549020826),(1081,1089975025887764626),(1083,1089971176791556242),(1090,1974487),(1091,1761487),(1092,1139547061408899277),(1093,73148646126795141430788234),(1095,133603012305062),(1097,139104597450957),(1098,1654867),(1100,16980467885),(1101,16980582581),(1102,614087780320883600218724622383),(1104,117109666349102),(1105,16980222125),(1106,1094503914685259949),(1110,133603280740506),(1112,8966153548904489402536),(1115,131951798304880),(1118,1139547061408850132),(1120,9150512907648506642489),(1127,8855148803289835233310),(1128,100615985512595),(1132,2040049),(1135,2040015),(1137,8486430115490425069607),(1139,116009685147786),(1140,16980025523),(1142,1116992773347090489),(1143,129204563075226),(1144,129204562944139),(1145,8966171557803494293638),(1147,12148097178),(1148,819754099772031030),(1149,16980476061),(1151,8486466157489234174016),(1154,106114684625049),(1158,136905506963637),(1159,139101174431920),(1162,9298023808193931870364),(1164,824252201505603735),(1165,98416425255046),(1168,1115127104774152607910333941118177508008804358),(1169,1089971177127100555),(1172,8929093426470473384082),(1173,216198623187427345),(1174,8523224525001234464906),(1175,11031603344631304355874),(1176,132504104665261),(1178,508942495175229454),(1179,1139547611231748280),(1180,116009148244110),(1181,13557293213),(1182,824246153117778006),(1183,963870386017198219),(1184,824257148771033226),(1187,4501523527323087593514),(1188,1139547611231772898),(1189,711647911263723535),(1190,927828394320977935),(1191,1035941176207663182),(1192,56630687948814),(1194,10671595670),(1196,134156727894231),(1197,72544035606954758604668942),(1199,7600923336362504347663),(1201,869293696008708231),(1202,7121253958802984001682),(1205,136905372475561),(1206,103365972697247),(1207,116009886498963),(1208,864790096045736000),(1211,824256600088977543),(1213,100616455315603),(1219,139100838895797),(1221,968374535870177414),(1223,96218744242310),(1224,968389380350853254),(1225,1080990366620901488),(1226,118209245438111),(1227,7932924197847889428614),(1228,968374537145409671),(1232,963870386016215063),(1233,1974499),(1236,1237139),(1237,10335936651),(1239,1135043453794582643),(1240,1035926881885814886),(1244,9150620988537844391975),(1245,16309215386),(1246,1720477),(1248,580990743364321294),(1251,131955691208848),(1252,391843957598109727),(1253,9150620989090956525687),(1254,1974425),(1255,1058445978594369566),(1256,101167351980179),(1257,35667554911710304667295782),(1261,134705946468527),(1262,8892199938323725557814),(1263,7121262966551994310710),(1264,11476877451),(1266,68727597850686),(1267,355820107844632593),(1268,531481386717667350),(1269,508942495779250208),(1270,544983389170819097),(1276,9150233644879191466009),(1277,9298194954321929101383),(1281,100615985512601),(1284,3800421135787424604191),(1287,15772344523),(1288,1116991675178483832),(1291,11745353867),(1295,9298239976027773534337),(1297,1053945678844510380),(1300,9298276039463032791223),(1303,76171477315285562605101225),(1308,100067303014454),(1311,15705333935),(1313,299617156619161784526542594073),(1315,133603012305031),(1316,828762948294205575),(1325,355810761995763743),(1326,4722659247634904244241),(1330,8486213926217247629345),(1333,134156727763127),(1334,136355885269144),(1338,12953313437),(1341,1094501717473943687),(1343,1253521),(1350,139104865894553),(1351,4169256928722756698144),(1353,139104933011644),(1356,1117024662808698958),(1359,139104530112700),(1360,1117024664419311718),(1364,1089998668676251814),(1366,136355683942519),(1368,139104932561077),(1369,103916131229862),(1370,2039953),(1374,9298023803246062305434),(1376,4464621008333423632416),(1378,3800470679781707800623),(1379,138546787516518),(1380,391843957598208031),(1381,1134992328047509628),(1383,126456051982423),(1385,864786796167815192),(1392,7084333430913241235519),(1394,136902151053457),(1398,569514684835354546158457716783),(1402,43435205845006),(1404,1135039063197180016),(1406,126458199982199),(1407,4722659249833994739744),(1408,1117019162029252638),(1409,1080962878159519856),(1412,126456051982451),(1413,8892199937224146821292),(1417,8855473083357954695207),(1420,1135043457754038391),(1421,1135035759562022942),(1422,1135035758622498832),(1423,1080963428250927248),(1425,12953428113),(1426,1117024661198004336),(1427,133603280740491),(1429,1139516820677820584),(1430,136355683680375),(1431,64986515114354248252702858),(1432,531472589483597849),(1433,1117024663345487984),(1434,4759723889612741337113),(1436,4353895502396998934550),(1438,4353895519991131004953),(1439,16712089812),(1441,13623746574),(1442,1135043461848514770),(1445,136355684073591),(1450,138554707419259),(1452,1080990362393010288),(1463,1135024762096869462),(1465,963857189662777374),(1467,1080990368768385136),(1468,1080992568866095151),(1470,1116998823144915064),(1472,247723820847513614),(1474,4353679326865904680982),(1478,4722915986900672438303),(1480,824252750724522122),(1490,463918595676954641),(1495,9297870667660967288857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573949 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc1b887cd0e81 0x58c0f5420b82ee 0x83644e85f282c7 0x83426481010db1) (w 0x103c208833b019e 0xe401a87410846 0x1cac4d840cf83d6 0x1fcc47c840f0146)) (q (w 0xe425c84b5101a 0x1682080c38303d6 0x1c84148420d91be 0x12d42de817f041f) (w 0x92c0f580390972 0x1504051820e8437 0xa8c10d84cb0b86 0xe0c13c8101143e))) (q (q (w 0x12e425a824b019e 0xe4105803502c6 0x33e0c1817703d6 0x5bc21483df0645) (w 0x1cc0028029049e 0x28c02a811f062a 0x170c2a085230f96 0xe4265860b0bca)) (q (w 0x61c0c2812903d6 0xd041ab4101890a 0x33401486750722 0x61401380730e26) (w 0x47c02a85e10c0e 0x5fc18a8005049e 0x17842de853b0a3a 0x40431182f10c0e)))) (q (q (q (w 0x5641d68497089e 0x59c0bd81f7041a 0x61c0948a1f01ce 0x72c0f58039006a) (w 0x1972002c37d0706 0x1fcc20789b1166a 0xe0c002896b13ba 0x82c01a816303ae)) (q (w 0x3840c181770072 0x33c16f82a505c6 0x7e42db400583d6 0xb8c07080050e82) (w 0x60c0f58163019e 0x132c28e400582ee 0x132c2de40278a46 0xa60f580390b86))) (q (q (w 0x1ce30384cb0c15 0x3362bb84cb0ae1 0x33e10a809f0029 0x38625c84b50471) (w 0x26c2080c1cb1381 0x4a64ee840f087a 0x72c00280390442 0x5660f581f503f2)) (q (w 0x58e2e184c90b81 0x5660f5815905bd 0x18ca0b3c4cb0a81 0x25b4066416f8972) (w 0x10240f9802702de 0x140e581eb05be 0x7aa0acc1d502b2 0x5660ac817785c2))))) (q (q (q (q (w 0x61630a84cb0c1d 0x7ac151840905c5 0x5640f582a702b2 0x56415381ea830f) (w 0x78403680c883af 0x5bc066810b079e 0xe410b83770706 0x9c3a081b103d6)) (q (w 0x33406780e080db 0x61406c810b029a 0x86431780870106 0x7dc0bc828900da) (w 0x75c3a08029143e 0x61c0e582d90352 0x7fc00281eb0072 0x2364036c1590446))) (q (q (w 0x7ac15185b68107 0x33604181590446 0x3660f5803902c5 0xb8c12580cf0f65) (w 0x36401c84b5020e 0x32206cc1eb120a 0x42c086801b1376 0x85c48280d900ee)) (q (w 0x5640ff80390512 0x38604181eb019a 0x21c06c810b00ed 0x33407082190512) (w 0x7fc0f580390106 0x4a203bc1590446 0x1dc0e581a903f2 0x88c00281eb0072)))) (q (q (q (w 0x7ac153806d02b2 0x254401a406d82b2 0x20e226801680ef 0x3360bb80050201) (w 0x36630e84cb0c2d 0x11625184a50089 0xbcc0bf87890dd9 0xf441bb83c3006a)) (q (w 0xe6415182a11606 0x12cc1f283e3060a 0x140f58039096a 0x6140a380d90e82) (w 0x36604b8029029a 0x1143e580db0f7d 0x6c40f582a501ce 0x49c039874100da))) (q (q (w 0x9c014814b0292 0x25c311853b0bc2 0x61420d80cd01b2 0x1cfc04b8029029a) (w 0x25c01380050972 0x11604b8741156a 0xcfc1cc84390105 0x5fc051816680e7)) (q (w 0xa601481eb0072 0x1425c80450375 0x1604b87410706 0x11636887c5126d) (w 0x7ac06682a70009 0x10c02a8a98800b 0x19ec3c68339065e 0x25c3a0800503d6)))))) (q (q (q (q (q (w 0x116022826a8147 0x11401380550419 0x1b40bd81f7092e 0x7ac13c8005012e) (w 0x7ac13c82e30146 0x2ad439340458146 0x2caa036c1eb0812 0x7ac022806d08ca)) (q (w 0x11605180970362 0x9a036c67b03d5 0x237c2d08055156a 0x28c002809700da) (w 0xad40e34005808a 0x12aa013c1eb0572 0x1164a4845b07ce 0x2ad446f89c7167d))) (q (q (w 0x27a41064045808a 0xddc01a8029096a 0xe420a8045030a 0xa646c800503d6) (w 0x116002840d0e81 0xad40bb406d8052 0x2174002409783d6 0x1dcc53640a380da)) (q (w 0xad40148339095e 0x25c0d880a3163e 0x1204bc1eb00da 0x9c14040a3881a) (w 0x7ac01c8029012e 0xa40228005081a 0xe41538280804f 0x9c0a0806d03d6)))) (q (q (q (w 0xde403b40278052 0x2a6402180550072 0x9c53f81eb0cf2 0x28c00284151542) (w 0x1d02002c0270706 0x143f681d50826 0x1dd400b40278972 0x10e22480168053)) (q (w 0x2cfa022c82b002d 0x102416f837d09aa 0x7a40f181ef143e 0x12e400287ed03e2) (w 0x9e01381d503d6 0xb8c20482a302ed 0x104c01381d503d6 0x1625c80050fda))) (q (q (w 0x266428080bd06a1 0x19445a5864b0426 0x9e20f80f7083a 0x194202ac0b70509) (w 0x9e013841d1396 0x18a2036c07b0715 0xb1c198800500fe 0x186c3ce85c1004e)) (q (w 0x15d203bc4130832 0x18a03bc0770d66 0x9c15384c70832 0x46c016407b800a) (w 0x14fc03d85d50e1e 0xa3c2ba829b004e 0x131a016c0050b82 0x18b4310407b800a))))) (q (q (q (q (w 0x72c0e4841300c2 0x1064157806280c3 0xb0a03fc1531422 0xa6c47b807f00c2) (w 0x15d4013807b052a 0x1863ce85c1051e 0xab429081bf1421 0x1754030803f023a)) (q (w 0xfe2ba829511ee 0xfc4b1890516f9 0x1e7414a88f7005a 0xa6403b86550566) (w 0xfe20c83ea805b 0x1401c8807004e 0x24016887302ea 0x9c2634061852a))) (q (q (w 0x32c0168349000a 0x18603085010422 0x1f540d483310579 0x1b1420982410392) (w 0x248c01c880700ce 0x18420c88f7052a 0xb4013803f005a 0x1d72013c299000a)) (q (w 0x11a016c38b011e 0x3400480210caa 0x186050888a807f 0x19e29c849b0a81) (w 0x1de2fa849b0bd9 0x27ec03fc49b0c19 0x20a204bc07705ea 0x1421640a1800a)))) (q (q (q (w 0x142c08d85068147 0x49408e8526817b 0x49c5c240bd817a 0x1429240cd8256) (w 0x36e0028b8c81b3 0x702070c0050669 0xd3400b40e7800a 0x49e22380168203)) (q (w 0x5a094c44b002d 0x195400b412b873e 0x52e00282d48293 0x8620a9c00505ad) (w 0x116c00b41598862 0x59e002848e82c7 0x5a0b7c43106a9 0x110c00b417786a6))) (q (q (w 0x5ee002842a82f3 0x5a0bfc0050849 0x85c00b41858426 0x6fe00282d0830f) (w 0x1b2a0e0c4310d9d 0x1437541c78862 0x75e218874483ab 0x5a0f0c7b7002d)) (q (w 0x1e0400b41e9901e 0x7be40f801683d7 0x5a0f8c3f7002d 0x1419441f3908e) (w 0x7de41f801683eb 0x5a0fcc0051141 0x10c4195420b8f52 0x83e4588016841b))))))) (q (q (q (q (q (q (w 0x22f2109c86f002d 0x10c43d242178862 0x86e28280168433 0x5a10fc711002d) (w 0x10c44944221921a 0x89636880168447 0x5a11fca29002d 0x291c00b426b92b2)) (q (w 0x9e63e9801684e7 0x5a13dc645002d 0x28bc00b4283911e 0xa3e21883c8850b) (w 0x5a151ca6b002d 0x26ec00b42a5914a 0xace2188a8c855f 0x7b215aca93002d))) (q (q (w 0x1431a41ed8862 0xb1600287468573 0x2ab2163c00514b9 0x1457f42cb8862) (w 0xb5621886f485a3 0x2d2a16bc43116a9 0x1eec00b42d98862 0xb8e27d801685b7)) (q (w 0x5a181c3ef002d 0x10c425e43118882 0x6ce0d98016862b 0x5a194c65f002d) (w 0x10c4378432b8fa2 0x2360468016865f 0x5a198c4311659 0xf8400b433394f6)))) (q (q (q (w 0xcde3dc8016866b 0x5a1a0cb27002d 0x23cc00b40e581ca 0xd1e21888888687) (w 0x2aa2040c4310101 0x1e7400b43498862 0xd46218888a869b 0x5a1a9c0051095)) (q (w 0x5f400b435587b2 0x7ee00281fa82fb 0x5a1abc8ad002d 0x10c402e406980d2) (w 0x10c4002801080bb 0x6be0d780168023 0x5a17fc2ff002d 0x10c4015407980f2))) (q (q (w 0xd8634480168057 0x122185c30b002d 0x10c443b40498862 0x5760ae801686d7) (w 0xeaa023c431008d 0x10c421f437d8862 0xe6e35580168723 0x5a160c0050581)) (q (w 0x42400b439f8766 0xe8e1d180168213 0x5a1d3c3b9002d 0x11ac00b43ab953e) (w 0xece28c8016875b 0x153a1dcc0051069 0x2d1400b43c98862 0x40e2188102879f))))) (q (q (q (q (w 0x3e200bc199002d 0x6f2002c431000a 0x10c403040f98862 0x1ec15f805280c3) (w 0xa9c16786b880a7 0x1b4014419990da 0xe41d6841d0742 0x88a036c1990832)) (q (w 0x1b401c8995005a 0x1b623e807a805b 0x14c07983770059 0x7144b78990805b) (w 0x1b4c20e84f680a7 0xb6364802d0902 0x14a0ccc9970d2d 0x3cc05d81110d92))) (q (q (w 0x6f614d81be80a7 0x1b2401680530331 0x106402382ae805b 0x3cc35980f3005a) (w 0x12bc2028466805b 0x32c03d40538962 0x7164f285c28333 0x16ec1d889471471)) (q (w 0xfe43e789db0306 0x7143b3884503ae 0x27920ebc5c10196 0xafe2e082238196) (w 0x1344167c419008d 0x170419881d70b62 0x14420ebc3770196 0x170a1d6c11f0672)))) (q (q (q (w 0x157415f85bd068e 0xddc2e081d70fda 0x1dcc1bc8015075a 0x3e215fc5490196) (w 0x85c45182a7068e 0xdc415f85b1038a 0x170406581d70ee6 0x11c03d41c586ee)) (q (w 0x16c409080e283af 0x14b42e080350136 0x86418a87c900f6 0xd423d80cb0a92) (w 0x1a2c0eb40e3838a 0x11ec06580e30f96 0x170a071c1c5006a 0xd423d80e301c2))) (q (q (w 0xd2070c0cb038a 0x88c2e083770022 0x23ea0e2c4990196 0x3841bb87cb062a) (w 0xa5a0ebc1c50b86 0xfb434c816f011e 0x3a40488397137a 0x85e02382190562)) (q (w 0x75c10b83310331 0x38607081c50b86 0x5fa0e2c50d0b71 0xfe416d85b9078e) (w 0xd741ac81ef03e2 0x15ec2de85c101c6 0x277a071c33b156a 0xaec3ef82e1130e)))))) (q (q (q (q (q (w 0x16f416d81c482ff 0x1704387835903e2 0x15ec19d816501c2 0x29fc0bf8339156a) (w 0x59425740e381c6 0x35c08241658576 0xaec29682df0f92 0x14442b084e90232)) (q (w 0x35c26f417f81c6 0x12bc08284930452 0x35e0b287df0576 0x14b41bf86411275) (w 0x5fc06b85b1024a 0x16c206bc0e30a22 0x35c2a481230136 0x1fb206bc0e30a22))) (q (q (w 0x1a1c0ed83c71472 0x35c2e180cb0efe 0xf1c2dc84150b76 0x1abc1c185c1090e) (w 0x1f34288852d0b7a 0x1524177857b075a 0x47c3e4852c81af 0x35c2a4835f0a22)) (q (w 0x14b453f851081af 0x35c2b08113022a 0x29fc29640d78a92 0x16c409185110242) (w 0x66206bc54901ae 0x9dc06b40e38c9e 0xc7c00f807a81af 0x16c438781bc820b)))) (q (q (q (w 0x12c41ff87c8823f 0x48e15d83cd0502 0x2420b2c2b105ed 0xddc57e40918612) (w 0x19420ccc65102ff 0x103402341bd881e 0x75e1ee817a838b 0xddc3b981ab03d1)) (q (w 0x6ae10d80930202 0x12c20f4c7c709c1 0x7a42e18845023e 0x1074363411f81ae) (w 0xdbc05a8377023e 0xc242dd83a105fa 0xc140d583990ff6 0x2d60808729066e))) (q (q (w 0x1dca08fc40d0b79 0xeec18040b5816a 0x4a41ae82f1060e 0x1a5c042808b06de) (w 0xcdc1c58041016a 0xe12020c1ab0202 0x3fc31d826f03f2 0x2b82042c09b0fda)) (q (w 0x1934075824902be 0x20ec2af86db0e16 0x26c31d87ed010a 0x49414d8152810b) (w 0x1054287876901f2 0x12c2d6825f0ee2 0x2b4c36d80ef02ae 0x2140f380af0c9a))))) (q (q (q (q (w 0x18ec3f6859d081e 0x2452042c41d0136 0x1841b580390faa 0x1bbc16687e90eba) (w 0x3cc08383bf063e 0x18620a8085083a 0x1ea042c19f0311 0x2c6c03d40af8936)) (q (w 0x3e6010807a816b 0x41207fc14d1391 0x41620d8b09008e 0x8aa094c3590ced) (w 0x2924025415384aa 0x178a0f3c14304ca 0x17640d7857f08e2 0x176c10585e283d3))) (q (q (w 0x16cc2a3847d08ee 0xba4172807b03d2 0x106c2ee41e995ea 0x7a42cd85b3029a) (w 0xb240dc8af50bb2 0x7a43e385e483d3 0x15920f4c2eb05ce 0xb9426641ef899a)) (q (w 0x7e62ec81f185ce 0x85e17582e50c6d 0x86617582e50fd5 0x1e8c2b2421b8bc2) (w 0x177420d85d903e2 0xc820f8c59f042e 0x85e2ec82e705ca 0x7c424085dd0836)))) (q (q (q (w 0x17720f8c217083e 0x7e42b24223883a 0xe2c19b898b060e 0x16cc2cf81010ee6) (w 0x40438e841d03e2 0x17620fcc1f10b66 0x1640f442298642 0x7a63b280f30aca)) (q (w 0xa0617482e506c5 0x6bc0c2879b03d1 0xe42e281d90bbe 0x7a62cf81f10b66) (w 0x1f2c0f4840f0bc1 0x105414084750bc6 0x7a620e81f90bb6 0x17920fcc4130435))) (q (q (w 0xbac17387c7043e 0xe842ef81f10b66 0x7e410dc5e303d2 0x7a42ee84130bc2) (w 0x8642ee41f98832 0xb940da83268433 0x105c2ec81ef05ce 0x7e4172859f05ce)) (q (w 0x7c417f85b2836b 0x178410c821a83df 0x6d60f481b503de 0x16ca0f4c0f306c1) (w 0x7aa0f7c1f10b2a 0x105402341f9877a 0x6d42cf847103de 0xb9446f82288433)))))))) (q (q (q (q (q (q (q (w 0x86610c85e305ce 0x17740da847903dd 0x85a0f7c59f0432 0x7c42d981ef0b36) (w 0x16a41b185da83df 0x11e41114217900e 0x1ea10cc1ef036a 0xe417482e5042e)) (q (w 0x8640f885b303de 0x6d60da81ef059e 0x7be0f3815510c1 0x19e40b289cd0679) (w 0x554005416594fe 0x117410482c08017 0x16420680390bae 0x45c06282cf0fda))) (q (q (w 0x3cc2ac86710aee 0x12fc07480f501ee 0x17d401c85d7008e 0x26ba08bc4990b36) (w 0x65412f8299001e 0x31405b86710722 0x126401c85d7008e 0x3e1258401022e)) (q (w 0x6540c78a490261 0xb44206845c82ab 0x55401c85d70fae 0x92c200800f048e) (w 0x3e08b80470932 0x11c4f5840d0db9 0x3c24c80390bae 0x46c1bc8540801f)))) (q (q (q (w 0x126401c85d7001e 0x3c2038576801f 0x12fc15b81170932 0x283c023400f808e) (w 0x1d2c219805a822f 0x12ec25f80f30aee 0xe444d7836b0932 0x3c2e1837506e6)) (q (w 0x63e08b87430932 0x1260c78049008d 0x63e0a684150c29 0x304088804d1701) (w 0x64c3f6818301e6 0x6543a18131097e 0x3c2e18049008e 0x12fc0dd41958932))) (q (q (w 0x1640ca857683e3 0x64c3f6818303e2 0x126425f80470092 0x12fc0c987ed031e) (w 0x3c2e18049008e 0x105c2fa400f8932 0x11c24c800f031f 0x3c1f98048801f)) (q (w 0x9dc5d7400f808e 0xbc41a283888093 0x3c08b8047041a 0x656098836a822f) (w 0x3a0f8c3f30719 0x4642b14209872e 0x2f605e852f0a26 0x15da08cc1d90585))))) (q (q (q (q (w 0x48408d85590d06 0x175c53a80488243 0x1e8c5d740498242 0x105401040498092) (w 0x48623b823503fe 0x22c17e80f70265 0x8408082af06de 0x4ce11682e28117)) (q (w 0xd340ab818d10c2 0x3bc1ab81850506 0x68c4038803125a 0xbbc20e81f4841b) (w 0xf4c401820d02de 0x18fc49641f58346 0x68c40381f50422 0x19340c6875c841b))) (q (q (w 0x201c030820d048a 0x18620e81a307a6 0x8b448c818d0d35 0x55c2bc830b01de) (w 0x7dc139824501f6 0x18415181850506 0x68c1e9880703ea 0x195c01e878880c3)) (q (w 0x184200892d01e6 0x201a030c1a3100e 0x201a07dc1a3088a 0x169a0c6c1a31046) (w 0x63412088f1076e 0x168c17a88070986 0x68c1e985a501f6 0x6360a3801f00c2)))) (q (q (q (w 0x11540d186bf100d 0x201c0c6864d15c2 0xd9a0c6c1a307a6 0x130c0c68247013a) (w 0x169407d85a305ea 0x7c03081a307a6 0x3bc39e834c81f7 0xf4c40382730af2)) (q (w 0x127207dc0fb0346 0x68c40380fb0172 0x1b140f240fb80c2 0x6360d1880701f6) (w 0x13dc28189d303c1 0x7c26188e7127a 0x68c40380bf13a2 0x3ec47783a1028e))) (q (q (w 0x7e030818d0482 0x201c00f81910eb9 0x63412080fb0346 0x7e0d1880701e6) (w 0x3bc49e84c509ed 0x2fc04e89d100c2 0x1860d18807031a 0x68c40389410319)) (q (w 0x184359801f0486 0x7e0d1880701f6 0x152a005c1e70015 0x5d440340618346) (w 0x4c207dc0610346 0x3ec0d1880712f6 0x278432640fb8322 0x18440383d30222)))))) (q (q (q (q (q (w 0x201a0bac0fb0346 0x68c030818d8216 0x201c0ba803b0c9a 0x3ee07d81a307a6) (w 0xa6411e81a30319 0x3ee00f806101f6 0x8ec14c84d90f85 0x201c00f806101f6)) (q (w 0x1ec00fc0cb0346 0x28600f80a080c3 0x8d2057c01f015d 0x18c42fd40cb803e) (w 0x2ddc5ac82ae81f7 0x11ec07d417581ea 0x943b240fb81ea 0x120c15785fa804b))) (q (q (w 0x20c09580250b7a 0x2407d814902ee 0x960ba80f5001a 0x20a07dc4150c1d) (w 0xe3c004814907ea 0x5d600680f502ee 0x5d404181a10741 0x3d40bb80090292)) (q (w 0x7c008400d801a 0x3d4047838a8023 0x9420b80f88107 0x182047c01f011e) (w 0x23c00680250206 0x282407d400d81ea 0x1fb42fd838d060a 0x256a047c01f11de)))) (q (q (q (w 0x1e2420a804d060a 0xd3c2fd800d1272 0x15c207cc03f0e9a 0x3d401f80f9011e) (w 0x1d341a7800d0bde 0x20c00f802500f6 0x9600f8a42801b 0x6da01fc01f0371)) (q (w 0x7c0dd407b803e 0x23e00f814a8107 0x8da07cc01f09a5 0x7c0df40fb803e) (w 0x52e00f82328207 0x1c020bac01f0471 0x7c3f64177803e 0x68600f8468831b))) (q (q (w 0x2482018c01f0061 0x2a3a0d1c01f036a 0x7c0fd41b5803e 0x39e00f80e6836f) (w 0x155a0dcc01f0771 0x7c06941bb803e 0x6fe00f81d081a7 0x2d2002c01f0009)) (q (w 0x7c03640b5803e 0x7e00f812080db 0xd32090c99300c1 0xa6c08141d181d2) (w 0x796062830b03c3 0x18457c82a700f1 0x3600684fc80f3 0x79e08088b70715))))) (q (q (q (q (w 0xbf418183a10355 0x1e41d041f586de 0x6ac1bb8303164a 0x7c03040798072) (w 0x18843928b250742 0x6ac1bb85bd0606 0xabc45b8379018a 0x1e604e80790ba2)) (q (w 0x40403c81f503cd 0x31620f818c80f3 0x5d20d5c4751661 0x41c06741e78906) (w 0x962398024819f 0x1820facacf0635 0x71c030417182e2 0x7ee16a8060838f))) (q (q (w 0xd2106c2d900c1 0x14242a142178022 0x5a210cc5630aee 0x5a4030421b8a8e) (w 0x8a602380608447 0x2c24030422d9612 0x80e10181748467 0x150211ac68f00c1)) (q (w 0x49a11bc7c90092 0x9bc2cc41278922 0x166455a82848473 0x3940aa82ad0552) (w 0x74414182730df6 0x694074835681cb 0x394131826d0b32 0x4742a081d10a46)))) (q (q (q (w 0x175c083811b073a 0x2dc11a40e58072 0x8401c83c103f2 0x41e11f83a1030a) (w 0x1a3c0b981e503d5 0xe8c11380610b32 0x6140108107147e 0x8fc12580390bae)) (q (w 0x18a42398060820f 0x4ae11f812b0c2a 0x17d42f3840d0c45 0x175c0c2812b0b36) (w 0x632095c1070072 0x41c09581558832 0x6344f586228257 0x3ac338815b081a))) (q (q (w 0x23c441c81eb06c2 0x8fc083812b0aee 0x92c01c85d7030a 0x175c1258102820f) (w 0x13ac56541038072 0x2af40818273048a 0x6140a182ad034a 0x1662081c29b0072)) (q (w 0x61414181570266 0x41c11382388257 0x117402c866e8267 0x7440c182d10aaa) (w 0x51c0b08141057a 0x4cc14182730256 0xe42eb829b0206 0xc2c1224103831a))))))) (q (q (q (q (q (q (w 0x2b1a095c18504e6 0x184300847f13d6 0x63401c85d70302 0x614010824b0682) (w 0x9941378599054a 0x4ce081812b020e 0x51c0418059035d 0x9ec0c1813303d6)) (q (w 0x19c2081c18d0206 0x9140be84eb0f0a 0x4ce081818504e6 0x16640c581e10521) (w 0x92c083826504de 0xe42eb81850266 0x3bc55e41038206 0x2fc1858671055a))) (q (q (w 0x7a40c280390172 0x41c132826f0b32 0x148a05cc1030aee 0x6440c689e70ee2) (w 0x19c407782990306 0x6bc05c81f704e6 0x175c0c281030aee 0x1af433840b98072)) (q (w 0x15dc0c281f704e6 0xa72081c0b901ca 0xd843858b910076 0x15dc01c81850532) (w 0x40e08180b901ca 0x3ac338839f0c71 0x3942bb810301de 0x192c03040b98172)))) (q (q (q (w 0x175423a806081cb 0x40e1ac816e81d7 0x5d2083c4130319 0x12640304133814e) (w 0x5be57e806082c3 0x6320b9c14d01f5 0x84030417d805a 0x7864fc85748303)) (q (w 0xe4091832f0211 0x3c19b410986ee 0xc5c0f080e70212 0x118417683770ee6) (w 0xe406b801509da 0x15640dd855281cf 0x39e1bc80e68213 0x22a091c41d0319))) (q (q (w 0x494290408b882a 0xf1438781670baa 0x741a4801506ee 0x35c23e810f00be) (w 0x30417e837901ce 0x92414486f6821f 0x304087815f0216 0xbf4080836e821f)) (q (w 0x182060c10f0182 0xb64114810f8412 0xcf2060c0c106ee 0xe54443888503e6) (w 0x118405e40c18182 0x39c1bc80bc82bf 0x57a060c4610182 0x6320afc0e706f2))))) (q (q (q (q (w 0x194403041bb8392 0x7862c785d48393 0x42c06186d300dd 0x43401e803b02be) (w 0x1fca037c15f01de 0x4e409d81250cd2 0xb40098071027a 0x39c0af86d30ce6)) (q (w 0x4e03784610182 0x255403284c10161 0x1b4c00986a50ce6 0xb606080e702be) (w 0x19cc01683790725 0x30407380130d4a 0x1b2009c15f0da6 0x1dc030402d808e))) (q (q (w 0x1b60c5818c80cb 0x2b140ba81ff00e5 0xb2c030406f829a 0x1ce12d801e80e3) (w 0x3e2058c09b00cd 0x28401a40c18536 0x3be356806081cf 0x8a2092c1ab0a5d)) (q (w 0x11dc020413d882a 0xc64419415f8c9e 0xa6c0bc84ae8317 0x77e0ef808e83cb) (w 0x77a0f4c29b0805 0x99401141df84a6 0x7ce0f983728047 0xcf418b889503e9)))) (q (q (q (w 0x11b40d541f58072 0x7de18986368357 0x6320a8c1510319 0x56c0c641938326) (w 0x1ae035818c82b7 0x6320cbc1b1032d 0x78c0c641918322 0x25604a818c83c7)) (q (w 0x6320fcc1b1041d 0x25dc0c6420992ca 0x89e4cc818c841f 0x127204cc1b10131) (w 0x6c43b242358362 0x8f60d883428473 0x288a11fcb2f0319 0x6c416642418362))) (q (q (w 0x91e3c2818c848b 0xe9a129c3a90319 0x9c0c641b18362 0x97e195818c804f) (w 0x632131c98f0319 0x285c0c64265859e 0xbe009802e831b 0x4c085858b0219)) (q (w 0xa060dc856c84db 0x183a092c8ff0249 0xce405e41f783ee 0xa761c182858f96) (w 0x15dc08e8ab50a45 0x3c60788336823b 0xb64132c26500c1 0xa9658080608547)))))) (q (q (q (q (q (w 0xa9e2ba834b0a19 0xaa62b3894d0649 0xe2a132cb0904c9 0x23dc156c2990792) (w 0x126c12b85d68563 0xade08083ce84af 0x52400b87870375 0x404436820901ee)) (q (w 0x82614482b4802f 0xaee13781510095 0xafe0aa859700c1 0x6a40ad839f0375) (w 0x4ee12382bd0276 0x158207cc29f01f1 0x7bc131415b8502 0x64c11441ef80da))) (q (q (w 0x86a0c9c2b10ca2 0xcfc0308b1b012e 0xa1c0c0421b8ca2 0xe2a109c38b0426) (w 0xd40aa82130436 0x19440c980c5055e 0x86e03380608427 0x41c255818b0719)) (q (w 0x25c13a81688317 0x5140c581c91636 0xe2c19f82130532 0x314157803502aa) (w 0xa3a0a2c6510326 0x3e42e14193850e 0x3e62d882770a92 0x10e14380d10085)))) (q (q (q (w 0x3460aa80470391 0x84e14680210391 0x84a123c2890301 0xada109c14502aa) (w 0x5e1d98093002e 0xb7458d80dd02d1 0xa40ff82890392 0x5c04d80350766)) (q (w 0xe840a280f50426 0x18200bc0d102aa 0x26c00b81e304a6 0x55406886510766) (w 0xc643de40178426 0xadc14484b1066e 0x1ef2014c1010126 0x12bc25881790ff6))) (q (q (w 0x19440c080dd8512 0x78e24d85d68303 0x2b24129c2570e31 0x7fc030806302d2) (w 0xd432882470522 0xa410980170302 0x34406281550742 0x2c6c0dc4017828a)) (q (w 0x60400b856d0ac2 0x51406880c502aa 0xa61048224802f 0x62a068c3770429) (w 0x2540aa81630052 0x18404b8366812b 0xe0c0cc80d1006a 0x554062809506ee))))) (q (q (q (q (w 0xbb200bc01704ca 0x9dc04acab50706 0x160c4a884f6812f 0x4343cc804d00d6) (w 0x5f401a80f3031a 0x175200bc017018a 0x8ec0f6406b824a 0x81c0c98184824b)) (q (w 0x54411f80e4828b 0x165c0a2873310c2 0x6440368155002e 0xd5c0228042828b) (w 0xe8400b82a3030a 0x9a021c14502aa 0x5c021834d000a 0x8c0fd402782aa))) (q (q (w 0x1b40f788610736 0x5c15d81550b2e 0xf409281ba8047 0x6a41bb838d06a2) (w 0xa64108855f01be 0x8c1a682bb052a 0x5540628017004e 0x2acc02a4027820e)) (q (w 0xf601c82430492 0x89c177820f0709 0x3d425882630816 0xa340368155002e) (w 0xca2021c0270516 0x10c15181b3011a 0x6440aa83a1002e 0xf2021c107004e)))) (q (q (q (w 0xf6113812f0272 0x392022c3870ad1 0x9ec046825f007a 0x165c1d082a3030a) (w 0x55400b8043004e 0x5a011c023007b 0x3dc27b4043857e 0xb5423c822701ea)) (q (w 0x10e01380170086 0x8940e8808d0275 0xe4021827b0442 0xf401381550742) (w 0x7ea011c023002e 0x5542cb802786ee 0x8c00b803d030a 0x2743d940178246))) (q (q (w 0x16c437c81748047 0x10e0f8822c807b 0x1562fa89fb0649 0x17d2021c0430559) (w 0x170c30a87e1076a 0x3c5b784990dba 0x8ac53f852e80db 0x23600b85b1029a)) (q (w 0x5a019c0330645 0x296c2f940c59582 0x105c03640e59372 0x24bc018406d808e) (w 0x24bc0424031833a 0x9340a54085833e 0x4742eb41078402 0x1244e68390823b))))))))) (q (q (q (q (q (q (q (q (w 0xe0429b40498932 0x29605282028247 0x26c2e683530245 0x5c149886c8247) (w 0x49456085cc824b 0x183c00b81230c26 0x5c02c8782824b 0x4bc2068124825f)) (q (w 0x1c2c48741258ada 0x183c0ec85cd025f 0x185409281cb081a 0x296c0c74125802e) (w 0x4e624c8047002e 0x14c209dc731002d 0x17bc2e380fd14fe 0x14420b809b0a2a))) (q (q (w 0x11c09c813b00b2 0x3b2028c017029a 0x26c2b189eb1136 0x71402885710aee) (w 0x11c24c8125002e 0x17d2028c0430466 0x23dc20b8183043a 0x1dda076c499008e)) (q (w 0x18ac44d808d14fe 0x23600b81cb025e 0xdec01a80a701a5 0x5c0a681530a76) (w 0xe9417840d38556 0x34c310885f006a 0x4940a6808d03b2 0x129a046c0170f5a)))) (q (q (q (w 0x4bc0468059082e 0x53458481c501da 0x8cc0238499024a 0x1440e580170086) (w 0x4bc2068268811b 0x1440e5808d0aee 0x12640238043002e 0xb7a028c0e10466)) (q (w 0x8ca046c2a10e16 0x14a024c0510092 0x12602180490556 0x8cc24c811d00d9) (w 0x1240288043011a 0xfb414b4049802e 0xe3415588e90e9e 0x2c2411480430092))) (q (q (w 0x151c21b81748087 0x170c4fd814d014e 0x3c5b784170c2a 0x2c2400b82330932) (w 0x1260b08576801f 0xda2007cb09001e 0x2940d1405180de 0x100c0ec81df020e)) (q (w 0x257c47185e90b02 0x14e02c805705a6 0x3140ac81230c25 0x17ac2e685e703b2) (w 0x105c07a80170c1e 0x3c119840d0136 0x10d456240578086 0x53401f8175094e))))) (q (q (q (q (w 0x105c584801700ae 0x3c119840d0136 0x2c2400b8053014e 0x3c206809b082e) (w 0x14c08b803480a7 0x26c00740538466 0x15140188402801f 0x15c2018c1d903be)) (q (w 0x41c0188057881a 0x158c2b5855b07b6 0x14c2b6814d001e 0x8a40708b09002e) (w 0xb4070400f9612 0xc61968016805b 0x3e00784150059 0x13940a780010311))) (q (q (w 0x9740ce84db09c6 0x754161854d02d6 0x1224030400194b6 0x15c4467877e805b) (w 0x9bc0ab804a80a7 0xddc16c810e80db 0x1a2c3e5406f882a 0x25442e4408d80de)) (q (w 0x17342e3895f014b 0x3160078039002e 0x17fc2fb83c70145 0x430940a383b2) (w 0x1640ec85870c06 0x1640518951002e 0x14c2000c017045e 0x42f9855d06fa)))) (q (q (q (w 0x10541ed8017018a 0x6007808d00de 0x17bc2fd89510c1d 0x105400b800105a6) (w 0x164192400180de 0x12645b785f513f6 0xb540008061002e 0x8d2000c41500de)) (q (w 0x226400584f51352 0xaa2037c869002e 0x1574236852714fe 0x1bc2ba83970ad2) (w 0xe42b18571082a 0x1240008017001e 0x1054000856d08f2 0x1260e080608003))) (q (q (w 0x25c2037c0050c41 0x90414d82ab0232 0x23601c80df0abe 0x11c01c83770091) (w 0x1c0a024c00f0002 0x1802051c4ad0f36 0x11ec1bb85f907fa 0x234023804900c2)) (q (w 0x5c007800100da 0x126000801716f2 0x1240078039038d 0xa3a062c001008e) (w 0x37c04681410182 0xff431440d383b2 0x184238861b01a6 0x5c00780c5008e)))))) (q (q (q (q (q (w 0x2c0a024c0490002 0x31606f81dd1562 0x18423d83770bf5 0x4024806f008e) (w 0x37c44d86488093 0xcb41bb8b7280df 0xe42b18001008e 0x3c00b80490ae2)) (q (w 0x34c002857481a7 0x103c000c0490002 0x10340238026800b 0x2013c0050002) (w 0x1416c8229081a 0x1620d8001804e 0x9e000857f001d 0x5c18781fd0471))) (q (q (w 0x166c002820c8093 0x6013800f0002 0x10ea002c49901b1 0x404d82b304ee) (w 0x4f2007c001053a 0x9e000802f08f6 0x44c08a8005075d 0x11ec07480950212)) (q (w 0x9c021802f01ae 0xe72002c0010136 0x10c000809581d2 0xb5c06c4027804e) (w 0x26c01780d708f6 0x160008027000a 0x4c24c8081046d 0xbc23d800f00c2)))) (q (q (q (w 0x1401c800f8002 0x9e138804a800b 0x26c2bb84990021 0x3c0008005005e) (w 0x5640a181968003 0x652002c23906d6 0x7ea007c00100ba 0x65c14a4043881e)) (q (w 0x14617a80508097 0x43201dc03b06d5 0xc343a1405d80be 0xee01d800480bf) (w 0x42a040c7ad0ee5 0x246c05440898112 0x3c04481d30216 0x42a044c00109fe))) (q (q (w 0x2240fe82991722 0x12044c00109fe 0x85c04480170146 0x85a051c089008e) (w 0x11c00080a30da6 0x26ac36140a38112 0x2a632b86d30186 0x2a402380110cd5)) (q (w 0x4600080890146 0x1b413783cb16f1 0x11c36d8071002e 0x1c5c28b40c38002) (w 0x11ec2fd85f90c02 0x11c315868500c2 0x5c021c0470086 0x2a400887710186))))) (q (q (q (q (w 0x234400080890146 0x412008c0010146 0x4402480110112 0x20400240118112) (w 0x440048017000e 0x126081838a800b 0x160088009000a 0x18424c805516dd)) (q (w 0x444026841505aa 0x2c1bb80df0086 0x2e05f86e700ba 0x4400480810091) (w 0xf0448a804a8013 0x1c22b82490056 0x2fc088801d12aa 0x2c004804700e2))) (q (q (w 0x400b8011000a 0x1e007803a800b 0x43435b810b015a 0x1400b80011406) (w 0x6c3ca800e800b 0xe4000810b021a 0x5c05d803a8013 0x4085810d0072)) (q (w 0x21c11c400b8012 0x2400580c9127e 0x43400d8039002e 0x1a004c0010216) (w 0x43400d80090d6e 0x400b80390216 0x600080f3000a 0x40b1836d0f95)))) (q (q (q (w 0x16c413385cc800b 0x217a003c52f0ac6 0x27ac31085bd1626 0x1944387800704c2) (w 0xf541d5857a8013 0x22005c001017a 0xe5c01a800b081a 0x260028017082a)) (q (w 0x5a007c24b04e5 0x1fdc2e4401193d6 0x192c2b1852f11fe 0x17ec1f8860e8037) (w 0x164030835b0a76 0x5c00081af030a 0x6c13f801d8c96 0x103420a800b072e))) (q (q (w 0x1600b80050012 0x2629882550b69 0x764310801f0b79 0x6e00b80db03aa) (w 0x16c42e68481000d 0x9540288536800f 0xc26b402b802e 0x66c26e817509ce)) (q (w 0x12040a68aed0aaa 0x1c12c80cf049e 0x16c4297895f0b9a 0x42b1857d0b96) (w 0x5dc2a44003802e 0x2c4a003c5c304ee 0x27ac0038585081a 0x33c02089a0800f))))))) (q (q (q (q (q (q (w 0x1e0008017000e 0x5c4f5840d0241 0xc00280070976 0x852003c3db082a) (w 0x15b40a680fb0606 0x40038561139e 0x14ca003c415002e 0xae12a802b002a)) (q (w 0xac07c81d9023d 0x5fc47680d1002e 0x1c4768009000a 0xe1ed84150006) (w 0x1c3c035817314c9 0x2f410a8afd156a 0xc009802f01ae 0x742001c017082a))) (q (q (w 0x51c15e80830306 0xa0c0958141027e 0x1e00b800103f2 0xc0a008c01100ad) (w 0x6bc052802b8002 0x5c4af80010b9a 0x7201dc003082a 0xae403c851d156a)) (q (w 0x164003824b13d6 0x7600081af002e 0x6c4139839b09e1 0x74008824b0696) (w 0x1420a80170076 0x160008003081a 0x16408d89350a75 0x7440c18017035e)))) (q (q (q (w 0xa9c2b840118002 0x2ad401d8a650022 0x1034002839d017a 0x1c3a001c003082a) (w 0x840ff80cb0416 0x16000801701b6 0x22c0ff80230081 0x7fc18e40118042)) (q (w 0x36c0b4801900ce 0x7403b8074803b 0x253c032401d802e 0xee1bb86cc8047) (w 0x16c42e380cf000a 0x33c00240438006 0x1612002c0010082 0x27ac03c840f11c6))) (q (q (w 0x142da8009019e 0x10c00b80030002 0x1e410581bc800b 0x10400080170462) (w 0xddc34840478002 0x160218005008e 0x10e2e780af0bad 0x19418e848d01b5)) (q (w 0xc00080430082 0x160028015002e 0x1e420784610409 0x5c12a8231058e) (w 0x10600080410002 0xec02081f30d21 0x160008015000a 0xee00c80dd0cc1))))) (q (q (q (q (w 0xc000804300c2 0x36a020c005006a 0x7400080170076 0x1ebc0f2838a8077) (w 0x2403a801901ba 0x4020801d0076 0x1401a80170006 0xad40f485bc8013)) (q (w 0x660008017081e 0x64350850909c1 0x193c24182770a92 0xd40048acf0d26) (w 0x10a002c017000a 0x46c10d40098906 0x35c241800b0012 0x160018005005e))) (q (q (w 0x18401080dd055d 0x103c0d540098002 0x27ac2b888d90aea 0x95400b8009006a) (w 0x2605a85610a4e 0x2435881f30d29 0x2c6c05040098002 0x1584004802f0016)) (q (w 0x1600180050ac6 0xa0a004c40f0b99 0x27ac01f824b028e 0x66000801703b2) (w 0x2cca00ec9a30125 0x7201dc64b081e 0x40f9401d830a 0x91425681348083)))) (q (q (q (w 0x400b81010126 0x614020884f0666 0x165c00b83e90002 0x72021c003000a) (w 0x16400c401d8002 0x6600081af002e 0xccc27a80c10681 0x640ec839b16f2)) (q (w 0x4c000801d00f2 0xc0028043002e 0x11e14e808c8087 0x69c00083350af5) (w 0x2de403680470172 0x400280170ac6 0x11e00185cf0ba2 0x36c023847f0011))) (q (q (w 0x165c00081af002e 0x10c2e48003000a 0x31c11c40098ac6 0x40c2801706c2) (w 0x172400480ea808f 0xc00280430b2e 0xb04007800c8013 0x1b406280e901ee)) (q (w 0x36000801716f2 0x9e410f8493000d 0x64006840f1346 0xc0218047050a) (w 0x6bc00b80590012 0xea003c001000a 0x1c04a80610032 0x1402180470b2e)))))) (q (q (q (q (q (w 0x862003c0090006 0x2de4036806f01d2 0x5c2004c0170ae2 0x165c1428009081e) (w 0x1c0018005008e 0x10c00380ef0086 0xe00180050b2e 0xa002c0f3055d)) (q (w 0x69404c40038f46 0x3cc3ae87c3021a 0x2620b8002800f 0x14ec3108b130341) (w 0x942ea400d8b7a 0x3e29785b10b9a 0xee01a870f13d6 0x1732021c41b0005))) (q (q (w 0xc7c0d785b10372 0x9aa023c0010006 0x2402183a102c6 0xf1c0b340498002) (w 0x194438785cd0baa 0x4001831f035e 0x10c024870f13d6 0xc7c0d7801700f2)) (q (w 0xc20880010006 0xa433e88328093 0x10c00483a102c6 0x32014c0010006) (w 0x5c02180290076 0xc7c0d78049006a 0xa006c0010006 0x2c006c00d0822)))) (q (q (q (w 0x27ac57c80748017 0x86c241801704aa 0xc1c19b40298906 0x11a01dc00106e6) (w 0x11e00585cf03c6 0xa42de81690659 0xec01a8afd008e 0xc7c0d780170012)) (q (w 0x10c00580010006 0x1732014c0030822 0x1b3404f804300fa 0x5c2b1852f0b62) (w 0xc7c0d780290e1e 0x18a023c0010006 0x1ac405a4049803e 0x241d082b68097))) (q (q (w 0x401480430016 0x5c24a8074809b 0x418f81af0ca2 0x13401a80090446) (w 0x1944023870f0016 0xc7c0d780290086 0x13d2023c0010006 0xc3c080805f05f6)) (q (w 0x27410a80611636 0x15842b6814d01f6 0x1c3c0218651008e 0xc7c0d780170052) (w 0xa600580010006 0x193c20a80af0b9d 0xc18f81af0026 0xa1400585d70002))))) (q (q (q (q (w 0xbc00b800f0052 0x4001831f035e 0x38a023c029050a 0x4c005841500ce) (w 0xc18f81af050a 0xa4023811b0002 0x13407f8a64809b 0x1c3c06b802f002e)) (q (w 0xc7c0d78029050a 0x13602380010006 0x15dc016802514c9 0x193c023804d0a4e) (w 0xbc06b828503c2 0x5c00580290026 0x4001831f035e 0xd40ff803c8017))) (q (q (w 0x3cc18780050472 0xc7c0d7800b002e 0x12040a680010006 0xc7c0d785b10b9a) (w 0xc0218009002e 0x4a41aa40058002 0x2be2009c0010742 0xa60b4806705f2)) (q (w 0x8f43748afd00c2 0xc7c0d780f3061e 0x4c0008411002e 0x2c0218009000a) (w 0x1ba40a440058006 0x401080f3061e 0x2c007803500c2 0xc18f81af0ca2)))) (q (q (q (w 0x5c02180050002 0x1044014400f8012 0xc18f81af002e 0x24006800f0002) (w 0x6bc02180050392 0x160018001063e 0x3cc003818704d9 0xc18f81af002e)) (q (w 0x24002800b0002 0x17ca002c09b0007 0x1f2a003c8e30342 0x261b2833f1012) (w 0xd2005c051002d 0xac57e82150012 0x2600184150072 0x16d42968b3d0b71))) (q (q (w 0x13c065400d8ac2 0x184c12d805b13da 0x1c00083f10c2a 0x2401a8017000a) (w 0xac10a8afd00c2 0x1e20a80030072 0x1c29889e90a6d 0xac57e8215006a)) (q (w 0x1e20a80030072 0x149c2b680250ae9 0xd420a8017000e 0x2400180390056) (w 0xac01a8afd001a 0x1e0018039082a 0xbcc19f81270785 0x51c18887f706ca)))))))) (q (q (q (q (q (q (w 0x7fc3a481750496 0xd424180db0042 0x1c01c80170082 0x2604f80010006) (w 0x2403b804101cd 0xc00380050072 0xd424180da8013 0x242988067002a)) (q (w 0x5c00380050072 0x2c8c32440098006 0x15dc0298ae50b5e 0x1c00280170ade) (w 0x5ea006c003081e 0xfec55a851103b6 0x242e185bb0b7a 0x1401c840f001a))) (q (q (w 0x260018017000e 0x124c4988b0b05b9 0xabc049826b0512 0x40018b7900d2) (w 0x1852006c3a1002e 0x2c06d800f80fe 0x33c006803515fa 0x140018039002e)) (q (w 0xe40118009000e 0x2400380050006 0x5a4006816e8017 0x2400280390016) (w 0x56a005c0070006 0x2c58d80030072 0x2600380050012 0x42005c69100c9)))) (q (q (q (w 0x3625d806304b6 0x2c6400080f1056d 0x1e400680db096e 0x5c000840f002a) (w 0x18a006c0030072 0x193c06d80b100e6 0xe40678017001a 0x1401c800b0006)) (q (w 0x2e0018009000e 0x17040b4815f01b5 0x1401c800b0b6a 0xc0048017000e) (w 0xc01c804b0002 0x2e0048007000a 0x18c01081ad00cd 0xc01c865100c2))) (q (q (w 0x340b480da801b 0x194400b8007000a 0xc01c80090016 0x1944003800500ca) (w 0xc01c80090016 0x240058651016a 0xc01c8005000e 0x5d2004c41b000f)) (q (w 0x2e32880171372 0x27c0ff8b39001d 0x12ec58d802100ce 0x105c0028009002e) (w 0x46030800d800e 0x44009c03b15f9 0x2400180070072 0x1c20b80390446))))) (q (q (q (q (w 0xe400980050006 0x4600480070006 0xc01c80090392 0x105c0b4400d801a) (w 0xe4002800d000e 0x4432880610006 0x1e8c00180390012 0x4b412681cc8007)) (q (w 0x181c0fb89c90de6 0x1744169858d1626 0x1600b80010ae2 0x1e0ec8ac101c9) (w 0x4da004c3830005 0x5b40e7849f04a2 0x53449580611392 0x16c42ea85cd0a26))) (q (q (w 0x400b857d0b96 0x5c0038004801b 0x16e44a885b4800b 0x103420b894d000a) (w 0xd43278415001a 0x5c2508a7f0606 0x241ed80030002 0xc53f848a800f)) (q (w 0x5c2d885cd029a 0x105c20a85c7081a 0x461bc8002801b 0x194400189cd0009) (w 0x29fc1628510800b 0x170c13b8549053e 0x105c0018017000a 0x10540068011006a)))) (q (q (q (w 0x1600483db000e 0xc0c2858ba50069 0x15b4001801714fe 0x105c2b38001082a) (w 0xb0c2374005800a 0x51c13d80270536 0xc1eb803f0306 0x40d7894b063e)) (q (w 0x6d2003c0170c56 0x15c40048951008a 0x18ac00385630ada 0xc53f84151296) (w 0x140d7840d030a 0x4c2002c0170002 0x1e00180ab0166 0xe7400180910f91))) (q (q (w 0x75c2a64005800a 0x4cc01a400d83b2 0x230402c800c8027 0x360ec808f0e32) (w 0x342f7827d0035 0x3605384bb002e 0x560318ac115f1 0x2a00dc25300c5)) (q (w 0x20b401081ff014e 0x7aa005c02103fe 0x61400180b702ba 0x11d42e440238002) (w 0xdc00340258baa 0x72c0f5828301aa 0x5c041807b028e 0x1e0c180030002)))))) (q (q (q (q (q (w 0x144c20781b70ba1 0x1425d80170b9e 0x16d2013c00314fe 0x374006838d1686) (w 0xd420d840f129a 0x8400080170022 0x240018a7f000a 0x44009400d804e)) (q (w 0x5c2d885cd029a 0x3401081ff0976 0xd40058013800a 0x2400680050022) (w 0x202c1ee89348017 0x3741c54027802e 0x1f24449841102f2 0x17042dc80270b7a))) (q (q (w 0x2400585bb0f62 0x29fc0108001002e 0x4c002800d0006 0x360f185ce8017) (w 0x5c00489cd0029 0x2c00681690006 0x1bfc2ba400b800a 0x158453f850b0012)) (q (w 0xc00b800b0ac6 0x24008864f00c2 0x122006c0970017 0xbc24180610036) (w 0x2c1ce816501ae 0x29c00680050006 0x3600580d7005e 0x3c0ff814d03cd)))) (q (q (q (w 0x59400280170042 0x35c0538003073a 0x184006800b005e 0x2c01780d70906) (w 0x35c2418165016a 0xc005802f073a 0x64599400b800a 0x165c1f48009004a)) (q (w 0x8c00b800b000a 0x1ea006c00b000a 0x5c00580070c56 0xe74003c1d10306) (w 0x5c02c840f001a 0x4e000800b035e 0x165c006801d0b25 0x140058009002e))) (q (q (w 0x2734003400d8026 0x5c02c800d073a 0x2c00081af0006 0x4435680308003) (w 0x242cb840f0ae2 0x42b180050016 0x165c0048001054a 0x63d180050016)) (q (w 0x3c57c81c302d1 0xe400b8b1d1636 0x2140bd40058002 0x162412886050066) (w 0x6fc00f80cd036e 0x2c7458d80a703b6 0x1dc0b4806315f2 0x5c20d8415129a))))) (q (q (w 0xde432780350136 0x27341c1803914fe 0x7d2003c0010006 0x105c01c8035139a) (w 0x40018a7f06f2 0x26c4e68007000a 0x184000800314fe 0xe41c183790c9e)) (w 0x3d180030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h80 h93 h95 h97 h109 h110 h111 h112 h114 h123 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u108 := (R (R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R u108 (R u104 (R u98 Z1836 98) 104) 108)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2573949 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1239,Z2788,Z4123⟩,⟨(R u65 Z437 65),Z1444,(R u63 Z3036 63),(R u65 Z437 65)⟩,⟨(R (R Z720 u80 80) u110 110),(R (R Z1795 u97 97) u100 100),Z3866,(R (R Z720 u80 80) u110 110)⟩,⟨Z1021,(R u108 Z2265 108),Z3993,Z1021⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1316 82),(R u119 Z2855 119),Z4163⟩,⟨Z519,(R u93 Z1527 93),Z3177,Z519⟩,⟨Z789,(R (R (R Z1979 u40 40) u55 55) u167 167),Z3916,Z789⟩,⟨(R u18 Z1087 18),(R (R Z2537 u97 97) u114 114),Z4022,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1381,Z2947,(R u65 Z238 65)⟩,⟨Z556,(R u63 Z1562 63),(R u63 Z3242 63),Z556⟩,⟨(R u82 Z907 82),Z2068,Z3939,(R u82 Z907 82)⟩,⟨(R u119 Z1159 119),(R u119 Z2639 119),Z4048,(R u119 Z1159 119)⟩⟩,⟨⟨Z332,Z1421,Z2998,Z332⟩,⟨(R u93 Z647 93),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3496,(R u93 Z647 93)⟩,⟨Z966,Z2170,Z3964,Z966⟩,⟨Z1202,(R (R Z2721 u55 55) u181 181),Z4095,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1264,Z2799,Z4147⟩,⟨(R u65 Z447 65),(R u93 Z1479 93),(R (R Z3092 u44 44) u188 188),(R u65 Z447 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R u109 Z1886 109),Z3896,(R (R Z771 u80 80) u95 95)⟩,⟨(R Z1048 u29 29),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z4006,(R Z1048 u29 29)⟩⟩,⟨⟨Z159,(R u82 Z1329 82),(R (R (R Z2882 u40 40) u55 55) u184 184),Z4167⟩,⟨Z539,(R u93 Z1532 93),Z3221,Z539⟩,⟨(R u18 (R u1 Z836 1) 18),(R u119 (R u104 Z1987 104) 119),Z3921,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2557 18) 34),Z4030,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1393 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R Z296 u66 66)⟩,⟨Z562,(R u63 Z1573 63),(R u63 Z3265 63),Z562⟩,⟨Z922,(R u109 Z2096 109),Z3944,Z922⟩,⟨(R Z1176 u95 95),Z2653,Z4068,(R Z1176 u95 95)⟩⟩,⟨⟨Z341,Z1426,(R Z3013 u114 114),Z341⟩,⟨(R u109 (R u93 Z654 93) 109),(R u34 (R u1 Z1668 1) 34),Z3559,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u18 Z971 18),(R Z2196 u171 171),Z3970,(R u18 Z971 18)⟩,⟨Z1213,(R u119 Z2729 119),Z4106,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1273 93),(R u127 (R u119 Z2840 119) 127),Z4155⟩,⟨Z460,(R (R (R u93 Z1495 93) u95 95) u125 125),(R u108 Z3111 108),Z460⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z1898 109),Z3901,(R (R Z776 u95 95) u111 111)⟩,⟨(R u93 Z1063 93),Z2348,Z4011,(R u93 Z1063 93)⟩⟩,⟨⟨(R u1 Z206 1),Z1350,Z2912,(R u1 Z206 1)⟩,⟨Z545,(R u93 Z1536 93),(R (R (R Z3227 u110 110) u125 125) u128 128),Z545⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 Z2041 104),Z3928,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R (R Z2615 u55 55) u179 179),Z4035,Z1129⟩⟩,⟨⟨Z308,Z1398,Z2966,Z308⟩,⟨(R (R Z590 u44 44) u140 140),(R Z1629 u160 160),(R u63 Z3271 63),(R (R Z590 u44 44) u140 140)⟩,⟨Z948,Z2106,Z3956,Z948⟩,⟨Z1186,Z2682,Z4075,Z1186⟩⟩,⟨⟨Z349,Z1430,(R u63 Z3019 63),Z349⟩,⟨(R u109 Z659 109),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z3641,(R u109 Z659 109)⟩,⟨(R u82 Z997 82),(R u112 (R u108 Z2250 108) 112),Z3977,(R u82 Z997 82)⟩,⟨Z1217,(R u119 Z2739 119),Z4111,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1285,(R u127 (R u119 Z2847 119) 127),Z4159⟩,⟨(R Z509 u66 66),(R (R (R u93 Z1499 93) u95 95) u125 125),(R u63 Z3125 63),(R Z509 u66 66)⟩,⟨Z782,(R u98 Z1937 98),Z3912,Z782⟩,⟨Z1076,Z2488,Z4016,Z1076⟩⟩,⟨⟨(R u65 Z231 65),(R Z1367 u155 155),Z2932,(R u65 Z231 65)⟩,⟨Z550,Z1541,(R u63 Z3236 63),Z550⟩,⟨(R u82 Z901 82),(R u112 (R u104 Z2052 104) 112),Z3935,(R u82 Z901 82)⟩,⟨(R (R Z1154 u55 55) u151 151),(R u119 Z2621 119),Z4044,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z320,Z1402,Z2977,Z320⟩,⟨(R Z612 u80 80),Z1643,Z3328,(R Z612 u80 80)⟩,⟨Z953,(R u108 (R u98 Z2145 98) 108),Z3960,Z953⟩,⟨Z1191,(R (R Z2699 u100 100) u114 114),Z4079,Z1191⟩⟩,⟨⟨(R u1 Z414 1),Z1438,(R u63 Z3029 63),(R u1 Z414 1)⟩,⟨(R Z694 u142 142),Z1768,Z3765,(R Z694 u142 142)⟩,⟨(R u82 Z1008 82),(R u112 (R u108 Z2256 108) 112),Z3982,(R u82 Z1008 82)⟩,⟨Z1226,Z2753,Z4119,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1251,Z2789,Z4141⟩,⟨(R u65 Z440 65),Z1445,(R u63 Z3037 63),(R u65 Z440 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R u34 Z1802 34),Z3868,(R (R Z721 u80 80) u110 110)⟩,⟨Z1023,(R u112 (R u108 Z2268 108) 112),Z3994,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),Z2859,Z4164⟩,⟨Z522,(R u93 Z1528 93),Z3191,Z522⟩,⟨Z791,(R (R (R Z1982 u40 40) u55 55) u167 167),Z3917,Z791⟩,⟨(R u82 Z1103 82),(R (R Z2538 u97 97) u114 114),Z4023,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1389 u95 95) u123 123),Z2948,(R u65 Z239 65)⟩,⟨Z557,(R u63 Z1563 63),(R u63 Z3243 63),Z557⟩,⟨(R u82 Z910 82),(R Z2089 u45 45),Z3940,(R u82 Z910 82)⟩,⟨(R u119 Z1168 119),(R Z2644 u123 123),Z4049,(R u119 Z1168 119)⟩⟩,⟨⟨Z334,Z1423,Z3003,Z334⟩,⟨(R u109 Z648 109),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3498,(R u109 Z648 109)⟩,⟨Z967,(R (R Z2191 u44 44) u171 171),Z3966,Z967⟩,⟨Z1210,(R (R Z2722 u55 55) u181 181),Z4099,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1265,(R Z2802 u114 114),Z4151⟩,⟨(R u65 Z449 65),(R u93 Z1481 93),(R Z3093 u188 188),(R u65 Z449 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u109 Z1887 109),Z3897,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u93 Z1051 93),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z4008,(R u93 Z1051 93)⟩⟩,⟨⟨Z175,(R u82 Z1331 82),(R (R (R Z2883 u40 40) u55 55) u184 184),Z175⟩,⟨Z541,(R u93 Z1533 93),(R (R (R Z3224 u110 110) u125 125) u128 128),Z541⟩,⟨(R u18 (R u1 Z838 1) 18),(R u119 Z1996 119),Z3922,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2561 18) 34),Z4031,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1394,(R (R Z2961 u123 123) u125 125),(R Z298 u66 66)⟩,⟨Z565,Z1606,(R u63 Z3266 63),Z565⟩,⟨Z934,(R u109 Z2097 109),Z3946,Z934⟩,⟨Z1182,Z2654,Z4071,Z1182⟩⟩,⟨⟨Z343,Z1427,(R Z3015 u114 114),Z343⟩,⟨(R u93 Z656 93),(R u34 (R u1 Z1669 1) 34),Z3560,(R u93 Z656 93)⟩,⟨(R u18 Z972 18),(R u108 Z2200 108),Z3973,(R u18 Z972 18)⟩,⟨Z1214,(R u119 Z2730 119),Z4108,Z1214⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u93 Z1274 93),(R u127 (R u119 Z2841 119) 127),Z4156⟩,⟨Z471,(R (R (R u93 Z1496 93) u95 95) u125 125),(R u108 Z3113 108),Z471⟩,⟨Z778,(R Z1901 u97 97),Z3903,Z778⟩,⟨(R u93 Z1064 93),(R u63 Z2399 63),Z4012,(R u93 Z1064 93)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1363 u155 155),Z2919,(R u1 Z213 1)⟩,⟨Z546,Z1538,(R u63 Z3232 63),Z546⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 (R u104 Z2045 104) 112),Z3929,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1130,(R (R Z2616 u55 55) u179 179),Z4036,Z1130⟩⟩,⟨⟨Z309,Z1399,Z2968,Z309⟩,⟨(R u108 Z595 108),(R Z1630 u160 160),(R u63 Z3273 63),(R u108 Z595 108)⟩,⟨Z949,(R u109 Z2109 109),Z3957,Z949⟩,⟨Z1187,Z2691,Z4076,Z1187⟩⟩,⟨⟨(R (R Z378 u40 40) u136 136),Z1432,(R u63 Z3023 63),(R (R Z378 u40 40) u136 136)⟩,⟨(R u109 (R u93 Z660 93) 109),Z1746,Z3644,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u82 Z998 82),(R u108 Z2252 108),Z3978,(R u82 Z998 82)⟩,⟨Z1222,(R u119 Z2742 119),Z4112,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1290 18),(R u127 (R u119 Z2849 119) 127),Z4160⟩,⟨(R Z510 u66 66),Z1500,(R u63 Z3126 63),(R Z510 u66 66)⟩,⟨Z783,(R u104 (R u98 Z1943 98) 104),Z3913,Z783⟩,⟨(R u18 Z1077 18),Z2499,Z4017,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1369,(R Z2933 u185 185),(R u65 Z232 65)⟩,⟨Z551,Z1542,(R u63 Z3237 63),Z551⟩,⟨(R u82 Z902 82),(R u112 (R u104 Z2057 104) 112),Z3936,(R u82 Z902 82)⟩,⟨(R (R Z1155 u55 55) u151 151),(R u119 Z2632 119),Z4045,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z328,Z1404,Z2992,Z328⟩,⟨Z618,(R (R Z1653 u80 80) u95 95),Z3488,Z618⟩,⟨Z960,(R u98 Z2151 98),Z3961,Z960⟩,⟨Z1192,Z2700,Z4081,Z1192⟩⟩,⟨⟨(R u1 Z420 1),Z1439,(R u63 Z3030 63),(R u1 Z420 1)⟩,⟨(R Z695 u142 142),Z1790,Z3800,(R Z695 u142 142)⟩,⟨(R u82 Z1009 82),(R u108 Z2259 108),Z3984,(R u82 Z1009 82)⟩,⟨Z1228,Z2755,Z4120,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1260 u29 29),Z2793,Z4143⟩,⟨(R u65 Z443 65),Z1446,Z3071,(R u65 Z443 65)⟩,⟨(R (R Z723 u80 80) u110 110),Z1852,Z3870,(R (R Z723 u80 80) u110 110)⟩,⟨Z1027,(R u108 (R Z2273 u100 100) 108),Z3996,Z1027⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),(R (R (R Z2880 u40 40) u55 55) u184 184),Z4165⟩,⟨Z524,(R u93 Z1529 93),Z3192,Z524⟩,⟨Z794,(R (R (R Z1983 u40 40) u55 55) u167 167),Z3918,Z794⟩,⟨(R u82 Z1107 82),(R (R Z2539 u97 97) u114 114),Z4028,(R u82 Z1107 82)⟩⟩,⟨⟨Z249,(R (R Z1390 u95 95) u123 123),Z2958,Z249⟩,⟨Z558,(R u63 Z1571 63),(R u63 Z3246 63),Z558⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u109 Z2091 109),Z3942,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u119 Z1171 119),Z2647,Z4065,(R u119 Z1171 119)⟩⟩,⟨⟨Z335,Z1424,Z3004,Z335⟩,⟨(R u93 Z650 93),(R u34 (R u1 Z1663 1) 34),Z3517,(R u93 Z650 93)⟩,⟨Z969,(R (R Z2193 u44 44) u171 171),Z3967,Z969⟩,⟨Z1211,(R (R Z2724 u55 55) u181 181),Z4101,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1267 93),(R u127 (R u119 Z2834 119) 127),Z4153⟩,⟨(R u65 Z450 65),(R u93 Z1490 93),(R (R Z3094 u44 44) u188 188),(R u65 Z450 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u109 Z1892 109),Z3899,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u93 Z1057 93),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z4009,(R u93 Z1057 93)⟩⟩,⟨⟨Z184,(R u82 Z1332 82),(R (R (R Z2884 u40 40) u55 55) u184 184),Z184⟩,⟨Z543,(R u93 Z1534 93),(R (R Z3225 u125 125) u128 128),Z543⟩,⟨(R u18 (R u1 Z840 1) 18),(R u119 Z2000 119),Z3923,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1119 82),Z2594,Z4032,(R u82 Z1119 82)⟩⟩,⟨⟨Z300,Z1395,(R (R Z2964 u123 123) u125 125),Z300⟩,⟨Z579,Z1617,(R u63 Z3268 63),Z579⟩,⟨Z935,(R u109 Z2102 109),Z3949,Z935⟩,⟨Z1184,Z2671,Z4073,Z1184⟩⟩,⟨⟨Z344,Z1428,(R Z3016 u114 114),Z344⟩,⟨(R u109 Z657 109),(R u34 (R Z1729 u2 2) 34),Z3632,(R u109 Z657 109)⟩,⟨(R u18 Z981 18),(R u108 Z2205 108),Z3975,(R u18 Z981 18)⟩,⟨Z1215,Z2736,Z4109,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1277,(R u127 (R u119 Z2843 119) 127),Z4157⟩,⟨Z472,(R (R (R u93 Z1497 93) u95 95) u125 125),(R u108 Z3117 108),Z472⟩,⟨Z779,Z1905,Z3906,Z779⟩,⟨(R u93 Z1069 93),(R u63 Z2401 63),Z4014,(R u93 Z1069 93)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1364 u155 155),Z2930,(R u65 Z221 65)⟩,⟨Z547,Z1539,(R u63 Z3233 63),Z547⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 (R u104 Z2046 104) 112),Z3932,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1151 u55 55) u151 151),(R (R Z2619 u55 55) u179 179),Z4038,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z310,Z1400,Z2971,Z310⟩,⟨Z599,(R Z1631 u160 160),Z3317,Z599⟩,⟨Z951,(R Z2114 u97 97),Z3958,Z951⟩,⟨Z1189,(R (R Z2694 u100 100) u114 114),Z4077,Z1189⟩⟩,⟨⟨Z385,Z1433,(R u63 Z3024 63),Z385⟩,⟨(R u109 (R u93 Z663 93) 109),Z1763,Z3704,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u82 Z1000 82),(R u108 Z2253 108),Z3979,(R u82 Z1000 82)⟩,⟨Z1223,Z2745,Z4113,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1297 18),(R u127 (R u119 Z2850 119) 127),Z4161⟩,⟨Z512,Z1512,(R u63 Z3135 63),Z512⟩,⟨Z785,(R u104 (R u98 Z1944 98) 104),Z3914,Z785⟩,⟨(R u18 Z1081 18),Z2513,Z4019,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1370,(R Z2934 u185 185),(R u65 Z233 65)⟩,⟨Z554,Z1552,(R u63 Z3239 63),Z554⟩,⟨(R u82 Z903 82),(R u104 (R Z2060 u100 100) 104),Z3937,(R u82 Z903 82)⟩,⟨Z1156,(R u119 Z2633 119),Z4046,Z1156⟩⟩,⟨⟨Z329,Z1407,Z2995,Z329⟩,⟨Z645,(R (R Z1654 u95 95) u128 128),Z3491,Z645⟩,⟨Z961,(R u108 (R u98 Z2157 98) 108),Z3962,Z961⟩,⟨Z1197,Z2709,Z4091,Z1197⟩⟩,⟨⟨(R u1 Z426 1),Z1440,(R u63 Z3031 63),(R u1 Z426 1)⟩,⟨Z703,Z1792,Z3823,Z703⟩,⟨(R u82 Z1010 82),(R u112 (R u108 Z2261 108) 112),Z3987,(R u82 Z1010 82)⟩,⟨Z1231,Z2781,Z4121,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u93 Z1262 93),Z2794,Z4145⟩,⟨(R u65 Z446 65),(R u93 Z1478 93),Z3086,(R u65 Z446 65)⟩,⟨Z724,(R u109 Z1880 109),Z3895,Z724⟩,⟨Z1039,(R u109 Z2320 109),Z4005,Z1039⟩⟩,⟨⟨Z146,(R u82 Z1325 82),(R (R Z2881 u55 55) u184 184),Z4166⟩,⟨Z531,(R u93 Z1530 93),(R Z3199 u190 190),Z531⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1984 u55 55) u167 167),Z3919,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2551 18) 34),Z4029,(R u82 Z1109 82)⟩⟩,⟨⟨Z261,(R (R Z1392 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),Z261⟩,⟨Z560,(R u63 Z1572 63),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z560⟩,⟨Z917,Z2093,Z3943,Z917⟩,⟨(R u119 Z1174 119),Z2652,Z4067,(R u119 Z1174 119)⟩⟩,⟨⟨Z340,Z1425,Z3010,Z340⟩,⟨(R u93 Z652 93),(R u34 (R u1 Z1666 1) 34),Z3521,(R u93 Z652 93)⟩,⟨Z970,(R (R Z2195 u44 44) u171 171),Z3969,Z970⟩,⟨Z1212,(R u119 Z2727 119),Z4103,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u93 Z1268 93),(R u127 (R u119 Z2837 119) 127),Z4154⟩,⟨(R u65 Z452 65),(R (R u93 Z1494 93) u95 95),(R (R Z3096 u44 44) u188 188),(R u65 Z452 65)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u109 Z1893 109),Z3900,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u93 Z1058 93),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4010,(R u93 Z1058 93)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1341,(R u104 Z2901 104),(R (R Z190 u66 66) u100 100)⟩,⟨Z544,(R u93 Z1535 93),(R (R (R Z3226 u110 110) u125 125) u128 128),Z544⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 (R u104 Z2039 104) 112),Z3925,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),Z2604,Z4033,(R u82 Z1120 82)⟩⟩,⟨⟨Z307,Z1397,Z2965,Z307⟩,⟨(R (R Z588 u44 44) u140 140),(R Z1628 u160 160),(R u63 Z3269 63),(R (R Z588 u44 44) u140 140)⟩,⟨Z941,(R u109 Z2103 109),Z3950,Z941⟩,⟨Z1185,Z2678,Z4074,Z1185⟩⟩,⟨⟨Z346,Z1429,(R Z3017 u114 114),Z346⟩,⟨(R u93 Z658 93),(R u98 Z1739 98),Z3633,(R u93 Z658 93)⟩,⟨(R u18 Z985 18),(R (R Z2222 u111 111) u123 123),Z3976,(R u18 Z985 18)⟩,⟨Z1216,(R u119 Z2738 119),Z4110,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u93 Z1280 93),(R u127 (R u119 Z2846 119) 127),Z4158⟩,⟨Z491,(R (R u93 Z1498 93) u125 125),(R (R Z3119 u123 123) u128 128),Z491⟩,⟨Z780,(R u104 (R u98 Z1932 98) 104),Z3907,Z780⟩,⟨Z1072,(R u63 Z2402 63),Z4015,Z1072⟩⟩,⟨⟨(R u65 Z226 65),(R Z1366 u155 155),Z2931,(R u65 Z226 65)⟩,⟨Z548,Z1540,(R u63 Z3235 63),Z548⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 (R u104 Z2051 104) 112),Z3934,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1153 u55 55) u151 151),(R (R Z2620 u55 55) u179 179),Z4039,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z317,Z1401,Z2972,Z317⟩,⟨(R u108 Z607 108),(R Z1632 u160 160),Z3324,(R u108 Z607 108)⟩,⟨Z952,(R (R Z2140 u44 44) u170 170),Z3959,Z952⟩,⟨Z1190,(R (R Z2696 u100 100) u114 114),Z4078,Z1190⟩⟩,⟨⟨(R Z400 u80 80),Z1437,(R u63 Z3025 63),(R Z400 u80 80)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1764,Z3756,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u82 Z1007 82),(R u112 (R u108 Z2255 108) 112),Z3980,(R u82 Z1007 82)⟩,⟨Z1225,(R Z2751 u125 125),Z4118,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1299 18),(R u127 (R u119 Z2852 119) 127),Z4162⟩,⟨Z518,Z1516,(R (R Z3149 u29 29) u45 45),Z518⟩,⟨Z788,Z1958,Z3915,Z788⟩,⟨(R u18 Z1083 18),Z2525,Z4020,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1375,(R Z2938 u185 185),(R u65 Z237 65)⟩,⟨Z555,(R u63 Z1560 63),(R u63 Z3240 63),Z555⟩,⟨(R u82 Z906 82),Z2064,Z3938,(R u82 Z906 82)⟩,⟨Z1158,Z2636,Z4047,Z1158⟩⟩,⟨⟨Z331,Z1413,Z2997,Z331⟩,⟨Z646,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3493,Z646⟩,⟨Z963,(R u108 (R u98 Z2158 98) 108),Z3963,Z963⟩,⟨Z1200,Z2710,Z4093,Z1200⟩⟩,⟨⟨(R u65 Z434 65),Z1443,(R u63 Z3035 63),(R u65 Z434 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R (R Z1794 u97 97) u100 100),Z3854,(R (R Z719 u80 80) u110 110)⟩,⟨(R u82 Z1011 82),(R u112 (R u108 Z2262 108) 112),Z3988,(R u82 Z1011 82)⟩,⟨Z1235,Z2787,Z4122,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
