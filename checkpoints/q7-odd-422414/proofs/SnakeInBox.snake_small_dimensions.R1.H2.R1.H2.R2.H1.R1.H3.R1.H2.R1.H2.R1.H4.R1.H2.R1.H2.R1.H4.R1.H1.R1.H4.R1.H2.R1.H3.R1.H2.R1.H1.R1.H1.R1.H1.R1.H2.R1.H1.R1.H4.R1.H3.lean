import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1872345 : Store4 := (node (node (node (node (node (lf 548871) (lf 963883583378350214) (lf 1711436585662906428) (lf 138554572243056)) (node (lf 15944596496403) (lf 133605092925651) (lf 3514795) (lf 15944596496403)) (node (lf 127005875298439) (lf 139103053766861) (lf 15704342552) (lf 127005875298439)) (node (lf 12416622771) (lf 1974507) (lf 14631256154) (lf 12416622771))) (node (node (lf 10134610055) (lf 50033081294923) (lf 3482023) (lf 10134610055)) (node (lf 48929945346057) (lf 14564368533) (lf 3408241) (lf 48929945346057)) (node (lf 1342096881098178570) (lf 958565) (lf 16107044892) (lf 1342096881098178570)) (node (lf 1515577) (lf 1657386792259289136) (lf 16643981379) (lf 1515577))) (node (node (lf 10403029131) (lf 6241787981) (lf 3277107) (lf 10403029131)) (node (lf 1269911) (lf 48934106505241) (lf 3506553) (lf 1269911)) (node (lf 12685025453) (lf 66528037642343) (lf 16241680498) (lf 12685025453)) (node (lf 103366643761306) (lf 134156727763122) (lf 131955757547606) (lf 103366643761306))) (node (node (lf 11745222795) (lf 13893198023) (lf 3457359) (lf 11745222795)) (node (lf 1482915) (lf 121510733439131) (lf 14630469648) (lf 1482915)) (node (lf 131953275027628) (lf 15906726059) (lf 1523894) (lf 131953275027628)) (node (lf 1679561) (lf 9298262528114529304756) (lf 16108003440) (lf 1679561)))) (node (node (node (lf 1138823) (lf 1646665) (lf 139104664395965) (lf 1138823)) (node (lf 1237015) (lf 133605092909203) (lf 3457383) (lf 1237015)) (node (lf 7046766631) (lf 1810649) (lf 1335324) (lf 7046766631)) (node (lf 12416622741) (lf 1925351) (lf 15704997994) (lf 12416622741))) (node (node (lf 13355901063) (lf 129207314784459) (lf 3522833) (lf 13355901063)) (node (lf 50029725442067) (lf 1540279456911474758) (lf 3506545) (lf 50029725442067)) (node (lf 129205167038635) (lf 2007269) (lf 1491107) (lf 129205167038635)) (node (lf 136901614297269) (lf 132506789224625) (lf 15369617486) (lf 136901614297269))) (node (node (lf 11476885643) (lf 14832738507) (lf 3440961) (lf 11476885643)) (node (lf 1335331) (lf 14564384969) (lf 3391869) (lf 1335331)) (node (lf 8707709976289488486540) (lf 136904835915977) (lf 1425475) (lf 8707709976289488486540)) (node (lf 8389107741) (lf 66528306159669) (lf 14630559834) (lf 8389107741))) (node (node (lf 13892968591) (lf 62127843434569) (lf 3408215) (lf 13892968591)) (node (lf 1482925) (lf 120960977617050) (lf 16241278992) (lf 1482925)) (node (lf 102816619602099) (lf 1062978719843958954) (lf 14631223386) (lf 102816619602099)) (node (lf 1876181) (lf 1693419988130267192) (lf 16913309820) (lf 1876181)))) (node (node (node (lf 1335435) (lf 15638012103) (lf 139104597278908) (lf 1335435)) (node (lf 14429642899) (lf 1089988771796639890) (lf 3359083) (lf 14429642899)) (node (lf 15637749927) (lf 1859683) (lf 548892) (lf 15637749927)) (node (lf 101717107957911) (lf 1892527) (lf 16912957564) (lf 101717107957911))) (node (node (lf 40133852274697) (lf 129207314768011) (lf 3195173) (lf 40133852274697)) (node (lf 14698111115) (lf 119311441748167) (lf 3424627) (lf 14698111115)) (node (lf 8633913991695816810658) (lf 1612345848116068390) (lf 14362632278) (lf 8633913991695816810658)) (node (lf 136351858475176) (lf 1666395641519816754) (lf 133054732320846) (lf 136351858475176))) (node (node (lf 24740957888523) (lf 8707854109071898132620) (lf 3178821) (lf 24740957888523)) (node (lf 811043) (lf 16711885001) (lf 3539325) (lf 811043)) (node (lf 11745452199) (lf 136904835670185) (lf 1425509) (lf 11745452199)) (node (lf 138551150149804) (lf 136905641320661) (lf 131956025983066) (lf 138551150149804))) (node (node (lf 3422773267) (lf 16174948559) (lf 3539287) (lf 3422773267)) (node (lf 1368103) (lf 68725718605909) (lf 1490968) (lf 1368103)) (node (lf 102816619585683) (lf 59930564993069) (lf 15704965226) (lf 102816619585683)) (node (lf 118211393167559) (lf 136905641107641) (lf 136354877866086) (lf 118211393167559)))) (node (node (node (lf 1543626759) (lf 15638143177) (lf 3260675) (lf 1543626759)) (node (lf 14429905047) (lf 14832804051) (lf 3506539) (lf 14429905047)) (node (lf 12416524425) (lf 1089997568963535010) (lf 827420) (lf 12416524425)) (node (lf 101167352135846) (lf 62129722695761) (lf 827459) (lf 101167352135846))) (node (node (lf 1138699) (lf 1053962173398212746) (lf 3162411) (lf 1138699)) (node (lf 981886983751221386) (lf 118761685926038) (lf 3277173) (lf 981886983751221386)) (node (lf 7315234859) (lf 15504007335) (lf 15436374118) (lf 7315234859)) (node (lf 102816351084699) (lf 134706483585203) (lf 14362124374) (lf 102816351084699))) (node (node (lf 1171471) (lf 1504246261309030414) (lf 3440973) (lf 1171471)) (node (lf 1859747) (lf 1558296054712647706) (lf 1425424) (lf 1859747)) (node (lf 1450033) (lf 1630362445917274154) (lf 16107552880) (lf 1450033)) (node (lf 680003) (lf 139104933028053) (lf 15435874405) (lf 680003))) (node (node (lf 12013756563) (lf 1728595) (lf 3473755) (lf 12013756563)) (node (lf 100616656707719) (lf 68725718605853) (lf 14362001432) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 139104127639725) (lf 16912924796) (lf 6863008549520194945170)) (node (lf 127007083520135) (lf 136904768684216) (lf 136355146301546) (lf 127007083520135))))) (node (node (node (node (lf 548875) (lf 1035941177416278150) (lf 1711436585126035516) (lf 136355683172466)) (node (lf 29139004497941) (lf 133605361361107) (lf 3359079) (lf 29139004497941)) (node (lf 8486285992611741450374) (lf 16980353237) (lf 16107044888) (lf 8486285992611741450374)) (node (lf 12685058227) (lf 1974503) (lf 1523813) (lf 12685058227))) (node (node (lf 11208351879) (lf 58829979639883) (lf 3547567) (lf 11208351879)) (node (lf 10330573028832560988180) (lf 16443482325) (lf 3441009) (lf 10330573028832560988180)) (node (lf 102816082665643) (lf 1876195) (lf 16241279004) (lf 102816082665643)) (node (lf 3825639449) (lf 16175177937) (lf 16912449603) (lf 3825639449))) (node (node (lf 10403045515) (lf 7315529805) (lf 3350935) (lf 10403045515)) (node (lf 1269903) (lf 66526426882073) (lf 3187075) (lf 1269903)) (node (lf 15906250925) (lf 62129454243881) (lf 16644333688) (lf 15906250925)) (node (lf 102816283967642) (lf 133605831098546) (lf 133055269191766) (lf 102816283967642))) (node (node (lf 13892706443) (lf 13893165199) (lf 3490127) (lf 13892706443)) (node (lf 1417385) (lf 121510733373595) (lf 1875984) (lf 1417385)) (node (lf 131953275027624) (lf 15772442827) (lf 1491011) (lf 131953275027624)) (node (lf 1745097) (lf 9298276040562678857908) (lf 16241279077) (lf 1745097)))) (node (node (node (lf 1204359) (lf 7047028745) (lf 139104127525053) (lf 1204359)) (node (lf 47830433718291) (lf 133605361344659) (lf 3506535) (lf 47830433718291)) (node (lf 7046832169) (lf 1810641) (lf 1425436) (lf 7046832169)) (node (lf 16443187381) (lf 1925327) (lf 16107651184) (lf 16443187381))) (node (node (lf 13356032135) (lf 120410282221707) (lf 3522841) (lf 13356032135)) (node (lf 12550627475) (lf 1540279456911474710) (lf 3539313) (lf 12550627475)) (node (lf 102816082649227) (lf 1892455) (lf 1523875) (lf 102816082649227)) (node (lf 136901614297257) (lf 1085497268139327664) (lf 126457662455886) (lf 136901614297257))) (node (node (lf 13624369291) (lf 15906480331) (lf 3506497) (lf 13624369291)) (node (lf 319523) (lf 16711885015) (lf 3416479) (lf 319523)) (node (lf 11879702695) (lf 136904835915945) (lf 13825851470) (lf 11879702695)) (node (lf 139100906021045) (lf 68727329415221) (lf 15369715802) (lf 139100906021045))) (node (node (lf 927837190347636870) (lf 62127843434513) (lf 3424599) (lf 927837190347636870)) (node (lf 1876141) (lf 120960977551514) (lf 229400) (lf 1876141)) (node (lf 100617462112403) (lf 1941613) (lf 1491045) (lf 100617462112403)) (node (lf 125358554317000) (lf 1693419988130136120) (lf 128658296356966) (lf 125358554317000)))) (node (node (node (lf 1335443) (lf 14564335817) (lf 139104060407996) (lf 1335443)) (node (lf 118209782145171) (lf 1089990970819895442) (lf 3391851) (lf 118209782145171)) (node (lf 12416589993) (lf 63229100089443) (lf 13825064988) (lf 12416589993)) (node (lf 101717107859607) (lf 1695919) (lf 13825065027) (lf 101717107859607))) (node (node (lf 11275411590) (lf 981897982156300426) (lf 3211559) (lf 11275411590)) (node (lf 14698373275) (lf 119311441748119) (lf 3473779) (lf 14698373275)) (node (lf 8633859947400709554314) (lf 1612345298024710182) (lf 14630469667) (lf 8633859947400709554314)) (node (lf 136351858458792) (lf 1666395641519685682) (lf 136353267253326) (lf 136351858458792))) (node (node (lf 24740957921293) (lf 1695823) (lf 3195205) (lf 24740957921293)) (node (lf 1368227) (lf 1117012018962530504) (lf 3383707) (lf 1368227)) (node (lf 11745452175) (lf 9150666052579048063176) (lf 1876142) (lf 11745452175)) (node (lf 175925887434800) (lf 136905641320629) (lf 133055537627226) (lf 175925887434800))) (node (node (lf 10403111059) (lf 16174948557) (lf 3359067) (lf 10403111059)) (node (lf 1324080283297005574) (lf 51133398294557) (lf 1523736) (lf 1324080283297005574)) (node (lf 133603213631667) (lf 139104396091627) (lf 16107618416) (lf 133603213631667)) (node (lf 113812943986823) (lf 136905574121688) (lf 138553901154406) (lf 113812943986823)))) (node (node (node (lf 2617368583) (lf 14564270217) (lf 3293443) (lf 2617368583)) (node (lf 118209782145159) (lf 16443416787) (lf 3539307) (lf 118209782145159)) (node (lf 15637881001) (lf 1089999767986790562) (lf 1875996) (lf 15637881001)) (node (lf 101167352135830) (lf 1657386792527921232) (lf 15435874371) (lf 101167352135830))) (node (node (lf 1812062219) (lf 5436448843) (lf 3309867) (lf 1812062219)) (node (lf 51129237069837) (lf 118761685827734) (lf 3375481) (lf 51129237069837)) (node (lf 11879686315) (lf 15503777959) (lf 15704342563) (lf 11879686315)) (node (lf 846779546229620890) (lf 133605898215603) (lf 15369683030) (lf 846779546229620890))) (node (node (lf 43431850270731) (lf 1504245711217672206) (lf 3359055) (lf 43431850270731)) (node (lf 10773348927599370633250) (lf 1558296054712582170) (lf 1490960) (lf 10773348927599370633250)) (node (lf 3288670225) (lf 1630361895557480490) (lf 16241770610) (lf 3288670225)) (node (lf 811075) (lf 139104933028021) (lf 15436914790) (lf 811075))) (node (node (lf 14161240211) (lf 63228026216531) (lf 3490139) (lf 14161240211)) (node (lf 127005875314855) (lf 14832853205) (lf 14630469656) (lf 127005875314855)) (node (lf 8929043885775664726162) (lf 139104396091565) (lf 1523779) (lf 8929043885775664726162)) (node (lf 118211393151111) (lf 2072701) (lf 138554169589866) (lf 118211393151111))))) (node (node (node (node (lf 548883) (lf 1035945575462789254) (lf 139104664527069) (lf 138554706460786)) (node (lf 46731190542357) (lf 133605361377491) (lf 3408231) (lf 46731190542357)) (node (lf 8486322021408760414342) (lf 16980353229) (lf 16241279000) (lf 8486322021408760414342)) (node (lf 16443154611) (lf 1974479) (lf 1876154) (lf 16443154611))) (node (node (lf 13355835527) (lf 50033081278475) (lf 3383707) (lf 13355835527)) (node (lf 10330573028832560988168) (lf 1761367) (lf 3457393) (lf 10330573028832560988168)) (node (lf 96218878664843) (lf 1908965) (lf 1425443) (lf 96218878664843)) (node (lf 3825541145) (lf 16175145169) (lf 117661569302606) (lf 3825541145))) (node (node (lf 11476787339) (lf 100344827939109294114947084) (lf 3375425) (lf 11476787339)) (node (lf 1237135) (lf 14564384981) (lf 3219847) (lf 1237135)) (node (lf 12684992653) (lf 108807751488355205353373736) (lf 1491118) (lf 12684992653)) (node (lf 1548349) (lf 2007157) (lf 136353804124246) (lf 1548349))) (node (node (lf 11745222791) (lf 936862535504150670) (lf 3539279) (lf 11745222791)) (node (lf 1482921) (lf 120960977617098) (lf 15435874320) (lf 1482921)) (node (lf 1466419) (lf 15772442795) (lf 13825917006) (lf 1466419)) (node (lf 1876169) (lf 2039929) (lf 16242221170) (lf 1876169)))) (node (node (node (lf 1335431) (lf 14027399367) (lf 139104597410012) (lf 1335431)) (node (lf 47830433718279) (lf 1089990970954121427) (lf 3309929) (lf 47830433718279)) (node (lf 7046766601) (lf 1777873) (lf 1490972) (lf 7046766601)) (node (lf 16443220149) (lf 1925295) (lf 16241868914) (lf 16443220149))) (node (node (lf 7305658333200028598407) (lf 129207314800843) (lf 3522845) (lf 7305658333200028598407)) (node (lf 14698111123) (lf 1540279456911376406) (lf 3359091) (lf 14698111123)) (node (lf 129205167055019) (lf 1612345848116297798) (lf 1335363) (lf 129205167055019)) (node (lf 101717040857256) (lf 1990771) (lf 128656685744206) (lf 101717040857256))) (node (node (lf 13624500363) (lf 15906513101) (lf 3522881) (lf 13624500363)) (node (lf 352291) (lf 136903762043081) (lf 3441021) (lf 352291)) (node (lf 11879702671) (lf 136905372803273) (lf 14362722390) (lf 11879702671)) (node (lf 139100906021037) (lf 112434676557187076642734132) (lf 126458467762266) (lf 139100906021037))) (node (node (lf 10035389090457605734408) (lf 14027448525) (lf 3473751) (lf 10035389090457605734408)) (node (lf 1876149) (lf 120410617757850) (lf 1335320) (lf 1876149)) (node (lf 133602945179827) (lf 68727060930667) (lf 1876150) (lf 133602945179827)) (node (lf 1630279) (lf 1693419987324829752) (lf 131956831289446) (lf 1630279)))) (node (node (node (lf 89070240874630) (lf 15638077641) (lf 3162371) (lf 89070240874630)) (node (lf 12282159239) (lf 6241853525) (lf 3441003) (lf 12282159239)) (node (lf 11879653513) (lf 133606435250403) (lf 14362001436) (lf 11879653513)) (node (lf 100617327796375) (lf 1080992568866095278) (lf 14362001475) (lf 100617327796375))) (node (node (lf 13422895238) (lf 1053955576194228362) (lf 3309863) (lf 13422895238)) (node (lf 120409073868947) (lf 119311441649815) (lf 3506547) (lf 120409073868947)) (node (lf 8633913990596238000266) (lf 15638257863) (lf 14631067738) (lf 8633913990596238000266)) (node (lf 103916399648939) (lf 1666395090623021106) (lf 138552290541646) (lf 103916399648939))) (node (node (lf 11543879818) (lf 1504246261309063238) (lf 3260741) (lf 11543879818)) (node (lf 1400995) (lf 1794139) (lf 196624) (lf 1400995)) (node (lf 11745419407) (lf 8855486620552901755048) (lf 15436464230) (lf 11745419407)) (node (lf 581699) (lf 139104664576213) (lf 136354072559706) (lf 581699))) (node (node (lf 12013723795) (lf 16174948553) (lf 3391835) (lf 12013723795)) (node (lf 100617059377319) (lf 68725718605901) (lf 548888) (lf 100617059377319)) (node (lf 133602945163411) (lf 132507057873101) (lf 16241836146) (lf 133602945163411)) (node (lf 127008023060679) (lf 136905574121656) (lf 131957099724906) (lf 127008023060679)))) (node (node (node (lf 11208302727) (lf 8560262142083443769480) (lf 3416479) (lf 11208302727)) (node (lf 963870385950048390) (lf 14832836821) (lf 3285391) (lf 963870385950048390)) (node (lf 8560118009301034123400) (lf 827491) (lf 15435874332) (lf 8560118009301034123400)) (node (lf 101167352037526) (lf 1657386792527921200) (lf 15704342595) (lf 101167352037526))) (node (node (lf 2885804043) (lf 6241755211) (lf 3162419) (lf 2885804043)) (node (lf 10478164998020038606868) (lf 118211594469526) (lf 3424633) (lf 10478164998020038606868)) (node (lf 12684992683) (lf 1044962122311188646) (lf 15704809578) (lf 12684992683)) (node (lf 103366643826858) (lf 134156727894226) (lf 126458199326806) (lf 103366643826858))) (node (node (lf 43431850270727) (lf 14027448523) (lf 3408207) (lf 43431850270727)) (node (lf 1384611) (lf 1558295504352788506) (lf 1523728) (lf 1384611)) (node (lf 7583703057) (lf 15906726115) (lf 16644423800) (lf 7583703057)) (node (lf 598083) (lf 9298276040563618513076) (lf 15704342629) (lf 598083))) (node (node (lf 14161436819) (lf 63228026183699) (lf 3539291) (lf 14161436819)) (node (lf 100617059360903) (lf 14832853197) (lf 1875992) (lf 100617059360903)) (node (lf 8929061900174174208146) (lf 139104127393965) (lf 13825949774) (lf 8929061900174174208146)) (node (lf 127008023044231) (lf 1711436585663037532) (lf 133057014022256) (lf 127008023044231))))) (node (node (node (node (lf 9518817198302440800262) (lf 1035945575865442438) (lf 139104664527037) (lf 9518817198302440800262)) (node (lf 14228553877) (lf 120410953375891) (lf 3424615) (lf 14228553877)) (node (lf 1384489) (lf 1135028616763703500) (lf 286748) (lf 1384489)) (node (lf 12685090997) (lf 1974447) (lf 15436562534) (lf 12685090997))) (node (node (lf 11208417415) (lf 58829174300683) (lf 3293455) (lf 11208417415)) (node (lf 1269787) (lf 48934106587159) (lf 3482023) (lf 1269787)) (node (lf 102815948431499) (lf 1941733) (lf 1425571) (lf 102815948431499)) (node (lf 8120639513) (lf 132507057856721) (lf 119860592590926) (lf 8120639513))) (node (node (lf 13624270987) (lf 14027432139) (lf 3408193) (lf 13624270987)) (node (lf 10335993998) (lf 136903762043093) (lf 3375485) (lf 10335993998)) (node (lf 15906349229) (lf 136905372803303) (lf 1523886) (lf 15906349229)) (node (lf 4094074909) (lf 68727597867123) (lf 138552827412566) (lf 4094074909))) (node (node (lf 13892706439) (lf 1712209) (lf 3359063) (lf 13892706439)) (node (lf 1876137) (lf 990912328639266970) (lf 15704342544) (lf 1876137)) (node (lf 1378130076700524562) (lf 15772246187) (lf 14362787926) (lf 1378130076700524562)) (node (lf 1745101) (lf 1693419988130267224) (lf 16644874360) (lf 1745101)))) (node (node (node (lf 1204363) (lf 14564270279) (lf 139104597409980) (lf 1204363)) (node (lf 12282159251) (lf 981902380739747986) (lf 3342697) (lf 12282159251)) (node (lf 12416524455) (lf 14765719760) (lf 1523740) (lf 12416524455)) (node (lf 101717107957927) (lf 1892559) (lf 16644522104) (lf 101717107957927))) (node (node (lf 13745036271623) (lf 120410416439435) (lf 3178789) (lf 13745036271623)) (node (lf 12550627467) (lf 1540278906820018198) (lf 3391859) (lf 12550627467)) (node (lf 129205167022219) (lf 1612345848116297766) (lf 13825761358) (lf 129205167022219)) (node (lf 136351858475188) (lf 1666395641519816786) (lf 131955220676686) (lf 136351858475188))) (node (node (lf 15944059559947) (lf 15906611405) (lf 3547567) (lf 15944059559947)) (node (lf 417827) (lf 16711885013) (lf 3473789) (lf 417827)) (node (lf 96218744414351) (lf 136905372803241) (lf 14631157850) (lf 96218744414351)) (node (lf 103916332548268) (lf 139104933028083) (lf 128657491050586) (lf 103916332548268))) (node (node (lf 3422740499) (lf 14027448521) (lf 3490135) (lf 3422740499)) (node (lf 1026919682631073954) (lf 1810525) (lf 1425432) (lf 1026919682631073954)) (node (lf 133603213615283) (lf 62129722712109) (lf 15436529766) (lf 133603213615283)) (node (lf 56630687948871) (lf 136905641238713) (lf 133056342933606) (lf 56630687948871)))) (node (node (node (lf 1105927) (lf 14027399305) (lf 3195139) (lf 1105927)) (node (lf 14429642887) (lf 14564368595) (lf 3457387) (lf 14429642887)) (node (lf 15637815465) (lf 1053968771944571042) (lf 14630469660) (lf 15637815465)) (node (lf 828762948696850582) (lf 1974385) (lf 14630469699) (lf 828762948696850582))) (node (node (lf 13423149193) (lf 1053962173263995018) (lf 3326247) (lf 13423149193)) (node (lf 120409073868939) (lf 118761685926086) (lf 3539315) (lf 120409073868939)) (node (lf 1417261) (lf 15504007367) (lf 15435874339) (lf 1417261)) (node (lf 103916399648923) (lf 134706483716307) (lf 119861129461846) (lf 103916399648923))) (node (node (lf 13691363466) (lf 1504246261309063182) (lf 3293509) (lf 13691363466)) (node (lf 1466531) (lf 1558296054712647754) (lf 1335312) (lf 1466531)) (node (lf 792729753094504590) (lf 1630362445917470794) (lf 15704899690) (lf 792729753094504590)) (node (lf 614467) (lf 139104664576181) (lf 138553095848026) (lf 614467))) (node (node (lf 14161207443) (lf 1080978823360118984) (lf 3440987) (lf 14161207443)) (node (lf 96218610196615) (lf 51133398229021) (lf 13825064984) (lf 96218610196615)) (node (lf 133603213598867) (lf 139104127639757) (lf 16644489336) (lf 133603213598867)) (node (lf 118210990497927) (lf 136905573990584) (lf 133056611369066) (lf 118210990497927)))) (node (node (node (lf 13355786375) (lf 1663051) (lf 3449251) (lf 13355786375)) (node (lf 48929945346069) (lf 16443449557) (lf 3375473) (lf 48929945346069)) (node (lf 1400875) (lf 860261) (lf 15704342556) (lf 1400875)) (node (lf 100617260679318) (lf 1657386792527724592) (lf 16107044931) (lf 100617260679318))) (node (node (lf 2885902347) (lf 7315497035) (lf 3195187) (lf 2885902347)) (node (lf 10478164998020038606860) (lf 1777753) (lf 3449251) (lf 10478164998020038606860)) (node (lf 15906218155) (lf 1908841) (lf 16107462768) (lf 15906218155)) (node (lf 103366643826842) (lf 134156727894194) (lf 128657222615126) (lf 103366643826842))) (node (node (lf 1215980696489771014) (lf 14027448519) (lf 3440975) (lf 1215980696489771014)) (node (lf 1417379) (lf 121510733439179) (lf 14362001424) (lf 1417379)) (node (lf 132503030849709) (lf 15906726091) (lf 16912859260) (lf 132503030849709)) (node (lf 11953940565911115726914) (lf 9150688575524852891828) (lf 15705350250) (lf 11953940565911115726914))) (node (node (lf 7748434236364146507923) (lf 120410953392339) (lf 3318163) (lf 7748434236364146507923)) (node (lf 127005875364007) (lf 16980353243) (lf 15435874328) (lf 127005875364007)) (node (lf 7852171315) (lf 8855504637150434525356) (lf 14362820694) (lf 7852171315)) (node (lf 1035945575865450695) (lf 1711436585663037500) (lf 136355548954736) (lf 1035945575865450695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb2303c15d09b1 0xe82304c1d503b6 0x134c241460b8c0e 0x108e211844c8c1b) (w 0x1124226c4bf0979 0x12f425f84a28c1f 0xf9e1a083e68947 0xcb4308c60d0975)) (q (w 0x1222309c34107ce 0x185e19986158842 0x127a30cc10f0335 0x5cc0de461b89a6) (w 0x182e1a0860a8c3b 0x187e06b81770029 0x31a21ec4c30879 0x62c1f146218132))) (q (q (w 0x120e30d84828c47 0x6040bc46258736 0x4f409f840e8c4f 0x18ae29880148c53) (w 0x151429480610029 0x118625384608c5b 0x11ca231c48108c5 0x14d400a462f89a6)) (q (w 0x18c631784c68a6b 0x7aa295c52b0029 0x103a319c3050606 0x3b41938329039e) (w 0x9b40f5463581d6 0xc9c194840c8c6f 0x11ae25f846a8c73 0x5231dc4d308cd)))) (q (q (q (w 0x11ac22f45298a52 0x18fe26584c88c7b 0x3ba320c069018d 0x103a298c5bb0a62) (w 0xfda2ddc3270652 0xca41df4643879e 0x191e02281c28c8b 0x152a324c0b3018d)) (q (w 0x67a325c06300c2 0x14d2326c0d301ae 0x193e05980af0156 0x2bc328c061018d) (w 0x19561e783be8ca7 0x11d232bc4d308b5 0x196623484758996 0xf3c1f9465b85b2))) (q (q (w 0x197e25f845e8cbb 0x1732330c22f05c9 0x157a331c5ef04f6 0xcc2332c50b0392) (w 0x149c00a46678682 0x193632680148cd3 0xef2297c52f0029 0x40a335c3230652)) (q (w 0xca41fa466d81a6 0x1084252466f864a 0x124626984908843 0x6ba252c4a307d9) (w 0x12c20d7c1b101ca 0x134c25641b1897e 0xbb412482348963 0x19ce034867185d2))))) (q (q (q (q (w 0x131a33ac171037d 0x12c424f46778922 0x19ee25d83ec8cf3 0x12f4200841f0999) (w 0x25c0488014883f 0x6040c381be8cfb 0x70c09e81328cff 0x130c20a4681837e)) (q (w 0x36c003842f082b 0x1a1626584ae8d07 0x107620e84850665 0x12be25784cb0909) (w 0x1282343c3b50666 0xf141ff44a18c7e 0x1a2e05982e88d13 0x31a346c3c70801))) (q (q (w 0xc8c18c468f8112 0xd041f6431981b2 0x116e30d845a8d23 0x70230dc29f07bd) (w 0x129c24b42e185c2 0x10340c683de8d27 0x132c24946958826 0x132e14d82908927)) (q (w 0x104a34bc0b30385 0x9c418746998546 0x19c03486688d37 0x70c06a86808d3b) (w 0x1a7e30385588d03 0x127a350c36d0805 0xa8404346a38c76 0x7aa03fc07f0312)))) (q (q (q (w 0xaf415c81f1058a 0x6261078202810f 0xe7a150c2bd0572 0x12fc24346a586da) (w 0x186630c866c8d4f 0xb92354c2fd03d5 0xac15e46ab85fa 0xa740f546ad804e)) (q (w 0x8c01582648d5f 0x1ace12482e88d63 0x7aa35ac0ad018d 0xaf235bc2c50592) (w 0x8340f546b983f6 0x1aee18782bb048e 0x6ca35ec2d103d5 0x12b41d746bf81c6))) (q (q (w 0xe2418c44ad884a 0x62c1f046c186d2 0x1aa2361c3f307f2 0xb0c1f546a985f6) (w 0x582363c3c70d8b 0x6b20b0c16301c6 0x46c1aa41638302 0x18da364c3f307ee)) (q (w 0x18640cf426f84de 0x13b627680148c6f 0x109621284c70805 0x77c003841508a1) (w 0x204018802f082b 0xbe05180a5010a 0xc61c8838d062d 0x1146204818d07c5)))))) (q (q (q (q (q (w 0x7aa06ec0dd0029 0xca4361427584ea 0x5cc0cf46cb87e6 0x1b3e0b981c28d9b) (w 0x742368c3cf0819 0xc5a369c409031a 0x83c10043178646 0x1b5615183bc8403)) (q (w 0xfca36bc2ff0821 0xfda36cc351059a 0xbb236dc3f30236 0x5cc1e146b38d66) (w 0x1b7e0b5819a8dbb 0x105611082250829 0x8d2370c2cb0571 0x1b8e17482e50096))) (q (q (w 0x1b960c283b907bd 0x11ca373c0b3037d 0xd5a212c2d7084a 0xb3c35e447386da) (w 0x9d613982748d7b 0x125e24b84a708f1 0x6f2374c35b05ae 0xefa375c185031a)) (q (w 0x4bc36746ed82e6 0x1bc616184ee8ddf 0x31a379c267061d 0x189419646f580c6) (w 0xe9e1d383f28c4b 0xc3a237c48108dd 0x1be61c086f784ee 0x1be237dc2f90a15)))) (q (q (q (w 0x1bf60f3829f0546 0xd041f384a30735 0xae21cdc5550ab2 0x1bf237fc2b70052) (w 0xd741e146fd8716 0x1c0e0f7854a8e03 0x1c160e281bd0a8d 0x1c1e37f8203056d)) (q (w 0x1b22384c1ab07f1 0xb2c187470b8596 0x15140b985468e1b 0x1c46013866c8e1f) (w 0x1c02389c1990336 0x39438847018e1e 0x1b22388c1990336 0xac10147158536))) (q (q (w 0x93c126830e8e2f 0xa0416581eb0e33 0x1ec36785468e37 0x1a2238ec28f0a8a) (w 0x151c0b983bf0e0a 0x119c26984c70a8a 0x157c18782bf0552 0xdac1bb824f049a)) (q (w 0xd841ae854d04f2 0x7ac35e871488cf 0xe2c381846689a7 0x1c0438d84d30a9a) (w 0xc3a233c5550aa6 0x1af414d8299074e 0x154c233837503d6 0x1bac2a343758e02))))) (q (q (q (q (w 0xefa1d3c55307c6 0x79c1d384678e1e 0xddc1ae8361074f 0x1c0e0d384ee8d13) (w 0x2640cf87170575 0x1c162a2854702e6 0x1be21bac3750d11 0xa5c14c86898716)) (q (w 0x1c042a9837503d6 0x1c0637882a886eb 0x66a38bc3410659 0x5b41df471b80ee) (w 0xe241ba471f87a6 0x1c860c681be86eb 0xfca391c34707e5 0xe2c38347258536))) (q (q (w 0xfc40cd47278596 0x153c11486aa8e53 0x157c18286d08d57 0x1cb608883548e57) (w 0x1b3426480f10839 0x70c1e280c10802 0xc441b283c10cca 0xfec2a386dd02e6)) (q (w 0x7bc2a286fb0aaa 0x1c9c2a6838b0a96 0x154c0f586ab0aaa 0xdd42a981eb0e56) (w 0x115e22b81de883b 0xef41e1818507c5 0x1aae04c85448993 0x66407280950205)))) (q (q (q (w 0xf0431183e30336 0x149c2a2854702e6 0x40e2a9841d07f6 0x80c01586cd0a8d) (w 0xe2c2a28099057a 0xc4436e85468e4f 0x1bc42ae86130a8a 0x7bc1e2854d0aba)) (q (w 0xe2c319854b081a 0x40c2af87270a9a 0x10742a9855506ea 0x4241a241038ab2) (w 0x1c1a20ec32d0666 0xe0408146138596 0x11ee240847a8207 0x9da240c0b705d9))) (q (q (w 0x1bf4081472783ce 0x1bf638783c08207 0xc0c20641038206 0x155438b85588e57) (w 0x1cc605985468e5f 0x1032243c65f090d 0x7bc12a465f8c66 0x40e1c481028e67)) (q (w 0x79c14b82990df1 0x151a39ac1030716 0x1cde147807b0386 0x1cdc1c583090e09) (w 0x154c39a81eb05fa 0x1ce608183bb06ca 0x1cee2a380af0385 0x9440de814500a9))))))) (q (q (q (q (q (q (w 0xd8c1dd830d0a8e 0x1c14081837506ca 0x1cdc1c5873903d6 0xeec1b285530e6a) (w 0xd941dd873b0206 0x11b438041458206 0x7bc3978489094e 0x9e40a282850a9a)) (q (w 0xc441c5854b0aaa 0xbaa0a2c3810206 0x1c741ddc2fd0e62 0x1b2438584d3052e) (w 0xd8c1b281450aba 0xe040818553076e 0x1ec03580c6828b 0xa3c005800f00ee))) (q (q (w 0xd8e1c581030e6a 0x70a1d3c3fb074d 0x11dc2a382dd014e 0xee41f384bd097e) (w 0xe9c2af865f078a 0x1c34187855d057e 0xda410f8249048e 0x15642aa827906ea)) (q (w 0x7ac2a781450702 0x154c08183630502 0xd8c1c58704828b 0x131c3328400848f) (w 0x91e1848246874f 0xaec2a2802b033d 0x151c09780150cfa 0x3e40cf43b78a4e)))) (q (q (q (w 0x4a409780548913 0xd9c186854704a2 0x514123870f076e 0xd8c140828903d6) (w 0x51608183750aa6 0xa0c0f582290775 0x40e0818553028a 0x5f20a2c0d9062d)) (q (w 0xca41ef417d81ae 0xa0619483e0848f 0x5ea141c0d90635 0x354098417b81ae) (w 0x4d606a81348263 0x412099c0d50265 0xca41ee410581a6 0x5e606b8178862f))) (q (q (w 0xf8a18dc3290c45 0xc9c1bf43638652 0xd4e192835286cf 0x189a1aac32506a9) (w 0x18c34e437581ae 0xede194861a86ff 0x1b92018c0d90061 0xa8c22843bb8652)) (q (w 0xd1618f834487bb 0x59a1e6c3210799 0x32c07940cf819e 0x486066812081e7) (w 0x1a0b3c1d70829 0x105c00343df8836 0x1e20c800687c3 0x36a1f1c42f01b5))))) (q (q (q (q (w 0x114c0ef40db8862 0x77e22a81de882b 0x10a2122c4590489 0x113c2154417889e) (w 0x106e227842c8833 0x10fa214c4c30871 0x13141f0442b898a 0x36e26280da87c3)) (q (w 0x1a20ac4c50829 0x12740ef4007893a 0x109e23f842683bf 0x115a1efc47f07bd) (w 0x110c21b442d88fe 0x34e0698014885f 0x52070c0e10029 0x32400a40d981b2))) (q (q (w 0x35606a80148193 0x5206bc0d70029 0x14b400a40df81be 0x10de29c80148863) (w 0x5221cc5410029 0x142400a443f8a7e 0x113e2a180148887 0x52228c53d0029)) (q (w 0x34077401589ae 0x4600880ee801b 0xa0a009c01301dd 0xc8c01840ef8646) (w 0xa0e14d83ba8063 0x40a1ddc32907b9 0x1bc41cd41038712 0x99c2ab855906da)))) (q (q (q (w 0xf7611187328737 0x1c3c1e144538a96 0x115e0818455828a 0x51422b829b08cd) (w 0x11662a981eb0206 0x114a23fc47508b9 0x80a229c26704e2 0x1f41df449d804a)) (q (w 0x40c0a28466894f 0x4400680d688cf 0xef4253828e897b 0x12fe1c2854a894f) (w 0x9b6139826d0729 0x3a4139c0490265 0xeec1b181bf037a 0x1dc31b44c38c66))) (q (q (w 0x4f40e844c58016 0x29c36781bf09af 0xb6431783a68a13 0x130c2af83d30a12) (w 0x151418782ef0c66 0xf142a785530a8e 0x79c13683b904f2 0x40c22c846708ae)) (q (w 0x62c08781b2874f 0xb4c159819b033e 0x4f409944c38a8a 0x3c03d86808a13) (w 0xb2c14785470a4f 0x79c08183a70986 0x119c22b83b908b2 0x115e11582ea874f)))))) (q (q (q (q (q (w 0x9c33484678166 0xb4c1f881990336 0x9b418785470a8a 0x40c0a2870f077e) (w 0xa1422c82fd03ce 0x40c22a83a70516 0x6fc115850884db 0x1c3c2a382eb0386)) (q (w 0x18f412d43a78e62 0x116614c86d488ab 0x130e1df829b0785 0xb72284c527051d) (w 0xe3c2a5452d8cb2 0xa6415186fc8a73 0xf0414f86f68a7b 0x14f412983830e1e))) (q (q (w 0x14fe136855303d6 0x127c2a0c15d073d 0x9b429f85388a87 0x186e1c182768a7f) (w 0x14fc14b830f04da 0x14f62a981eb0a7a 0x14fe208814706cd 0xe3c29e46238e56)) (q (w 0x23c06c453d84da 0x10841cf4627812a 0x136430384cf04d6 0x1bec1fd86650806) (w 0xe0c2a5855906da 0x9b40818557071e 0x19f603b828e899f 0xffa34ec0450265)))) (q (q (q (w 0x14e21ffc39f0942 0x3433445398446 0xf0236ac0110026 0x183c0e946e584f2) (w 0x71430381a707d6 0x197c20982c3078a 0x154c187824d09de 0xe0c2ac853d060a)) (q (w 0x79c2ae82d304da 0xf02307c53d0a9a 0xf3c2a3870f0a12 0x14f40f381030c1e) (w 0x1426267855f05aa 0x6fc0de837d04e5 0x6ca307c3050826 0x264366819b01f6))) (q (q (w 0x151c387860f0396 0x9b613681030a8a 0x14f2307c0990575 0x1424267855f04da) (w 0x1b44126870c84db 0x157c182850904da 0x66a126c53d099e 0xe9a136c175011e)) (q (w 0x9342a782fd0206 0x6c422f41038a7a 0xe9e23f82d6849b 0x15341c084530aad) (w 0x9c613885550e0e 0x1334226870307d1 0xf1c17786650802 0xc0c2af81030ab6))))) (q (q (q (q (w 0x15641a0855303d6 0xe042ab44cf8aaa 0x21a284c3af0626 0x9ec2a687070d56) (w 0x100426384b10a12 0x156c1e382990cca 0xc0c2af85550206 0x133c17782fb0a9e)) (q (w 0x154c0f5829d0aba 0xff431882d6810f 0x155c2a5836d0446 0x155a267c389071e) (w 0x1aac15c45098712 0xf1c267827b0a9a 0x156c2ae82ef0abe 0xa6414e85590206))) (q (q (w 0x7ac18182fb0a9e 0x21c1c180870aa6 0x6f4055817a810f 0xa7436444cf8382) (w 0x21c2a981eb0546 0xb5c23d84a88a7b 0xdb411184248953 0xe3c2ab854b084b)) (q (w 0xada32fc6650712 0x197a378c54d066a 0xfcc378855f04f6 0xc0c14e82ef0a7a) (w 0xbec2a782a30532 0x40c2ad855303d6 0x122a29ec559010e 0x7bc19682d708f6)))) (q (q (q (w 0x152c189865f8446 0x9ec1c083850aae 0x15341c286128de3 0x156c1f9833f0de2) (w 0x153c14c82ef0206 0x14f4391855505f6 0x154c0f582a3053a 0x118412d4087810e)) (q (w 0xbee21181d2853b 0x23c33444d189a2 0x21c37b453d812a 0x182c0d384a48de3) (w 0x9dc1c785550682 0x99c27785590586 0x1bc412f860e894b 0x21c18784a50a9a))) (q (q (w 0xfaa252c55d0a8a 0xf1c17c81c9083e 0x1134348855487d7 0x74c1b384490712) (w 0x104420681c5028e 0x69c30383eb0abe 0xa7c27785590a16 0x154c0f584a5057e)) (q (w 0x40c2ad855d010e 0x112634283ae883f 0x69c252c3eb0a15 0xaa2305c4ef0586) (w 0x15540f784530c7a 0xc3c1c083830aae 0x1a6c2a584ef0586 0x7b4307445384f6)))))))) (q (q (q (q (q (q (q (w 0xebc259846104aa 0xa6c206855f078e 0x1c1c111831304f2 0xe0c1d185570aaa) (w 0x40c2ad85450702 0xc3c133869b0a96 0x1bc61c187068747 0x7ac22983a30a99)) (q (w 0x40c2ad80870aa6 0xd5c349846c8747 0x88c0f783130552 0x155425f845384f6) (w 0xdac1b985570706 0x21c305855f081a 0xa7c15f81030ab6 0x7ac1d182c50a9a))) (q (q (w 0xe8e2ae841f0aa6 0x9fc1728261056d 0xe2c1c7839a84c3 0x8b4175439b878e) (w 0x10340a380b306ce 0xa6c1cd855f0dae 0x9dc130854d0d16 0x40c2ad8547061e)) (q (w 0x8b6043855303d6 0x98614b873105d1 0x21c2a981eb045a 0x8b61d1854f0aba) (w 0xbaa1cdc27f0e0d 0x95410f83c78166 0x9e4154846d08c2 0x153416181ef0d16)))) (q (q (q (w 0x151c13384ef0736 0x155434d830f0a96 0x7ac11682610706 0x153c2ae80870aa6) (w 0x21c344422d8746 0x8b42a981eb059e 0x117413d844884c3 0xa6c30982710a9a)) (q (w 0x15541f98313078a 0xc3c13b8383074a 0x7ac16781030ab6 0x9ec25642718aa6) (w 0xc4c1e2854d0a86 0x155426986c9056e 0x99c1c7825f06da 0x9c434d830f0ab2))) (q (q (w 0xb3c04381030ab6 0x1364116855303d6 0x97e13085570a9e 0x51c1b3869b04e1) (w 0x157c1ec840d0822 0x153c130855704be 0x154c0f582cf010e 0xe94392425f845a)) (q (w 0xc3c37c82770dc6 0x134c1724261859e 0x98434d838f04ba 0xb3c043825f061e) (w 0x21e2a981eb045a 0xf64116c53f0819 0x97e03e84c484bb 0x11da130c18d048d))))) (q (q (q (q (w 0x9415e42718362 0x103413084128737 0xe8e2a986d484c3 0xa4a20fc42308c9) (w 0x112615d82b700ee 0xefa256c2230aad 0x8f412a43d787ae 0x92c11a423d8482)) (q (w 0x7d415b4241808e 0x70c0e68132897f 0xd8c18d8710898b 0x5ee0c1817a89a7) (w 0xa4229fc1c30382 0x66a2a1c2eb00f6 0x7bc154460b80f2 0x149e03e85268d13))) (q (q (w 0x1a6e0f181f50891 0x1ec11ac23505d5 0x1b563718291001e 0xe8a37cc1730331) (w 0x7dc15d46fb839a 0x6740c0817c8dfb 0xb1c0f54701833e 0xa8c36142c7859a)) (q (w 0x150e2a182e48e07 0x1c161ed81a907e9 0x1c2e1bc81cd0825 0x1b0e0f182150d85) (w 0x10a61f184290241 0xa02388c171033d 0xd2c384471d831a 0x78c0f380868e47)))) (q (q (q (w 0x1cc601482008e5f 0xefa344c27b0d11 0x4a40de47298e52 0xa2c1e1473382e6) (w 0x1cd60a384108517 0x1cde127824b05c9 0xb1a180c3010da1 0x6fa39bc2850e6e)) (q (w 0x1cdc180473982e6 0xdec2074301858e 0x1bee0c386fa8e6f 0x183a389c1730e25) (w 0xfd2307c3f30422 0xf64364473b878a 0x5fc1e6473d83c6 0x7aa1e6c3af076a))) (q (q (w 0xddc130425d84ba 0x24c15c426183d6 0xf441de473f8512 0x110622080ce87a3) (w 0x12d23a0c2970525 0xf141d9474388de 0x1d1e0f383668e8b 0xaa23a4c27b0555)) (q (w 0x1964157474b84f6 0x18cc130474d85ae 0x1d3e1ed83f684c3 0x1d4611183a707b9) (w 0xa023a9c4630931 0xe2c2ab4755853e 0x674047817c8eaf 0x1dc06947598332)))))) (q (q (q (q (q (w 0x4ac0e0475b804e 0x15dc16184f08ebb 0x1d860d385768ebf 0x3523b1c2fb08c9) (w 0x7242bc47658092 0x1da609781c28ecf 0x70a176c0b305d9 0x14a23b5c1c10306)) (q (w 0x1db62b680130022 0x1d9e18287670a19 0xef23b6c00d0ed9 0xa3a3b7c29f052e) (w 0x60c2084771852e 0x1d2c13d865a8ee7 0x19f614b867c8cb7 0x1a2233dc63b0cf5))) (q (q (w 0x1a2222ac1ef08aa 0x14a2296c27b0a5a 0x1db23bac0af0156 0x1844198476d8ada) (w 0x69c1a0861187da 0x5040a184128eef 0x70403c81bc8ef3 0x276007809c8ef7)) (q (w 0xfca3bec119006d 0x12bc1d747038e06 0xadc3ad82ba8eff 0x12be25783b08eb7) (w 0x74235ac0910d69 0x1e0e0a087818306 0xaea3c2c1950385 0x1d406b47878e82)))) (q (q (q (w 0x14fe095853e8f13 0x7ec35c82970575 0x179e33785e68f17 0xaea3c6c36b06d1) (w 0x12123c7c2190422 0x1e46199835b0926 0xfdc36d81870359 0x1c76204871c8f27)) (q (w 0xaf415c80250311 0xd4e3c783528313 0x18aa3cac3cf0779 0x2723cbc095011e) (w 0x13140df409d8012 0xa4414c82ea898b 0x2543c447998902 0x104a3cdc19d0332))) (q (q (w 0x844102437d86fa 0x81610782048f3b 0x13e02780530d05 0x14e05480810179) (w 0x1bb2341c3130761 0x6d40bc479f879e 0x103c124818306d2 0xda20bcc377081a)) (q (w 0x103420782df036a 0xb8620582e085bf 0xb8420881b705d5 0xdd416f835f06c2) (w 0xb1c10c84a707ea 0xef403e817903d6 0x5e63b783cf077e 0x3b407381ad0bcd))))) (q (q (q (q (w 0x103a0bcc3e502f2 0xc9425e8379039a 0x1b6c1f983750302 0xef403e817907ee) (w 0x9620bcc3cf077e 0x9ac1d042c783de 0x8a417e82ea85bf 0x1b6c0b183f68453)) (q (w 0x7bc12d4163877e 0x702170c5af0bda 0x1b742ad435f8166 0xf7c21d43618a8a) (w 0x3429543698242 0x4121bac5850022 0x95a082c1570722 0x4c1ba437788fe))) (q (q (w 0x102e05781c087bf 0x72417c84d10d41 0x103c151824688ff 0x130c18d44d18826) (w 0x61c0de431b877e 0x185e30b84788bcf 0x91a3b7c1cd099d 0x1cd420646998d32)) (q (w 0x1e8603c819e8e6b 0x149e0e181290a4d 0x55a2f3c1810bcd 0xc5a3d1c113021e) (w 0xb2c0d943178d32 0x3fc1c982028d33 0xae41078079033e 0x264326807b057a)))) (q (q (q (w 0x1e9419d86368f4b 0x1ec15e8079033e 0x1aa19dc0990c9a 0xefa035c18901fe) (w 0x1e9e0c587a58062 0x197418347a98d32 0x1e9c0d9465d8e1a 0x8343c782930cba)) (q (w 0xaec10181e103c6 0x3fc150810f001e 0x2c404c818f0a8e 0x1ea4149465d8676) (w 0x3c150865d052e 0x43c04c833b0162 0xe4c0c7854701fe 0xe4c150465d8a8e))) (q (q (w 0x103c23f85908f4f 0x16242c581410286 0xee4287858106ea 0xe1c1c981590542) (w 0x1e8c1c681570722 0x67c38081810a8e 0x10c02480b10cba 0x2640d0833b001e)) (q (w 0x1f40aa819e8087 0x1a404c83910312 0x1884030864d0c42 0xcc2021c0990086) (w 0x151a0c4c4790c2a 0x6040cf40438086 0xcc62a381b301fa 0x1940ab838d0269))))))) (q (q (q (q (q (q (w 0x38c089810f0a8e 0x26419841358012 0x1df209ac043026a 0xb3615d802d059a) (w 0xcc615c83f10779 0xc419882850171 0x3f40328701018e 0x2400581350a8e)) (q (w 0x1e9a021c0990086 0x88c12a40b98722 0x10e0218560826b 0xcc603280610029) (w 0x6b40c081870375 0x54095833b8f46 0x10c04b80990182 0xac3c340158662))) (q (q (w 0x1c5414943758d5a 0x1a6416682b903ee 0xe441c381b309c6 0x67c0c081b90f46) (w 0x136c32680fd0d9a 0x5406380af0166 0x70a00ac0430662 0x5c40cf82cd829e)) (q (w 0x1fe03f82b888ff 0x244063847f09b5 0x5602180150156 0x25c23fc065018d) (w 0xa1c33986b489c7 0x4ac05984e301aa 0x54c063465d825a 0x4ac27180d50122)))) (q (q (q (w 0xa7423c46738086 0x193214ec2d703da 0x19343ba46b58132 0x118412a47158156) (w 0x15cc16e826b08f2 0xe1c13c81ed0446 0xe4c15c82bb0aca 0x6bc2b885690596)) (q (w 0x10c32e812d002a 0x4b607e819e802b 0x29c0958715002a 0x10c33981b90182) (w 0xb410d877c802b 0x194316421b8576 0x184310833a8c5b 0x179c0d6433b815e))) (q (q (w 0x10c00a862d0f46 0xd5439282928cbb 0xe441c381f70572 0x5cc10d86990366) (w 0x3f42f387a30166 0x193403284e3025a 0x5419d865d0132 0x30c0e0465d8086)) (q (w 0x2c03587108ce7 0x1ac16581ae80d7 0x1a400a833b0572 0x24402180ab018e) (w 0x1f40e1406b8cba 0x1974055806b0677 0xaea00ac043002a 0x2ac326802b0596))))) (q (q (q (q (w 0x179c0e181b3015e 0x264021810f031e 0xc3a035c0150a8a 0x193403182030c36) (w 0xa5c14c82bb004a 0x1b3414981e303ce 0x10c0db80c70e22 0x542a28099033e)) (q (w 0xbac12086948c37 0x74417f838f0712 0x9060d980e301ce 0xaec0e683350d95) (w 0x9040d582cb0746 0x67c0db81810d9a 0x84424e42418a8a 0xaec0e686cb04c6))) (q (q (w 0x1b340d582cb0746 0x98e2a2819f0302 0x1a5435d824b0d6d 0x39c0e882ff05d6) (w 0x90413181b301c6 0x67c0db81810d9a 0x31c30d827f0a8a 0x10c04c819f036e)) (q (w 0x96a120c0150a8a 0x74c29c84450cae 0x1a7c2ab854f0a96 0x120410183830712) (w 0x94326804700c6 0xae415e81ed041e 0x6dc06380590482 0x10c38881a1038a)))) (q (q (q (w 0x542a28099033e 0x10c03586730483 0x2cc39782928497 0x151404c86cd0e22) (w 0x153c252855a84c7 0xedc208855d0abe 0xae430982bf0612 0x7ec0fb81fd04c6)) (q (w 0x2bc059864d0436 0x1b340d0824b0c42 0x67c0c080430e22 0x90400a85450132) (w 0x94326406b80d6 0x1ab40cf41fb808a 0x188405781b90c9a 0x7f604c82bd03f6))) (q (q (w 0x7f4055817100fd 0x19fc1d1407f8132 0x43c2a281710a4e 0x1fc04c80ab0e22) (w 0x10c00a854500d6 0x4cc11486b683fb 0x60434c80e301ce 0xa5c366819f0526)) (q (w 0x7ec32682bb0046 0x1fc04c80c7008a 0x10c00a854500d6 0xd941df41fb83fa) (w 0x6cc074818b0266 0xe8c09481448437 0xa4c10d81a90e52 0x43c01582bb052e)))))) (q (q (q (q (q (w 0x6e4326819f0202 0x7f40fd80af0166 0x151404c806b00fe 0x96a00ac0150086) (w 0xcdc3834043874e 0xf3c207406b856e 0x7ee189856e80ff 0x70a0fec24f06cd)) (q (w 0xf14372421b82a6 0x7840f183068453 0x103c0fe84108483 0x1cb2125c18b03fb) (w 0x93e1fa83f70432 0xa7c0f1872d07f1 0xe72131c24f0502 0xd341d5427f8682))) (q (q (w 0xade11182da853f 0xf8a19ac77f0659 0xbbc2094337887a 0xe9e1a481ea873b) (w 0x13ca1f1c27b0e99 0xb221ec58f0586 0x1206032809501fa 0x5f224ec0d30f35)) (q (w 0x6141dc84a580fa 0x14e61b683fe8a4f 0x66230dc1e30e4d 0x8ac173465d830a) (w 0x1d0c1da42e785fa 0x1932339c27b0e92 0x26431080af0156 0x5c416680c68d77)))) (q (q (q (w 0x2ac06342cd811e 0x2bc06346cb81a6 0x1c1e05580d28dcb 0x1c1a365c6e50d95) (w 0x185c16e46e5815e 0x159230bc2230626 0x4ac3c447078726 0x19f238ac1bf0382)) (q (w 0xa8c38e42b38566 0x1c7604c87968cfb 0x151225ec0130979 0x26c096462d8c5a) (w 0x132633584c8825b 0xda20f4c1e90e79 0x19bc1274369819a 0x14fe007853e849f))) (q (q (w 0x8de02582e3046d 0xefa171c58507bd 0xe6a1b1c4c306c6 0x3f4380439b8042) (w 0x1a3e02c868e87bf 0x1b7a392c3870ae5 0xe1c2a346df811e 0x1ca611184548e4f)) (q (w 0x66a0bec07902f9 0x80c15d472d8306 0x1dfe010819c8e7b 0x67a3c4c0ff049d) (w 0x5f23cbc08f02ea 0x5f6063819b030a 0x6723abc3130ead 0xe442a347a78f12))))) (q (q (q (q (w 0x1eae04780d48f53 0xab23d6c065087d 0x19ee0f783410cf6 0x78c0f382990ded) (w 0x1ebe21980f28def 0x34a3d8c339077d 0x10423d9c79b01fa 0x1e8406341cf839e)) (q (w 0x23c0a6814b0f43 0x182e047860a829b 0x66a3dac22306b5 0x63c0de47b7802a) (w 0x1eee03981be8f73 0xc6a3dec273037d 0x9ec1d7431b82e6 0xdec18b87368f7f))) (q (q (w 0x1cde3dc8156862f 0x34008801301b1 0x5a425e47b98646 0x1f0e00980d28f83) (w 0x16c23e2c29b0501 0x159a3e3c4e904d6 0xc4c38b475f8ebe 0xfa61a083e88f93)) (q (w 0x2f40408083009d 0xa141de404f817e 0x1a8425086a4817f 0x1ce03981c28943) (w 0x5cc37c80270335 0x3e43e0819a8f97 0x3a41254027804e 0xaf410786ae8497)))) (q (q (q (w 0x1d1c123420f8572 0xec2357c1fd09a2 0x8c3bf46798cf2 0x85410983f88e8f) (w 0x1f363a183b28eff 0x1f3e0b981690501 0x1342257c4af065d 0x1eba3e8c6af0286)) (q (w 0x9ec32f47af81b6 0x1f4e049819a8cbf 0x1d223eac0ff0331 0x3ec3e047d78c76) (w 0x10023ecc19b033a 0xfe2114c2d90452 0x1ee23edc3f50eaa 0x1bfa3eec1a90356))) (q (q (w 0xa063aa82810536 0x1bb23efc1cb037d 0x25427647218e42 0x3406a47e1811e) (w 0x3429747e38026 0x16a62d480130022 0x1cea32fc3130cbd 0xf3c1fa473b867e)) (q (w 0x1604394857e8fcb 0x1ca62c4858d0b0e 0x44009800d086d 0x5bc1eb47e78bb6) (w 0x1fa604787b282df 0xc96194832507e5 0xb321e0c1730781 0x182e3cd87b30c16))))))))) (q (q (q (q (q (q (q (q (w 0xd9601883650265 0x1d6235fc0e90d7d 0x9a40ef47eb875a 0x9a619b80ce83bf) (w 0xfd219bc14f0d95 0x29c06346cb868e 0x1fbe0ae82de8fdb 0x130e1e184c3051d)) (q (w 0x8a631f84750451 0xcf23f8c3cf0821 0x103a3f9c38901de 0xed23fac18b030e) (w 0x8641fb47f78626 0xf6e38283db06aa 0x6620b6c16d07ad 0x1d620c1c183030e))) (q (q (w 0x135c0e143d781ea 0x9e41e044d7837e 0x7540ec82ae8e0b 0x144e0e485128ff3) (w 0xfda151c2a30f9d 0x1d8427847fb8cfa 0x1f8e00887e28ec3 0x6f2253c3cf094d)) (q (w 0x1a242aa47bd8f7a 0x1ff62a7854b0ab6 0x1ffe29081c90c01 0x1f7a1a3c34707f1) (w 0xfda400c0110f82 0x1f3c1fb480387b2 0x20160f783328f9f 0x440068013087d)))) (q (q (q (w 0x201e12484128027 0x1a1e0f783130d0d 0xff2404c75308e5 0xfa42c743fd8c62) (w 0x4a1f4c5870b16 0x6a43a740138bc2 0x202e25e86548e9f 0x67415e802b0541)) (q (w 0x4400687c2901b 0x190c15983bc8f87 0xf3c127480f879e 0xa415a82009023) (w 0x19bc13187588053 0x1d6635085d0856b 0x127624e81010f35 0x1eda11bc249046d))) (q (q (w 0x1c1c2a247b78132 0x92e0c3824a8e0f 0x1c8203ac0750f75 0xc0c311472182d2) (w 0x1b0e0f286c28c47 0xc5a396c1870e59 0xa5c37b431781d2 0x10a606684288def)) (q (w 0x98a166c0ab0599 0xf5431142638cde 0x84e10986c287ab 0x1eaa311c0470f31) (w 0x79c11a46c3812a 0x8d633882910532 0x30c05983750d75 0x943c343758132))))) (q (q (q (q (w 0x1294406439b8736 0x3c31144a58336 0x1eae17f830e8f0f 0x8ca3ddc3130ce5) (w 0x15fa409c6c10716 0xbe4287443d887a 0x1b042fb48158b02 0x1d240f785cc902f)) (q (w 0x1fe42ca4819855a 0x16fc16185009037 0x9fc25183e6903b 0xf9e0b880d684ff) (w 0x13fa003c0070881 0x1aea220c5bd0586 0x6743d980fd00c2 0x2643db801502e2))) (q (q (w 0x39607283d6903f 0xb921ebc4bf03d5 0x5c43e944bf85fe 0x23c16681968fa7) (w 0x54437542cd82e2 0x1e9418d83630df2 0x1b320a8c1730062 0xe5218dc1730c32)) (q (w 0x18da1b1c231045e 0x10fa049c1710126 0x1c02410c2cd0ca6 0x1c42411c19f00fa) (w 0xbaa30cc1710c32 0x13437684c30812 0x1bbc0df81c3028a 0x7040e68800904b)))) (q (q (q (w 0x20960b98824904f 0x200641381271001 0x352412c00f1049 0x209e0e081bf02e2) (w 0x10fa414c0ab0885 0x1932415c0af0156 0x70a416c0ad0e3a 0x1882417c0d701aa)) (q (w 0x5d4145483180c2 0x2ac057844e8517 0x20d60f785b09067 0xa4c0f182970e79) (w 0x1fde13d87f68e7b 0x1d2415688350bdd 0x1cf639e82a0906b 0x209c026800f0f31))) (q (q (w 0x1d74413483786be 0x3c11887988ebb 0x131606b84c48463 0x1dca38dc07d0e35) (w 0x2c44164773830a 0x1ec1e1482d854a 0x114310483980f2 0x73a41dc83706be)) (q (w 0xa4c35c41cf8e6a 0xe6a35cc00b0f16 0x4ac0e1439b8016 0x5d414483c28f17) (w 0x20f61c5814482eb 0x1e6241fc4cb0459 0x8723ccc00f016e 0x8ac17240338066)))))) (q (q (q (q (q (w 0xa1c023864c85cb 0x20b415080c705d6 0x84c13b42878132 0xa860d383ea8427) (w 0x1b8a1f5c0b108ad 0x2bc32342e585ca 0x1e6222bc6bb02e6 0x574250422f845e)) (q (w 0x1b8e0e486a08c8f 0x13742be87ef0b15 0x136c3f78572905b 0x1b8c2c848418aca) (w 0x210e28785890b16 0x1e4e1e787930fe1 0x175a323c1c90c8d 0x21162fd85b5056e))) (q (q (w 0x211416c87590b9d 0x1c223acc63f08ea 0x19ac1eb4845869e 0xdb41fe82b687af) (w 0x19ae19286c887fb 0x18c63508631056d 0x1bf2364c22308e5 0x6440b146fd8136)) (q (w 0xd243c78145077e 0xfcc19286430c66 0xd743fa4163879e 0x1e3c04c8179035a) (w 0xef41eb814486bb 0x18ca1dfc1e303c2 0x18d631a83d78592 0x1514376817309a5)))) (q (q (q (w 0x1c9c1c18145070e 0x211e1c3810289a7 0x90426982990de1 0xc4436444d38612) (w 0x131c13c84910992 0x162c0e48843084a 0x15f42c485910a1e 0x9041c881028de3)) (q (w 0x15e421285729087 0xbbc3b387070ae2 0x132413c839502a2 0x1bc41838843028a) (w 0x16d2183c2ef09a6 0xb1403544c98a26 0x904183829908b2 0xa661c6854680d7))) (q (q (w 0xb16120838d0205 0x5442b4406b80d6 0x1ac2c082410206 0x40e120884680d7) (w 0x13740a8c26b0c8d 0x164428783078b16 0x193222cc57d0b12 0x100222bc09908ae)) (q (w 0x15c42bc83fd0ffe 0x80c263812d0e0e 0x30416c82bb0c5e 0xf1422c84d7014e) (w 0x184c13c82cb0cd6 0x19ac1dc83d3072a 0x1382060c6130596 0x145c2e785d102a2))))) (q (q (q (q (w 0x210c06085a70bae 0x40c035824105de 0x187c340406b858a 0xaec13c829c8183) (w 0x26c36641038572 0x19dc350409b8202 0xf0c37f861e8407 0x1f7407d81988483)) (q (w 0x4ac06a429d82e6 0xd741f942b98386 0x1512162c6430db2 0xe442a2435d870e) (w 0xeec05787148773 0x83c1de86ff0482 0x210413c84a88483 0x15b42b983410482))) (q (q (w 0x15bc11183090aee 0x5142b885690a8a 0xc142b2835d0772 0x9062b0806b05de) (w 0x906120838d0a89 0x1ac12082cb02c5 0xd763dc880a82c7 0xf3c16582c50c65)) (q (w 0x9040b181790646 0xd04416416380d6 0x162c2a383910b0e 0xb5c23c84210e4e) (w 0x163c11183bf04f2 0x20c20bcc57d0b12 0x18bc15b8547014e 0xf143d483e90976)))) (q (q (q (w 0x163c27981a702f2 0x1cfc295857d0b12 0x18d431987270dfa 0x58c035858505de) (w 0x1bf43b241798b02 0x18cc1eb87390c3a 0x5d437683290776 0x88c1bb82d682eb)) (q (w 0x26c39f84568483 0x5d4191814507ae 0x5e60bc816300d6 0x1872162c6bf0f95) (w 0x5e2024c7390092 0x1bf422b41798532 0xc8c31983d70e7e 0x58c0bc806b02ea))) (q (q (w 0x5e60e6873282eb 0xf3c31a860f0c65 0x1ac0ba81630b0a 0x73414e87b88533) (w 0x26c06c80490396 0xf3c1e082890f3e 0x190c159819a8137 0x26c0a281790fba)) (q (w 0xf3c3cf81730782 0x1ac0b181750532 0x26e13c82ae80d7 0x26404a82070065) (w 0x58e3fd830e8067 0x6b2010c0210735 0x19741fb41758316 0x80419e41ad8352))))))) (q (q (q (q (q (q (w 0x55a100c34b0e46 0xa6609580b70f0a 0x13a214ec78f06a9 0x2bc3b4433d82ba) (w 0xe6e379825486ef 0x1ca1ddc7cb06e9 0xbfc26b407382e2 0x2d403b8670877f)) (q (w 0xed413882dc816b 0xf5e17c84a087a7 0x66c07e817101a5 0x185438b43e9833a) (w 0x11663c1815687fb 0x742169c2d30e31 0xb5a250c739104a 0xb92254c46908ea))) (q (q (w 0x131e0e882ff107e 0x1282269c45b04ad 0x9a2289c1450e42 0x9a61da83af02fe) (w 0x3ec396813d0745 0x1b34367873901fe 0x5c431180d68acb 0x2cc41b813d0386)) (q (w 0x16d60da819e8adb 0xbfc36b84cb0d15 0x184e11180428c1f 0x8de132838b046d) (w 0x15141ddc3bb0339 0x25c05580150726 0x4e40bf84288c3f 0x25c05583ba8c5f)))) (q (q (q (w 0x1c5c24381348777 0x38c082463584d6 0x190a082c7810f06 0xb72180c80f0602) (w 0x924119464d84f6 0xe4c1c281608467 0x1b6c09e87e282c3 0x702124c3f7030e)) (q (w 0x9f416e465d839a 0x4cc026879884fb 0x1a0605986808cef 0x4e400d807106d1) (w 0xccc01d867306b6 0xb8418981ef08a6 0x1854230859f0bda 0x11d416e846d0d26))) (q (q (w 0x88c13d82ab08d2 0x14b402c87ec8037 0xf64395403b88aa 0xecc13882d880e3) (w 0x4c2155c165014e 0x2bc40041318cee 0xf6613d82ae85c3 0x115600580950e01)) (q (w 0xdf2114c2f90451 0x1cc41fc437d839a 0x5d41fc4677833a 0x1d541a3417587e6) (w 0xdcc13943478d96 0x9ce3fa85e70cfe 0xdce2bb86910add 0xc2c31983090439))))) (q (q (q (q (w 0x74c0d2804e8bcf 0x1d720d2c2f90392 0x4a350c0fd1056 0x3d435081cb039a) (w 0x4c0c388208d43 0x20aa365c0fd01ea 0x9ec30946d781fa 0x16bc2e881ef05f2)) (q (w 0x19042e080590ada 0xe342fa881f018e 0x148436b86cf0bfa 0x17b407e86cb027a) (w 0x3fe350860101fe 0x20ac07f80fd0eb9 0x1c443d640ff81fa 0x50409e81570a43))) (q (q (w 0x61c32980ff0026 0x3fc29087a28adb 0x88c01d45218ca6 0x15b42da85208077) (w 0x148607f819d01fe 0x17d4111831307a5 0xe342d785ed014e 0x1941c98391018e)) (q (w 0x194c0b28171087e 0x14841af85d104f6 0x1b342fe881f0b82 0xf4e07f819f01fe) (w 0x5c40dc847f087d 0x3fc1e9819f0ca6 0xf4e32983e881ff 0x1e2a125c24b0d5d)))) (q (q (q (w 0x23c04a843f1056 0x3fc0c8843f81fe 0x1e6411584c688ff 0x6c0a085d10a43) (w 0x170403082c302ae 0x17d404c879b0a06 0xe4c1c8838d0b5e 0x1cc2ff847f0112)) (q (w 0x17f407f819502d2 0x1eca00dc43f02e6 0x3fc039801b0816 0x4ac361401b88fe) (w 0x3fa00dc0ff0036 0x1e2221fc47f0fd2 0x6ec4008263031a 0x3fc2f0819501ea))) (q (q (w 0x20ac367801b08fe 0x10fc09583910012 0x19cc17285d08377 0xfd415f84cb0cfa) (w 0x504009811707f2 0x17d41c983130382 0xe340ab816502d2 0x17f42f681bb0332)) (q (w 0x1842e086cf0722 0x3fc04480991056 0x3c004801b08fe 0x12a2009c43f0256) (w 0x167200dc74b04f6 0x6ee0eb81db06ae 0x1e6a131c4d3073d 0x12e0e084cf0096)))))) (q (q (q (q (q (w 0x1f3a205c12f0815 0x1f6c1aa81e30432 0xe1c1c8816902e6 0x1fdc2d242198322) (w 0x169c2d885ad0b56 0xa4414b83f6887f 0x7bc1ec42978f8a 0x18cc1be825c87b3)) (q (w 0x1fcc1a58349001a 0xdf6182837c84bb 0x173a23fc09507cd 0x153a254c5d30d06) (w 0x15342ab85550f76 0x7ac17384d38ab6 0x2240b282cf057e 0xd340b88297015e))) (q (q (w 0x11fc1c08099070e 0x5a41a3866f0fb6 0xc3a173c1730322 0xb9c1fb82a3074a) (w 0x6440b481730fb6 0xe0434584d28547 0x1b4c1c280290fe6 0xafc04c80890382)) (q (w 0xe0c41b84d28053 0x132c01481b5025e 0xd3c42283f5057e 0x2bc15182e101c6) (w 0x59433783870132 0x644044817102e6 0xa623f8009032a 0x99402681630095)))) (q (q (q (w 0x2241c984d28097 0x58e04c816502e6 0x9bc3ce80630095 0xafc2a9872f07f2) (w 0x6440b4817302c6 0x11fc1c980990012 0x1fba025c38f032a 0x13943a480638d46)) (q (w 0x58e2f785cd0b56 0x1fbc196831309cd 0x7bc23684210c2a 0x1eec2d641b59032) (w 0x20d20dac1b50b4e 0x16c42e984e900c6 0x1fba031c163036a 0x169426f83130cf2))) (q (q (w 0x18c2e185bf0b7a 0x68c1b784288547 0x1a4c0e9839f0f6a 0x12dc25984230842) (w 0x137c189826b0762 0x16fc2de85a50b6e 0x12a20d1c4f90b86 0x169a173c3b304f6)) (q (w 0x12d423788351032 0x18f41ee434785ce 0x16c42e987c7106a 0x1d221a3c3470bee) (w 0x17bc2e686630f9a 0xa8c18f81a3068e 0x564009875d038a 0xd4083811d072a))))) (q (q (q (q (w 0xb441e282e10fe6 0xfd43ed8677057e 0x2bc01c800907f2 0x12c43a240358cde) (w 0x1fbc15f849f07ee 0x16ac272866302c6 0x862083c5ed0bde 0x4ac0ab811705c2)) (q (w 0x644337847f032a 0x13643f7854a822f 0x3142598421022e 0xd419f83c505ce) (w 0x11fc01480990096 0x5a40448191032a 0x18a0b1c17302ca 0x41c0b183f7057e))) (q (q (w 0x65404c8035067e 0xa4025847f02d2 0x5940b980890322 0x18c009855880c7) (w 0x116c1ee40638052 0x17f427487c70fde 0x18c2fb85b10ba6 0x12c01a833f020e)) (q (w 0x65423f80290132 0x5cc0b480890322 0x9ac1eb406382ca 0x155c2a7855f0a16) (w 0x15642a5860709b2 0x12f409381c1038a 0x18c100839105c2 0x19bc05780ef0012)))) (q (q (q (w 0x11fc01480990096 0x5cc0b48191032a 0x16408b854c80c7 0x9ac24f865704ae) (w 0x16dc26f82230fde 0x18c2df85c10b4a 0x5940258035067e 0x644044816902e6)) (q (w 0x11fc04c8029032a 0xe8439d83b2806b 0x11b423484210d0a 0xe242aa81ef055e) (w 0x9ec30384d904d6 0x15342a7838b0a96 0xd41c685590ab6 0x644044817302ca))) (q (q (w 0x1a2a01ac0990052 0x1f6c14b83490d52 0x19bc1b1820105c2 0x6540c8816902e2) (w 0x8c407780290012 0x2641178799015e 0x12e23f803502e6 0x12c14c8141098d)) (q (w 0x188c3cc822f0456 0x2bc01a8231106e 0x5a40b881730132 0xa6014847f0012) (w 0x200a01ac1270291 0x9ac12c404b859e 0x43c33f87e280c7 0x6dc24483a281df)))))))) (q (q (q (q (q (q (q (w 0x41e2a381cb039a 0x104c04381f3046d 0x6f43de813f06fa 0x154c397826f0a8e) (w 0xfc4358819c822f 0x87c208830f048e 0x11ec16c82dd05de 0x5940b483b5096a)) (q (w 0xe2c2ab8313022e 0x187c2a6827b020e 0x153c29e837f0cd2 0x29c05980af0156) (w 0x154c397826f0ab6 0x41e2a3838f0aaa 0xe2c08bc2c309a5 0xa42a6860f0aba))) (q (q (w 0xdfc06386210112 0x13bc0df816502e2 0x58e0838547071e 0xe2c2ae822f022d) (w 0x224014853d0a9a 0x5c41bf80c70c42 0x45e1c7854702ca 0x1c2423683fd0ab9)) (q (w 0xc4c13d8559055e 0xe140f6879d040a 0x8bc13285570a9e 0x25429e804d0716) (w 0x156c2a380c70112 0x68e2a6838f0aaa 0x70c0d1838b0d39 0x7341d181170f6e)))) (q (q (q (w 0x9bc08381630396 0x154c2a5872f09de 0xe3c25041078a8e 0x1b3c09e80c70a7a) (w 0x1ce40b987b70fbe 0x159430c41178a8e 0x19c325837f0a7a 0x41c2a3854b022e)) (q (w 0x58e080883c822f 0x130c29e86690d9a 0x45c05980af0156 0x151c08381730f6e) (w 0x58c26141078a96 0x45e0b986cd0f6e 0xc4c197810b04d1 0x14c0e9838b0aae))) (q (q (w 0x6a41d18665026e 0x3c427786c70aba 0x66c0cf81a1021e 0xbe42a885450a4a) (w 0x14e13d850b0abe 0x14c0b287570769 0x106c30a844d0362 0x11f423c84770846)) (q (w 0x1ae42a6827b05b2 0x15542ad855f05f2 0x14f4334850b022e 0x2cc055854f015e) (w 0xe3c2a38545014e 0x684127819880a7 0xbc0148385071e 0x100c11f83c50aba))))) (q (q (q (q (w 0x18fc16b84010d1a 0x11c4234841908ea 0x15242a385250e92 0xbe413d80890aa2) (w 0x135c0c682488217 0x157401481bf0386 0x199408582bf0586 0x8bc2a784d90a16)) (q (w 0x157c2a98547075a 0xe404c854d09de 0x144a01cc5450a7a 0x1ce4377813d071e) (w 0x14f401c855b0d9e 0xe62a285470132 0x209c0b8872d09ad 0x1bd4063806706fe))) (q (q (w 0x14c2a285470072 0xe62a2854b020e 0xe2029c6bd07f1 0x1c4429740678726) (w 0x1322083c06502aa 0x50c0e982d9073a 0x5642d4842308f6 0x1cdc3d184b7096a)) (q (w 0x5a40db827b087e 0x67c2d881650372 0x169c29780fd0d9a 0x31c05380b30156) (w 0xe441f481a1020e 0x15f440f85a5071a 0x194c03387070072 0x42e033857d0072)))) (q (q (q (w 0xb0c1a085210369 0x5040b280290b66 0x1d740e185af0306 0x16941c68157070e) (w 0x16c427b8089103e 0xe442d580af0d9e 0x14bc325857d0256 0x1c1c0858095011e)) (q (w 0x4ac3c280670072 0x254047852f015e 0x1c1c033857d0216 0xa40ce40678072) (w 0x1cc09e80748217 0x58e3dc8644822f 0x5cc367813d01de 0x3520d1c187021e))) (q (q (w 0x1b7203ac61d00ea 0x1cc03b811706ca 0x68c39c4073801e 0x45e0b9819b033e) (w 0x20e401883390635 0x2c039819f022e 0x3a43b7407382e6 0x8b414181c28347)) (q (w 0xba41758467009a 0x6620dac0b705fe 0x254063410b8216 0x80605981f380ca) (w 0x3e4102c1ab0215 0x58e0b187e281f3 0xf5210cc0af1051 0x1bec2a3422b83ce)))))) (q (q (q (q (q (w 0x8de1b08546845f 0xfaa049c00b0125 0x12403a423f85fa 0x10e021806680eb) (w 0xb92124c00b0c31 0x2cc11842578cc2 0x3e00780b48463 0x19a05ac3250e05)) (q (w 0x3a413942658cf6 0x9be30b806684d3 0x41a139c0af1075 0x6a41ed41078726) (w 0xa5e05b87868507 0x41a14cc0ab06e9 0xd2c0a2410780c2 0x19407b81568547))) (q (q (w 0x7340e587b8859f 0x2de05b878a8397 0xb4617b82f30859 0xc9c2f2806b0819) (w 0x3ac35e42e58652 0xc7e3b984bc85fb 0xcbe27981a70b1d 0xa2614481770785)) (q (w 0x1fc436881470979 0x51c36843478caa 0x1d4c12d434b8fe2 0x7242c8434f8f6a) (w 0x121c33343618a1e 0xff4236425984b2 0xc6e3e5831a86c7 0x85610a83a906a9)))) (q (q (q (w 0xc1418180eb074d 0xb7c27243558ef2 0x11e421085ed02b2 0x19c111865f05ae) (w 0xd54319834d067e 0x9ec075877905de 0x2bc3d98556869b 0x103c3bd81c107de)) (q (w 0x16221b7c5710b12 0xdba1bac0a70382 0x5040a1813b069a 0x121434284a8869b) (w 0x6f419683c502ca 0x19c2c081ef081e 0xd342e785cd0626 0xd5419f82ff0276))) (q (q (w 0x5040a1807f0ef2 0xadc0788188869b 0x133c1f780a70216 0x16340f7840f0382) (w 0x17bc03f833f00ce 0x3a41a685d30bee 0x50c03f83550276 0x1de417782ff0282)) (q (w 0xd3622485c28313 0x42c0b280f1095d 0xc4c1e283ef037a 0x16f42df8567081e) (w 0xd34224833f0afe 0xd5431982110312 0x1fc181813b01d6 0x1de417f81410286))))) (q (q (q (q (w 0x204c20585468313 0xc1409d8189071a 0xbfc0a0814300fe 0x88c40b41898ef2) (w 0x1f1c07f4211843e 0x118411b8255070e 0x29c0c882db08f2 0xfe42ba81c1037a)) (q (w 0x19c0f7821104a6 0x4ec18c85ef0b1a 0x1fc17f85d305de 0x1de40c481410286) (w 0x7e417080de8423 0x1dec0de818f0fe6 0x4ec07580e30aea 0x16340a0814300fe))) (q (q (w 0x3ac319821107f2 0x50c03f81890ef2 0x4243d742118282 0x74c3f78333038e) (w 0x12cc21184210c2a 0xb9c0f78313096e 0xe440af80ff0b9a 0x8cc360854f0b9e)) (q (w 0x5c0b084e10b4e 0x5940c882e10c9e 0x17242c081c1037a 0x3ac07181590a66) (w 0xf1417f813b026e 0x50c03f8779081e 0x6241fc81a10282 0x161c189858881ff)))) (q (q (q (w 0xe440b0c38d02bf 0xebc0b281bd0a8e 0x1b041ba41c78766 0xb6416b821f0446) (w 0x11dc0d881c68467 0x71e03f80670466 0xbbc09d80ff04f6 0x50c3bc840f078a)) (q (w 0x9ec15540ff8282 0x143c28b81c1037a 0xbfc177813b01fe 0x50c3bc840f078a) (w 0x4ec0d140ff8282 0x15840a0814300fe 0xc0c146821101fe 0xbfc0a0814300fe))) (q (q (w 0x9c41d840ff8ef2 0x16f42df8313056e 0x19c2a68391071a 0x7040de80a702ca) (w 0x3fc2bf85b70b86 0xbfc03f82ef0276 0x50c0a0840f078a 0x53412f40ff8ef2)) (q (w 0x5d4019820f0e7a 0x8340fa81f103ee 0x62407f84490c66 0x50c07580e300fe) (w 0xbfc18283030282 0x7bc3e440338ef2 0x4ee28d863281ff 0x8b20a6c3cf0db5))))))) (q (q (q (q (q (q (w 0x5d60f081e3048e 0xb20c4c26b0a81 0x83410b80df031e 0xc3c06182770efe) (w 0xb8403382530d7a 0xdec1be80eb01c6 0x6f401481c10ef6 0x30e0e68413027e)) (q (w 0xdf404383930c35 0x104c1bd870b02ea 0xedc1878247039a 0x30e07487350186) (w 0x204a0bac25300cd 0xdf41bc81290816 0x7c606182ff039a 0x10435e80330069))) (q (q (w 0xd60e6837d01d6 0xcc0a583f10215 0x70401a80570292 0x134420783950246) (w 0x7c40e6837d01d2 0x88c131403582ea 0x57413584510a6a 0x164083833100ca)) (q (w 0xe5400987a70e6e 0x1063bd81bd0052 0x1041ca86bf0f65 0x50c09f82e10ef6) (w 0x38c01a836b080a 0x30c17f81cd01d6 0x1a6a01ac17503e2 0x7410e40418d6e)))) (q (q (q (w 0x6e40f68669033e 0x31c12a830b0156 0x90423c805908c2 0x71c111826b05ae) (w 0x14f42ac855709b2 0x734071827b05c2 0x7c4033839105de 0xdf435e8405078a)) (q (w 0x3ac31980350692 0x30c18180e9048e 0x7601a83910a9a 0x63c0fc825d0d7d) (w 0x1dec170849d01ae 0x3a400e8629037a 0x7c401a81cd01c6 0x156c06180eb0c66))) (q (q (w 0xbfc2a780350722 0x7606180350722 0xd400e80410c65 0x30c17f837d01d6) (w 0x18cc13a829e803b 0xdec17e80330606 0x3ac061801d062e 0xb1200ec1cd06fa)) (q (w 0x1cc09f80d500fe 0x73400e861d0092 0x8ec1218356803b 0xc940c3835c806b) (w 0x1063f88643029a 0xd1202bc1fb0ae1 0xd2c0204073891e 0x7140ae81d28083))))) (q (q (q (q (w 0x1b141e281fd09ca 0xe5c260844b034e 0x31c0b8821a80ff 0x161c2b785550156) (w 0x161c2aa8653086e 0x1fc1c385ec8187 0x29c16e847b09fe 0x3f43668663018e)) (q (w 0x1734111881f0b7a 0xe342f580670402 0x742aa80c300ca 0x67a03fc56f0b0e) (w 0x17c408581ab0f82 0x161c2ed801d00fe 0x15bc2aa80c301fa 0x6940ad804e80ff))) (q (q (w 0x17ca027c2f90392 0x108c20d804f00fe 0x29c11182dd08fa 0x31c2e686630bd6) (w 0x19410086cd071a 0x1474061801701fa 0x14dc2cd85d909ca 0x13fc40f85bd00ce)) (q (w 0x13e2b785870aaa 0x1fe1ab83990659 0x17242f187bf0b71 0x1a061c321063a) (w 0x35e0bf806f80de 0xf7a083c7d70889 0x1dc08b413f8016 0x5cc36e84c300f6)))) (q (q (q (w 0x714024836080f7 0x23c04a84428287 0x13bc150855c8293 0x60c26b414b8a16) (w 0x25429e8075015e 0x5362a381730d9a 0x47c0c687050dd1 0x12405786cf09ae)) (q (w 0x56e033822302e6 0x56c33480ab0181 0xc542ab814d0202 0x142c2a3855b05f2) (w 0xee41fd83110722 0x5cc3db807a8183 0xe440a6c5470ab6 0x30616a83b90182))) (q (q (w 0xe0c2ab84250ab1 0xbe42a6827b0712 0x3041c886650a16 0x52a0adc06707f6) (w 0x88c08182bf0596 0x142428582f900ce 0x67408086bb00b2 0x151c0ad80150132)) (q (w 0x3061dc80c10722 0x70a081c38d0b11 0x1a3c3a6414b866e 0xe1c00940438086) (w 0x19c0e482f9084a 0x1a9c364841c82b7 0x117422f848d0926 0xb04161825b085a)))))) (q (q (q (w 0xc4c063803b00b2 0x9ec02182f105ea 0x5d6033822303de 0x60e0cf80fd0dc9) (w 0x56a0c3c1ef07c5 0x1ec228843904f6 0xb54313871d071a 0x56e04a808f103e)) (q (w 0x1d740e1819508b1 0x254030812b015e 0x6940ad8148834b 0x11ec16b414987f6) (w 0x1fdc13d8223096a 0x10dc315843908a2 0x31a0adc16502e2 0x135c33f8197029e))) (w 0x45c1c6815b0386 0xcbc81f00ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(7,8634062628076712550547),(8,1026919682631073931),(9,1080966727188471920),(10,1761465),(13,34760011924706101771714630),(14,139100771770541),(16,1089990971020664967),(19,68915671629080378624761991),(20,1121499123834839191),(23,3122240455364105195389349438561857214248787978),(24,1859759),(25,1139547609419358381),(26,1630361895557537869),(28,1425486),(29,371416772350995155627658633295),(32,1139547611231650008),(33,46547038665948186133741638),(36,1094478076094898315),(37,139104932765880),(39,15436267622),(41,1121523865866567864),(43,1053968768856645731),(49,12322933991431280402446),(51,78),(53,1094496220117393614),(55,19949194714727321413173254),(56,139104932954325),(57,15053083657681976754216),(58,8965964399369407094918),(61,8966135553199758074039),(63,7343118675746135497015423893323846),(67,13691846830),(73,8486470650642897944723),(77,1540347076876484630),(78,117659959222411),(90,9298280542513307295960),(91,986391134678147211),(92,968389380350853254),(95,1099011914909573335),(96,15503171675),(97,1666464917665529957),(100,80273610948643),(103,168228769128466),(105,91819019944070),(106,94018043199622),(107,35363515423647907258122246),(108,124804368777350),(109,14499591230488700059682),(110,92918531571846),(111,95117554827398),(112,99515601338502),(114,8929061902373466005673),(119,68915671633577930871070874),(121,161630893957126),(124,1121499123834757255),(127,886401642377635721902182555727),(129,12483682410),(130,623978908260229533159916683398),(131,11843327659312365101078),(133,1121499123901980838),(139,1094477526070411414),(144,163830185680906),(150,968374537145409671),(152,73148646149317538956542123),(153,1053937981860438154),(154,12322906976431257542726),(157,139103053611036),(159,8929061901823173116039),(161,1135040709042200637),(162,15705358563),(164,6899906538516582998107),(165,56523849896095908864639110),(166,1017933374835507314),(168,37783101309053563033591825),(173,2698708711537289176044026086613726479170363471),(175,1053968769125081187),(176,1035930180621590627),(177,8965928365623847772328),(179,2028466290842674116885172300431366),(182,1139544311555612853),(183,1139544311555645621),(186,209638863583805019674116299397493630189593),(188,9335147005211651268781),(189,1089975025887764626),(190,74055635513298410416554126),(193,6899906540167461298326),(195,284757342270103324890753482774),(196,1657386792527716369),(203,343042844954448522335855288133502823530587),(209,9335142475223409205418),(214,1121515066753458342),(215,16644513974),(216,3449203),(218,76473708756678423365509259),(221,199027308986435),(229,1139535512979595432),(231,1139544860908798132),(239,992862067351006255389415669826),(244,9335174029561080512725),(249,100617059254407),(254,9335151511563211866284),(256,986391135013691527),(257,13392899209596144156732),(258,1121499123834757286),(265,76171514204273410609627340),(266,1049465171041722536),(268,102814740168732),(276,1032515441575152628214060523546),(277,1139544312495554773),(279,1139514621990125736),(280,8929282597998741119115),(282,599233709255209296722970951818),(286,1504253408134668358),(287,14698520715),(290,126941195970631135958482956),(292,8486344547653704138899),(293,626472622208523650349258973356),(294,3039567),(295,9187577558973266985127),(299,1053963273782313099),(300,299615645461855750389538013198),(304,76473708765686172980248776),(306,36574175471422336863240214),(308,9335137971623983227054),(310,133603012305043),(311,284758551601751306392154980378),(313,73148092607368896418242694),(314,132506453704913),(318,12765664862996902658067),(319,36574286196933771584536624),(320,9298262528113656627335),(321,76473745650164369345388712),(323,69521352181640139468365958),(324,1094498968694907027),(325,1094498968963309715),(331,8929210537654111821963),(332,8929192508411927126171),(334,8855486620552029077654),(337,1121524965713928361),(345,119861331779735),(346,5111783787408652625982233968566452),(348,6899884020518647644294),(355,12322888959833724805134),(358,842274297670394003),(359,792729753094529159),(360,122407429003680743806222365),(361,9150652531333597339848),(367,13577312602188029493265),(368,9335079424828693086347),(369,102266662387880),(370,9335083945472898482290),(374,120410617757883),(381,238048294404144),(384,626472924476817994562208727191),(387,72542411928681953903632413),(396,16242229475),(397,73450729886136926427529366),(399,9335079442970366541992),(407,16644522041),(410,35063091988392191936053318),(413,950362337122140307),(414,133048558297137),(419,626472924476817994562544238760),(423,264948790447315183715521740814),(425,9150666052579047956630),(431,120409141239978),(432,16912957501),(433,12655011432248984223814),(434,124806113878154),(435,1080994218401956012),(436,2435168399753973153798),(441,113648177664763679797346360),(443,129205167079563),(446,139101979762861),(461,12323415951908559994950),(465,98967724851368),(476,1892534),(477,7932942225992777425031),(479,8154447271714434203802),(480,1099011913835569335),(483,120960977551547),(486,921139219441970303187357958226),(488,1121529913046376658),(489,842274297670394006),(492,103367400792108542871592982),(494,100949254004974105169363023),(496,14499438098204019736582),(499,842273747645841542),(511,37783212016548399215509552),(517,129205234262155),(522,14499591248083033849922),(523,3547409),(524,3547417),(525,3547421),(527,2744641),(529,3547457),(531,3318031),(533,3219763),(535,3350823),(536,80273610948675),(539,1035908187906162790),(540,1089951383434608754),(542,136353804664921),(544,1035945570160394329),(550,3449209),(551,1116972981198831736),(552,1053922586415644778),(553,284758853980834210783664201807),(554,1089973376687325319),(555,8966085996559346057350),(557,3023183),(560,3481935),(561,3514703),(565,3449175),(567,3514711),(569,13356005721448725102666),(570,3416411),(576,891813343278465159),(577,3023207),(584,3383659),(585,3416427),(587,2974043),(590,1040432681274458250),(593,3088753),(594,4908912641489139218137072927146134),(595,76473745663672971553325268),(598,1053937976423866443),(607,139102919475402),(610,626468388938715869480406302854),(619,1135009922515615898),(625,118209245298823),(630,80273610948632),(659,134704335896755),(660,100065357152390),(661,102264380407942),(662,284757342233196325944452268058),(663,927821796849270862),(664,963869287847886934),(668,37783212016547849459695664),(670,100616992120970),(671,8929066404873044705419),(673,8929215044004330766538),(733,16980418748),(755,9335097461769741320328),(772,196819561537603),(773,842274297670393994),(774,3383655),(776,36573843430029008950460454),(778,3481959),(782,1094478076094898346),(784,118209782169742),(786,34156139369264188121284678),(787,124806851911818),(788,139104596893867),(789,963850593868234838),(790,12215009423),(791,35365102064323975211974666),(792,309519165923766794971609792538),(794,2454451368833296762613055762251793),(795,8486326530506415587462),(796,16980418780),(797,3383639),(799,3416445),(803,37783101309053563100700689),(804,120409073827982),(806,12765664862997775466522),(807,102814740168794),(808,96217603424395),(809,102816082477195),(810,1139547611231699122),(811,3383631),(812,2842967),(813,34760011924706101771681818),(814,1139513521673158810),(818,16912859197),(819,13208413754460270542886),(820,95667310641286),(821,9187577558973267247304),(822,1035923583082487942),(824,8634062630277010899082),(826,846779546565034131),(831,102816753819802),(832,8634062617630748295306),(834,3416435),(835,284758551601733291994249576486),(836,103367400792108542938767439),(837,120960977617083),(840,13872496541113814548536),(841,3481963),(842,76473708765686722736128212),(843,120409074057386),(844,977399329055998120),(847,16107552817),(850,13577366650333239574576),(851,3449191),(853,14429831319),(854,118211594215559),(855,626472622208523650349258932396),(857,120410617782426),(858,968374534997622918),(859,125358889951436),(862,136904500256972),(863,16644513965),(864,1090000867967975594),(865,100616790794378),(867,113643639274792352479641625),(870,1094477526070509718),(871,1094477526070542490),(872,1139547611231781084),(873,134705007009964),(874,599233709292125307270466224332),(877,136905573990569),(879,101167352160403),(880,136903627784342),(881,14020088508102268911645),(882,102815545647238),(883,120409141239986),(885,134702725243050),(886,1099011914909311159),(887,8966176068551893532811),(891,131955691249870),(892,1094477526137757862),(895,118761685926023),(896,8929061901822569136274),(902,136903963369680),(903,16308920494),(904,842273746773524627),(905,73450729886136926427529384),(906,6936818041062713122950),(907,13208413754460270772294),(908,15906570445),(909,116010826260627),(910,100615448510550),(911,1121529913046130869),(914,12215246960),(915,1974458),(916,4908922549543368172693783256358926),(919,1745070),(924,1094478076094898330),(926,599232500292500697545736077446),(928,1089990971155439762),(929,3039575),(931,101167351849095),(935,1139547609419407541),(936,264950301641537240492568870991),(940,69291121041790809157195973726378098714),(941,972895730300936330),(942,6936818045462168944774),(943,136353804632153),(944,16644489273),(945,184172224643120),(949,102816485294234),(950,100067639132328),(952,981904030141407378),(954,102816552280198),(955,36574175471422335722242073),(958,13423288457),(960,138551150141612),(961,138551150141617),(962,6899906535768877908119),(965,842270998598467723),(966,1058470170803388525),(968,32342566145363964701524006),(969,9335174031209676865718),(970,1139547611231699154),(971,133602945056915),(973,101167352037514),(976,824250001341440142),(977,833262149740863630),(978,134156727500975),(980,1892538),(981,139102919524560),(984,1099011915244781735),(985,828762948495360138),(986,13355924648408021327914),(987,14429905074),(988,124806650757288),(990,8633923006042299809964),(992,8412557571359201657000),(993,1026919682631073959),(995,1089984367172657233),(997,1094477526137757831),(1000,626472622208523650349258932401),(1001,968376736571383955),(1002,1040432681274720431),(1004,69823878640316744065187990),(1006,1121521114201645228),(1007,1139513522210095258),(1008,100615448510488),(1009,1026919682631098536),(1010,1139547611231748280),(1011,1035926881885814886),(1013,6863017558368784269427),(1015,1657386792259280913),(1017,1089998668676251814),(1019,111829881547431942942285874),(1020,188022327369750),(1022,846824135369770964982606528599),(1024,76472970648196653763477643),(1026,13208332681419566997542),(1027,1139540461855793340),(1028,12359881541468409315402),(1030,69521167673662056447795350),(1032,76473745663680668939780263),(1033,73148720008353628869181578),(1034,119859250700381),(1036,846820508149126327687409426454),(1037,188030850195478),(1038,1053959968669909081),(1039,118210050842799),(1041,8929174493463661822102),(1047,842257802512646278),(1048,968374536943911051),(1049,1116995522328051832),(1056,1657456618093592680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872345,get4 s1872345 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872345 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1b341c6815b0305 0x30403381970dca 0xbe40a483fb103e 0x111c13d875882b7) (w 0x18c40e985bf0bee 0xe1c0ce80130342 0x60c0dc815702b2 0x19c12982d5014e)) (q (w 0x1b340e482f9103e 0x56c032838d01fa 0x19406383fb0292 0x13aa0adc14902b6) (w 0x147c288851902ea 0x145408b8523071a 0x1ba0cbc51d103e 0xebc1da803d0796))) (q (q (w 0x6c412d87b5055e 0x11dc230869308d6 0x88c18982dd08f2 0xe34291851f04f6) (w 0x86400b80fd0d9a 0x14540f78197014e 0x56c28e85070a22 0x19c40f81490ca6)) (q (w 0x54426d406f8182 0xe342b8872500ce 0x1be037850d05f2 0x143c0338387060d) (w 0x40c03782d5102a 0x27c157406f80de 0x11dc20d846b017a 0x9ec32d82d908fa)))) (q (q (q (w 0x9ec406854c813f 0x2f6033825304f2 0x744343840b0aad 0x19a439e80e30a9a) (w 0x5940b480f10cda 0x66c0ce82490e8e 0x94c16a80c7017a 0x151c2aa854500ce)) (q (w 0x1e3420140bd875a 0x11a42ab863f025e 0x10c157821f0446 0x14f42a681ef04f6) (w 0x151403380890d56 0xfec33285470aaa 0xc64037850b05f2 0x18a081c0c1075a))) (q (q (w 0xe042ac869f0ec6 0x7bc0ba855709b2 0x1640d080150a9a 0x19c08180c7017a) (w 0x15242a880c10aaa 0x1bc27783fb0cca 0x51409786c2817b 0x156c0a686cf022e)) (q (w 0x2f4081c5470a8a 0x2f603780c105aa 0x3c42a684851009 0x1b3418887b70452) (w 0xb542ad814d0e1e 0x142c060855500ce 0x2bc29e80a70cca 0x15141fd8547017a))))) (q (q (q (q (w 0x7bc04f414980de 0x541dd414d80ce 0x19a40a4814d0a9a 0x2f405380ab015e) (w 0x142c33282f909de 0x3042aa854507f6 0x1882037c06f0a8e 0x264049873d0042)) (q (w 0x151403382530a9a 0x8608183ad0a8e 0x162a049c45b05bd 0x1ed429d40bd870e) (w 0x1d72060c0cd01a2 0x119421181d3038a 0x17bc2e181a1058e 0x15d41c8881f059a))) (q (q (w 0x16c421c87c70156 0x164034806500c2 0x69c161826480d3 0x31c19e8068819b) (w 0x156c05b85750d86 0x1bc2e9858d0386 0x1b0c0cf40698c0a 0x156c2ba812b01ea)) (q (w 0x4f403487df0fc6 0x16342f281bf0386 0x194030843880d3 0x180c0668504816f) (w 0xe4404480290bde 0x5c42e180b7018e 0x16342ad8575103e 0x74006406980d2)))) (q (q (q (w 0xe340ab87d101f2 0x5a403780fd0c0a 0x15d42e98439016e 0x6dc05980af0ab6) (w 0x16342f280790372 0x60a03cc069072e 0x156c2ba8439012a 0x1a42c680af0156)) (q (w 0xe1c2ad406980f2 0x68a034c0690bfa 0x81203cc123003a 0x1bac3e086af01ea) (w 0x1eca05bc1fd037a 0x24c03140d1847e 0xc405f806a80c7 0x78416940938726))) (q (q (w 0x6140fe40bf86ce 0x17520a4c7bd0d5e 0xabc13d84fb0586 0xa8c3ca414d855a) (w 0xbfc174415b8fca 0x6161e1806882eb 0x5ea0cbc6cf0aed 0x704005819703e6)) (q (w 0x113c0b8857682f7 0x1d0c3fb417b82f6 0x7440da85d5029a 0x6540f781570282) (w 0x194c1c385c50112 0x70429f883100c2 0x17c41c985b30ed6 0xe342fc816500d2)))))) (q (q (q (q (q (w 0x5060e1819702f6 0x1f6338807d0d2d 0x16420a6c2970469 0xa14034417b80de) (w 0x6961de80688347 0x1a20dec3ad0525 0xeb414841c7879e 0x5ce0b9806883c3)) (q (w 0x1a20bbc17700d1 0x1bbc03441f18e1e 0x7e6368806883eb 0x1a520fdc6cd00d1) (w 0x8ac03441fd875a 0x8361368068840b 0x150a107c3ad0da9 0x1c4c0344211875a))) (q (q (w 0x8661d68260842f 0x14fa10dc3ad0e01 0xeb405a421d875a 0x8a632a8068816b) (w 0x1a2115c7a500d1 0x1bb4034422d8f96 0x8de30e80688467 0x5f211dc6f900d1)) (q (w 0xeb4140417d875a 0x90e1e080688483 0x1a2123c3ad0e51 0xeb4360416f82de) (w 0x5b60b6806884bb 0x1ff212fc71f00d1 0xeb415a4261875a 0x9b61d684a484c7)))) (q (q (q (w 0x204a138c7b100d1 0x20440344281875a 0x3961d680e4850b 0xa62146c3ad052d) (w 0xa2c0344291875a 0x84e1d682128517 0x1cf2149c3ad1045 0xeb41394297875a)) (q (w 0x1ae035806884e7 0x1a2024c04900d1 0x115c034417982f2 0xa7e3c980688533) (w 0x1152118c3ad0461 0xeb43f942a1875a 0xaae36780688547 0x8d2098c3ad0261))) (q (q (w 0x129c0344235875a 0xade3ca8068856b 0x1a2162c30100d1 0x58c03442d38e72) (w 0x45e08b806882c7 0x1d0203ac07500d1 0xf4403442d7875a 0xb6e1a3806885b3)) (q (w 0x1a2144c28900d1 0x50c03442df8636 0x30e1d680c28287 0x1a209fc3ad027d) (w 0x1ec03440418082 0xb9e3cb806880f7 0x2da03cc3ad00f1 0x24c03440b7875a))))) (q (q (q (q (w 0x92e1d6824a8127 0x1a20a4c3ad0291 0x65c034415b82b6 0x5361d6814c80d3) (w 0x15e20cbc08f0f41 0x1ada174c56900de 0x5bc17287c306fa 0x1d6c35682d705d2)) (q (w 0x2407e802b01ee 0x2cc1c980310016 0x125c1ac402b89c6 0x15c42b4822305ba) (w 0x55c1b5811f00ce 0xdc02a811504a2 0xac435b802d06fa 0x8e4053830d0592))) (q (q (w 0x1ac13c838d0012 0x4d2016c39305ca 0x19c2b885690ec6 0x104c08e81c502b2) (w 0x9dc1be8719001a 0x6bc1a9876104ce 0xc3c0f681f7003e 0xb9401682bb053e)) (q (w 0x1bdc0de806b02de 0xe441c380310016 0x138c059838d0726 0x2e03280970056) (w 0x15bc2bb827f0ae5 0xc7c1e282cf02b2 0x18e40c281a50372 0x15dc31a8572803f)))) (q (q (q (w 0x15bc26d85690626 0xdac00f80670ae2 0x1adc1be805504a2 0xafc184830d0c72) (w 0xaf437f86e103da 0xe441c380310016 0x2cc00483930472 0x2e04b838d09c6)) (q (w 0x6dc0dc85bb016d 0x7ec096801f803a 0xe1c04b84e30016 0x6ca005c02b071a) (w 0x1e8c14e869907e6 0x4b40c081b90482 0xe1c271819d03f6 0x19404b802b0722))) (q (q (w 0x2cc00582e90016 0x1bc2fd400b89c6 0xa643b6402b8b9e 0x2c06f80dd01c2) (w 0x1dd2016c0ab015e 0x2cc1c982970132 0xe4400580ab005a 0xde005882f005b)) (q (w 0x31c0a9833b0171 0xb400580370122 0x15635a8528806f 0x1a2c08284090125) (w 0x874030800b0346 0x4ac0e081c31062 0x412048c02d006e 0x4ac0e081c300c2))))))) (q (q (q (q (q (q (w 0x2c01680371062 0x24e17d84aa8017 0xd0426d884102ba 0x1a43b0856f0ae6) (w 0xc400887a3058a 0x8741c9839105ca 0xe1c0e280910ed6 0x734418865300c2)) (q (w 0xdc09581c10016 0x1944069400b805a 0x88c2a7402d89c6 0xde24c835900ce) (w 0x1a62af806f0a9d 0x1f2048c17b0b01 0x5fc003407d82a6 0x25e054827c800f))) (q (q (w 0xbfc2a782230035 0x155c05f81fd05de 0xb0c0f6872f0712 0x3ec08d855d0546) (w 0x153401c85530356 0x6e27785450706 0x2ac0cf81010cd1 0x1f04170867f0a7a)) (q (w 0x15142a9801b0746 0x153c08381d28037 0x1a7c0a481b5038a 0x157416181a70712) (w 0x13bc17080fb0216 0x6c3ec80890a7a 0x15142a9854d0706 0x1144111852e8037)))) (q (q (q (w 0x29c055864f0c9a 0x6e1c8801a8073 0x4c41af87810d2d 0xe2400d839100d2) (w 0x2b4058852a8037 0x2b617f86388153 0x2cc10081d10eb9 0x1db41d18585015a)) (q (w 0x2b607580ed01ce 0x71402180a7013d 0x18e409d840f05de 0x1bc13d82230bd2) (w 0x7bc27e80ad0b96 0xe343f385310bbe 0x16141198391103e 0xc8c033876d0746))) (q (q (w 0x39c193832903ca 0x19aa04fc0eb01da 0xacc14781e30536 0x27c0f5407780ee) (w 0x2de04f8274815b 0x4205cc09f0d79 0x27c0064011813e 0x2fe04f8218801b)) (q (w 0x9a069c09f0f81 0x27c3ec4027813e 0x37e04f87e281bb 0xb82070c09f1001) (w 0x27c2f340e7813e 0x3b604f87c281d7 0xb6a077c09f01dd 0x27c02940f7813e))))) (q (q (q (q (w 0x6a4013810a80a7 0x99c3d5409f81d2 0x3a60eb81d504aa 0x50c2cf820308e5) (w 0xbbc17f83830b46 0x16742b181db03ae 0x134155857a820b 0x158c08280b105d6)) (q (w 0x5cc34041058712 0x4141c485630af6 0x69c27a41058722 0x164c07482bf07da) (w 0x12ec23985a30726 0x121430684630926 0x75438b83410916 0xe1c2cf81db03ae))) (q (q (w 0x7e41b581ba81d3 0x75c23985a305fe 0x17a083c59d03b6 0xd0c0798435084e) (w 0x76c0ea832d0666 0x96c13580030002 0x1264353846304aa 0xe4c2c98107092a)) (q (w 0x7542ce80e90b42 0x166c1c3859f03ae 0x17e2a4838d020a 0x952074c3870a91) (w 0x10413385a31012 0x75c0ea82cb0e1a 0x1ac074859f03b6 0x1674033805f04a6)))) (q (q (q (w 0x1ec01885488083 0x1062b1805f0082 0x106020838d0a91 0x168c02f806f0b2d) (w 0x41e04c8562820b 0x1fe208ac3910a91 0x76c0ea859b06c6 0x41c08a85950b42)) (q (w 0x104074859f0112 0x47619c81fa820f 0x10c407681cd0091 0x40408e828902da) (w 0x5cc0cd810f020a 0x4762b1810703f6 0x184423182bf0735 0x166c38b83410916))) (q (q (w 0x75c0ea806b023a 0x1042d0805f03b6 0x66c0d081fb01e2 0x94c2b18173020e) (w 0xd92020c0e90b3e 0x72c11b8049003a 0x41402f804100f6 0x7ec0b9819b021e)) (q (w 0x15ec0338563020e 0x10cc21580ce8083 0xed408480f30792 0x1a141998609075e) (w 0xaa423684690c2a 0x207c2ca84f50586 0x76c0ea859b0af6 0x158c0ec80050002)))))) (q (q (q (q (q (w 0x45402085a10a92 0x182408480f2800b 0x40ed81d50666 0x10bc1cc80728003) (w 0xccc00081bb0212 0x118430a869304aa 0x75419a83af0966 0x7740ec81db03ae)) (q (w 0x42431740018082 0x18240dd835b076a 0x185434986850666 0x75c0ea846d08d2) (w 0x764001859903b6 0x31a001c59d0082 0x96c0b280590306 0x122c2598463076a))) (q (q (w 0xfcc19f832d0c2a 0x206c1548089057e 0xe3400083c50006 0x45440f859b0b2a) (w 0x7640ed81d703aa 0x158c1f285490082 0x62c980050af6 0x600083930a91)) (q (w 0x162a001c0f90019 0x4d2002c5590026 0xe342c484dd04d6 0x7bc2a38561000a) (w 0xda2009c0670b0e 0x114c3da80970272 0x91c02e805b0446 0x143c26e858902be)))) (q (q (q (w 0x1a4c16a82a50702 0x1a24234847508da 0x4c000858700ce 0x19c344846d08c2) (w 0x128c3f740138b0e 0x163c197834107da 0x584196404180ce 0x19c3f7849f0c1a)) (q (w 0x12fa024c5870a8e 0xaa41b0821f04f2 0x195c31d81d304aa 0x19c255849f0846) (w 0x107c12a405b8b02 0x8440e2821f03a6 0x19c17f80710826 0xe7c352836b0b22))) (q (q (w 0x161c0f782a500b6 0x14033826b02ba 0x16042b0838d0b12 0x23c0be405b8a8e) (w 0x1fac107815501a2 0xbfc141804b039e 0x151c1c6806704a6 0xcfc029404b8ac2)) (q (w 0xdb436f862501a2 0x161c025859104c6 0x1403384dd04d6 0x15841c6815f0b12) (w 0x10402d81a10a8e 0x161c0f782a509ba 0x1c9c002858100ce 0xb2009c5610026))))) (q (q (q (q (w 0x67402a82970162 0x5409f826d02d6 0x19c12980990f6e 0x151a016c5470ac2) (w 0xa4c338404b82aa 0x19c129838d0096 0x4fc05480c70ca2 0x2f2025c5610a8e)) (q (w 0x183419f849f0fde 0x3c40c9833307f2 0x19c2bf81ef0a8e 0xc3a02ac4dd0ac2) (w 0xcfc11f80b50426 0x140ab80490066 0x6b41718387024a 0xe340af84dd00aa))) (q (q (w 0x23c04a80c50a56 0x7bc2a382530096 0x10f415f80670b0e 0x1584016857f0026) (w 0x14ac09281568093 0x151c2b0808f018a 0x1fdc126825a8097 0x67c0cb816500b2)) (q (w 0x7bc150804b0436 0x15603382230ac2 0x48402182d10875 0x9bc3c880a7007e) (w 0x13cc160805501e2 0x7bc2c180330a1e 0x88c09b827b057e 0x16240af800100ce)))) (q (q (q (w 0x2443a782e3071a 0xafc21e80490b02 0x1584016857f0026 0x31a009c5870a8e) (w 0xe1c14280910152 0x8343d9806101fa 0xb62a385610026 0x6cc0c0818b0455)) (q (w 0x2f2019c0130a8e 0x22404c857f019a 0x161c2a38033033a 0xce2c784f30ac2) (w 0x183415d81ed0ccd 0xafc21e849f0132 0x3c41a080410fde 0x161c033858f0066))) (q (q (w 0x1584393800509ba 0x2a4328852a8067 0x63c11480910516 0xcc1c68145005a) (w 0x15842a380fd0026 0xd841e28538805b 0x64c142824f0b22 0x14135815d005a)) (q (w 0x162426e80670e4e 0x15840098033071a 0x8541f9402d8a8e 0xb8c18783c50096) (w 0x97c05c82ef07fe 0xd8411f864706da 0x57428780910b22 0x19c393800504d6)))))))) (q (q (q (q (q (q (q (w 0xe340a2858909ba 0x25429585470066 0x1584009802d05ce 0x3dc17f82b4807f) (w 0xfc102816d0087 0xe340a287270132 0x151c2b080130066 0x10e1028042807f)) (q (w 0xd84024c0930d49 0x540d480430b22 0xb401f819d0342 0xcc1c68589028a) (w 0x1c9c002815d04d6 0x1584033801309ba 0x4e2a383910a8e 0xb64056835100a5))) (q (q (w 0x56c04880a90d66 0x67404a838d028a 0x4c07a81ab01ca 0x12016c5470ac2) (w 0xcbc2bf843d04ca 0x6740448099070e 0x151c2b0801301ea 0xfe2c380338b1e)) (q (w 0x14020c04109b9 0xfc00a843d0e4e 0x15843d48587005a 0xe440208586805b) (w 0x15840d5843d0a8e 0x158400280150026 0xce3938033007f 0x1b6c03b80d10171)))) (q (q (q (w 0x66438d85270132 0x3d42c38033033a 0xfc2b085470026 0x151c1c8802d0e4e) (w 0x58c0c682708027 0x8ec15580fb024e 0x127405782d302e6 0x21a016c0130e36)) (q (w 0x7840f181e70722 0x1b1a016c71b005a 0x13bc2ae844d034e 0x19243718029099a) (w 0xa342ab82ef0a16 0x1a42af823104ae 0xb40b8849d01ce 0x1534009801b01c6))) (q (q (w 0x39c34b80688053 0xa40cd853d024e 0xe44009801b01c6 0x1e1409380ec8053) (w 0x19a403a80af031a 0x8b40cd87d501f6 0x90c0b9823b041a 0xa6009802d0052)) (q (w 0xa4016c3830009 0x155c0a8802c8053 0x51c28582ef04ba 0x11c13983c709b2) (w 0x39c31080690abe 0x38c09382910202 0x3740ce81f1093a 0x2643db800b0fa6))))) (q (q (q (q (w 0xa600980670052 0x9cc07182ff0f01 0x8c334866d050e 0xb7c14886210042) (w 0x1edc00587d3033a 0x19c12982a50132 0x1922010c0290026 0x1572011c013051a)) (q (w 0x9ac20383f504b2 0x16402384d904ba 0x4c205812f00ce 0x155c1c08005018e) (w 0x8c2a7827b0d0e 0x1554010854d03de 0x59400980af00ce 0xb600480290c6e))) (q (q (w 0x84016802300d1 0x153c09886968047 0xccc245846f07b2 0x6541bb85570626) (w 0x38c08880230112 0x7bc00980090cda 0xa42aa80210a9a 0x4a004c0f100ce)) (q (w 0x201c12e40238c92 0x155c09483790502 0x153c0e6827b0d0e 0x9c0b2802300d2) (w 0x14f4334819b0e8e 0x4c03380f10012 0xa42aa80210a9a 0x153c13c81748013)))) (q (q (q (w 0x155c18987f7076a 0x12ec363855f0702 0xab4234863b0d0a 0x3340d382c3000a) (w 0x224057816509de 0x6743cd81990aba 0x7bc00980090216 0xa42aa80210a9a)) (q (w 0x1b4c175400980ce 0xaac0a2804d0466 0x38c05781f50206 0xb7c10b866900ea) (w 0x9e0148013045a 0x9a016c03b0a9d 0x23c12440098012 0x2601480130012))) (q (q (w 0x22013c01307a6 0x1e2c019c0130c16 0x9c0ca80090026 0xfc05787b2807f) (w 0xfe0098009059a 0x10dc1c380cd0009 0x2bc419871d0fc2 0x22400482cd0052)) (q (w 0x4c0858027012a 0x120c07f4041807e 0x33426a85010fde 0x2062021c0670682) (w 0x1e0c22281b50c76 0x13fc22081a703a6 0x56400980670086 0x24c3f74043838a)))))) (q (q (q (q (q (w 0x13e426f8341034e 0x1c540e280430b7a 0xe1c0a08159000a 0x4ac030838d02ae) (w 0x8ec0cc80410066 0x4c033803f0216 0x22400480210052 0xe2004c027012a)) (q (w 0xe3403d83d90cb2 0x22404a86270c9e 0x2400a806704a6 0x8600980b3015e) (w 0x6401e808b000d 0x1ed415787f7075e 0x1a4c23581b104b6 0xc4c23c847708c2))) (q (q (w 0x114401c827b0446 0x94c32780c909da 0x7bc00980ab015e 0x35a003c00100ce) (w 0x1fdc12d83af007a 0x7bc11183130f6a 0x66000827b00ce 0x742fc874f0005)) (q (w 0x54009802b103a 0x62013c2bf0012 0x11dc23086930362 0x9bc32680cb08f2) (w 0x9ec03381ef0446 0x7fc3be84808033 0x14b417981670412 0x147c013808b0cb6)))) (q (q (q (w 0x642ee853b0a02 0x5c0f780a7002a 0x2cc195838d000e 0x2403382530026) (w 0x9c01784e68053 0x88c11285010a3e 0x30416e80c30442 0x106434984750d0a)) (q (w 0xf64238846d08d2 0x540d0827b0052 0x2cc1c68007014e 0x400480670026) (w 0xd41b88244804f 0x36c0288227047a 0x3cc21983e1082a 0x20c04280810416))) (q (q (w 0x28c199832d021a 0x118430a8693014a 0x11c4236846b0832 0x19c0f7832b1032) (w 0x122014c0010626 0x175c0ac826b0392 0xe1c03c8157000a 0x60c00684e10372)) (q (w 0xb0c2ea80f9013e 0x3f403281a100ce 0x2cc00484fb0a2e 0xe1c002400d8026) (w 0x34c0cf402b82ba 0xe1c12540338026 0x175c00e803301f2 0xac0e981c50392))))) (q (q (q (q (w 0x3f400481a109c2 0xf41ad402b8026 0x10cc1f0822704b6 0xccc196810901e6) (w 0x111432b860d0922 0x34014808b0056 0x145c27d85cf0626 0x5c01385330b92)) (q (w 0x240d0838d000e 0x19c0f780130166 0x60a003c0010042 0x4c010800702e6) (w 0x141618776800f 0x1ee43ee82690aba 0x3c4087814502f2 0xcac00a81fb00f6))) (q (q (w 0x24277806703de 0xa006c01300d2 0x82405f8003813e 0x1364017808b02ce) (w 0x11c4397801d0832 0x1a2417b82f3044a 0x684009865b0a5a 0x14942a8806703de)) (q (w 0x400484ef002e 0x74001855c802f 0xe27780130586 0xc29680170959) (w 0x1a42a7850b001a 0x19c003853d0cd2 0x2ac05980af014e 0x7400d40078026)))) (q (q (q (w 0x2400a855500d2 0x3600380130166 0x5e04a8391009d 0x2ac0578391086d) (w 0x1c00680170026 0x60c0808554801b 0x1ec06c862703f6 0x54003800d02e6)) (q (w 0x2ac05980af0012 0x7c0c140078026 0xe340fd85c7070e 0x1c742db80fd00de) (w 0x2ac003854d0c56 0x5400980af0166 0x360f980078012 0xae200bc007018d))) (q (q (w 0x4c00b808f0322 0x542a6800d000e 0x1c4431540178012 0x3400b80610e3a) (w 0x2400a80130a9a 0xf9c00381c2803b 0x34009801700c2 0x7e00480150a9a)) (q (w 0x5c00f814f0039 0x5e00480150a9a 0x4ac00682e701a9 0x88c1a7401d8026) (w 0xd04031401f80ce 0x4a010c06702ba 0x9e00380090cfe 0x10dc0d580cd089d))))))) (q (q (q (q (q (q (w 0x14044808f0fc2 0x9c06f8387018e 0x4ac00e81530036 0x54009800d0246) (w 0x7600b80070012 0x3ac1b583c7006d 0x2dc23784d70756 0xe540f782ad0e5e)) (q (w 0x19c1298555040e 0x254044867f002a 0x64429e83770aae 0xb0c0098007018e) (w 0x9e00b800909de 0xa6211869f03a5 0x153c18887b50936 0x540d0806700f6))) (q (q (w 0x7141bb85570012 0xae0038013037e 0xe0c01583bf05d5 0x4642ae80270036) (w 0x440d581130236 0x14f40c88127009a 0x5400980c70cfe 0x74004811f000e)) (q (w 0x1425d86908023 0x94c13083810c76 0x5c00481a100ce 0x8426c40278aaa) (w 0x841c080048043 0xe8c0d5855d000b 0x7bc00980090252 0x8603380170aaa)))) (q (q (q (w 0x7c33a814d0a9d 0x155c0998313027a 0x47c004801504a6 0x11429e811700b2) (w 0x1c009801d0022 0x84033801703de 0x7400880590aaa 0x18a41f782a2803f)) (q (w 0x53406a8069004a 0x6c38886bf0252 0x2400a806704a6 0x44022853d022e) (w 0x460038013003a 0x4c008867f003d 0x12008c0070012 0xb0c013864900b2))) (q (q (w 0xaac1d181ab0aba 0x5c2aa81ef09de 0x70c0c8867f00ce 0x2400980070022) (w 0x96c0148464800b 0x974063821f00b2 0x71400281470702 0x6840e181c10322)) (q (w 0x4c00882ab0012 0x5c2aa81ef000e 0xc01d400580ce 0x1a42a780e1098a) (w 0x4c0338253029a 0x5c0038009002a 0xaac07180c70aae 0xb2001c0070026))))) (q (q (q (q (w 0x4c0338253029a 0x5c0038009002a 0x157416180c70aae 0x5a400183a30356) (w 0xaac00b8711033e 0x13bc00980070022 0xe00285550012 0x532002c1c30025)) (q (w 0x31c32e80690712 0x5c40c880030036 0x540338253000a 0x2400380110556) (w 0x194c1f340038026 0x4400481c30322 0xc00680070026 0x63c006814a8007))) (q (q (w 0x4c00480030326 0x8bc0df400d800e 0x63c08780070026 0x4600680090006) (w 0x1a4373813d01dd 0x63c00680050022 0x4c00480070006 0xbb4044809a8007)) (q (w 0x95402c821f0046 0x127c32b863b058e 0xe1c2b9826b0312 0x159c1c8856f03de) (w 0xc00985450016 0x1f4316400580ce 0x19c12986530c92 0x1514009838d0166)))) (q (q (q (w 0xbfc0fc40078006 0x27406682350aee 0x13c40038089001e 0x141b5836d0af2) (w 0x15cc1c8856f09b6 0x2cc1c683870ae2 0x2c2b3806704a6 0x1600180130a8a)) (q (w 0x1854349807f04a9 0x15c1ec846d08c2 0x15c411183870ae6 0x15bc0f78569071a) (w 0x2c2b380050722 0x19c00180130a8a 0x2c03b82b6800f 0xba41c88031070e))) (q (q (w 0xc2a28013000a 0x3606684f08013 0x15bc00380090aee 0x159c1c385730722) (w 0x4c00185450016 0x15dc0068572800f 0x4c2a2800b0ace 0x15bc1c380098006)) (q (w 0x15141c880030a8a 0xc1dc400d8006 0x5dc3b881e8801f 0x51411582b7056a) (w 0x71c007838d070e 0xba42a2800b001a 0x360098003000a 0x95411e81df0971)))))) (q (q (q (q (w 0xa542308685079a 0xf6401d846d08d2 0x15bc02b818703de 0x15c42b983910446) (w 0x15ac033838d070e 0x9ec00382e907f6 0x15140058567001a 0xc00285690026)) (q (w 0x15ba000c3e50002 0x41c380090722 0x1d7a000c0030a8a 0x4c00185450016) (w 0xdcc2518840800f 0xe442b783410ec2 0x19c12983870ae6 0x1c00185770a8a))) (q (q (w 0xec10282b4800f 0x15c401883910ade 0x159c033838d070e 0xba42b485450016) (w 0x2240098003000a 0x1b2004c0070002 0x1d4405d8465082e 0x9ac0ae801907ba)) (q (w 0x143426d808d0142 0xa9c2b4806709e2 0xe342b880010ace 0x7a415a856f0ae6) (w 0x2415f83870722 0x1c00282e90062 0x4c00185450016 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h76 h79 h80 h95 h97 h111 h112 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872345 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1794 u97 97),(R (R Z3200 u61 61) u64 64),Z4164⟩,⟨Z460,Z2093,Z3763,Z460⟩,⟨Z963,Z2363,(R Z3935 u76 76),Z963⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2834 119) 127),(R Z4055 u29 29),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1854,Z3335,(R u65 Z125 65)⟩,⟨Z574,(R u98 Z2158 98),Z3827,Z574⟩,⟨(R (R Z1044 u23 23) u29 29),(R u34 (R u18 Z2561 18) 34),(R Z3957 u78 78),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1394,(R (R Z2884 u55 55) u64 64),Z4099,Z1394⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1916 34),Z3559,(R u65 Z225 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2232,Z3863,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1113 82),Z2652,Z4012,(R u82 Z1113 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4120,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z340 79),(R u119 Z1996 119),Z3684,(R u79 Z340 79)⟩,⟨(R u82 Z903 82),Z2309,(R Z3908 u72 72),(R u82 Z903 82)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u119 Z2730 119),(R (R Z4034 u27 27) u29 29),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u98 Z1735 98),Z3016,Z4146,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1799,Z3222,(R u65 Z24 65)⟩,⟨Z512,Z2106,Z3789,Z512⟩,⟨(R u18 Z974 18),(R u112 (R u80 Z2474 80) 112),(R Z3942 u78 78),(R u18 Z974 18)⟩,⟨(R u82 Z1328 82),(R u127 (R u119 Z2843 119) 127),(R Z4060 u29 29),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1886,Z3399,(R u65 Z129 65)⟩,⟨Z625,(R (R Z2191 u47 47) u59 59),Z3831,Z625⟩,⟨Z1058,(R u98 (R u82 Z2587 82) 98),(R Z3984 u27 27),Z1058⟩,⟨Z1424,Z2904,Z4107,Z1424⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1936 98),Z3616,(R u65 Z237 65)⟩,⟨Z830,(R u112 Z2254 112),Z3874,Z830⟩,⟨Z1126,Z2681,(R Z4020 u23 23),Z1126⟩,⟨(R u32 Z1516 32),Z2969,Z4125,(R u32 Z1516 32)⟩⟩,⟨⟨(R u79 Z346 79),Z2017,Z3718,(R u79 Z346 79)⟩,⟨(R u82 Z910 82),(R (R Z2325 u111 111) u125 125),(R Z3915 u72 72),(R u82 Z910 82)⟩,⟨Z1262,(R Z2751 u125 125),(R Z4040 u27 27),Z1262⟩,⟨(R u98 Z1742 98),(R (R Z3093 u59 59) u64 64),Z4152,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),(R u65 Z29 65)⟩,⟨(R u79 Z551 79),(R Z2114 u97 97),Z3801,(R u79 Z551 79)⟩,⟨(R u82 Z1000 82),Z2488,(R Z3947 u78 78),(R u82 Z1000 82)⟩,⟨Z1370,(R u127 (R u119 Z2850 119) 127),(R Z4064 u29 29),Z1370⟩⟩,⟨⟨Z159,Z1898,Z3489,Z159⟩,⟨(R u79 Z659 79),Z2198,Z3837,(R u79 Z659 79)⟩,⟨Z1071,(R (R Z2619 u55 55) u59 59),Z3996,Z1071⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z2934 u59 59) u61 61),Z4111,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨Z255,Z1955,Z3632,Z255⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2266 112),Z3879,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1168 119),Z2693,(R Z4026 u23 23),(R u119 Z1168 119)⟩,⟨(R (R Z1552 u78 78) u96 96),Z2994,Z4129,(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u112 Z2045 112),Z3724,(R u1 Z423 1)⟩,⟨Z917,Z2335,(R (R Z3923 u27 27) u76 76),Z917⟩,⟨Z1273,Z2763,(R Z4045 u27 27),Z1273⟩,⟨Z1777,Z3113,Z4156,Z1777⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1839 98),Z3323,(R u1 Z99 1)⟩,⟨(R u79 Z557 79),(R u98 Z2148 98),Z3808,(R u79 Z557 79)⟩,⟨(R u82 Z1010 82),(R Z2538 u97 97),(R Z3953 u78 78),(R u82 Z1010 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2871,Z4087,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z194,(R Z1904 u97 97),Z3517,Z194⟩,⟨(R Z669 u78 78),(R (R Z2219 u111 111) u123 123),Z3847,(R Z669 u78 78)⟩,⟨(R u18 Z1083 18),(R u119 Z2633 119),Z4006,(R u18 Z1083 18)⟩,⟨Z1490,Z2948,Z4116,Z1490⟩⟩,⟨⟨Z300,(R (R Z1983 u47 47) u55 55),Z3674,Z300⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2299 u47 47) u61 61),(R (R Z3900 u23 23) u72 72),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,(R (R Z2724 u55 55) u61 61),(R Z4030 u23 23),Z1182⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3003,Z4141,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z449 65),Z2064,Z3738,(R u65 Z449 65)⟩,⟨Z951,Z2339,(R Z3929 u76 76),Z951⟩,⟨Z1282,Z2788,(R Z4049 u27 27),Z1282⟩,⟨Z1782,(R (R Z3122 u123 123) u128 128),Z4160,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1795 u97 97),(R (R Z3201 u61 61) u64 64),Z4165⟩,⟨Z471,Z2096,Z3784,Z471⟩,⟨Z966,(R u112 Z2367 112),(R Z3936 u76 76),Z966⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2837 119) 127),(R Z4057 u29 29),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1866,Z3339,(R u65 Z126 65)⟩,⟨(R Z588 u16 16),(R u98 Z2160 98),Z3828,(R Z588 u16 16)⟩,⟨Z1051,(R u98 (R u82 Z2577 82) 98),(R Z3958 u78 78),Z1051⟩,⟨(R u32 Z1406 32),(R u119 Z2888 119),Z4101,(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1917 34),Z3613,(R u65 Z231 65)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2233,Z3866,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1115 82),Z2654,Z4014,(R u82 Z1115 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4121,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z341 79),(R u119 Z2003 119),Z3686,(R u79 Z341 79)⟩,⟨(R u82 Z906 82),Z2311,(R Z3911 u72 72),(R u82 Z906 82)⟩,⟨(R (R Z1233 u72 72) u96 96),(R u119 Z2738 119),(R Z4036 u27 27),(R (R Z1233 u72 72) u96 96)⟩,⟨(R u98 Z1736 98),Z3017,Z4147,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u34 Z1815 34),Z3223,(R u65 Z25 65)⟩,⟨Z516,Z2109,Z3791,Z516⟩,⟨(R u18 Z983 18),(R u112 (R u80 Z2476 80) 112),(R (R Z3943 u23 23) u78 78),(R u18 Z983 18)⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2846 119) 127),(R Z4061 u29 29),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1887,Z3439,(R u65 Z130 65)⟩,⟨(R u79 Z656 79),(R (R Z2193 u47 47) u59 59),Z3832,(R u79 Z656 79)⟩,⟨Z1063,Z2594,(R Z3986 u29 29),Z1063⟩,⟨Z1429,(R Z2911 u128 128),Z4108,Z1429⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1937 98),Z3618,(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2255 112),Z3875,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u119 Z1162 119),Z2682,(R Z4022 u23 23),(R u119 Z1162 119)⟩,⟨Z1533,Z2972,Z4126,Z1533⟩⟩,⟨⟨(R Z349 u72 72),Z2021,Z3719,(R Z349 u72 72)⟩,⟨(R u82 Z912 82),(R (R Z2326 u111 111) u125 125),(R (R Z3918 u76 76) u78 78),(R u82 Z912 82)⟩,⟨Z1264,Z2753,(R Z4042 u27 27),Z1264⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3094 u59 59) u64 64),Z4153,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),(R u65 Z31 65)⟩,⟨Z554,(R Z2115 u97 97),Z3803,Z554⟩,⟨(R u82 Z1007 82),Z2499,(R Z3949 u78 78),(R u82 Z1007 82)⟩,⟨Z1375,(R u127 (R u119 Z2852 119) 127),Z4079,Z1375⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z1900 u97 97),Z3500,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u79 Z660 79),Z2200,Z3839,(R u79 Z660 79)⟩,⟨Z1072,(R (R Z2620 u55 55) u59 59),Z3997,Z1072⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z2935 u59 59) u61 61),Z4112,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z261,Z1958,Z3633,Z261⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2273 u76 76),Z3881,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1171 119),Z2694,(R Z4027 u23 23),(R u119 Z1171 119)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2995,Z4130,(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),(R u112 Z2051 112),Z3733,(R u65 Z443 65)⟩,⟨(R (R Z938 u23 23) u27 27),Z2336,(R (R Z3924 u29 29) u76 76),(R (R Z938 u23 23) u27 27)⟩,⟨Z1274,Z2781,(R Z4046 u27 27),Z1274⟩,⟨Z1779,(R (R Z3118 u123 123) u128 128),Z4157,Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1840 98),Z3325,(R u1 Z100 1)⟩,⟨Z558,(R u98 Z2151 98),Z3809,Z558⟩,⟨(R u82 Z1011 82),(R Z2539 u97 97),(R Z3954 u78 78),(R u82 Z1011 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),Z4091,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1906 34),Z3524,(R u1 Z205 1)⟩,⟨Z680,(R (R Z2221 u111 111) u123 123),Z3858,Z680⟩,⟨(R u82 Z1103 82),(R u119 Z2639 119),Z4007,(R u82 Z1103 82)⟩,⟨(R Z1494 u95 95),Z2958,Z4117,(R Z1494 u95 95)⟩⟩,⟨⟨Z304,(R (R Z1984 u47 47) u55 55),Z3680,Z304⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2300 u47 47) u61 61),(R (R Z3901 u27 27) u72 72),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1199 32),(R (R Z2726 u55 55) u61 61),(R Z4031 u23 23),(R u32 Z1199 32)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3004,Z4142,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2076,Z3739,(R u65 Z450 65)⟩,⟨Z952,(R u112 Z2356 112),(R Z3930 u76 76),Z952⟩,⟨Z1285,Z2794,(R Z4051 u29 29),Z1285⟩,⟨Z1790,Z3177,Z4161,Z1790⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1796 u97 97),Z3220,Z4166⟩,⟨Z472,Z2102,Z3786,Z472⟩,⟨Z967,(R u112 Z2369 112),(R Z3937 u76 76),Z967⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2840 119) 127),(R Z4058 u29 29),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1867,Z3341,(R u65 Z127 65)⟩,⟨(R Z590 u16 16),Z2170,Z3829,(R Z590 u16 16)⟩,⟨Z1052,(R u98 (R u82 Z2583 82) 98),(R Z3981 u23 23),Z1052⟩,⟨(R u32 Z1411 32),(R u119 Z2891 119),Z4103,(R u32 Z1411 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1929,Z3614,(R u65 Z232 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u112 Z2250 112),Z3868,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1119 82),Z2673,(R (R Z4017 u23 23) u27 27),(R u82 Z1119 82)⟩,⟨Z1500,Z2965,Z4122,Z1500⟩⟩,⟨⟨(R u79 Z343 79),(R Z2006 u111 111),Z3688,(R u79 Z343 79)⟩,⟨(R u82 Z907 82),(R (R Z2323 u111 111) u125 125),(R Z3912 u72 72),(R u82 Z907 82)⟩,⟨Z1235,(R u119 Z2739 119),(R Z4038 u27 27),Z1235⟩,⟨(R u98 Z1737 98),Z3071,Z4148,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1826 98),(R (R Z3224 u125 125) u128 128),(R u65 Z26 65)⟩,⟨Z521,(R Z2111 u97 97),Z3799,Z521⟩,⟨(R u18 Z986 18),(R u112 (R u80 Z2479 80) 112),(R (R Z3944 u27 27) u78 78),(R u18 Z986 18)⟩,⟨(R u82 Z1332 82),(R u127 (R u119 Z2847 119) 127),(R Z4062 u29 29),(R u82 Z1332 82)⟩⟩,⟨⟨Z139,Z1892,Z3458,Z139⟩,⟨(R u79 Z657 79),(R (R Z2195 u47 47) u59 59),Z3833,(R u79 Z657 79)⟩,⟨Z1064,(R (R Z2615 u55 55) u59 59),Z3991,Z1064⟩,⟨(R (R Z1441 u76 76) u96 96),Z2912,Z4109,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1943 98),Z3619,(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2257,Z3876,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u119 Z1165 119),Z2690,(R Z4023 u23 23),(R u119 Z1165 119)⟩,⟨Z1535,Z2991,Z4127,Z1535⟩⟩,⟨⟨(R Z379 u16 16),(R u112 Z2039 112),Z3721,(R Z379 u16 16)⟩,⟨(R u82 Z914 82),(R (R Z2328 u111 111) u125 125),(R Z3921 u76 76),(R u82 Z914 82)⟩,⟨Z1265,Z2755,(R Z4043 u27 27),Z1265⟩,⟨Z1746,(R (R Z3096 u59 59) u64 64),Z4154,Z1746⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1837 98),Z3317,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z555 79),(R u34 Z2128 34),Z3805,(R u79 Z555 79)⟩,⟨(R u82 Z1008 82),Z2525,(R Z3950 u78 78),(R u82 Z1008 82)⟩,⟨Z1381,(R u119 Z2855 119),Z4081,Z1381⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z1901 u97 97),Z3505,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z663,Z2205,Z3840,Z663⟩,⟨Z1074,(R u119 Z2626 119),Z3998,Z1074⟩,⟨Z1478,(R (R Z2938 u59 59) u61 61),Z4113,Z1478⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R Z1979 u47 47) u55 55),Z3637,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2276,(R (R Z3895 u72 72) u76 76),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u119 Z1174 119),Z2696,(R Z4028 u23 23),(R u119 Z1174 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2997,Z4131,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z446 65),(R u112 Z2054 112),Z3735,(R u65 Z446 65)⟩,⟨Z948,Z2337,(R Z3926 u76 76),Z948⟩,⟨Z1277,Z2782,(R Z4047 u27 27),Z1277⟩,⟨Z1780,(R (R Z3119 u123 123) u128 128),Z4158,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1850,Z3331,(R u65 Z117 65)⟩,⟨(R Z562 u76 76),(R u98 Z2154 98),Z3823,(R Z562 u76 76)⟩,⟨Z1021,(R u34 (R u18 Z2551 18) 34),(R Z3955 u78 78),Z1021⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2881 u55 55) u64 64),Z4093,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1910 34),Z3553,(R u1 Z206 1)⟩,⟨(R Z694 u16 16),(R (R Z2222 u111 111) u123 123),Z3860,(R Z694 u16 16)⟩,⟨(R u82 Z1107 82),(R Z2644 u123 123),Z4008,(R u82 Z1107 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4118,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z307,(R u119 Z1987 119),Z3682,Z307⟩,⟨(R u82 Z901 82),(R (R Z2302 u47 47) u61 61),(R (R Z3902 u29 29) u72 72),(R u82 Z901 82)⟩,⟨(R u32 Z1202 32),(R u119 Z2727 119),(R Z4032 u23 23),(R u32 Z1202 32)⟩,⟨(R u34 Z1714 34),Z3013,Z4143,(R u34 Z1714 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2083,Z3741,(R u65 Z452 65)⟩,⟨Z960,(R u112 Z2357 112),(R Z3933 u76 76),Z960⟩,⟨Z1286,Z2799,(R Z4053 u29 29),Z1286⟩,⟨Z1792,(R (R Z3198 u61 61) u64 64),Z4162,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1798 u97 97),Z3221,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z2103,Z3787,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z970,(R Z2380 u78 78),(R Z3941 u78 78),Z970⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2841 119) 127),(R Z4059 u29 29),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1868,Z3388,(R u65 Z128 65)⟩,⟨Z618,Z2174,Z3830,Z618⟩,⟨Z1057,(R u98 (R u82 Z2586 82) 98),(R Z3982 u23 23),Z1057⟩,⟨(R u32 Z1413 32),Z2897,Z4104,(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1932 98),Z3615,(R u65 Z233 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2252,Z3873,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2678,(R (R Z4018 u23 23) u29 29),(R u82 Z1120 82)⟩,⟨(R u32 Z1512 32),Z2966,Z4123,(R u32 Z1512 32)⟩⟩,⟨⟨(R u79 Z344 79),Z2011,Z3716,(R u79 Z344 79)⟩,⟨(R u82 Z909 82),(R Z2324 u111 111),(R Z3913 u72 72),(R u82 Z909 82)⟩,⟨(R (R Z1256 u27 27) u29 29),(R u119 Z2742 119),(R Z4039 u27 27),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),Z4150,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128),(R u65 Z28 65)⟩,⟨(R u79 Z550 79),(R Z2112 u97 97),Z3800,(R u79 Z550 79)⟩,⟨(R u82 Z998 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R Z3945 u29 29) u78 78),(R u82 Z998 82)⟩,⟨Z1369,(R u127 (R u119 Z2849 119) 127),(R Z4063 u29 29),Z1369⟩⟩,⟨⟨Z146,Z1893,Z3488,Z146⟩,⟨(R u79 Z658 79),(R (R Z2196 u47 47) u59 59),Z3835,(R u79 Z658 79)⟩,⟨Z1069,(R (R Z2616 u55 55) u59 59),Z3994,Z1069⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z2933 u59 59) u61 61),Z4110,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨Z249,(R u98 Z1948 98),Z3620,Z249⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 Z2261 112),Z3877,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1167,Z2691,(R Z4024 u23 23),Z1167⟩,⟨(R (R Z1547 u78 78) u96 96),Z2992,Z4128,(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u112 Z2042 112),Z3722,(R u1 Z420 1)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2329,(R (R Z3922 u23 23) u76 76),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1268,Z2757,(R Z4044 u27 27),Z1268⟩,⟨Z1763,Z3112,Z4155,Z1763⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1838 98),Z3319,Z88⟩,⟨(R u79 Z556 79),(R u98 Z2145 98),Z3806,(R u79 Z556 79)⟩,⟨(R u82 Z1009 82),(R Z2537 u97 97),(R Z3951 u78 78),(R u82 Z1009 82)⟩,⟨(R Z1388 u95 95),Z2859,Z4083,(R Z1388 u95 95)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z1903 u97 97),Z3506,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z664,(R (R Z2217 u111 111) u123 123),Z3841,Z664⟩,⟨Z1076,(R u119 Z2632 119),Z4005,Z1076⟩,⟨Z1479,Z2946,Z4114,Z1479⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z1982 u47 47) u55 55),Z3639,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2297 u47 47) u61 61),(R Z3899 u72 72),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2721 u55 55) u61 61),(R Z4029 u23 23),(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2998,Z4132,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2060 u72 72),Z3737,(R u65 Z447 65)⟩,⟨Z949,Z2338,(R Z3928 u76 76),Z949⟩,⟨Z1280,Z2787,(R Z4048 u27 27),Z1280⟩,⟨Z1781,(R (R Z3120 u123 123) u128 128),Z4159,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1852,Z3333,(R u65 Z118 65)⟩,⟨Z569,(R u98 Z2157 98),Z3826,Z569⟩,⟨Z1023,(R u34 (R u18 Z2557 18) 34),(R Z3956 u78 78),Z1023⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2883 u55 55) u64 64),Z4095,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1911 34),Z3555,(R u1 Z211 1)⟩,⟨(R Z695 u16 16),Z2223,Z3861,(R Z695 u16 16)⟩,⟨(R u82 Z1109 82),Z2647,Z4010,(R u82 Z1109 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4119,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u119 Z1990 119),Z3683,(R (R Z321 u15 15) u23 23)⟩,⟨(R u82 Z902 82),Z2307,(R Z3907 u72 72),(R u82 Z902 82)⟩,⟨Z1212,(R u119 Z2729 119),(R Z4033 u23 23),Z1212⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3015,Z4144,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z455,Z2091,Z3756,Z455⟩,⟨Z961,(R u112 Z2358 112),(R Z3934 u76 76),Z961⟩,⟨(R u18 Z1297 18),Z2802,(R Z4054 u29 29),(R u18 Z1297 18)⟩,⟨(R Z1793 u97 97),(R (R Z3199 u61 61) u64 64),Z4163,(R Z1793 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
