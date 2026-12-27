import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115288719513) (lf 130307900334283) (lf 141838208024582)) (node (lf 10134659219) (lf 1035945575865442438) (lf 7986896951) (lf 10134659219)) (node (lf 86322065875085) (lf 8265082710607389065360) (lf 3244381) (lf 86322065875085)) (node (lf 3288703019) (lf 9150593986187843240136) (lf 113262583201856) (lf 3288703019))) (node (node (lf 13490004103) (lf 103916399648923) (lf 7584211023) (lf 13490004103)) (node (lf 1237015) (lf 113263389532298) (lf 136904768684216) (lf 1237015)) (node (lf 123705863938201) (lf 6241853525) (lf 117657408552976) (lf 123705863938201)) (node (lf 35737416622097) (lf 15034138830) (lf 123159664394326) (lf 35737416622097))) (node (node (lf 86321394720907) (lf 12953559227) (lf 132506789224625) (lf 86321394720907)) (node (lf 819738705199775878) (lf 495439944778072078) (lf 974959) (lf 819738705199775878)) (node (lf 1324114368627269638) (lf 14564384979) (lf 128653061865496) (lf 1324114368627269638)) (node (lf 63225878470707) (lf 133606435250403) (lf 128658296356966) (lf 63225878470707))) (node (node (lf 113809185431687) (lf 1679561) (lf 134156727894194) (lf 113809185431687)) (node (lf 7969822190145161560200) (lf 53331750363153) (lf 3227941) (lf 7969822190145161560200)) (node (lf 1450121) (lf 66526963769369) (lf 105565330604086) (lf 1450121)) (node (lf 531454995955236886) (lf 127008761233574) (lf 531454995955236886) (lf 531454995955236886)))) (node (node (node (lf 9799024774) (lf 136901614297241) (lf 129758144512170) (lf 9799024774)) (node (lf 10403111059) (lf 14564270279) (lf 2039929) (lf 10403111059)) (node (lf 121508719730837) (lf 8855446076609772716176) (lf 3342709) (lf 121508719730837)) (node (lf 495422350444249102) (lf 53332555767837) (lf 131954281152576) (lf 495422350444249102))) (node (node (lf 13490135177) (lf 103366643826858) (lf 7449960495) (lf 13490135177)) (node (lf 3691175955) (lf 6241787981) (lf 1702428286762434618) (lf 3691175955)) (node (lf 106113677861009) (lf 14295916693) (lf 128652524994576) (lf 106113677861009)) (node (lf 12953460911) (lf 70375254491216) (lf 133055269191766) (lf 12953460911))) (node (node (lf 112159850864778) (lf 1581121) (lf 132506722107568) (lf 112159850864778)) (node (lf 963870385950048390) (lf 114912858267791) (lf 8658034753) (lf 963870385950048390)) (node (lf 12282290311) (lf 119311441649815) (lf 102265050841116) (lf 12282290311)) (node (lf 133602945163411) (lf 1892455) (lf 131957099724906) (lf 133602945163411))) (node (node (lf 927820697673220230) (lf 1630279) (lf 1675405039931916340) (lf 927820697673220230)) (node (lf 3959660571) (lf 132505178595529) (lf 3211559) (lf 3959660571)) (node (lf 1908873) (lf 123709622509769) (lf 123157516910646) (lf 1908873)) (node (lf 101167352135846) (lf 132506789404873) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 11208351879) (lf 1116998273120780440) (lf 1941613) (lf 11208351879)) (node (lf 14161240211) (lf 15638077641) (lf 4722911483302723125304) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 1522279351851835410) (lf 3244411) (lf 8117414155484147122316)) (node (lf 96218744414351) (lf 15101305037) (lf 1687630) (lf 96218744414351))) (node (node (lf 10403029131) (lf 1548349) (lf 1974385) (lf 10403029131)) (node (lf 5838921751) (lf 14832771277) (lf 15906611389) (lf 5838921751)) (node (lf 864779649611399312) (lf 16443482325) (lf 100065759117336) (lf 864779649611399312)) (node (lf 132504104607919) (lf 15101304993) (lf 1917034) (lf 132504104607919))) (node (node (lf 5301739535) (lf 70373106745392) (lf 67627683438643) (lf 5301739535)) (node (lf 119307280507017) (lf 936862535504150670) (lf 3162371) (lf 119307280507017)) (node (lf 127005875364007) (lf 14430036119) (lf 128653330300956) (lf 127005875364007)) (node (lf 133053390676114) (lf 4353927053985891008550) (lf 136355548954736) (lf 133053390676114))) (node (node (lf 88520417992841) (lf 113812943986823) (lf 16712114389) (lf 88520417992841)) (node (lf 102265051635858) (lf 132506252353741) (lf 3277117) (lf 102265051635858)) (node (lf 10994736874783114616842) (lf 136903762043033) (lf 136351656640566) (lf 10994736874783114616842)) (node (lf 1515577) (lf 15638257865) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13356032135) (lf 67623924883483) (lf 16175177933) (lf 13356032135)) (node (lf 117108525703317) (lf 1663051) (lf 136904835801273) (lf 117108525703317)) (node (lf 180238) (lf 133055269986450) (lf 100065222246416) (lf 180238)) (node (lf 96768768655502) (lf 1008927826794610844) (lf 131955220676686) (lf 96768768655502))) (node (node (lf 13624270987) (lf 35738221977629) (lf 4722875450107926020144) (lf 13624270987)) (node (lf 118207768879239) (lf 14832738445) (lf 15839494332) (lf 118207768879239)) (node (lf 1008911880453030032) (lf 1761367) (lf 117657945423896) (lf 1008911880453030032)) (node (lf 16174686353) (lf 1013430876934635680) (lf 126458870415456) (lf 16174686353))) (node (node (lf 5301985295) (lf 106115490054304) (lf 134706483716275) (lf 5301985295)) (node (lf 7969714099905612644488) (lf 62128917192783) (lf 3326211) (lf 7969714099905612644488)) (node (lf 1515687) (lf 53332287348761) (lf 1425454) (lf 1515687)) (node (lf 65424633159703) (lf 127558852821190) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 7674638247921714299016) (lf 127008023044231) (lf 8121147479) (lf 7674638247921714299016)) (node (lf 51131384569883) (lf 123709085524113) (lf 3260741) (lf 51131384569883)) (node (lf 129205167022219) (lf 136904298930377) (lf 1523770) (lf 129205167022219)) (node (lf 66524279136281) (lf 16712016073) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 130307900334251) (lf 1138823)) (node (lf 10403094675) (lf 5436416071) (lf 7986798679) (lf 10403094675)) (node (lf 103914386186381) (lf 8855378520966094717072) (lf 3318163) (lf 103914386186381)) (node (lf 1433647) (lf 8265118743802991411352) (lf 1572928) (lf 1433647))) (node (node (lf 10268844169) (lf 103916399583387) (lf 7584210991) (lf 10268844169)) (node (lf 3691192343) (lf 128656552321162) (lf 8255332459) (lf 3691192343)) (node (lf 106113677893777) (lf 14564368595) (lf 1179664) (lf 106113677893777)) (node (lf 62126769446959) (lf 1843297) (lf 126458199326806) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 12685107357) (lf 132506990739664) (lf 112710479093899)) (node (lf 963853893275631750) (lf 495439944778039310) (lf 70376932425838) (lf 963853893275631750)) (node (lf 12282355879) (lf 119311441748119) (lf 131951596797976) (lf 12282355879)) (node (lf 11289920815357093109778) (lf 15705358563) (lf 131956831289446) (lf 11289920815357093109778))) (node (node (lf 113811198713999) (lf 1745097) (lf 134156727763122) (lf 113811198713999)) (node (lf 1269787) (lf 62128917192721) (lf 3260709) (lf 1269787)) (node (lf 1908913) (lf 103972048106303450790821912) (lf 113261912113206) (lf 1908913)) (node (lf 101717107957911) (lf 1908841) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 10134560903) (lf 12953526425) (lf 129758144315562) (lf 10134560903)) (node (lf 12013723795) (lf 15638012103) (lf 4722911483303528562776) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 1728595) (lf 3252619) (lf 8117288054694580748428)) (node (lf 495421800352890894) (lf 53332555702301) (lf 133053792796736) (lf 495421800352890894))) (node (node (lf 900803498022609030) (lf 103366643826842) (lf 7449927759) (lf 900803498022609030)) (node (lf 5838659603) (lf 14027432139) (lf 16443613405) (lf 5838659603)) (node (lf 123705863905425) (lf 14832836821) (lf 131951059927056) (lf 123705863905425)) (node (lf 11879702673) (lf 70375254458448) (lf 136353804124246) (lf 11879702673))) (node (node (lf 112160656171146) (lf 35738222010417) (lf 1085497268139327664) (lf 112160656171146)) (node (lf 1253401) (lf 14027448463) (lf 8657969249) (lf 1253401)) (node (lf 15503646887) (lf 14430134471) (lf 1277980) (lf 15503646887)) (node (lf 133603213598867) (lf 61029808136231) (lf 133056611369066) (lf 133603213598867))) (node (node (lf 927837190414786698) (lf 56630687899719) (lf 16712114419) (lf 927837190414786698)) (node (lf 102814874558611) (lf 114912858284177) (lf 3244331) (lf 102814874558611)) (node (lf 1044936280432230536) (lf 136904298930391) (lf 126456051843126) (lf 1044936280432230536)) (node (lf 101167352135830) (lf 16175145191) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 13355835527) (lf 1531963) (lf 16175177963) (lf 13355835527)) (node (lf 14161436819) (lf 15638143177) (lf 136905641238745) (lf 14161436819)) (node (lf 8117414157133615890572) (lf 133605092925651) (lf 3342715) (lf 8117414157133615890572)) (node (lf 792729753094504590) (lf 15101304989) (lf 123159127523406) (lf 792729753094504590))) (node (node (lf 13624254603) (lf 35738222026805) (lf 62129856716849) (lf 13624254603)) (node (lf 100615582834835) (lf 15906513101) (lf 16376496348) (lf 100615582834835)) (node (lf 1008894837687255184) (lf 14832803989) (lf 102264782405656) (lf 1008894837687255184)) (node (lf 132503030849681) (lf 15101272273) (lf 1966192) (lf 132503030849681))) (node (node (lf 43433863553039) (lf 70373106712624) (lf 4501537042520553046066) (lf 43433863553039)) (node (lf 101715631349909) (lf 1712209) (lf 3187075) (lf 101715631349909)) (node (lf 127005338427527) (lf 972895731106496662) (lf 131951865233436) (lf 127005338427527)) (node (lf 4094074931) (lf 128108608643271) (lf 136355683172466) (lf 4094074931))) (node (node (lf 114909770817679) (lf 127008023060679) (lf 136355885498580) (lf 114909770817679)) (node (lf 102265051635850) (lf 123709085556881) (lf 3350935) (lf 102265051635850)) (node (lf 102816082649227) (lf 136904298930389) (lf 105565599039546) (lf 102816082649227)) (node (lf 35737953558581) (lf 136905372803273) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 7305658333200028598407) (lf 549472143847866410) (lf 131957302051020) (lf 7305658333200028598407)) (node (lf 116558434312338) (lf 129206509478091) (lf 136905574121688) (lf 116558434312338)) (node (lf 1745010702) (lf 5973385299) (lf 102264245534736) (lf 1745010702)) (node (lf 96218677297294) (lf 1843415) (lf 133054732320846) (lf 96218677297294))) (node (node (lf 11476885643) (lf 35738221912093) (lf 4722875450107657584688) (lf 11476885643)) (node (lf 118209782161559) (lf 15906480269) (lf 1056891) (lf 118209782161559)) (node (lf 19596214316) (lf 531473140380483606) (lf 1245208) (lf 19596214316)) (node (lf 132504104607889) (lf 1859683) (lf 128657893703776) (lf 132504104607889))) (node (node (lf 96216999387275) (lf 106115489988768) (lf 134706483585203) (lf 96216999387275)) (node (lf 7969822190145161576596) (lf 53331750412305) (lf 3350935) (lf 7969822190145161576596)) (node (lf 1368201) (lf 66526426882073) (lf 126455514972206) (lf 1368201)) (node (lf 531455546046693414) (lf 127558852821158) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 7674638256168252850316) (lf 963883583378350214) (lf 8121147447) (lf 7674638256168252850316)) (node (lf 88521223397525) (lf 132505178546321) (lf 3342661) (lf 88521223397525)) (node (lf 102266259726474) (lf 123709622395033) (lf 123157785346106) (lf 102266259726474)) (node (lf 66524816023577) (lf 1117024664621465800) (lf 66524816023577) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 12416639129) (lf 129207851638955) (lf 1204359)) (node (lf 12013707411) (lf 5973286983) (lf 7986798647) (lf 12013707411)) (node (lf 103914654638229) (lf 8855446076609906966672) (lf 3162467) (lf 103914654638229)) (node (lf 26941189316623) (lf 9150593986187708924056) (lf 123158187999296) (lf 26941189316623))) (node (node (lf 110511187435657) (lf 102816351084699) (lf 7449960551) (lf 110511187435657)) (node (lf 5838675991) (lf 128656686538890) (lf 8255332411) (lf 5838675991)) (node (lf 123705863938193) (lf 14832804051) (lf 123154966773776) (lf 123705863938193)) (node (lf 62125695688721) (lf 53332555800657) (lf 128657222615126) (lf 62125695688721))) (node (node (lf 112710479126669) (lf 12953559197) (lf 132506990739632) (lf 112710479126669)) (node (lf 963870386017198226) (lf 14027448523) (lf 8658034801) (lf 963870386017198226)) (node (lf 11745419399) (lf 14564384967) (lf 133051108442136) (lf 11745419399)) (node (lf 102816619585683) (lf 16242229475) (lf 133056342933606) (lf 102816619585683))) (node (node (lf 113811198697611) (lf 1745101) (lf 133605831098546) (lf 113811198697611)) (node (lf 1946378259) (lf 132505178595533) (lf 3309861) (lf 1946378259)) (node (lf 1515657) (lf 136903762043093) (lf 117659958689846) (lf 1515657)) (node (lf 101717107859607) (lf 66528037642343) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 13355786375) (lf 16711688377) (lf 1062978719843958954) (lf 13355786375)) (node (lf 14161207443) (lf 13490512009) (lf 4722911483303528562744) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 63227757764691) (lf 3187075) (lf 8117414157133615939732)) (node (lf 97318524510375) (lf 1567303803253391388) (lf 136352327729216) (lf 97318524510375))) (node (node (lf 1138699) (lf 103366643761306) (lf 7449927727) (lf 1138699)) (node (lf 3691175943) (lf 14832738507) (lf 16443613373) (lf 3691175943)) (node (lf 123708011454617) (lf 16443449557) (lf 133050571571216) (lf 123708011454617)) (node (lf 16174686383) (lf 15101305049) (lf 1835104) (lf 16174686383))) (node (node (lf 1171471) (lf 576496490458316848) (lf 1990771) (lf 1171471)) (node (lf 119307280507029) (lf 13893197967) (lf 8657969217) (lf 119307280507029)) (node (lf 15503515783) (lf 14430134423) (lf 123155772080156) (lf 15503515783)) (node (lf 102266796662930) (lf 4353927054535982596166) (lf 136355146301546) (lf 102266796662930))) (node (node (lf 927837190414786694) (lf 56630687948871) (lf 136905641320661) (lf 927837190414786694)) (node (lf 102814874558603) (lf 123709085573265) (lf 3277107) (lf 102814874558603)) (node (lf 1400875) (lf 136903762043081) (lf 128655075131446) (lf 1400875)) (node (lf 101167352037526) (lf 136904835915977) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 11208417415) (lf 33539064422427) (lf 132507057873101) (lf 11208417415)) (node (lf 7748434236364146507923) (lf 14564270217) (lf 136905641238713) (lf 7748434236364146507923)) (node (lf 213014) (lf 133605092909203) (lf 83572547584016) (lf 213014)) (node (lf 96768768688294) (lf 14832803997) (lf 126457662455886) (lf 96768768688294))) (node (node (lf 10403045515) (lf 35738222026797) (lf 4722875450107926216784) (lf 10403045515)) (node (lf 118207768879251) (lf 14027432077) (lf 16376496316) (lf 118207768879251)) (node (lf 1008911880453062808) (lf 16443416725) (lf 105563317338136) (lf 1008911880453062808)) (node (lf 12953460881) (lf 15101272225) (lf 1982578) (lf 12953460881))) (node (node (lf 3154239499) (lf 106115288670369) (lf 4501537041969656250418) (lf 3154239499)) (node (lf 119309428007061) (lf 53331750412365) (lf 3285391) (lf 119309428007061)) (node (lf 127005875298439) (lf 1777753) (lf 136349911810076) (lf 127005875298439)) (node (lf 1499191) (lf 128108608643239) (lf 1499191) (lf 1499191))) (node (node (lf 6493974569610265067656) (lf 118210990497927) (lf 8121147507) (lf 6493974569610265067656)) (node (lf 102264984453258) (lf 132505178579089) (lf 3178821) (lf 102264984453258)) (node (lf 129205167055019) (lf 123709622493337) (lf 113262180548666) (lf 129205167055019)) (node (lf 35737953558553) (lf 16712081641) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 84122371432583) (lf 549472143847866394) (lf 7584211051) (lf 84122371432583)) (node (lf 116558702747794) (lf 129206375243915) (lf 136905574121656) (lf 116558702747794)) (node (lf 88521223381137) (lf 6241820755) (lf 105562780467216) (lf 88521223381137)) (node (lf 1450033) (lf 1843407) (lf 136353267253326) (lf 1450033))) (node (node (lf 13624369291) (lf 11658617006051033448476) (lf 132507057856721) (lf 13624369291)) (node (lf 118209782145171) (lf 8707854109071898132620) (lf 1007735) (lf 118209782145171)) (node (lf 1368103) (lf 531473140380385302) (lf 123155503644696) (lf 1368103)) (node (lf 1080969475564880016) (lf 63229100089443) (lf 131956428636256) (lf 1080969475564880016))) (node (node (lf 113809185431691) (lf 106115221553312) (lf 133605898215603) (lf 113809185431691)) (node (lf 7969822186296669536392) (lf 62127843434513) (lf 3178789) (lf 7969822186296669536392)) (node (lf 1908903) (lf 66526963769429) (lf 128654538260526) (lf 1908903)) (node (lf 531455546046693398) (lf 1044962122311188646) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 7674638256168252850312) (lf 1035941177416278150) (lf 7986896999) (lf 7674638256168252850312)) (node (lf 103914654638235) (lf 132506252353681) (lf 3227987) (lf 103914654638235)) (node (lf 128654538793098) (lf 136904298930329) (lf 131953878499386) (lf 128654538793098)) (node (lf 11511308765289750364184) (lf 1925227) (lf 11511308765289750364184) (lf 11511308765289750364184))))) (node (node (node (node (lf 1204363) (lf 16711622839) (lf 129758144512202) (lf 1204363)) (node (lf 14161191059) (lf 14027399367) (lf 7986667575) (lf 14161191059)) (node (lf 121508719763613) (lf 8855446076609906933904) (lf 3285391) (lf 121508719763613)) (node (lf 495422350444281870) (lf 1810525) (lf 126456722931776) (lf 495422350444281870))) (node (node (lf 13490069641) (lf 846779546229620890) (lf 7449960527) (lf 13490069641)) (node (lf 47832447000599) (lf 6241755211) (lf 8255266875) (lf 47832447000599)) (node (lf 123708011454621) (lf 16443416787) (lf 126453501706256) (lf 123708011454621)) (node (lf 62126769446929) (lf 70375254491224) (lf 131955757547606) (lf 62126769446929))) (node (node (lf 85771571798154) (lf 105565801365660) (lf 132506990543024) (lf 85771571798154)) (node (lf 963870386017198214) (lf 14027448519) (lf 8658034785) (lf 963870386017198214)) (node (lf 15503581351) (lf 14564384919) (lf 136349643374616) (lf 15503581351)) (node (lf 133603213631667) (lf 16242262243) (lf 136354877866086) (lf 133603213631667))) (node (node (lf 113811198697607) (lf 14228750536) (lf 2007157) (lf 113811198697607)) (node (lf 1946378251) (lf 114912858316945) (lf 3326245) (lf 1946378251)) (node (lf 1908921) (lf 119311441764505) (lf 1490998) (lf 1908921)) (node (lf 100617327796375) (lf 136905372803303) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 10134610055) (lf 16711622809) (lf 129207784521898) (lf 10134610055)) (node (lf 12013756563) (lf 14564335817) (lf 4722911483303528431672) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 63227757748243) (lf 3219847) (lf 8117414157133615939724)) (node (lf 97318524510351) (lf 15101305045) (lf 117661569302606) (lf 97318524510351))) (node (node (lf 2885902347) (lf 102816283967642) (lf 7449731119) (lf 2885902347)) (node (lf 5838659591) (lf 15906480331) (lf 16443482301) (lf 5838659591)) (node (lf 123708011454609) (lf 14564368533) (lf 136349106503696) (lf 123708011454609)) (node (lf 106114751783057) (lf 15101305041) (lf 1884262) (lf 106114751783057))) (node (node (lf 3154255887) (lf 70373106745400) (lf 67627817787443) (lf 3154255887)) (node (lf 119307817394327) (lf 13893165199) (lf 8657838145) (lf 119307817394327)) (node (lf 100617059360903) (lf 118211661586583) (lf 126454307012636) (lf 100617059360903)) (node (lf 133053122240658) (lf 4353927054535982596134) (lf 133057014022256) (lf 133053122240658))) (node (node (lf 927837190347636870) (lf 47834057990151) (lf 16443662549) (lf 927837190347636870)) (node (lf 85772310036618) (lf 132505178595473) (lf 3211577) (lf 85772310036618)) (node (lf 58827831894059) (lf 119311441666201) (lf 131953610063926) (lf 58827831894059)) (node (lf 100617260679318) (lf 16712016103) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 13355901063) (lf 67624059232283) (lf 15906726093) (lf 13355901063)) (node (lf 86321931657363) (lf 8560262142083443769480) (lf 136905641107641) (lf 86321931657363)) (node (lf 213006) (lf 117661972979858) (lf 95667175669776) (lf 213006)) (node (lf 96768768688270) (lf 14832738461) (lf 128656685744206) (lf 96768768688270))) (node (node (lf 11476787339) (lf 35738222026781) (lf 4722875450107926216752) (lf 11476787339)) (node (lf 100615582834823) (lf 15906611405) (lf 16376365244) (lf 100615582834823)) (node (lf 1008911880453062800) (lf 9003002018649834406036) (lf 113259898847256) (lf 1008911880453062800)) (node (lf 16174817457) (lf 15101206689) (lf 2031736) (lf 16174817457))) (node (node (lf 3154239495) (lf 106115490054320) (lf 134706483716307) (lf 3154239495)) (node (lf 6789122479188201341064) (lf 53331750412361) (lf 3293443) (lf 6789122479188201341064)) (node (lf 1450151) (lf 66526963769431) (lf 105564793733166) (lf 1450151)) (node (lf 65424767508519) (lf 127008828350631) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 7674566190327676371080) (lf 127007486173319) (lf 8121147495) (lf 7674566190327676371080)) (node (lf 1286173) (lf 132506252353737) (lf 3227973) (lf 1286173)) (node (lf 129204361715851) (lf 136903762026649) (lf 117660227125306) (lf 129204361715851)) (node (lf 66524816023607) (lf 16175145161) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 10268778631) (lf 103916399648939) (lf 7584211047) (lf 10268778631)) (node (lf 116558702772373) (lf 129206509461643) (lf 136905573990584) (lf 116558702772373)) (node (lf 106113677893785) (lf 7852433491) (lf 113259361976336) (lf 106113677893785)) (node (lf 35737416622125) (lf 1761487) (lf 1753174) (lf 35737416622125))) (node (node (lf 13624500363) (lf 106115557187741) (lf 132507057660081) (lf 13624500363)) (node (lf 118209782145159) (lf 1695823) (lf 1007727) (lf 118209782145159)) (node (lf 56628540203047) (lf 531472590289027094) (lf 126454038577176) (lf 56628540203047)) (node (lf 1466419) (lf 194620672491619) (lf 136354475212896) (lf 1466419))) (node (node (lf 96216999387271) (lf 178126521466952) (lf 134156727894226) (lf 96216999387271)) (node (lf 7969822190145161576584) (lf 62128917192777) (lf 3195173) (lf 7969822190145161576584)) (node (lf 1515697) (lf 66526963769417) (lf 131953073193006) (lf 1515697)) (node (lf 531455546046595094) (lf 127558852591782) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 7674638256168252833928) (lf 1035945575462789254) (lf 7986896983) (lf 7674638256168252833928)) (node (lf 121506840682651) (lf 8855446076609906966728) (lf 3277145) (lf 121506840682651)) (node (lf 128655344099466) (lf 136903761928345) (lf 136351925076026) (lf 128655344099466)) (node (lf 12953526455) (lf 4501501009324950700074) (lf 12953526455) (lf 12953526455))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6960d281a70aad 0x69428b81a30a39 0x107c2108594834b 0x155e14782668a2f) (w 0x156e2e184230ab5 0x156c20f842d0abd 0x175602781868ab7 0xf422ebc1a104a5)) (q (w 0xd8429f45d9827e 0x16f41b085428bb7 0x176c2dc45dd8ba2 0xa3c1c245db8b8e) (w 0x17861e083d88bbf 0x149a2f1c36f04cd 0x7aa2f2c5c305c6 0x17a60f785e782b2))) (q (q (w 0x17ae23b841f0985 0x7aa2f6c1f703b5 0x5d40cd45ef83e2 0x2dc0a781ec8be3) (w 0x17d622b84068be7 0x7aa2fbc1a304a5 0xb8c1d545f98166 0x17f625385788bf7)) (q (w 0x17fe23b84790b45 0x180620e84250b85 0x17fc2e384830b55 0x11e424385708bff) (w 0x16ac23d85648c07 0x11ec2b546058c06 0x12142e3456b88ee 0x222b5c56b0ae2)))) (q (q (q (w 0xe420546078396 0x28c08c4609832e 0x183620984428c17 0x118a307c3710941) (w 0x104c203461188d6 0x16b426785828c27 0x185e07680088c2b 0x186e2bc861981d6)) (q (w 0x18761c8838f04cd 0x3c22f1c3670bc5 0x158a078c0f3000e 0x322079c59d08f6) (w 0x143c26f461f8112 0x13b2277c13b09de 0x70e27181c309aa 0x13562bb84790afd))) (q (q (w 0x136e09d84db09cd 0x127a273c0350335 0x57425044ed88d6 0x8ac01d82288c43) (w 0x18960ba81948c47 0x102a313c4190885 0x11ec2c6462982ea 0x11ec2df462b8ac2)) (q (w 0x6c412b462d8ad2 0x18c623584608c5f 0x126a319c3c10811 0xf9c2d1463588d6) (w 0x132c2df46378b4e 0x10642234639898a 0x1614263858c8c77 0x133c26485be8c7b))))) (q (q (q (q (w 0xfac1ef463d8c7a 0x131c2b8463f828e 0x42404e46418ad2 0x17f42d841098666) (w 0x17f60a883de8667 0x7f2321c1510335 0x139c11641fd89de 0x5cc0cb44e782e6)) (q (w 0x109420f85c889df 0x191e0d481988c8b 0x11f42d446498286 0x131c2e8464b8906) (w 0x7aa31cc6390b7a 0x1122326c0b3038a 0x157a327c28f0526 0x1572328c5c90852))) (q (q (w 0x15763288423083a 0x194613182650611 0x123a329c0a703bd 0x4fc2d7465586b6) (w 0x5bc0c546578ace 0x196e28684d08cb3 0x61a32ec32f0139 0x1344000465f8342)) (q (w 0x7e40ef44d189a6 0x19860fa81de89a7 0x772331c19d04a1 0x8c41274665837e) (w 0x19a609e81de8ccf 0x151a335c19d04a5 0x123a336c1f503ee 0xba4133466f83f2)))) (q (q (q (w 0x19c609f818a85d3 0x19ce01d803d081d 0x19d601b8039081d 0x102233bc1f704a5) (w 0x8dc12746798826 0x19f619883988cf7 0x10ea33fc175032d 0x104c259468185c6)) (q (w 0x1a1602681868d07 0x11ca343c4110871 0x4fc0c44689865a 0x1a3605181dc8d17) (w 0x55c0cb468f83f2 0x1a4e0ff82568d23 0x66234ac43f0835 0xa540b546978356))) (q (q (w 0x1a6e1f484428d33 0x77234ec23104a1 0x90425b469f814e 0x1a8e0ce84388d43) (w 0x1a96146828b02d5 0x157e2af81a10a55 0x157a353c1830346 0x7e42c6455f834a)) (q (w 0x12361f2848c8d53 0x1aae2218163088d 0x1ab6196829504cd 0xf3a357c37904cd) (w 0x7c40ee46b1827e 0x10de1f284368d67 0x1ad624d8167093d 0x97c000865b09e9)))))) (q (q (q (q (q (w 0x96c0af825889eb 0xbde17b82668cb7 0x8ba35bc1c703dd 0x8c425c46b9838e) (w 0x1af619684b28d77 0x17a235fc02704cd 0xcc422f46c1838e 0x1b1611b82508d87)) (q (w 0xe9a363c4bb049d 0x126a364c4bb06b2 0x4ea365c3f906da 0x38c08a41c38386) (w 0x1b3e05281148d9b 0xf7a368c1c708c9 0x117a369c291050e 0x116c23946d58782))) (q (q (w 0x1b66264824e8daf 0x111236dc4cd0985 0xf9c22446dd836e 0x1b8608f82588dbf) (w 0x1b8e1bd837504cd 0xbda357c3730d5d 0x14408b42f785e2 0x1b9e07481148dcb)) (q (w 0x1ba61f283610921 0x1182348c6910335 0xb6421a46eb838e 0xf640ae83e08ddb) (w 0x1bc6053833c8ddf 0x452379c0510231 0xd9435a46f58162 0x5e435c46f788da)))) (q (q (q (w 0x52c1f583da8df3 0xb5e16b83aa8df7 0xf3237ec1b504b9 0xe1c1d346ff87c6) (w 0x1bf610586fc8e03 0x524381c20503d9 0x8fc3704705816e 0x13ec12f47078416)) (q (w 0x1c2612286e089f7 0x1bb2385c2d30751 0x181a376c42b07ca 0x82c12e470d82f2) (w 0x1c460fc81dc8e1f 0x10e2337c35b0cdd 0x9fc168471385b2 0x105c1334715873e))) (q (q (w 0x1c6610381ea8e2f 0x128238dc15f03d9 0x1c761f783db02b2 0xfbc38fc14b07b5) (w 0x13de27b825e8e43 0x1c8e1ed801904f5 0x9dc1f0472587b2 0x1ca610f81cc8e4f)) (q (w 0x12ca395c3e70935 0x28c08a472d88d6 0x1cc62ad84c28e5f 0xf9423b84c50915) (w 0x1cce1fa84428917 0x96239ac0510581 0xd541d34737876a 0x1cee05881dc8e73))))) (q (q (q (q (w 0xcda39ec32b0d69 0xfc150473f8132 0x12ca3a0c409080e 0xea23a1c46f071e) (w 0x18742594745870e 0x1d261f384428e8f 0x1b623a5c0e3045d 0x7d4129474d83f6)) (q (w 0x7ac00a81e88e9f 0x1d4e101849e8ea3 0x157a3aac0850139 0x133c1d5455f8492) (w 0x17ee26585fa8eaf 0x1bb23acc4cf074d 0x107c21a46ed8996 0x1ba626386e8886b))) (q (q (w 0x130a378c3590de1 0x135c000475b890e 0x626c800089af 0x4ea26cc4dd0275) (w 0x138409d44dd89be 0x1386271813a89bf 0x97a09dc4e50275 0x1444254425f89f2)) (q (w 0x12a628984a889c7 0x1372272c50d0a09 0x142c27e44dd8a1e 0x137e28584de89f3) (w 0x138227bc50b09ed 0x141c12f44e18a0e 0x135e28184d684bf 0x1b5a000c4f30001)))) (q (q (q (w 0xacc34a44f3864e 0x140e23d85ec89fb 0x1bc2282c4770dd1 0xadc2234507890e) (w 0x143620c86aa8a17 0x3ba287c03b02f9 0x144e11585118076 0x8ba2f6c0ef0455)) (q (w 0xc94361469582fa 0x118419384648d87 0x1ba60fd824e8daf 0x46405780ab0001) (w 0x11b6236872a815f 0xc5a378c08d062d 0x5540f6475d8126 0x1d8601b817c8ebf))) (q (q (w 0x130a3b1c66b088d 0x143c114476588f6 0x52c35b450f8456 0x17be0df85ee8ecf) (w 0x4623b4c2410971 0x2fc004476b8162 0x55c0f4476d817a 0x1dc61f584428edf)) (q (w 0x1dce1ad80a50675 0x12da351c4110d45 0x4400447758486 0x199e33384b68eef) (w 0x94a3bcc4a30985 0x1294261477b83e2 0x1dfe23886b48efb 0x1dfa3c0c0a50231))))))) (q (q (q (q (q (q (w 0x106c259478386e6 0x38c37a478588e2 0x1e2605081148f0f 0x12ca3c5c2010dc1) (w 0xb641d5478d88e6 0x101c15586aa8f1f 0xe541cb82668f23 0x1cfa3cac4b90f27)) (q (w 0x1c0a39fc46f0626 0xcac35e47038296 0xf623cbc78d0d7b 0xea23ccc27307d2) (w 0xa1c221479b85b2 0xa44222479d8516 0x6ec224479f888e 0x1e8e20c82668f43))) (q (q (w 0x117a3d2c3c1080d 0x7b23d3c46f0626 0x14041c647a98296 0x8140f5438d89ee) (w 0xf8414583da89ef 0x1406120822c8517 0x1a0a3d5c1f1049d 0x1d022fac4130bea)) (q (w 0x1eb61e087a5055a 0x18323d7c27504cd 0x1ada3d8c28f0526 0x3b411647b38bce) (w 0x8aa3dac17901db 0x29437947b78d9a 0x1eee05081188f73 0x2723dec1c703d1)))) (q (q (q (w 0x20606f80e10102 0x5c626f84eb02e1 0x45a26fc1d103dd 0x105420344eb81c6) (w 0xdb41b28266882b 0xf64144872486cb 0xdfc1bb82668f7f 0xcac15885568f83)) (q (w 0x1f0e0af84a08aaf 0x23c0e747c5888a 0x7ba3e3c229045a 0x81c25047c9838a) (w 0x1f123e6c3ef0f97 0x18323e2c41307ea 0xd141ec47cf85ee 0x1f4e103849c8fa3))) (q (q (w 0x1d7a3eac46b0d69 0x71c115475f816e 0x117c3ae84608faf 0x1f6614d82668ebb) (w 0x2ba3c2c78504cd 0x1e32057c11701ce 0xe023edc267082e 0x1f7620987b10d7a)) (q (w 0x97220ac29b0829 0x98c1cc47df8266 0x1f8e09182588fc3 0xba23f2c3e307bd) (w 0x1af413342e585ca 0x1122174c4130f62 0x9941c046bd82be 0xfac36e47b184c2))))) (q (q (q (q (w 0x1fa60e5822e8fcf 0xf7a3f5c1550e4d 0xf7a3f6c15504ee 0x10643c647ef82ae) (w 0x83c250478d84ca 0xfbc3e947f187de 0x1fce28682668fa7 0x8aa3fac2650835)) (q (w 0x18743ed47f78c0e 0x1fe6106849c8fb7 0x83424e84ad04ad 0x155c24d47fb836e) (w 0x70434647fd8966 0x12cc24984428fff 0x1fec36e48018832 0x23400446dd87ea))) (q (q (w 0x54c1e147fb802a 0x102a401c1750332 0x5b40c3480582ee 0x20260fd8570900f) (w 0xeaa405c175045d 0x69c128480d86b2 0x204602c8186901f 0x942409c059022d)) (q (w 0xbd431d48158346 0xcb4191845e8c77 0x205e121822c865b 0x66240cc04d022d) (w 0x5d4116481b80be 0x207e09b80d6903b 0x189a410c323062d 0x51c1ed462787ce)))) (q (q (q (w 0x20960bf819a9047 0x1bc2413c3eb0891 0xabc15046f18646 0x8aa157c40f0812) (w 0x133c26148298396 0x43c04181129057 0x18402e8008905b 0x20c60a38194905f)) (q (w 0x20ce116808f0451 0xffa41ac2b70d55 0x19a41f043ff82de 0x22c00780088cd3) (w 0x20e61558300906f 0x119241dc08b0011 0x5440f6483d839a 0x16cc1778522907f))) (q (q (w 0x1492420c1a30342 0x68c0d085bd05de 0x211613c83e09087 0x12d4423c2b70731) (w 0x68c3a74849896e 0x4400983e08e9f 0x213609e818a9097 0x1122427c1a3030d)) (q (w 0xf9c1ed485182ce 0x134e05384d290a7 0x1b6242ac28904fd 0xef42294857846e) (w 0xab4394840c877b 0x103620b84b3096a 0x24c20683650eb9 0xcb4235846108be)))))) (q (q (q (q (q (w 0x147a206c46b0d6a 0x10ea394c059009e 0x16408c485985ba 0x1e3a42ec0a310b7) (w 0x121c19d478f8996 0x57c24e485f8162 0x159c243859e90c3 0x219602c858090c7)) (q (w 0x65c0ca80350eed 0x219e11688330eef 0x12e425a833108e5 0x10d616e843490d3) (w 0x9ea435c2db0751 0xf041f0486d8516 0x21c61e083da90df 0x21ce0af81590329))) (q (q (w 0x64a43ac325062d 0x166243bc15f02b2 0x162243cc2db05c6 0xd8429d487b8a0a) (w 0xbdc224487d8b6e 0x2206209844490ff 0x12d2441c14f03dd 0xad4025488588d6)) (q (w 0x35a15ac07500fa 0x106a32ec0df0cba 0x5d41574887856e 0x222e0ba840e9113) (w 0x21ca34cc2930d31 0x244231488d82ea 0x221c25b488f9052 0x90412d4887896a)))) (q (q (q (w 0x224e1cd83169123 0x99a44ac1451035 0x66244bc2f305f2 0x20ec44cc00f002a) (w 0x22760f681e91137 0x1e4c158861d0731 0x57424e489f8662 0x10ee211843a9143)) (q (w 0xc161828261060d 0x5fa183c2650601 0x21cc451c199006e 0x10da452c15f02b2) (w 0x95a453c42d0346 0x12ec1d548a98482 0x22b60ab84489157 0x12e2457c4cf04a5))) (q (q (w 0x111244fc4b5113e 0x57c22548b187ce 0x22d610688a89167 0x99a45bc1b71151) (w 0xfbc1ed48b985f6 0xf6c0b181989177 0x22fe10184a0917b 0x23061ab835b0a79)) (q (w 0x23042a383590b7d 0x16841b085389183 0x23160ff825c9187 0x99418148c78352) (w 0x230c2d5430384c6 0xdc0ca48c19182 0x230e0d48256806f 0x7b40f4808b03a1))))) (q (q (q (q (w 0x7b2465c1431193 0x2e406f48cd8286 0x5dc30448cf803e 0xde01b81988c13) (w 0xc4468c2bb0091 0x234e08681130972 0x23560b1815d0331 0xf0a46bc1a70871)) (q (w 0x132c21d48d9828e 0x237630284c291b7 0x1bf21a1c3430de1 0x2fc44146f18252) (w 0xd9e1b3873e9107 0x216239fc4cb0f35 0x129c1ff48598842 0x229e26288a687ff))) (q (q (w 0x1ba2337c4870cdd 0x131c1d546e9898e 0x1d8e264876291bf 0x1b2334c47b0cd1) (w 0x31a035c06b0006 0xd9a036c0c5000a 0x72c44740c5872a 0xd9e21483fe818f)) (q (w 0x213a1ffc4cd0e9d 0x11e43b9484f8846 0x223e26685f68ee7 0x1c8a26fc14f09bd) (w 0x652391c5e10782 0x238e0a188e19146 0x1282472c00f03d9 0x11ac45048e787ea)))) (q (q (q (w 0x23ae048846491d3 0x7a2450c8a103d9 0x1b0c3ae4837906e 0x23be01f817a91db) (w 0x1e92478c409080e 0x12723d2c63311de 0xb742c948ef87ce 0x21b41f048f38a4a)) (q (w 0x23d604480ee90db 0xda47bc14303d1 0xaec02548f98286 0x23f60a1819491f7) (w 0x1da247fc0890455 0x6dc34949018826 0x240e05d81ea8d27 0x3ba482c4030889))) (q (q (w 0x63412b4907800a 0x138627084f0831b 0x3ba278c20d1185 0x2426419822d007a) (w 0x2485c17510cd 0x103a000c0e701ca 0x52c1e240e7853e 0x243e0e38228921b)) (q (w 0x71c3de801503d5 0x21a43fa84729223 0x9e41ef47f5910e 0x6a445449138786) (w 0x11c4195849e922b 0x24661fc84a0922f 0x99a48dc1b50265 0x44472491d87f2)))))))) (q (q (q (q (q (q (q (w 0xa4414784a091cb 0x9c613882d08523 0x66a48fc37d0185 0x2240f54921829e) (w 0x17c2113c1c5044e 0x9b437f49238cea 0x24960a881e88dff 0x22a2493c14b10d9)) (q (w 0x6a4418492982ae 0x1c2e38584489257 0x24aa496c357074d 0x5641ef492b82ea) (w 0x24c610288cc925f 0x1702499c39f0b21 0x152a49ac42d0852 0x24e608b893781d2))) (q (q (w 0x8a249dc46b0939 0x90425a493d8482 0x2c40518538927f 0x70424081dc8a73) (w 0x250e26384c29283 0x44c08680310091 0x14c40528564928b 0x5bc2ea45398a72)) (q (w 0xbbc224416f8852 0x77e05881de8acb 0x93a4a3c1570335 0x5240f6494983ea) (w 0x2d405c80089297 0x10bc02c8188929b 0x253e21684c28313 0x16224a8c04f0231)))) (q (q (q (w 0x165a0d2c6a7034a 0x1da353c42f0852 0x96a4a9c07b02c2 0x118a0d7c12f035e) (w 0x10ac1614955838e 0x1b3c2cf495784da 0x256e0a2819892b3 0xdc0cc805f0c0d)) (q (w 0xb5e1af82d692bb 0x1c9a1afc44d1191 0xa2c133472782a6 0x257e0f8888e8517) (w 0x13ba4b0c177032d 0x212c43644ef80b6 0x10ee1f1843a9097 0x22ea412c0671049))) (q (q (w 0x22ee1e0886d828e 0xc5a14dc29b0815 0x1c3a4b1c4650dae 0x228c418470f823e) (w 0x1c3e0d4870e9147 0xbec3e0846d04cd 0x95a236c6df05ea 0xfac44046b38d66)) (q (w 0x66416783e08dbf 0xd761ae84fa92cb 0x94a4b3c4c90985 0xc7c2344969899a) (w 0x11a60b183da863f 0x12824b5c4250b45 0x83c20c83f50f82 0x25be1f9887e92db))))) (q (q (q (q (w 0x11c44b8c8970771 0x129c2d2497386fa 0x25de23584b692eb 0x25e60b388811149) (w 0x1e924bdc2f50e81 0x11c417247a58826 0x104c3a487fd12fb 0x10bc2d386370b1e)) (q (w 0x115231bc5a30846 0x14241df8453063e 0xc7e26c84db09ca 0xefe21486370b49) (w 0x114e23583ef0ff1 0x115602b805509ad 0x21a2049c0930399 0x104c22344d78826))) (q (q (w 0xf04237828a89cb 0x1426267824e8517 0x94231bc2f51171 0xdc44d47f9899e) (w 0x1ff60a8883f03d2 0x25e2165c2cb0331 0xdc44e489b835a 0x227a45cc143113b)) (q (w 0x1e240f54979848e 0x16a623a85a892ff 0x1e4a4c0c66b0329 0x13b449d89770526) (w 0x26160a181989307 0x1a6a38fc1670e3d 0x1044453469b85f6 0xa2e20b828a930f)))) (q (q (q (w 0x26261f482fb0891 0x12e2380c7010971 0x68c3fc47458e8a 0x1a6e34d87949317) (w 0x99a3cac1670889 0x10b41df498d87ee 0x14e0298186877f 0x14361dc850d0dc5)) (q (w 0x180630086450b81 0x166a322c1f7049d 0x174a2e5c5cb084e 0x4422e9c47908fe) (w 0x68433b48d191a2 0x2646027876a931f 0x3b24c9c14f1139 0xfac2b240ed82e6))) (q (q (w 0x265e0e3897e932b 0x148a4ccc3f50add 0xfd4224499b809e 0x8f6270823c933b) (w 0x942270c0650d21 0x1cfc2b7499f8abe 0x176613685d89343 0x1daa39dc4870e75)) (q (w 0x6ac44a49a380b2 0x2696033819a912b 0xf6a4d3c41d0b65 0x266c3b549a988b2) (w 0x26b649685b69357 0x26be213841d0b31 0x21e428f82d90a55 0x26c60ae81ec90f3)))))) (q (q (q (q (q (w 0x7724d9c3ef07bd 0x16da4dac0b103ee 0x3fc11549b786ae 0x7d43634107820e) (w 0xcac14983829373 0x156a4ddc49f093a 0x11224dec3f507de 0x26fe17783f50372)) (q (w 0x27062b1878f0add 0x14c24e1c4230b65 0x14d2298c66d1012 0x14e2336c66d0d52) (w 0xf9c25046a98672 0x26160d589849013 0x27160a1871b0331 0x271e2ac89c30985))) (q (q (w 0x3ac07f8977039d 0x26ac2b349c98486 0x1224e5c5591357 0x25c0be8111082e) (w 0x25dc25c81cf000e 0x273e08e89ca939b 0x73c3aa808b01b9 0x83c35a84ed08e2)) (q (w 0x264428e49d18046 0x274409b451d8ac2 0x159a4e9c355139e 0x275e07189d58dea) (w 0x22124ecc46b0eb9 0x1c02423c977108e 0x1f04380c17d082e 0xddc42381cf000e)))) (q (q (q (w 0x16ca423c22d13a2 0x27764df89db902a 0x211e2ac88470462 0xf0c3e084170535) (w 0x11ac49d875d07de 0x4da14dc377073e 0x274c4eb89cf108e 0x264429248478b06)) (q (w 0x211e42385ac9323 0x273e107891d0941 0x11c40be84170f82 0x8a431184b9096e) (w 0x3724e9c243020e 0x275e0418023041e 0x8ac31180ef0112 0x111a4f0c35513bf))) (q (q (w 0x7c42d9849f095a 0x93c0ce81a31082 0x101a4f1c23104a2 0x278c4f047d98fb2) (w 0x27862c183550ab2 0x1f0438086f50ad1 0x188c071822913be 0x27742ac47018456)) (q (w 0x1c042c1823113bb 0x211c4e9813713c2 0x26f434085b28e03 0x160c29181a107ea) (w 0x1a0625083e30ab2 0x1a02423c9350985 0xd54340c209023a 0x22b24e9c7010b5a))))) (q (q (q (q (w 0xb4c2d984b70926 0xe9c1d585fb070e 0x1a0406781ed0a46 0x16b408e82430412) (w 0x1882340c70113a6 0x18860f581e9019e 0x1f62456c7790b61 0x26fc4e347d98e2e)) (q (w 0xf140bc80e693a7 0x16c438287cd0012 0x82432689d30946 0x1f62073c1c70b6a) (w 0x128c2d887a9078a 0xddc0e385b513a6 0x82407380cf06fe 0x1a063808681026e))) (q (q (w 0x1a044e9c47f0b69 0x8243108701038e 0x133c28e46218e02 0x14744c885688a3b) (w 0x106425c451d823a 0x11c41f9879304ce 0x2002340c49f0942 0xddc3e0879305ca)) (q (w 0x1624340c68106fe 0x1c0610484cf0996 0x161426686810b79 0x90c28e82090e02) (w 0x132c4df85888a3b 0x26fc2de4681899e 0x4dc3408585099a 0x14762ac86210a3a)))) (q (q (q (w 0x167a310c42d0d15 0x167a28ec39f0a3a 0x26d42c14681873e 0x147430185b70ace) (w 0x104c2d8468b837e 0x16c2380c4291386 0x104c45648018946 0xd5c38085fb0b66)) (q (w 0x15642db85b50a46 0x104c2e649918ba6 0x264443445cd8ba2 0x26d608e82431323) (w 0x1c042d782ef0ee1 0x1ea23b8c42d1386 0x103c07183c50f12 0x240bc829f045a))) (q (q (w 0x128c2d882050e0a 0x16d42e981c50986 0xcc38a4789838e 0x159403c86fb07ee) (w 0xb4c20981b9078e 0x159602e83ab138e 0x128c2d8841313b5 0x8c38280090aca)) (q (w 0x174c0e287890462 0x1dc42db83570b6a 0x111a2b2c559038e 0xeac4e382d30372) (w 0x1dc614f840a8e2b 0x2438a84a30b62 0x1594434821f0e0a 0x7142db85b506ae))))))) (q (q (q (q (q (q (w 0x4dc2c181c70ba6 0x18f434581c7136a 0xd5c2fd45658a3a 0x1a2e2db85230b66) (w 0x7dc38ac2ef0ec5 0x159c2c187010b66 0x1f923c4c4230b6e 0x16bc19e849104d2)) (q (w 0x7dc0ef813d027e 0x159c2c180b106ae 0x17da0efc6030b6e 0x77c2ac47e583ee) (w 0x186a4dac51d0c7a 0x84c121822b0e0a 0x240bc8408938f 0x19340f4875107aa))) (q (q (w 0xbbc306871503e2 0x1c044e185af0b62 0x188a1eac42d0852 0x19343a880090d3a) (w 0x104c2d981a3040a 0x52c1e149df8ab2 0x19340f4896313c3 0x16d410289e3873e)) (q (w 0x277c2d884c30946 0x277e2ac847907aa 0x223b8c1790ee1 0x1dc4102864d0ea2) (w 0x1c542fb85b293cb 0x128c2da89e303e2 0x277c26189e50b62 0x11e44e3813707aa)))) (q (q (q (w 0x18f42ac85b70b06 0x16b44da85650a3a 0x147617786aa87ab 0xf561cf83d50b3d) (w 0x166a2b2c9cd0455 0x15ba2cdc5970946 0x6e422249a39346 0x68c38949b587ea)) (q (w 0x271e1ea83a08e27 0x1a9c21184130b31 0x10e42d949cd885e 0x278e43c83a893bf) (w 0xb6c0d0869d0e89 0x1ce24f2c5910a46 0x6840294739870e 0x25b64b689b480a7))) (q (q (w 0x263e2ce898f0a3d 0x26d621784230b31 0x279e29781f70a31 0x27a610480b71295) (w 0x1b7a4f5c1490011 0x10b44da85950372 0x1fd24f6c42f0d4e 0x61a4f7c22d02f2)) (q (w 0xcd43aa49f1834a 0x27d601a80ee93e7 0x16024fbc27d06a5 0x148a4c7c563131e) (w 0x97c27f49f990d6 0xa9c190828506c6 0xb6c16082c30756 0x1594116425f885e))))) (q (q (q (q (w 0x104c4f843638486 0x2724114850f02da 0x27e41c384b906c6 0x1ca41218933085e) (w 0x15641ea89c7026e 0x15644fc898e86c7 0xc84142838c89ff 0xb0416183ab054e)) (q (w 0x13fc291842f05b6 0x4dc39480f7131e 0x18541ea83630ab2 0x3e408b42858b5a) (w 0x164128879b01f3 0x83c27642a78346 0x3bc05a89d68643 0xdc44e886230456))) (q (q (w 0x16cc40a858286c7 0x8c4107860f07ea 0xd8e08e83a106c6 0x133c265896d0b11) (w 0xd721b1c5ad06c6 0x8e412742d585aa 0xe2c1c484fa86bb 0xea416a83a68713)) (q (w 0x12e43d6886885ab 0x1a9c21689cd0b2a 0x7dc15385548717 0x19f2153c5670bee) (w 0x139425c84b505ea 0x20cc07744b58826 0x136227dc17d045a 0x13ec01684d106ba)))) (q (q (q (w 0x6fc0ee80a9015a 0x6740cf84b50a1e 0x16dc0fb847b04a6 0x16cc2b385590a96) (w 0x18f42c18559054e 0x16dc3228566805b 0x18f401682310b06 0xd8c2c885ad005b)) (q (w 0xf542ac8285023a 0x183c05d89b0850b 0xe821b1c209054f 0xa1410483d5054e) (w 0x136c16b82d4854f 0xb5612882390476 0x3e6128805901f1 0x243c35b816d1099))) (q (q (w 0x68429142d78176 0x13464fc8932896b 0x98c00c814b04f9 0x13cc344847306a6) (w 0x81405d890303da 0xb5c2688387096e 0x90c499842f0e52 0x18f414285ad0ab2)) (q (w 0xf544e38137054e 0x2ec0e384f689a3 0x57444088ac89b3 0x68c2d9820503da) (w 0x16d416a8475033a 0xd4a16ac42f0a96 0x374133827d0652 0x57422485e305f6)))))) (q (q (q (q (q (w 0x81438281ed0f52 0x68c2d9878d0046 0xe1c2a580f9033a 0x3e605d84d905aa) (w 0x24cc2ac85b70b5a 0x271c153863d07aa 0x160c268811d050a 0xa9e3b58566850b)) (q (w 0xb5610789bd0941 0x1d22194c9cb0b3d 0x1c044e185af05de 0x13942d943d5885a) (w 0x2c437344d19082 0x167c2bc85670a96 0xa14194811d09b7 0x3a6074811689e7))) (q (q (w 0x183227bc9510a45 0x13ee1f388ef12fa 0x7f227fc2850af1 0x94412982390476) (w 0x270c1f385ae83fb 0x13ec2944565885a 0x128227dc52b0a4e 0x16ba33ec2090aca)) (q (w 0x33c0f6842d0296 0x19f610485590cfa 0x16d23bec47f0ef9 0x944118877d1306) (w 0x4dc33e84b50412 0x13fc279859f0ab2 0xf561ea85588cfb 0x27723bec9bf0b65)))) (q (q (q (w 0x474426c54b046e 0x19f61d084ff0cfa 0x1e940a582051191 0x13940b1860c8f4b) (w 0x16bc3d285b0915b 0x1e96214842d1386 0x13ce142855909e6 0x104c4bec3330985)) (q (w 0x26b41c384b91307 0x9442db84790462 0x148c1ab85fb0b66 0x152a25ac4b50b6e) (w 0x260c22346c58d8a 0x16dc42085b308f2 0x1b14420c1a3033a 0x13fc27984b5023a))) (q (q (w 0x19f4142859f0ab2 0x85c08b44b58b5a 0x12d625a83a089e7 0x12d227fc1570889) (w 0x232225ac5830c2a 0x1e7c41c467d921a 0x1b16209840b09ca 0x24ca12fc25f10d5)) (q (w 0x133c12f4839885e 0x24cc29180cb0912 0x15641cf87290672 0x85610a818684bf) (w 0x684267811704a2 0x15e441c852310d7 0xa142ac839f0e52 0x27b241cc5ad096a))))) (q (q (q (q (w 0x164499490d873e 0x15642bc89839272 0x20e408e84b5050a 0xb4c30642858b06) (w 0x82425083550eae 0x270c2b285b11396 0x12d62ac84290b3e 0x71c48886230011)) (q (w 0x167c05885668acb 0x61c0b688169073 0x13c08b81a101c6 0x1fe240bc5590a46) (w 0x12d440b47f98342 0x205e41c84f6896b 0x19342b284cf1321 0x133c121825303e2))) (q (q (w 0x167c2ac81a1102e 0x152a25ac4b50a46 0x75426780cb03fa 0x159624485590342) (w 0x1d5c17080af0711 0x152c2db89ad06ae 0x167c2ac804f099e 0x20844aa40af8aca)) (q (w 0x148a170c46b09da 0x2be25a8329015e 0x133c1d3835505a9 0x15741bf87168713) (w 0x12dc23889bf05aa 0xe241c382430972 0xe2626785f685ab 0xb4c4a98045139d)))) (q (q (q (w 0xd54026877f0752 0x159c3b584cf074e 0xe9421d84a0896b 0xaa41c643a586aa) (w 0x1d5c18e826b071b 0x7c41d2885f067a 0x1df426781a30712 0x1fc2135c56701ee)) (q (w 0x1f021d2c5af06aa 0xb4c4a987f1008a 0x1341d284c31156 0x159c3b585af099e) (w 0x20e425a855904d6 0x9ae2cf82d510c6 0x115409d823b04a1 0xe240f986f501ca))) (q (q (w 0x15642a581a3099e 0x9ac3b585670efa 0x167c2b380af050a 0x156426781de84d7) (w 0xb56209871483bf 0xe8413581df0b3d 0x824326861683bf 0x254c175879284d7)) (q (w 0x24020805d021e 0x193412189e904d6 0xf54057426b8412 0xe964e9882a8713) (w 0xf562d884a30b69 0x105c1e287c10f99 0xec01e8771081e 0x10ee104864d01de))))))))) (q (q (q (q (q (q (q (q (w 0x10ee21d83d50749 0x105c11787c101cd 0x1934004877102f2 0x12f41ea89e90412) (w 0x167c267843b074a 0x1934135838905c2 0x77c05782850412 0x9ae05b800881cf)) (q (w 0x4041d582d300ed 0xb8606f80d706aa 0xe2626785d30985 0x7405b806105c1) (w 0xb8626782050c32 0x1744f782ef00ed 0x71400482430082 0x8ac0118705038e))) (q (q (w 0x241a020c2e10486 0x103c3fa42e18006 0x7a41ef8221078a 0xbbc163815702c6) (w 0x265c011807700ea 0x17401d8031007a 0x814071864d01de 0x2bc0ef80e70082)) (q (w 0xcbc3aa403d850a 0x2dc3a880df01ae 0x19340044221803a 0x258c37c89e0865f) (w 0x1dc21d2c1c70f7a 0x10a419785b10e02 0xe261ea8388865f 0x104c116823113b5)))) (q (q (q (w 0x167c1c4877102f2 0x8841978009074a 0x10426785590c9a 0xa14073803d040a) (w 0xf61d081df015e 0x106001800501e9 0x3d4173805d12a5 0x37c04b81010f82)) (q (w 0x10430f802301ae 0x2472020c329041e 0x1f04250849f08e2 0x114417895280bb) (w 0x11408540af80ba 0x3841bf87c10f26 0x2be05780970046 0x99c3e08471093d))) (q (q (w 0x83c05782eb05ce 0xa141d083290082 0x23c2fc4041807a 0x176104805c815f) (w 0x1284276815d1191 0xa6c0e8897e81cf 0x3d401d80e301ce 0x742057c209015e)) (q (w 0x3340f581ed11d2 0x1c1400480430216 0x10e1cb820901ce 0x2cc0f6815b01ad) (w 0x1740578043012e 0xf414283a10412 0x56c0f640418082 0xf402084da8087))))) (q (q (q (q (w 0x15240d081fc80bb 0x152a057c4cf0a36 0x1fe4291410b846e 0x156406580af0216) (w 0x15e2057c1d50912 0xe8426780af109a 0x10601e804100ba 0x15642cf87891355)) (q (w 0x133c33b85b680bb 0x20ac2688332815f 0x159c057819d0346 0xe84302855900ba) (w 0x1743d2855880bb 0x20aa02ec03d0082 0x85c08a40af88f2 0x2ac22a81168197))) (q (q (w 0x8cc10b813b0196 0x133c0578251046a 0x156426788410ab2 0x167c02e85790b6e) (w 0xf61d0803d0082 0x26d41f3820f0c1d 0x1564217842d0b2a 0xe7c1c54041873e)) (q (w 0x133c34e8559085e 0x6844f6851e80bb 0x1564217804100ba 0xf2020c03d073e) (w 0x75c0c4405d9266 0x2be26782530157 0x1fc42d7813f0311 0x32e2ac83710ace)))) (q (q (q (w 0x12042d7846d0b69 0x7640c5410b890a 0x4ee116816d0ab2 0x4ec2b7896d0a31) (w 0x16408c811701c6 0x22c42e2413b8ab2 0x120427684ad0b9e 0x183c24f8999090a)) (q (w 0x4ec11887ab06e2 0x68c0ce84cf1056 0x10402e80cb0342 0x25ea09dc559007a) (w 0xf541e284e50826 0xe7c30784ed07ce 0x16cc291820f06e2 0x32c0d081a3033a))) (q (q (w 0x4ec2ac803d00ba 0x99a02ec03d06c6 0x7c43d440cb818a 0x17602e85b68277) (w 0x22ba0c4c47b1055 0x1e8c34d418b83ee 0x3141ea41d19312 0x16bc34d81d10826)) (q (w 0x8f40e98503027e 0x84c118802d01ee 0x684291882b033e 0x62c0ce81a30b66) (w 0x1564499856708f6 0xf4020805d0912 0x17426785670c8a 0x67e26b83d4805b)))))) (q (q (q (q (q (w 0x21a42d984110e25 0x16d423a882b033e 0xb5c1188489099e 0x74e2ac80590462) (w 0x20ac23a84d90b69 0xf4020805d005a 0x156416b819e83af 0x3e420989e4833f)) (q (w 0x67c26c824307aa 0x12241cf85b303ae 0xb40e9881500b2 0xf4020805d1266) (w 0x97a016c559099e 0x1564217859d121a 0x42c2d94041873e 0x20ac057819d0346))) (q (q (w 0x176499855904be 0x17425283210b69 0xd8c1b885790ace 0x1f52020c0410b6e) (w 0x10401e405d86e2 0x10bc0c44041805a 0x13ca057c9330ace 0x159c322893300b2)) (q (w 0x156405784cf0af2 0x3e6217882a815f 0x1642178215022d 0x68c0e885b28217) (w 0x16d4062810b033a 0x3e423b84750b5e 0x8dc435854b0a46 0x24cc02c842f0462)))) (q (q (q (w 0x11dc09d85ae818b 0x93c05d893301f2 0x15642678579018a 0xf40168041015e) (w 0x61c10c81168083 0xbd406540af897e 0x13943cf85231306 0x104c057819d0342)) (q (w 0x16427988150b66 0x15e425289330b6a 0xf401680410666 0xb62d68559099e) (w 0x8aa01ec4c90fc9 0x6e44ca40418f0e 0x3162668814815f 0xf6a065c3c1124d))) (q (q (w 0x211207cc16702b2 0x1d942df410b829a 0x16a42d5413b8ad2 0x71c28741898ba6) (w 0x10e02180de833f 0x12420d0c20f11cd 0x121c2ec41d186ae 0x75e04c80e083a7)) (q (w 0x192c2d1847f0b89 0x117c049846083b3 0x32e38280ca8127 0x1d020efc3f51275) (w 0x10a0fec4130f22 0xb42c14043840a 0x85618684f4805b 0x249a10cc4590939))))) (q (q (q (q (w 0x82c37042218ebe 0x82c4544233848a 0x97e10588b6847b 0xa162c880591271) (w 0x11ec2b3429b8af2 0xd541a942d78b6e 0xbae37e802c85cf 0x15e438487291271)) (q (w 0xbae016855905d6 0xb42ac811f0535 0x47e016820b05d6 0x97e08f825f0059) (w 0x47e08f82410059 0xbae2d986870e89 0x16b431c89b510f2 0x95c0ce83a10c1e))) (q (q (w 0x1bc408f825702c6 0xb42ac825f0416 0x97e23c859c823f 0x16ca186c92903d9) (w 0x32406e43218996 0x1a0c00180070212 0xf14205846f02f6 0x23c40b482c505ca)) (q (w 0x1f7436f888109ca 0x136a084c39f0826 0xb41058709073e 0xb8c1754329823e) (w 0xc8412085b30a46 0x22a40db88a9033a 0xb4378820b0652 0x13ec02782a685c7)))) (q (q (q (w 0x1bc4105839f077e 0x1564214842d0846 0x22a4084825685d7 0x16c44e1820b036e) (w 0xb8c17585590852 0x4262d6802d023e 0xb8e115862301dd 0x1c242bc899b1271)) (q (w 0x16ba175c2011152 0x131c2db4329885a 0x6dc1758558865f 0xbae01686f10212) (w 0xd8e2d985fb0a45 0x7b21c4c0e706aa 0x58c0ab88bf019e 0xe2412088a904b2))) (q (q (w 0x1bc434586f10402 0x167c175802d0212 0xb62d6811f073e 0x33e2bc84a50b69) (w 0x167a084c7d10e39 0x14ec1cf84f7014a 0xb410182590246 0x47e12283a30306)) (q (w 0x80609181b504b5 0x1a4c2d342eb848a 0xbae17585210bf6 0x80610080a509ed) (w 0x914100824505d5 0xe8c0c1802d1182 0x60c016811f0a76 0x232208fc39f0746))))))) (q (q (q (q (q (q (w 0x8060a583ef1276 0x167a175c91b04b1 0x15e21c4c5b708f2 0x14ea1c5c54b0dce) (w 0x167c1c583a5814a 0xbae1758256877f 0xe8c1df824103fe 0x60c016839f023e)) (q (w 0x6ec099411f8746 0x9621dfc25904ae 0x47c2c1443b83fe 0x115602c8780823f) (w 0x11b629b83610b39 0xbaa252c78f0b65 0x7fc1d18183005a 0xbac120829a85d7))) (q (q (w 0x10bc3f385948537 0xbae4da89cd085a 0x1452216c3610afd 0x11b416d852f06c2) (w 0x177216dc3a70752 0xe1c25084b90d0e 0x21e41d583a906aa 0x48c0ce81b702c6)) (q (w 0xb40ff825904ae 0xa6c12283a30306 0x47e08f858305d6 0x14ca14dc0850135) (w 0x24cc2c742eb885a 0x12d639f85b2885b 0xea423682d90bb9 0x163a268c3a3074e)))) (q (q (q (w 0x120c2d7425f84be 0xd6429f44d78b3e 0x169c23c85d089b3 0x1664282859489e7) (w 0x162227ac5370b3a 0x9143f144fb8e7e 0xcb41fc83828a07 0x164228dc93b09da)) (q (w 0x104c478454990b6 0x159600786b68abb 0x163e2e784750ba1 0x15da2d1c179081d) (w 0x16432c45a992ea 0xd0c22f45ab827a 0x11a22e2c46b09da 0x92408f45d38296))) (q (q (w 0x170c24185a68bb3 0x17ee1ac853a8bf3 0x185e2d784770b6d 0x1aa20d2c1830349) (w 0xfbc084461f83aa 0x192e04588fe8213 0x10da32ac4790ca9 0x10ac0e94437898a)) (q (w 0x11ee23d84d283a7 0x39a269c26312dd 0x10bc02940e7840e 0x806103820080a7) (w 0x10da32cc4c7091d 0x98c1834437883e 0x148423c852e860f 0x19de0da88c48a43))))) (q (q (q (q (w 0x14ca343c1ff0619 0x16ba2a0c541094e 0x50c312469b84da 0x1b860e280088d53) (w 0x15de2bb83570af5 0x145c2e1842b0b31 0x16964b585a48a2f 0x16c2245c3570915)) (q (w 0x10da373c5af084a 0x6a43fe4437833a 0x109c2ca46f983fe 0x15de2bb857e8dfb) (w 0x129e2bd84a70b75 0x25822ddc2410875 0x7ec447470180b6 0x1c4e0fd85048e13))) (q (q (w 0x179e0e285e70f91 0xd40a188770f79 0x1c560e38173045e 0x35a3a2c807045d) (w 0x118a3aac097023a 0x10cc12943138626 0x23e2219c4c30756 0x6b447e4771835a)) (q (w 0xa2414680dc8efb 0xa3637e85c08513 0x17061fb86bf052d 0xa34212842b0b2d) (w 0x4e609c8944851b 0x852212c08f11d5 0x17bc10e4215861e 0x53c412430f849e)))) (q (q (q (w 0x1bf60af81988bdf 0x1d1e13084170e8d 0x1f2a3bdc55f0ef5 0x11bc18943f987f2) (w 0x1e1e18a84648627 0x14c412947898392 0x1e960b986908f23 0x15823e4c4130e81)) (q (w 0x10842e447d18cda 0x28c37947dd935e 0x159c291853b0fc7 0x165c0b7851e8fcb) (w 0x1fe60fc866882df 0x201e2d884270b21 0x20ae02f81c90011 0x161a285c2b10a15))) (q (q (w 0x1562417c5810856 0x6740dd81b102de 0x20d6158883482df 0x2106002808b13ed) (w 0x165a422c3f50f95 0x130c2cbc9af0fba 0x2136372852e8fbb 0x21ae2ca84850ac5)) (q (w 0x16b2079c0f30985 0x2ec4984877896a 0x20fa458c02d1157 0xe6c45848b78f56) (w 0x22fe0d580749163 0x14ec26188b105ad 0xccc2a582370dd2 0xe6c2d685b70426)))))) (q (q (q (q (q (w 0x250a462c5b1084e 0x16b42db82130666 0x23262d884270736 0x17f41ef85ab0ab1) (w 0xfa425a4427884e 0x11dc2d78273084e 0x23143c988c905ae 0x16dc2c185ad0b62)) (q (w 0xe1c1cd863d0b22 0x11de209879e884f 0xf0415b87a70731 0xe6c2d645ab8f5a) (w 0x1e7e13087e08bfb 0x1eb620989790d55 0x84c1c38591096a 0xb23f0c3a30f3e))) (q (q (w 0x11dc3ac887d035a 0x16442c184b50746 0x1f841cb839504ce 0xe5621383870bfa) (w 0x109e26584cf0b11 0x16b21cac7d50729 0x131c2ce47e1865e 0xf5c47048c58b26)) (q (w 0xc4c0e6808b06a6 0x6c428583990d86 0xa142ac48e78736 0x1192142c21311ce) (w 0xa141e1883d1082 0xa161cd879f0426 0x5bc0d8802d0fc9 0xc941cc850b0376)))) (q (q (q (w 0x5be1cd8395050a 0xc9418988410399 0x5bc2d588350732 0x5be1cd879f0426) (w 0xe1c142c8770b21 0x118a0b7c16f0736 0x30404587e70956 0x9cc1a983df002a)) (q (w 0xfa61cd802d07d2 0x1f962c882d71191 0xa143f3c1b708ed 0xe1c0b787e50f26) (w 0xf0a0b7c39b072a 0x142c1cc86c30df2 0x1762285c39b0362 0x1564361c5ad0fc2))) (q (q (w 0x142e1cd850b0fcb 0x7fc0ae889d0fc9 0xe6418381bb1102 0x142c41a84130d56) (w 0x13442d641bb8736 0xe1c0dd828489a3 0x6ee0b7839b072a 0x6ec0b782450d25)) (q (w 0x1f9c3c9450b872a 0x134631c84d08d27 0x6ec122878b0a16 0xe541c3839b02de) (w 0xda430e416f8faa 0xda63ac85808377 0x1ce21cac83505d1 0x6ec2db85ad098e))))) (q (q (q (q (w 0x18541d3450b82de 0xdac2d6838706aa 0x12d239cc16f0a16 0x16442d687390dba) (w 0x5bc285836b070e 0x1ca40d2818682df 0x149c09f8518830f 0x161c3388560834b)) (q (w 0x3b43fb44b590ca 0x164c23683688a17 0x19c60a9881a86d3 0x1a5239cc0eb0011) (w 0x2fc35b46958c0e 0xec39c475982aa 0x130a3c5c90f0fae 0x18842b047e58ad6))) (q (q (w 0x1492310c8650b0e 0x14962b4853d0fc6 0x1ada126c5310499 0x1f8e4aa814b069a) (w 0xf823f3c1471365 0x142a3fbc27902a6 0x14da39cc0ed0e72 0x150a40dc56307fe)) (q (w 0x219a420c56f10ba 0x2326127819d0462 0xc96192833112a9 0x1ad2473c3a70b25) (w 0x1cfc2be43318662 0x23e60b7857891d7 0x15fc263866b08ed 0x1b2c3c9466b8af6)))) (q (q (q (w 0x23fe01b860691fb 0x94c0ce83eb0e15 0x16dc2c185ad03ee 0x1c2e1cd863d070e) (w 0xe1c2d9879b0b59 0x1c2c1cd85910c7a 0x1e7c3f9470b8ace 0xf0c3d383990562)) (q (w 0xe6c142839b0e16 0xe6c2d54285870e 0xf439f85be8b57 0x1c2e4d08568807b) (w 0xc1c15081b30e01 0x6ce20986ab0c52 0xa84019803900e9 0x2204205813502d2))) (q (q (w 0x6cc0dc821f005a 0x227c1cc83070626 0x1e7c20988350d56 0x7dc46482528067) (w 0x16ca03ac5b702ea 0xe1c03a8559007a 0x1644019870b0c7a 0xe6c14288f9070e)) (q (w 0xe1c01984fa807b 0x23e401e85850b02 0x244a019c39b050a 0x1ce40a987f707e2) (w 0x217429e403d8486 0xb4c1d485ac80eb 0xe1c1fb81ad0892 0x164431e88770367)))))))) (q (q (q (q (q (q (q (w 0xe1c01983930f26 0x159c42e853a850b 0x156401683690543 0xcc1c98387050a) (w 0xa1627a85928067 0xda612085131279 0x239a1d4c6e50a31 0xfc62c988c508da)) (q (w 0x151a27ac2db0b59 0x1a3403a84fb898e 0x22a40f884f50c82 0x164402c82c289eb) (w 0x9a40cc85590d4e 0x1e841ef82d300e6 0x4cc12a83eb02b2 0x90432d8241077e))) (q (q (w 0xcc1c384d10736 0x134212ac39b11f2 0x1e9c1cc82b10fe6 0x1e7c1c382550786) (w 0x6a411e42558736 0x23e40198255005a 0xe6c0d942558736 0x1a3427d853c8367)) (q (w 0x41c0df81b30c82 0x6c42b581f104b6 0x1e4c1cd803d0c5e 0x23e4019824104aa) (w 0xfa40db864e807b 0x6c63cc810708ba 0x15ac1f881b709e9 0x48c08381b1037e)))) (q (q (q (w 0xe1c01e85590cb6 0x90412a87930736 0x149201ec8f90066 0x196c09183f105b6) (w 0xe6c1c3803d0c72 0x23e4019824104aa 0xcc47c82550e0e 0x104c44f86aa807b)) (q (w 0x5d40d488668363 0x192c4fb41b38482 0xda41c282e1062a 0x95612083130456) (w 0xd415b82ff00f1 0x242407780310816 0xb6e3cf82410a02 0xbfe22c8403127d))) (q (q (w 0xe6415682b7080d 0x59416d43bf8f4e 0xbfc09981b51152 0x90412a81cb0cb6) (w 0xb41cd83bf0f3e 0x1e7c2d581b10366 0xe6c47c80330482 0x41c32d4255807a)) (q (w 0x57400d41078482 0x117c1a0834d052e 0x1ac17f87410956 0x3fc0918501060a) (w 0x181c32d82750042 0x1e4c1cb839b020e 0x6cc12087b50d26 0x23e4019803d04aa))))) (q (q (q (q (w 0xce19583308043 0x24ea01ec42713c5 0x16b207fc3f51166 0x57c0b2807f007a) (w 0xf0c09a83ef1276 0x3fc35a834108be 0xe6425882b10572 0x11ac1c380331092)) (q (w 0xdc435a40338736 0xce010846b0066 0x87c35a83410c21 0xe6425882ad0816) (w 0x1cf41cd846b1092 0x8423588f90066 0xadc1b286b48067 0x11ac47c8033127e))) (q (q (w 0x8423588fd0042 0x1f5c288890e8043 0xce3c486eb095e 0xf63eb803b121d) (w 0x54438a876d0d6d 0x188c25787e281ff 0x2f40774107838e 0x3fc08386950ece)) (q (w 0xf0c01940bd8eb2 0xce01088f9017a 0x243c01e888302f9 0x71c01982430f16) (w 0x23aa019c02111f2 0xcc1c3879f0f5a 0x5bc1cd857b0aea 0x240c22e8352817b)))) (q (q (q (w 0x7c40fd85330176 0x19ac1ca879d0e82 0xe6c2bf80210826 0xe5c3c988eb02de) (w 0x15cc1cd857b017a 0xcc0b783870aea 0x5e43b686c08177 0xe6415b82ad0816)) (q (w 0x2f61cd8021064a 0x1e2c05f81490d6d 0xcc05d80bd0486 0xbac1d340bb8042) (w 0x131c08f85591156 0x9241c3839b0af6 0x5bc01080bb0afe 0x1e2c05f868681ff))) (q (q (w 0x3fc1208033017a 0x23f2019c0210176 0x91c42440bb88d6 0x2ec1cd86b50656) (w 0x7aa05dc03308d6 0x255410384ed0686 0xf0a05ec46b038e 0x6a42e2876d0c12)) (q (w 0x17642ac88a10df2 0xd942bd82b70996 0x1b743a9857d0376 0x11ac05e80bb0406) (w 0x860b780210066 0xce0a1887303d9 0x79c004800f0335 0x3c49040bb838a)))))) (q (q (q (q (q (w 0x134c1f987c2817b 0x99a083c37901ff 0x4d639984190efe 0x4d435784190e65) (w 0x1e0c17b4107820e 0x5be37e8558826b 0x1cb2083c135020d 0x14e419d41358f46)) (q (w 0x80e134833c8377 0x3fa12ac13f03c1 0x3fe1c8861d0d5e 0x652156c9390af1) (w 0x2ac44742b182ba 0xbc431340ab8346 0x6743fe8558856f 0x13408c42b983e2))) (q (q (w 0x205415c824e85b7 0x57c46542b984a2 0xc00380c285ff 0xcc6238872a864b) (w 0x4ac1a1c6e30771 0xe6636f83c4872b 0x18721d3c4230db5 0x17c21dfc3ad07f2)) (q (w 0x5cc01943e9829e 0x269403280088067 0x714044822e87e3 0x108e0a883e087f3) (w 0x5ba08fc11f0b09 0x11220b7c04d00b2 0x682213c3f510c2 0xbc43f944ab8f82)))) (q (q (q (w 0x1f3a257c26104ca 0x41c2db44b1931a 0x160c26685b30992 0xecc35a44c78c2a) (w 0x11c424d4427884e 0x1af2220c44105ca 0x14c43e8449b87ea 0x13461c8878c8993)) (q (w 0x1d22269c1f51281 0xf9c39244f585ee 0x1406275822c89f7 0x18d438e87c5078d) (w 0xcc427a451187ea 0x126e24d84a08663 0x126a27ac4c70985 0x1dfc172449b87ea))) (q (q (w 0x252429e449b8936 0x144e26385850ad2 0x1d0228cc413113d 0x130a155c4070556) (w 0x144424d884510d6 0x1f141464525898e 0x149624d85110a4a 0x14943e287d50b35)) (q (w 0x97c261449b8936 0x149610388b884bf 0xf62299c39d0b21 0x17c21ecc725050e) (w 0xf5c143827b0026 0x15ce097889087af 0x258a2c0c29d0815 0x51c491459b81d6))))) (q (q (q (q (w 0x5d41ce83c1055e 0x171642588bc8b57 0x128230ac7470d5d 0x185424f46278e6e) (w 0x18be0ec84c28c2b 0x46231ec2ef088d 0x8fc116416f82de 0x55c4d4849c847f)) (q (w 0x4c13d464182be 0x1a1e01683828cd7 0xb2349c3ef0c69 0x11a44184695825a) (w 0x1f042764469828e 0x1af629c811889db 0x1b6e08b804d0be1 0xf720a9c1531349))) (q (q (w 0x51c0cc84490592 0x19aa164c1ad07d6 0x209c0cc83dd050e 0x144237cc3eb028e) (w 0x104c25c88690aae 0xf1c1e283eb0c1a 0x1c2e0fb86d88c1b 0x1a8423180c710e9)) (q (w 0x11942128316818f 0x111432787a28e4b 0x18d4231815f0646 0x1cae23583f51276) (w 0x18fc0cc86d30cd5 0x20e408d473391b2 0x1cde264824e8237 0x196a39ec24909e9)))) (q (q (q (w 0xf04157473f848a 0x1d2630084c28e8f 0x22720c6c18d044d 0x89e0a181a903fe) (w 0x50c0f884c71301 0x1d4e1138589119a 0x5d42e485970ef1 0x173c37e80670ea6)) (q (w 0x131c01981c50012 0x1adc2c788cd044e 0x7bc46682070286 0xb6c37e40338286) (w 0x79601981e50142 0x16223a9c14303d2 0x6740d484c704a2 0x8c43a981e7032a))) (q (q (w 0xd405d47538066 0x8b405dc1e70336 0xcc3a9c7530452 0x1d9e30084f48eb3) (w 0x5d40f289250e91 0x1d263ac84c7043e 0x5443fd83c30da1 0x1dfe0b981750f7a)) (q (w 0x128c2c786490e91 0xcc0f2877f0b9e 0x19263ac81750b92 0x19240c8818f1139) (w 0x20da0c7c75903ca 0xcc0b981e50322 0x6a42e987668c93 0x128c1e3858f0332))))))) (q (q (q (q (q (q (w 0xcc0f2877f0b9e 0x1d6432481750b92 0x240c684f48c93 0x19240a8814f0c02) (w 0x128c2c78173031e 0xcc0f2877f0b9e 0x6363ac81750b92 0x24443bf83f90011)) (q (w 0x173a0c7c1e50066 0x163e2e4818f0ef2 0xf840f482771075 0x163c2cb860102a2) (w 0xcc0c781e5078e 0xfe405e80088b1f 0x163a05ec03302ea 0x169c23f80bd098e))) (q (q (w 0x63c2e780330eda 0xcc41d88f6817b 0x87c0c9418f83ca 0x3c0f481a909e2) (w 0x794019818f002a 0xef205ec0bd031a 0x5cc3a9418d8946 0xcf2019c033017a)) (q (w 0xba43e240bd9072 0x64e1478308831f 0xc420f2c47d0b69 0xa3e19e833f0636) (w 0xc2614f8177081d 0x7d408a82170d8d 0x17640e743118146 0xcfe1ff853a8637)))) (q (q (q (w 0x5d40cb81570be1 0x103e42d8558877b 0x7b2251c04d0779 0x73c43981570176) (w 0x20cc114881d1216 0x2ee06783d502ea 0x16c41883c51111 0xef40ba81ab00c6)) (q (w 0x220440785b289e3 0x5d425d819502ba 0x148c11881b30b06 0x33c1ea80bb09e2) (w 0x12ec05d82310cc6 0x33c1ea81b30b06 0x23e04789f48177 0x33c12081ff0f8d))) (q (q (w 0x169e44785b28b1f 0x7c40af81671102 0x37403880da8b93 0x12fc275874480e3) (w 0xdec3ed46498346 0x104c4ef437586ea 0xb0414c840b0822 0xb061ea84bf0976)) (q (w 0x68c2d983990cf1 0x12ec2fb437b833a 0x12ec227866e8733 0x24cc2cf444f83ba) (w 0x16bc09f885b08f6 0x16dc434840301f2 0x2ec2ac80a3041a 0x33c105853b0482))))) (q (q (q (q (w 0x7fe0ff856707aa 0x164499844f0b3d 0x12f405181f90232 0x113e05d85590b6a) (w 0x14ec09485d50a45 0x2ec2ac84bf089e 0x964454819d02da 0x159c067824103fe)) (q (w 0x183c051853a8253 0x6d4291881712a2 0x22a405d855902c6 0x16dc2b380cf03fe) (w 0x28418641298252 0x16b4097852312a2 0x7fc12c81290bb2 0x90405d85590976))) (q (q (w 0xb742994129819e 0x104420985b30872 0x12fc25d89090816 0x33c120812907aa) (w 0x904093843a83ff 0xc6c2d681ff0f8e 0x2ec2ac84bb033a 0x90409488330452)) (q (w 0x163a0ffc523019e 0x6d40ff41298252 0x4a606781291152 0x14ec06b812b0059) (w 0x15642d981bd07fe 0x4a42c185670176 0xaac2ab8440837b 0x12e4456860d10d2)))) (q (q (q (w 0x2140b081bd0826 0x33c1ea81cf0c96 0xe7c37a859e837b 0x7fc408859083ff) (w 0x159c05d8559097e 0x6f411580e3033a 0x57c06787c702da 0x16416c82c0837b)) (q (w 0x6f20ffc0bb0ab2 0x160c25d819d0d3a 0xe7401641bd8252 0x78422881d30b22) (w 0x83c307859f1072 0x22042d9874f0a76 0x160c1ea84bd0976 0x156409f81bd0252))) (q (q (w 0xb062da85670176 0xb6625e80a30cc1 0x12fc0f08451079d 0xb20f0c13f097a) (w 0x14ec0f088390736 0x160c16083e305b2 0x2ec2ac813f0252 0x175a09fc5b50ace)) (q (w 0x18f43a041e18976 0x169c20984e505ea 0x16dc0fb81e10a46 0xf541e483c5027e) (w 0x4a42c180bb0ab2 0xcfa09fc1bd0ace 0x160c05d8559005a 0x78609483a30ace)))))) (q (q (q (q (q (w 0x14cc160c83910b5 0x16b405d85590736 0x1b7c2d941e183c2 0xf5409f85af03c2) (w 0xdfc343413f837a 0x2ec1bb837d06e2 0x78605d802c837b 0x148c09583bf12e5)) (q (w 0xf8c25d81a310b2 0x15641ce85910942 0x6f424f81e10176 0x4a42c1813f0412) (w 0xb643e285b285b3 0x9420dec3d5037a 0x21a40bc823106f6 0xf14326875f0012))) (q (q (w 0x160c05d85590976 0x33c0de82050252 0xb661ea8413027e 0x784268839d0f91) (w 0x7860de83d505b2 0x16cc1ce89870e81 0xe743af827a85b3 0xb642d786ef0736)) (q (w 0x2ec2ac87db04ca 0x8142db81290b06 0xf540de81e1027e 0x4fc102822085b3) (w 0x88445385ae8443 0xe741cd87410822 0x160c0f085b30b6e 0x6f405d85590252)))) (q (q (q (w 0xb416c826107aa 0x28442d41bd8176 0xf14381802d0a66 0x4fc05d8559037a) (w 0x223c0f8894a837b 0x2402c81190142 0x160c02c8649038a 0x33c05d85590252)) (q (w 0x7fc2fe41e1827e 0x2942cf81e102f2 0x33c1ea80590232 0x160c0d181bd0a76) (w 0x78605d85590252 0x7fe1e285c90f51 0x2ec2ac829f0b46 0x4a42c180cf027e))) (q (q (w 0x7144f5422187aa 0xb66103871903da 0x4fc16c87090b6d 0x160c0de853b019e) (w 0x88405d85590252 0xcea067c1e10b22 0xeac15482df042a 0x28425e84bb0d92)) (q (w 0x1541ce85ad06b2 0x2842cf811900ae 0x7842c880cf1266 0x14ec05d85590b6a) (w 0x14742c84055837a 0x156402780590a46 0x1542d984130176 0x33e3dd805787aa))))) (q (q (q (q (w 0xe7c45681ff0555 0x160c09f80bb0ab2 0x1542d984130252 0x167a02ac0cf07aa) (w 0x14ec02b80550f02 0x13344074055837a 0xd1c48f868680af 0x33e02a84c28177)) (q (w 0x131c0d681d90c02 0x264c32383c70ba6 0x23940f381c70be2 0x4a60f186e1017e) (w 0x1cc209fc4f70ab1 0x4fc0da81b9098e 0x764149816b00aa 0x2840e3829307be))) (q (q (w 0x5c00580bf03ce 0x246437081e30252 0x76427a41bd83c6 0x22a40b1862683c3) (w 0x1c840f041ff8482 0x26cc1e24215878e 0x105c25c821f0812 0x85430a847104ce)) (q (w 0x41c0ff8559136a 0x5c05f81e70c3a 0x71c02a839d03c6 0x8560de81290dc2) (w 0x2fc0ec8055108d 0x4fa110c1c70dc2 0x28426388a9036a 0x886110812903c6)))) (q (q (q (w 0x245c23886a109e9 0x1540ec83c50fb2 0x8840f181bd0742 0x85437080bf038e) (w 0x156c20a818e837b 0x71c1e28129037a 0x1b8405f83a10442 0x26cc0948559042a)) (q (w 0x4a6370801703ce 0x274c0c7c05509e9 0x21141a381d8837b 0x14b40c68526842b) (w 0x6e408c804f0a52 0x106417a844a831b 0xa5406886ad0056 0x8540c6402b82d6))) (q (q (w 0x119c01581ad0ab2 0x6fc1fa8845093a 0xc0f380a1038e 0xf1c42981e30252) (w 0x2022015c1e7038e 0x102c1e2829d05d2 0xac0bc86790826 0xae0f18129038e)) (q (w 0x3461b287c10185 0x1e1205dc2650175 0x124c34389bb04ca 0x5cc0f3819a831b) (w 0x156405082db0252 0x8864e980ce842b 0xc06882610175 0x130c0f285ae8177)))))))))) (q (q (q (q (w 0x58c45484c700aa 0x8544da81c70f9a 0x2ec0f184a10056 0x71409482150306) (w 0x2ee1a883e08057 0x34643c88f30b79 0x78e016839f0185 0xac1ce800309ce)) (q (w 0x7960e281e70252 0x79410f84e103c5 0x4a4015839d0006 0x5d4204402b838a) (w 0x71632580088253 0x1762010c39f0041 0x1b742ac85ad0642 0x89c2ac86c3044e))) (q (q (w 0x8563d587bc83cb 0xeaa113c45903dd 0x1abc25042a988da 0xb6e1a4885485b3) (w 0x79216fc15904ad 0xac0f642f58a66 0x6400b86b6861b 0x4600885648637)) (q (w 0x21fa190c7090b39 0x164324433f931a 0xc3618681e88693 0xc321b8c4bb0c89) (w 0x8520a4c149040e 0xd344b142158296 0x7121bbc3c30da2 0x5f41fc403d807a)))) (q (q (q (w 0x1b441e1800902a2 0x1ef20e2c3d50ff6 0x1c1bb83d50296 0x24443de81eb038a) (w 0x93c2c141c587aa 0xdde12081eb8976 0xf54487837b8462 0x258a1dfc1c503e2)) (q (w 0x7140be815f1006 0xf5400880050006 0xdda1dfc3bf017e 0xefc01e823103e2) (w 0xf5436081c507aa 0x29425e833a807b 0xf601e8332838b 0x117a1bbc1e5098d))) (w 0x1b7424d43bf88d6 0x105601088ec87f3 0x8fc377023d 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224852074258438),(8,1094477526070321287),(16,16309264599),(21,1121499123834839191),(22,15033811097),(25,1080966727188471920),(27,96768768655499),(30,128655142830203),(32,846779546228940855),(33,972878135564640406),(41,355820107844632593),(42,1982587),(43,62126769537041),(46,136905506873497),(53,113261375783055),(54,117659959230615),(56,65288783350142316842197135),(58,8264825944947099623471),(64,65289816507427531120648328),(71,98416760938639),(73,1099011914909302966),(85,4390834039735837974575),(87,132506654990481),(93,1040455773166289047),(94,7896026183556961853510),(98,62126769537071),(99,73753441077988638246527154),(101,73450914551752541345341593),(103,133049497862254),(104,1080987069696835665),(115,136903694696631),(116,3959660558),(118,846779546028187787),(120,12483526811),(121,74961001694390886280839246),(124,15503999161),(127,136905372737757),(131,16712081633),(132,136904701657303),(133,127008761372807),(141,117659958198286),(143,1008911881928704047),(148,1062978719843836079),(154,9187573055922724569288),(156,4543804506497560939118584090755216),(157,74961665777177539824697440),(159,11678122006),(164,136901748514951),(169,1040445325121503367),(183,101715966287894),(184,3910943956098768789514),(195,72543150100206419492331562),(196,136355683942519),(197,544988885588303920),(198,338961119039789052106358838853116840231064),(199,133053792829550),(201,8855446081008154804368),(207,8966171565502290649262),(208,136905372663961),(210,8486322008206566809616),(215,1013416031648342161),(216,132506923368636),(217,129205569806511),(221,64684246648837511576215634),(222,133053792763991),(225,4206118886174890491922),(226,553991138517336089),(232,38690090871215908446724152),(233,3800470679781707800623),(235,65289853400915678606860424),(236,133056343752823),(239,136905507086520),(240,8929260077250348269678),(241,8265073685812391067782),(242,15033966775),(245,105561371148344),(254,132506923581646),(255,1121520015226921144),(256,136904701329591),(257,896281202939060246),(266,73450766779624520398938172),(268,9187573050975391776947),(272,133049497796695),(275,9039999095633983357078),(281,12953297049),(286,106115422879897),(287,869297543829495962),(294,74960116115567355575631920),(298,4353895502396998934550),(303,74961296950382456690557006),(309,824242854582960266),(312,7674777890850203615367),(322,614090803521236687583271567416),(324,7416487435122425118868),(325,9039999101135031689382),(326,128658297176175),(327,102158585702495751690698770),(328,136903225057464),(333,116560246276245),(336,100065759322159),(339,12214525966),(340,74961001559282895781757006),(341,1062978719844016334),(342,12483526670),(343,1058470171071824010),(344,128104917229738),(346,53198639723788536736989320),(347,1121528813870391501),(348,8523219991161949659196),(352,117659958632495),(356,1085494518957596847),(357,941366133386502310),(362,72846451533820896844718136),(363,16644489335),(364,1121523865665241272),(365,1035947224662728838),(367,106115489988775),(368,10470252679),(369,846779546229506194),(370,132505379938511),(371,968389381894357081),(372,132506923507916),(373,9150422813660022513722),(378,12953509966),(379,132506252378321),(383,1089973376687415471),(385,1080981022584717456),(386,1080987069898670224),(387,1008923428546789520),(388,1058470171138973835),(390,1121499123901980838),(391,453131393819600686969470279706),(392,553978492254347289),(393,133605092925618),(397,1094484123408851079),(399,2474751112922487190193693381771308),(400,74961001383615020375859225),(402,117657945956491),(404,15435948079),(406,133605831155925),(407,16644055137),(408,9187564045975429062872),(409,15704998011),(415,1085491219483164848),(417,8302025739450220544153),(420,56523849661879036393562159),(430,576496490189856797),(431,837770698042949747),(433,131951059804248),(434,136903762043084),(435,486447590205251631),(436,869297544366358674),(440,554009278982619191),(442,9150675060877478797465),(445,103916399190072),(452,16644751479),(453,12483526678),(454,418880950270230556),(458,8302025739450220486801),(460,554004880936075311),(466,10201260055),(467,549504033309073455),(468,819734302320672794),(478,129205167054990),(479,136905506963666),(490,16242262139),(491,4766938253770728806273945974562991),(492,8560329705974331482318),(500,8670811988390866698375),(504,7637740269920173834383),(508,136905372663886),(511,508942495712141337),(518,1121529913650462902),(519,11677589526),(522,134156727894237),(529,1040455772025577647),(530,133605830647955),(531,136905574195425),(534,13825130574),(537,316949526648496158049571446840),(538,38689795678274733222780945),(539,797203662082244711),(553,136905507004609),(554,47834057793561),(564,127008761045162),(566,9150512885652569923662),(571,132506923376816),(573,544983387358937113),(581,4464634545523806445655),(582,38690090871222506590363704),(593,129205167054863),(594,131947905613903),(595,1053965470590263392),(596,1837536275583549498),(597,136905372565657),(599,16175079629),(600,1085496717913784524),(602,569514684835354519770178641962),(611,1572993),(612,1116998272919207993),(617,4243043903368260165654),(618,1117010367815278650),(619,15436791927),(620,8486186877131357364311),(621,117660227911836),(622,26374209580),(623,73146875099735434166681735),(625,1783493080055103546),(626,132506923434160),(627,846779546028261515),(629,1269774),(630,1121529911569744025),(631,842269899086766219),(632,1090000314990715025),(633,1117024663345487984),(634,105561304514670),(635,9664061462),(636,3252563),(637,75264524642109967228846280),(638,130307833077937),(639,132506990739623),(640,103366643761166),(641,106115221397649),(642,4464621029226963206169),(643,436896997308817433),(644,53330676514872),(645,73449180359629785277874310),(646,8892344074404401250457),(647,1053945679448522926),(648,136905372786904),(649,8265006136216093720636),(651,131956832059503),(652,1085496716839944380),(653,75264598406567164418392216),(656,1117010364996706320),(658,136901480022191),(664,1116992773347090489),(665,1843278),(668,117659959230487),(672,1053944577587634200),(676,13824811030),(685,131956831797359),(686,1085496717980680366),(687,1080959577744744497),(693,136354878374007),(697,1013416031581241489),(699,9150593984536695742522),(704,1062978718434410635),(715,131957100494959),(717,73450582433783175621877915),(722,1053968771004096598),(724,1053959973032124502),(725,8966176092743968186543),(733,106115422937248),(736,596752388752168830615831494801),(738,8523413693231168610470),(741,1089999766509469807),(742,1117023007769755754),(745,127008761110705),(749,9150621011629736509529),(750,9150666047626010296409),(751,9150593986187708997784),(752,1094503917638443206),(753,119311441690777),(754,8855473062466563088465),(755,102816619348115),(756,12282380438),(757,576527830633816167),(758,6936818042712114741386),(759,70729798237272470224715911),(760,1058448728514674830),(761,828762948495417479),(762,8966203116540420317386),(764,1080990368768385136),(765,83569393999959),(767,136354878636151),(768,131957100691567),(769,136351656632407),(770,136353804632183),(771,1094477525801844870),(772,1062978716488294539),(773,3691192334),(776,136905506832562),(777,132506923581642),(778,1121530463406268600),(779,16644882551),(780,102814874558598),(781,86322065752122),(782,15101305032),(783,83568722632727),(784,69520835551190734189494319),(785,103366643826827),(786,1058448728581857446),(788,1062978718233223343),(789,1116998272918937664),(790,1117015865104982112),(791,8929260077246053302382),(792,136905506963634),(793,1094504467595583658),(794,136905507012824),(795,132505379938449),(796,136355549806721),(797,132504909906065),(799,132506654916783),(800,9187573050975660171441),(801,1040432130981970062),(803,106114617491598),(805,103366643605651),(807,132505715417264),(808,1080987070167130256),(809,4353823445353052291097),(810,4722911482202070384665),(811,126456051392551),(812,4464643554371925901368),(813,12953551008),(814,55616491363022193669849224),(815,4058576456033222402062),(818,806209208243904534),(819,1098999263947923512),(820,69823804902845401987997718),(821,963883583378350223),(822,1116998270905163831),(824,1040428282691068039),(825,129207784136843),(826,129207784038539),(827,106115154313361),(829,576496490391207965),(830,1089995916877168823),(831,1058448728581857422),(832,1695830),(833,134156593750236),(834,644075223075119146),(835,8265118743802991411374),(836,136355885498585),(837,1117024658647687255),(838,531455546046693401),(839,545000429789265945),(840,11745443982),(841,136905507004632),(842,106114550341785),(843,96218408689806),(844,977391632407462054),(845,126449676312647),(847,4353823445353052389401),(848,134155184119995),(849,8744553898448700424272),(850,905332938857906342),(851,128656685785135),(852,1058448729051627695),(853,16175169744),(855,136904298930380),(856,35667370430758769427669039),(857,58337607564875981765623830),(858,16712106200),(859,1094477526070509718),(860,1094477526070542490),(861,15839494205),(862,117659959230478),(863,116561923940489),(864,133603213631638),(866,72846451610415629306511504),(868,553996086655246361),(869,136905573982409),(870,1269782),(871,5838684185),(872,1094498968359362743),(873,127007620407462),(874,1099011915513651410),(875,133605831123122),(876,66524816048184),(877,1058448728514674714),(878,16712081601),(879,132506923622576),(880,842273747645841542),(881,123709622419609),(882,5301813265),(883,15705358447),(884,544988885588344857),(885,1099011914909311159),(886,4464621031976145264719),(887,15503999174),(888,12953264273),(889,5301780497),(890,5838921754),(891,136905506873557),(892,72846304045474638944665775),(893,132506655146167),(894,101716570980494),(895,70424282919606135317782607),(896,1058442681200550027),(898,12282175623),(899,106115422724249),(900,544997681681260569),(901,66524816048183),(902,8966176068551625236614),(903,106114617417881),(904,4464643520833666621462),(905,4464621029226963279897),(906,1094477526070583435),(907,130307900211400),(909,100617193570454),(910,136904701657304),(911,127008761127095),(912,136904701657271),(913,73450914556265487358607560),(914,8966135551000600527003),(915,1040455772629491847),(916,113259361722383),(917,136905507086514),(918,136905507045596),(919,3691200537),(921,4888640140242279998579472374038703),(922,495439944778072081),(923,74960485185570016955211836),(924,8965964399368870273158),(925,47832514355250),(926,67078129041473),(927,12953321629),(928,1062978719843991756),(929,133606502310101),(931,8966176092742692978826),(933,102816283967515),(934,66524816048153),(936,101167352135815),(938,55616380669045303061651592),(939,53332220182593),(941,576527829895405623),(942,1099011914909532372),(943,1040432681274515591),(944,128654538793103),(945,8892393607397393309752),(946,576527830633791543),(948,129757137608891),(949,5838921742),(950,118209782145162),(951,101167352135857),(952,132503433502859),(953,66526292623385),(954,134155184070813),(955,792729753094414482),(957,8855270416978824659009),(958,132503433502890),(963,1094498968694833299),(964,1094498968694874259),(965,8965964399369407144070),(967,62128917250127),(968,9150404799263593209904),(969,14832697501),(970,132506990354608),(971,1117025764334338265),(972,1085494518957662409),(975,123160135016604),(978,102816082411659),(979,133605831139541),(981,101713416036412),(983,968390481809039495),(984,1117015867454570701),(985,1094477526070608022),(987,103366643826710),(988,47834057613329),(989,1237006),(990,1094477526137757862),(991,8560329705974532849870),(992,136903761952921),(995,1089974476467519658),(997,136904768684215),(999,1085496718383653076),(1001,136905574113463),(1002,16712098008),(1003,1094478076094898330),(1005,9150675060877478756552),(1006,8855491110951678066806),(1007,67706967170390784600113296),(1008,16644833409),(1010,9150620988538381877358),(1011,136904701427887),(1012,1094477525197996179),(1013,1040455772629557383),(1014,1044962121035997319),(1015,127558852591793),(1016,136904701575321),(1017,132505379930312),(1018,1117025764602888380),(1019,1040455773166362759),(1020,69823804902845401920643094),(1021,116009685147786),(1022,1040432681274704047),(1023,4353949547791953354777),(1024,15704481907),(1026,1062978718233125003),(1027,15705161839),(1029,1058448728716075162),(1030,576514084456497177),(1033,5301985306),(1036,1171482),(1037,62266395009605503776464943),(1039,4543735175809403536546901261418632),(1040,119311374639250),(1041,127558852821167),(1042,70729798237268071574225031),(1043,132506654998704),(1044,1094478076094660755),(1045,73448995856160250357997706),(1046,8117414157133615882380),(1047,1035941176878686272),(1048,127005405601962),(1052,14362787863),(1053,98416425255046),(1054,8966135548799832473746),(1055,1040432681274695830),(1056,8855256894083166756911),(1057,67707557569739948162424879),(1059,8634112124787297796143),(1060,1099001468609331356),(1061,8523413693231168536719),(1062,1116971880478793754),(1063,508942495175229454),(1064,132505111306416),(1067,544971292999614493),(1069,5301985302),(1070,43434400669721),(1071,48384350765111),(1073,14362787959),(1074,927847080649941007),(1075,846779546095444138),(1076,136355684122812),(1078,136904701657263),(1079,1094503917571063974),(1080,1094503917638443174),(1081,12416573610),(1082,121510397894802),(1084,1080977169931051089),(1085,594269251760900024081905549337),(1086,136349643186265),(1088,132506923630768),(1089,968374537145409671),(1090,136905507045564),(1091,134156526633148),(1092,8670987641421523443850),(1093,1058470170803527855),(1094,129205167136943),(1095,62126769504303),(1097,123709286932626),(1098,11745239175),(1099,123709286916241),(1100,96768768532615),(1101,132503634911407),(1102,828762948562706598),(1105,8634116660276386717862),(1106,128655344214191),(1108,106115422945456),(1110,16175161552),(1111,53330676482096),(1112,14429905049),(1114,136902151200944),(1115,69822218379288219287560252),(1117,1121529913650503855),(1118,1040455770481934478),(1119,6457081081462845964424),(1120,1117015867252736089),(1121,106115490054319),(1122,1117015866715676750),(1123,106115154436256),(1125,1089973376754573487),(1127,7969961814928219381895),(1128,586850076478031976435410927754),(1129,8117414157133615890576),(1130,15637799054),(1131,38689795687284129957158929),(1132,128658095595687),(1133,4169432588351288246319),(1134,9150548930944343949422),(1135,66526963761232),(1136,1053944579198673062),(1137,1053944579668443311),(1140,136905506619559),(1143,1121530463808970936),(1144,1062978719843827886),(1146,85772310077578),(1149,130302598029450),(1151,73449143430113391803678854),(1152,1085496717578084539),(1154,8892389116999019921579),(1159,1094478076094898346),(1160,1094477526137757831),(1161,8634121186418619629703),(1162,106115422945455),(1170,1040432681274720431),(1173,1058472918978617519),(1174,576527279267217495),(1175,127558852591801),(1176,100617059246230),(1178,128658296397871),(1179,10469466139),(1180,10469466126),(1181,136905507012792),(1182,106115422896298),(1184,517946396499173398),(1185,549505682912428129),(1187,97318524502158),(1188,576496490458308633),(1190,118207768879242),(1191,576527830432407599),(1192,3154296849),(1193,936836693155233932),(1194,1099011913835569335),(1195,463918595744325646),(1196,14361509913),(1197,96768768458887),(1198,73449143430113391803678865),(1199,101712409403439),(1201,1094498968627724434),(1202,8523413689380864647334),(1203,549505682912428097),(1204,62126769504304),(1208,8302025743848803926161),(1211,136905506914492),(1214,1053944575976980590),(1218,100617059180686),(1220,1085494517279621265),(1221,508960088569380911),(1230,136905372598448),(1231,8855220860889174908988),(1233,8855256872091256479791),(1234,932341341542989959),(1235,16107036779),(1240,128105454166166),(1242,131955220668463),(1243,136345952133207),(1244,553978492321456153),(1245,75264635291046463315312792),(1248,8855364996965891506230),(1249,16107036719),(1250,100617059221646),(1254,130305953226799),(1257,16241320023),(1258,12214525978),(1260,1121529913046384852),(1267,9150404794861318774800),(1273,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9520f1c39d03c5 0xdf41ba4255890a 0xdde13185c086eb 0x2f215cc4cd0571) (w 0x6b437c40bd8672 0x10ee1f586408873 0x12d2219c4cf0865 0x131c1284441905e)) (q (w 0x5c16d42498492 0x112e26285ea85b7 0x2f217dc2fb06ed 0x19c4ad40bd88fe) (w 0x113e13083fa86ef 0x31a228c3ef0785 0x6a40be40c78482 0x1a40d783a088ff))) (q (q (w 0x191c1ef8013059e 0x22a4287815902ce 0x8ac01d83c308fe 0x1c9419c893d0482) (w 0x31c23782410456 0x16b2063c3d50672 0x31c19944858cb2 0x7161ad81c4818f)) (q (w 0xd542db87d507a9 0xf442f857086b7 0x6ea249c35b0616 0xf0c1f7893b041e) (w 0xc2c1ad84930c62 0xce401e83d5097a 0x6ec30885b68377 0x1ac00d41bb87aa)))) (q (q (q (w 0x106121804080d7 0x84c0fb835d0385 0x77425d83d5089a 0xd6e05881f7097a) (w 0xd6c25d823b049d 0x7dc19986f501ca 0x31c2c1803d0ace 0x1042a540c78376)) (q (w 0xf42b38333018e 0xccc18a82e28083 0x5041e483c308ca 0x70c27481db030a) (w 0x167c22684bd09ba 0x2a405683d50082 0x8e411d8115022e 0x12ec12782530462))) (q (q (w 0xf442b856701ee 0x2b60fb85668153 0x1a02054c0a9007a 0x47445f40c78082) (w 0x1142f180d88283 0x7411581410202 0x1642918559023a 0x2e408b86e5009a)) (q (w 0x1042cf80c70b22 0x1cbc29d854b0486 0x2a401e85670666 0x7430d822a803b) (w 0xccc109854b0486 0x11fc11e401d8152 0x24f4120822b0076 0x1cbc2b3403b8666))))) (q (q (q (q (w 0x160c01d853b007a 0xdec199401d803a 0xe5c424403b83e2 0xd941b5803b12ee) (w 0xf0c1f786351276 0x742db863108d6 0xf54020859f0626 0x74071822a803b)) (q (w 0x24bc49d401d8666 0x17429d403b87de 0xf540fb81f50b6e 0xf42b380410b3e) (w 0xccc00e82410b06 0x160c11884bb049e 0x76199801d0482 0x148a020c5210985))) (q (q (w 0x1762cf853b0f72 0x2a6161869b0b3d 0xe6c097812d00b9 0x46202ec2f503ca) (w 0xcca063c12d074a 0x156201ec03d038e 0xbd415f8729118e 0x40602e867700ba)) (q (w 0x15e208bc05d0b75 0x404156411d926e 0x17439f4101822e 0x564113405d8202) (w 0x19d41de41018e3e 0xd2c0a383e0822f 0x22220a0c6d50782 0x1a0c28b4117822e)))) (q (q (q (w 0x15641cf80210282 0x22641734141885e 0x1a422b88df0026 0xb4c155863711aa) (w 0x6b445688810c12 0x16e41cf841308de 0xe7c2e385170736 0x50421785590856)) (q (w 0x6ee1f58822830b 0x1c40df868f0a85 0x240348465010a 0x15bc1a883450696) (w 0x235444e83e1006e 0x208c0a380f902c6 0x15643fb839f0982 0x6ec2e88421085e))) (q (q (w 0x156421081850782 0x11ac0a04071885e 0xc4c133407180e2 0x238401b84190c0e) (w 0x51c222827304f2 0x5061f581ad0c7e 0x15640388597051a 0xe7c2c8839f085e)) (q (w 0x616009835280e3 0x6ee29d80a30acd 0x70e15786730459 0x3720edc0c106a5) (w 0x3400980190dfa 0x219a006c0b906a6 0x7960b984e702ae 0x3d407880310225)))))) (q (q (q (q (q (w 0x89e16b84c28063 0x1ba41b0862b0cb1 0x208c0b188fe8473 0x13fc1ed423b828e) (w 0x1e3a11ec41907d6 0x16dc2d9859106c2 0x1d944e042738a76 0x21742ce42af86c2)) (q (w 0x1ce2157c2af0ae2 0xe7c13942bf8486 0x1e6411e82668587 0x8f608487a70586) (w 0xe6c11e823b0059 0xb40b984688477 0x8f60e5839b0012 0x4242df862d0e21))) (q (q (w 0x15a411e853d0146 0x71c0df839b0476 0xa9415e41098216 0x11941a586ee8217) (w 0xf82084c1090477 0xc541a581cd0296 0x7b211ec23b0212 0x2ee07c814b0176)) (q (w 0x156409d82af0a75 0x18e4199817f08d2 0x15f4175878e81f3 0x7e42db413b8aea) (w 0x12f429d85670d1a 0x4ec2bd417f8436 0x8c4319816d02fe 0x3e414583eb0972)))) (q (q (q (w 0x6fc1f5816901ba 0xab209dc3db08d6 0x59c09d41698e52 0xe7c1ed83e1068a) (w 0x1c03880210736 0x2ec41e808b010a 0x8f422f823b0212 0x10641f584fe8117)) (q (w 0x3e209dc79904ce 0x51c016817b0e8e 0xe7c235808b0276 0x117c3d380710736) (w 0x8f405d883d000e 0x1e1c04e408b8212 0x72c23240bb93e6 0x55c38d40f9862a))) (q (q (w 0x3d601a80f48213 0x4ee002800700d1 0x5fe04d80850f0d 0x8ee08280fb0a15) (w 0xccc03889430b6d 0x11ac1cd85ad0ad6 0x13d211ec08b0126 0x22c30b805d0666)) (q (w 0x1ca408c42a580e2 0x39e1a080e6855f 0x1f92152c2a5077e 0xa9411e42c38c72) (w 0x16240fb85d0847b 0x1a8c12b42a58ade 0x1cd429142e78972 0x95c25684070532))))) (q (q (q (q (w 0xb437881a910f2 0x24dc0dd81148533 0x8f404985910532 0x15e41cf839b00e2) (w 0x21e417385b28377 0x6ec31c82450a06 0x1c4010839b073e 0x16bc28285b68377)) (q (w 0x7c410585b30a76 0x16da0ddc08b0376 0x18e42b585af091a 0x2b42c142998b66) (w 0x24c23382990b6e 0x16b41cd808b0376 0x1bb42d940ad8736 0x176c3c741bb8b22))) (q (q (w 0x16b40dd85950b86 0x1d0420888b10b6e 0x6ee1cd839f03fa 0xe1422d81851389) (w 0x244588883017e 0x12cc20388f1053a 0x1e240dd8261082e 0x1e9c010839b015a)) (q (w 0xe7c11e81fd0116 0xefc073840c815b 0x1ad2056c23d015a 0x2fe23583bf0682) (w 0x17442c683ff0a8d 0x1a3429a40e78ae2 0x160a0c2c5090ac2 0xe6c26485130a12)))) (q (q (q (w 0x36c01181368377 0x6ec016887301ba 0x8c4121821f013a 0x118437584b70d42) (w 0x3e43d380210736 0x36e1a680bf015a 0x3bc01a89470eed 0x1c427a4035845e)) (q (w 0xe6c0168117003a 0x36c22d839f015a 0x6ec38383688377 0x36c22d80ad01f2) (w 0x8f600e84c28377 0xa762638299822e 0x144c173c5090881 0x13d2175c4c90462))) (q (q (w 0xbac0b68409003a 0xa742ac82e3095a 0xe7c038839b06d2 0x2fc2b580ad01f2) (w 0x21ec29a429d8116 0xbae2c285870b1a 0x204c2b1872f0a6d 0xbd414c855885eb)) (q (w 0x4e214cc4c70ad6 0x4e620c826705f6 0x90c11580e30531 0x196424685da8533) (w 0xbd631c856b109a 0xbd42e885dd0cb1 0x1aa142c56b050a 0x1ae0d4815702c2))))))) (q (q (q (q (q (q (w 0x5640b288190035 0x196c091806b04ae 0x188c07180090532 0x6ec14e82430456) (w 0xe7c04580710ad6 0xd3405f80ad01f2 0x1ecc06d845b0696 0x2b41a680db08b6)) (q (w 0x18dc143830080d7 0x36e22284490832 0xacc01687690421 0xa1c03982670dfa) (w 0x21cc0164073860a 0x12e43b4821f0422 0x34c00688fe8247 0x1194056839b005a))) (q (q (w 0x106c0bc81c281a7 0x5e6001827d04c2 0x8fc07182850b59 0x34c10880790266) (w 0x1e9c010839b00e6 0x119c36880bf0116 0x2b41cf81f108be 0xb412d821080e7)) (q (w 0xaec20b817d00e6 0x9d400982670dfa 0xe6c06d81790c0e 0x2fc1cf808b0f4e) (w 0x12b405686d108ca 0x7742b3407388be 0x2840f8808b0ad6 0x1b4423281bf017e)))) (q (q (q (w 0x48c0398353015a 0x57c0ac816702ca 0x119405f80210736 0x1ce056806b0da2) (w 0x6ac0b081370101 0x139c01b82430482 0x3e40044079805a 0x16c09b40d3815a)) (q (w 0x90c12081970102 0x1e40f2815702b6 0xb405c80d302e6 0x1cc05687a70736) (w 0x8c40c2851280f3 0x106a05cc1bf0736 0x8b447a8139089e 0x223c2de413982fa))) (q (q (w 0x15bc346854282cb 0x4e40fe82eb111e 0x13242ac80b90972 0xe6c454819902d6) (w 0x11940df839f0042 0x1cc04580bf0ad6 0xc3d3817f06a2 0x304005800f002a)) (q (w 0x3e403586d100f2 0x22bc0b24139815a 0x22c1cd81fd05d6 0x13242ac819d073e) (w 0x9cc2d6417f817e 0x13f414b87f30377 0xe7c3d3839b02fe 0x5fe01084b9017e))))) (q (q (q (q (w 0xe7c0bf81b5055d 0x30400583510142 0x2b407c86d100f2 0x1ac2ac813902c6) (w 0x90426480b88017 0x15ac232800b0173 0x2fc056806b0da2 0x6ea005c0790116)) (q (w 0x1e409c800b035a 0x2e05f839f0736 0x6b413383f701b5 0x12e40dd80798832) (w 0x163411c85348183 0x90426485130a12 0x841cd80c10462 0x1b4422f8467073e))) (q (q (w 0x2c1a980bf015a 0x159a060c7a700d6 0x15ac264853b0d1a 0x105c3d7870c8273) (w 0x2b41cf87a70386 0x14020bfc0210972 0x6d40bc872902fa 0x5fc09c8257036e)) (q (w 0x3042ac80b90972 0x11940df8021073e 0x2fc05686d10ad6 0x2c1a980730116) (w 0x62c2b340b980d6 0x6742c185ad0b6e 0x6400981990183 0x12e403c81790c0e)))) (q (q (q (w 0x245404586d10042 0xd4c1cd80b9005a 0x1ac23280730016 0x1e9c1cf80ad017e) (w 0xa24006827c8033 0xb400c82430176 0x1cc00583530172 0x1e9c1cd806b08be)) (q (w 0x2e056839f0116 0x65c0ad805b103d 0x6ac40f400d832a 0x514069401982c2) (w 0xd1c00c8195001a 0x1e9c12180bb0482 0x117c2568123043e 0x2c1a084650da2))) (q (q (w 0xe6c01080ad017e 0x110c28482ea801b 0x177c26485130526 0xb200cc39b070a) (w 0x9042568019001a 0x22c3d3839b0462 0x2b4368845f017e 0x3ba006c00b0682)) (q (w 0x1e3c2e8401983ca 0x7c4242859d0b7e 0x17c20c813701ae 0x7c0a2801b0bc6) (w 0xd1c1aa839b01a6 0x2fc2b58467068a 0x2ec1cf80210972 0x8b40b987a708be)))))) (q (q (q (q (q (w 0x2c1a086d10032 0x2b4006808b01f2 0x16e10588c28033 0x5ac11280d50221) (w 0xaec1fd80c110ce 0x7c0a285e30832 0x16c00c80ed01a6 0x2fc045839b06de)) (q (w 0x2c1a086d108ca 0x2b4010800d0972 0x106c0d6864e8033 0x45c00c838504c2) (w 0x2b43d3839b073e 0x3425c800b017e 0x196407340198042 0xbac0b284c90ad6))) (q (q (w 0x16e2ac802d0992 0x171c2a380a304a9 0x95c0f8848f0ae2 0xd54327863900b6) (w 0x15ac22f8467037e 0x3404580ad0da2 0xe141a084650ab2 0x2fc3d38019005a)) (q (w 0x6a02dc00b0736 0x70c0b6870d0d0a 0x55c0ce85590836 0x6c0db81388037) (w 0xe14130829500b6 0x3425c8019005a 0xd1423286d1037e 0xe6c0058341068e)))) (q (q (q (w 0x22c3d380710042 0x2e05f80ad073e 0x158c29b80a30a91 0x6642e8558801b) (w 0xccc00c87650a8d 0x7ba00dc5670033 0x50c4c2876d1056 0x17e352827c80b7)) (q (w 0x17c1a986990709 0x17e1cd839f0422 0x17c04b84eb0129 0x6ac0cc804d112a) (w 0x91c22c846f0f76 0x13425c872d0966 0x6540cc81750806 0xc5402d83c10042))) (q (q (w 0x1c0400588950012 0x14142bf405f8356 0x13242d9853b0622 0x16bc2c185670b5a) (w 0x1ce05a875480d7 0xab2035c06b0585 0x100c0cb407980e6 0x1e4123804d0972)) (q (w 0x841cd806b00e6 0x56c44a800900e2 0x5740ac893b1102 0x16c00583c100be) (w 0x1fa202dc1ab0e02 0x19fc0ba804d09d6 0x1c0444a800900b6 0x100c158405b8356))))) (q (q (q (q (w 0x1c5a02fc4470892 0x11ac39686f70d96 0x279c127406b8042 0x131c2d98251034e) (w 0x1ce25b82310b06 0x16dc0d381f712d1 0x1e62c185670b66 0x149c29589e70919)) (q (w 0x131c2c180790a5e 0x1cc23383c10ad6 0x16c005802100d6 0x1aa40af87bc80e7) (w 0x58c10c40798286 0x50c103852503d2 0x14ec38985b68117 0x2c1e080ad8b5e))) (q (q (w 0x17442ee88de816b 0xe7c1cd80d1016a 0x22c42d6808b0b06 0xe6c02d800b00e6) (w 0x2274201879480e7 0x22e0d681430efa 0xd4c1aa88df0b6d 0x4c2d680210bea)) (q (w 0x66420280691132 0xe6c1cf8195006e 0x2d40ae8880816b 0x16c0058073035a) (w 0x6b402f806b05a6 0x15a202dc00b00e6 0xb9a039c59300ea 0x1b140b680730992)))) (q (q (q (w 0x1cc31b88ac80e7 0x6c4341823108de 0x841cf888107ee 0xe6c016800b0782) (w 0x1a0a039c05b0ab2 0x59c0f4807588b2 0x2c010888102ba 0x1d43b7407380e6)) (q (w 0x934310407582be 0x104c25c8231098e 0xe7c039819d00ea 0xb400583c10042) (w 0x1ac02d85590736 0x1664190853680e7 0x1d4447884080eb 0xe7c03584c905d6))) (q (q (w 0xb42ac800b0782 0x1d6039839b00b6 0xe6c08f80ad0b65 0xb400583c10b5a) (w 0x15641cd807500e6 0x199a02dc06b00b6 0x15640f8811f098e 0x1adc0f6845911c6)) (q (w 0x52c010810903de 0xe6c005805b0786 0x8c44c585b280e7 0x11642d6811f096e) (w 0x59c01b81e90ab2 0x1db41ef83eb02c6 0xe6c0a5807306a2 0x2c02d83c30042)))))))) (q (q (q (q (q (q (q (w 0x2104055873c80e7 0x159c1998071001a 0x361cf805b00e6 0x34432860b0a69) (w 0x36039839f0ace 0xfbc3f383450941 0xccc263822680eb 0x156403ac8a500ea)) (q (w 0x16c1e18071001a 0xb2006c0730016 0x1c41cd800d00ea 0x1cc005805b0786) (w 0x18b44b385be801b 0xd540798583094a 0x7418a83d306a6 0x8c4ae800902d6))) (q (q (w 0x1c41cd839f0ce2 0x25340068073098e 0x16c1e18147006e 0x4dc32e40758016) (w 0x2b61d585928157 0x131c05684a50b59 0x41411540b581a2 0xd4c06e80fb08ba)) (q (w 0x2ac05a8355119e 0x1a409d8279003e 0xdc0cc894d00ea 0x51c006839b073e) (w 0x1d6005805b0786 0x37c06e823b026d 0xf7c4898351068a 0x1d40b181610356)))) (q (q (q (w 0xf0c0a3800d0736 0x160a03ac00b00b6 0x1cc0ce84c70f22 0x21f428940b980ea) (w 0x1dd41cd82e30462 0xd4c22e8457016a 0x1a409d82791132 0xe7c05c80370332)) (q (w 0x3403980210736 0x2c02d83c3028e 0x74113407580ea 0x1c40d5895d0173) (w 0xf0c0a3800d098e 0x2ee039800b00b6 0x2ec03a83550169 0x2e203ac39b073e))) (q (q (w 0x59c01b89130c0e 0x131c038807502be 0xf0c0a3800d00e6 0x1a4a006c00b00b6) (w 0x16c1e187e7068a 0x14ea006c00b001a 0x3401685670c16 0x206a01bc39b00e6)) (q (w 0x1d61cf886500b2 0xdc03a80590b31 0xe7c006802d0ab2 0x143a006c0730736) (w 0x24ec3c8403788b2 0xfac263819d02be 0x504039839b005a 0x16c00583c3001a))))) (q (q (q (q (w 0x11740e581da80eb 0xf7c327814d0172 0x106406d82670076 0x1d42248445060e) (w 0xb41f584c7073e 0x50403880730736 0x2c02d83c3001a 0x144c16b81848077)) (q (w 0x13240df84b70462 0x99c37b831308de 0xec0dc89890c76 0xb403980210b06) (w 0x2c1e1800d0282 0x6201dc39b00b6 0x10ec3274075898e 0x1bdc3958511026a))) (q (q (w 0x159c038802100ea 0x5041cd802d0076 0x2c1e18073001a 0x11b4056403b80b6) (w 0x112416986370dee 0x28c4a8851f0372 0xec2c985630a6e 0xfac0a0802d0ab2)) (q (w 0x16c1e18073001a 0x2c1cd839f098e 0x164c46282a8801b 0x1a8412080368077) (w 0xec197801a806f 0xb4c01b85ad00ba 0xf0c0a08827005a 0x1c4010839b073e)))) (q (q (q (w 0x3400586dd036e 0x11dc12285188037 0x1f7a01dc1b7115a 0xec23781670c6e) (w 0xe6c45686831102 0x6c00681b70042 0x15ec46f857e8077 0x4c1a983551272)) (q (w 0x23544a68069009a 0x1a0c440860908ae 0x841cf89010826 0xb4c38786f10dba) (w 0x6c1cd802d00be 0x340db803b0016 0xf0c46c88a28037 0x4f41e885ae8077))) (q (q (w 0xd4c13382690d4a 0xaf422b846f0bc6 0x10144a680470966 0x1c401081770806) (w 0x1bc4182870f0776 0x1ac2b5801b073e 0x82c454803b0782 0x2c1cd802d0352)) (q (w 0xa22023c00d00ba 0x178c2318297069a 0x105c2568267013a 0x1a40e686090626) (w 0x5740ad81450276 0xec0238195032e 0x1c3c18282571152 0xb4378820b0352)))))) (q (q (q (q (q (w 0x174005839b073e 0x252023c01b001a 0x11bc1c5809f0142 0x65c20184b308b2) (w 0x2418a82ad009a 0x4cc0788701112a 0x8412b825d048a 0x6cc0d4839b008e)) (q (w 0xab202dc00d0016 0x100c02684b9048a 0x16c0ac88730332 0x2c01081a90366) (w 0xa842c8405b801a 0x1742ac8047073e 0x206202dc05b001a 0x2364115819901c6))) (q (q (w 0x90401b84590352 0x16c00680210d42 0x6a401d40218016 0x18e400c8590806f) (w 0x8401b856708a6 0xe6c1cf805b0786 0x3402e800b00e2 0x432005c0470036)) (q (w 0xfc40cd400d8062 0x161442182508033 0x6200dc05d098e 0x544059883b02ee) (w 0x202010c83f124a 0x1b242d440298052 0xdfc1b684a70a82 0x15407f863505d2)))) (q (q (q (w 0xc61f98261070e 0x7c4118820d03d5 0x98410784ec806f 0x15641cc85828077) (w 0x100c0f88873041a 0x11ac20a8333110a 0x16cc4dd803700aa 0x2c3c980310076)) (q (w 0x3a2018c05508d6 0x83c49d88d5009a 0x1e7c2a583830d0e 0x154005832b0062) (w 0x15423586b50af2 0x164437f86348063 0x16bc018839d075a 0x12f425f83330782))) (q (q (w 0x10541dd800b0b3e 0x2672018c05508d6 0x1ac42b34037835a 0xee25e84bf0b5e) (w 0xb4416987570035 0x9b42c881e3001e 0x12f425f85af079a 0x7241aa89770462)) (q (w 0x7b416d805d023e 0x100c0ca85590076 0xeec200861102c6 0xa4c1c183230a36) (w 0x105c3e083e30d5e 0x1264005859f0e5a 0xc435a83ef02ba 0x160a00dc05508d6))))) (q (q (q (q (w 0xee29d85671372 0x105c3e089770462 0x81c106846b0d6a 0xc400d893b0e5a) (w 0x16dc00dc33300aa 0xbc0c081708063 0x1e2a017c21d0436 0xa6a023c2431222)) (q (w 0x16e086822b066a 0x1fc11188fb0971 0x35c1d683b310e6 0x3ac044808301b2) (w 0x42a02fc0070046 0x1ae1798045073a 0xee2038c3a70ab1 0x1872039c3790522))) (q (q (w 0xe4c10586e30052 0x20e2014c391071e 0xec408c80a10086 0x144021c39b075a) (w 0x20203ac39d0b22 0x160c263825303e2 0x10c026807d033a 0x187403a8523004a)) (q (w 0xec41d7838f0726 0x192c1714025875a 0x8b404782288087 0x941d8802880eb) (w 0x1afc0d5807c804b 0x46402680510a46 0x14ec052885b0ab2 0xe6c1ce85910b3e)))) (q (q (q (w 0xec41d78391071e 0x23435b4025804a 0xa64aa814b062e 0xb8a03ec7290d79) (w 0x2562021c0430bce 0x20629d811d0736 0x104c1e384390519 0x15641cd84210b66)) (q (w 0x9425c839d139a 0x15426384c30a66 0x20e1cd859f13a6 0x23e14683c503f9) (w 0xe52041c2470105 0x51c1454095912e 0x27e21785170ab2 0x10409581ab00f5))) (q (q (w 0x105c15982bb0666 0x1444bb84c70736 0x13429980590ab2 0x9412384b9055a) (w 0x148a020c0810106 0x14cc0288041012a 0x91c25b846f055a 0x1060408083004a)) (q (w 0x145c2cb83c11045 0x1642ac88d50082 0xe7429982ad009a 0x1ccc22440418106) (w 0x15641f58823035a 0xcfa051c6a7051a 0x2540b440ad835a 0x106423780ad0ab2))))))) (q (q (q (q (q (q (w 0xe7412384b9096e 0x1040418081004a 0x20617e83948083 0x1712041c419067d) (w 0xf0447880ad828e 0x2e635787d4816b 0x14e405886f10751 0x17408e859f0716)) (q (w 0x10629980410736 0x1564291804d1309 0x159c22a86f30232 0xe6c2cf839d0b22) (w 0xe6c2cf83a50a76 0x2fe02e84f48177 0x7b2060c1270e7d 0x2b2068c14b0202))) (q (q (w 0x273428b85590782 0x2d2056c4b30d06 0x2b42998517013e 0x27e1ce839b004a) (w 0x11bc04f82f71159 0x941cd839d015a 0x34e0518596813f 0x27e1cd839d013e)) (q (w 0x356263848712f9 0x9439684170171 0x7ac263875a8173 0x167c20b84b90462) (w 0xe6c05c866d013e 0x35e02080c1004a 0x19542a1848d0a7d 0x131c1cd859f0b6e)))) (q (q (q (w 0x104c3a184b081b7 0x131c4a4858281bb 0x119c25b82310a76 0x35c06e866d01b6) (w 0x9404f80d50172 0x2ec24380410182 0x103a05cc39b0b3e 0x2d4049828b028e)) (q (w 0x35429980b90782 0x1041ce80c1013e 0x167c05d861f03aa 0x25042a240b98736) (w 0x35e24387fe81ab 0x173c20986bb1291 0x108406b858b0b96 0x16442638025073a))) (q (q (w 0x2e4336818f01aa 0xe6c2cf84870c3e 0x104060839d0176 0x145c201884a81ab) (w 0x229444d88730332 0x63c0af89cd0ab2 0x35e2cf848702b2 0x12e406a84710e2d)) (q (w 0x7d42c140db804a 0x121c0c740df8a76 0x165c27d828c81cf 0xe7406d83c701ce) (w 0x2e405d839b0b3e 0x36e02080d50182 0xfcc1f6851701cd 0x35c06d826105b2))))) (q (q (q (q (w 0x167c012839d0972 0x30405c80bb0736 0x150a06dc0d50082 0x14cc21085891292) (w 0x1abc19840e9898e 0x39c074808f056e 0xe7406d8231095a 0x2e405d839b0b3e)) (q (w 0x36e02080d50182 0x8c407488ef011d 0x36c25984b701ae 0x10406a80c1004a) (w 0xe741cd80bb0172 0x15406084c70986 0x167c05d84870172 0x2e62bc80410736))) (q (q (w 0x36205dc0410466 0x1c04480490046 0x264006810d0226 0x36239868904ca) (w 0xee406680d111b9 0x4841cd841b0566 0xbdc1a14049898e 0x12e405d80490832)) (q (w 0x234c04f84b708de 0x10401280b90242 0xf04065883c8093 0x32c19980488197) (w 0x25c449839b073a 0x10405c812111a6 0x12601284b708de 0x17fc04f80bb09e9)))) (q (q (q (w 0x48425b800d0092 0xe6c01280410172 0x16cc1f28434812f 0xc42d785230826) (w 0x12404b85910666 0x104405d84c7073a 0x48425c84b7001a 0x12601280410172)) (q (w 0x1dc087882d01e9 0x8c04a82b30576 0x12dc006846f0092 0x2e409080250972) (w 0x19ac1ef400d8082 0x1fc1e1816302ae 0xacc15d875d00ee 0x106a024c26104ca))) (q (q (w 0xe7425680490102 0x10409080250736 0xaf2024c0b90046 0x11403580770072) (w 0x1243a18095112e 0x8c0208121004a 0x74c2b340498172 0x1bc1dd87050b5e)) (q (w 0xe40d5855911e2 0x2d415e807f00ee 0x105c02282f30a66 0xe6c2cf8025073a) (w 0x2e401180410242 0xb4c4ab85ae8073 0xe6c2cf8025072a 0x156429980590172)))))) (q (q (q (q (q (w 0x59c06488990e46 0x384046820502be 0x11bc04c80d9066e 0xe404a86e304c6) (w 0x941ce80230092 0xe6c02080b90242 0x148c02b85828073 0x1432022c0bb0b66)) (q (w 0x10405c8121004a 0x11e41b385cc8093 0x10442cf84c309aa 0xf641dd87330ab2) (w 0x10c426380510152 0xccc21e843f05a6 0x374199825f0a46 0x12417b82f10e86))) (q (q (w 0xe7404f8039008a 0x8c405d84c70736 0x2ec0c7400d801a 0xe6c2cf800d13a6) (w 0x57c0b081d68073 0x104c36f87cf0f2e 0xe404780a307d6 0x484012839b073a)) (q (w 0xe600680410172 0x9ec022c16707bd 0xc0c011889501c2 0xee436987db0132) (w 0x26d42ac8375028e 0xe6c1ce85970a2e 0x10405c8121004a 0x1542618039001a)))) (q (q (q (w 0x344e980bb098e 0x1ca006c39b0b3e 0x12e41598267041e 0x2e4090837d0772) (w 0x9425b84710082 0x12b435a4023801a 0xaac3f883c48073 0x131c1ce80390fba)) (q (w 0xdf41dc801b0176 0x2e40908025001a 0x167c4e980410046 0x341be81a10736) (w 0x341be87d50172 0x145c0f0400d8172 0x83c3f881a103fe 0x154006839b073a))) (q (q (w 0x81c4d884a08047 0xae11487c70056 0xfbc1fa85170c5d 0x154020c4a10073) (w 0x2144684049898e 0x12410381cf000e 0x1ad4112805b024a 0x14621781868093)) (q (w 0x15640ba85970441 0xedc224853300a2 0x90c012839d11a6 0x1460b684c7001a) (w 0x167c028812512e1 0x3ac04d849502be 0x12e401580490456 0x90c1ce839b0182))))) (q (q (q (q (w 0x1ad423887d50046 0x131c0208025001a 0x1541cd839d0182 0xe7401c402b8faa) (w 0xe626380550736 0x165c4da84f10ab1 0xedc0988449037a 0x57c1cd859f073a)) (q (w 0xf5c2ac40418942 0x145c4da871d07be 0x167c1ce81bd0b2e 0x12625081590736) (w 0xee4024816f07f1 0x128429c81590082 0x8c1cd80390f96 0xac012800d0faa))) (q (q (w 0xae10681fe8047 0x13d201cc7170b2d 0x8c401c803b10c6 0x81c25984b7084e) (w 0x941cd839d092e 0xdcc1be800d0056 0x1854228403b86f2 0xe6c23589d91276)) (q (w 0x160400980688083 0x51c0cd84f10fce 0x52c186401382ea 0xe6c110859e8093) (w 0x104006802b098e 0x1562028c3730076 0x26d401c82670026 0xe7402885970a2e)))) (q (q (q (w 0xec0208379001a 0xac011810706e6 0x6b436f4013801a 0xe7404780a30047) (w 0x14cc21785590736 0xae29984210b66 0x45c1e2892b09e9 0xed414b403b80aa)) (q (w 0x9e17c802700ee 0x4c0c4802b031d 0x4bc03e40418736 0x90432d8559025a) (w 0xe7401d804100ba 0xe6c0098189001a 0x9043fa403b8056 0x4c006803b0082))) (q (q (w 0x95c1db88508077 0x13d401d81b70cb6 0xe6c009818900aa 0x90427a403b8056) (w 0x62402a800d0076 0xae009802b0736 0x3741ce80a309e9 0x34120839b0056)) (q (w 0x159c1b885b68077 0x1bec2ff4041807a 0x10401d40518c0a 0x14401580dd0462) (w 0x9042c1839b0026 0x28c261403b801a 0x14410a860480a3 0xec1e185830082))))))))) (q (q (q (q (q (q (q (q (w 0x4c1cd839d01ba 0x90426382310056 0x13ca01dc4af001a 0x14630285ff0572) (w 0x1160a580450f79 0x1eac0f48143081d 0x14cc0e385e90142 0x64402f822e80af)) (q (w 0x225415a80090c0e 0x279c2ac812b09de 0xa9426481a7018a 0xac009824f04a2) (w 0x90426382430462 0x340ab815b0076 0x8c412084c700ae 0xa9202dc00d0056))) (q (q (w 0x17e263824f018a 0x65401a81ab0275 0x17c4094817508b2 0x10602084c280d3) (w 0x16c02f855900d2 0x14402b839d0a2e 0x904263803b0966 0xac1188243004a)) (q (w 0x16e1cd800d0026 0x16ac034c5970081 0x17c2ac406b873a 0x131c02b805b00d6) (w 0x34120803b00a2 0xe6c009802b0462 0x15e00682410b06 0xa430280410b05)))) (q (q (q (w 0x12b401c875d0786 0x9841328057082e 0xac009839b073a 0x3412084c70462) (w 0x9bc14740298076 0x20e437a80e50002 0x1562000c59f0ace 0x40e380790692)) (q (w 0x130c25484e309f2 0x84c1c485b30a96 0x2b41fe84c7089a 0xa420d8533073a) (w 0x94120803b095a 0x34009802b0486 0xe7403440018736 0x90401d8051098e))) (q (q (w 0x4c0158231001a 0xd2429540398736 0x440b380270986 0x17c02989110636) (w 0x202c117855902da 0x131c00182e10096 0x461ce85170a66 0x157a020c4c70f55)) (q (w 0x1ef40ae8251004e 0xc94025806f0082 0xe6c1ce80790bd2 0xa042638737098e) (w 0x461ce839b0022 0x5d41de813b0069 0x11640088095133e 0x99c01c87410782))))) (q (q (q (q (w 0x4259874300a2 0xac009839b073a 0x131c01282430462 0xa401d800d0482) (w 0x3412085828003 0xb7c32340018002 0x13402c85590352 0x6fc09d85ec8023)) (q (w 0x5640ee864709ce 0x6a4060825703e2 0x34000839d035e 0x167c05880130c0a) (w 0x15ca013c39b00ba 0x962014c00d036a 0xe6c2cf815f018e 0x9c28781bf0d66))) (q (q (w 0x400986050022 0x1742cf80b1001a 0x1742b385330736 0x1ca402e82a68023) (w 0xa400881b30ab2 0x341cd839d0b3e 0x9e0e380428023 0xa6299839b0582)) (q (w 0x14cc02c884f1345 0x5d42ac839b0b3e 0x442c1841302da 0x9400680010972) (w 0x71c2cd87d6806b 0x100c2ac8029006a 0x34015839b02ea 0xa601280010972)))) (q (q (q (w 0xa411484590385 0x425b800d073a 0x46a014c02b004a 0x13408d403580b2) (w 0x156443381570336 0x38c1cd8533006a 0xd60068001045a 0x12e201cc2dd11ad)) (q (w 0x425b846f0106 0x8f201dc02b004a 0xa406980130c0a 0x44263839d0736) (w 0x10601a800d044a 0x10e0b988950011 0x254c09584c9111d 0x156420d85b30576))) (q (q (w 0x12c0dc803a8097 0x12e444b80430ec2 0x9425b858308de 0xd400980110052) (w 0x4020802b1052 0x197c2914013801a 0x6b401d40418e52 0x16cc01c85228077)) (q (w 0x1042ac803b0a66 0x104401a816d0026 0x34c2c184c70972 0xa41ce80250002) (w 0x2262008c39b0022 0x9c023878b02be 0x440e385e9033e 0x3401580010052)))))) (q (q (q (q (q (w 0x202a006c3a10003 0x2c02a40118c0e 0x1741ce811e8027 0x9e02e8582804b) (w 0x2442014c06707d1 0xae0a780670dfa 0xf1a01ac03d00a9 0xe613b87eb008a)) (q (w 0x156401c85ff108d 0x52401a805d098e 0xd437380be8077 0xac1e3403d8bfe) (w 0x52401d803d0fd6 0x23041f583628057 0xe7401485ad005a 0x1dea01dc02b0fda))) (q (q (w 0x1fb401d830d07ce 0x9c02e84c702aa 0x4fa01dc02b0052 0xa40e385e90142) (w 0x253c2d7403d8056 0x17426380550083 0x52401e80438bfe 0xac01485590076)) (q (w 0x40c0af807a8053 0x1ae448780ef01fa 0x1400182d1080a 0xae18d891100c2) (w 0xb4c17783ab02c9 0x258c46083c30056 0x71c1ce802d03e2 0x9c02e84c71222)))) (q (q (q (w 0xae2ac8029000a 0xae01580430ab1 0x6241d380af0b65 0x9dc01c886f00aa) (w 0x9c2ac802b02aa 0xa403089850052 0xbfa015c1490053 0xac0b1815f1276)) (q (w 0xe6033814f0332 0x6c05f403b805a 0xf9c3f6403d8056 0x994343849e8087) (w 0xb443a882a308b2 0x21bc1f188db05a6 0x9dc3f687eb07da 0xc01381a302aa))) (q (q (w 0x135c1d180390ab2 0x16ca022c59f13a6 0x20940c640478086 0xfb40b3839d0ebe) (w 0x10c1cf802b0fda 0x9dc0aa886f0006 0x7a422c849e8097 0x257c02587eb02aa)) (q (w 0xe7c01c8559004e 0xe40384047808e 0x6c023859f13a6 0x16cc1cf802b004e) (w 0x1426f40438086 0x131c0ec8040808f 0xac00d804300ba 0x81c0ef80390ab2))))) (q (q (q (q (w 0xec26c4041873e 0xe74021839f0b3e 0x179402e84c70756 0x1a0201dc0430082) (w 0xf201dc03b0906 0x60c2ad803b073e 0x17e201dc0430082 0x60c2ad803d111e)) (q (w 0xe7c0f880430082 0xf402285f88097 0x1840208043073e 0x12c02180410ab6) (w 0xe201dc1830076 0x120c01e4039873e 0xec2dc839f0b42 0xe42ad8559073a))) (q (q (w 0xe601380430082 0x7ec29d85f30059 0x5ea01dc03103e2 0x104c203840b0116) (w 0x154001800b0056 0x10616288ac807b 0x17ba01ec035007a 0x1fb42d740438006)) (q (w 0xf42d983e307ca 0x7442cf403d8062 0xe74005803b0b5a 0x1540188583007a) (w 0xee25e805d098e 0xe401d839f0051 0xee04686c08053 0x14ea01ec0890bcd)))) (q (q (q (w 0x11ac2db86d903f6 0x2cc1188559004a 0xf436087d71016 0xec0e3801d12aa) (w 0x1b0438a81e2804b 0x15401480250012 0x240e485e8804b 0x14ea01dc0550052)) (q (w 0xc41ce802d0e12 0x156402e80250b06 0x16cc16a84f6807b 0x14ec05281fb0e12) (w 0x167c1ce8559005a 0x11601880550016 0x160c02280651389 0x9402e803b006a))) (q (q (w 0x5dc21b81968077 0x85c367404b80ca 0x2cc29d874d0af2 0x104402580518012) (w 0x167c018803b0052 0x160c02280550016 0x12e02e8025006a 0x167c02e80510b05)) (q (w 0xa7c40240518062 0xa4025805100a7 0x11402a800b0076 0x17401280350b06) (w 0x23404584648097 0x104c02980091076 0x16bc022804b0b66 0x1542c1803b0052))))))) (q (q (q (q (q (q (w 0x9602e8025006a 0x2592014c3c10df5 0xf40a1803b8ba6 0x941e080290b66) (w 0x1e92012c03500aa 0x9a4283402980ca 0xf605b8046806b 0x190a022c00b0b69)) (q (w 0x3c2f8404782e6 0x11dc28c404b802a 0x58c3f7405189ca 0x15e0d687fc80a7) (w 0x1af202cc86f0b69 0x664026805d0016 0x82c120825702b2 0x16e0d4824104ae))) (q (q (w 0x59c0ac82cb0891 0x5d43fa824104ae 0x6a402e88b50f8e 0x36006824100b6) (w 0x16e2d984cb0b59 0x1740068539027d 0x18645a81b500bf 0x145429781a508f5)) (q (w 0x13e02e8119009e 0x6d412b81f10e75 0x9040df8567009e 0x18400685590a72) (w 0x14e43db805d0b3e 0x159a027c05d0482 0x1994287406980ba 0x80c1ee406b83e2)))) (q (q (q (w 0x21c43e388690806 0x95c0ac816700d6 0x14e402e8241036a 0x342cf812f1182) (w 0x13c02e80610c0a 0x90432d805f00d2 0x82c34a8258809f 0x36027800d0482)) (q (w 0x13e49d8451077d 0x1f8202fc4650b69 0x16c00084c70dba 0x186261805b8002) (w 0x1400e860707a9 0xcb43ea4007800e 0x14ea034c00b13b2 0x13c10781f10d3e))) (q (q (w 0x12f4034845d0ace 0x6c0e3859f037e 0xe82005c00b003a 0xba00ec02d00c6) (w 0x16d2017c1c103e6 0x117c2da404f88c2 0x1a623185b480c7 0x16d2035c3c10b69)) (q (w 0x11341e3406f8c0e 0x1ce22c85b480e3 0x94a03bc45d0b69 0x16c1d5407980b6) (w 0x1f602d848e80f7 0xc6203fc05b0921 0x72c2da4081889a 0x21622683c48107))))) (q (q (q (q (w 0x16d2044c5e10b69 0xcb42da408b8dae 0x25620685b4811f 0x16d204bc8290b69) (w 0x16c32a40998f7a 0x27e4aa85b48137 0x16d2051c93b0b69 0x22ec2da40a992c6)) (q (w 0x2d62268188815b 0x16d205cc44d03b1 0x1b542da40938126 0x2fe47485b48177) (w 0x232a060c44d0cf9 0x16c18740c5889a 0x32e21285b4818f 0xbfa066c05b116d))) (q (q (w 0x16c33d40d1889a 0x35643885b481a7 0x24b206bc05b1019 0x113402a40d980b6) (w 0x36e15f85b480ab 0x37602d844d0441 0x16d201ec44d0079 0x113406740118022)) (q (w 0x2c2da405b80b6 0x33e4db85ac8017 0x16c2071c4290ab1 0x10742b740e5934e) (w 0x6dc44040e78ada 0x274043805e81d3 0x1c202fc33513e6 0x8d418f408782ea)))) (q (q (q (w 0x3ae20e8060813b 0x21e0a980870e4d 0x3b60fb83570865 0xe742cf88c10675) (w 0x28406180390bfe 0x9ac1cf808d0616 0x38c2d840f1811a 0x20402c804300c2)) (q (w 0xe24004802b004a 0x23407880090072 0x2612015c7fb073e 0xe74192802d00ca) (w 0xe43b886508073 0xc94016808d062e 0xe6015839d073e 0x10e0f383c30151))) (q (q (w 0xb4032803905a1 0xac1ce839f064a 0x190c021819a8073 0x19401c829f007e) (w 0xac192839d005a 0xae046839f0102 0xe61ce80470059 0xfe176812b0771)) (q (w 0x22f403b88a51249 0xb3c321815102ee 0xb3c01c4043805a 0x98c13f839d0086) (w 0x5c06183170102 0x24015834f011a 0xae046802b002e 0xe6168839d0ca1)))))) (q (q (q (q (q (w 0x269402584050125 0xe4151839d005a 0x5c00a800300da 0x20401580c9001e) (w 0x23418b832704ca 0xb40d688988007 0x3240368003073a 0xb2001c08d0056)) (q (w 0x21d4001803f112a 0x234064806d1042 0x1c2a001c39f0056 0x1cec0df822b0462) (w 0x20c44828822801f 0x8c4028401587d6 0x7dc03c870b033a 0xae0d68198802f))) (q (q (w 0x3ba01cc06b0df5 0x51c015403f8196 0x10e02283a08057 0x1b6a019c0330af9) (w 0x91412b404782a2 0x12e08a8937041a 0x3942d780ad0ab1 0x1842d9841f1386)) (q (w 0x1cc0f440518862 0x81c390814b0fa6 0x166022886309ae 0x14400d80bf0131) (w 0x564051406d80b2 0xfbc06a407782ba 0x15641ff856680f3 0x83c2c1853b111a)))) (q (q (q (w 0x28c040c20d040e 0x164028801b0016 0x156432b83ce811b 0x12fc04a83bb0b5e) (w 0xf8c03c808100da 0x1dc04681630c4a 0x164028801b0016 0x195c06f86528037)) (q (w 0x28a028c53b0ace 0x1142cf8051040e 0x16cc36e83f500b2 0x209a028c5590036) (w 0x55c38e87bf058e 0x11406a806b0112 0xb4028406d87ea 0x2c03040518002))) (q (q (w 0x17ec03d400b80da 0x16c4214800a80ef 0x1642ac805100da 0x1da005c01b0b66) (w 0x415985ad0956 0x6b401b844505a6 0x6c2d983f50016 0xb2005c0450b3e)) (q (w 0xb3408b401b8002 0x1daa01bc88b077a 0x11e407640458946 0x16605880e680a3) (w 0xc2403286430109 0x10842d9406582ee 0xe7c0d6806d8b22 0x1564217842c80ef))))) (q (q (q (q (w 0xe7c19c807700f3 0x10ac00a85ae80ef 0x1e42c8880700da 0x5619c839f00ee) (w 0x21b2009c01300c1 0x81c024406d80e2 0x4e00a80128093 0x16dc00ac0490401)) (q (w 0x159c23e85af08ea 0x10c00980498902 0xd7a009c39b073e 0x18203bc151061a) (w 0x4c00640798666 0x14ec1ac859e80f7 0x16a040c5ad0026 0x202044c013016a))) (q (q (w 0x4c2cf40818002 0x9a421180e2811b 0x104c19e80710b62 0x16cc06b82d30ec6) (w 0x12fc01381fb0866 0x104c16987628127 0x16cc373809581ae 0x24c2c181fb0866)) (q (w 0x294040805d097e 0x23400980b50b6e 0xb1c02940938112 0x14e36f84130ec6) (w 0x1d8c04282c50c25 0x16b2029c41300a6 0x9a405e40938126 0x14c03886e70cd2)))) (q (q (q (w 0x4c2cf85670b66 0x20429884bf0866 0x14e0098539016a 0x15e204cc1f90acd) (w 0x160a051c5671282 0x26405180ad801a 0x2241d0853900a6 0x16b42db80130126)) (q (w 0x23423c85b680a7 0x226021802500c2 0x229402b408d80a6 0x16cc01c85b101c6) (w 0x7ec04084c10866 0x7ec04a4039897e 0x167c01c85b30dce 0x20426084330026))) (q (q (w 0x16dc01384bf03f6 0x27a01cc053011a 0x1dcc04d84670616 0x160c009859f03f6) (w 0x14c2db805d0072 0x2ec233807c8073 0x7ec23c81c50616 0xe42d6407d80c2)) (q (w 0xc601880608073 0x16ca03ec08100f9 0x16bc2b380170a0a 0x14c4018805300fa) (w 0xe4009859f0c06 0x1ac01a87f8802f 0xf942d94031814e 0x16bc03f83e301d2)))))))) (q (q (q (q (q (w 0xc60fc80810062 0x159a01ac06b0cd1 0x5c2db85830062 0xe42cf860300a6) (w 0x167c30180790026 0x18fa00bc0130072 0xf2c23d403184d2 0x141c13480350b5e)) (q (w 0x167c29c80990ace 0xe402985b70026 0xc40714035802e 0x3942d886e70a0e) (w 0x4c01c859f0ace 0x159a00bc035002e 0x1b3400740318072 0x167c29c85b70062))) (q (q (w 0xe429880170026 0x16b40098017015a 0xe82007c53b0002 0x5400740178026) (w 0xd6024805a8063 0x24d201cc00f0016 0x542ac855b0aba 0xe410380c1018a)) (q (w 0x2c0074015801e 0x134c2bc4015802a 0x2c05285830ace 0x3c009859f002a) (w 0x81c0a1830c802b 0xca42ac4049801e 0xe4018804900a7 0xb3c3484031802a)))) (q (q (q (w 0x3c03681750fce 0x12600983a1002a 0x15644e180af09ed 0xc429c80390092) (w 0xef2018c0130742 0xe4373888b059a 0x21400983a1002a 0xe401880530062)) (q (w 0x56007800b0002 0x15e42ac81a90095 0x3c36e800d1386 0xe402e80130a72) (w 0xba006c53b002a 0xd7a007c9410496 0x1df200ac00d040a 0x10ca00ac01502ea))) (q (q (w 0x4c2bb835f03e2 0x1d2a017c4c1097e 0x21c0ba80470dc2 0x19400a8033005e) (w 0x340168151004e 0x54038803a802b 0x56006802d02a2 0xbe2bc80450acd)) (q (w 0x542cf800d005a 0xc60098035002e 0xc4019c0710591 0xe600b800d005a) (w 0x46402681471179 0xc4038803900b2 0xb400980150b3e 0x5600b8035001a))))) (q (q (q (q (w 0xc600682050041 0xc403880d112c9 0x84c016803d02a2 0x8c0164031801a) (w 0x340168033001a 0x1442d94023802e 0x12fc2b385b70b06 0x5401880130b3e)) (q (w 0x16b40118035002e 0x341048076802b 0x8c017859e8047 0x3401680150026) (w 0x8e0118566805f 0x3c0f9809d0491 0x2c40e085831282 0x12fc1e481830046))) (q (q (w 0x4c2cf84890982 0xd400a802f07fa 0xb4036800d005a 0x184a007c015001a) (w 0x3c04280170082 0x16cc20f873c802b 0x4c05c85830b5e 0x56007801500aa)) (q (w 0x5e00985a500c1 0x200400b86e701b9 0x5400780130172 0x5603d800f8002) (w 0x3c02e801309b5 0x3c00680150e1e 0xe22007c00d0036 0x5600780130016)))) (q (q (w 0x152c2db81f701a5 0x81402b40178ace 0x3ac2a8401b801a 0x10cc0f8875f0042) (w 0x167c2a9855506ae 0x3c2c180430026 0xae2011c00d005a 0xbe2a685bd046e)) (q (w 0x39405b81f10041 0x33c03080cd0866 0x167c01182370b66 0x6c01780150026) (w 0x3c2c180430af2 0x3c005800d005a 0x2b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,225),(1,14161666199),(3,128655411011707),(5,2039922),(6,152),(7,115),(8,71031291772857637833588850),(9,215),(10,69823731088883252037124218),(11,1116992773615525947),(12,932341341542989970),(13,132506654793903),(14,1008923974544007311),(16,581901641567992283501677453446),(18,13893034107),(19,1499200),(20,113812004266123),(21,132506654728334),(22,15033811097),(27,129207784399023),(31,1017899288095703154),(33,15034073202),(39,134155586650226),(46,1581239),(47,1103506163989913714),(48,8188248174),(49,134155586912370),(52,134154512908402),(55,842271545871089778),(57,134705409581170),(58,846779545692635279),(61,1581243),(65,102816350888050),(68,1117015865172050030),(69,124259109585010),(71,124259378307186),(75,846779544618819698),(84,1017931175476478066),(85,4543735175809403536546901127200904),(99,55313890820066290302410778),(103,136354474958935),(108,66526963794007),(109,842269348122902642),(142,12483526683),(201,8855446081008154804368),(292,4362567728),(312,7674777890850203615367),(370,132505379938511),(443,113811266068615),(454,418880950270230556),(478,129205167054990),(549,67078330392679),(581,4464634545523806445655),(621,117660227911836),(745,127008761110705),(767,136354878636151),(768,131957100691567),(769,136351656632407),(780,102814874558598),(788,1062978718233223343),(799,132506654916783),(837,1117024658647687255),(840,11745443982),(843,96218408689806),(853,16175169744),(898,12282175623),(903,106114617417881),(952,132503433502859),(984,1117015867454570701),(1022,1040432681274704047),(1052,14362787863),(1071,48384350765111),(1091,134156526633148),(1098,11745239175),(1102,828762948562706598),(1135,66526963761232),(1170,1040432681274720431),(1176,100617059246230),(1258,12214525978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x160c00bc0170af1 0x56007800b002a 0x1c143b880b30011 0x1552011c00d1262) (w 0xbe2a785530896 0x50c124819d1139 0x31a018c00d040a 0xbc11b81150142)) (q (w 0xb42bc8023023a 0x5c007800b001a 0x3c0058583002a 0x5401289d4802b) (w 0x10c009859f023a 0x1cc4434015801e 0x1ff401082310ba6 0x8143828031124a))) (q (q (w 0xb400d8027001e 0x3c0444017801a 0x640bb80088037 0x24c438281430166) (w 0x8c00d8601001a 0x10c00b800d005a 0x5e007800b001e 0x6601582cf0c7d)) (q (w 0x364141831d0719 0x33c19e885f11be 0x16b42b388390b6e 0x3dc009859f0c06) (w 0x3c0058017002a 0x3400c802c802b 0x136a00bc00f0086 0x1c3c009801500ba)))) (q (q (q (w 0x5600a800d005a 0xb4009801d0d2d 0x167c0a3868b001a 0x5c006802d0026) (w 0x5c007800a802f 0x2442568068802f 0x24008806f0c52 0xef403382cd00ea)) (q (w 0xa400783c302ea 0xb9425686aa8033 0x20c04b808b009e 0xa40d683770012) (w 0x64c138401b801e 0x1ec404783810546 0xc031805f01c2 0x7c0af81370156))) (q (q (w 0x241bb8067112a 0x5401b80430026 0xe006802d001e 0x1804001800700c1) (w 0x6401b803f0036 0xb400780430052 0x4c2ff8015001a 0xe007800b002e)) (q (w 0xef403386190021 0x122c2db40078786 0x221c23385af0b66 0x1a4410f80130b3e) (w 0x241bb8067035a 0xdc00580130152 0xc0218029000e 0xb40078015002e))))) (q (w 0x1406d4007801a 0x54001800f000e 0x1ec2d6800d005a 0x1002a) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h16 h31 h45 h79 h84 h95 h109 h119 h123 h125 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1426,Z2732,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R Z1798 u97 97),(R u63 Z3031 63),(R u65 Z434 65)⟩,⟨Z702,Z2059,Z3745,Z702⟩,⟨(R u18 Z1077 18),Z2270,Z4067,(R u18 Z1077 18)⟩⟩,⟨⟨(R u84 Z177 84),Z1479,(R u63 Z2814 63),(R u84 Z177 84)⟩,⟨Z512,(R (R Z1900 u97 97) u109 109),(R (R Z3122 u123 123) u128 128),Z512⟩,⟨Z816,(R u34 Z2128 34),Z3907,Z816⟩,⟨Z1190,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4115,Z1190⟩⟩,⟨⟨Z275,(R u126 Z1530 126),Z2904,Z275⟩,⟨(R Z559 u79 79),(R (R Z1982 u47 47) u167 167),(R u63 Z3241 63),(R Z559 u79 79)⟩,⟨(R (R Z940 u17 17) u20 20),(R u111 Z2197 111),Z3935,(R (R Z940 u17 17) u20 20)⟩,⟨Z1248,Z2525,Z4153,Z1248⟩⟩,⟨⟨Z333,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z333⟩,⟨Z617,Z2029,Z3491,Z617⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2242,Z4035,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R Z2646 u119 119) u123 123),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1430,(R (R Z2748 u119 119) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z443 65),(R u98 Z1827 98),Z3071,(R u65 Z443 65)⟩,⟨Z716,Z2063,Z3849,Z716⟩,⟨(R (R Z1154 u31 31) u151 151),Z2342,Z4075,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1495 u95 95) u125 125),(R u63 Z2821 63),(R u84 Z187 84)⟩,⟨(R u15 Z524 15),(R u34 Z1916 34),(R (R Z3149 u45 45) u62 62),(R u15 Z524 15)⟩,⟨Z820,(R u98 Z2152 98),Z3913,Z820⟩,⟨(R u84 Z1213 84),(R (R (R Z2459 u16 16) u47 47) u176 176),Z4121,(R u84 Z1213 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1606,(R (R Z2910 u119 119) u128 128),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z564 u79 79),Z1991,(R u63 Z3271 63),(R Z564 u79 79)⟩,⟨(R u84 Z951 84),Z2205,Z3945,(R u84 Z951 84)⟩,⟨Z1277,Z2594,Z4158,Z1277⟩⟩,⟨⟨(R Z348 u79 79),Z1746,(R (R Z2991 u50 50) u62 62),(R Z348 u79 79)⟩,⟨(R u15 Z621 15),Z2043,Z3500,(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2254,Z4041,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2679,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1443 u90 90),Z2753,(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R u98 Z1837 98),(R Z3096 u188 188),(R u65 Z450 65)⟩,⟨Z722,(R (R Z2089 u33 33) u45 45),Z3869,Z722⟩,⟨Z1167,(R u126 Z2369 126),(R (R Z4104 u45 45) u109 109),Z1167⟩⟩,⟨⟨(R u65 Z225 65),Z1500,Z2859,(R u65 Z225 65)⟩,⟨(R u15 Z531 15),(R u98 Z1942 98),(R u126 Z3223 126),(R u15 Z531 15)⟩,⟨(R Z824 u79 79),(R u98 Z2160 98),Z3923,(R Z824 u79 79)⟩,⟨Z1217,(R u111 Z2465 111),(R (R Z4128 u45 45) u109 109),Z1217⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z1630 u16 16) u31 31) u160 160),Z2930,(R u15 Z309 15)⟩,⟨Z600,(R Z2007 u119 119),Z3317,Z600⟩,⟨Z961,(R u111 Z2214 111),Z3956,Z961⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2620 u179 179),Z4163,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z384,Z1779,(R u126 Z3003 126),Z384⟩,⟨(R (R Z667 u79 79) u109 109),Z2051,Z3602,(R (R Z667 u79 79) u109 109)⟩,⟨(R Z1046 u17 17),Z2259,Z4048,(R Z1046 u17 17)⟩,⟨Z1394,(R u84 Z2683 84),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1467,(R u126 Z2793 126),(R u65 Z130 65)⟩,⟨Z498,Z1852,Z3117,Z498⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R Z2116 u97 97) u109 109),Z3901,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2377 u109 109),Z4110,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1512,(R Z2883 u184 184),(R u65 Z233 65)⟩,⟨Z547,(R u98 Z1949 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z547⟩,⟨(R Z828 u79 79),Z2170,Z3929,(R Z828 u79 79)⟩,⟨(R u84 Z1227 84),(R Z2487 u128 128),Z4135,(R u84 Z1227 84)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1655 u95 95) u128 128),Z2947,(R u15 Z320 15)⟩,⟨Z613,Z2019,Z3327,Z613⟩,⟨(R u84 (R u82 Z998 82) 84),Z2230,(R (R Z4024 u45 45) u109 109),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1361,(R (R Z2641 u119 119) u123 123),Z1361,Z1361⟩⟩,⟨⟨Z402,Z1792,(R u63 Z3024 63),Z402⟩,⟨Z681,Z2055,Z3637,Z681⟩,⟨Z1069,Z2266,(R (R Z4055 u45 45) u109 109),Z1069⟩,⟨Z1404,(R u84 Z2693 84),Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,Z2733,(R u65 Z24 65)⟩,⟨(R u65 Z437 65),(R u34 Z1800 34),(R u63 Z3035 63),(R u65 Z437 65)⟩,⟨Z705,Z2060,Z3756,Z705⟩,⟨Z1129,Z2271,(R (R Z4069 u45 45) u109 109),Z1129⟩⟩,⟨⟨(R u84 Z184 84),Z1481,(R u63 Z2815 63),(R u84 Z184 84)⟩,⟨(R u15 Z518 15),(R (R Z1903 u97 97) u109 109),(R u63 Z3135 63),(R u15 Z518 15)⟩,⟨Z817,(R u98 Z2145 98),(R (R Z3908 u45 45) u109 109),Z817⟩,⟨Z1191,Z2435,Z4118,Z1191⟩⟩,⟨⟨Z282,(R u126 Z1536 126),(R (R Z2906 u119 119) u128 128),Z282⟩,⟨(R Z560 u79 79),(R (R Z1983 u47 47) u167 167),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R Z560 u79 79)⟩,⟨(R u84 Z948 84),Z2200,Z3936,(R u84 Z948 84)⟩,⟨(R Z1260 u17 17),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4154,(R Z1260 u17 17)⟩⟩,⟨⟨Z336,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z336⟩,⟨Z618,Z2031,Z3493,Z618⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2247,Z4038,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1370,Z2647,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u84 Z1437 84),(R (R Z2750 u119 119) u125 125),(R u65 Z116 65)⟩,⟨(R u65 Z446 65),(R u98 Z1828 98),(R Z3092 u188 188),(R u65 Z446 65)⟩,⟨Z719,Z2064,Z3854,Z719⟩,⟨(R (R Z1155 u31 31) u151 151),Z2344,Z4076,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1496 u95 95) u125 125),(R u63 Z2823 63),(R Z189 u66 66)⟩,⟨(R u15 Z525 15),(R u98 Z1932 98),(R u126 Z3220 126),(R u15 Z525 15)⟩,⟨Z821,(R u98 Z2154 98),Z3914,Z821⟩,⟨(R u84 Z1214 84),(R (R (R Z2460 u16 16) u47 47) u176 176),Z4122,(R u84 Z1214 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1617,(R Z2911 u128 128),(R (R Z298 u66 66) u86 86)⟩,⟨Z565,(R u111 Z1993 111),(R u63 Z3272 63),Z565⟩,⟨(R u84 Z952 84),(R u111 Z2207 111),(R (R Z3951 u45 45) u109 109),(R u84 Z952 84)⟩,⟨Z1280,Z2613,Z4159,Z1280⟩⟩,⟨⟨(R Z350 u79 79),Z1754,(R u126 Z2992 126),(R Z350 u79 79)⟩,⟨Z650,Z2044,Z3521,Z650⟩,⟨(R u84 Z1021 84),Z2255,Z4044,(R u84 Z1021 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u84 Z2680 84),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1447,(R u126 Z2781 126),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u98 Z1839 98),Z3111,(R u65 Z452 65)⟩,⟨Z723,Z2093,Z3872,Z723⟩,⟨(R Z1176 u95 95),(R u126 Z2371 126),Z4105,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),Z1501,Z2869,(R u65 Z227 65)⟩,⟨Z541,(R u98 Z1943 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z541⟩,⟨(R Z825 u79 79),(R u98 Z2161 98),Z3924,(R Z825 u79 79)⟩,⟨Z1218,(R u111 Z2466 111),(R (R Z4129 u45 45) u109 109),Z1218⟩⟩,⟨⟨Z310,(R (R (R Z1631 u16 16) u31 31) u160 160),(R Z2934 u185 185),Z310⟩,⟨Z603,Z2011,Z3318,Z603⟩,⟨Z962,(R Z2220 u123 123),Z3957,Z962⟩,⟨(R u18 Z1293 18),Z2623,Z4165,(R u18 Z1293 18)⟩⟩,⟨⟨Z388,Z1780,(R (R Z3015 u90 90) u114 114),Z388⟩,⟨(R (R Z668 u79 79) u109 109),Z2052,Z3613,(R (R Z668 u79 79) u109 109)⟩,⟨Z1063,Z2261,Z4050,Z1063⟩,⟨Z1395,Z2690,Z1395,Z1395⟩⟩⟩,⟨⟨⟨Z139,(R (R Z1469 u31 31) u157 157),(R (R Z2802 u86 86) u114 114),Z139⟩,⟨(R (R Z509 u66 66) u90 90),Z1881,(R (R Z3118 u123 123) u128 128),(R (R Z509 u66 66) u90 90)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z2119 34),Z3902,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 (R u111 Z2414 111) 127),Z4111,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1514,(R Z2884 u184 184),(R u65 Z237 65)⟩,⟨Z548,(R u98 Z1950 98),(R u63 Z3232 63),Z548⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z2193 u47 47) u171 171),(R (R Z3930 u45 45) u109 109),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1228,Z2488,Z4136,Z1228⟩⟩,⟨⟨Z329,(R (R Z1656 u95 95) u128 128),Z2948,Z329⟩,⟨Z614,Z2020,Z3328,Z614⟩,⟨(R u84 (R u82 Z999 82) 84),Z2233,Z4028,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2642 u119 119) u123 123),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z403,(R Z1794 u97 97),(R u63 Z3025 63),Z403⟩,⟨Z698,Z2056,Z3641,Z698⟩,⟨(R (R Z1070 u81 81) u86 86),Z2267,Z4056,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1413,(R Z2694 u114 114),Z1413,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1428 84),Z2745,(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u34 Z1801 34),(R u63 Z3036 63),(R u65 Z440 65)⟩,⟨Z709,Z2061,Z3765,Z709⟩,⟨Z1135,Z2275,Z4070,Z1135⟩⟩,⟨⟨Z185,Z1490,(R u63 Z2817 63),Z185⟩,⟨(R u15 Z519 15),(R (R Z1904 u97 97) u109 109),(R u63 Z3137 63),(R u15 Z519 15)⟩,⟨Z818,(R u98 Z2148 98),Z3909,Z818⟩,⟨Z1192,Z2446,Z4119,Z1192⟩⟩,⟨⟨Z288,(R u126 Z1542 126),(R (R Z2907 u119 119) u128 128),Z288⟩,⟨(R Z561 u79 79),(R u111 Z1986 111),(R u63 Z3269 63),(R Z561 u79 79)⟩,⟨(R u84 Z949 84),(R u111 Z2201 111),Z3937,(R u84 Z949 84)⟩,⟨Z1273,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4155,Z1273⟩⟩,⟨⟨Z342,(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z342⟩,⟨(R u15 Z619 15),Z2040,Z3495,(R u15 Z619 15)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2252,Z4039,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1375,Z2652,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u84 Z1438 84),(R Z2751 u125 125),(R u65 Z118 65)⟩,⟨(R u65 Z447 65),(R u98 Z1829 98),(R Z3093 u188 188),(R u65 Z447 65)⟩,⟨Z720,Z2067,Z3866,Z720⟩,⟨Z1156,(R (R Z2354 u45 45) u62 62),Z4077,Z1156⟩⟩,⟨⟨Z194,(R (R Z1497 u95 95) u125 125),(R u63 Z2824 63),Z194⟩,⟨(R u15 Z529 15),(R u98 Z1936 98),(R u126 Z3221 126),(R u15 Z529 15)⟩,⟨Z822,(R u98 Z2157 98),Z3915,Z822⟩,⟨(R u84 Z1215 84),(R u111 Z2462 111),(R (R Z4124 u45 45) u109 109),(R u84 Z1215 84)⟩⟩,⟨⟨Z300,(R (R Z1628 u31 31) u160 160),Z2912,Z300⟩,⟨Z595,(R u111 Z1999 111),(R u63 Z3273 63),Z595⟩,⟨(R u84 Z953 84),(R u111 Z2209 111),Z3952,(R u84 Z953 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2615 u179 179),Z4160,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z351 u79 79),Z1763,Z2994,(R Z351 u79 79)⟩,⟨Z652,Z2046,Z3559,Z652⟩,⟨Z1023,Z2257,Z4045,Z1023⟩,⟨(R (R Z1392 u95 95) u123 123),Z2681,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1455,Z2782,(R u65 Z128 65)⟩,⟨Z455,(R u98 Z1840 98),Z3112,Z455⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z2106,Z3895,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u126 Z2374 126),Z4108,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1502,(R Z2880 u184 184),(R u65 Z231 65)⟩,⟨Z542,(R u98 Z1944 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z542⟩,⟨(R Z826 u79 79),(R u98 Z2163 98),Z3925,(R Z826 u79 79)⟩,⟨(R u84 Z1225 84),(R u111 Z2468 111),(R (R Z4130 u45 45) u109 109),(R u84 Z1225 84)⟩⟩,⟨⟨(R u15 Z314 15),Z1649,(R Z2938 u185 185),(R u15 Z314 15)⟩,⟨Z607,Z2013,Z3324,Z607⟩,⟨Z963,Z2223,Z3959,Z963⟩,⟨Z1341,Z2624,Z1341,Z1341⟩⟩,⟨⟨Z400,Z1781,(R u63 Z3019 63),Z400⟩,⟨(R (R Z670 u79 79) u109 109),Z2053,Z3632,(R (R Z670 u79 79) u109 109)⟩,⟨Z1064,Z2262,Z4053,Z1064⟩,⟨Z1400,(R u84 Z2691 84),Z1400,Z1400⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1470 u31 31) u157 157),(R u63 Z2808 63),Z172⟩,⟨(R (R Z510 u66 66) u90 90),Z1888,(R (R Z3119 u123 123) u128 128),(R (R Z510 u66 66) u90 90)⟩,⟨Z814,(R u34 Z2122 34),Z3903,Z814⟩,⟨Z1182,(R u127 (R u111 Z2416 111) 127),Z4112,Z1182⟩⟩,⟨⟨(R u65 Z238 65),(R Z1525 u62 62),Z2897,(R u65 Z238 65)⟩,⟨Z554,Z1955,(R u63 Z3237 63),Z554⟩,⟨Z917,(R (R Z2195 u47 47) u171 171),Z3931,Z917⟩,⟨(R Z1232 u86 86),Z2499,Z4137,(R Z1232 u86 86)⟩⟩,⟨⟨Z330,(R (R Z1657 u95 95) u128 128),Z2958,Z330⟩,⟨Z615,Z2021,Z3488,Z615⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2235,Z4029,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z2643 u119 119),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨Z404,(R Z1795 u97 97),(R u63 Z3029 63),Z404⟩,⟨Z700,Z2057,Z3701,Z700⟩,⟨(R (R Z1072 u81 81) u86 86),Z2268,Z4061,(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z1418 u20 20),Z2700,(R Z1418 u20 20),(R Z1418 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u84 Z1429 84),(R (R Z2747 u119 119) u125 125),(R u65 Z28 65)⟩,⟨(R u65 Z441 65),(R u98 Z1826 98),(R u63 Z3037 63),(R u65 Z441 65)⟩,⟨Z713,Z2062,Z3823,Z713⟩,⟨(R (R Z1153 u31 31) u151 151),Z2329,Z4073,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1494 u95 95),(R u63 Z2820 63),(R u84 Z186 84)⟩,⟨Z522,(R u34 Z1910 34),(R u63 Z3139 63),Z522⟩,⟨Z819,(R u98 Z2151 98),Z3912,Z819⟩,⟨Z1202,(R (R (R Z2458 u16 16) u47 47) u176 176),Z4120,Z1202⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z2909 u119 119) u128 128),(R (R Z294 u66 66) u86 86)⟩,⟨(R Z563 u79 79),(R u111 Z1989 111),(R u63 Z3270 63),(R Z563 u79 79)⟩,⟨(R u84 Z950 84),(R u111 Z2203 111),Z3938,(R u84 Z950 84)⟩,⟨Z1274,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4156,Z1274⟩⟩,⟨⟨Z345,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2965,Z345⟩,⟨(R u15 Z620 15),Z2041,Z3496,(R u15 Z620 15)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2253,(R (R Z4040 u45 45) u109 109),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1381,Z2678,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u84 Z1440 84),(R (R Z2752 u119 119) u125 125),(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u98 Z1836 98),(R Z3094 u188 188),(R u65 Z449 65)⟩,⟨Z721,Z2080,Z3868,Z721⟩,⟨Z1158,(R u126 Z2367 126),Z4103,Z1158⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1499 u95 95) u125 125),(R u63 Z2826 63),(R u1 Z211 1)⟩,⟨(R u15 Z530 15),(R u98 Z1937 98),(R u126 Z3222 126),(R u15 Z530 15)⟩,⟨Z823,(R u98 Z2158 98),Z3916,Z823⟩,⟨Z1216,(R u111 Z2463 111),(R (R Z4127 u45 45) u109 109),Z1216⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1629 u16 16) u31 31) u160 160),Z2919,(R u15 Z308 15)⟩,⟨Z598,(R u111 Z2002 111),(R u63 Z3274 63),Z598⟩,⟨Z960,Z2211,Z3955,Z960⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2616 u179 179),Z4162,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R Z352 u79 79),Z1764,(R u126 Z2997 126),(R Z352 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z2047,Z3582,(R (R Z666 u79 79) u109 109)⟩,⟨Z1038,Z2258,Z4046,Z1038⟩,⟨(R (R Z1393 u95 95) u123 123),(R u84 Z2682 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1457,(R u126 Z2787 126),(R u65 Z129 65)⟩,⟨Z486,Z1850,Z3113,Z486⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R Z2112 u97 97) u109 109),Z3900,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 Z2375 126),Z4109,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1503,(R Z2881 u184 184),(R u65 Z232 65)⟩,⟨Z546,(R u98 Z1948 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z546⟩,⟨(R Z827 u79 79),Z2166,Z3928,(R Z827 u79 79)⟩,⟨(R u84 Z1226 84),(R u111 Z2470 111),(R (R Z4131 u45 45) u109 109),(R u84 Z1226 84)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1654 u95 95) u128 128),Z2946,(R u15 Z317 15)⟩,⟨Z612,Z2016,Z3325,Z612⟩,⟨(R u84 (R u82 Z997 82) 84),Z2229,Z4019,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1350,Z2636,Z1350,Z1350⟩⟩,⟨⟨Z401,Z1791,(R u63 Z3023 63),Z401⟩,⟨Z671,Z2054,Z3635,Z671⟩,⟨Z1065,Z2265,Z4054,Z1065⟩,⟨Z1401,(R u84 Z2692 84),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z1478,(R u63 Z2811 63),(R u84 Z175 84)⟩,⟨(R (R Z511 u66 66) u90 90),Z1894,(R (R Z3120 u123 123) u128 128),(R (R Z511 u66 66) u90 90)⟩,⟨Z815,(R u34 Z2125 34),Z3906,Z815⟩,⟨Z1184,(R u127 (R u111 Z2425 111) 127),(R (R Z4114 u45 45) u109 109),Z1184⟩⟩,⟨⟨(R u65 Z239 65),Z1529,Z2901,(R u65 Z239 65)⟩,⟨Z558,Z1958,(R u63 Z3238 63),Z558⟩,⟨Z935,(R (R Z2196 u47 47) u171 171),Z3934,Z935⟩,⟨Z1235,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4139,Z1235⟩⟩,⟨⟨Z332,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2959 u123 123) u125 125),Z332⟩,⟨Z616,Z2028,Z3489,Z616⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2240,Z4030,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1366 u31 31) u155 155),(R (R Z2645 u119 119) u123 123),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨Z405,(R Z1796 u97 97),(R u63 Z3030 63),Z405⟩,⟨Z701,Z2058,Z3729,Z701⟩,⟨(R (R Z1074 u81 81) u86 86),Z2269,Z4063,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u84 Z1425 84),(R Z2722 u181 181),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
