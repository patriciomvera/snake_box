import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2576054 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 26941189316623) (lf 14564368595) (lf 3350935)) (node (lf 927837190347636870) (lf 12282388631) (lf 68725987057749) (lf 10469810204)) (node (lf 10537361555) (lf 1630403) (lf 131407143526599) (lf 136351119769646)) (node (lf 1859747) (lf 15906513101) (lf 134706483585203) (lf 14362312790))) (node (node (lf 13355835527) (lf 35737416622121) (lf 119311441748119) (lf 3187075)) (node (lf 12013707411) (lf 12953395353) (lf 6376087583) (lf 737310)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 136904835670185) (lf 12885450816)) (node (lf 96218610196615) (lf 114912858267791) (lf 136905641074869) (lf 15033401440))) (node (node (lf 9597722763) (lf 106114751733905) (lf 66526426882073) (lf 9664593936)) (node (lf 1237015) (lf 1548349) (lf 123710025113761) (lf 1597603)) (node (lf 53330676293663) (lf 8486430125394151096454) (lf 129207851638955) (lf 737347)) (node (lf 11342766217) (lf 62128917192783) (lf 8255332459) (lf 133056611369066))) (node (node (lf 918828891648401546) (lf 7852236853) (lf 136904298930377) (lf 126454038577176)) (node (lf 963870385950048390) (lf 4362592287) (lf 827491) (lf 1015843)) (node (lf 123708011454621) (lf 58829979639883) (lf 16040911055) (lf 13825253454)) (node (lf 129204361715851) (lf 941365585509941392) (lf 70376932229182) (lf 129204361715851)))) (node (node (node (lf 1597575) (lf 279249018239107086) (lf 14832836821) (lf 3326245)) (node (lf 114908697059469) (lf 12953510069) (lf 123709890863261) (lf 10469900316)) (node (lf 88521223397517) (lf 11953940565911115726914) (lf 1071984270166999206) (lf 13087719478)) (node (lf 1482915) (lf 15906480269) (lf 134156727763122) (lf 15435874394))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 122609976631447) (lf 10939924496)) (node (lf 14161207443) (lf 864791196094234776) (lf 15101321431) (lf 15435874334)) (node (lf 17044242358287) (lf 56630151012359) (lf 67627280850987) (lf 12885639232)) (node (lf 127004935774343) (lf 122609439662223) (lf 576527280542384216) (lf 917605))) (node (node (lf 10403045515) (lf 864788446912512144) (lf 123709622509781) (lf 85772107743256)) (node (lf 47832447049751) (lf 68723570745373) (lf 1013431976714764448) (lf 737315)) (node (lf 35736342732817) (lf 14564270279) (lf 1062978719843958954) (lf 15436636262)) (node (lf 15637815465) (lf 53331750395921) (lf 68727329366077) (lf 16643981424))) (node (node (lf 43433863553039) (lf 16443154611) (lf 9150593986187708924056) (lf 136349643374616)) (node (lf 10268893333) (lf 1581121) (lf 1908965) (lf 11677491246)) (node (lf 123708011454609) (lf 113813212455051) (lf 62129454063665) (lf 13825343566)) (node (lf 11879686315) (lf 50033618231379) (lf 8658067569) (lf 11879686315)))) (node (node (node (lf 1335443) (lf 96218744414351) (lf 16443416725) (lf 3342661)) (node (lf 6493974569610265067656) (lf 12953510041) (lf 121510263619740) (lf 1335326)) (node (lf 103914386186381) (lf 1679561) (lf 1908841) (lf 123157516910646)) (node (lf 1482925) (lf 423382350740144198) (lf 66528306159701) (lf 16643981402))) (node (node (lf 110511187370119) (lf 62125695639569) (lf 8191327264458147414166) (lf 13087408144)) (node (lf 7748434236364146507923) (lf 12685041835) (lf 1843297) (lf 16643981342)) (node (lf 18144022470673) (lf 127008023060679) (lf 549498535348355114) (lf 128655746220096)) (node (lf 127005875298439) (lf 8781650092566125297806) (lf 136905641238745) (lf 1015909))) (node (node (lf 13624369291) (lf 12148170899) (lf 136904298930391) (lf 100065759117336)) (node (lf 118207768879239) (lf 12953559197) (lf 1859683) (lf 15436374118)) (node (lf 53328528744465) (lf 15638077641) (lf 68727060930637) (lf 16241279043)) (node (lf 58827026571307) (lf 123709085573325) (lf 4722929499901061201980) (lf 16644014200))) (node (node (lf 96216999387271) (lf 16443220149) (lf 3468402267056396386330) (lf 95667980976156)) (node (lf 14563877013) (lf 576496490592469024) (lf 57731273252903) (lf 11677679662)) (node (lf 1008911880453062800) (lf 1053954476615417994) (lf 576522881690370096) (lf 14362034262)) (node (lf 12685025453) (lf 118211795902611) (lf 8658034785) (lf 12685025453)))) (node (node (node (lf 11208302727) (lf 1071953480082866318) (lf 423386749323493398) (lf 3342697)) (node (lf 7674638256168252850312) (lf 16711606425) (lf 6510338127) (lf 548894)) (node (lf 121508719730837) (lf 1876173) (lf 66528037642281) (lf 12214730806)) (node (lf 1368103) (lf 114912858300615) (lf 112434528969722038816768052) (lf 128657893703776))) (node (node (lf 900812294115631238) (lf 106114751783081) (lf 999917328870719638) (lf 123154966773776)) (node (lf 117108257235091) (lf 12617924778) (lf 4722803383716452892704) (lf 12214255651)) (node (lf 35736342749209) (lf 118211393151111) (lf 130307900334283) (lf 12885917760)) (node (lf 8486322021408760414342) (lf 53331750412365) (lf 136905574121688) (lf 133056342933606))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 136903762043033) (lf 117657945423896)) (node (lf 819738705199775878) (lf 106115557073053) (lf 133606435250403) (lf 1335408)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 130307430383788) (lf 1597564)) (node (lf 15772000427) (lf 123709085573265) (lf 1056831) (lf 15772000427))) (node (node (lf 113811198697607) (lf 34088551858198) (lf 1810525) (lf 113260167282716)) (node (lf 50029859676187) (lf 106115557105825) (lf 56631426072614) (lf 126455514972206)) (node (lf 811043) (lf 14832738507) (lf 549502933931802674) (lf 128657222615126)) (node (lf 15906349229) (lf 1089987672217763986) (lf 8657838145) (lf 15906349229))))) (node (node (node (node (lf 1138823) (lf 279249568330498086) (lf 14832804051) (lf 3244315)) (node (lf 44532435656719) (lf 12282290327) (lf 68725987057741) (lf 15369207836)) (node (lf 10537361547) (lf 1663171) (lf 131407143526567) (lf 11677958190)) (node (lf 10773348927599370633250) (lf 14027432077) (lf 133605898215603) (lf 15033172058))) (node (node (lf 11208417415) (lf 62125695688745) (lf 122610110881991) (lf 83572547584016)) (node (lf 14161191059) (lf 16711688361) (lf 6376054863) (lf 15033171998)) (node (lf 8117414157133615939724) (lf 56630151028807) (lf 1049465172316979368) (lf 13087801408)) (node (lf 127005338443943) (lf 122609439695047) (lf 1103514964915290292) (lf 15436914790))) (node (node (lf 10403029131) (lf 864788446912544936) (lf 53332287332377) (lf 133050571571216)) (node (lf 30238650343447) (lf 68723839311925) (lf 123709890961617) (lf 13825064995)) (node (lf 18143888220177) (lf 8486466154191170060422) (lf 1071986469458690250) (lf 1597530)) (node (lf 15637749927) (lf 53331750412305) (lf 8255332443) (lf 136355146301546))) (node (node (lf 1171471) (lf 1482931) (lf 123709622395033) (lf 128653061865496)) (node (lf 1253401) (lf 4228309039) (lf 860261) (lf 1335420)) (node (lf 106113677861009) (lf 50033081278475) (lf 16040911023) (lf 15369617486)) (node (lf 15771984011) (lf 1008921229322158224) (lf 1958111) (lf 15771984011)))) (node (node (node (lf 1204363) (lf 97318524510375) (lf 16443449557) (lf 3277117)) (node (lf 114908697059465) (lf 12282405017) (lf 123160135106764) (lf 136349911810076)) (node (lf 103914654638235) (lf 1646787) (lf 1044962122311188646) (lf 113261912113206)) (node (lf 1417385) (lf 8707854109071898132620) (lf 133605831098546) (lf 15704342618))) (node (node (lf 13745036271623) (lf 35737416605713) (lf 118211661586583) (lf 95667175669776)) (node (lf 12013756563) (lf 1116998272919437480) (lf 15101321423) (lf 15704342558)) (node (lf 34636696870935) (lf 56630687883271) (lf 59930564976683) (lf 123158187999296)) (node (lf 100617059360903) (lf 8781650092566125297862) (lf 70376865300584) (lf 1876080))) (node (node (lf 11476787339) (lf 1466419) (lf 136903762043093) (lf 10200793112)) (node (lf 100615582834835) (lf 11658900734476825231388) (lf 1013431976714698912) (lf 1335386)) (node (lf 53328528777233) (lf 15638012103) (lf 1071985919098699946) (lf 15704342595)) (node (lf 1384585) (lf 62128917192777) (lf 68727329235005) (lf 1015920))) (node (node (lf 43433863667727) (lf 1548469) (lf 67626206978131) (lf 10201563160)) (node (lf 10805780631) (lf 576496490592567344) (lf 1941733) (lf 13087653934)) (node (lf 864779649611399312) (lf 129206375243915) (lf 576522881959002192) (lf 133054732320846)) (node (lf 12684992683) (lf 63228026216531) (lf 8658067553) (lf 12684992683)))) (node (node (node (lf 1597587) (lf 131403384971431) (lf 1761367) (lf 3318163)) (node (lf 7674566190327676371080) (lf 16711688375) (lf 1826911) (lf 11677319198)) (node (lf 121508719730843) (lf 1745097) (lf 66528037642343) (lf 15369420854)) (node (lf 1876141) (lf 423382350740144142) (lf 66528306159669) (lf 1015898))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 999917878962176150) (lf 113259361976336)) (node (lf 15944596496403) (lf 12684976283) (lf 4722803383716721393744) (lf 1015838)) (node (lf 35736342749213) (lf 118210990497927) (lf 549497984988561450) (lf 12885819456)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 16712114409) (lf 1876092))) (node (node (lf 13624500363) (lf 16308936883) (lf 123709622509721) (lf 105563317338136)) (node (lf 118209782161559) (lf 12685058205) (lf 63229100089443) (lf 15704342563)) (node (lf 53330676293657) (lf 14027399305) (lf 68727060930605) (lf 16241942642)) (node (lf 11745468587) (lf 114912858316945) (lf 4722929499900524331068) (lf 11745468587))) (node (node (lf 113809185431687) (lf 1499191) (lf 4501428942933745877018) (lf 100066027552796)) (node (lf 14563877001) (lf 576496490458251296) (lf 57181517660230) (lf 123156980039726)) (node (lf 1008911880453030032) (lf 1053955576127045770) (lf 1990771) (lf 123159664394326)) (node (lf 11879686285) (lf 133604958691475) (lf 8658034753) (lf 11879686285)))) (node (node (node (lf 13355786375) (lf 1071953480082833550) (lf 423386199232135190) (lf 3285391)) (node (lf 7674638256168252833928) (lf 12953493657) (lf 6510338079) (lf 1597470)) (node (lf 121508719730829) (lf 1876181) (lf 108807751456828358694338600) (lf 133053121708086)) (node (lf 30239724216359) (lf 122609573945547) (lf 136905641320661) (lf 15033303136))) (node (node (lf 900812294652502150) (lf 97318524493969) (lf 1777753) (lf 15369109520)) (node (lf 117108525703317) (lf 12617924762) (lf 4722803382616941264928) (lf 12215148598)) (node (lf 53328528793625) (lf 127007486173319) (lf 130307900334251) (lf 13825065027)) (node (lf 1384489) (lf 53331750412361) (lf 8389615731) (lf 136354877866086))) (node (node (lf 112710479126669) (lf 16308920467) (lf 136904298930389) (lf 10201284632)) (node (lf 963853893275631750) (lf 864795044384964764) (lf 8634112179769926238370) (lf 16241279011)) (node (lf 123705863938201) (lf 1663051) (lf 16040943847) (lf 117661569302606)) (node (lf 129204227498123) (lf 123709085556881) (lf 1007711) (lf 129204227498123))) (node (node (lf 927820697673220230) (lf 34088551759894) (lf 68725987057755) (lf 117658213859356)) (node (lf 50029859659795) (lf 12953460897) (lf 128108608643271) (lf 128654538260526)) (node (lf 1368227) (lf 15906480331) (lf 549502383035138098) (lf 14362214486)) (node (lf 15906218125) (lf 1089988771729391762) (lf 3162371) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 279249568330498062) (lf 16443416787) (lf 3260709)) (node (lf 44533509529617) (lf 100617327796375) (lf 68725987057693) (lf 126454307012636)) (node (lf 85772310036618) (lf 1728707) (lf 127008828350631) (lf 105565330604086)) (node (lf 1384611) (lf 15906611405) (lf 134156727894226) (lf 827482))) (node (node (lf 13355901063) (lf 35737416622097) (lf 122610110881943) (lf 85771570872336)) (node (lf 10403111059) (lf 16711688345) (lf 6376054815) (lf 827422)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1117020815994978472) (lf 113262583201856)) (node (lf 100616656707719) (lf 113813078204559) (lf 1117027413064843444) (lf 15704342629))) (node (node (lf 11476770955) (lf 797232803100295312) (lf 53332287234073) (lf 136349106503696)) (node (lf 47830836387863) (lf 68723839311917) (lf 123709890961569) (lf 13825761358)) (node (lf 35736342732825) (lf 1646665) (lf 1071986469458690218) (lf 15033983072)) (node (lf 1450153) (lf 62127843434513) (lf 8255266907) (lf 15704490090))) (node (node (lf 25840603766799) (lf 12685058227) (lf 136904298930329) (lf 10201464856)) (node (lf 396334361072549908) (lf 4228309023) (lf 958565) (lf 100067235512366)) (node (lf 123705863905425) (lf 58829174300683) (lf 16040714415) (lf 126457662455886)) (node (lf 8633859947400709554314) (lf 1008921229187940496) (lf 1949918) (lf 8633859947400709554314)))) (node (node (node (lf 1335435) (lf 97318524510351) (lf 16443482325) (lf 3178821)) (node (lf 114908697043081) (lf 16711606453) (lf 123160135106716) (lf 10469998620)) (node (lf 121506840682651) (lf 1679555) (lf 1071984270166769830) (lf 117659958689846)) (node (lf 1482921) (lf 1695823) (lf 2007157) (lf 917594))) (node (node (lf 40133852274697) (lf 35737416572945) (lf 122609976533143) (lf 100065222246416)) (node (lf 14161240211) (lf 1116992775226982552) (lf 14967038159) (lf 917534)) (node (lf 1318945) (lf 118211393167559) (lf 549498535348551754) (lf 15369502784)) (node (lf 127005875364007) (lf 8191291231262545068174) (lf 70376865300568) (lf 16242221170))) (node (node (lf 13624270987) (lf 12282405043) (lf 119311441764505) (lf 10939990040)) (node (lf 118207768879251) (lf 12953559221) (lf 1013431976446263456) (lf 15033720928)) (node (lf 53330676293661) (lf 13490512009) (lf 1941613) (lf 15705071722)) (node (lf 1908905) (lf 62127843385361) (lf 4722929499901061333084) (lf 136355683172466))) (node (node (lf 96216999387275) (lf 1482901) (lf 67626072694859) (lf 10469228572)) (node (lf 10805780629) (lf 576496490592567328) (lf 2007269) (lf 113261375242286)) (node (lf 1008894837687255184) (lf 129206509461643) (lf 576522881959002160) (lf 136353267253326)) (node (lf 11611234445) (lf 50033618214931) (lf 8658067521) (lf 11611234445)))) (node (node (node (lf 873787397950750854) (lf 792729753094504590) (lf 423386749323591750) (lf 3309923)) (node (lf 7674638247921714299016) (lf 12282306713) (lf 6510338139) (lf 12214255646)) (node (lf 121508719763613) (lf 1876169) (lf 62129454243913) (lf 126456051843126)) (node (lf 1876149) (lf 423382350740111374) (lf 68727597867093) (lf 15369764960))) (node (node (lf 110511187435657) (lf 106114751783085) (lf 972895731106496662) (lf 117657408552976)) (node (lf 46731190542357) (lf 12013887643) (lf 4722803383716721393696) (lf 11677319203)) (node (lf 53328528793629) (lf 127007083520135) (lf 131407546245347) (lf 133053792796736)) (node (lf 8486322024707362447522) (lf 8781650092016033906830) (lf 16712114393) (lf 128658296356966))) (node (node (lf 86321394720907) (lf 12282388627) (lf 136903762043081) (lf 13087473688)) (node (lf 118209782145171) (lf 12684992669) (lf 106994141352965631956762658) (lf 15704809578)) (node (lf 53330676293649) (lf 15638143177) (lf 130307900154029) (lf 16644595832)) (node (lf 129204361732267) (lf 123709085573321) (lf 1056891) (lf 129204361732267))) (node (node (lf 113811198713999) (lf 279253416822489110) (lf 4501428942933745811482) (lf 105563585773596)) (node (lf 7969714099905612644488) (lf 12953559217) (lf 57181517660198) (lf 11677769774)) (node (lf 319523) (lf 1679437) (lf 549502933931933778) (lf 15369683030)) (node (lf 15906250925) (lf 133605092909203) (lf 8657969249) (lf 15906250925)))) (node (node (node (lf 10134610055) (lf 1071952929991475342) (lf 122610110882003) (lf 3309941)) (node (lf 3422773267) (lf 16711688373) (lf 6376087639) (lf 13825064990)) (node (lf 6936696433977169445004) (lf 1026937276964864194) (lf 136904835915977) (lf 136351656640566)) (node (lf 56628540203047) (lf 114912858300559) (lf 136905641320629) (lf 133055940280416))) (node (node (lf 900812294652559497) (lf 106114751783057) (lf 66526963769431) (lf 126453501706256)) (node (lf 954862087250813074) (lf 12617859226) (lf 123710025212113) (lf 12885426211)) (node (lf 35736342749201) (lf 127008023044231) (lf 130307900137643) (lf 13826023502)) (node (lf 11879653543) (lf 62127843434569) (lf 8389615723) (lf 15436054630))) (node (node (lf 112711552966797) (lf 8929043885775664726162) (lf 123709622493337) (lf 123155503644696)) (node (lf 963870386017198226) (lf 4362592311) (lf 8929260084949279064226) (lf 16241680498)) (node (lf 106113677893777) (lf 58829174317131) (lf 16040943823) (lf 13825163342)) (node (lf 11745452171) (lf 123709085524113) (lf 1007679) (lf 11745452171))) (node (node (lf 927837190414786698) (lf 279253416822489110) (lf 53332555816989) (lf 10469720092)) (node (lf 50029859659787) (lf 106115489988768) (lf 128108608643239) (lf 11677859886)) (node (lf 1400995) (lf 13758980237) (lf 134706483716307) (lf 133055269191766)) (node (lf 8707709976289488486540) (lf 1744981) (lf 3227907) (lf 8707709976289488486540))))) (node (node (node (node (lf 1335431) (lf 279249568330465294) (lf 14295916693) (lf 3309861)) (node (lf 88520417992845) (lf 100617260679318) (lf 123709890928797) (lf 128653330300956)) (node (lf 1286173) (lf 1859779) (lf 1071984270166999238) (lf 12214362166)) (node (lf 1417379) (lf 14832738445) (lf 134156727894194) (lf 1876058))) (node (node (lf 13356032135) (lf 62126769446959) (lf 122609976631495) (lf 9663922192)) (node (lf 12013723795) (lf 16711491737) (lf 6375989279) (lf 1875998)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 1925227) (lf 117660629778496)) (node (lf 127005875314855) (lf 122609439694991) (lf 2039929) (lf 15705350250))) (node (node (lf 13624254603) (lf 864788446912544912) (lf 66526963769369) (lf 9664692240)) (node (lf 47832447000599) (lf 68723839311901) (lf 1013431976714764496) (lf 14362632278)) (node (lf 53328528777241) (lf 14027399367) (lf 1071986469458493610) (lf 1876163)) (node (lf 11879653513) (lf 62128917192781) (lf 68727329366109) (lf 16241279088))) (node (node (lf 43432789811215) (lf 12148170901) (lf 9150562459341049888920) (lf 133051108442136)) (node (lf 396334361072549896) (lf 4228243487) (lf 1876195) (lf 105564793733166)) (node (lf 123708011454617) (lf 129206509478091) (lf 1076488969238724782) (lf 128656685744206)) (node (lf 1417261) (lf 1728595) (lf 8658067577) (lf 1417261)))) (node (node (node (lf 1597579) (lf 131403519221931) (lf 14832803989) (lf 3293509)) (node (lf 114910844559501) (lf 12953510057) (lf 123160135041180) (lf 286750)) (node (lf 121506572230805) (lf 1745091) (lf 1071983720075411622) (lf 12214550582)) (node (lf 1876137) (lf 44535523139655) (lf 68727597867123) (lf 16241279066))) (node (node (lf 84122371432583) (lf 62126769446953) (lf 999917878962176198) (lf 105562780467216)) (node (lf 14161436819) (lf 1116998272785121432) (lf 123160269340878) (lf 16241279006)) (node (lf 18144022470681) (lf 127007486189767) (lf 549498535348551722) (lf 126456722931776)) (node (lf 127005338427527) (lf 8781587041621250719886) (lf 70376865202264) (lf 16644874360))) (node (node (lf 11476885643) (lf 133602945179827) (lf 123709622509769) (lf 95667712540696)) (node (lf 100615582834823) (lf 12953559213) (lf 1013430876934635680) (lf 1876131)) (node (lf 35736342700049) (lf 14564335817) (lf 68727060930667) (lf 1597552)) (node (lf 1400875) (lf 62128917192721) (lf 4722929499901061333052) (lf 16241361010))) (node (node (lf 113809185431691) (lf 2007221) (lf 4501428942933745877066) (lf 10940022812)) (node (lf 10268876937) (lf 4722659250934311682080) (lf 1892455) (lf 117659421818926)) (node (lf 1008911880453062808) (lf 927853687049044106) (lf 576522881958805552) (lf 13825441870)) (node (lf 15906218155) (lf 133605092925651) (lf 8658034801) (lf 15906218155)))) (node (node (node (lf 10134560903) (lf 1071953480082866342) (lf 423386749323591702) (lf 3342691)) (node (lf 7674638256168252850316) (lf 16711606441) (lf 6510338135) (lf 12885426206)) (node (lf 121506572181645) (lf 1745101) (lf 66528037642313) (lf 128655075131446)) (node (lf 1026919682631073954) (lf 423381800648753166) (lf 68727597867061) (lf 126458870415456))) (node (node (lf 110512261177481) (lf 97318524526737) (lf 999917878962077846) (lf 9664413712)) (node (lf 86321931657363) (lf 103366039781530) (lf 4722803383716721328160) (lf 11678277678)) (node (lf 18144022437905) (lf 127008023109831) (lf 131407546245323) (lf 136352327729216)) (node (lf 8486285992611741450374) (lf 1712209) (lf 16712016089) (lf 15435956326))) (node (node (lf 95118293049483) (lf 16308953267) (lf 119311441666201) (lf 113259898847256)) (node (lf 118209782145159) (lf 106115557138589) (lf 106994141370980030466244642) (lf 917539)) (node (lf 88521223381137) (lf 15638012041) (lf 130307833233612) (lf 1015875)) (node (lf 11611234443) (lf 114912858284177) (lf 1056863) (lf 11611234443))) (node (node (lf 113811198697611) (lf 34088551858214) (lf 4501428942383386017818) (lf 13087506460)) (node (lf 1269787) (lf 12953559201) (lf 57181517430822) (lf 15369355310)) (node (lf 352291) (lf 14027432139) (lf 549502933931933746) (lf 126458199326806)) (node (lf 12684992653) (lf 963886882651390098) (lf 8657969217) (lf 12684992653)))) (node (node (node (lf 11208351879) (lf 1450033) (lf 119311441748167) (lf 3252619)) (node (lf 10403094675) (lf 16711590041) (lf 6376087631) (lf 14362001438)) (node (lf 8117288054694580748428) (lf 1630279) (lf 136904835915945) (lf 12214829110)) (node (lf 100617059377319) (lf 131405666967751) (lf 134706483601589) (lf 136354475212896))) (node (node (lf 1138699) (lf 106114751766673) (lf 53332287348761) (lf 128652524994576)) (node (lf 954862087519248530) (lf 11946770586) (lf 123710025179345) (lf 12886237248)) (node (lf 53328528793617) (lf 7896134315035445444742) (lf 131407411962027) (lf 14362894422)) (node (lf 1384615) (lf 44535523123217) (lf 8389615707) (lf 15704391786))) (node (node (lf 918820095555379338) (lf 4094074931) (lf 136903762026649) (lf 15369175064)) (node (lf 963870386017198214) (lf 4362592303) (lf 8929278099347788546210) (lf 16644333688)) (node (lf 123705863938193) (lf 58829979623499) (lf 16040943791) (lf 123159127523406)) (node (lf 15772016811) (lf 1008921229322191048) (lf 778303) (lf 15772016811))) (node (node (lf 927837190414786694) (lf 12282388647) (lf 68725718605853) (lf 123155772080156)) (node (lf 10404098780955983101962) (lf 811075) (lf 131407277777095) (lf 133052584837166)) (node (lf 1466531) (lf 14832771277) (lf 134706483716275) (lf 136353804124246)) (node (lf 1433647) (lf 7852466261) (lf 3293443) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4e31c82290de5 0x1f5611482330dcd 0x1f5431582270c5d 0xf0424c83908faf) (w 0x1f6e1a7831c8fb3 0xbc23eec0650409 0x67427c47df844a 0x1e5c289879e8fc3)) (q (w 0x1e6c22386648fc7 0xf4c1d847e58f92 0xaea3f4c0750fcf 0x136428347eb81ee) (w 0x1fbe22b831c8fdb 0x1b923f8c5130b51 0x12e23f9c2df05ba 0xf3c31e47f58936))) (q (q (w 0x6fc14347f78f6e 0x1fee12c80148ff3 0x14923fec2dd04ed 0x741d947ff8386) (w 0xf4c1eb831c9003 0xf5e1c5831c87a7 0x80a401c1df0439 0xedc25c4805833a)) (q (w 0x202612b82b8900f 0x1a4a405c22705e1 0x54425c480d83be 0xb9434b480f879e) (w 0x34421b48118e0a 0x10412481fc9027 0x65c025807700de 0x126c3504041801a)))) (q (q (q (w 0x12843514815892a 0x18e240ac8150f06 0x5240bc141027a 0x169240cc17f04b6) (w 0x14642b6481b84de 0xd3c21b42238446 0x144c27b481d868e 0x208628985ae903f)) (q (w 0x1342a348238bce 0xb043f548258432 0x5640ad872a8fd7 0x20a60d68508904f) (w 0x65a415c2e105dd 0x1b1c00a482d8536 0x126c25b482f8e7e 0x20c624e86a08937))) (q (q (w 0x20ce3ac85bf0e85 0x209c41ac5eb0e71 0x17b43d0482782b2 0x56c41385f9106f) (w 0x1d0c3658014904f 0x20e608081030d97 0x20ee37187590029 0x1afe39186bf0029)) (q (w 0x1b3636687450029 0x182418486010c21 0x20fe19b83aa907b 0x20b2420c1f505f9) (w 0x11343f7482d8542 0x210e2b285e48fdf 0x211639285650dcd 0x52423c3d10639))))) (q (q (q (q (w 0x29407046cf8d9e 0x1c2435d80149093 0x213611a82fc9097 0x1c72427c1ad050d) (w 0x2146388870d087a 0x214e3d986e31059 0x1b8c3818235032d 0xb3c41648558f66)) (q (w 0x174235dc7130d76 0x8e438148578b76 0x1b1c0cb485590aa 0x1b8c0cb46c78eea) (w 0x180430446e38f66 0x1dc10e46018306 0x12410e460983ba 0x2ac13f801510b3))) (q (q (w 0x216e0e982bd0572 0x179242ec2dd0d29 0x13b42c3485f8952 0xae2431c4e710c3) (w 0xa1a432c2bb009e 0x85a433c17b02fe 0xc1421c486983be 0xb8c373486b8602)) (q (w 0x21be0ef854690db 0x1792438c4d90a89 0xfac23948738956 0x17bc2fb873690eb) (w 0x1a8c2fa86ac90ef 0x17bc2fa879e90f3 0x19ac2f4866490f7 0x21fe1ca86ec90fb)))) (q (q (q (w 0x220634984a50ddd 0x220e37684a70d25 0x1dc2418c8310d3d 0x20c641884a50942) (w 0x22160d685630a19 0x1782443c1ad0439 0xb1c38148898b76 0xb7c349488b8ce2)) (q (w 0xb9c373488d8d2e 0x143a446c88d05c2 0x1e42447c301060e 0xbc2448c6b10942) (w 0x216415e489385c2 0x5242cc5e303ba 0x5244ac6b70dd6 0x1c9a433c86b10ce))) (q (q (w 0x1b1400a48978832 0x134c35546c58e7a 0x99c05f48998d5e 0x139c276858484cf) (w 0x22760ee82189137 0xb9c103489f80ee 0x11341f884329143 0x228e0bd81b687e3)) (q (w 0x21ec3cd85f10f91 0xb3412682b890f7 0x1442a384de914b 0x10f438048a7801e) (w 0x11fc3c148a98dde 0x151a455c67f0f42 0x1562456c1eb03f2 0xf92457c4eb0702)))))) (q (q (q (q (q (w 0x16b2458c313062e 0x31c13d48b38b1e 0x22de19d83b2916b 0xab245cc2c705d9) (w 0x16b245dc18b0322 0x12c04848bd8882 0x153c29748bf808a 0x230e289856a9183)) (q (w 0x1e22462c1bf0369 0x16b2463c70f033a 0x153c2e648c9888e 0x233612582b89197) (w 0x7341ac48cf839e 0xf3c114856e91a3 0x98c13582ba91a7 0xafc0f581e491ab))) (q (q (w 0x18842fd48d78576 0x18862c786b08bf7 0x173a46cc0c304f5 0x188435948db8582) (w 0x2376125827c8c43 0xeca46fc54f0ba5 0x92c13c48e1804a 0x239616082ec91c7)) (q (w 0x66413d48e78576 0x6d60bd81b491d3 0x1372475c19d0411 0x152a26ec18109ce) (w 0x152a476c04f00a2 0x15c2477c04b009a 0x67413b48f18452 0x23d60cc827691e7)))) (q (q (q (w 0x81a47bc2290409 0x30c13c48f9833a 0x1fbc066843091f7 0x7c410c48fd8026) (w 0x6f410c48ff83d6 0x12ee1e784ba9203 0x9e2481c24b04ed 0x14442d74905818e)) (q (w 0xafc0be88d6920f 0x1bf4112864091af 0x242e0ff82271213 0x2082484c7d71211) (w 0x73c298490d8bae 0x244624985e4921f 0x10cc19684490639 0x128439449138872))) (q (q (w 0xcb421b49158d2e 0x153c2b74917889e 0x246e0df88a29233 0x16aa41fc561107d) (w 0x102418e491d8a26 0x24860138436923f 0xc72491c3490865 0x10e2492c449089e)) (q (w 0x118418e49278672 0x24a60c582ae88c3 0x168a495c4030639 0x91a496c5b904de) (w 0x1792123c2490316 0x144c2b64249873e 0x24c613182a8925f 0x24ce2dc81cd0a45))))) (q (q (q (q (w 0x211a49ac54f0ad5 0x7e4420484787aa 0x246c1434937915e 0x195432680149273) (w 0x13341cf842e8c9b 0x24f613582fc9277 0x24fe0c68191048a 0xc2400085fb0c19)) (q (w 0x2cc016802b0bf7 0x50c07280e7016a 0x158c2af84da8057 0x2ce13885a4805b) (w 0x15e02b82d90239 0x2d621984030991 0xab2072c1850029 0x24b2073c2fd038a))) (q (q (w 0x161a0c2c5b909da 0x95c143460d89a2 0x13341bf84c89283 0xc4418b84671287) (w 0x251e2898570928b 0xafa4a4c229040d 0xb3c15e494b84ae 0x20f641e8182929b)) (q (w 0x16e44a7c58d0ba1 0x132c1a784c892a3 0x1bb425186ee92a7 0x255e23f85d292ab) (w 0xc7226dc4e709b5 0x1bca01bc18f006e 0x1ce24acc6ed0932 0xcfa4adc5eb0bf2)))) (q (q (q (w 0xc5c247495d8692 0xf3c25c448d891a 0x7640df8196891f 0xaec15f828704d6) (w 0x1fbc409495f84ae 0x258e206858492c3 0x259629084550b71 0x10e24b3c1cd0b71)) (q (w 0x19431649239246 0xe1c04a49698dca 0x156c438496b86fe 0x25b62ed841690e3) (w 0x25be06a80d70029 0x132a4b8c2570b15 0x17824b9c16907b6 0x16124bac4950bd6))) (q (q (w 0x17b445c497789b2 0x25e62f982ec9173 0x131c264815f07c1 0x17824bdc3170626) (w 0xf041c9497d8bee 0x16f42a7852c92ff 0x6c1a6803a8a5b 0xfb41f485fa8037)) (q (w 0x118c22e831c87d3 0x116e22d846087db 0x17141b080f908e9 0x17ee1b0853288c3) (w 0x260613482710571 0x16ba4c1c3c30971 0x19224c2c513088e 0x10e24c3c6230262))))))) (q (q (q (q (q (q (w 0x11d24c4c4ad066e 0x8724c5c5bf08f6 0x161a480c5651202 0xf2c2b5498d84ae) (w 0x16fc37845158a2a 0x6cc0c58558931f 0xfdc284858b04fe 0x151419f83130696)) (q (w 0x14924c8c4d90bc6 0x9fc2c349938b36 0x26560e1831d1326 0x1bcc4cbc3c10ad5) (w 0x266637583f70952 0x16142c582690b49 0x1c042f789991337 0x2654189851d0dfa))) (q (q (w 0x143c28881c30366 0x1bac37b86b70a0e 0x26562a684d90bc6 0x266623d85bf0b99) (w 0x166c38087030be2 0x1614379831d0b1a 0x264421384a90662 0x153437686f1132a)) (q (w 0x152c2a2836d06d6 0x178c37586f70d6e 0x78c1b5c00b09b2 0x10d4226864e9323) (w 0x10624cac0c10186 0x267e327899d818e 0x10624d0c0c10831 0x22b442049a38882)))) (q (q (q (w 0x1622416c5e3105a 0xaac137884184c6 0x238c2c449a5905a 0xb9421a840b134f) (w 0xc9c4d149a98186 0x36406189a90dde 0x1be400584930d26 0x26a6372864f1322)) (q (w 0x9e4160824b0575 0x1b9c0a089ab85da 0x1bdc35b80eb105a 0x26b637986e505ca) (w 0x19c4d7c3c30725 0x10d44ca89ac9363 0x1b94254844d0d26 0x1bac4c883411352))) (q (q (w 0x5944d249958dda 0xf1437e40338066 0x18ac033887f134b 0x124c37b86b70066) (w 0x269a019c6930dda 0x21fe17280f50822 0x59c37389091125 0xcc43f812d02ca)) (q (w 0x12bc07080c908ba 0x1b942d3800b0d26 0xc9c37583411352 0x1be437689950dde) (w 0x124c20c40339322 0x117c063864e90ff 0x112c377832710fe 0x1bdc2cd89330876))))) (q (q (q (q (w 0x1bf24cac6f90dca 0x32420c49a78bde 0x1c044d380329353 0xce4c886ed132a) (w 0x21fe256887f0ddd 0x124c0378807075d 0x1bcc09d88078bc6 0x1bf24cac6930956)) (q (w 0x4ec4ca862b091e 0x24cc21d845f0c9e 0x1bcc24986f70b36 0x1bf24cac6930956) (w 0x26b625586f3130a 0x124c1e483e9082d 0x12ac40386f28793 0x18ac1e484b887d3))) (q (q (w 0x21fc192832b07d2 0x124c37a86b50dd2 0x1bcc37886f9007e 0x1bbc34980c90956) (w 0x20b4373403f895a 0xcae0968141064b 0x22a44d6864f007e 0x1bdc35b89950e02)) (q (w 0x1bcc34984ad0df2 0x17d437e403f8956 0xd0c379803f0793 0x1bac01984ad0956) (w 0x12e2019c9910dca 0x10ec22f864f0276 0x124c37b859b1266 0x193c19584b8807f)))) (q (q (q (w 0xfc38088a9135a 0x1be424986f70d6e 0x12b434984ab0de6 0x1bcc1d783c9076e) (w 0x1bac25684ab0686 0xcc02489910bc6 0x166c2258932807f 0x1bf428989968657)) (q (w 0xcac38083e98a9a 0x1be437b84a90de6 0x117c4cf48078dda 0x1bdc2cd89330876) (w 0x12d2416c6e50926 0x26a4349487f88fa 0x267e09d8692932b 0x26a627985130df9))) (q (q (w 0x1c024d6c5bf0e05 0x1bbc193882d1352 0x13c2a584d1100e 0xfc37685e30066) (w 0x20b2019c9910df2 0x1c0419586ef064e 0xfc3768033134e 0xce37b89910df2)) (q (w 0xfe2cd89770655 0x1bca195c1e31295 0x12b437684a907d2 0xfc38083e98df2) (w 0x76c2ac403f8dee 0x201e18b86f706d6 0xfa416c4470969 0x11ec25a403f900e)))))) (q (q (q (q (q (w 0x26ce19580329323 0x117c327899f0971 0x1bdc2cd89330876 0x124c25c49b58926) (w 0x26de1db84ab0de6 0x50432782910dcd 0x26d445489b7133e 0xebc34986f3076e)) (q (w 0x267e02485e30956 0x166c4dac2570b11 0x152c26889a8936f 0x1bb419385e3009e) (w 0x1c0440386f90dde 0xd0c4d9899f136e 0xcc40386eb007e 0x116c1e486f28067))) (q (q (w 0x1c042cd803f9266 0x201c01983c9934e 0xce18b86eb0dee 0x19c2403c8db0579) (w 0x173c23f82c1024a 0x16fc40348db8b9a 0x166c3808703134e 0x14e437885850b1a)) (q (w 0x1534019805300a2 0x201e19384188067 0xcc2cd88190b11 0x14ec15f499f8dd6) (w 0x26ce37588190b16 0x1bca4dbc47b0b99 0x153425586f11332 0x26e624284b49333)))) (q (q (q (w 0x266437683271351 0x1624268858d0e06 0x1bbc4d980ab0b16 0xcc00a86f907d2) (w 0x267c38086b70dd6 0x266640c858a87d3 0xc5c37586f70791 0x266426c83e90793)) (q (w 0x1c0a019c6eb0066 0x4ec25a83e988f6 0x193c24986f10d26 0x10ec22d845f0de6) (w 0x1bac37b859b1266 0x5044bc445f862e 0x41416886e7111a 0x14ec15c82bf0582))) (q (q (w 0x14001897104ae 0x26dc38149998d26 0x193a4cfc9ad0b1a 0x4b409d8141064a) (w 0x1bcc45483e9096a 0x12b425586f10d26 0xc9624986f70d6e 0x12a437989990065)) (q (w 0x26664d685e087d3 0x26ce37282e50926 0xfa634986f107d2 0xae42cf88ad032d) (w 0x250429d8589034a 0xc2229dc97104ae 0x268429d459f8c22 0x14ea308c6f70d6e))))) (q (q (q (q (w 0x1844220864f019e 0x1a4c4d986f70d6e 0xfa437783270de2 0x117c38083250dda) (w 0x1be401985e30926 0xfa617286e4864b 0xdbc255899f0de5 0x161418b86eb0de2)) (q (w 0xc2a683250a72 0x9c28443258066 0x62c4c9850708bf 0xc5c26c85850ab2) (w 0x14e41e483248a73 0xce37b85e30066 0x1792192c7f10df9 0x144c27943c98aba))) (q (q (w 0x184601983c88a77 0x16fc2c6854d136d 0x26a437c47f18e06 0x26a617288fa9343) (w 0x12ca4d9c5bf0bc1 0x26ee38189b788f6 0x16144dec5350bc9 0x10bc4e0c40b137f)) (q (w 0xcc2cd89be9387 0x15344cf89be938b 0x271e0f18818933f 0x1bb4193849f1329) (w 0x25c24cac6f90dca 0x265401985e50a6a 0x1bac1a089c30dde 0x265601986f10c22)))) (q (q (q (w 0x131c264816507c1 0x272e18b840d1393 0x10ec220864f137e 0x267c3798701132a) (w 0xd044e186ef138a 0xcc37886110dd6 0x265626889a08c23 0x524cfc2e50bc1)) (q (w 0x10cc1a080a706da 0xc9437c49c3885e 0x1442df88da938b 0xc9c1c848db808e) (w 0x273e1db856a939b 0x10ca4e8c0f90d25 0x27044e9c42f004a 0x1c042c689c49383))) (q (q (w 0x26f42c549d58b36 0x275e0a984b4937b 0x26844ecc3270dd9 0xec401083aa93b7) (w 0xcc4ea89be93bb 0x277e37b893293ab 0x18444e088a90b36 0x272a4f0c43b0066)) (q (w 0x1c04220864f0792 0x1bbc4df843b0b36 0x1bcc01986111382 0x1c02308c9d513c2) (w 0x135c4d049c18a76 0xecc309831f0c2a 0x18ac18480730c1e 0xedc1e583cf078e)))))))) (q (q (q (q (q (q (q (w 0x1ad637a86b50dd2 0x25e2374c99f0d25 0x7bc2ac46f59116 0x222c46d854a9117) (w 0x1bac21980a7002a 0x14e401983170a9a 0x163435b86f70ab6 0x162c20684110816)) (q (w 0x184426c85850e06 0x6cc1b687fa8067 0x152c2838509067e 0x13640c581ef1326) (w 0x1bc401985590ab6 0x156c29c83170dd6 0x16142c586b70dee 0xfa019c61109b2))) (q (q (w 0x136401fc6eb0dee 0x269c380859b0b0a 0x10ba019c3170066 0x173229cc9d30682) (w 0x27741a146118b1a 0x4fc25b43438756 0x1bc349862b079e 0x1adc1d889dd002a)) (q (w 0x16223fdc4950dd6 0xf042b7488b8c22 0x1b9424a86e891b7 0x24cc21d84b29327) (w 0x230c38049cb8dee 0x1bf42f4899293ab 0x222c12b87030b7e 0x1bf42f4854d08f6)))) (q (q (q (w 0x24ca445c7030b7e 0x15fc4e0899388a2 0x1bdc4e3854b09a2 0x157437c86fd0dd6) (w 0x278e22884c693c3 0x27842c584d11382 0xeac4ee8343063e 0x1be437e86eb0aba)) (q (w 0x95c4ce86e49383 0x10ec23283270c9e 0x16944f184c70dde 0x26fc24f86f704d2) (w 0x1bcc4e086ed0df2 0xdec1c283811116 0xcc37b86eb063a 0x16fc4cf488b937a))) (q (q (w 0x26f612b86e4933f 0x10624dfc693133e 0xb944de49c1818a 0x1bf42f489be937b) (w 0x167414b8196937f 0x16244cf86e51036 0x222c2498693137e 0x1bf42f485550d6e)) (q (w 0x1bac019831d0e06 0x265a445c6f10dee 0x9c4e349bf8bd2 0x147c28389e18a12) (w 0x152c13481970b4a 0x13642ad85850b16 0xc741bd85551116 0x1bac37b86b70066))))) (q (q (q (q (w 0x17d42c089ca8067 0x17d4308488b8dfa 0x14d444585869397 0x1bb41e089cb0bca) (w 0x1bf4019854d0792 0xd0c1fa87fa8a6b 0x14d23fdc5f50dd6 0x125438185bf08f6)) (q (w 0x222e20289328a6b 0x15744e5c9bf0dd9 0x27943fd89ca93cb 0x15341c0870308f6) (w 0x14d438085130066 0x1fee37c86fd0de6 0xd0a4e5c5f5132d 0x272c376855d139e))) (q (q (w 0x144c3fd831d07de 0x1bf42fa85350e02 0xcc2a686eb0dee 0x105229ac6f30df2) (w 0x10044ef47fb864e 0x1bf24efc033080a 0xdb400a856b0d6a 0x1c0428989cb0dda)) (q (w 0x1adc37e85f513be 0x14dc2a685270ae6 0xdec18e83f307fa 0x1be401986f70dd6) (w 0xff637886f30a6a 0x14d61c28381098d 0xfbc2288537863a 0x131c21d84148d6b)))) (q (q (q (w 0x1bbc1f383850702 0x222a4efc55d12aa 0x277a445c31d08b6 0x2766377855d13b2) (w 0xd0c37689550ff5 0xe04263843b13b2 0xf9c445837b070a 0xcc1fe86b50dde)) (q (w 0x1ad637c86f70dd6 0x1c024ecc2e50d25 0x131c4efc43b1042 0xe041c28701134e) (w 0x279e1e2856a93cb 0x1ad437e89e507f9 0x110420a49e58df2 0x2724376864f064e))) (q (q (w 0x100c26349e98aba 0x1bdc375831d0802 0x273c01983fd13ca 0x269c2a686fd0a26) (w 0xff637c86b50e02 0x17342c6893313a9 0xf04381847b131e 0x12b420e86ed0de2)) (q (w 0x1be4019854d0dee 0x1ad637e85f507fa 0x1adc172895f0dc9 0x17844afc6930dee) (w 0x263e2df80a9015a 0xcc37586f107ee 0x1bf42fa83fd0926 0x275638183170d6a)))))) (q (q (q (q (q (w 0x22a428985f50b5d 0x100420289330e02 0x1bdc35a89d5063a 0x1bf437c80330dd6) (w 0xfdc4c787028d6b 0x124c01986eb062e 0x1ad437984a90de2 0x594315498f87fa)) (q (w 0x1bb41db89a5099e 0x1104327856b0956 0x100c3808513082a 0x263c18e888b0802) (w 0xf9c2a686eb0dee 0xc9c37e84930066 0x12a437784ab0dda 0x1be41fe86b50de6))) (q (q (w 0x1ad62f4870287fb 0x17821fec6fd07fa 0xf04259498f911a 0x7bc1ad854a934b) (w 0xfdc18b855908de 0x143c012828693ab 0x27ae2ad85e493cb 0x6fc28449ed87fa)) (q (w 0x15540cb49ef8a3e 0x27c6202859d063a 0x141c3768511132d 0x14224cbc427095a) (w 0x161a4f9c51f034e 0x27524fac59d049e 0x1fc42c380af132e 0x156c26c83e70a9a)))) (q (q (q (w 0x27b424986fd07fa 0xcc381847b0b7e 0x27c23f8c6f70dd6 0xcfc2c385070a3e) (w 0x156c26c8005015e 0xdbc001836a932f 0xc5c2ac81ef0a96 0x12ac254899707ee)) (q (w 0x156c26c87f10de6 0x1bdc375803307fa 0xdae37889ed0d6e 0x141c2848027067d) (w 0x141c3ff850e932f 0x1fc63f886f08fff 0x109c1f7841f0a6d 0xce01986eb0dee))) (q (q (w 0x12ac4cb81cd0a49 0x1ffc375803313da 0xff426c855b06d6 0xce3f886f30dee) (w 0x1c0c1b5c5e90df9 0x131a019c03307fb 0x3dc2394537939e 0x1c0c24a89b68fe3)) (q (w 0xf0437585390876 0x26de2ae86fd0dda 0x17924e7c47b096d 0x14e24dbc6f1136e) (w 0x26dc37984510792 0xb944cc49b78dd6 0x27b6149888c93ab 0x1bc44ea86e51332))))) (q (q (q (q (w 0x26de4db84930d26 0x1bbc24b86e90dc9 0xd0a374c6f10b7e 0xc742ae884706ce) (w 0x275607b84748687 0x255437289d91365 0x1bac37486f30686 0x1bf435a89b70dee)) (q (w 0x1782374c7030de2 0x1bf435a89d993da 0x1bc42df86ef092e 0x1ba437e86b5136e) (w 0x27de0af862a93e3 0x27e61db83c50996 0x16fc37e86b50bc1 0xd0c4aa86e913da))) (q (q (w 0x1bdc37589f10de6 0x1bc437e86b5136e 0x27dc26743438e06 0x1b92374c3b7078a) (w 0x16fc349899f13b2 0xd0c24986fd0d6a 0x16221a1c7030de2 0x11a24cfc2571036)) (q (w 0x26de217843901a6 0x12ca184c60f0611 0x1bc2307c3c10bde 0x27c630789d988f6) (w 0x27de2df84a10bc1 0x267c37249fb85ca 0x267e37b869313f6 0x267a4fec9a10e01)))) (q (q (q (w 0x1bc437e87010bde 0xc9c27943438686 0x144c2f785a8933f 0xd0e1a1870293ff) (w 0x223417282910dc9 0x183c223864f0bc2 0x4ec25a460f8b7e 0x280e22885389403)) (q (w 0x27b634989ed07d1 0xe52502c0670725 0x78c2a34a0780ce 0x29c4e1855d002a) (w 0x112c21989d30a72 0x26ea4e1c6eb0d6e 0xfc49983c10876 0x1bdc2ae86ed0dfa))) (q (q (w 0x22042f2859b062e 0x32413c49bb8de6 0x26ec22d89329413 0xcc37586f71386) (w 0xd0c2cd8589062e 0x124c4d949bb8de2 0x26ee38189bb13da 0xfe2cd8317007d)) (q (w 0xd0c01f89bb0de1 0x14e44548324807f 0x1c0437c86eb0792 0xd0c205858d007e) (w 0x15744ca8542864b 0x10bc29c831f0732 0x16a24cac4c70dd6 0x1bf432785130882))))))) (q (q (q (q (q (q (w 0x1b9a2d4c55d1392 0x25ec1f081690dea 0x132409684c7062e 0x1bbc2d485e48deb) (w 0xcc19286f3132a 0x1be401f8701062e 0xd0c206840b0b1a 0x1bb44f886fc864b)) (q (w 0x1c0422486f30792 0xd0c381843b007e 0x1be42ae89da8b53 0x1bbc2f2858509a2) (w 0xc9401f87010b52 0x26560b3888c8b53 0x267a4ddc9bd0d25 0x1bf4377899f8a26))) (q (q (w 0x1bac2ae86ed0a72 0x134401f87010df2 0x17942d483250b0a 0x16a62248538864b) (w 0xf24375895912aa 0xdba192c343064a 0x15142a1895580a6 0xfa61f4869292b3)) (q (w 0x26ec4d389f70e05 0x1c042c486f10d26 0x276c37c49bd807e 0x1bac255895909a2) (w 0x27124e1c5e30e02 0x16344e186f31152 0xc9418b86ef137a 0xd0c01f8701134e)))) (q (q (q (w 0xa4432743438066 0x183c37e48a98dca 0x1bc4381847b0d26 0x12a425686f30dda) (w 0x269c19284930686 0xaea01fc03f0e02 0xcec40c432585a2 0x166c3ff89550687)) (q (w 0x14c2c58585062e 0x265a307c6eb0dee 0x25564f184c70b62 0x265c28f81d9032d) (w 0xddc4cd89550952 0x183c18e837906ce 0x161413486eb0dee 0x13642c5855b0a86))) (q (q (w 0x1adc019803f10e2 0xd6c3ec86ec8c1f 0x1bdc3ff831f0dfa 0x1bac37b87ff0686) (w 0xcdc217434380a6 0x21c42cd83428fb3 0x13642a185850b16 0x1bcc01f855b0066)) (q (w 0x9640d943438c1e 0x1424013801513de 0x16144cd85b30a0e 0x1adc438858b00a6) (w 0x150c37b86eb0686 0xfc2ad803309b2 0xd0e0b4888c807f 0xb34372828f032d))))) (q (q (q (q (w 0x223417282b9059e 0x160c37b86b70d26 0x127c2f0803f0a7e 0x1bc42df855d0dda) (w 0x183e37e87030bd2 0x100c44589e90e01 0x1bac37b83170802 0x127c2f1803f07ce)) (q (w 0x26f637c855d0dda 0x6de14381bf036d 0x6dc37289fb0d25 0xfdc00280a9015e) (w 0xfc37586b7137a 0x6de38186ef0de2 0x131c37c89df0df9 0x15241bc837713c6))) (q (q (w 0xc7430785e30066 0x1bac01f81b707de 0x26ec2f049bd8dee 0x272607c84729387) (w 0x1c0c2df8671093e 0x122423c83e70d26 0x1bdc37583ef063a 0x157437686f1036e)) (q (w 0x271438049db807e 0x270a4efc43b08a2 0x1bc438185bf093e 0x4144b7895e9387) (w 0x223417281610dca 0x78c37586b70d26 0x127c2f184c91332 0x277c2ae86ed0de2)))) (q (q (q (w 0x276c4e185870b1a 0xfc0db83f5137a 0x1ad4307855d0dda 0x222c4fe41b78dfa) (w 0x1be419386eb0dee 0xafc028836e8c1f 0x19c31546b58a8e 0x12ac30786ec8d6f)) (q (w 0x26ec2c384d10bca 0x1bac18e8405036e 0x1782307c03f0dee 0x1bc42df895f9102) (w 0x183e377860f0e06 0x99a26ec30709b9 0x60426d40a18142 0x6ce0bd81b284cf))) (q (q (w 0x168a1fbc30507ed 0x60426f44db89da 0xcfe180833e89bf 0xfe212ec17f04b9) (w 0x5f40f243f9860a 0xdbe181836e83cb 0x6e21fdc30507f5 0xc041a041b982f6)) (q (w 0x168e276881a8683 0xdc22d2c4ed0b49 0xc0c1b943718606 0x148e274852286e7) (w 0x1562292c4e90a49 0x13ac2ab455989d6 0x206e256883e8aaf 0x231241fc2e91211)))))) (q (q (q (q (q (w 0x60401648c582f6 0x2426180895c805b 0x2232059c40d0165 0x12a44f1495d85d2) (w 0x146e271851a92df 0x13522ccc4e50b31 0x5e426b44d582f2 0x135e14886ba82f3)) (q (w 0x227a1f8c0cd07e1 0x12b449346bb8aca 0x245e2548916913f 0x1fa2493c5f11191) (w 0x12544c547e98aca 0x203e2fa880e9317 0x123a111c5ef0445 0x16fc4ba49998bea))) (q (q (w 0x25ee243897a92eb 0x244a453c181114d 0xb9413c491390d6 0x270e24b8418937b) (w 0x26424edc5bf08dd 0x17d42b549df892a 0x27a624a847293c7 0x216a4f8c4a7140d)) (q (w 0x17c44c2485b830e 0x267621f899c940f 0x225a505c5f305e1 0x17d425d4897922a) (w 0x17fe2ff80008977 0x60a000c5fd0001 0x181c0c145fd8c0a 0x630f80008307)))) (q (q (q (w 0x17fa2fec61b0bf9 0x184c18445ff8c26 0x5ee0bd80148613 0x520c4c1890029) (w 0x5f400a41818302 0x5fe0bf801482fb 0x520c3c1870029 0x1b4400a46058d22)) (q (w 0x184e36e80148c0f 0x5230dc6d90029 0x1b7c00a461f8cde 0x1a4636a80148cdf) (w 0x65a00ac6290029 0x340cb4007800e 0x460088196801b 0x13520cbc6c1032d))) (q (q (w 0xbfc0bc44d585fe 0xbfe27084d482f3 0x1b3a0bcc4e102f1 0xc1c13344d58e8e) (w 0x137e27384de89c3 0x2ca016c4e70059 0xc1c0c040b389da 0x65e3a381968303)) (q (w 0x181a302c69b0c09 0x1d4c30946078e92 0x186e3a7861a8c27 0x19ba30fc6770c3d) (w 0x1d3434846298eaa 0x5631880148cdf 0x229a33bc49912fd 0x12a44894691809e))))) (q (q (q (q (w 0x1b3e2f589de8d83 0x183a368c5eb13ed 0xc7438183ef06d6 0x183e37b86eb007e) (w 0x10ec28885b913f9 0x161c268841509e6 0x105637c803f07ce 0xe5a279c1b70bc9)) (q (w 0x4a623b841b0252 0x15f42a1835b135a 0x6dc1f38033082a 0x2bc34984930de2) (w 0xfc307831707ee 0x1bbc25586ed064e 0x6de37c84f30952 0x2bc0bf833d07ed))) (q (q (w 0x13ce4f581b6882b 0x2bc2c385b30b45 0x265c1b7831707ee 0x14c27984a90956) (w 0x1364438855b0a86 0x1bac019803f036e 0x11044ca864e807f 0x6de2f389c50bc2)) (q (w 0x6da279c3611399 0x1bc42e286ef1102 0xe7c29c41b78df6 0x1c0c38081b7085e) (w 0x166c20684c70992 0x99c2c2858d0816 0x1c0a0dbc03f0dd6 0x1bec289856b0a9e)))) (q (q (q (w 0x1bf44458701007e 0x183e37c86eb0dee 0x183c4d3888b0e01 0x100c20084c7076e) (w 0x1bac37b831d036e 0x58433841b78bca 0x2bc2c3460f88fe 0x99c4dd85868dab)) (q (w 0x5fa36cc03f0dd6 0xfda36ec00d000e 0x1b7e2c286d58daa 0x1284349474788a2) (w 0x17843a9c6f10e93 0xfc37d86f10b8a 0x229e2e285e09117 0x19c236cc6d91115))) (q (q (w 0xd8423749139172 0x257e228895e92ff 0x1a4c32789a90dc9 0x17b437381670526) (w 0x1c044a1824b0e06 0x1bac1338587134e 0x27160db86d9007e 0x1c044e284510da9)) (q (w 0x99c36c8585134e 0xfc0db83170dd6 0xc5c37b899a8dab 0xfc0db86eb04ce) (w 0x269e1e885668db3 0x11e42e6854f0df9 0x163437d86f10b8a 0x271601f86d50e06))))))))) (q (q (q (q (q (q (q (q (w 0x14e424f84f30ddd 0x131c1db83d10dda 0x1bec37886f9138a 0x257c01f81b70dd6) (w 0x1bac133858b1376 0xfc37d86f10b8a 0x13c0f246d98db2 0xaec15c819112bf)) (q (w 0x24e24e2c0b30b4a 0x19c24e6c0050152 0x11e4244847313a2 0x1bec37885c5098e) (w 0x17944d385df07ce 0x274601f81b70db2 0x58400181050575 0x6fc15788a305ee))) (q (q (w 0x119c210828704de 0x132c1f48995139a 0x2b446b4467938a 0x27361fb89c58016) (w 0x269c4e8846708a2 0x6dc18b803f0bca 0x6de36a86d90b02 0x1744233c7eb08e5)) (q (w 0x6de0db888a8dab 0x19c423c84610d25 0xd8423b46d98912 0x6de1fe81b69117) (w 0x162a4b1c40312c5 0x1b9a4d3c587080a 0x4b40b4815f1226 0x19c26787030c56)))) (q (q (q (w 0x13cc1cb840b076e 0x26ec09483e70b0a 0xd843498963134e 0x19c2489c5c5064e) (w 0x124c23c848908c2 0x1bc434984ab0dda 0x26ec4e6858a93a3 0x1bac13389130bc2)) (q (w 0x1bbc25586ed0926 0x1bc42e286f90952 0x6de01f86fb036e 0x6da489c0c91379) (w 0xd8429641b787fa 0x158437686fd139b 0x1341b849df8bca 0x1bc44ef86fa93ef))) (q (q (w 0x1bb24efc4d10e06 0x277c4b149fd8fb2 0x283629686fc93bf 0x1bc41b084d10e06) (w 0x1bea507c03f0df6 0x15842f24a0d941a 0x283c509c6ed1423 0x183c3ea4a0f836e)) (q (w 0x183e378856f0b9a 0x26ec2cd86f50e01 0x16144d389df0816 0x1bdc18e81b7141e) (w 0x183a37ac03f0dd6 0xf6437e862b0a9e 0x1c0c1db85bd0dea 0x163420584c70992))))) (q (q (q (q (w 0x277c37d8a0f0b0a 0x6dc37586f7063a 0x11fc4ed460f807e 0xd844bd86710e06) (w 0x1bc450886fb0dda 0xc7430783e70802 0xfc0db86eb0dee 0x183c50888828c1f)) (q (w 0x1344296460f836e 0x1bd637d86fd0a5b 0x18023eac5bd0bc1 0xb6417e42c5858a) (w 0x26ec29689a69107 0x11fc230452d86c2 0x1bf429685e093bf 0x124c37586f7063a))) (q (q (w 0x1bc42e284ab0dda 0x14b601f86fb0c1e 0x1c0a307c6b70725 0x2814349452d8a5a) (w 0x131c1db83db0c56 0x1bec29683610db2 0x1ade0db8a13007e 0x18ac1ed815f099d)) (q (w 0x19c4374839300ce 0x1a4c29689d113be 0x1adc25586ed06c2 0xfda35bc03f0df6) (w 0x1adc37e46d98152 0x1ba61e28a048d6f 0x132a4e8c1cd0a49 0x281624483db02be)))) (q (q (q (w 0x19c424489f90c1e 0x1bec1b086fd13be 0x27e616382ee8c1f 0xfc296860f0d25) (w 0x4a2307c1b71426 0x266c3ff83e7063e 0x171437b8a0d09a2 0x4a637d83610dde)) (q (w 0x1bac2db86f5132d 0x1bb409486fb06c2 0x14b418b85e30956 0x12a435b803f036e) (w 0x225201fc60f0d26 0x340088129800e 0x14b61f38588836f 0x183201fc03f0e05))) (q (q (w 0xf9c20b460d8496 0x3144b685e08c1f 0xfe01f86f08d6f 0xfa37ac3f50871) (w 0x15d201fc3fd0ea6 0xbf21fec58f09a6 0x21d244ac21f0582 0x134c4d048758b86)) (q (w 0xc7c2f2855d0df6 0x21d43778539085e 0x102423c869301f2 0x1bc424386710806) (w 0x1bdc18e803f0dfe 0x27224d0c6f90dd6 0x12a4377869307d6 0x19c423c89a11393)))))) (q (q (q (q (q (w 0x1bfc37885c3090e 0xfc37586f7063a 0x1d2638086f10e92 0x1bea4d0c8cb0df5) (w 0x28362e188cb13d6 0x28322bac4d10ae9 0x1c0423c87030b1e 0x272437e803f0dfe)) (q (w 0x170c243867108f2 0xc7401f86ff0de2 0x28363a486eb0dee 0x124c440849f13f9) (w 0x1d2450689fd8de2 0x1bdc18e84030812 0x102449947498dd6 0x1bac37b831d081a))) (q (q (w 0xd844ed4a0d8e92 0x158437d86ed13b7 0x283e1f585e50ab6 0x1bbc21784ff0bc9) (w 0x13fc507870289ff 0x11e450685b91392 0x19c420684030812 0xc7437885c3090e)) (q (w 0xfc37f86eb0dee 0x27f44c944ff8e92 0x100c20484ff1102 0x1bac37b831d081a) (w 0xa8c0db44ff8e92 0x26823a4c6f7053a 0x1bfc380858f0b86 0x15342b548818dfa)))) (q (q (q (w 0x48c04782fc9343 0x92c2bc408f85a2 0x163c1f585c30daa 0x105a2bcc03f0dfe) (w 0x272622086d5818a 0x56c4fec64f0d26 0x71411f8128941b 0xbf408181010512)) (q (w 0xb94168808f0dca 0x23e34986f7111a 0x133c25583e10bc2 0x11fc3388a0d0992) (w 0x1c0427f87030af2 0xfc37f83eb0b86 0xf840b4898e8253 0x131c01f86ff0b86))) (q (q (w 0x15e627f84a90992 0x4a437784a90792 0x1b960f785588253 0x11fc4404a0d8a96) (w 0xf84381808f0ce2 0x132426784ab114e 0x4a401f86fb09fe 0x1b5636a8692811f)) (q (w 0x1bfc1f5899513f9 0x170c1fe4881807e 0x1be421783e70e06 0x1bbc2bc8561073e) (w 0x1bfc26385e51102 0x27221cfc4ff007e 0x12a4377869307d6 0x1bfc4ca864f073e))))) (q (q (q (q (w 0x1bec04785e1007e 0x1bfc2e181290e02 0x1b54377408f807e 0xe7e00f817a8253) (w 0x1174327843b0251 0xc7422486ef07d6 0xfc37f86eb0dee 0xff62e185e08253)) (q (w 0x1fea047c129011d 0x163c4ff412987d6 0x23e04786f089ff 0x23a2bcc54f0b9d) (w 0x154441e408f8ea6 0xff437845518aa6 0x23c4f6803f0dfe 0x154e25583c8811f))) (q (q (w 0x11ca047c753011d 0x2f236ac0f908fe 0x27e0938123013e 0x6da375c0210871) (w 0xf9c23741b78dee 0x22062c785cc8ff7 0x10dc21780a907f1 0x15de268857693db)) (q (w 0x25624fec3310a0d 0xcf44094a0f8622 0x1fb62ad87ec9027 0x150a509c4d91335) (w 0x285e2ad8a1589b2 0x10ba30cc6010c31 0x163c4654a198662 0x143c1a585089437)))) (q (q (q (w 0x287e1e084b8943b 0x1bc2510c2710b49 0x25624d6c5e1135a 0x256626c8a1506f2) (w 0xc72511c33d086d 0x94c2c34a258666 0x28a608182bc944f 0xd6c3fd4a2b83c6)) (q (w 0xdbc00583f68ff7 0x271605789c4945b 0x16542a8822f05d5 0x8be2e985d10b2e) (w 0x152c2a181d90ab1 0xb3c0ec82bc8aa3 0xc4c1a389ec945f 0xc4c19889ec9463))) (q (q (w 0x28d61b083929467 0x12da51bc83f05e1 0xe143724a39890a 0x12da372c5430a96) (w 0xccc21b4a3b8782 0x141c01381b2947b 0x112c18e4a3f8a12 0x1474283444b88aa)) (q (w 0x27f628e89fc9483 0x1f6a521c0d71445 0x6ca3edc40906fe 0x142c01181bf0506) (w 0x2ac12e4a45886e 0x24b2523c2b9057a 0xa1a524c31306a2 0x93415d4a4b84aa))))))) (q (q (q (q (q (q (w 0xde44b74a4d85a6 0x63426d4a4f86ee 0x16d42c344db8a46 0x294e0ec82b894a3) (w 0x27bc51f4a5584ae 0xf042a789e294af 0x29662b385e493c7 0x210252dc2570575)) (q (w 0x16404848418b3a 0x158419b850694bb 0xce4400843694bf 0x298613882ba9003) (w 0x298e189832d13d9 0x2202532c04b0761 0x163c42b48818b76 0x299e1f9831c90af))) (q (q (w 0x1666184861d0b31 0x166230ec379123d 0x10ca1ffc26107fe 0x16122ccc3f501aa) (w 0x29a61f7891f8b36 0xffe2e983ff0b99 0xeaa3f3c3670fcd 0x27dc1d943ab86ce)) (q (w 0xafa4fbc3371036 0x168c2c44a6b84b6 0xde44954a6d84ae 0x6c419d850c9257) (w 0x29c620083f894df 0x12b421b80a90fb1 0xd543ff4a73866e 0xcbc5204a758a0e)))) (q (q (q (w 0x12b42f24a418ac2 0x29e64cc862a94ef 0x10ba53dc3eb082d 0xaea53ec32d07ea) (w 0x31453d4a7f9032 0x2a0e1f3841a9503 0x11d2542c35b08e9 0xdac4d64a8788fa)) (q (w 0x30413c436b8e06 0x2a2601180d8935b 0x1bfa51cc3cf1471 0x17642b74a8b9376) (w 0xdac14983e8951b 0x4b40ae8a78951f 0x2a462ec88b294f3 0x16ba549c5d910ad))) (q (q (w 0x22a228cc5d90a32 0x12da454c2e50276 0x176425a4a95879e 0x12d254bc12d06d6) (w 0x1a4c1b585d91152 0x2a6616787489153 0x12da454c9d91151 0x193c31583cf02a2)) (q (w 0x17643a482a5047e 0xa441f4462b86d6 0x1c04223864f0e93 0xbf44ec862a9537) (w 0xdac4548a9b1532 0x1bcc54b862b8dfa 0x29e433848a98e06 0x18ac37e88a9090a))))) (q (q (q (q (w 0x1c02315c7030de6 0x193c3158447151e 0x18ae379836b0e92 0x5ea454c4d90ffd) (w 0x99a4ecc0230152 0x29e60ef821b035e 0xaf2547c5bf0e1d 0x73c1024a9783ba)) (q (w 0x2a6e2c4871a9533 0x12da505c2271415 0x77c15f4a9d88fa 0x2a8622386ce953f) (w 0x152a551c4470971 0xb1c38f4aa589b2 0x2aa62238998954f 0x2a6a555c47b0e1d))) (q (q (w 0x12e254dc58d0b1e 0xbba556c43f092e 0x16f446f4aaf8466 0x2ac611382ee91bf) (w 0x17fa559c0750431 0xc7207dc0fb01fa 0x212a07ec489090e 0x17fe3898011001a)) (q (w 0x2a9e2448aa70ce5 0x17fa55ac3cf0965 0x10042c245ff800e 0x1c410d4ab78816) (w 0x2aee0ef82bc9573 0xfda55ec4d9156d 0x6e410e4abf8802 0x68c28449019202)))) (q (q (q (w 0x1b6620086d89583 0xdba561c2530571 0x2b162a5854506f6 0x220a2ffc7130bfd) (w 0x96c15d4883847e 0x2b262fc85e0958f 0x13645064acb85c2 0x16742c34a0d942a)) (q (w 0x68c10b4acd84a6 0xb3c16685fe959f 0xaf405582b895a3 0x2b562f584b495a7) (w 0x47c09081f700c1 0x1c641e2862c95af 0x2b6e1b0847495b3 0x2b7614d82a10bfd))) (q (q (w 0x2b7e2dd82570f39 0x2b8607981cb0079 0xeca0a5c14b0cd9 0x24ca1d9c33900e6) (w 0x244226dc92d09b6 0x276421b492d8ac2 0x23a428749d9885e 0x7c413282da91d3)) (q (w 0x29c6538843695c7 0xd02572c0a702fd 0x10e42198ae78692 0x5f40bd821c95d3) (w 0x143c0e181b295d7 0x54c32d41b38a0e 0x2bbe289879095db 0xce444f8401086d)))))) (q (q (q (q (q (w 0x2bce2ef827a95e3 0x143a45bc561116d 0xcdc2874af5867a 0x2be618f84f895ef) (w 0xf22579c19d15e5 0x134427c4afb8926 0x13a452f87a289f3 0x134c27a4a5f89ce)) (q (w 0xd541a5843695fb 0x2c06034820695ff 0x2b9a581c54f0a61 0x2b9e21c84330042) (w 0x143a582c1f90ab1 0x812583c01f0042 0x11a42194b09844e 0x2c3650884e09617))) (q (q (w 0x1e5a587c44113fd 0x134c2974b11833a 0x15141bd854a9627 0x2c561e289f086f7) (w 0x189a58bc41d0dbd 0x18ca58cc06900d6 0x2c6e58c869d00ca 0xe5258ec5e91365)) (q (w 0xf043194b1f864e 0x2c864ad8571079e 0x1c12591c3c50ae1 0x1a523f9c7f310da) (w 0x1c42436c2e705c6 0x17d450f4b119622 0x2c9e1138892964b 0x1cac34b813f0c5d)))) (q (q (q (w 0x2adc3a388149653 0x23ce479836a8e8f 0x23cc3f982e30c55 0x196c09d86a091e7) (w 0x19ac09d86b29657 0x12cc25c8b2b08f6 0x1c44595c5f50782 0x1eda596c70b0e32)) (q (w 0x23cc3b287971656 0x17941e4855f165a 0x1b7c2288459083a 0x161c2c2824b0e8e) (w 0x27aa3a3cab70876 0x1d1c55b8585162e 0x23ce4368a368e8f 0x1cac39c89750e51))) (q (q (w 0x21b4154882711e6 0x10fc35b4827825a 0x196c35087710d6f 0x1adc35948f392ea) (w 0x1ade47987810cd6 0x23ce3d089b30f05 0x17d43d046b78d6e 0x1ade43686b70bd2)) (q (w 0xa9435b82770e31 0x49c4368095104e 0x41401981990032 0xe6c19d82190a1e) (w 0x5fc1b78b070aa6 0x92c24982bd00a2 0x7ec0fc854b07ce 0x29a4499854503ea))))) (q (q (q (q (w 0xdec18e840712c6 0x259c13186dd03b2 0x13a41828587015e 0x17942c287470b72) (w 0x26c40b8b288067 0x1f5c5904277825a 0x1f2a1cdc7330e56 0x224c2f684078bee)) (q (w 0x9dc1cd883f0d6f 0x1a844ba86a284ef 0xdba13bc2770d66 0xaf4256839b80a2) (w 0xcc18986df0bca 0xdec2a5854503f2 0x259c13186dd03b2 0x2bc3a385b909d2))) (q (q (w 0xce2c38585060a 0x1c42413c9bd0e3d 0x26f43858719137e 0x26ea413c0c1104e) (w 0x2c7435049bf90da 0x205441386ad0d66 0x13340868490904f 0x26fc4134b17898e)) (q (w 0x7e415e8b170496 0x25bc13b48278a9a 0x13424887f3012a 0x7f41b782d5059e) (w 0x157c28888270a92 0xd5c18983110aba 0x156c4998aff06a2 0x259c13186dd03b2)))) (q (q (q (w 0x161c2c28305015e 0x178c3a385b909d2 0xe6c15e42778066 0x7640fa81f10a92) (w 0x1524023836e8737 0x15741cd827703f6 0xcc2ad89330622 0x259c13186dd03b2)) (q (w 0x161c2c28305015e 0x1b7c3a385b909d2 0xcc2ad89330626 0x9de3a385b909d2) (w 0xdec2a28b050579 0x1c9403586968737 0x177c2ee8a868e8f 0x26fe1738a8a904f))) (q (q (w 0x1eb400680070c25 0x8e411a80068c27 0x8e411a86dc950f 0x2b740b3884c9517) (w 0xa4417284d70e22 0x2b76353801089af 0x2c1600680070d95 0x2c762ef85dd08e9)) (q (w 0xb3c17e4b2186c2 0x5ec10b4b2b82ce 0x65c006800702fa 0x1814353800c965b) (w 0x2cbc3538006965f 0x17fc1728add95ba 0xa6c1488b2b165f 0x2b4c3024b2b8542)))))))) (q (q (q (q (q (q (q (w 0x86410b801f0092 0x177c2ec84b69663 0x1a8c59ac3c11667 0x2cdc23e86a0966f) (w 0x2cc42b2869d0d5a 0x74c351866d057a 0x2cde23e870e9663 0x86410b8049073d)) (q (w 0x1c6459b8b34873f 0x74c1cf85650e16 0x74c56982e50e12 0xb9426b8673057a) (w 0xbf409681591662 0xa4459782cf03a6 0x135e59582a10536 0x135c148886d0e91))) (q (q (w 0x34008860489af 0x17fc17286a7150e 0xa8414d8291046a 0x21b41f444d789ae) (w 0x1d2623f871e87d3 0x135e14884d707d1 0x2cb2436cad3073d 0x21b415e4b2b8022)) (q (w 0x2cac596c1d310db 0x2172598c69b0d4e 0xbca408c81105c2 0x100c1fc42f38292) (w 0x2cd648e86a890bb 0x163c2bb85d9160e 0x87435786b30bba 0xae40d5824b04ae)))) (q (q (q (w 0x1ab4358869b10b6 0x2cde56e81e903e2 0xb0416a82f30cd9 0x8cc56e85d91662) (w 0x2ce62ec88de85e7 0x1ad426e831714d9 0x11fc59c86ab0a8a 0x19b415f80ad0d42)) (q (w 0x2cc416082d503f2 0x189c03a806d0c0a 0x6ac10c869b05e6 0x2b740e98217035a) (w 0x85c13f86ad0d66 0xbce56e81d3166e 0x95c35786210b55 0x16aa35ac6b10bb2))) (q (q (w 0x161c3574b378bb2 0x1ad459b858d0c42 0x1ab435ac6b10a26 0xbcc2b1802d0d52) (w 0xa2c446869b0d2e 0x135c40882950532 0x2cee00886be85e7 0x1cb40e981dd000e)) (q (w 0x2cfe2ec891c967b 0x2cea5a0c577160d 0x2cee3968007001a 0x158c10e8b4110b5) (w 0x163c3998b3f0e5e 0x92c12b827f0e6a 0x1cdc39185dd0572 0x2cec4468b3d0532))))) (q (q (q (q (w 0x1ce4408828b052a 0x2d0617982e109ae 0x1cca5a1c47f0b99 0x1cbc39b858f167e) (w 0x269c2d14b4585c2 0x2d1439a8b478b0e 0xb8439c852709c2 0x253e23f894e968b)) (q (w 0x137405687290b12 0x1cc42af8545073e 0x6b413f82bf168a 0x1ce439185dd0bb2) (w 0x263439a4b4585c2 0x1ccc59f858d0b1e 0x85c2b1802d0e5e 0xb540fc8675168a))) (q (q (w 0x1ce45a082c103e2 0x1c8c39b8b3d1676 0xa6414a82f305c2 0x135c44688110516) (w 0x135e23d8b3885e7 0xaea5a0c3c3096d 0xaaa5a2c2bf03d6 0x2d260df826304fe)) (q (w 0x2d2e2ef83c31469 0xcfa5a6c33b0051 0xd844c54b4f943a 0x17742bb85449317) (w 0x2d4626c850e8aef 0x2d4e39783270e4d 0xae25aac4d90a11 0x6fc10b4b5784d6)))) (q (q (q (w 0xfda5adc1c516b3 0x2d7e2c48b5d8806 0x2cfa018c03101e9 0x98c5ab4b618b1e) (w 0x7140df821496af 0xf0c1e7876896c7 0x11ec23e868c96cb 0x2da60bd828696cf)) (q (w 0x11ca5b5ca070e65 0x196a5b6c5df0bba 0x17925b7c791088e 0x11545704b718ac6) (w 0xf5a22ac4370052 0x158c57443d787c6 0x132c1c1812687c7 0xfd45744ae18912))) (q (q (w 0x18fc11b86dc96e7 0x176443f4b758f4e 0x6ac1434b778bbe 0x2dee151800696f3) (w 0x157c5624b7d853a 0x27a623d89e896ff 0x2c2a5c0c53f0bc9 0x2c2e188831707f2)) (q (w 0x1c3a5c1c1d70579 0x1e4a5c2c6f105c6 0x2e1e5b3867d090a 0x163c3214b89896a) (w 0x17642d64b8b8c8e 0x2e3e21d85ac971b 0x2e4626489430921 0x1bba548c4411521)))))) (q (q (q (q (q (w 0xe525c9c70d05c6 0x2d5a1dfc5df077e 0x2a54316420f841e 0xbcc3284b95847a) (w 0x2e66179864a972f 0x2e562ef85d91729 0x2e5e5cc82e5172d 0x2e6642582e50c09)) (q (w 0x1824e7c3cf139d 0x2e6e08e8121070e 0x200a5bfc1df16fd 0x77c2a548038abe) (w 0x14b62c6852c973b 0x2e7e38782dd0e51 0x2e8618883130921 0x1c42455cb871155))) (q (q (w 0x1ab25d1c6a305ca 0x20425d2c71905ca 0x77c5ad4ba785fa 0x177c2ec882c9753) (w 0x1c7c2428b97025e 0x2e9c16882e50ce6 0x177c307482d9022 0x2eae23f870e8c1f)) (q (w 0x2a4c54d825b0e35 0x11043078bab0b5a 0x183e17285d9018a 0x4c0028819168d) (w 0x2d8438d4a938016 0xb45d287151526 0x1c3425485e50ac6 0x1c7441687110c1e)))) (q (q (q (w 0xfa4172871f0ce6 0xb441608013172e 0xb3c1668b2f0546 0x1aa2307c811174e) (w 0x20b62b18ba5167e 0x77c35585791749 0x1abc310882d16b6 0x1ac435985dd0bb2)) (q (w 0x2a6e268852e905b 0x153c2ee85d90b9d 0xf745d084ce96c3 0x1ec19f8909095e) (w 0x14342c483a907ea 0x242600580050bca 0x163448482671525 0x77c3558ba516c2))) (q (q (w 0x1acc1688b5b0436 0x20b440c81cd037e 0xb3459782a30c1e 0x2e9c1608811059e) (w 0x4c005800507d2 0x99c0168a9284cf 0xb0400983e9105a 0xb3c1668b2f0546)) (q (w 0x99e3078811174e 0x183e56380ad0b11 0x242600581011735 0x1a8c220885f0d3d) (w 0x1abc31089270b5a 0x83c13786b10c1e 0x249e12882cd053a 0x249a549c54f0d55))))) (q (q (q (q (w 0x8e45978b970bb2 0xfa44088267046a 0x153c3a485cc924f 0x2b4c0ef87170e1e) (w 0x1c7c2c785dd0bb2 0x242438d867305ca 0x9bc136871d0c1e 0x9441668ba5053a)) (q (w 0x8e4597892705ca 0x2044133823d046a 0x12ac45b426787d2 0x15bc1db83c50e16) (w 0x153c2ec88230e2a 0x110442f870c8e93 0x1c5c55487110e92 0x77c0ee820d02fa))) (q (q (w 0x99c5cb85df16ae 0x87c14e871d0e12 0x2e9411e862d041e 0x4dc38f83e91022) (w 0x2e5c1f4823d0c5a 0xb3417e881105ca 0x2eac46f47099022 0x2d6c0ef87498e2e)) (q (w 0xb4433982c10bb2 0x204417e8ad1174a 0x157c3a4490987d2 0x19cc16085d91212) (w 0x204417e8ba505a2 0xb9438f82e507d2 0x8d411c8b2e8e93 0x20441f487090e92)))) (q (q (q (w 0x1d2625483f68e13 0x153c2ee8a9b168d 0x12a435149098d66 0x2a4423d869f124f) (w 0x24243578a1b0d42 0x1acc2ee85d90bca 0x2e5c14e82630d62 0x2cbc10786ab039e)) (q (w 0x20445d282350472 0x362107c70907d2 0xae2484c43313a6 0x2cbc1668263041e) (w 0x20441f482350472 0x83c40682b8841f 0xb3438481ff04c6 0xfa411a8239165e))) (q (q (w 0x68455c420f9022 0x7740be8add1523 0x5ea554c69b03a6 0x86410b807100da) (w 0x1a82554c69b1552 0x1aac46f8ab988fe 0x1acc16085d903be 0x279e2a789e695a3)) (q (w 0x1aa4355869d0a26 0x85c2b1855f0aca 0x6fc35985d915a2 0x1b43024ad18d62) (w 0x2d1c1588b6300e2 0x2b443138aa9005a 0x19b4151882d174a 0xb3c16882cd15ba))))))) (q (q (q (q (q (q (w 0x1a6c10782fd0582 0xfa440882670e12 0xf6c1ee831c841f 0xe041a883de84cf) (w 0x74011821a87bf 0x1aaa416c5e30e13 0x2cc2568c5bd03b2 0x7d42af818b0322)) (q (w 0x253c3504b6183f2 0x2b433686b30b12 0xb040f882d5073e 0x1a6c12b82b9057e) (w 0x4b41db84cc929f 0x7bc0fa8216972f 0x16fc3504b9b8bc6 0x24ba5d5c6b3174f))) (q (q (w 0x15fc26e492f844e 0x280e2548a02975b 0xfe44f680050681 0x24d62f48934975f) (w 0x14925d8c44b157d 0x16de2db81cd06aa 0x1fb25d9c47b0d41 0x162a1a4c3550692)) (q (w 0xd5626c869b138e 0x16745dac9ef15b9 0x1b7a5dbc4d90ab6 0xdb450684d9062e) (w 0x2edc2c380af0c0a 0xcec19b84d90ab6 0x18141b38a66815f 0x2bc0f781db142a)))) (q (q (q (w 0xcec2ad86a70d36 0xfcc30240af865e 0x152c1bd836d063a 0x156c353869b015e) (w 0x2be197833b09b2 0xdea50ac51f0a11 0x16142cd831d06aa 0x156c353869b015e)) (q (w 0x2be197833b09b2 0x4942df8b430cd9 0x169413880ad0d42 0xfdc05186df0b1a) (w 0xe141c486b31336 0x1ab450b85ef0a9a 0x1364353831706ce 0x156c50640a38d62))) (q (q (w 0x19b4160812486ab 0x2d0e2928a3e94cf 0x2ede28481c90435 0x269c1aa836d1031) (w 0xcbc05780a3063a 0x1a9c34d83370676 0x73428440a389b2 0x2ee64e88996815f)) (q (w 0xdbc18b84151335 0x28c26c86a70d36 0x141fb4bbb80a6 0xfd43024bbd867e) (w 0x283c5de4bbf867a 0x2eec2c589a7177e 0x156c34d853d00a6 0x266a507c0a309b2))))) (q (q (q (q (w 0x1a9c1898331145a 0x156c507837b0146 0x11fc5334bbb89b2 0x179c2df85cd0b9e) (w 0x1614359858d0822 0x11c028833f07de 0x258c350836f0006 0xdec2a68bbb063a)) (q (w 0x1a9c34d8a0f0a8a 0x1ac405184d90ab6 0x283e18b83548b9f 0x152a533c1a7015d) (w 0x156c2e78bbb83c6 0x283c4cd4bc189b2 0x173c26c86a7177e 0x156c34d8bc11772))) (q (q (w 0x1ab22e7c0a309b2 0x189c58c8395078a 0x168c36f4a0f812a 0x13642e783130662) (w 0x152c0f78bb48b9f 0x156c1888a2d142e 0x16742cd80a309b2 0x28c5df8bbd0b9e)) (q (w 0x27825dac5cf0b36 0x156c34d8add0a3e 0x18124f0c5cf09b2 0x142451f802704b2) (w 0x27840c581d50b66 0x1a9c34d831d06f6 0x173c2ce859b0ab6 0x20624f0c4d90b16)))) (q (q (q (w 0x2ed42c589e1066a 0x9da19ac4d90d36 0x136419a858704ae 0x147419f43358b9e) (w 0x2ec44f585b9084e 0xc353869b0b0a 0x76c2ad837b0016 0x28c26c85cf066a)) (q (w 0x2ec613f8a1c93c3 0xdec4f0859b063a 0x93c4f98add03b6 0x173c19a86a70d36) (w 0x2b724f0c4d90ab6 0x14744f78a5716c2 0x271c2a2837b063a 0x1a9c34d859b0b3a))) (q (q (w 0xcd400184d90ab6 0x278401989e10b9e 0x271e2e784d90ab6 0x1a4c0de81c1141d) (w 0x7840228add115e 0x28b20e0c69d03de 0x152c1bd831d0662 0x28c2ad86a70d36)) (q (w 0x13644e389a70b16 0x124c4aa881493c3 0x1b9445781c10622 0x28c18f869b141a) (w 0x14240298a1711de 0x27840ed8add0a3e 0x271c2c3859d066a 0x28e2ad84d90b9e)))))) (q (q (q (q (w 0x70626c826f144d 0x70c0e081d915b9 0x1fb426c855b0a1e 0x8a42b641c18146) (w 0x6cc58380950c4e 0x161c5b0869304ae 0xc4c1a883570b4a 0x143c0e185110a4a)) (q (w 0x17a42a680a30fda 0x7d40c886b30d5a 0x15141bd855903f6 0x76e2ad84d90382) (w 0x147418e859b0065 0x7041bd80a30fda 0x1a6c35384d90ab6 0x147418e89a704ae))) (q (q (w 0x1fb4353869b03b6 0x156c0e0837b0146 0x147418e403389b2 0x706118856c8147) (w 0x76e1d685e3075d 0xcd64ad88370e55 0x19721d6c3510a49 0x1e7a1d7c43d0882)) (q (w 0xebe1d78669087e 0x173e3b984470cb1 0xf824aac55f0bc9 0x1dfa4adc313062e) (w 0x1f122e7c3af0b9e 0x219c41749c786c2 0x221e2b1888690cf 0xe24f0c04b042d)))) (w 0x28e433649f386a6 0x4b40b181590c4e 0x141b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,109412682498185),(21,16617134987543404260205553924482146314),(22,131406874820783),(24,65289410570967669760229511),(25,133606435250206),(27,7822338328240803946633),(31,1094498417932353582),(32,4787213229688703915013966830624907),(43,58337054090517623562469515),(71,8301953677456122576942),(79,544757697290793403921059741836),(80,116560246309013),(81,75264229494205887253414082),(87,1071983720075174054),(89,136355885326525),(90,68010268680587349425651862),(114,873791246241448070),(115,74960522106096258303393944),(125,122407096840658888262115334),(126,8412728729037172129949),(148,34760417766588171598618703),(165,702614870398582801),(188,194621209395299),(189,873790146729820294),(190,873792345753075846),(191,873796743799586950),(192,124804368777350),(193,14905419600110310195234),(194,1121529363693240532),(195,873793445264703622),(196,873797843311214726),(203,107214464712872),(217,71939609680754869359984774),(218,1035927981531660455),(219,810743601982406702),(220,1035927981128999046),(224,4722875449008145637393),(237,936862535504150670),(242,1053937981860438154),(263,12215124031),(273,544997684566941737),(279,11693407061300033432589942695273096705749320957986),(291,105564995960976),(292,122059818131655),(302,1089971177462849682),(307,8412728724089973784721),(315,9187577560622870315190),(354,1012672734756945604285477224482),(377,1253439),(383,194621209362531),(388,14942313105852063088706),(402,106114818744474),(405,1094503914349478027),(410,15033958529),(415,963883583378350214),(416,1035941177416278150),(417,1013405584475693119),(420,1094503917571219657),(426,1094503917571113162),(437,95663820357678),(439,113263389532298),(440,128656552321162),(441,128656686538890),(445,1071985919098724522),(461,1071985919098437786),(463,71938244396500788295458962),(469,71939757236698559763030214),(470,136355079921832),(471,1117015863091470423),(473,71939277589827445922603143),(479,2914914364906042171406),(484,15772401871),(489,8412670175645416308881),(491,321264441915050288527732538172750590771340),(495,1067481219825541326),(497,591802442094446204199275511942),(500,12215238719),(502,8412728726838417309849),(504,999917329071677587),(507,117661972979858),(508,133055135768722),(509,133055269986450),(510,576523980530999358),(511,1427417854162581457445396562946634865632149570),(515,8658059329),(522,69823288452601023491891338),(549,9187505488733838868674),(554,5050869701673777107024439084695687),(557,9187505493132019597506),(559,8781695141208057766023),(560,32342234076958386618097693),(563,53801700401793932020301885),(582,15034196124),(583,38689795628729638756548625),(589,4722803382616404000799),(605,4169401060405654323217),(618,125903880405126),(619,37783101309056312618246204),(621,75264561531095614666473672),(622,16242229475),(623,133056612294850),(624,15705358563),(633,32342566127358913182040143),(636,124801482539046),(639,4612231017211802476632),(650,4722875449008078987337),(652,544997683224895529),(653,13282196222757367775272),(657,128108541313192),(658,136355079848104),(662,133602609111123),(666,1067476821644869837),(667,557140121178949975951845195880),(668,569519521424225367597751271618),(669,544997684231815238),(680,1071985919098716362),(681,15772426447),(683,15906717900),(684,15906472108),(698,1022384193407967314),(699,589330793993933664332825485362),(700,38690238463189494776291388),(716,8966117537701804040339),(719,15052993570294320398402),(721,16645005524),(722,136355885252788),(724,4665511348960878666577369881968834),(731,1908953),(743,1117015867252736089),(765,4501487493027436552234),(766,14794739135668052885538),(767,819754099772031030),(768,15089887040847405711394),(770,80273610948638),(771,1035908187906162790),(772,1071970522513064075),(774,134156726853683),(775,1099011912359100563),(776,9039481125597648617564),(777,8929034874177625145458),(780,13318999609771288756258),(781,80273610948720),(782,8412710712439840768194),(783,702641815480746012),(784,136347294523422),(788,1116972981198831736),(789,1008912431080783918),(806,684627416971264024),(823,1053922586415644778),(827,508960089509019662),(840,73148793799839022436278411),(858,74961739568649186677612574),(859,35737349390367),(861,113811266068619),(863,864771402066083904),(864,68917073721256414755258518),(866,927821796849270862),(867,963869287847886934),(869,80273610948698),(870,1008886590141939808),(871,563003285842886688),(872,563003285842673695),(874,37783433291899545095233565),(876,119311374639255),(878,68915929865480813025755282),(879,1099011914909532372),(881,98967590600828),(882,1071985919098855626),(884,4169387542459007098897),(885,8191322758105713991815),(890,8966117537150907105427),(900,1071953480082710663),(931,927847080649941007),(932,1013432525933666450),(937,11677720622),(1001,8264925050529462878257),(1002,576529478961578046),(1003,864786795631353905),(1004,8523395679932775022799),(1005,1026942225639678146),(1006,2287612463763440263185),(1007,4722659250933439135761),(1008,463924642386993199),(1009,9150621011627119288416),(1010,1117015863091658841),(1011,71939757236698009872507022),(1012,8191286726563405881489),(1013,11945877531),(1014,1094503917638443206),(1015,8412692696941886718105),(1016,5719040153687721467986),(1017,105565331505215),(1018,4722803380417380745247),(1019,1035907085978312785),(1020,100617260703894),(1021,7785440296906305273947),(1022,35737819299878),(1023,74962182506742967994745030),(1024,71939277594334893908287623),(1025,129204361674894),(1026,3800308532600855978026),(1027,3800452665933491200022),(1028,133603280740522),(1029,4722875425365827117088),(1030,129204092256286),(1031,4169401061505165893649),(1032,12886392895),(1033,8523395679932774555783),(1034,1835103),(1035,1008885485730537503),(1036,1094481374092542086),(1037,1040449725382910154),(1038,999917328803635350),(1039,544997684231585830),(1040,576527280341049432),(1041,563016481458937944),(1042,71939794188715908004135051),(1043,3579078218551902052378),(1044,8781695141208057634991),(1045,4722659249833994616863),(1046,1004399485672153223),(1047,963850593868234838),(1048,1753183),(1049,1597563),(1050,105561774104640),(1051,123153960140865),(1052,86322065752154),(1053,80273610948732),(1054,2028448957264014187371642338213922),(1055,95667175825457),(1056,136905506832565),(1057,14899863727),(1058,1076465869292830766),(1059,8412728724089973891266),(1060,963870386218524806),(1061,819735405792378934),(1062,869298093920985248),(1063,1040432131183337622),(1064,9150593984536427307062),(1065,106114416058492),(1066,869293696008290350),(1067,4722929499351238279228),(1068,1004406082742042763),(1069,71938244450548382206107782),(1070,133055739748498),(1071,15973753047),(1072,133606032556210),(1073,16309330098),(1074,12617924747),(1075,67102135172563114608607318),(1076,1071985915743035558),(1077,122060220686486),(1078,8781523980779362050218),(1079,1071986469458493615),(1080,1094504467595583658),(1081,15973753039),(1082,4243174525901812195354),(1083,136352327802993),(1084,15033442334),(1085,16644833409),(1086,10201604120),(1087,38689205319406831901343773),(1088,4722929499351238410332),(1089,869289846577012881),(1090,1044962120432017583),(1091,1040432130981970062),(1092,576529479498448958),(1093,36876185524866361928048666),(1094,12886327359),(1095,130857387450534),(1096,16643981407),(1097,576496489652813855),(1098,106113609998385),(1099,7896071203059352993814),(1100,1089999759597133854),(1101,16309330130),(1102,1071953480082636939),(1103,968389382498336903),(1104,216198623187427342),(1105,1035923583082487942),(1106,106115154485418),(1107,576519582484488254),(1108,614091710510798857079403118790),(1109,15033663581),(1110,1071985917487980717),(1111,15906513068),(1112,123159598211216),(1113,576529479901274200),(1114,391847256132993049),(1115,8523395675534191083655),(1116,562985691710226461),(1117,136351657074840),(1118,576527280542244889),(1119,6494024117452704669832),(1120,4612235519711515525162),(1121,4722911480554212614224),(1122,126456052433063),(1123,1035927975893524519),(1124,576527280542326809),(1125,38690238463189494776291420),(1126,12617859123),(1127,12616884267),(1128,7969930299079226892424),(1129,4722875449007675924497),(1130,1482906),(1131,1053940181017772170),(1132,279253416017125401),(1133,4722875449007676186672),(1134,806178421851078678),(1135,4722929494952654897212),(1136,71939277558301695017074823),(1137,98410451886102),(1138,851250702679785504),(1139,6567734514956322193440),(1140,71939609680754861305946134),(1141,3800308532600788828174),(1142,1071985919098314891),(1143,1071985919098216587),(1144,4722875446807511818257),(1145,1008876691718389822),(1146,91813382119474),(1147,4169243409676597600270),(1148,3800308532600855977998),(1149,279253416822431769),(1150,564567761230167837053526679699),(1151,1071960626908471438),(1152,589328979572240649896141635718),(1153,98410451886118),(1154,391847256133091353),(1155,128101695561816),(1156,67103352950441142543122578),(1157,79169199677487),(1158,544997684231790680),(1159,770182613738283082),(1160,1949791),(1161,47832447205407),(1162,12885680192),(1163,1013428127551529110),(1164,4722929494952654798896),(1165,126455515504774),(1166,576527280542457959),(1167,1121529913046376658),(1168,8191327264455261339783),(1169,999917328870744214),(1170,8412728726839155589314),(1171,122609975689246),(1172,1116998272785162392),(1173,8412710709141305884866),(1174,15503843423),(1175,38690090848700109735600175),(1176,864791196027125912),(1177,9187577553475574890696),(1178,563012083009781840),(1179,130306155225248),(1180,8486326530506415587462),(1181,591803349047092358751006089376),(1182,106115020226720),(1183,869294245563072656),(1184,133602945056918),(1185,1013431976446238880),(1186,74961702850856956909060248),(1187,4722911480553876881456),(1188,4169243409676329164814),(1189,133602945089690),(1190,106114483306650),(1191,4929214848460869141041319745896478),(1192,616564265231226994714391314492),(1193,1013431976714641568),(1194,15772401839),(1195,38690238463185095253000221),(1196,601710798886883559748635574466),(1197,117112015798416),(1198,11677474879),(1199,1053937981860438171),(1200,564567761230140812156959137927),(1201,133605831188693),(1202,1121530462063894697),(1203,136905573990569),(1204,6715398548333900587023),(1205,8154384215269987958920),(1206,553991138517336086),(1207,1121520017039089872),(1208,133605831098551),(1209,8302034753246612430993),(1210,68725987041342),(1211,1099011915513651410),(1212,544971293200973856),(1213,8302034751048126152861),(1214,549501283254935614),(1215,36876185524866912287866959),(1216,16443154602),(1217,38689205319405182029922321),(1218,4722911480553877020697),(1219,5756068777307792465944),(1220,1040449725517127830),(1221,4612167956919938048026),(1222,134156727894199),(1223,864786794557685854),(1224,38690238350587407987572768),(1225,75264635318071910108684488),(1226,1013405584475758655),(1227,589329584920792352575284904130),(1228,4169401061505165950993),(1229,9150679560628882538706),(1230,3579091736498079719449),(1231,4464621029227030569039),(1232,1067423488015138896),(1233,4464535452036137951254),(1234,38689795628729639025442895),(1235,133605831123122),(1236,30239925461017),(1237,46548366714414157202194454),(1238,83017289097266),(1239,3579091732100301332494),(1240,3579091732100301447185),(1241,576529478089138238),(1242,134156727763127),(1243,5030592245946530158944270576828599),(1244,38690238350587407785787421),(1245,1094473127419174958),(1246,30239925461014),(1247,806239998461861919),(1248,3468384250458057990169),(1249,436897548205604886),(1250,128657021845651),(1251,1053910488633172043),(1252,4464535452036943306777),(1253,508966138500882511),(1254,4612194984015730270287),(1255,316950433158321369041252646929),(1256,16644907208),(1257,999917878962176135),(1258,5719040153687721467978),(1259,38689205319407381657427993),(1260,67103352950434546278785162),(1261,37782879889577884168896591),(1262,8781650092566125297799),(1263,37782879889577333607358493),(1264,8781442908838572449931),(1265,4612194984016132972623),(1266,71939609680746622754275463),(1267,38690238422652149723422737),(1268,4612235510914348630042),(1269,15772475614),(1270,8929224049554385174726),(1271,1121527164602957993),(1272,360331405596811281),(1273,941344690761965702),(1274,1121529913046130869),(1275,589330189383684146041252864204),(1276,38690238206454624839532573),(1277,576529477887516703),(1278,9187550532427432255689),(1279,544999334170386520),(1280,38689205319407381657149465),(1281,616563661100750440629039333570),(1282,1013431975707648145),(1283,544997684231807001),(1284,391847256133091359),(1285,4464621008333893394464),(1286,3914903716443557814024854932537374),(1288,15503966415),(1289,74962366992199753001500882),(1290,9187550532427431878822),(1291,1094504467595583690),(1292,8523395679932775022793),(1293,316950433490470860305430569052),(1294,1071983720075436198),(1295,38689795628729638756933664),(1296,136355885252797),(1297,8523395679932774531207),(1298,68916704772860842610278535),(1299,134156727894197),(1300,103365502804107),(1301,129205234016395),(1303,129205569691802),(1304,8929224049554385150153),(1305,8929264585249633525961),(1306,3948026620171965292558),(1307,6420115526370372075552),(1309,38689795628729639025369120),(1310,8191327264457543041159),(1311,71939646596776408078729384),(1312,1121523315976560841),(1313,8523395679932774801543),(1314,574474002033427431583712329902),(1315,1089974476131958954),(1316,9187568545176003158217),(1317,100616455241875),(1318,100617461932186),(1319,1121520016703463627),(1320,1121529913046409394),(1321,129205234188461),(1322,1094503914685259949),(1324,1053968771541745838),(1325,133603280740506),(1326,53199119357155448965939336),(1327,125908511481958),(1328,134702322565274),(1329,8929224049554385133769),(1330,71939277558301698439864459),(1331,1071983720075288745),(1332,1121529913046393045),(1333,133602072543379),(1334,1117026312479457463),(1335,8781695141206782566535),(1336,73148203409443723760812178),(1337,1040450275608486035),(1338,74962182506742967994884294),(1339,15973671119),(1340,589328072398233571410115149959),(1341,4243174525351855054870),(1342,73450434868853180309512339),(1343,8965991421514980868230),(1344,34760085711682396609568793),(1345,950311204260724758),(1346,7489927584763838423066),(1347,8412584591307564245127),(1348,819746951604134034),(1349,564559297937638673671957897362),(1350,508966136889991216),(1351,100063947743286),(1352,8781442908838773792903),(1353,1053911039865626654),(1354,38689795628729639024984081),(1355,103365838323851),(1356,770149624362426382),(1357,1022384192871030826),(1358,38689205319406831364472861),(1359,129204563075226),(1360,4612231007314720849945),(1361,38690090776634817572503577),(1362,8966189605742276329642),(1363,68010231737541454230691894),(1364,71937727887666722817318942),(1365,819723858168487990),(1366,4722803379867624931353),(1367,38689795484596856615600145),(1368,38689795484596856615723040),(1369,8781582520977380950161),(1370,38689795628729639025442833),(1371,133605831155925),(1372,68725718106141),(1373,129205234163866),(1374,1094503917571219669),(1375,119311374639250),(1376,8781695141208057569449),(1377,133603280724138),(1378,8781708649256818393226),(1379,133603280502931),(1380,549492487161913406),(1381,549492487161913375),(1382,136905506963637),(1383,8781690607368437842089),(1384,779216752168886302),(1385,12617859219),(1386,4612122919274464084000),(1387,544755278406032920444406988938),(1388,819734302455095350),(1389,36876185524866912287842330),(1390,98967590600734),(1391,8264965602168368226400),(1392,68010268631032906560807060),(1393,864795044317896860),(1394,873796744135131270),(1395,69521425950599287017750671),(1396,69521425950599287017750662),(1397,71938244391981243870298246),(1398,684600475714592801),(1399,1116954837042126938),(1400,8191322759758806696071),(1401,463922992112853014),(1402,8781690634858912858247),(1403,8781690634858913194150),(1404,109408319979558),(1405,15772278879),(1406,517972787999858726),(1407,1049460773398061206),(1408,2914864813214439620625),(1409,4612235519711515328554),(1410,8412526040113757700186),(1411,1071983720074961031),(1412,4169256928722152669198),(1413,5030636812392665610366560347799698),(1414,128658095980751),(1415,4464634545523806363673),(1416,8486511180284925698087),(1417,4501523527323087593514),(1418,508950193300037649),(1419,68010268680585699823026331),(1420,79170139185167),(1421,113259361722383),(1422,414381198463721498),(1423,3800452665383265624078),(1424,3948017612972643311642),(1425,4722875446807444717585),(1426,4169401061505166336032),(1427,4722875425364820361247),(1428,1008911879311458337),(1429,71939498793112749145948328),(1430,8781523980779362050221),(1431,819754099772031039),(1432,71938023053586852381786142),(1433,436899746759041056),(1434,8486078801186936201246),(1435,66528238960703),(1436,4612194984015327387708),(1437,864790096045736000),(1438,7084360468456138932288),(1439,544999334170386495),(1440,38689205319407381053177873),(1441,614090199095229372318837227688),(1442,11946795162),(1443,136355751149746),(1444,136352328212647),(1445,32342344752912631104413710),(1446,69823103782471361639809159),(1447,589329282504815960586850713734),(1448,8966189605742276296870),(1449,8486466149785069477952),(1450,8966189605742343676070),(1451,1482922),(1452,1071953480082866345),(1453,130853629149353),(1454,121510397894802),(1455,9003105604190109843602),(1457,96218677321870),(1458,113256207884305),(1459,85768417288283),(1460,58639654561363699512197254),(1461,7084094716490738565145),(1462,414381199000592410),(1463,1116976276981891161),(1464,15503966383),(1465,601708380518645410685210747014),(1466,38883854109884417810598880295948992528),(1467,3579078226248483471389),(1468,824256600088952967),(1469,9187505475537350262919),(1470,1121521664494239879),(1471,1058470171071864970),(1472,129207851794603),(1473,103365704106123),(1474,100067235807295),(1475,10469777501),(1476,5755960665082306428960),(1477,1089950282781990928),(1478,66528238829631),(1479,119305602539636),(1480,8302034751048058667164),(1481,963870387493060671),(1482,32071317235142628618855321473657520160),(1483,1013431976445222945),(1484,819735405792378943),(1485,1067475718978773158),(1486,1071985919098699951),(1487,105565330817087),(1488,14832705692),(1489,123157516910655),(1490,12214730815),(1491,8389615646),(1492,130857655722153),(1493,1007646),(1494,134705611301043),(1495,4908912643605128467963932409708744),(1496,8781690634857973473459),(1497,68725987057694),(1499,71939609680742224103784590),(1501,1071985919098699915),(1502,7896161342680993431751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576054,get4 s2576054 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576054 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283e16c82d715b9 0x86a0f0c1e11049 0xa7456e482593c2 0xcc35749e18546) (w 0x28e617286aa945b 0x2b92128c2510575 0x295e15d82bd03ba 0x2b9638682dd0e4d)) (q (w 0x1a8a5b0c34d0071 0x55640b862702aa 0x21fa40bc1df1301 0x1124423487f826a) (w 0x249426649818996 0x9161338244976b 0xb226fc30709bd 0x108436c402d860e))) (q (q (w 0x1b66056885c8843 0x2ca242ec55f10dd 0xc0c30e415582aa 0x21be182892a8c3b) (w 0xeaa3ecc4ad0fb1 0x17a448c43ab8aba 0xece25683b29233 0x2bc236ec0110db9)) (q (w 0x179c42b492b895a 0x237e2f488de90af 0x2b3a53dc49d14f5 0x158457b4acf8ac6) (w 0x2bde06b8b7895e3 0x24ea348c4e70d21 0x127c230493b895a 0x1056182841488c3)))) (q (q (q (w 0x1b52279c49f09e5 0x127c4ef46d58942 0x28c61a78a309653 0x2002094c49f0251) (w 0x12b45314801895a 0x18ae40a862a94c7 0x28ea1f1c5e307c5 0x17bc4974a3b8bea)) (q (w 0x7862af81e0925f 0x266a4b0c00912c1 0x125c4ce499b9136 0x21d624e8874892f) (w 0x286a459c5e71165 0x12b44fb499d8b82 0x24062b2890093ef 0x2c2250dc2dd1015))) (q (q (w 0x179c2f04b0985be 0x2ee62fa85e096f3 0x2722374c4a70dd1 0x127423b49c9894a) (w 0x29e60168a78977f 0x2a02299c5c50a65 0xb7c1024a818942 0x2f0e16e82f09783)) (q (w 0x2dd2252c4a51381 0xc8c1df49c18e9a 0xefe25188068647 0x28325bac2df1015) (w 0x17bc2d74a0d8bea 0x1f4001807e978b 0x37400280de80fb 0x1514029836e80ff))))) (q (q (q (q (w 0x65c36e40dd8a86 0x14562fa851481bf 0x29f236ac5bf0da9 0x15941f146dd895a) (w 0x28ee24c8a3a87c7 0x2672307c25b0c1d 0x15844fb499d8bde 0x29f624c8b2493ef)) (q (w 0x2de250dc5f71435 0x12645dc4b258b76 0x229e24f88a68933 0x22a24acc55b12b1) (w 0x2453c48a98ab6 0x27ee2f389fa94f3 0x1a325bac5f716e9 0x161a5bcc7a1026a))) (q (q (w 0x1baa5dcc9a70b4a 0xb842f046eb803a 0x2f162898bc4978f 0x1fb426c845f067d) (w 0x2b6611e8ad888bf 0x2f262ef85d91371 0x2f2e3b783c30c8d 0xa3c5e6c2891655)) (q (w 0x2f461bb836e979f 0xc645e9c4eb01b9 0x6da5ebc4e717ab 0x1ef20dbc28f0512) (w 0x10da5ecc76f064e 0x2b42c54bdb8682 0x142450e852497bb 0x201e2ef880697bf)))) (q (q (q (w 0xf1435181690c4d 0x7406d4be18782 0x1ef428987d097c7 0x1e74094878297cb) (w 0x1b7a5f3c7970ebe 0x12b44214be992c6 0x146e30c851a97d7 0x186631c83c50ebd)) (q (w 0x2efe2ee83eb177d 0x2fb603c80770c09 0x2fbe2b2807911c1 0x15625f8c56510e5) (w 0x1f325f9c54506f6 0x1f0a3dcc7b90a26 0x2baa5fac7b50a26 0x2a1c0068aeb8022))) (q (q (w 0x2fde11a8239032e 0x2a1c00680110c0d 0x1cbc1448239046a 0x443144bf98f46) (w 0x2fee3d78007001a 0x71411a82890526 0x2d3e5a7850e97fb 0x1e743c18a7b0ee5)) (q (w 0x3006483888497ff 0x14c2601c4471719 0x294082453186c2 0x301e13f82b8980b) (w 0x302616782cd1655 0xaea605c0a50575 0x644452895f92be 0x11fc58e4c0d859a)))))) (q (q (q (q (q (w 0x30464df82b8981f 0x1be2609c257168d 0x1c0a60ac6a905ce 0x305260bc6b305ce) (w 0x2c8437d4c15923a 0x30542b0855b0dda 0x21d437784a90bca 0x1a4c2ec847f01f2)) (q (w 0x19c460b86fd0de2 0x230437d467182c2 0x2d1c0e781d909a2 0x230637f89bf0572) (w 0x305c37e85dd0ce2 0x6dc16785a70d26 0x1224492467187d2 0x207414082b8937f))) (q (q (w 0x12a42668943011e 0x16b421d84410dde 0xb3c33882fd03d2 0x193c1f485d9036e) (w 0x1104403467185e6 0x3e423f8874900f 0x30561e2891890eb 0x1c0260cc43b13fd)) (q (w 0x19c61f482930ce2 0x306e17e82cf036d 0x1c040f4858f1821 0x306c14981b705ea) (w 0x1c042c788c09823 0x304414981b705ee 0x1bf460b86930ce2 0x2f3a338c5dd07d2)))) (q (q (q (w 0x230617d82f7165a 0xbf415c820d17ed 0x304417a8c089823 0xc1c273802d1182) (w 0xa4c14482571826 0xb45e748c1851e 0x163c3d94bcf89ce 0x184a604c7af0f5a)) (q (w 0x44314883b0b1e 0x30266048007001a 0xf9c5738b1f0efd 0x92c26983c50af6) (w 0xae43dd87c30eda 0x157c2b28063003a 0x85c10a85e30ac6 0x8d42ef85dd0356))) (q (q (w 0x7f2573c1d3059e 0x18a202fc55700be 0x2532608c1d315a6 0x301c10a4c1783a6) (w 0x191260dc049180f 0xa4c2c787c915ce 0x1f044f3876a95cf 0x2b9c3e387b90c86)) (q (w 0x158c2af856500f6 0xb3c0e98c070bb2 0xa4c1478c09046a 0x17640e049e78512) (w 0xc241e6856a8383 0x16542a781c10306 0x1ee432187c10b2e 0x1f1c3a886db0f9a))))) (q (q (q (q (w 0x30420e0c4e50bb2 0x17c1ba81c10b1e 0x6b403d84ab0792 0x79c4f382170356) (w 0x306c17e816902c2 0xb3c0e98c07182e 0xa3c4608c09046a 0x70633882890526)) (q (w 0x1ef41e48afd0f89 0x85c0cc81ad17ca 0x15ae3e785650956 0xc240c182311645) (w 0x1ef402f832306ea 0xe7c2b1855f17ca 0x1ec3b780050012 0x191c2c885930ad6))) (q (q (w 0x1f4437087570f9e 0x301c03181c10f96 0x5840b48c171836 0x8d416781d305fa) (w 0x17642728c0903ce 0x230414782930512 0x14082405f8ce2 0x306c603807b0307)) (q (w 0x5a40b081d3182e 0xb3c338823505fa 0x1e8a0e0c67117e2 0x17643d58231923a) (w 0x181c59f861a8613 0x1c00680110c52 0xc8c18487ae8647 0x17c14782930512)))) (q (q (q (w 0x440c043098382 0x15ae2738007001a 0x19c418481ad17bd 0xa3c0e0856b0526) (w 0x8c43d743098512 0xc242b183230f56 0xa4c147805f0382 0x17e33885d90512)) (q (w 0x5ea0e0c24d01bd 0x163c3e342318022 0x2ca43df43098f96 0x1f2c3c687690d12) (w 0x11fc3c843238d5a 0x28e438b45918d16 0x19b417286728b27 0x176455584b68c53))) (q (q (w 0xf3c107812d0bbe 0x17f62fe860a8c87 0x5745d286430c59 0x204431481611746) (w 0x4b4599460b841e 0x182c1728627079e 0x18a40b08ba302ba 0x2ecc4088ba5041e)) (q (w 0x5845d1860b05ca 0x182e10788110c52 0x190e35082e50e1d 0x1aba338c5dd121d) (w 0x15dc38d46db8aee 0x190a2bbc6db05ca 0x1d4630586db88fe 0x15de1f4855f0aed))))))) (q (q (q (q (q (q (w 0x1ee638d858f0e39 0x1ee417286210d5d 0x230656c870a8f73 0x23041728be10d39) (w 0x20445d2820f07d2 0x77c58185929183 0x144082490f839e 0x243c4f3cad3057a)) (q (w 0xb045d283e90bba 0x243e1ad860b020e 0x28e638582e50d39 0x17942af88cb0b25) (w 0x2e942ee85d90952 0x2aae2c683e90ea2 0x2f841e282e50c59 0x2b664088ba5041e))) (q (q (w 0x1d442ee85d90b99 0x153c42e859295cf 0xbec4364afd8a9a 0x77c2af854b060e) (w 0xc841ff802a9607 0xe4c1ca836506ba 0x19443868067018a 0xb9438386b90c5a)) (q (w 0xae2ef85dd0bb2 0x1aa42c283271505 0x2cc40638563005a 0xac32586950d3e) (w 0xae4569825d0ae6 0x2b9c0e984e50b1a 0x177c17d829d165e 0x2bf40b387510c16)))) (q (q (q (w 0x164c15185a7174a 0xfa4160890f1606 0x2044107816915b2 0x74c58b894c8057) (w 0x2cbc188831306a2 0x16e42b1829d0a46 0x12a42288aab0bca 0xfa41518a390056)) (q (w 0xae1f48bf11022 0x97635482e50e29 0xc8632183610ce1 0x1ac434f80c7100d) (w 0x230a1aec64b0d2a 0xb9438e8ba50bb2 0xf9c4bb859286cb 0x28e407c8b6d1642))) (q (q (w 0xfa45b884ab0c86 0xd9446186b089cb 0x2e942ec8b7104ba 0xfa45f88a3915b2) (w 0x19c6408820f02d2 0x4140078a8b10d9 0xc8415c82bd04a6 0xd7435480330b26)) (q (w 0x204410781670d4e 0x972190c3e90c1e 0x12a419084e506ca 0x16343dc86710bc6) (w 0x1d4430581070582 0xac5d2890f15fa 0xfa45f88a3915b2 0x1734408820f02d2))))) (q (q (q (q (w 0x17742ec890f15fa 0xae3a88ba507d2 0x9760ef855f10d9 0x2e94107812d1475) (w 0xc860158ba30ea2 0x74c0d08a27165d 0x2e6410c821b14f2 0x159435d860f17da)) (q (w 0x74c559435d87d2 0x204417989e102da 0xd961f48565041e 0xd942c6835d0f71) (w 0x41c01583211472 0x17642e682c10c16 0x5b21aec7510bba 0x177c1ae823d141a))) (q (q (w 0x20445d2820f07d2 0xac5d1860b020e 0x2e6453981b886bb 0x1c3438e83b30546) (w 0x86c328843f088e 0xf3c316807502c6 0x12d425b843b076e 0xd741728b950d76)) (q (w 0x83c09685df0bb2 0x2e8c3a88811174a 0xc8451c85650056 0x279c42e402b87d2) (w 0x15342a7859303be 0xb0430581070056 0x1372015cba507d2 0x1e4129821d035e)))) (q (q (q (w 0x2b4c4368b991516 0x139c1f488110572 0x2e644ea8a6a8643 0x2b3c0d0847f09ba) (w 0xbe45978629042e 0xc8416782cd05a2 0x177c2ee836d0c86 0x2174181835b041e)) (q (w 0x157c2a681df0a8a 0x20445d2854f0b26 0x209c321435d87d2 0x29ac0b480f71746) (w 0x68426e807b1732 0x86410b81e1159e 0xb4417c8b2f0c52 0x204410782cf059a))) (q (q (w 0xd6c2af81df0a8a 0x190a0d0c3e910ba 0x94c2bb85c7163a 0x21b412580f71516) (w 0x68415c8ad3057a 0xd6c18184e706ba 0x77c2af885d0a8a 0xfa42a6854f0b26)) (q (w 0x2a320d0c811174a 0x6845d2821f1182 0xc0c186855086bb 0xbdc1074365860e) (w 0xfa42af836510da 0x76a1aec35d1022 0x8741d9c8af0a0a 0xdb403b869109ba)))))) (q (q (q (q (q (w 0xae415e832104a6 0x8e417c8bf3165e 0x157c1b2820f046a 0x190a17cc81107d2) (w 0x21b4168862912ae 0x157c1b2835d05f2 0x20441f485dd0bb2 0x237a0d0c1a10056)) (q (w 0x2e940d085930056 0x190a17cc6290db6 0x83c0b08ba309ae 0x164c0158811174a) (w 0x237c5d241a18342 0xbe2015c5930056 0x77c01541a18342 0x190a015c3e90342))) (q (q (w 0xaa0d0c02b08f6 0x2e8c0b086290db6 0xae10788110342 0x1ab20d0c2c711bd) (w 0x28ec34e42f99476 0x70416a82bc8643 0x135e4ce86ae86bb 0xada1aec35d057d)) (q (w 0x872272c2d3049a 0x57417e455180e2 0x164e08082b68aef 0xa3456e45c785a2) (w 0x1434010885a8c17 0x158c44781d3110e 0x17645914629835a 0x85c11b8627043e)))) (q (q (q (w 0x190e0e981ad0ac6 0x95452580a5056d 0x190c34e867197da 0x7c435686290a22) (w 0x158c0d68887042e 0xa5c1468add03a6 0x8740f886708c53 0x190e0e98565042e)) (q (w 0x19c63558c150d65 0x190c34e86270a8a 0x19c434e464383a6 0x1ab410f855f0aca) (w 0x14ba338c2370c4e 0x1aac2a785dd1132 0xa5c45e86b08d23 0x162446a858d15ba))) (q (q (w 0x35405480a50d3e 0x95c4a087090c0a 0x7740e988110bb2 0x1ae6179864b111a) (w 0x1ac406089a30d3d 0xc7c3058a4b01aa 0x2c1c28780af0c0a 0x2be179864b0bbe)) (q (w 0x1a7c2208a7b0d41 0x192c52580d50182 0x1ae440886af05e6 0x4a435046bb8d62) (w 0x260c35141298d3a 0x17641f384390952 0x189c0a7857b0bbe 0x2fb401080710d3a))))) (q (q (q (q (w 0x6ac57b821b0496 0x1a5c2ee86050e12 0xbcc325888d03ba 0x144c356457b9022) (w 0x177e35885d90b5e 0x20442ef88290d51 0x22340ef857309be 0x1ac42ec89068db7)) (q (w 0x1c5613785868e0f 0x67c0d68add09c2 0x77c40882570d72 0x1b6a35cc88d03a6) (w 0x67c56e828d0e0e 0x1b6e446881103a6 0x1a8c2548af9086d 0x1ac436d843b088e))) (q (q (w 0x2b74354828d1132 0x6640cf81ad0506 0x192c44681df03a6 0x1b6e408857305e6) (w 0x10ec2238927086d 0x18142bd87090042 0xbcc32586b10d76 0x86c05786a91132)) (q (w 0x74c0ee86db09be 0x15cc44681df1022 0x182e14b860a8af7 0x22340e988110af6) (w 0x11045f681288af7 0x1aa430586b10d76 0x74c408821b015e 0x137c179864b03ba)))) (q (q (q (w 0x1a7c44681df0ae6 0x11042ef40af8af6 0x2b74354828d0d62 0x2044057819f035a) (w 0xbcc325888d03a6 0x1a8a057c57b0d3e 0x1104223869f10be 0x18842d681298c96)) (q (w 0xa4c35882f30bb2 0x2b7416788090d5e 0xd7c299457b8512 0x26342cf84d10d42) (w 0x16542cb86af0c02 0x1a3c34c86b30c42 0x73c0f386b10d4a 0x145c2c681d90d56))) (q (q (w 0x17642d685af0a32 0xa4c35881290d5a 0xa2456e857b05e6 0x79e45e869e8253) (w 0x155c29a88c90d45 0xd7e179864b0bb2 0x181417d804303f9 0x1ac41af8a430992)) (q (w 0xb3c40486af0c42 0x1a7c351843b0526 0x1aa42d68441088e 0x192c2ec84df0d6a) (w 0x178c35886ad05e6 0x1abc3108ad3129a 0xd7e14982cf1012 0x17641af855b1669)))))))) (q (q (q (q (q (q (q (w 0x1abc31086b10d5a 0xd7e14982cf1012 0xbcc32585d91179 0x1a7c5c784328a33) (w 0x18841af86d90a32 0x253415c86af0502 0xa4c35885d91012 0x135a1afc5e3059e)) (q (w 0x1acc35884d11826 0xa4c2ee852f0d56 0x1ab435986ab0a9e 0x19b424286a289af) (w 0x14ba1a1c15d0686 0x1466356854f0bba 0x158434e8be11231 0x134460988990d52))) (q (q (w 0xd0c31382290a32 0x1a4c17e86ab09ae 0x73c0e981e903b2 0xb3c09486b306be) (w 0xa4c14486ad15ba 0x182c5a386908253 0x1a9c0e781d30382 0x1aa4356802d0abe)) (q (w 0xd0e094888d0ac6 0x1c431382331829 0x19c410a8c1b0c0a 0xae415e8ad304fe) (w 0x157c35586ad0d2e 0xd7e44685650d3a 0x1a8426bc47f1671 0x146616082d50cda)))) (q (q (q (w 0xd0c5ab8add06be 0x22342af86ad0d56 0x253c26e43438252 0x7e42ee85d90a8a) (w 0x74c0f88217035a 0x1aac28c86ac86bf 0x22341358add06be 0x1ab21afc3430252)) (q (w 0x7d411b827f0c86 0x137459882b9043e 0x74c15788090c52 0x4a444682f30322) (w 0x79a28cc35f0686 0xa1c052860515ee 0x1abc05786210416 0x192c2ec84e11826))) (q (q (w 0x77c0ee86b105e6 0x110448341e7911a 0x2bdc012869f110a 0x6b414380a50c0a) (w 0xae415d81dd03ce 0x2234179864b0bb2 0x110453d41e78d62 0x2b7414681e68a67)) (q (w 0xd0c1af85190382 0x1aba094c1290d4e 0x1aca057c6b9015e 0x2bc10b41298252) (w 0xa3c44681c5037e 0xb435a40af8252 0x1ab414b85630d52 0x4a4147888d015e))))) (q (q (q (q (w 0xb419e850c815f 0xac359412989c2 0x12447f40af815e 0x51c5e441e7857e) (w 0xd7e0d5821c8687 0xae2272c10309c9 0x7c441241e783ce 0x14d605282be8a33)) (q (w 0x23ba2bdc55f0a95 0x180640185df8abe 0x182e5f981f50a89 0x22ca314c2290c4d) (w 0x1b3c35046438882 0x11cc29685d08ce3 0x1a3e27f86ac8a5b 0x192a348c239159d))) (q (q (w 0xb4433681470542 0x1a6616782cd15ba 0x12d2352c3270d39 0x1ae634f86b5887a) (w 0x178235dc9b30d41 0xc8236cc5eb015e 0x1b642de86ab0aba 0x1a8c24288150d32)) (q (w 0x1ab4168866d0d66 0x1a842df85d08643 0x2b5421d89670b1a 0x29dc35c46d98bd6) (w 0x28ec34e86d90d62 0xb3456e82c10d32 0x12142f58815059e 0xb4433686b30d46)))) (q (q (q (w 0x1aaa190c3210d5a 0x16ec2de86af0066 0x1ae646f86aa8d33 0x21ca348c1df0d21) (w 0x2d6c2b546d98ac2 0xa5c2b546db96ae 0x29844c64707851a 0x8be2f3822e8ea3)) (q (w 0x197c00680110c99 0x16223dcc65f000e 0x1c3374807938a 0x209e3d38011001a) (w 0x5f244cc1d315a5 0x2ee2459c011000e 0xa4c14788c18ad6 0x249e256875c921f))) (q (q (w 0x4400680070d89 0x194450494f8ec6 0x324061865892af 0x260e2f885e092ef) (w 0x3400880070d99 0x48402180609347 0x128434e49c5824e 0x31438649d5893e)) (q (w 0x1c2a506c9770ca2 0x18e2513c717146a 0x52530c1370276 0x1e544d14a79801a) (w 0x184e00886129347 0x1c7638e819d0f75 0x9ea3ddc4a7072d 0x89c1754a838192)))))) (q (q (q (q (q (w 0x13d42c6860c951b 0x80a306c5ab0ffa 0xc9c3dd4203839e 0x67445a47fd80d6) (w 0x2aae09c82ec916b 0x2ace06680d102f9 0x224a56ac06b1141 0xb840574ad9844a)) (q (w 0x2be617380ae95cf 0x2bf627684e90b71 0xe4c19383610f69 0x1f5c3994b03872a) (w 0x71412147d79216 0x17dc2f987c89217 0x24c0e38242963b 0x4e435441c7812e))) (q (q (w 0x17c51c42438cc2 0x28e657c8ae70e4a 0x5a4590c23d05f9 0xae413f8216965f) (w 0xc14187899a9663 0x75c4044b33860e 0x29c2194b39859e 0xb429f81e4967f)) (q (w 0x2e3e11f82fc96db 0x2e6a494c1911251 0xb0c1624b95835a 0x120c240859e8587) (w 0x79e0ee81e6858b 0x15b2240c101105d 0x1dc22e4c5ab0b92 0xef449a4b998b7e)))) (q (q (q (w 0x1b444e43bd8a2e 0x22765838b4e8a2f 0x1dc24e5c5111395 0x2d5c1574b4f9366) (w 0x28560d18a149737 0x1dc25d2c55f09b2 0xf642664bc98d9e 0x121c1334be18956)) (q (w 0xfb45f6c4cd0992 0x11e446f4c11940a 0x162c4d383f6982f 0x30760de81b89837) (w 0x11d62e9852b08e9 0xbf416c82a10d8d 0x1b1a295c1590536 0x14ac14d8239046a))) (q (q (w 0x273e2f489ce8a57 0xfb260fc2670999 0x17dc1784c2187a2 0x132c22e82669847) (w 0x2a543bd4c258992 0x1b1a54ac77108fa 0xb42f24c278546 0x30ae2b484f69853)) (q (w 0x1224423845b0999 0x122422d4c2d890e 0x2462617c4cb099a 0x1ac1044c31876e) (w 0x30d6506869e9867 0x23da61bc43b098d 0x7d42a348f780ca 0x7ac4384c3983d2))))) (q (q (q (q (w 0x25ee4bd82669877 0x309222dc45b0991 0x1a45e04c2582ca 0x16f42df878a987b) (w 0x31062dd878e987f 0x310e3e8847b0f21 0x31163e886cf0f21 0x311e3c889cf0f91)) (q (w 0x1ca2624c43d0fa2 0x74c0e04c4b9322 0x313e23d878c989b 0x1f2a628c4b51332) (w 0x314619a8c511332 0x311a514c1dd1451 0x31246284c47887a 0x172c25a4c49825a))) (q (q (w 0x18da2e5c5ad05da 0x10f4629c12d0d9e 0x312662486470c8a 0x2da262ac7df06d5) (w 0x65c0088007001a 0x1e42574b698382 0x74c42d81ab043a 0x7ac16d485b85aa)) (q (w 0x1f2a62bc2bb057e 0x1fd42d782f10ad2 0x19d421e89b88feb 0xaf24dcc7390e6e) (w 0x14b262cc1f903de 0xcd42e5452d8b7e 0xcd44dc843d05e6 0x1ce43fa86b28b97)))) (q (q (q (w 0xbcc19a843d0b96 0x1f4445c868a8b97 0x55c17985cb0e6e 0x26aa2e5c12d1892) (w 0x1fd635180c915ce 0x87c4d5c0790435 0x1f7c178819906d6 0x40436684af1506)) (q (w 0xcd438887f50206 0x1cac57386a30826 0x216c3ef86f28feb 0x1fd414a828b1346) (w 0x104c19a812d15ce 0x172c31c87450e56 0x22e433f474582e2 0x55c57387a10e56))) (q (q (w 0x4b42e5872b0e8a 0x80410d836a8b97 0x80610f80630332 0xdac4b482251781) (w 0x1f7e112882a8e8b 0xcd43facae70bc1 0x8b611682f090b7 0x315242dcba710b5)) (q (w 0x1b2c3c3800703a6 0x1c3c31b8a09119a 0x40408585e10b7e 0x1824b4c12d0206) (w 0x7b402280df0632 0x239c47282bd024a 0x2396573812d12d2 0x3b44728ae70d75))))))) (q (q (q (q (q (q (w 0x172c19a829f054e 0x17f416540ed82ae 0x12d4235896c8597 0x17f611287dc88d7) (w 0xbb4115825f0595 0x4b41168a0905e2 0x1b843d88ae7020e 0x1c7c35981570c8e)) (q (w 0x172c14c833501da 0x8ae26c837a81db 0x3102116c5550a8d 0xb1c33c425f8b7e) (w 0x1aee19387e08597 0x1b861b582270f95 0x19f23d8c8b90ce5 0x1b823f0c8b91366))) (q (q (w 0xbb416082b903a6 0x1b8c504824b05e2 0xa7c15387e10e3e 0x3b42e58335025a) (w 0x216c35940ed95ce 0x77c2a840ed81da 0x16042c182768aa3 0x1f8612589128dc3)) (q (w 0x1e4a42dc3350bc1 0x3b2472c7cf0b86 0x8b2076c5cb0532 0x273c399422d83b2) (w 0x239e39c862f0e52 0x239a4b4c5bf0e51 0x239e0b8812d02ae 0xcd440889690bc1)))) (q (q (q (w 0x172a076c0ed0e72 0x872076c0ed0532 0xf3c3e545cb80f2 0x1f2a4b6c647096e) (w 0x1e424dcc5eb0bea 0x21ec2f04ba78d6a 0x214642884b49883 0x3102624c6b50fa1)) (q (w 0xf3c3c64c41854a 0x31562df8637096e 0x2d9431983c10c81 0x58c0968c5496cb) (w 0x1754455896d0baa 0x4b40ac81631882 0x2bc172871e92db 0x25b64b68c418056))) (q (q (w 0x25b212fc25f11c9 0x1e6a472c0ed0522 0x16fc2f0896d8bd2 0x2e8c62ac7a10f06) (w 0x3b6076829111ca 0x1ac2472c51f0a19 0x43415d46b58d6a 0x31762468c5b822a)) (q (w 0x18b42ff81d30e89 0x43415e81cf0fc2 0x20440b888e7022a 0x17fe153829f01da) (w 0x1d163f087b10e09 0x55c3a289130e3d 0x2044096824b0bfe 0x21422ffc0ed18ba))))) (q (q (q (q (w 0x11e409684131226 0x17fc12580ed066a 0x1d1656887f48bff 0x1d1456e82a70d69) (w 0x4b408a810d057a 0x1ad634b86b308f2 0x1a5c35a88b90cd9 0x317413185ff0d66)) (q (w 0xcd4076812d1022 0x10f462845ff8532 0x10f462386448d6b 0x4b46288c528e8b) (w 0x4b40ab874502ae 0x191c35a87d08e8b 0x17fc0ab812d0e8a 0x12322ffc0ed091a))) (q (q (w 0x3b42ff86b582b2 0x17f62fe86f28bff 0x17f40ef87d50f31 0x43415e8639039e) (w 0xcd43d0811502ae 0x17fc351872b15ce 0x123407645fd81da 0x3b607686b50bfa)) (q (w 0x17f60df81c50435 0x17fe0e982370431 0x192a35ac413095d 0x1bce2098a0d018e) (w 0x193a3a2c3c30c6d 0x86a3d8c65305be 0x22ca3eac23b033e 0x4123f0c197001a)))) (q (q (q (w 0x1f023fac011001a 0x151a3e0c5c30b8a 0xa2c5b4485186da 0x78c42848b3852a) (w 0x17143cc48518bc6 0x2b4654c82b891cf 0x184a4afc95f0571 0x89c46d46138f5a)) (q (w 0x236e5b284b88f5b 0x30f2623cb65096d 0x229c3cc4225844a 0x1dbc368869c987b) (w 0x229c3554c51924e 0x313e62787ca98a7 0x3176323847b0c6d 0x1cca208c4110141))) (q (q (w 0x2ecc3594c5f9476 0x1a2416387ca9767 0x318e024810498c3 0x319606f87e1057d) (w 0x1ca22ddc5bb0ef9 0x11f42304c678da2 0x1f843fa82be98d3 0x31b6453868698d7)) (q (w 0x1ac4359843d0ce1 0x31be03582068ce3 0x31c618383010a0d 0x17e60a085f9164d) (w 0x31ce170836b0f1a 0xb8617085f906d5 0xb8456585bf0f95 0x11ac2f042e198e6)))))) (q (q (q (q (q (w 0x1e2c2e0878e9597 0xa5c00645c18f82 0x1cc0d88b4c8f83 0x12025a6c02f019e) (w 0x97c2f044818206 0x31d614a856a98e7 0x15120c1c0030305 0x178c62c8c7783b2)) (q (w 0x31ae06f8c6a98b3 0x2f025c1c2d51705 0x28ac40c4c79839e 0x4453c4c7b8576) (w 0x9a406f4a79800e 0x1a2c16387d098fb 0x320616081fc98ff 0x2b5208fc0bb023d))) (q (q (w 0x136457a4ad5833a 0xb8441b8bc695eb 0x40c08086cc906f 0x1e0c2df87a0978f) (w 0xb8617088371907 0x1a8241bc2df1591 0x20dc3494ac985c2 0x180c07f469385c2)) (q (w 0x16fc35940018002 0x3fe56482e10d26 0x2b12301c5e31139 0x32c30246938bc6) (w 0x6c40c04837819e 0x17143e2489d89c2 0xaea562cc3f0f26 0x16fc3c64ac984a6)))) (q (q (q (w 0x153c3b44c3f8f96 0x4430f4c858ece 0x186a643c00d000e 0x322600680070022) (w 0x1e1436487411079 0x1f1423d878a8d93 0x20f60fc85448f0b 0x3fe17080ff0d45)) (q (w 0x1ca2170c7f30bc1 0x2b415d4c8b8b8a 0x1cca646c58b1836 0x25a439c4c8f8a26) (w 0x324646e82b892d3 0x1ce2649c3111151 0x4d433a4c958b7e 0x1ca464a898e992f))) (q (q (w 0x3fc395883501fe 0x20d628889e281ff 0x1f8264ac1030d7d 0x2c943b74c9983d2) (w 0xafc16787e09937 0x25b43d04c9d8576 0x327e1b086e892db 0x32863af879b0f06)) (q (w 0x270e193843d1385 0x328e09a813f0c49 0x32963e185c50f21 0x306a314c6290d59) (w 0x9c42c34ca781be 0x2de43594ca984ca 0x1efc4c5878c96f3 0x32ae4dc85e09317))))) (q (q (q (q (w 0x1782460c0df1181 0x10ec21a4cad958a 0x32c65628caa995f 0x32ce35585bd0d65) (w 0x18e265ac2a101fd 0xbf410f823f182a 0x1e6c65a89a3059e 0x1d7c07f829b0f42)) (q (w 0x1e6265accb10f32 0x328635186391942 0x3fc65a81631962 0x328c0a58626996b) (w 0x1da411486328297 0x32d61798cb49947 0x32de24281351475 0x32e6168815905f9))) (q (q (w 0x32ee3b785bf124d 0x31aa65ec5bf0c6d 0x32fe2b585e317aa 0x178c3498bd50fc1) (w 0x32dc3414bd58ad6 0x1b8c5f987e10f56 0xc844a7856b1346 0xb442f182cd059e)) (q (w 0x32de14d8bd48643 0x3142660c5bf0f11 0xe42628cb650722 0x31443af879b0c32) (w 0x49c0778029063e 0x12bc462837901a2 0xd6c181836f02fe 0x291c15c887100fa)))) (q (q (q (w 0x7d411f8c390202 0x32dc51781d903e6 0x178c0ac8a2b1972 0x32d41f4829b0642) (w 0xa6c65f40ef81fe 0x58c62388f28723 0x22ac61c82fd025a 0xa9443d85e313ce)) (q (w 0xc84077839103b2 0x3be07f83e9196a 0x1e02190ccbd0c8d 0x15fc15f43919732) (w 0xa8407748c597e6 0x4c433f40ef81fe 0x3fc14880ee91e7 0x2e661f485e081df))) (q (q (w 0x2e9e31b813f174d 0x1ac4313843d1569 0x2b7411f86ad1766 0xfa46584ab59372) (w 0x31242df8ba6988f 0x2e9e0a588ab0ce2 0x1e1a624c3e91955 0x97c37188c10b7e)) (q (w 0x2a3e547871e98a3 0x76415c824b1412 0xfa455a8c4918a2 0x32e414d82d1188e) (w 0x2a12504c0ff054a 0x16fc5178c3901ee 0x1e043b886c708f6 0x178c14d8cb91412))))))))) (q (q (q (q (q (q (q (q (w 0x311c07f80ef095a 0x18d454a867a9413 0x178c096816301da 0xb3c5c740ed9372) (w 0x31245d38c51145f 0x3b4152829b1372 0x3fc0778a09095a 0x3b45a7878081db)) (q (w 0x26e41f480ef095a 0x3fc15083e918aa 0xaec432810481db 0x3fc14880ec81df) (w 0x12b4338869e81db 0x50409d865281ff 0x5040a9864a8ce3 0x196c2e186669413))) (q (q (w 0x2a162f189ee8b87 0x3142f0843f08d5 0x9041448bfa88d7 0x2a560ae82fd047e) (w 0x2ad6008856b194d 0x1ee2582c0111609 0x4fc09d8623047e 0x4ec09a8648969f)) (q (w 0x192c0a3866c974f 0x1eac6444147974e 0x195c223876c988f 0x314651d87e49893) (w 0x2b6a3f2c3c10fc9 0x287c6234adb8b8a 0x32260ae8b8e98ab 0x188a582c7871609)))) (q (q (q (w 0x31241e18645088e 0x1ac2653c4b5096e 0x18ec53c4aa39546 0x2a940f78a169957) (w 0x11ec64486e29963 0x12e425a83c318ba 0x19ac22387d0996b 0x2a5422387b8996f)) (q (w 0x2a5614982891912 0x173c2568c511891 0x22ac25881ff01da 0x1d6a65cc4b50962) (w 0x11ec5e54927924e 0x249a5e5c4b9096a 0x266462747458e8a 0x313e25a892798ba))) (q (q (w 0x1ad625886b50e89 0x1d16653847b196d 0x329e335843f0f01 0x253a35ac6b50971) (w 0x1ad45c38c8918aa 0x7fc0768b6f096a 0x1ad614982890962 0x1dba3a2c7451795)) (q (w 0x12d45b3847b196a 0x31245b38c50970f 0x1ad43a28b87152a 0xa2425881ff01da) (w 0x322462746b58526 0x173c25a88ab160a 0x2a5625881ff01da 0x19ac3c080c51595))))) (q (q (q (q (w 0x173c25a8a9508f6 0xa4c35a84ad01fe 0x12c40ff80ed0512 0x1ad6592878e81ff) (w 0x189a07fc28f01fd 0x192c56e8151047e 0xbf4144828f169e 0x7fc07680ff025a)) (q (w 0x2dbc5c440ff8962 0x2a5625881ff01da 0x2a5654a8b671971 0x2fec22389911609) (w 0x3b416c86e30f72 0xa4c54a84b103fe 0x1ee24c8c0ff0512 0xb5c50782d90276))) (q (q (w 0x7fc0768991028e 0x1e3207fc0ff0962 0x1f9462449919476 0x1f9625884b5096e) (w 0x54609f81510c95 0x544313813b0c45 0x3fe14780fe952b 0x2b2e3ae80690c6d)) (q (w 0x2d3e3c686371292 0x174a309cb250c25 0x3fa5b3c76f190a 0x312c39c40ff95f2) (w 0x3b407f86970ce2 0x317a5c3c4b103fe 0x12b4394872508f6 0x1ce45c3843f0e4e)))) (q (q (q (w 0x3fc34b86710ca6 0x3fe25881ff01da 0x474091840f0179 0x2e2657c85e0970f) (w 0x10fc3ae8a1f0f19 0x2f2e09d8af908d6 0x1e443c688210f11 0x17942358bcb0ac2)) (q (w 0x4ec57c82e901fe 0x29525e5c293087e 0x744a04c4b859e 0x31462e085e0989f) (w 0x287a62acaf918e5 0x317e3ad877b0b9e 0x2d9425c874516dd 0xa2406f890e8e8b))) (q (q (w 0x220e0ae888296df 0x243e6258289121d 0x35c62f4c7384ae 0x2ce415d80a50302) (w 0xa4c5dc856b059e 0x95c6398c0d0962 0x304c28184e098bf 0x2ee2644c9410526)) (q (w 0x32241498c5f161a 0x95c6398c0d0bca 0x35406b8180961b 0x7fc1478b0c98bf) (w 0x4ec07182e901fe 0x184c5fd4bcb9796 0x173c5e446138dc6 0x1f2c59287c69793)))))) (q (q (q (q (q (w 0x1dae64d876a996b 0x297c53a8a330ffd 0x303252fc4ef066e 0x1dac3b64a75849a) (w 0x2c2e58585568ed7 0x1dac50f8cb50f91 0x4ec5e5829315f2 0x3fc1e48c508ed7)) (q (w 0x2f2c57c876b05d2 0x287e19b84368ed7 0xa4c65b88890f99 0x111c5e580e315f2) (w 0x1c118476b8ed6 0x1a72118c00d032e 0xa4c55142f985f2 0x1ab42b0869d0782))) (q (q (w 0x1dac17480ff0bca 0x54444186269113 0xa3c56e8889028e 0x5463b580e30512) (w 0xa4c35889850d59 0x5463b581510d52 0x1dae52a84e11825 0x4fc31d829b14f1)) (q (w 0x144c1e788f08c77 0x23c646f86ac9113 0xa440a882930cd1 0x163c4658664930b) (w 0xebc25a4a798cce 0x12c40ff828f161a 0x26142d382e901fe 0x28441d788da9547)))) (q (q (q (w 0xebe2d384b1161a 0xebc333cb250ccd 0xa3c4c28af903fe 0x54433582e901fe) (w 0x12145518a78875f 0x16f41d788830c92 0xba407f89eb0cc6 0xa3c3dc866b130a)) (q (w 0x13821d7c1510512 0xebc3338c1318e6 0x19ac4c285a715f2 0x220c3dc43af82a2) (w 0x2e9c3118289051e 0xebe0a883af027e 0x12160eb81031299 0x321a284c1c90a11))) (q (q (w 0xa441d746678d06 0xebc148864a875f 0x237c3c6415182a2 0x191c24787ca875f) (w 0x192421f867a891f 0xa1c2818b468d07 0x2ccc0c38b6e91b7 0x135626a828f0526)) (q (w 0x24404b83530075 0x2fec6048c02812f 0x12ac51c49858f72 0x3b624980ec9473) (w 0x1f5a4ddcaf91375 0x156c55247d783fe 0x1bce13986f294f3 0x32ea551c1031705))))) (q (q (q (q (w 0x156c6584aa5895a 0x20a62b18828961b 0x1f9a251c4a3163d 0x15942e547e78aba) (w 0x17ee2e285fa8b97 0x302a22fc55b08bd 0x9343a84b1f814e 0x2aae16e8aaa8ea3)) (q (w 0x1b6a5c1c5f71015 0x12544e746db805a 0x22262f78888939f 0x17a524c3151491) (w 0x138c28d405f95f2 0x146e12d880689c7 0x21fa403c1571821 0xb8c47c487f892a))) (q (q (w 0x1f7e09e87de91f3 0x282a56cc13d15b1 0xb7c1754a0b85c6 0x127624e8b0285d7) (w 0x1782581c4ab1859 0x125454e4ba7894e 0x11d62de8474892b 0x2a0a52fc4ad14bd)) (q (w 0x157c2a84a8385ca 0x127e24f8ada8aa3 0x1eb21a7c34f1491 0xb9c5d345f78bee) (w 0x125609a84948f5b 0x151415c84eb01bd 0x8453848a5914a 0x7bc3f04a498dd6)))) (q (q (q (w 0x2a760f481e494e3 0x18dc3c888890f19 0x153c3cc48898f12 0x1a9635286a895b7) (w 0x31545c48c731589 0x302e1148c149797 0x1612606c3271629 0x40c0bf4c11860a)) (q (w 0x30b64a682b915a6 0x196a2e3c2550b8d 0x31ce3508637026e 0x192a643c1370c49) (w 0x4bc3464987930e 0xb345fd4c9b8d66 0xfb42664cb1859e 0x32d6144861287db))) (q (q (w 0x321e4c3812f190d 0x173c32e80c517fd 0x1e225ffc7730d46 0xf142514cb7864e) (w 0x32ee0fc8bf29973 0x21a25f3cbe70ee5 0x268a65ec19f0abe 0x261465a4cbf930a)) (q (w 0x12d45f349859346 0x4b40e98c0700ea 0x5b44c285cf1156 0x12ec18449858522) (w 0x1ee2184cb8d1716 0xc2225dcc091806 0x13fc3cb4309924e 0x249e3d0879d0f36))))))) (q (q (q (q (q (q (w 0xc2424786cf0d69 0x31143cf4309924e 0x173c4c2815d0612 0x4b417d82890522) (w 0xbee5e5862b051e 0xc260d6856317bd 0x18ac14784df05f6 0x77c45242fb9796)) (q (w 0xd94436448f8abe 0xbea35ac55f03be 0xbee5e5862b12aa 0x1be4327858f161d) (w 0x1bf438087030dde 0x163c33546f98dfe 0xbec02f8c50914b 0x123c11a86b4924f))) (q (q (w 0x261602f836a891f 0x2f2c26e8927091e 0x2612247c2fb051e 0x123c4f584df0612) (w 0xbee1478bcb05f6 0xb3c247c1df17e5 0x15e462349278abe 0xb3c4138c090dc6)) (q (w 0x15e62e082c1059a 0x268a17dc2f705f5 0x2ff430988278976 0x261611a82390512) (w 0x184a2bcc9270af1 0xa3c4d18bfb0976 0x261449e82fd059e 0x2f2c17d862b0522)))) (q (q (q (w 0x18e447986a28977 0x157c2a2414b8296 0x1be65e586f88c27 0x311c36384411045) (w 0x2ff45fc88550f72 0x8d411c82e90512 0x267237ccbcb0df2 0x23c4a988f388f2)) (q (w 0x1bfc37e87010e06 0x1be44f58b710df6 0x12ec17d8bcb128a 0x2f3c2bc408f8522) (w 0xbf4167828f036e 0x23e17d8bcb011e 0xbee1b5805f0c55 0x179417d802d1825))) (q (q (w 0x1e8421e87808977 0x23c5e584ba8af3 0x12ee16c884c811f 0xbea37cc12f0cfd) (w 0x29d45dc46fb98aa 0xc8237ec25709c2 0x1bf237fcc3f0452 0x1bee37d8257121e)) (q (w 0x1bf6180830f136d 0x208a380cc310761 0x311c3dc89a3088e 0x8d45fc8bfd10aa) (w 0xa3c14481ff05d2 0xa0458581fc85d3 0x171c4a682b90212 0x4260e982fd02da))))) (q (q (q (q (w 0xc5c1a0846913d9 0x1c40fe85570622 0x301c0848075010e 0xa2417e8cbf03a6) (w 0x21e02f82e9051e 0xa2404382cf104d 0x1f92043c05f051e 0x301c0ae80750b22)) (q (w 0x4ec17e81d30212 0x1f443348cb117f6 0x17c17480870f3e 0x23c0578289051e) (w 0x304c2e085e10df6 0xa4437d895509c2 0x42610683b0810f 0xbea0b6c56114bd))) (q (q (w 0x21c4f585c11712 0x8341478308841b 0x83604389eb09be 0x2ee42b58b3909a9) (w 0xa3c53a80d701aa 0x179412b85631912 0x249405a42e993d6 0x2d61ed886b04ce)) (q (w 0x83217dc31f1629 0x21e043808f05d2 0x266a047ca190639 0x2cd4358420d92c6) (w 0x19b40a186268613 0x8120a1cc87130e 0x135631c83b180d2 0x164658d86290409)))) (q (q (q (w 0x36c00980a514ad 0x1bee0e987e08b8f 0x1bf618583050df9 0x208e3388a090d2d) (w 0x2ee2413c2d5056d 0x95c19584e10ea2 0x213648d89408ea3 0x215612a80d51271)) (q (w 0x1ab248dc91b1495 0x34c43349278282 0x25160c08c1290cf 0x194a4a6c4e11835) (w 0x32524a9c44705e6 0x1a5c09a86750202 0x261e63c82be930b 0xaf415d825502f9))) (q (q (w 0x27b664b8696936f 0x1932504c0d51495 0x95415f486790ce 0x62407182ae9433) (w 0x104c37e886701ca 0x5340a0866c81cb 0x504302414d93da 0x1c940a0869c8dfb)) (q (w 0x1cbc0a086a890cf 0x295e37e86be93db 0x1cc4394888b0e49 0x261408086fc9117) (w 0xb7c2f046fd829a 0xc4c2008bda930b 0x5c407a440187f2 0x297e0298a6482e3)))))) (q (q (q (q (q (w 0x2ba2072c85501c9 0x2a5c4db44018802 0x1d463a8894490ab 0x1e024dbcb530e49) (w 0x2ac5ee45bb8b76 0xe761ce836e94cb 0x29d6355849f0d39 0x1bf254bc1411675)) (q (w 0x122a37ec14d0206 0x129c3ae4ae992c6 0xce4253c9d50d42 0x20c406b8451086e) (w 0x24ba4eac8150926 0x71437d492f8a9e 0x2d5a37dc21b043a 0x211c4ee4b0b83ca))) (q (q (w 0x2440a84930aba 0x10dc1f78a2493bb 0x2054249892513a6 0x12843544a258012) (w 0x12843594b0f8f12 0x27546094b158f26 0x1444f83f909c2 0x20c406b84a71256)) (q (w 0x1a9c250878693ab 0x24ac1fc889e966b 0x14524489f800a 0xc5c1b389dc9257) (w 0x20c406b8a25094e 0x129a4eacb3513aa 0x20c406b89d5113e 0x15842db850c93ab)))) (q (q (q (w 0x290c19e81b1094e 0x16de418849313aa 0x275630284a10d95 0x57c12381fd0f81) (w 0x11c2ab8491022a 0x102123ca4f00a6 0x122408a8557052e 0x91c0ed806f02d6)) (q (w 0x25bc14684cd0526 0x108421588470b46 0x161c2c589a709da 0x129c06988150926) (w 0x20c406a89d5001e 0x1ab2020c4e10b6e 0x102037c78d0942 0x129c2a98bf10502))) (q (q (w 0x166c4c94041902a 0x16dc2b2884c82d7 0x10624980410bca 0x91e12c83f50b15) (w 0x1aba020c041094d 0x1e3a2abc6a90d1e 0x2c3c27f85570942 0x155e21d84ff80de)) (q (w 0x16de3c584a10d55 0x298a347c4a10c6d 0x1042ab4a25889e 0x14da2abcb151122) (w 0x144c40a85d70926 0x2c3c44885570a9e 0x14de2db806f162a 0x155e3c784a10d5d))))) (q (q (q (q (w 0x224429b88f31629 0x16dc020855700de 0x926124842e8a6f 0x136c206840512de) (w 0x124c29b84511326 0x20c42538a25166a 0x129c2a98041102a 0xc042174041902a)) (q (w 0x4c4ea44db860a 0x1a3c3144537801e 0xf82347c06f0452 0x24b402046af869e) (w 0x1e3e11382068083 0x23ce18583010ffd 0x29cc4ec818115e1 0x317c37a49d5866e))) (q (q (w 0x15d237ac4df0302 0x104253457587ce 0x1a54250870e8083 0x30dc27f44a18082) (w 0x20c440a849302da 0x13fe26f8891094e 0x28962a788c3161d 0x13fc1db806f02da)) (q (w 0x20c42eb85b709be 0x249227fc891094e 0x2752524c30306ce 0xc1c1b68a491002) (w 0x2054249816d1036 0x30642634b398aba 0x124c0378b39161e 0x2cd42538831102a)))) (q (q (q (w 0x13fc2ab88910b1e 0x277429b4b89962a 0x20542248a49124a 0x277659a84a71062) (w 0x176c0b685750fb1 0x277425385571062 0x15d62eb85aa82db 0xf440b68b0f0a26)) (q (w 0x155c58a858f09fe 0x20545c4806f1122 0x3ac06c416d894e 0x29cc57884370046) (w 0x129c0208493066e 0xcde418881508a2 0xcdc49984050491 0x136c423834f09be))) (q (q (w 0x2cd4249883108a2 0x129a124c4a7102a 0x2bcc2504337925a 0x17f43f044a1961e) (w 0x12843a9890103aa 0x129c2ae8b350082 0x10bc4e980c10742 0x24cc20285a10d82)) (q (w 0x136c4238249066e 0x25bc1a784c907a2 0x2054249816d08a2 0x5b659a84a71062) (w 0x30d2124c0090a6d 0x2434587434f8de6 0x224421d806f066e 0xcde418881512de)))))))) (q (q (q (q (q (q (q (w 0x206c4fb836913a9 0x124c19b84c686d3 0x230c4484337902a 0x2c54587816b0a9e) (w 0x1bc49283ef0fb2 0xedc1ea83d1108e 0x20542eb85b7066e 0x20c41248b35094e)) (q (w 0x5b62538afb02da 0x113c3d787550639 0x114426d433788a2 0x16dc4ce806e8743) (w 0x2c542ab889108f2 0x163c2ba43d182da 0x1bc5878513162a 0xf444488b351672))) (q (q (w 0xf462ab8831094e 0x100c3ec891d161d 0x1bc1e884c3108e 0x20542eb8b150b1e) (w 0x2cd4253883102da 0xf462ab88910492 0x24540b4868f0ad9 0x144c40a85d7125e)) (q (w 0x1286037854f1122 0x133427fc43b0b5d 0x20542eb84930942 0x2c54448806f0a26) (w 0x15842b28b0f0ea6 0x12862db84a71222 0xfbc58a87d91449 0xedc261884700de)))) (q (q (q (w 0x20542eb85b70942 0x92459a84a702da 0xf4641883d11122 0x258c4cd886f0dc9) (w 0x129c57d83d08943 0x24cc2a7861087a3 0x20041b4806f80de 0x129c23c85db0bae)) (q (w 0x124c41883d108a2 0x5b459a8249162a 0x1ba1b4c5b7102a 0x175c2db83690ac2) (w 0x114425384790bb6 0x2cd458a83d11062 0x129c1e4881502da 0x15741b8406f8926))) (q (q (w 0xc00e81db1002 0x1b7448b80eb01b2 0x1bc188832d14c6 0x129c0208493099a) (w 0x20c440a83d108a2 0x10343ec89328083 0x1041ea88470806 0x2cd412483d108a2)) (q (w 0x20540b68831094e 0x1be19984308083 0x3ae4b389310b0d 0x100c20687d91325) (w 0x24020b6c45115fa 0xd1c217424983ba 0xda60f1817c865b 0x1782175c2c105d5))))) (q (q (q (q (w 0x179c3e543d18082 0xebc3c544938bde 0x129e64f8646875f 0x130e010801d086d) (w 0x14de2f385e90f91 0x155e09e81330c49 0x15d63508c530d39 0x1a8a2d0c04112fd)) (q (w 0x16ae54a865d14c2 0x1d7a2dbc63b1345 0x50439445d790ce 0x12de02084b68bb7) (w 0x237a2edc5db0d41 0x3dc24f45fd912a 0x1a84099867c8c23 0x194c09786968c77))) (q (q (w 0x4e4324468f8cea 0x1b7657687288d83 0x2462372c0410969 0x50451d45fd8bfa) (w 0x1d4e09c87228de7 0x13641c289630921 0x139c5e9475592b2 0xc44189848a9003)) (q (w 0x20c60208b40902b 0x1e0a433c8a70edd 0xe1457448918bb6 0x1e62461c95909b2) (w 0x268a480c75f093e 0x127c31f490d927a 0x23e44d808e9223 0xd5248ac04113b5)))) (q (q (q (w 0x1fee0208a130ff6 0x133248bc4d10a75 0x139c5dc491d87ba 0x8a447c492d832a) (w 0x2bf405185b8925f 0x1cc2051c4870912 0x24ca498c73311be 0x17b4399493395fa)) (q (w 0x13ec2c2497f8bd2 0x4ec51d499d8b72 0x276e54986ac93ab 0x2e841a88161185d) (w 0x12a457e89930b72 0x1da44e786329327 0x54434a49cf8ebe 0x1aa4351862911f2))) (q (q (w 0x267421746298082 0x27762548403081a 0x1a8409d82a50cb5 0x275432d49f79476) (w 0x27de4fb8782944b 0x1ecc45387fb0f89 0x29142b189fc8ff7 0x29860af891c9493)) (q (w 0x214a249c4930fa1 0x24543d34a639106 0x1b0609986c0922b 0x1eae3d188210f55) (w 0x195a410cadb0f35 0xcd43af872513ae 0x208c25a49d78082 0x195c500869c94e7)))))) (q (q (q (q (q (w 0x4ec3564a018082 0x10425a84990cca 0x12ec150856a9527 0x1f1254ac1590536) (w 0x1042394adb914e 0x1a7409e863295d3 0x2c743994aed8e4a 0xccc4b0487790ee)) (q (w 0x63c2748a3e95e3 0x1043f24af389ce 0x19fc09986a28fcb 0x28ea0a6c14d0e56) (w 0x141a2edc78d0bb6 0x139c274889b084e 0x33407a489b8bc6 0x35c51e4afb816e))) (q (q (w 0xe3e1c78916947b 0x245e3958c230f35 0x1da24cec99d0869 0x52587c76d0bde) (w 0x8c0d94b158262 0x13641988a1d086e 0x5a448e4b1d8ab6 0x4b459085aa923b)) (q (w 0x28960768a24966b 0x1e9e3b188a70f4d 0x2ccc24584a90741 0x26321d0c30d061e) (w 0x118434b48a78b46 0x2ce639287310cea 0x1045a0c8770bc1 0x2a9c5058c7e9713)))) (q (q (q (w 0x1fcc5c44aa798c2 0x2ac445c86889717 0x1f1423086b2971b 0x24c25e5c76f0d1a) (w 0x24c65e58877171a 0xaec027892903c9 0x223449882c11012 0xfc5628b8b04ae)) (q (w 0x2e84254847916e2 0x5143364931891a 0x51634786c10c96 0x31b433c468f9262) (w 0x15d423980f90d83 0x229c498c0411022 0x13844cd8b8b87ce 0x11e456288770d1e))) (q (q (w 0xb2e165876e8d1f 0x11e459c8aa705dd 0x34c46d4aa790ee 0x1f5c55385e504ae) (w 0x12a45b8803f132a 0x2e2c29c48db82ca 0x12a45d088db09c2 0x114c2488ac510ee)) (q (w 0x236e23c848d0d1e 0x83c4cac0411959 0x2d1a5c5c877154f 0x34c14384370a0a) (w 0x114c2548b8b04ae 0x304c4984b8b891a 0x2e2c270853907ce 0x21dc2548ba111b6))))) (q (q (q (q (w 0x12343478453158a 0x68435648db88f2 0x1b0409986b30d56 0x4b443b820f1672) (w 0x9c28283409263 0x34c1438437168e 0x114c46d893104ae 0x12a45d084790d1e)) (q (w 0x217c246468f891a 0x112421785390a02 0x2e84347840312c6 0x16a2347c48d0952) (w 0x21322d4c4a90806 0x2d0246dc9411242 0xe141bc885d111a 0x15c2490c4910082))) (q (q (w 0x73c2a48471071e 0x2eac07c806b040a 0x1ce43de8be5044e 0x30fc3b7868d0fa2) (w 0xf9c49085dd0b7e 0x12a423c84c50a72 0xde442e803f10ee 0x1d542d48491070a)) (q (w 0x1045d0848d0d1e 0x11c62548b90871f 0x10443b820f0bc1 0x2c6c3eb82049243) (w 0x11c259cc1c71263 0x12343aa85a9071e 0x24e2238c68f1742 0x16244a584210306)))) (q (q (q (w 0x95c45385a30a7e 0x12a423889210bca 0x12441c2837910ba 0x123434787550b52) (w 0x1ce21c7c38f1742 0xe3c2df8c3f16ea 0xe141bc885d007e 0x1a3c3aa85a90922)) (q (w 0x1ce21c7cba1091a 0x11c2347c68d0266 0x12341c7814508a6 0x11c616f8ab0871f) (w 0xeba490c1330d41 0x1e4c33e82c708f2 0x11c249cc38f0e52 0xde442e803f1242))) (q (q (w 0x16a43c68491070a 0x1ca416389390eaa 0x21dc1c787930cfa 0x1b021c7c48d1742) (w 0x832360c5750daa 0x1b02106c42f0a02 0x2f2c29b820d07ce 0x2dc423c84c507d2)) (q (w 0xba4553848d0952 0xba624684a90bca 0x12a420184490419 0x124e29b8492841b) (w 0xac36042e985d2 0x1c7c1728ada898b 0xf9c262876f0d66 0x21c27085a91336))))))) (q (q (q (q (q (q (w 0xe3c5d0849305d2 0xba6020848d0952 0xebc16483bd0d91 0xdd42cb85950446) (w 0xfc248854f1196 0x11e45b8820d0f1a 0x1e2c33e8ac51742 0x12a43c987910bce)) (q (w 0xb04597420d891a 0x24d41e283af0c6e 0x1e243c685670a26 0x1e4c3c8878b041a) (w 0x11e42f282e90eba 0x836246838f0952 0xde41c2885d1731 0x12a424980870922))) (q (q (w 0x2c8a111c041091a 0x30fc0b483210dfe 0x114c46c866a8593 0x1c7c0ce82c91722) (w 0x2eac3b787bd17ca 0xfa411185bf187e 0xde41c2885d007e 0x124c04385a90922)) (q (w 0xe3c24684a91742 0x88e020820d0eaa 0x2d3c0b484ff1721 0x144c01f8b85033a) (w 0x1e243c6870f10ba 0xe141bc82230f22 0x16a42498491010e 0x2e841c7820d0eaa)))) (q (q (q (w 0x836020848d0952 0x1f12111c7f118ad 0x1b5434b42c990ce 0x1e4c2f6872885d3) (w 0x19e436a869c871f 0x1a1c36a86aa877b 0x10423783bd06c2 0x1f5c1d8862e898b)) (q (w 0x321416585d28763 0x189229bc97f0e4a 0x16563438689182a 0x1a5c3998c9f0c5d) (w 0x14dc2ca89f90e62 0x14de5e5897f0fae 0x1a7438582cb1555 0x1a222cbc7250cae))) (q (q (w 0x174e45c866d164e 0x1cc42f6cb290d2d 0x25fc2cb85d30cea 0x7c440445979796) (w 0x1fd4024804f12d6 0x290c62b803b020a 0xa5c14682570b32 0x223429b81650b2e)) (q (w 0x2e8423c8b71007e 0x4b45628afd0952 0x83422889dd0922 0x6843c6403b891a) (w 0x1e4c33e87290f16 0xee23c803b0343 0xf9c56280410445 0x24cc2c0859d1406))))) (q (q (q (q (w 0xec0d08a0308a2 0x12341068ba108f2 0x2bf44ee816a8077 0xf3427141a188a2) (w 0x173448c856d04c2 0x22840e8819b08ea 0x328c31980f9040a 0x32143b4869d0e16)) (q (w 0x2be436186790ece 0x1ab207cc0411636 0x66e02087bf13be 0x164448481cf14d5) (w 0x127c23083e701ee 0x13120e8caf9098a 0x27c418f842f07ce 0x74431f86ab078a))) (q (q (w 0x8a42ca419b8336 0x66e0cd86890c4a 0x66c3b485e901f1 0x2b142d38bcb0526) (w 0x302c31b40f989de 0x1d743c9878b0f1a 0x12a45b8803f01f2 0x3e60b3816908a2)) (q (w 0x1aca0cdc5e90b99 0x1dbc3e287cb094e 0x66a0e8cac5098a 0x1e2c3c6819b8a9e) (w 0x16341f381d10f26 0x5a407c89331406 0x2b140d08b910076 0x11442548ba108f2)))) (q (q (q (w 0x23aa01dc48d041a 0x23ac38240f980d6 0x68657c87470e5e 0x7460f1810518ad) (w 0x5f2111c19d169d 0x7440f181d916fa 0x16742c0857d0a92 0x21bc24883851266)) (q (w 0x1d5450185a907ea 0x8342288afd0076 0x37a01dcba1091a 0xaf40e8c25303a6) (w 0x836086811518b6 0x29fa130cb3f1211 0x1044d843cd9452 0x11d6418862688c3))) (q (q (w 0xaea246c0410e89 0x1b6a0e8c2bd03a2 0x304c4a2892903ba 0x2bdc14380d501a6) (w 0xe7a248c257035a 0x129e081810102fa 0x2442262c04110b5 0x20c431744e39062)) (q (w 0x206446b45378e4a 0x1646020898e8adb 0x16560d880d71281 0x296c027810102f9) (w 0x1044c245979012 0x21dc2c845a98de2 0x1c4456a86a28b23 0x94c46045d38f2e)))))) (q (q (w 0x83417e462592be 0x12244df808e841b 0xaea360c4a9090e 0x119c5b346c98fe2) (w 0x1fac11744678082 0x1f0c39887bf08e6 0x16843a586d30f4a 0x3f41a284670ff6)) (q (w 0x21dc23c84e70b06 0x1041f38489090e 0x16862548b7088cf 0x89c5058b971231) (w 0x1db43b387690e16 0x119a369c76f0e4a 0x4678fe6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163418362162067680691423887366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,109412682498185),(21,12214837311),(22,16040878255),(24,65289410570967669760229511),(25,133606435250206),(27,7822338328240803946633),(29,8966113033551816966300),(31,1094498417932353582),(32,95),(43,58337054090517623562469515),(47,123708011634751),(55,67103352950441143818174599),(62,113261375783055),(63,117659959230615),(67,9150584965792367902814),(71,4929197529088858709148429392117954),(75,435805674616520401644369838214),(79,544757697290793403921059741836),(80,116560246309013),(81,616567892562525062759924121757),(87,516126),(89,136355885326525),(90,564568668182809485801707192465),(110,8781713157805590560972),(111,1026919683100868776),(114,41210733378205472860019245251044655238),(115,74960522106096258303393944),(117,616567893005251421378190950552),(118,123160269013145),(119,103366039666834),(124,31132754719893763979034655),(125,122407096840658888262115334),(126,8412728729037172129949),(127,67404366528360639111888943),(132,589326561757607513619772596395),(143,66498779112442267255906444),(148,70730720759141332610760839),(161,85772108693537),(162,105563586494497),(163,85772108308513),(165,123155772473377),(166,123158188490785),(168,7121267441558950232111),(170,123158188392481),(181,616567590294190183953049755848),(182,75263934301257564868436168),(184,4543794599349140874029354768793736),(188,194621209395299),(189,873790146729820294),(190,873792345753075846),(191,873796743799586950),(192,124804368777350),(193,10470252679),(194,1121529363693240532),(195,873793445264703622),(196,873797843311214726),(203,107214464712872),(205,4612235521361185693788),(208,69520835551190734189486122),(217,71939609680754869359984774),(218,1035927981531660455),(219,869295345074798638),(220,1035927981128999046),(224,1026921332368310440),(227,515041091202301341315915432076),(232,8966144543903720997018),(237,936862535504150670),(240,1062978716488294539),(242,1053937981860438154),(243,1071954579594518667),(256,8781073551538868510735),(257,770149624362426406),(262,4929190101145542870118748566913181),(263,12215124031),(273,62264992836366874651844655),(274,355820107844632593),(277,8966189605742276354218),(278,1071985917689413805),(279,1393962652810086960464033542832548501860614178),(280,1026919682631073959),(289,1035911484024561697),(290,4624946526731039330177480918401192),(291,1094498968694874259),(292,69520872399639042279432326),(296,103366240977043),(302,1058452577677869231),(303,1982587),(304,67103352950441142543343768),(307,8412728724089973784721),(315,9187577560622870315190),(353,123617277192009961460531234),(354,123315045737123898500644930),(356,8634004038396374900798),(357,927827290380312637),(368,7084369475102751801438),(372,7084112724291171647517),(373,851250702679670831),(377,1253439),(380,927794855726546974),(381,896278453555552273),(383,194621209362531),(388,9150620958850762547230),(400,9664684048),(401,128656686153840),(402,106114818744474),(405,1094503914349478027),(406,8191327264458147504329),(410,15033958529),(411,8302012232500166361208),(415,963883583378350214),(416,1035941177416278150),(417,4612122915973982560281),(420,1094503917571219657),(423,963870386016411671),(426,1094503917571113162),(430,8412539549813128274074),(431,8781474434036232470663),(434,15973834947),(436,1058452576536772742),(437,95663820357678),(439,113263389532298),(440,128656552321162),(441,128656686538890),(445,1071985919098724522),(455,12885958746),(456,14362304598),(461,1071985919098437786),(462,941364485930737802),(463,71938244396500788295458962),(464,133605495595203),(469,8670969628123868012742),(470,136355079921832),(471,1053911038456184892),(472,58033752359614987832254506),(473,586853402463107160786244788366),(478,7600761188635789377614),(479,463919145969901590),(484,15772401871),(486,73449401725062269419864198),(488,8590934078),(489,8412670175645416308881),(491,321264441915050288527732538172750590771340),(495,1067481219825541326),(497,8818512056613516525702),(500,12215238719),(502,564568668182777957857818312857),(504,999917329071677587),(507,117661972979858),(508,133055135768722),(509,133055269986450),(510,576523980530999358),(511,1427417854162581457445396562946634865632149570),(512,599232500440074650135412490374),(515,8658059329),(520,134702188167317),(522,8523350641186648252554),(528,14564352151),(549,9187505488733838868674),(554,5050869701673777107024439084695687),(557,616563056637872164009267445920),(559,73450914556265487358607560),(560,436892599530545169),(563,12455259603793587406091183151641091663947052688136066265202779),(565,2596388618048149638251033928130585),(568,4722875425365692899360),(570,43526052309509266626314270),(576,963856642323038294),(578,106114483200139),(582,74961001559291693955293216),(583,1071985919098478764),(584,74962366974176555982839983),(585,2031745),(586,4722803382066648178717),(587,436896997308817433),(588,549501283456376894),(589,4722803382616404000799),(590,70730646359605113329934350),(591,481935743771074586),(592,614091710510798855430001631432),(593,463918595744325646),(594,396364600662286361),(595,71938244396500787423043718),(603,576514084792041504),(605,869290946961080477),(609,999917878961627271),(610,123158188212286),(618,554640662471487170415975325738),(619,37783101309053012204290077),(621,122060287959235),(622,16242229475),(623,16242262243),(624,15705358563),(625,4746440412675010379122459791327258),(626,824258249020907659),(633,3948067152569081397327),(636,124801482539046),(639,119305602539624),(644,8781690634856362746022),(650,508966138433773641),(651,1071953480082661515),(652,8781501455634198216843),(653,1099011915446075539),(657,128108541313192),(658,136355079848104),(661,7896075754493575372886),(662,4929066279031579845472555744329754),(664,4501492001574866247722),(665,4464630029828476837910),(666,97867944616083),(667,510089329938156982771967852576),(668,569519521424225367597751271618),(669,544997684231815238),(680,1058442130840756359),(681,15772426447),(683,702640711069343775),(684,15906472108),(693,124806650757288),(694,73450877491609213990944902),(698,1053955571092799518),(699,869298093987963025),(700,1008923972597653593),(701,1058470170803429546),(712,136352328171642),(713,846774597890318483),(714,1094501717473943687),(715,8965991421516927180934),(716,8966117537701804040339),(719,15052993570294320398402),(720,127008694263983),(721,16645005524),(722,136355885252788),(724,783696712094662721),(725,123155504037921),(731,4543737650481146651058823999266847),(733,133055269265494),(736,16242262139),(737,133051108515864),(739,7896053236495102959750),(740,38690238458684245277122608),(741,932341341542989959),(743,1117015867252736089),(745,69521499588894113466286127),(747,1008919579114192929),(749,864744460943835215),(751,1058470168991228043),(758,58033051509455820983631901),(763,4169450602749730758703),(764,508960088569274399),(765,481939042305957930),(766,58336574317521527745773648),(767,1071952930192629902),(768,1058470168991416459),(769,69823805015486530030190735),(770,80273610948638),(771,1035908187906162790),(772,1071970522513064075),(773,1071985919098495146),(774,601677549183502978562734350374),(775,134156727582867),(776,698116772289273935),(777,1062978719843737770),(780,8265069165717538734161),(781,80273610948720),(782,1026942225639629000),(783,702641815480746012),(784,136347294523422),(786,614091710363193355649211007144),(788,569520125038265146857507504142),(789,123158255747118),(797,85767947296801),(801,563016481593024537),(806,684627416971264024),(819,810742502202245148),(823,1053922586415644778),(824,864774697848676383),(827,508960089509019662),(833,7895909108658951888924),(839,864776898683871263),(840,1058472918978519209),(841,8670987650768647307402),(844,127001982623774),(850,1035941169831927838),(855,9187568534729971564688),(858,129205234172079),(859,35737349390367),(860,8633639238578072944670),(861,3800470679781707800623),(863,864771402066083904),(864,4929197530902579506986946957688989),(866,927821796849270862),(867,963869287847886934),(868,56826081112268649572032594),(869,80273610948698),(870,1008886590141939808),(871,563003285842886688),(872,563003285842673695),(873,41210814510319767582228245080389042223),(874,562999986703556637),(876,15503990991),(877,124806315212970),(878,864774697849143329),(879,1099011914909532372),(880,9187573052623585460403),(881,98967590600828),(882,576514084792107040),(884,508950193568473105),(885,999917328870269063),(889,4169401060405050613791),(890,579424553117143850369313489030),(892,8264843959342521901081),(893,8781677098768578953358),(894,864776349599670305),(896,4827763193615904558984213614649392),(899,136904432869548),(900,1071953480082710663),(906,133605830860978),(910,9150620988537844391975),(932,1013432525933666450),(936,74962366969655361618985094),(937,878307482668359705),(949,9150679561725843792045),(962,128649974784093),(967,4169256928722152636430),(979,8634107664069026340926),(981,1035953816967520344),(982,576527827814703135),(984,864786796167815192),(988,810742502202212376),(989,355825057190371342),(992,9187505470039792124043),(1001,8264925050529462878257),(1002,8781474434036165386382),(1003,105562780344367),(1004,1040450275608510671),(1005,1026942225639678146),(1006,2287612463763440263185),(1007,4722659249833927499793),(1008,1026919682631098536),(1009,9150621011627119288416),(1010,74961001559282895781855264),(1011,8670969627573977489550),(1012,8191286726563405881489),(1014,1094503917638443206),(1015,8412692696941886718105),(1016,5719040153687721467986),(1017,105565331505215),(1019,1035907085978312785),(1020,100617260703894),(1021,2765623197464203175980561680158966498894405694),(1022,3800421135787424604191),(1023,74962182506742967994745030),(1024,1071985919300059340),(1025,129204361674894),(1026,3800308532600855978026),(1027,68917073752772812697968785),(1028,133603280740522),(1029,4722875425365827117088),(1030,129204092256286),(1031,4169401061505165893649),(1032,12886392895),(1033,8523395679932774555783),(1034,15034196169),(1035,134705946468527),(1036,1094481374092542086),(1037,1040449725382910154),(1038,999917328803635350),(1039,544997684231585830),(1040,1053965466496508000),(1041,105563317608481),(1042,1071953480082833547),(1043,801735852837544090),(1044,1044962122311065775),(1045,4722659249833994616863),(1046,1004399485672153223),(1047,963850593868234838),(1048,4722803382616336891921),(1049,1597563),(1050,8596745750431660777551),(1051,824242854582894622),(1052,86322065752154),(1053,80273610948732),(1054,8781708649255677567146),(1055,95667175825457),(1056,136905506832565),(1057,14899863727),(1058,1076465869292830766),(1059,8412728724089973891266),(1060,963870386218524806),(1061,819735405792378934),(1062,8966153548354129412230),(1063,1040432131183337622),(1064,1062978719642673291),(1065,106114416058492),(1066,7158183477946310934662),(1067,563016481593065532),(1068,1004406082742042763),(1070,129758144315567),(1071,15973753047),(1072,133606032556210),(1073,16309330098),(1074,12617924747),(1076,1071985915743035558),(1077,122060220686486),(1078,8781523980779362050218),(1080,1094504467595583658),(1081,15973753039),(1082,4612203982418153299997),(1083,16644571265),(1084,15033442334),(1085,16644833409),(1086,10201604120),(1087,4722803382067185049629),(1088,4722929499351238410332),(1089,106114483200145),(1090,1044962120432017583),(1091,1040432130981970062),(1092,9150620967645580312623),(1093,579418205149367337196844482586),(1094,12886327359),(1095,130857387450534),(1096,123158187950113),(1097,576496489652813855),(1098,106113609998385),(1099,7896071203059352993814),(1100,103365838479507),(1101,1094501718413795543),(1102,8634098644228005576842),(1103,1089989321216409735),(1104,216198623187427342),(1105,1035923583082487942),(1106,684613671666475032),(1107,1117026313418997943),(1108,74962366992199753001402566),(1109,15033663581),(1110,1071985917487980717),(1111,15906513068),(1112,123159598211216),(1113,1026921331898392726),(1114,3800421126440300699673),(1115,8523395675534191083655),(1116,562985691710226461),(1117,136351657074840),(1118,576527280542244889),(1119,6494024117452704669832),(1121,73450914551758039910301890),(1122,74055672641001775267397786),(1123,1035927975893524519),(1124,576527280542326809),(1125,38690238463189494776291420),(1126,12617859123),(1127,12616884267),(1128,7969930299079226892424),(1129,4722875449007675924497),(1130,1482906),(1131,1053940181017772170),(1132,279253416017125401),(1133,601708380518649919234855256214),(1134,806178421851078678),(1135,563012083009683516),(1136,71939277558301695017074823),(1137,98410451886102),(1138,9187550532425552830630),(1139,1053965466362183771),(1140,71939609680754861305946134),(1141,3800308532600788828174),(1142,1071985919098314891),(1143,1071985919098216587),(1144,563008783467905054),(1145,9150657044280147460291),(1146,91813382119474),(1147,4169243409676597714961),(1148,463901001410535438),(1149,279253416822431769),(1150,564567761230167837053526679699),(1151,1071960626908471438),(1152,70730425516595134570651674),(1153,98410451886118),(1154,391847256133091353),(1155,128101695561816),(1156,67103352950441142543122578),(1157,105564995961004),(1158,67706967134359789363265632),(1159,1094503915020804274),(1161,47832447205407),(1162,70730609619242102758719567),(1163,8265006088931053535264),(1164,563012083009585200),(1165,8486326528305781694598),(1166,8302034751047320739985),(1167,1121529913046376658),(1169,999917328870744214),(1170,8412728726839155589314),(1171,61579161247777),(1172,136352328163480),(1173,8929224049000266719367),(1174,136355751174322),(1175,4169428061659701846030),(1176,7600923328665788735530),(1177,1121530463070650568),(1178,563012083009781840),(1179,130306155225248),(1181,72241619729702993593491616),(1182,106115020226720),(1183,869294245563072656),(1184,133602945056918),(1185,1013431976446238880),(1187,4722911480553876881456),(1188,4169243409676329164814),(1189,133602945089690),(1190,8966171588593846730898),(1191,927840490828922958),(1192,616564265231226994714391314492),(1193,7084094713191666810943),(1194,15772401839),(1195,216198623187427345),(1196,73450951463264434129584322),(1197,117112015798416),(1198,11677474879),(1199,1053945678844510380),(1200,68916963040788673358667911),(1201,133605831188693),(1202,1121530462063894697),(1203,136905573990569),(1204,12885909568),(1206,15033442400),(1207,1121520017039089872),(1208,133605831098551),(1209,8302034753246612430993),(1210,68725987041342),(1211,963853886832238615),(1212,544971293200973856),(1213,4624946529753612201201024460103825),(1214,549501283254935614),(1215,12885958781),(1216,4624946529753759811187359830524064),(1217,549505681503010878),(1219,6567734480320564944910),(1220,1040449725517127830),(1221,8633639238028652830746),(1222,134156727894199),(1224,436899747430260768),(1225,5050924175569973859225642521346241),(1226,15704522814),(1227,589329584920792352575284904130),(1228,4169401061505165950993),(1229,1117026313418997970),(1230,616567893005273939377871536278),(1231,4464621029227030569039),(1232,1067423488015138896),(1233,1008905284121591904),(1234,38689795628729639025442895),(1235,133605831123122),(1236,30239925461017),(1237,8781582520977380917383),(1238,83017289097266),(1239,3579091732100301332494),(1241,576529478089138238),(1242,134156727763127),(1243,8486466157489234174016),(1244,1056865),(1245,133602676686911),(1246,30239925461014),(1247,68917073748281861346967709),(1248,4746529559774594979481672800354320),(1249,4464575989931483717654),(1250,544755279439118145865691332752),(1251,1053910488633172043),(1252,544983389170819097),(1253,1049400842832846927),(1254,4612194984015730270287),(1255,67707446605564674044444704),(1256,16644907208),(1257,999917878962176135),(1258,4169401060405050335257),(1259,67707446821752299632394318),(1260,67103352950434546278785162),(1261,128651249950750),(1264,136902151077918),(1265,4612194984016132972623),(1266,71939609680746622754275463),(1267,111613048078492),(1268,4612235510914348630042),(1269,15772475614),(1270,1035933474257379361),(1271,1121527164602957993),(1273,941344690761965702),(1274,1121529913046130869),(1275,75263897281612544668811343),(1277,563016479982149663),(1278,9187550532427432255689),(1279,544999334170386520),(1280,62265288096865894993166414),(1282,1013431975707648145),(1283,544997684231807001),(1284,118209782268051),(1285,4464621008333423632416),(1286,963870386016215063),(1287,869298643206905886),(1288,15503966415),(1289,74962366992199753001500882),(1290,9187550532427431927977),(1291,1094504467595583690),(1292,100616723710099),(1293,508942495712141344),(1294,1071983720075436198),(1295,8523395679932774998166),(1296,136355885252797),(1297,8523395679932774531207),(1298,4543811925067938008863564186116127),(1299,579418204780306353283685335054),(1300,103365838348427),(1301,129205234016395),(1302,129208119345182),(1303,106114483224721),(1304,1089993170044461257),(1305,8929264585249633525961),(1306,3948026620171965292558),(1307,6420115526370372075552),(1308,123710024040511),(1309,508960090381475872),(1310,8191327264457543311495),(1311,71939646596776408078729384),(1312,1121523315976560841),(1314,574474002033427431583712329902),(1315,1089974476131958954),(1316,5050894465311299362994449282572486),(1317,100616455241875),(1318,100617461932186),(1319,1121520016703463627),(1320,1121529913046409394),(1321,129205234188461),(1322,1094503914685259949),(1323,7084207325725359611937),(1324,1053968771541745838),(1325,133603280740506),(1326,53199119357155448965939336),(1327,8781650092566125043851),(1328,8302034751047320445073),(1329,869281050014130300),(1330,133605830647955),(1331,1071983720075288745),(1332,1121529913046393045),(1334,1117026312479457463),(1335,8781695141206782566535),(1336,1067478468093370536),(1337,58034047728214693015945304),(1338,8634004018602950508570),(1339,15973671119),(1340,1094503917571096746),(1341,517963990832963606),(1342,508960090113040416),(1344,4243161012903637934105),(1345,47832447107103),(1346,1121523315976691881),(1347,8412584591307564245127),(1348,819746951604134034),(1349,564559297937638673671957897362),(1350,4722875425365827223599),(1351,12214820918),(1352,8781442908838773792903),(1353,376372462070425725435350999102),(1354,1022423230030520473),(1355,58035080944080237218766879),(1356,770149624362426382),(1357,1022384192871030826),(1358,1053939631262097546),(1359,129204563075226),(1360,4612231007314720849945),(1361,11611119755),(1362,122609975910478),(1364,71937727887666722817318942),(1366,4722803379867624931353),(1367,38689795484596856615600145),(1369,7932973744041330139274),(1370,8966144558197707735208),(1371,133605831155925),(1372,68725718106141),(1373,129205234163866),(1374,1094503917571219669),(1375,119311374639250),(1376,8781695141208057569449),(1377,133603280724138),(1378,1917051),(1379,133603280502931),(1380,133603280724122),(1381,927820694115704847),(1382,136905506963637),(1383,1040428282691272873),(1384,6936777446536545427470),(1385,12617859219),(1387,544755278406032920444406988938),(1388,576496489585696785),(1389,8633652755424202055742),(1390,98967590600734),(1391,8264965602168368226400),(1392,68010268631032906560807060),(1393,864795044317896860),(1394,963875885588070463),(1395,532543),(1396,549489738181656602),(1397,39549157744366023161490262293113553030),(1398,927847086018904097),(1399,1116954837042126938),(1400,68916963040788673559994503),(1401,1071983720276607150),(1402,73451025250240728564809863),(1403,968374537145409671),(1404,516143),(1405,65289927079803932852248712),(1406,16711983320),(1407,1049460773398061206),(1408,2914864813214439620625),(1409,616563056637867653262143127709),(1410,98967590600794),(1411,1071983720074961031),(1412,508942495175229454),(1413,1053941830285361290),(1414,1094503917571096749),(1415,136353267327054),(1416,8486511180284925698087),(1417,4501523527323087593514),(1418,44131105699797611298676765),(1419,68010268680585699823026331),(1420,79170139185167),(1421,113259361722383),(1422,4929207435329477451757677033472174),(1423,12617703571),(1424,869298093920878737),(1426,563016481593081918),(1427,4722875425364820361247),(1428,4612167953620597465117),(1429,71939498793112749145948328),(1430,8781523980779362050221),(1432,8781496956432818757802),(1433,16644989123),(1434,8265010643115799937057),(1435,66528238960703),(1436,283149160793765762209760821269329143521322),(1437,864790096045736000),(1438,7084360468456138932288),(1441,614090199095229372318837227688),(1442,11946795162),(1444,136352328212647),(1445,32342344752912631104413710),(1446,8523328107792261324935),(1447,7600707126196861001766),(1448,8966189605742276296870),(1449,8486466149785069477952),(1450,8966189605742343676070),(1451,1482922),(1452,1071953480082866345),(1453,130853629149353),(1454,121510397894802),(1455,9003105604190109843602),(1456,896308694488260742),(1457,96218677321870),(1458,113259362132049),(1459,70729761082542003742949436),(1460,8412539555310954938518),(1461,7084094716490738565145),(1462,1076485117055426698),(1463,8966144546653036970152),(1464,15503966383),(1465,601708380518645410685210747014),(1466,62126769430560),(1467,3579078226248483471389),(1468,123155772309537),(1469,9187505475537350262919),(1470,1121521664494239879),(1471,1058470171071864970),(1472,129207851794603),(1473,508942496181903392),(1474,100067235807295),(1475,465519862336850895076083253388),(1476,136352327745598),(1479,869298093786661009),(1481,963870387493060671),(1482,8744797145060078903469),(1485,1116998272114032792),(1486,1071985919098699951),(1487,105565330817087),(1488,14832705692),(1489,123157516910655),(1490,9187573052624927580329),(1491,576527827814826015),(1492,130857655722153),(1493,1007646),(1494,134705611301043),(1495,4908912643605128467963932409708744),(1496,8781690634857973473459),(1497,6510321694),(1498,564568668182809485254904529056),(1499,71939609680742224103784590),(1500,1117026313418735794),(1501,1071985919098699915),(1502,7896161342680993431751),(1503,4243161012353009967130),(1504,292760367212609550),(1505,576496490122706976),(1506,66528037625944),(1507,1008892638596743264),(1508,614085967227338115000784568352),(1510,589328374592826512667405811880),(1512,114912791191690),(1514,71032620078056829302931594),(1515,130857656164558),(1516,1035941172315086919),(1519,9150657044280012767398),(1520,1013428677307007121),(1521,963853893275631759),(1522,1117019159747502185),(1524,1099011914909589718),(1525,14430101679),(1526,564568668182813981154997411985),(1527,8191291231260732743815),(1528,15101190319),(1529,1071985919098454186),(1530,9150639029324163661929),(1531,71939498851661743459262606),(1533,1116991675178483832),(1535,9150675054829426114656),(1536,69822771817652971488878680),(1538,85772310077578),(1540,9150675030637351862389),(1542,4169428079254035488785),(1543,4612095886679636942874),(1544,134156727894211),(1545,136355751149751),(1546,4612194984014454849553),(1547,995364244709793852),(1549,1094498968627724434),(1550,1035927981732978822),(1551,564568668182813991052883787921),(1552,68917073730263064254103705),(1553,508942496181911584),(1554,68917073752787108832157841),(1555,9187442425142567075926),(1556,15235530927),(1557,4169428075954896773158),(1558,58640023541293815971422342),(1559,616563056637872157411526312093),(1560,941321049181347888),(1561,2914864812664348262431),(1564,1071985917487882413),(1565,8966180598543021482157),(1566,70730425165314363568545854),(1567,1007728),(1568,1491007),(1569,136347495702621),(1571,98967590600816),(1572,9150512885652569923662),(1573,1094503915020804269),(1574,8412539554761400475816),(1575,1094475325906215047),(1579,864790096448290970),(1580,1058470172212699290),(1581,121507981566109),(1582,79171347521552),(1583,1022435325195247754),(1585,85772310036623),(1586,1026919682631073946),(1587,7084112727588498554911),(1588,3948040130970779901981),(1589,1026919682631073948),(1591,2914864813214439620639),(1592,130857454854339),(1593,83572548124705),(1594,1022417732808048793),(1595,1071986469458690221),(1597,73450914385105058192900230),(1598,1103507265045233832),(1600,8707655931444491026493),(1601,15033393248),(1602,1053955570891857998),(1605,105561371533376),(1606,1094498968627806386),(1607,864757655955890240),(1608,6936741417739996151830),(1609,74962366992199753001443526),(1612,1026919682966642856),(1613,85770228736025),(1614,8412584591307631296666),(1615,4169446095851568226321),(1616,1053965471932612704),(1618,136355146326136),(1619,963853891463290969),(1620,133605830926517),(1621,810742502202146832),(1623,968389381894357081),(1625,15704481822),(1627,1035877398157582407),(1628,4169428079254035374094),(1629,8781717661405217792170),(1630,1058446529558601897),(1632,126452226809958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576054 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c0e588bf1261 0xdac15f800d039e 0x40c16982d5022a 0x165437a8597111a) (w 0x1b04198858308ce 0x168425484e701fa 0x26fc36944678082 0x2a62360c4a90ec6)) (q (w 0x57c15e87d71636 0x2912369c115021a 0xdac36984cd06a2 0xcc423385a10fe6) (w 0x10425489bf01fa 0xdac36087fb122a 0x122443b84790fe6 0x119c4cd83e70b42))) (q (q (w 0x165a360c041090e 0x1b042ca898d0166 0x20445c440b388ce 0x1b06080818088cf) (w 0x1312369ca29079a 0x1bd624884c59022 0x25022c8cac50b21 0x1bd42c846ff8852)) (q (w 0x2ce01d8ac50166 0x3f428e83311491 0x28c0478afd0afa 0x12a4243848908a2) (w 0x28e4e6879a811f 0x15aa2c8c7a10f32 0x7428f821d03a6 0xcf40d784350a1a)))) (q (q (q (w 0x2c40c046f58ac6 0x15fc5ad842d03ba 0x68c28f89670a1a 0x44c08c82d50ad6) (w 0x158c42086f50da6 0x1d9c642852e8163 0x10436441198ede 0xb4c16a856a8deb)) (q (w 0x160c2be89670dea 0x2c623c80b107ce 0x87c0aa84e3122d 0x74c0fe823701ee) (w 0x4a428f856b03a2 0x204427386d3035e 0x158c0d188e48da7 0x202436989d68deb))) (q (q (w 0x1bd42b582d503a6 0x108c1c283871082 0x10ec22c844b083a 0xcd42738b710162) (w 0x143a058c479011e 0x1b4e2b1833d035e 0x1bd6080817d0571 0x28a41e687459032)) (q (w 0x31942b18a14879b 0x1b4c1e6811305aa 0x258c566848b0632 0x2cc0478ac50162) (w 0x73c08c40b18076 0x14042f24119857a 0x54c50d4501885e 0x1c943b4870b0cae))))) (q (q (q (q (w 0x12d42c847478ebe 0x40c3a5cb87025a 0x10ec26883350302 0x40456347558082) (w 0x40c36047a58eaa 0x1f0e4ed85f68d83 0x1fcc1b587a50e8d 0x210404784790b2e)) (q (w 0x139c225838708b2 0x138c2c847a58082 0x3dc086809302aa 0x1d1c3a5833508f2) (w 0x10e43f9801706d6 0x1419e85950dd6 0x112c3ed83870f4a 0x2104280843b08b2))) (q (q (w 0x2c426884e7066a 0x11e401d80b3011e 0x275433144e38082 0x11e43f845018f7e) (w 0x644154474b8082 0x1d2c15d47a592ce 0x1fae41087a08f8b 0x138c1f385830f89)) (q (w 0x1d543a344e3958a 0x160c2bf8045133a 0xaf40c080d904a6 0x165c3608ac70576) (w 0x143428f82a88eab 0x178c42084350046 0x1f160768595067a 0x160c2be87a512bd)))) (q (q (q (w 0x1e962ca80ed0f8a 0x127e24f850114e9 0x10ec3a38a730b21 0xdac3aa85950f4a) (w 0xcd4271888d01da 0x2cc04780b109a2 0x138e02084790076 0x235a280c33516cd)) (q (w 0x1d5648482610016 0x1cc43eb8b1b1781 0x73c02585fb038e 0x60424582bf06fe) (w 0x1d541fa84030b06 0x10426887f306d6 0x2c6c4c385368bf7 0x140415385fa8eab))) (q (q (w 0x1d522fdc479158a 0xafc45f88230fae 0x242c0e5859111ae 0x3b44b387470afe) (w 0x1fcc1b583350bf6 0x10423c84d10e0e 0x16440208a728bf7 0x17ec21d84590e8e)) (q (w 0x46c08982c1066a 0x1c1c3f9836b022a 0x138c16a82d30ad6 0x11e401d808f09a2) (w 0x17ee02080b10166 0x55423a882b0a6d 0x1bac3ed81c70fae 0x235c2c8858313a6)))))) (q (q (q (q (q (w 0x6a428685e30a02 0xdac2fd8003067a 0x15ac28f87070fe6 0xb4c08d82d5022a) (w 0x139c27182c10226 0xcd4562847909a2 0x2c401d80b3011e 0x404362411b8082)) (q (w 0x6ec16144758206 0xbfc0eb86170fc2 0x2b1c15e81190d8a 0x1d84277857308ea) (w 0x237c409876f0d86 0x1c943b78acd0e8e 0x46637687690ece 0x4640ddc5950b2d))) (q (q (w 0x46416085008233 0x1d1208cc08f08f2 0x160407542ff8206 0x13be153890909c7) (w 0xaf440c81d70fc2 0xc6417f8ac70576 0x138c15d4501959a 0x288c1f380d10e96)) (q (w 0x6ee0dd850113a6 0x190431f88df0c8d 0x73c0258225038e 0x2c27782be844b) (w 0x71c11283b089c7 0x3427181cf0096 0x1fcc1b58acd0ada 0x89616a82c10082)))) (q (q (q (w 0x2b3411287c10ad9 0x147c285422585aa 0xc19e800713b2 0x44c16a8115044a) (w 0xdfc18c81190376 0x46623c8acd070e 0x15b20ddcaa30019 0x1d2c46b422585fe)) (q (w 0x10d41f385810763 0x165428780eb0046 0x44c11244e3867a 0x2a140dd84e30ada) (w 0xc6408c85e301da 0x1a8a08cc08f159a 0x4e4395879b164e 0x29cc39586a30cba))) (q (q (w 0x10ec19a87f306d6 0x294219ac04108b2 0x46419a84e384ae 0x2c408d89630916) (w 0xec23c80b3011e 0x25741e840b1958a 0xe3c3948ac50b42 0x4665cf84988167)) (q (w 0x1e0c08c84910b51 0x1e343948ac50166 0x272c28640b3871e 0x158c1e6833d035e) (w 0x46c16083ae8237 0x46e3c6878b0a9e 0x1e0c08d85f70de1 0x1e342a780b3011e))))) (q (q (q (q (w 0x1d743c987290f16 0x2c601d84790162 0x23540eb87a70019 0x83c17f856d057a) (w 0x2ce16882fd038a 0x258426688bb0489 0x122424384a9137e 0x2cc19e87a7038a)) (q (w 0x2dc4168820f05fa 0x124c2548161010e 0x274428640b38082 0xb441e6833d035e) (w 0x124c1e8411b8ac6 0x75e168859707d2 0x75a19ac3e907a1 0x2b1405988150236))) (q (q (w 0x11a20ebc03b0162 0x274c21c840901a2 0x11e456287f0871f 0x205419e838f07ce) (w 0x564156438f8082 0x94c0c581e905fa 0xe3c15e82bb03ca 0x46c2ca800305a2)) (q (w 0x2c401d80b3102a 0x22ec312438f83ae 0x792248c2fd038a 0x124408682bd1176) (w 0x16541c780ed1136 0x46c16881d70006 0x2c401d80b3102a 0x133410f8c308167)))) (q (q (q (w 0x12a40b089bf05fa 0x21b208dc2d10f0e 0x14942978239039e 0x6bc369812909a2) (w 0x4a61688563079a 0x1bc40a88b850931 0x46c40a87830252 0x1e4c3c5878d0a9e)) (q (w 0xec24980b30eba 0x2ce02080b1158a 0x74408684bb16f9 0x2dc415183cd1136) (w 0x273c3b7411b85a2 0x1e6c3e984d48253 0xe3e4dc84b683af 0x57409481d716ca))) (q (q (w 0x1141298b87025a 0xaf456382bb039e 0xa9416882ff044a 0x2df2022c62b15f2) (w 0x4ec094815d145e 0x1d7c3b1869d0cae 0x73c0eb4129854a 0xb44086815d057a)) (q (w 0x7a430882bc821b 0x1e6408682fd16fa 0x2be416884790f2a 0x5745b284b6821b) (w 0xaf20ebc479025a 0xbf424f80f7153a 0x4a408689b903ae 0xb4423c80450006))))))) (q (q (q (q (q (q (w 0x46c022c62b054a 0x27dc3c6410d811e 0x2cc047810d0eba 0x2c601d84790162) (w 0x304c059cc4107a1 0x2c4562849309c2 0x92c4d68afe821b 0x17342c685870b72)) (q (w 0x252a08dc70b05ba 0x1b1423a856703ba 0x46c51e82470bca 0x1dbc3928c8512fe) (w 0x1604364411b89c2 0x274c4b083e701d6 0x2bf427083cd0666 0xd444a840eb8082))) (q (q (w 0x3ac1608115185e 0x2bf407e848908f2 0x204456d84a908a2 0x2bf407e811b14b2) (w 0x2c408684a908a2 0x3ae23c803b158a 0x4564bf84070e71 0x252c08dc1dd02f9)) (q (w 0x17942cb85670226 0x4a62708a3d048e 0x3f4094811501d5 0x434254845115fa) (w 0xf32075c03b0162 0x179417e8567150e 0x2bf407582d102c2 0xec56684a908a2)))) (q (q (q (w 0x3ae05884e1021a 0x14541ff85d70969 0x1dbc64287690eca 0x4543af87610e76) (w 0x160449941298082 0x4544ca41d78a72 0x15d216ec811044b 0x20441648c3d0da2)) (q (w 0x122c1ba8129022a 0x169c07584e112c6 0x15cc56280b1021a 0x4542f0412988f2) (w 0xafa164c0411022 0x2bdc2cb81130236 0x91c52c811b84ae 0xc1d8437589c2))) (q (q (w 0x46c1ba8429109a 0x95c123897107ce 0x138401d8ac50252 0x2a1c10641298162) (w 0x83616883cd0546 0x122c18c8129008a 0x258c01d8acd01d6 0x11608680b109c2)) (q (w 0xb040e88351162d 0x16341d789650b72 0x122422880fd1196 0x258c56284790952) (w 0x1e4c3c685e90f16 0x11405884e10f0e 0x46a075c03b021a 0x3ac3c18119048e))))) (q (q (q (q (w 0x1e1c562803b041a 0x114566878d0eba 0x3ae05884e1021a 0x1ca442f85f70f05) (w 0x4663c9854f0eba 0x196c25489d50f05 0x46415286a10bca 0x1e3407585670de2)) (q (w 0x434022875d0f16 0x2552022c4790162 0x21b2058c0450952 0x3ae176821f0582) (w 0x4361c2837910b9 0x1ce43d086f30d65 0x2a942df8c3f0233 0xb44436411b88ce))) (q (q (w 0x94c12d811b1516 0x10244da85890a72 0x122c4008403081a 0x2c440a88c3021a) (w 0xec23c81df0abe 0x26fc58e411b808a 0x156c26c8af30942 0x144c2e441298952)) (q (w 0x1da43b2822f044e 0x1d8439d86c30ede 0x201c332420d8926 0x9ec47c80c30fae) (w 0x1c64356819d00d6 0x4f4354422f8f6e 0x99c4a3863d06eb 0x202c09684cd076e)))) (q (q (q (w 0x124c106822f044e 0x1c74035878e841b 0x8343b686b10f92 0x2f940ce860c841b) (w 0x1ce43de871f0fa2 0x832117c5bf187e 0x26fc24384a908f2 0x2106c0fd068a)) (q (w 0x9f41b180fb013a 0xf9c060846f08e6 0x5e421784370c2a 0x207c27a831f0652) (w 0x1cdc3828513033a 0x1c9439087330e5e 0x15cc23c820d0d7a 0x26fc2548527020e))) (q (q (w 0x1fcc1b5822f0082 0x11408d81290926 0x30b2000c0410076 0x20741228af11566) (w 0x133449f81c5055a 0x58448e82fd1456 0x26fc07e800105a2 0x121c254811b008a)) (q (w 0x240a000c03b0912 0x1bdc496819d05c6 0x4a400087a30e26 0x601d811b008a) (w 0x166451e86c10ea1 0x24b445389bf01fa 0x121c000825713d6 0x6022803b0952)))))) (q (q (q (q (q (w 0x27620184090a71 0xafc169853f1771 0x1bcc34a40fb8576 0x41e38587190e22) (w 0x4a6020887b05c1 0x16fc61f81190edd 0x46c00084790252 0x1acc4ea866a8233)) (q (w 0x16fc61f81298f42 0x21ec19a4179954a 0x8be09f8320841b 0xbf4429823f1476) (w 0x1acc4ea866b02b2 0x16fc61f876f0f42 0xb440008479041a 0x46608d803b0232))) (q (q (w 0x83618c831b0915 0x11a40d2828b0ad5 0x39462f88db1282 0x396116854703c6) (w 0x3ec29f81131011 0x229c1c2837901ca 0x205401d809d0916 0x39612b80451186)) (q (w 0x3ee201840d1369 0x21344a0801f1671 0x8b42a38429039e 0x178c4468c5b06d6) (w 0xe141bf803b01ca 0x26d42458379070e 0x11446180fb0b46 0x243c072c04104ae)))) (q (q (q (w 0x46c000811904ae 0x1fcc1e84001808a 0x31ba08cc0b1022a 0x1c7c3598227033a) (w 0x30fc3b787390f7a 0x1fcc1b581190b7e 0x4058803b011e 0x2eb415c41198082)) (q (w 0xdbc0fa81e90a92 0xbf46178993048a 0xb440b082a31456 0x12a402280b10232) (w 0xec0478489090e 0x466000845115fa 0x44c4a5832b02f9 0x4642cc8a3d0b2e))) (q (q (w 0x12a42288afd01fa 0x46600080450076 0x46e3db819d0e31 0x91629c857d1265) (w 0x89c12282030a91 0x54e0a98a3a8407 0x54c33584590405 0x1ef43d0871f033a)) (q (w 0x16fc61f876f0e72 0xe1400084790592 0x4343f9836b06f2 0x2054461809d0916) (w 0x54e02080450232 0x1edc38c80f90d59 0x5f40ec8b7a81f3 0x75c1fa859d0572))))) (q (q (q (q (w 0xb4451585391266 0x80e500875e83af 0x1f4a170ca930f35 0x26942e9821f0aee) (w 0xfa4168820305c2 0x26e44b642038082 0x30fc094876e85c3 0x10ec17082030b7e)) (q (w 0x2554152862b03ae 0x401d847902a6 0x83402288c3102a 0x103449941298232) (w 0x83440a848b0896 0x3b40bc84c482a7 0x423c8153021a 0x4a408c80451186))) (q (q (w 0x1674151856a83af 0x5e4101843b1266 0x4342a1822d06d6 0xb840a9838506f2) (w 0x178c62081d7054a 0x401d84790252 0x11408c88c3102a 0xda42a441298082)) (q (w 0x236c122859901ae 0x2024089894a82a7 0x17940a984e30a7e 0xde41c288150076) (w 0x4a407d848b021a 0x11400081191186 0x150c11687068227 0xe141bc81130bc6)))) (q (q (q (w 0x46400080fb0916 0x2d3a000c129008a 0x1bc43c4819d14c2 0x26fc07e80b1163a) (w 0x1e1c022803b0952 0x44e000870f173e 0x1e0c3ae84790bb5 0x1e22089c1130002)) (q (w 0x27ac48e86f10446 0x12a44df80fd0162 0x43c380450076 0xa8414d8b048233) (w 0x2754444865b1106 0x1d744aa86f10f1a 0x2a5459a8a3a8253 0x1e342508a2505a2))) (q (q (w 0x230c3c181290bc6 0x1a846208119102a 0x11401d84790226 0x4387875d0f0e) (w 0x67410f88a08233 0x247437882fd1596 0x3f405881610f12 0x1e1c2548451011e)) (q (w 0x1a84387811905a2 0x23e000803b0226 0x23c3c189d50f19 0x44c15286a10cb6) (w 0x43ae84790232 0x20e419586ca811f 0x26fc07e8599147a 0x2642058c7870952)))))))) (q (q (q (q (q (q (q (w 0x11e407282990dba 0x122c086875d0f06 0x23c07d803b0162 0x542072c001008a) (w 0x43437880e50bd6 0x3ec05887830916 0x1140008793011e 0x20c2000c0410076)) (q (w 0x1044c1403b827e 0x23e4128818808b 0x155c33681490c4d 0x39607582f08163) (w 0x3ae33185c50cb5 0x1e6c31c8c9f0d45 0x202207dc7830f32 0x2027ca5b009e))) (q (q (w 0x2745d740018742 0x28ca086c0010a72 0x5f2089c0fd137e 0x4661438af701aa) (w 0x203a094c0410971 0x10425941498082 0x5e6020841882a7 0x105a0ebc0410835)) (q (w 0x10423b42038082 0x88e0208392841b 0xe5a122c0410729 0x1044cc43298082) (w 0xd160208b24866b 0xdaa1b1c04107f9 0x10451343698082 0xdfe02089b286d7)))) (q (q (q (w 0x8021c9c0410a59 0x10423542018082 0x3fe02080fe872b 0x5421cbc04112f9) (w 0x10451a41518082 0xebe02089ae8743 0x222a043c041010d 0x2d5c5b440418082)) (q (w 0xf362f18b5b0763 0xfa614b828d0019 0x21621afc01d06bd 0x8321fec5e30a32) (w 0x8641b4440781ee 0x10361838c108813 0xd3e506834f0d29 0x128a20bc0c702f1))) (q (q (w 0x7c0dc44199636 0xd8424e87788837 0x311c2f486e2885f 0x11a6151829d08cf) (w 0x11ae0ef89e70af5 0x11c2237c01d1255 0x11142cf44738582 0x9bc15444438886)) (q (w 0xf540b68846888b 0x299c65e84de82db 0xa1c49481c1038a 0x313223bc1ad0ac6) (w 0x6ac57b8215052e 0x124603582448917 0x164a24ec3b7096d 0x2c06d449f84aa))))) (q (q (q (q (w 0x12b450f44a18006 0x12d643d83d08967 0x21a25cc5e907a1 0xb7c1cb44c58526) (w 0xe5e03587ba85bf 0xf421cec3770739 0x2be447b44d58b82 0x1774095804089c7)) (q (w 0x149c34b81d7071a 0x32e43994041864e 0x194c21f86e48257 0x13be23e85d905e6) (w 0x1cba27ac1ab1005 0x1ca2095c5630256 0x9bc4c687351502 0x223440184e11022))) (q (q (w 0x140634b82f30ca6 0x140437d83bf1089 0x1cbc4468af90e5a 0x1a5c1798653018a) (w 0x8dc606862e8a03 0x2cf442282150e66 0xa3414b86fb1676 0x1cb428084410e6e)) (q (w 0x20444468af90d2e 0x85639782f30ca6 0x12b444c807b11fd 0xafa280c43307c6) (w 0x2cec12a8501015a 0x6ac0bd828d167a 0x2044446819f0e46 0xa3459e8a188a03)))) (q (q (q (w 0x67c39181ab02f6 0x26a285c811111a 0x5bc1a081f7068e 0x6c25484ad10da) (w 0x2b421a843307c6 0x140411b850b0202 0x6b41468b3b167a 0x6ac0bd82f3033e)) (q (w 0x6e4088723111a 0x1cc4269853b0e65 0xc7c05682b703be 0x12a439a89d90866) (w 0x9bc135872b0c1e 0x6c39b82af12a6 0x6b4397819f0876 0x6ac0bd82f304aa))) (q (q (w 0x5be4088723111a 0xbcc00d88d5055d 0x134e4468811033e 0x1cac16a83430ce9) (w 0xabc59e8451056e 0x1ce426988d51676 0xbcc3298255033e 0x1c8c44681ab02f6)) (q (w 0x1caa1a1c16f1022 0x24a400d845116ee 0x51433a872902de 0x5ec1a182f30202) (w 0x223440881ab0e46 0x176464785ae8037 0x5bc0d6872f0687 0x6c59d828d0e6e)))))) (q (q (q (q (q (w 0x6e408888d033e 0x7e45ca880909b9 0x77c42e83cd0a96 0x1cb41ad83610e62) (w 0x6ac2e5416f8bc6 0x2a8c16a8899030e 0x1e437d44d383a6 0x292c143817d049a)) (q (w 0x2932280c1dd0bc6 0x67c1058b3b094e 0x134c1e685010356 0x204444687230e5a) (w 0x35400d420b8bc6 0x6ac39181dd02fa 0x2cec5ab888d1022 0x129e408888d033e))) (q (q (w 0x18bc22383350e65 0x208c1f4806d0e6e 0x7406986bf0ca6 0x223439683cd043a) (w 0x20442538a090bc6 0x1c45a5862e866b 0x1cc412686fb00c6 0x77c0ee817d0232)) (q (w 0x1cb42538a09066a 0x178c408888d0e46 0x118208cc4ad0e4a 0x1c406b862f02de) (w 0x28241fe821d0d7e 0x1c942f188110d2e 0x223408c81d3095a 0xfa603685fe866b)))) (q (q (q (w 0x5bc00d84610c5e 0x178c408888d0d2e 0xcd408c84ad0e4a 0xa140f3818688c3) (w 0xcd40d5846101aa 0x204444687230232 0x301415f40d58bc6 0x178c0e984d303ce)) (q (w 0x61e1f389b48233 0x13ba19ac2831021 0xcd41058675029a 0x1ca406a84af0e4e) (w 0x1dc0bf420b8e56 0x93437d83358b96 0x178c1438a4b0a02 0x129e140881088c3))) (q (q (w 0xa3444289070e6d 0x7401286fb042a 0x204423085e30bb2 0x134e3968723111a) (w 0x221439b8b6b0e5d 0x1bec0e682970752 0x1afc2e3826b0022 0xbcc329843f09a6)) (q (w 0x1c9c2f184a70232 0x2044230872901aa 0x18243968723111a 0x1ca406a84af0416) (w 0x35639585e3111a 0x2d4a08cc2550a69 0x1cd2105c31f110a 0x3dc394860f177e))))) (q (q (q (q (w 0xea606a84a90e4e 0x740128c010429 0xea435f81ab050e 0x1cdc398844106c2) (w 0x9bc46a81df03ba 0x9345ab826b051a 0x28e4408888d0bb2 0x35439484a90e4e)) (q (w 0x36a1d4c2f30ca6 0x9fc0f3446186be 0x101a253c5e307fa 0x7c439a82bd07d6) (w 0x1afc0d582171282 0x178c2ee846102de 0x1ca425487271472 0x129c59e82f301aa))) (q (q (w 0x223440883a91676 0x19d46078738880f 0xafc16a816f01ee 0x101c12a88990232) (w 0x22341d48b3b167a 0x3543948a391022 0x314220817882df 0xa5c329820b0e6e)) (q (w 0x28e434b82f3039a 0x5bc06a84a90e4e 0x179406ac811111a 0xb0426b873282df) (w 0xd7442a87390cea 0xc40887230e5a 0x1ce2105c88d03ba 0x82c08186750bda)))) (q (q (q (w 0x40c4138b3a8417 0x11fc1c943a989ca 0x19d439c87290727 0x11861f58040880f) (w 0x1c9a253c5630a1d 0x84c0b7446188c2 0x169c5cd4213911a 0xb5424f44d385e6)) (q (w 0x1cd4614858a893f 0x2b439482e907d6 0x2cec24f8675057e 0x1ce42698737051a) (w 0x6c0bd87270426 0x1c8c14381ab033e 0x6e06a8811111a 0x204412b88750e69))) (q (q (w 0x17920cfc6750d2e 0x4ae06a888d0256 0xfac0208b7f0e61 0x4ac31740418e4a) (w 0x18c03c80710e4a 0x5fc13f888d042a 0x2dc440882550e46 0x4ae44680d50036)) (q (w 0x1ce2109c3430e6d 0x1cdc2898b370b1e 0x3545b8872f0e66 0x6c12b8735111a) (w 0xbec22a42e99022 0x1ccc00382370c5e 0xba442282970916 0x5fc57c86970df6))))))) (q (q (q (q (q (q (w 0x93413f82550e46 0x223440880d50036 0xba609587270e5a 0x114439581490e65) (w 0x84c21d82f30ca6 0x130c038843b0c5e 0x1cbc095872705d2 0x6c12a817f16e2)) (q (w 0x354408888d0e46 0x1ca420084608037 0x204439684770e5e 0x1c94005800301aa) (w 0xbcc00d888d00ee 0x13742ef412b8e6a 0x1cb409584770e62 0x2044446801b05e6))) (q (q (w 0x1cc459487288257 0x2b8c0fc867503c2 0x1c8c15f885506ba 0x1dc39280030d2e) (w 0xa5c39c828d1676 0x22340ee894b0256 0x6c024872d1022 0x2ca438087248257)) (q (w 0x23fc39982b700a2 0x86410f80d50d2e 0x9fc39c83a90cea 0x4ac5b18811043a) (w 0x526446801b03ba 0x1ca40a48b570019 0x7740958b630e5a 0x1c9a0a4c88d0036)))) (q (q (q (w 0xd742008739033e 0x354396894b057e 0x2044443800b0006 0x6c0ee812b16c6) (w 0x67e394888d0aca 0x9fc20082150e4d 0x2c00180d504ae 0x774408812b110e)) (q (w 0x35644685650036 0xae439c82c109ad 0x67c081867501aa 0x7740a487330e52) (w 0x2cea06ac88d0036 0x200c5ab827f03ce 0x2d8c06a87310abe 0x223400d81dd0256))) (q (q (w 0x12435f401b9022 0x6c1408119057e 0x2f8c10a40499022 0x6c14182f30826) (w 0x22340b785631022 0x82c0248b6281ab 0x35c35f872903ba 0x2a406a87270093)) (q (w 0xb4408801b12e2 0x157c3988af9108a 0x12206ac88d02de 0x204400d82831412) (w 0x157c3988af9108a 0x1ca2024c88d02de 0x12439384a10082 0xb439780d50e6a))))) (q (q (q (q (w 0x6c0b785650ac6 0x88a00dc88d05e6 0x16340c34041878a 0x35607f872a8093) (w 0x12ac5bf8a2908d5 0x4ae17f8c7a81ff 0x5262f181b113c9 0x5be0f881f70135)) (q (w 0xdba0c3c3610419 0x1c575419f86f2 0x4240f241e1801a 0x4260f48a5f06e2) (w 0x80a020c0410c5d 0x19c111420b818a 0x84e4db8896841b 0x6a10ac4db0e7d))) (q (q (w 0x4541e8427f95ce 0xa0e3f983688503 0xade2a1837701b9 0x1ef2174c1391785) (w 0xdfc3b742f39982 0x12ac51c8b0f0eba 0x265c1a3850685f7 0xcfc010880285ff)) (q (w 0xada19fc505068e 0x178c5d443439342 0xea651c83d086bb 0xfae3ae85bf0edd) (w 0x3f426744018956 0x16404d803501e6 0x32a40d1800c806b 0x3fc026860111fe)))) (q (q (q (w 0x178c26c8a790d26 0x2eda07fc1df0956 0x11562f18bdf0c06 0x12ac3b485e90edd) (w 0x15344388c8488c3 0x8ae2f1822a88d7 0xea620084610751 0x454200c27f07a1)) (q (w 0x11de57c828088c3 0x1622217c42f0445 0x20f2132c27104ca 0x3102138c5e303aa) (w 0x1e0202fc3d100be 0x1a7a245c3d10b7e 0x19ec1508659025e 0xa3c14486c6893f))) (q (q (w 0x1e02250c12d145e 0x1a7c3b8877f13f6 0x1286250829d0e1a 0x90417e82d1093d) (w 0x4b451784a10d8e 0x9fc08a848a893f 0xdfa245c49f0ee2 0xa943b887810926)) (q (w 0x1c9c29586ef15f2 0x122c31a869f027a 0x19ec098869e893f 0x127e2458635093e) (w 0x127c32c81370d3d 0x4a2245c48b0c6a 0x127e2d782f10ad2 0x1e0205fc40f017d)))))) (q (q (q (q (q (w 0x122c178440f8a9e 0xb3c11a886c8943 0x158c61384d383a6 0xb3c36344d78e7e) (w 0x156c4f744e5859a 0x11142dc44ef89b2 0x1e042de852e888b 0x134412982b9039e)) (q (w 0x2b3426c8779081e 0x14062de83d0881f 0x45457285058f02 0x13643bc840f059a) (w 0x14143bc440f959a 0x135c285c1150a0b 0x77c1388bf28a2b 0x135c572851509b2))) (q (q (w 0x9c6207856316e2 0x2a1436381f91875 0x142a26bc4d913d6 0x11c4393450b859e) (w 0x142c36382a3022a 0x9c45c986ef09ae 0x9c6207848b0582 0xb7c3bc85bd0f01)) (q (w 0x2e9428244d789de 0x2b9439384d706d2 0x12e226bc2a3022a 0x1e045c984ef8b7a) (w 0x16cc51f450b8ef2 0x142c26c855b04ee 0xea43b9450b89ae 0x1e0448c8c15079e)))) (q (q (q (w 0x7d431a88710ef2 0x74c1cf821f046e 0x158c5b881d11132 0x9c426b86c70a16) (w 0x9c63ba873f081e 0x141438682e50d3d 0x15bc29484e2873f 0xe7a1e7c22907a2)) (q (w 0xe7e138877f0bde 0x3164028822b06dd 0xa843638b0d03b2 0x2ee412589a90cb2) (w 0x32a4646422b89b2 0x3b45e4440f84a6 0x1e0411586d90ee6 0x13644f5840f0916))) (q (q (w 0x8ac50587268457 0x1dfc386848b0d3e 0x8ae377839f04e2 0x7d60fc81f50d69) (w 0x1b1c0d18509159d 0x8ac0ef887103ea 0xe7c26c855b081e 0x9c62f1848e8457)) (q (w 0x1c9c57281150941 0x1e0462084ee873f 0x62c138848f8ef2 0x1c9c119839e84e3) (w 0x74c24580e4873f 0x134c3938ae5022a 0x178c20782710d8e 0x106c10b42718e7e))))) (q (q (q (q (w 0xe7c31a441b8432 0x178c39f84d3046e 0x454572837e873f 0xae416687710f02) (w 0x1b1a250c1df04a6 0x178c2508b5b073e 0x8ac13884e103be 0x12861bf8770873f)) (q (w 0x77c1cf8b590835 0x8ac2f1827109c2 0x9c61b187708457 0x1e042f48b9307a1) (w 0x255428243918722 0x1df41158ae5022a 0x157c072439f8722 0x45413840e583be))) (q (q (w 0x172a138c39f15ca 0x17a43c041af835e 0x123c1158954873f 0x1a4426e422b8722) (w 0x134c0ef84e517e6 0x214226bc73f0abe 0x279c03b88590766 0x1d6c0d78481105e)) (q (w 0x2b4c4aa869f174e 0x134c0ef8bf31576 0x1374620873f0abe 0x157c26985bb17e6) (w 0x135c0ef839f0e7e 0x9c41c8848f0456 0x183c1298b5e835f 0x9c62e285308457)))) (q (q (q (w 0xe4615c81df09c1 0x2caa0d7c1af0ef5 0x32621cfc2d505a6 0x124a1d9c2fd038a) (w 0x23344de448188a2 0x135e26c8692891f 0x21a272c6d50f19 0x29ec3c644ef8926)) (q (w 0x142631d87288a0b 0x142e1ec84ab0995 0x1caa28ac29b18d5 0x18c47c45198ce2) (w 0x14a62f18bcc8a3f 0x8d40e982cf1661 0x110420b452b8bc6 0x14b6032892e882f))) (q (q (w 0x2ba297c0c903ad 0xc44578453185ca 0x8640de88028a6b 0x318a0dec1df0abe) (w 0x177456840ab8156 0x136026839c8a6f 0x89c2ea84730a6d 0x11ce25580ec873b)) (q (w 0x14de3d086770edd 0xb041198ae705dd 0x15362af8b9c8a93 0x155e2f188af056d) (w 0x1aa43cb813b0cc1 0x1a8c09c85188ad3 0x15b641185198cba 0x19822bac25f07a1))))))))) (q (q (q (q (q (q (q (q (w 0x1aa43bb8797072a 0xb841e845778f12 0x160612f84608af7 0x1f2c32386e90edd) (w 0x28140af845a8b1f 0x7b40f2445b81fa 0x14143bd4593812a 0x1f2c11387388a0b)) (q (w 0x167e5d986a28b33 0x16865b286190f35 0x1aca2d4c93106d1 0x1a7435186970f86) (w 0x12b406d45bb8d5a 0x1f7c31e45c181da 0x171608a872f0d52 0x178c0f188ed0735))) (q (q (w 0x171e09c880a8737 0x21ec076815117fd 0x14ac12b82930c56 0x2b7c5d3875e8b93) (w 0x172435187a1095a 0xb843158af902a2 0x77c30945c98a56 0x302446487b88ba7)) (q (w 0xa4414789a317f6 0x1724126825710f6 0x17c40a845c98526 0x176e1bf87828baf) (w 0x111c0db88290f55 0x1e5432f85f102a2 0x139c0c984e90f5e 0xae2148c2910526)))) (q (q (q (w 0x14ac29487e105ea 0x6da17ac28f0512 0xa244d18bfb0bae 0x2c4c3ce41b7851e) (w 0x1e842de876b0f2e 0x5245e388aa8a53 0x1e842b9888109be 0x5440ec87990a52)) (q (w 0x73c1478289193a 0xbd40db82cf0572 0x52614985c90522 0x5243ce8a9b1771) (w 0x73c3d087eb0b7a 0x76414481510f32 0xbd40db82cf0572 0x21ec14985c90522))) (q (q (w 0x21ec0a841498526 0x18ac14981490f3e 0x5262e4829105ea 0x5462f18a770001) (w 0x12dc3b783c10f95 0x307a144c5d1036f 0x79c602429195fa 0x17fa17ac563109e)) (q (w 0x19c1b4862d0ac6 0x262294c06300d6 0x23543f0452b82be 0x14c41e845bd837e) (w 0x17462ae8c768b93 0x176404382fb0291 0x3104149827f1882 0x175e1e882fb84fe))))) (q (q (q (q (w 0x177e18083030769 0x21ea262c1490989 0x13ba262c4c50526 0x131614984c50752) (w 0x13be01380251281 0x2c7a00fc01f189d 0xda22f0c11903d6 0x15ac43045eb88e2)) (q (w 0x95c4a581eb0b7a 0x101a2dec26b037e 0x25c2203c11505da 0x17b60be8181060a) (w 0x25c22f8c809163e 0x46405485e116da 0x16f452d45e18016 0x21322dec257050e))) (q (q (w 0x16f4532802d0a06 0x95c00285e1050e 0x202411382ea8bc3 0xf2429f87690e4a) (w 0xb4281836909c2 0x1794262811505f6 0x306a175c257050e 0x178460985b5086e)) (q (w 0x179412b858709de 0x1d741de876e8a07 0x21340818561077b 0x17942f0850302f6) (w 0xf9c18282870b7a 0x140e12b82eb12e2 0x6ac2b284750779 0xbac4b883e70a06)))) (q (q (q (w 0x179412b82870b7a 0x1dbc1c9875c85d7 0x3dc16081150cf2 0x64412b82d518ae) (w 0x51420343bd898a 0x15842708c130532 0xb0417d83bd0aba 0x95c16a8c5701ee)) (q (w 0x306a1dec4c50322 0xef42f080db18ea 0x95c2f2826b05d6 0x131408182da88eb) (w 0x140e2f2826b077a 0x19342b281390bd5 0x1afc30d86050d8a 0xbec23a80d30a06))) (q (q (w 0x17942f084c5022a 0x18ba23ac2c105d6 0x16ac17786970fba 0x76c1e988470fae) (w 0x36e08a80db0856 0x13b406d80d31835 0x159c4b88587134e 0xcac0ee84e106d2)) (q (w 0x17b40258053001e 0xbec23a894b039e 0xbac16085e1098a 0x1c92025c2570bca) (w 0xda4069c769151a 0xbec02585630ac2 0x179416084c5022a 0x45417d80d28097)))))) (q (q (q (q (q (w 0x15844a640d3898a 0xda4069855d01b7 0x34e2f0825705f6 0xa5c09c89790ed9) (w 0x21144a7869d0cae 0x9ac06981ff0aca 0xef402580cf01ae 0x179426282fb0582)) (q (w 0xb4646404b85d6 0x17c406b85e504ae 0xb6175804b009e 0x95c0c58b6d1919) (w 0x1c52069c809009e 0xbbe49482af16da 0xef64af83c9129d 0x35c2f0825701b5))) (q (q (w 0x1a742e3865681b7 0x295406d87690e4a 0x34c177828d077a 0x33c06b802d06d2) (w 0x12c02788090be2 0xbec12b85e505d6 0x175a016c4c5022a 0x3241df404b822a)) (q (w 0x36e035839c81a7 0xbb2175c04f0be1 0x29c21cec7290a12 0x4c431743bd89d6) (w 0x2c605886750d2e 0x4521dfc8e70f05 0x112419b43d38292 0x10ae2ad8b54866f)))) (q (q (q (w 0x452224c15117d1 0xb8c402446988d2 0x3561e980d488eb 0x27621e9c5631581) (w 0x1448d44eb89b6 0x7d60fa85d28a07 0x14e22b3c4ab0b81 0xb9c102453989b6)) (q (w 0x171e17382088b83 0x5aa147c28f16dd 0xb9413d416b8626 0x276189809c85cb) (w 0xbfa173c2e70fb9 0x65c0f042ff98e2 0x174e2548bb483c3 0x2d21cac13b0729))) (q (q (w 0x17bc4a340b58952 0x43626d810c8bc3 0x127a00dc01b07a1 0x64c01a449f8be6) (w 0x15a62b48576806b 0x8622bbc5f307a1 0x124a2f5c1df0abe 0xc5429a446988d2)) (q (w 0x5ae18d816a862b 0x27218dc2e311d5 0x179c440409d861e 0x6e08a801a861f) (w 0x3e2086c4a90219 0x55c01a40f995f2 0x55e2fa88d2806b 0x14d6150829b000d))))) (q (q (q (q (w 0x1cc22d6c5d50b59 0x58426445d59916 0x21ec0a480868bcf 0x17c665983d08293) (w 0xa3a02fc05f0291 0x97c5628bd71896 0x178c262838d00be 0x1dc202fc493010e)) (q (w 0x21e2178245196e 0x1ab435486a5103d 0x320a4c69f0d62 0xa3e2f18bd517ae) (w 0x1a2202fc29300bd 0x32e2149c68d0bd2 0x1445e8442f80d2 0x17ce51d8322898b))) (q (q (w 0x17d60a386f90cb9 0xbe22fbcaa10d61 0x19b4256814708fa 0xbe635084a90d46) (w 0x11f613f805f1881 0x129a2fdc8ef0379 0x17ec5bf44a7835a 0x180662486ce8bf7)) (q (w 0x372301c39b16fd 0x182c10c46098ab2 0x183e1cd86928c1b 0x12b406e855903de) (w 0x1c7a308c5e3062e 0x26f454746138b7e 0x17dc35946158f5a 0x17de32586a10d46)))) (q (q (q (w 0x178c34988ed0579 0x186662084b48c2f 0x178c42c8c1d10d9 0x29a430c462583ba) (w 0x18663088ac50952 0x17c13f8ac50969 0x184453484a90c32 0x18660ac84ba8c23)) (q (w 0x208c0a382d101cd 0x22ac3f2463b825a 0x6cc0d181bb0cb3 0x21ec40c84270a1e) (w 0x12b42f18b331336 0x18ec44d86110952 0x223c047467184ae 0x23e0d183d30392))) (q (q (w 0x31c420685b10869 0x68e2f183050602 0x178c0d984d30551 0x68c44d8a8501be) (w 0x103612d825701b2 0x16cc51f84d30889 0x103421184270b0a 0x19c454280df0346)) (q (w 0x95c44d85e301b2 0xe40b841a384b6 0x6ec20883e902e3 0x141c1528819085a) (w 0x27f425480ed18e2 0x2a1406f84590bc6 0x68c2c285b31136 0xfa40508170881b))))))) (q (q (q (q (q (q (w 0x10a440c84d30376 0x116406f840d060a 0x18442f18a8513fa 0x12a40d180ed1136) (w 0xff42698b488143 0x12a407685e3001e 0x23cc40c417181be 0x68c44d85e302e2)) (q (w 0x68c076808f0142 0x2b3a047c4a90bc6 0x3ea050c3d30392 0x28406f81f507d2) (w 0x226c2f180ed03ba 0x23c36684ad0ebe 0x1972050c25b0952 0x1c445d180a111f6))) (q (q (w 0x92c254808f0d46 0x30c13a408f84ae 0x28635187110cba 0x143c0cc80c311b9) (w 0x16404a40fb8bc6 0x31a4316867302e3 0xdac38b83b70786 0x82410f81cf09ae)) (q (w 0x14a4387870b040e 0x95c25680fb0e16 0x3ee2f1850f0332 0x19241db81710c45) (w 0xd846348223075e 0x87c0e784d70cc6 0x195c03582070412 0x2c1c00180fb0cb6)))) (q (q (q (w 0x6a406f80a10032 0xcf428781991136 0x26ec07683690bc6 0x92c12b808f0da6) (w 0xf4200cc4ad0952 0x640198cb310f2 0x12a404786d31376 0x2d1407b81868033)) (q (w 0x278c3c64033958a 0xce28880330f26 0xcc3c5878515d1 0xce5628b4501ee) (w 0x23e3ae89e90edd 0x141c5a280f70066 0x162c1f385e3084e 0x135a019cac5095a))) (q (q (w 0x2862f188ed03b2 0x1e0c3af81870f31 0x28401980fb958a 0x70c1188b4501ee) (w 0xf9c21385070a1e 0x12b42f180190b16 0x208a00cc89b0952 0xa8c28c40338546)) (q (w 0x1ac18d40338066 0x1a8c3af87970e22 0x5c655285d68143 0xa3c0c3c1d50835) (w 0xdf42a141a38bc6 0x180a0d4c5e30712 0x2dd407c41d5895a 0x12a417081710342))))) (q (q (q (q (w 0x12a41518033095a 0x178c0c58bf3039e 0xda425480ed0032 0xa3a019cc4103aa) (w 0xcc30784ad03b2 0x49432c4033895a 0x284304863b0352 0x73c0ec82b5017a)) (q (w 0x1a4c15880ed06d2 0x266c1fa839b0c06 0x178c62080331772 0x643088151095a) (w 0x1f82019c4a905c2 0x1a4c2d181d9052e 0x178c5eb839b131a 0xce0198611095a))) (q (q (w 0xb842e681b70f41 0x3e614b8c128143 0x162a092c6ff12e1 0x23a0d0c2850852) (w 0xda42dd80fb1866 0x5ec40481ab039e 0x9fc56281bb05aa 0x23e118819900be)) (q (w 0x4140c181e71145 0xf9c07b8231011e 0x25c42de84ed060a 0x4940d0898d04ae) (w 0x12b42f1824701f2 0x6601980190952 0x23e05082890fd5 0x674050c0c305c9)))) (q (q (q (w 0x3ee562857a81f3 0x12a400c80331882 0x14005807a8033 0x1ee4e387928067) (w 0x4963b787cb0a6e 0x1a5438786d10e3d 0xb8428041a19882 0x16aa0d4c7a10f32)) (q (w 0x17c15741b781da 0x192c50386ac83ab 0x77635186a90d62 0x1892123cb750f35) (w 0x9d60828183001e 0x5ce05e8173024d 0xc1c2f184d30555 0xa2612b80190ad6))) (q (q (w 0x12a414480ed0559 0x83462e428984ae 0x8361b084b70b3e 0x8343c989190f19) (w 0xea106c11502aa 0x83435589c10f0a 0xee08a821f04b6 0x1dbc235856f0ed1)) (q (w 0x13846508b650076 0x15ac11b8115043e 0x24cc22c81728077 0x1441b78311062e) (w 0xec26c8c3904ea 0x2cb4269823703e6 0xc1c25484ad0bc6 0x15fc12b825b0ad6)))))) (q (q (q (q (q (w 0xa2415e81510032 0x151c1be836e8077 0xa20b9c1fb0086 0x1f401e84250846) (w 0x60418888831266 0x12b4028836f13ce 0xf625480ed057a 0x5c430a82e10c51)) (q (w 0x36400e80951636 0xf7c1a584350182 0x112c2dc893306ae 0xf41168c390a8e) (w 0x6d415482e102e6 0xc1c25685e309b2 0x160c125856b09ce 0xa2415e825704b6))) (q (q (w 0xec1b484a901da 0xf600c857f08fa 0x11ec2dc88350f19 0x4a425b843b0f0a) (w 0xb8403dc22300f6 0x1da40ab863280fb 0x2d9403e876f08d6 0x1f658d85ab1942)) (q (w 0xf2c1e383ff0d9d 0x11ac3b4847b0936 0x1cec3ae87610ede 0x1f2a04ac5730d3a) (w 0x1ac03d83c11316 0x16ec44182f880f7 0x2b142d3809500f6 0x12b4254807d05c2)))) (q (q (q (w 0x4b4517882280f7 0x12b4254807d00f6 0x1e0c2c8875e80f7 0x12a4256807b00fb) (w 0x3b41b4803d09c2 0xaf407b82890076 0x11f42b584d10952 0x3ea01dc0190afe)) (q (w 0xec0ec84a908fa 0x89201dc0190ad6 0xec167803d88fa 0xaa203dc0190ad6) (w 0x13640d1809581da 0xb3c16a8ae300f6 0x12a425682570076 0x10d201dc0190ad6))) (q (q (w 0x16241a085a50b6a 0x30141fa8311062e 0x60c028818106de 0x136415c82d5115a) (w 0x2d1425685e303b2 0x1ee00c856b0076 0x23a07dc4a90129 0xb041fa85890b1a)) (q (w 0x74c0f382b90302 0x2b1425685e301f6 0x12a4455811500f6 0x15ac01d8b450306) (w 0x74c04a408f8032 0x12a404782d50572 0x23e00c856b0076 0x2562da841d0b11))))) (q (q (q (q (w 0xfbc28e888307ad 0x146c2c485b9020a 0x2d1427381510952 0x178c18384d309c2) (w 0x7bc256886506e6 0x25416782b903da 0x143458f8a8881f7 0x12720abc5e3086a)) (q (w 0xc74360838b1156 0x16cc0ab8331067a 0x25407d857d0b36 0xdcc0f781ed05c2) (w 0xb3c07688650572 0x12b42f1808f09a6 0x2d1427383070952 0x13840a8856b0076))) (q (q (w 0xae2047c01900f6 0x17fa04ac2cf0766 0x208c0aa80ed00e2 0x178c09680950dfa) (w 0x102c2d24095968a 0x25404784b481f7 0xec56284e70952 0x23e00c807b0ad6)) (q (w 0x1e643af80a30f05 0x1e84256801909a2 0x23e03d808f0952 0x22ac2f989010f05) (w 0xb2c46f8768812b 0x35404a87670ede 0x22ac0a682f506d2 0x23c02f85950d82)))) (q (q (q (w 0x2d1407b84a9095a 0x1ec270856b0076 0x6da01dc47d0032 0x1ee09688830976) (w 0x2a42047c2e90cb9 0x21a204ac23b0bc6 0x6fc01d823b0bc6 0x1fbc57d40a38076)) (q (w 0x2ce2df80b282a3 0x308a0abc6a10d66 0x1ab4119869704fe 0x12a40aa86970c4e) (w 0x1cac633873882e3 0x1e842df8ba682e7 0x4a20dac7830ebe 0x160c0688021195e))) (q (q (w 0x45418382b90256 0x6f42a4812b83be 0x1254174868d0cd6 0x1b443e586470466) (w 0x5540da803b0032 0x12a408a827f0146 0x4ac33e41b7895a 0x6f455782c1058e)) (q (w 0x18dc11982e90cb6 0x6840db87930f1a 0xec2568173036a 0x55400c827f022a) (w 0x4ae05181710952 0x1e420b8c1c51979 0x5c409541a1940e 0x28c01d84ad0b42)))))))) (q (q (q (q (q (q (w 0x18043b740a38952 0x1b443c6412b8eba 0x5cc2cc82270f36 0x1c7c174866a836b) (w 0x23e0478710836f 0x79e17486d10cb5 0x79c387847b020d 0x5cc0da81b7011e)) (q (w 0x12b413f811502ae 0x3b413f83690952 0x62047c4a90146 0x28e01d818b0e0e) (w 0xcac0f180510a8d 0x16242d283170ab2 0x62c2f1842918be 0x6404780a30076))) (q (q (w 0x95c047803b0ff2 0x734286408f811e 0x41e53e878c8147 0xea047c08f0079) (w 0x1f20dac08f0542 0xa8c047407d89a2 0x57424641b78076 0x18ec32c82d101ce)) (q (w 0x6d4256807d036e 0x64170808f00be 0x17c059407d8952 0x2ce25482e1011e) (w 0x1e3432d82a30341 0xa8c3e840e78f12 0x1f2c33587bd140e 0x23c0da80e70166)))) (q (q (q (w 0x6403e84d90076 0x1e0c1bf87a08033 0x17c62082e10032 0xf4200cc4a9011e) (w 0x1e842df887b1746 0x176a01dc4a90f06 0xec254805f04fe 0xee254887b0f42)) (q (w 0x6423e829d0501 0x1e0c01d87a10b7e 0x1f64dc803b8952 0xb943de819d0c55) (w 0x161c15c84d903be 0xf445628253059a 0x19aa047c6b30186 0x11f438f808f0536))) (q (q (w 0x9bc03e80190952 0x27543e4408f8032 0x1db462186690d62 0x111c36781068167) (w 0xdfc32d40e78276 0x2ce059802b01ce 0x2cc32b813b0255 0x16fc24c86ac8167)) (q (w 0xac059869d0d42 0xec03e808f053a 0x6414d8019095a 0xfd413580ee8057) (w 0x9bc00c82530b12 0x184c463407d8032 0x2bd4047c2f3033a 0x2eac03582090332))))) (q (q (q (q (w 0x73c0ef81890506 0xaec15c81011066 0x178c55282d310ca 0x1f4015827f0032) (w 0x100400c8253158a 0x1622015c02b022a 0x1ac095407d84de 0x6ac1b485f70412)) (q (w 0x12b41d88597039e 0xec0ca8191031a 0x17c145856d04fe 0x66414683050952) (w 0x93c214826b050e 0x9ac07780190056 0xac00c824f07ea 0x64015824f00fa))) (q (q (w 0xae19a821c8033 0x152a01dc0630635 0x1c9203ec543077a 0x1f2059c7330782) (w 0x9da073c4d913de 0x3be03e859d13ea 0x41e3b484a30f6d 0x1b9409483bb0589)) (q (w 0x8dc11d8adc8257 0x20342af8b5a82bb 0x68665981ff031b 0x4540dac0af07a1) (w 0x6860d082a1036f 0x6de0968b21036d 0x1acc3558ab911bd 0x19b456e818d0d5a)))) (q (q (q (w 0x7fc16682d1059e 0x2eac0da418d8582 0x6340f3c115036b 0x30bc1ee845a831b) (w 0x32cc0c681b683f7 0x154447a8694836f 0xae4302824b049a 0x2aec515815d0202)) (q (w 0x7fc0db880d04ba 0x6de0c6869b015e 0x6340db8b210289 0xb3c56e418d825a) (w 0x8f415082fd059a 0x67c45686b8841b 0x5bc07984cf1572 0x29c15f40f38582))) (q (q (w 0x3d441b80cd1092 0x99c045845d0172 0x1403a86ad01e6 0x1a9c28b8aa90bfe) (w 0x2b7435981d30d36 0x1ab460b86aa80eb 0x1a9c2f1855f184a 0x19b435980750d36)) (q (w 0x4b40c6820d029a 0x23c203ac26b0582 0x1a8435582c708fe 0x45405785f08117) (w 0x1d434d825d041a 0x63203ac12d031a 0x22c35940a78342 0x2d5a045c20d0d2e)))))) (q (q (q (q (w 0x5740ff808b101a 0x4b40c6866d00ea 0x66a03ac1b7014e 0xbc52e408b8b1a) (w 0xf644bd40a780e2 0x2be50285d3124a 0x1acc35685e90369 0x3ce2328be08173)) (q (w 0x4c34d8b150c3d 0x18ca0b7c009001e 0x8520c6c63d0946 0x3d20cdc73f0952) (w 0x2ac15c41a184da 0x4c434340ab857a 0x175400d41b58c7e 0x6de2b985748037))) (q (q (w 0x8363c4899f0f21 0x178c031806b0811 0x89602f8280843b 0x18da116ccb90d51) (w 0x28a119c729027a 0x11b40eb40a3834e 0x11b4297423d872e 0x15fc30b424f8652)) (q (w 0x17c230425b8572 0xbec12f822484bb 0x192a140c38d04eb 0x2022141c6b10882) (w 0x2dca0f6c1f703da 0x10ca0fbc0050032 0xa2600c83ef089a 0xcc41a484eb1439)))) (q (q (q (w 0xa3e2ad84d90032 0x2d42155c43d0405 0x67446c42b18ab6 0xaee40c8a9e856b) (w 0xb162af80190bc9 0x2b22165c01904bd 0xb3456142e9859a 0xbd60e08286859b)) (q (w 0x1ccc39783c50831 0x4f411642f98c5e 0x2af41a4831c845b 0xcae2b08a6e8637) (w 0x12a19ac05f0ad9 0x12ac06a404b871a 0xe342eb40d580be 0x35401685748683))) (w 0x4541c682fb06d2 0x1e427a434980be 0x17c35f834906af 0x693))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495595214),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,16309280983),(13,15705047104),(15,133602944868487),(21,589322027769149009063056818322),(22,133605562441806),(24,65289410570967669760229511),(25,113259563843727),(26,557135888979170513673707004049),(27,7822338328240803946633),(29,644071375254183978),(30,1917120),(31,1094498417932353582),(32,58033752512745622305505294),(34,67078330261566),(36,133602944655443),(37,13893107834),(38,14027415695),(39,133603280740491),(43,58337054090517623562469515),(47,1581239),(55,67103352950441143818174599),(58,96216998486046),(61,8265145753853265944609),(62,8781708649256550039720),(63,117659959230615),(67,8634112172063478898702),(69,9039467613148895076444),(71,1035927978108117031),(74,1004398935513636999),(75,435805674616520401644369838214),(78,8486502194534135013582),(79,544757697290793403921059741836),(80,30239120154649),(81,1071983718196240553),(83,435807790716356108556700885127),(85,103365502795919),(87,564568668182809477555370041489),(88,105563586428961),(89,927847082864812096),(90,68917073721255861844885649),(92,30),(95,995394484165582994),(105,3800425643785434095647),(106,1004416528638541871),(109,440743832623868508477413654559),(110,8781713157805590560972),(111,1026919683100868776),(114,71031550027260371216613408),(115,75264598460616408401789108),(117,128653062004760),(118,123160269013145),(119,75264598460616408066244776),(121,9187491972433707212945),(124,463901001343295513),(125,136355885293748),(126,8412728729037172129949),(127,73450914551760239202132143),(131,8486430077008122347534),(132,589330189051579697921382555819),(134,69521536658088626178605256),(137,4908915121298927841069898204201117),(138,1572993),(140,100616723685523),(141,1035927977369919527),(143,66498779112442267255906444),(146,1053965471932448782),(148,576514084523606048),(149,8275540068722560238990303989088288),(161,85772108693537),(162,105563586494497),(163,85772108308513),(164,9150621006135801724958),(165,123155772473377),(166,123158188490785),(168,4624921765511848427887129443590280),(169,576514084792107088),(170,123158188392481),(171,12214861854),(174,810745251450986526),(181,9187573049875746185429),(182,616563056637867657661196656834),(183,107212853870625),(184,129204898619561),(185,1008911873942732831),(188,48384350666774),(189,873790146729820294),(190,873792345753075846),(191,873796743799586950),(192,124804368777350),(193,10470252679),(194,1121529363693240532),(195,589330491578065396123341004968),(196,873797843311214726),(198,69520835334965726346870798),(203,107214464712872),(205,123709555236950),(207,121509860958346),(208,7969808679346279465096),(209,4766935776681429146382102515015848),(212,128657893621822),(215,14362787926),(217,71939609680754869359984774),(218,8633778867209890963487),(219,8590876734),(220,1035927981128999046),(221,1026919682362548363),(222,129204361699470),(224,1026921332368310440),(227,515041091202301341315915432076),(232,8966144543903720997018),(234,1116993324982796440),(235,47834259308566),(237,936862535504150670),(238,1117019166458707998),(240,71939498793112199188775054),(242,1053937981860438154),(243,1572894),(246,133602945114253),(250,129207784300717),(251,8966153565948462940307),(253,616563056637872149712663191697),(256,1071890799463292943),(257,48384350765078),(261,396364601467592729),(262,74961886827341555228663887),(263,12215124031),(265,69521130762151807494389782),(266,122060287795286),(270,67404108463084893775323151),(273,43985767317518),(274,12281921598),(277,9003105604190109925557),(278,569486573435768328660149477390),(279,648585972816289823),(280,1026919682631073959),(281,864770299332403231),(286,304560755936689072120994717718),(289,1035911484024561697),(290,43985767284750),(291,1008859097451585568),(292,69520872399639042279432326),(295,304560755936689072121531588622),(296,103366240977043),(301,74055672627484381597368490),(302,1499258),(303,1982587),(304,67103352950441142543343768),(306,133604757184693),(307,8412728724089973784721),(312,486447589735653418),(314,16241844302),(315,9187577560622870315190),(319,1572927),(320,16242041015),(321,1116976276444995614),(324,1094492921246458006),(327,8966176092743297212554),(328,616562149832799962598647005329),(329,10470039580),(341,544988887064920086),(344,1094503917571063974),(346,3800308532600788738073),(347,8781713157805590585550),(349,73450914385097911165862022),(353,123617277192009961460531234),(354,133606435119279),(356,12886392954),(357,14967038075),(358,133603616268458),(366,15705047222),(367,67077793128495),(368,1835137),(370,30239120154646),(371,216198623455862801),(372,133603616268442),(373,1094478075826200710),(375,5030639292805109033385670141477002),(377,15436046438),(378,8412539550912639975574),(380,569514684835183370340961615919),(381,639039),(383,71939646596776410226499790),(388,9150620958850762547230),(391,563016481593196636),(394,999917328266371207),(397,73450914551760238665105602),(400,9664684048),(401,128656686153840),(402,106114818744474),(404,43435675926542),(405,1044962121035997319),(406,8191327264458147504329),(410,123157584478241),(411,1013429227600052344),(415,581901642305997168734612545711),(416,13892583546),(417,4827795385799582164689906924585040),(418,68727597850686),(420,8670902060381467918400),(423,117659959230487),(426,1094503917571113162),(427,1058459724167897223),(430,129207582974121),(431,8781474434036232544391),(433,70376462442558),(434,15973834947),(436,11677450286),(439,113263389532298),(440,128656552321162),(442,1035883993750577169),(445,1071985919098724522),(447,70377133531198),(455,53332488618016),(456,1035952721482891439),(457,601692661014597147454121156634),(458,38689205305893832251138073),(461,129207784693899),(462,7084252356221122101308),(463,71939498833645145792250013),(464,481935193277063182),(468,15101321294),(469,8670969628123868012742),(470,136355079921832),(473,8412584595705812050080),(479,128657893843040),(484,15772401871),(486,68916999790145688038621334),(487,316946806159425017480409767953),(488,8590934078),(497,8818512056613516525702),(501,13825433678),(502,564568668182777957857818312857),(504,999917329071677587),(507,117661972979858),(508,133055135768722),(509,133055269986450),(515,601696894099779801672717697050),(519,133605831131317),(522,8523350641186648252554),(523,544983388365709337),(525,71939572589096243238879400),(528,14564352151),(533,1094503917638443174),(535,4169428079254035619857),(545,123314123386405014953541657),(548,1099011914909606109),(554,614088083290564102879995879590),(559,73450914556265487358607560),(563,98967590600833),(564,1409153),(567,1089993170043920519),(568,4722875425365692899360),(569,122609439457433),(570,463901001410535466),(571,12885901359),(574,63),(576,123709622509697),(578,106114483200139),(581,14362001441),(583,846770192125255702),(584,360331405596942367),(585,2031745),(587,436896997308817433),(588,549501283456376894),(591,36574175444400737622671392),(592,963840697390776382),(593,463918595744325646),(594,396364600662286361),(595,1040455772025577647),(601,1040450275608486038),(604,68727664943166),(605,869290946961080477),(609,999917878961627271),(610,114912791191707),(617,1071963376895516845),(618,133056611483710),(619,73450914551757489147560074),(621,122060287959235),(622,16242229475),(623,16242262243),(624,15705358563),(625,508932599234945041),(626,563011531575648285),(631,133604018937991),(633,3948067152569081397327),(636,124801482539046),(639,119305602539624),(640,70377133662270),(641,1035928531287326867),(642,963833549692796950),(644,105563585986593),(645,1013430876330262673),(650,8412584586908913598617),(655,644071375254192175),(657,128108541313192),(658,136355079848104),(661,68009751991577410062631048),(662,4169428061659701960721),(663,391858252256043039),(664,516151),(665,4464630029828476837910),(666,1026926829456531591),(668,69521425955105635693084872),(669,544997684231815238),(678,129207784521903),(680,1058442130840756359),(681,15772426447),(683,8670987650768848928940),(684,15906472108),(691,8228180197664971964550),(692,69521499733040091156496446),(693,124806650757288),(694,123158188458017),(698,16241393726),(699,67078329999422),(700,1008923972597653593),(704,1982656),(711,927820696397627423),(713,4746598883509989897574609851596936),(714,1094501717473943687),(715,8965991421516927180934),(720,123159127916625),(722,136355885252788),(724,7600923345163966201898),(725,123155504037921),(726,67628086231128),(731,4543737650481146651058823999266847),(734,133602944958614),(736,216198623455862798),(737,133051108515864),(738,8486367044206531674159),(739,211692274780987406),(740,8590934071),(741,932341341542989959),(743,1117015867252736089),(744,1062978719843999917),(745,68917073721255315042222240),(746,128655746359360),(747,8590934094),(751,1071978770997993614),(752,544997684231667760),(755,8302034753247350628509),(757,129204428857486),(758,8965941872572694085766),(762,1008892088638775327),(763,1117015863091003422),(764,508960088569274399),(765,8781708649256818434217),(766,58336574317521527745773648),(767,1071952930192629902),(770,80273610948638),(771,1035908187906162790),(772,8781708649256818671788),(773,1071985919098495146),(774,8781708649254738018446),(780,869290946961055897),(781,80273610948720),(782,1026942225639629000),(783,702641815480746012),(784,136347294523422),(801,563016481593024537),(806,684627416971264024),(819,810742502202245148),(823,1053922586415644778),(833,7895909108658951888924),(839,864776898683871263),(841,8670987650768647307402),(844,127001982623774),(855,9187568534729971564688),(858,129205234172079),(859,35737349390367),(861,3800470679781707800623),(863,864771402066083904),(864,124805107114118),(866,927821796849270862),(867,963869287847886934),(869,80273610948698),(870,1008886590141939808),(871,563003285842886688),(876,15503990991),(877,124806315212970),(879,1099011914909532372),(880,9187573052623585460403),(881,98967590600828),(890,58639839028808285502390406),(893,8781677098768578953358),(900,1071953480082710663),(932,1013432525933666450),(937,878307482668359705),(982,576527827814703135),(984,864786796167815192),(988,810742502202212376),(1001,8264925050529462878257),(1002,8781474434036165386382),(1003,105562780344367),(1004,1040450275608510671),(1005,1026942225639678146),(1006,2287612463763440263185),(1008,1026919682631098536),(1009,9150621011627119288416),(1011,8670969627573977489550),(1012,8191286726563405881489),(1013,128657893728352),(1014,1094503917638443206),(1015,8412692696941886718105),(1019,1035907085978312785),(1020,100617260703894),(1022,3800421135787424604191),(1023,74962182506742967994745030),(1025,129204361674894),(1028,133603280740522),(1035,134705946468527),(1036,1094481374092542086),(1037,1040449725382910154),(1042,1071953480082833547),(1044,1044962122311065775),(1046,1004399485672153223),(1047,963850593868234838),(1049,1597563),(1052,86322065752154),(1053,80273610948732),(1055,95667175825457),(1056,136905506832565),(1057,14899863727),(1059,8412728724089973891266),(1061,819735405792378934),(1062,8966153548354129412230),(1063,1040432131183337622),(1064,1062978719642673291),(1065,106114416058492),(1067,563016481593065532),(1070,129758144315567),(1073,16309330098),(1074,12617924747),(1077,122060220686486),(1080,1094504467595583658),(1081,15973753039),(1086,10201604120),(1087,4722803382067185049629),(1089,106114483200145),(1096,123158187950113),(1097,576496489652813855),(1098,106113609998385),(1100,103365838479507),(1102,8634098644228005576842),(1103,1089989321216409735),(1106,684613671666475032),(1108,74962366992199753001402566),(1109,15033663581),(1110,1071985917487980717),(1111,15906513068),(1112,123159598211216),(1113,1026921331898392726),(1114,3800421126440300699673),(1115,8523395675534191083655),(1116,562985691710226461),(1118,576527280542244889),(1122,74055672641001775267397786),(1123,1035927975893524519),(1126,12617859123),(1127,12616884267),(1128,7969930299079226892424),(1130,1482906),(1136,71939277558301695017074823),(1137,98410451886102),(1140,71939609680754861305946134),(1142,1071985919098314891),(1148,463901001410535438),(1150,564567761230167837053526679699),(1151,1071960626908471438),(1154,391847256133091353),(1157,105564995961004),(1158,67706967134359789363265632),(1161,47832447205407),(1164,563012083009585200),(1167,1121529913046376658),(1169,999917328870744214),(1170,8412728726839155589314),(1171,61579161247777),(1172,136352328163480),(1177,1121530463070650568),(1178,563012083009781840),(1179,130306155225248),(1181,72241619729702993593491616),(1182,106115020226720),(1184,133602945056918),(1185,1013431976446238880),(1188,4169243409676329164814),(1189,133602945089690),(1194,15772401839),(1195,216198623187427345),(1196,73450951463264434129584322),(1197,117112015798416),(1201,133605831188693),(1203,136905573990569),(1204,12885909568),(1207,1121520017039089872),(1208,133605831098551),(1209,8302034753246612430993),(1210,68725987041342),(1211,963853886832238615),(1212,544971293200973856),(1216,4624946529753759811187359830524064),(1220,1040449725517127830),(1222,134156727894199),(1226,15704522814),(1229,1117026313418997970),(1233,1008905284121591904),(1235,133605831123122),(1237,8781582520977380917383),(1242,134156727763127),(1243,8486466157489234174016),(1246,30239925461014),(1249,4464575989931483717654),(1250,544755279439118145865691332752),(1252,544983389170819097),(1254,4612194984015730270287),(1261,128651249950750),(1264,136902151077918),(1269,15772475614),(1270,1035933474257379361),(1271,1121527164602957993),(1273,941344690761965702),(1279,544999334170386520),(1285,4464621008333423632416),(1287,869298643206905886),(1288,15503966415),(1289,74962366992199753001500882),(1291,1094504467595583690),(1293,508942495712141344),(1296,136355885252797),(1297,8523395679932774531207),(1301,129205234016395),(1302,129208119345182),(1303,106114483224721),(1304,1089993170044461257),(1307,6420115526370372075552),(1309,508960090381475872),(1311,71939646596776408078729384),(1312,1121523315976560841),(1315,1089974476131958954),(1319,1121520016703463627),(1321,129205234188461),(1322,1094503914685259949),(1323,7084207325725359611937),(1325,133603280740506),(1329,869281050014130300),(1334,1117026312479457463),(1339,15973671119),(1340,1094503917571096746),(1341,517963990832963606),(1344,4243161012903637934105),(1345,47832447107103),(1355,58035080944080237218766879),(1358,1053939631262097546),(1359,129204563075226),(1361,11611119755),(1366,4722803379867624931353),(1370,8966144558197707735208),(1371,133605831155925),(1375,119311374639250),(1378,1917051),(1387,544755278406032920444406988938),(1388,576496489585696785),(1390,98967590600734),(1392,68010268631032906560807060),(1398,927847086018904097),(1399,1116954837042126938),(1405,65289927079803932852248712),(1406,16711983320),(1408,2914864813214439620625),(1409,616563056637867653262143127709),(1410,98967590600794),(1412,508942495175229454),(1413,1053941830285361290),(1414,1094503917571096749),(1416,8486511180284925698087),(1420,79170139185167),(1421,113259361722383),(1424,869298093920878737),(1433,16644989123),(1441,614090199095229372318837227688),(1442,11946795162),(1446,8523328107792261324935),(1451,1482922),(1453,130853629149353),(1454,121510397894802),(1456,896308694488260742),(1464,15503966383),(1466,62126769430560),(1468,123155772309537),(1471,1058470171071864970),(1472,129207851794603),(1473,508942496181903392),(1479,869298093786661009),(1488,14832705692),(1491,576527827814826015),(1493,1007646),(1496,8781690634857973473459),(1500,1117026313418735794),(1501,1071985919098699915),(1502,7896161342680993431751),(1506,66528037625944),(1507,1008892638596743264),(1512,114912791191690),(1515,130857656164558),(1516,1035941172315086919),(1519,9150657044280012767398),(1520,1013428677307007121),(1525,14430101679),(1526,564568668182813981154997411985),(1527,8191291231260732743815),(1528,15101190319),(1530,9150639029324163661929),(1531,71939498851661743459262606),(1542,4169428079254035488785),(1545,136355751149751),(1549,1094498968627724434),(1552,68917073730263064254103705),(1553,508942496181911584),(1554,68917073752787108832157841),(1557,4169428075954896773158),(1559,616563056637872157411526312093),(1564,1071985917487882413),(1567,1007728),(1579,864790096448290970),(1589,1026919682631073948),(1592,130857454854339),(1593,83572548124705),(1598,1103507265045233832),(1600,8707655931444491026493),(1601,15033393248),(1605,105561371533376),(1608,6936741417739996151830),(1609,74962366992199753001443526),(1612,1026919682966642856),(1613,85770228736025),(1615,4169446095851568226321),(1618,136355146326136),(1619,963853891463290969),(1621,810742502202146832),(1629,8781717661405217792170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576054 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2402f85d50095 0x72c12682ae8097 0x17c0148287005e 0xabe54e8592849b) (w 0x1a821a4c05f02a9 0x188418442338466 0xe3401682748613 0xbec562822484eb)) (q (w 0x2c2c0ea4225871a 0x17c19d80a31252 0x12ac07685e30006 0xa1c0e681c08147) (w 0x75602f892909d2 0x12c02f8115146d 0xbec1a48003000a 0x12ac1128357071a))) (q (q (w 0x4440e3422584ea 0x252c40481050216 0xc02f81db0a82 0x71e2778073000a) (w 0x71c1db8129048d 0x306c19a85cf09c2 0x95c25580ed1252 0x12c02f8115005a)) (q (w 0xda41128003000a 0x1ac2094c38d05f6 0x1f343c886691502 0x4a414041c78efe) (w 0xcac0e683ac8253 0x14143e342478252 0x173c158825f05be 0x91c45b84ab0146)))) (q (q (q (w 0xcec5a6824d0182 0xbec1b481290362 0xc002804b071a 0xbd2051c22500e6) (w 0x12ac0848bef0632 0x1f542a885cb07b2 0x15942ff81ab0436 0x15444ca410980e6)) (q (w 0xe3417d80a30356 0x28e112805f022a 0x95c14041298532 0x7645628476848f) (w 0x2d1408282d50572 0x91c001800500be 0xda414b828d000e 0x28e051838d05f6))) (q (q (w 0x139c276898d0b01 0xbc2051c05f0146 0x86c084821f066a 0x4a405185650356) (w 0xe3417d822500e6 0x14025805f022a 0x74470404b8006 0x12c06b889e8147)) (q (w 0x4a625683c88213 0xbc4176821f1901 0x12c256802c844b 0x16f2025c38d0212) (w 0x306c084c0ad0152 0x782123c25712e2 0x1fe4056826511fe 0x46415f88090a06))))) (q (q (q (q (w 0xdb41d381810a82 0x136443185e30096 0xe340168019048e 0xae208cc257158a) (w 0x1fe463581df115a 0x294080826f0a06 0x136412b88630bc6 0x19aa126c019048e)) (q (w 0x30fa13ac65b0b7e 0xda42b680d508e2 0x296c54f80cb0582 0xbec4da824d0b7a) (w 0x2b14255805f022a 0xe34016811904ae 0xf3442640d58212 0xfdc18b85588213))) (q (q (w 0x159c0b8856b04ca 0x21440f181f90212 0x136406a818110ca 0x644318ac5048e) (w 0x12c1c6802d04ae 0x1dc12440d584be 0x4cc30f40778006 0x16fc25c41098d7e)) (q (w 0x4ce1bf867c8233 0x1512124c3450d15 0x3084264424d9976 0xcb429c42818996) (w 0xb5c16c8010857f 0xc6603185ea85eb 0x2fdc30682cd09b9 0xcae0ef855f0bd6)))) (q (q (q (w 0x872057c15f015d 0x11f448c83a1043e 0x93430586b4843b 0x1c6a126c1df0abe) (w 0xf4413f805f0a62 0xcb42f487ce865b 0xeca196c7c704be 0x744014335853a)) (q (w 0x59c14043498046 0x7c436d43578956 0xdae0b383ec86c3 0x6b410b83610571) (w 0xd6c02043618ac6 0x7140e08c39046e 0x85c40180630e5a 0x1c8c2b1802b0e4a))) (q (q (w 0x77c39981ad04aa 0x23b435f402b80be 0x2a7c1b080a506be 0x17c0ef802b109e) (w 0x6c02f86e70ac6 0x22944ff401b80be 0x1062a986568057 0x19a433285ef0bad)) (q (w 0x1060208ac508a2 0x17bc052c27507a1 0x1ec20e0c4510cd2 0x70625481c112aa) (w 0x67417182291601 0x25cc328803f0c46 0x40e0805f12aa 0x1954492844f0952)))))) (q (q (q (q (q (w 0x1984020838d0cbe 0x19a4015832c807f 0x1144330843b007e 0xae25489eb0cca) (w 0x1ec4171805f0ca1 0xfe2548b710c9e 0x198c33585ef0a01 0xac01f86690cca)) (q (w 0x17bc27f402b88a2 0x198422886690a26 0x9fa015c6650056 0xfe298865100be) (w 0x1982020c5c307a1 0xfc05241c191f2 0x27ac33040a5822a 0x24642b886630a26))) (q (q (w 0x19c4a442178bde 0x198432b864f033a 0x12a44f5855312aa 0x29402f8651007e) (w 0xfc1e742558cca 0x199433186690bde 0x195c2b081c085c7 0x19411482e3078a)) (q (w 0x954332805f0ca2 0x70605284a90bca 0x2fc432b8c9f0cb5 0xfc33281c106d2) (w 0x85a0e0c2550cc6 0x19ac1968857112a 0x2f8423c83b70002 0x12a40b484c9099a)))) (q (q (q (w 0x85e05286650056 0x85c31181c10c95 0xfc02041c18cd2 0x106332866b0bd2) (w 0x1584327852d0cc1 0x1042f2800117d6 0x12a40b486230c96 0x1994052805f0ca2)) (q (w 0xa7451787b8842f 0xa8c0b680010d5e 0x197c10b84cd1286 0x29401584a90caa) (w 0x1b640b542178382 0x2e9c32b416b908e 0x9d4325804102d6 0x19ac2f48217098e))) (q (q (w 0x12a432a865f0382 0xae01f86650056 0x1ee201fc2b10659 0x1061518883053a) (w 0x5ae18383030a99 0x1a843c684e30c6d 0x191409f879e8383 0x233c4de42178d62)) (q (w 0x67454142558b82 0x171c0e78c908563 0x31c38c42e3833a 0x1a4083435f8cca) (w 0xae2034c38d0c82 0x1c641af810791c6 0xd8608a805f0bb2 0x1c7c33580c7020d))))) (q (q (q (q (w 0x119c16783610bd2 0x176424984650546 0x17c24081af16ae 0x11a21b0c1cf022a) (w 0x5b400086af145e 0x13344a184c915fa 0x17c0d7819b0952 0x119a1b9c493022a)) (q (w 0x17a4320437d859e 0x17a438c43898c8e 0xe2e08a805f0e3e 0xdcc2ec89050cd5) (w 0x45424982a50716 0x17a41af8278872f 0xa9415c824b072e 0xa741518467059e))) (q (q (w 0xd8424983730716 0x73c08a805f0bb2 0xf9c272427985c2 0x12a435682b904c2) (w 0x73c466891284c3 0x1ab413081af06c3 0x73c08a805f0bd2 0x30c032825484c3)) (q (w 0x1f2c359866b0452 0x9561c4838b04c2 0x11440d783610715 0x1ab2130c11500be) (w 0x9521b0c6b30bd2 0xaa12ac36104c2 0xdce1a782618186 0x59c14982f704a9)))) (q (q (q (w 0x454170816902c2 0x31f212ac49304f2 0x17a4335427989da 0xe5e2ec87dc8527) (w 0x822173c2e70711 0x17a43db43a18bb2 0xb3c23443ad8f7a 0x9541d043af822a)) (q (w 0xec62c5832c8743 0x17c1af80c70525 0xd82149c38b022a 0x1e5a1afc38900ca) (w 0x8a419143b388ea 0xe2412a86d9072e 0x6741d6836102c2 0xb840b4835f0742))) (q (q (w 0xbf20b4c38b022a 0x45449e82a306fa 0x5a60b483238926 0xb9c08a823f08d1) (w 0xd840b4821f04aa 0x63c0c9846682d3 0x1364305418f832a 0x65626c85228327)) (q (w 0x43400083510309 0x13242668553013a 0x276254845113d6 0xa4c1d78335020d) (w 0xe2c0c7809d035e 0x5a408a805f0bb2 0x41e4f58168813b 0x17641b082b50759))))))) (q (q (q (q (q (q (w 0x41e1c5810710fa 0x11a4489824b14a5 0x12a40d7816905ee 0x41c1b0838b00be) (w 0x276249809d022a 0x124a083c9590659 0xb8408a809d054a 0x4361308976813b)) (q (w 0xcb20b4cbb90659 0xbdc247418f934e 0xe2c1b08167021a 0x43617081150646) (w 0xda4086823508d1 0x43608a85d9013a 0xda408681d308d1 0xf4404ec5d9013a))) (q (q (w 0x27406a8340821b 0x95612f810c822b 0x2743c8847d06fd 0x1f442df879084c3) (w 0x98613087d08527 0x30920fbc1f70659 0x12a42298be10002 0x142215ac4a9042a)) (q (w 0x1122170c68f06fe 0xedc26784790116 0x9c426881cf043a 0x22e2df854f139a) (w 0xdfa10ec4130569 0xb8405c42b5813a 0x1ca2170c09d04fe 0xb9e13f8739056a)))) (q (q (q (w 0xe7217bcac50219 0x315a191c09d04fe 0xc8a19ac25711aa 0xb9c13f82c7056a) (w 0x4ce04e827f0266 0x93c03580e506d1 0x1e4c38f8bd907a2 0xb8413f81330eb2)) (q (w 0x79c01e84ab05ce 0xea404e8019035e 0x39407b833481cb 0x93e16084068267) (w 0xb8413f81df1012 0x39412b8133007a 0x213412782ea8647 0xcd412b81830646))) (q (q (w 0x39409982e104fe 0x2f5c649860881cb 0x30fa099c4d90bc6 0x73c1e88205044e) (w 0xea41cd806b09ae 0x2f5c07f836909b2 0x39404e85e30956 0xb9c13f803d03ce)) (q (w 0x10409d89e081cb 0x12c40a385ab00f6 0x8ec54b815c8083 0x11f41e8415d846e) (w 0x3bc0c585568307 0x24cc2cd8267060e 0x2bf425585e301ce 0x14408f40e787ba))))) (q (q (q (q (w 0xc0c1b7804704ce 0xa9401e405187b6 0x47e23e810c807b 0x2b140c141e7958a) (w 0x8ec11b81e0840b 0x128c17941e18bc6 0x18f409e872e8477 0xbae255895a849f)) (q (w 0x48c0f384c51871 0xa9c55a81f303e2 0x614152829f01ca 0x12f425484ab0bc6) (w 0xbac25f8afd0982 0xddc2a381e68247 0x12ac1a883e10702 0x2bf414f8c990bc6))) (q (q (w 0x48e09181c9097e 0x60a0c2c2a50b01 0x13640f341c984be 0x12a42d986df0647) (w 0x12ac19182fe866b 0x61419a85e30952 0x8b451b432385d6 0x2c6c17c818d00d2)) (q (w 0xea40f381a306d2 0x12a40d7847d0956 0xa9c19183b7013a 0x48c1528299053e) (w 0x48e04e81c880d3 0x39402880e70079 0x1a40c2829f054a 0x2bf426084bd0956)))) (q (q (q (w 0x64c04b403d897e 0x14c2cd89671266 0x134023831d0006 0x79c073830317a2) (w 0x12ac2f183dd07b6 0xf425f8afd0982 0x1b7a026c2eb008f 0x259c1a8804d032a)) (q (w 0x13625f84a90b72 0x14616a82cf01c9 0x1a625581d904b6 0x2714030800b0179) (w 0x1712030c09f0706 0xea41b48b1b0946 0x11f425580331006 0x6bc0df842b076e))) (q (q (w 0x22bc2a340978952 0x178c5e88ad70566 0x27e26084bd0956 0x178c0f181031189) (w 0x25c05e809e81cf 0x18407382c1052e 0xa8c07284bd007a 0x1a42548ab50982)) (q (w 0x1342cd85b3008e 0x16a2030c4bf15fa 0xe042a3885d039e 0x3940738bd100c2) (w 0x1340348ab50546 0x11f425484ab0bc6 0x81402384bf15fa 0x602023c123013a)))))) (q (q (q (q (q (w 0x22404680ad0052 0x48427e84fb00aa 0x3942c38589024e 0x15c2014c4c1097a) (w 0xa42ba404d813a 0x98c14e847d1266 0xa3403f826b04da 0x16e41a8803d0952)) (q (w 0x27425f804704de 0x49c07282548053 0x11f425583e10706 0x9b414e84c1097a) (w 0x9bc2dc835104d6 0xa601484bf008e 0xf631381390c45 0xf40a7813d0c95))) (q (q (w 0x2741908182807b 0xbcc5868132808f 0xd6c1e884ab04be 0x19c122831f0946) (w 0x11f41db8029008e 0x88c04e84a9035e 0x26541db804700ce 0x1722030c09d08fa)) (q (w 0x18405c4089813a 0x12445e40618752 0x314299832d1392 0xd943a64049813a) (w 0x28843a489b4811b 0x25e2de8a5b0196 0x25c080874914d9 0xa425580e512b6)))) (q (q (q (w 0x25e091806100be 0x31410987ad0035 0x1ce432985bf0882 0x17c39387290e6e) (w 0xcfc26f401b813a 0x25040ea88290a1a 0xa425484ab0bc6 0x188a04fc061035a)) (q (w 0x12a431a86450092 0x13645ec82448093 0x2b142df82470f02 0x124033811f04be) (w 0xedc01480610752 0x12604b84ab0952 0x86c38480330d95 0x1e240d6809f104a))) (q (q (w 0x224c1938369043e 0x196c22084a515b2 0x1243b887910c6e 0x178c04b801b007a) (w 0xa423e84a90956 0x2e404e83a900c2 0x1ef404587b68037 0x130425f83b709e6)) (q (w 0x1efa019c0b90752 0x2a8c349404997ea 0x155c49b81ef01ca 0xcc0248061856e) (w 0x12ac2f1851105fe 0x12601484c10952 0x130425585e300c1 0xc9c10084f680c3))))) (q (q (q (q (w 0x21c3df87b5009a 0x12a42f1803300c2 0x1241d483b708fa 0x115424883688067) (w 0x14943ff81c3063e 0x178c01982ff09d2 0xedc23e84a90956 0x6c1d483dd0052)) (q (w 0x155c3c540338172 0x144429289350316 0xf7401483b70956 0x6e00d878d0f26) (w 0x144c49a83430f15 0x1e3400d82ff0f12 0x178c01987910f26 0xa41db84a90956))) (q (q (w 0x27423e8575013a 0x6c25087808037 0x6e04e847d0952 0x14ea019c20d0ee1) (w 0x16fc3c087d117b2 0x1364019c2f30066 0x134412f8ac5187e 0xa41d4801b07a2)) (q (w 0x27423e84ab0952 0xa6438832c8037 0x12634d806b0e79 0xcb2026c2530659) (w 0x162419640618b0a 0x21e26c832c80cf 0xbc2045c8190659 0x15cc1fc4097813a)))) (q (q (q (w 0x2f604e85ae813f 0xcb2073c3ef0659 0x15cc1fd412387e6 0x53e1fa832c8267) (w 0xcb20a9c09d02a5 0x166c196418384ae 0x64e12c832c830b 0x13720cac09d05d9)) (q (w 0x266c19641ad8ae6 0x7564a0832c8393 0xcb20f7ca130659 0x258c19642018fda) (w 0x83604e8362840b 0x28c2109ca170659 0x1b7c19642238ae6 0x916454832c845b))) (q (q (w 0xcb2129cab70659 0xd54196425584ee 0x966609832c84af 0xcb212dc45f0659) (w 0x20241964263931a 0xace599832c84ef 0xcb2175c09d1179 0x210419642ed936a)) (q (w 0xbe652a832c85e3 0xcb217fcc1b0659 0x27443f432394f2 0xcfe04e8ad8866b) (w 0x291a1a0c09d0729 0x2c3419643438ae6 0xd562b9846e86a3 0xcb2000c0010659)))))))) (q (q (q (q (q (q (q (w 0x13c196435f8b2a 0xd862cb832c809f 0xcb20e8c1d10659 0x252c19643638dc2) (w 0xdf655a832c86cb 0xcb21bfc40f0659 0x10ac19640ff81fe 0xe2604e8aac8707)) (q (w 0xcb2115c22b0659 0x994196438b94b6 0xb6016832c84cb 0x97a1cac4490659) (w 0x2741c9425f8ae6 0xbbc1964393865a 0xe5e2f6832c85df 0x15a21cdc5bd0659))) (q (q (w 0x101c196439d813a 0x7e00f832c8743 0xcb21d6c91f0659 0x27409540198032) (w 0x6de04e81b68257 0xcb20abc09d02ad 0x3bc19641ed83da 0xa3e147832c81df)) (q (w 0xcb2174c2e90659 0xc6c19642cd859a 0xb16162832c8637 0xc220e3c573038d) (w 0xaec1964309813a 0xa26144832c8577 0xcb2112c09d0449 0x15cc0894247848e)))) (q (q (q (w 0x15cc04e84d48227 0x87610e832c813b 0xcb2072c0e50659 0x1a4196405180a2) (w 0xcb62a7827080d3 0x1452107c20f0219 0xad438f43af945e 0x16fc096820e856b)) (q (w 0xebe15083ae841f 0x83e38f820f0e1d 0x179a1ddc15f17d9 0x174a1dec1611302) (w 0xef407e848907aa 0x11f415a416182c2 0x93451f42b58e1e 0x936043824c877b))) (q (q (w 0x5421e1c9ed0f2d 0xa8400641518026 0x4fc00a43c58536 0x9b400643c78d9a) (w 0x1a8a1e5c2fd038a 0x14c40db4147828e 0xf362988712836f 0xf3e3c385bf0f65)) (q (w 0x4321e8c27f021a 0xf441e7805f079a 0xf3e16882fc879b 0x133a1e8c4cd0ad9) (w 0x1f421e9c3d902ca 0x157417b43d58af2 0x22c21ebc38d05f6 0xf660ed83b50956))))) (q (q (q (q (w 0x255a1eecbab0219 0xc841a48369011e 0xf7e0128023007e 0x87c3eb89ab06d1) (w 0x8c1c682fb07be 0xf7408683cd06ae 0xf5c1ec831706e2 0x9400e83050006)) (q (w 0x2d7409983f701c2 0xbec08a807f0152 0xd24076410d871a 0xdc408683e50146) (w 0xc03f83d707b2 0x454070801d004a 0x2a41fb83170626 0x436270837e8147))) (q (q (w 0xaae3c882ab0f05 0x1e0c3cd81190f41 0x25d41ea82028233 0x4640d780c10556) (w 0xed41b8803f1266 0xc1f3838d05f6 0x4cc00e80250046 0xfdc20283170626)) (q (w 0x28c55f8b5d07a6 0x45405480e100fe 0x14341a4810c8233 0x2540f0829f0a4a) (w 0xf5c08c80ed105a 0x4cc18980a307a6 0x7455f8b5d07ee 0x38403f8023004a)))) (q (q (q (w 0x4a41e681150152 0x1fe1e38604804b 0xe3417d802505ed 0x13342018846804b) (w 0xf34182816706ae 0x1ab45c186968147 0x38604f80008153 0x3640ac80570789)) (q (w 0x3a41e6805f0006 0x40c02f800301b2 0x2be1e680ae80af 0x1fba074c3cd0639) (w 0xf3447e410d879a 0x4a61e688468233 0x1ffa099c3cd1249 0xf340f74159879a))) (q (q (w 0x461e6801082cf 0x1a006c3cd0019 0xf343ed4007879a 0x7be1e6824483c3) (w 0x99a06fc3cd01bd 0xf3430e4245879a 0xaae1e68b0284cf 0x22ca17bc3cd185d)) (q (w 0xf343f042fb879a 0x2d61e680b4863b 0x7421abc3cd0df5 0xf340dd41d1879a) (w 0x3f61e680fc8377 0xe7a1b8c3cd06f9 0xf3407f437d879a 0xe7e1e6851481ff)))))) (q (q (q (q (q (w 0x8c21dac3cd0ba5 0xf3429a4231879a 0x7ee1e681fa87a7 0xbd218dc3cd0635) (w 0xf3414042f5879a 0xcae1e6832a8503 0x44a10ec3cd0439 0xf340b64113879a)) (q (w 0xdae1e6836a82db 0xeea1d7c3cd075d 0xf340b043bb879a 0x5461e6815082c3) (w 0xf2a1e2c3cd0789 0xa8c4d143cb879a 0x14c40d443cd853a 0x12ca0d4c05f0e22))) (q (q (w 0x1ad21eac7d9004a 0x614074437d86fa 0xf66129822c87af 0x47a1eec5bf08ed) (w 0x1d043ab83df8b7e 0xf540f0881a87cb 0xa3414b831c87d3 0xfbe2ad81b287db)) (q (w 0x7ba13cc06904f1 0xbfc13c822d0626 0x21c2ad85e50032 0x1401f82010386) (w 0x131c13c82fe87e7 0x3a41bb8a4f06f2 0x147407781850b62 0x21c2ad83f304aa)))) (q (q (q (w 0x2400282010386 0x6ca077c03f0362 0x3bc2ad808716e2 0x21c2ad81b301fe) (w 0x6412340ef81de 0x3be4f580ef010e 0x156c1bd8bb101d1 0x27bc1de40ff810e)) (q (w 0xbfc1fb80ff02ce 0xd2c198836f0016 0xdec19180e9065e 0x3bc18080870ab6) (w 0x614131836281ff 0x21c07f818f075a 0x5ec1b6825a8387 0x62c5ef8525004e))) (q (q (w 0xc04043855b0ab2 0xa409180e7004f 0x3bc2ad837b0646 0x70c04380ff0626) (w 0x149414283bc8247 0x62c00c843317be 0xc8c0148559004e 0xc042ad837b0636)) (q (w 0x3fc0c7831301de 0x9e09181c3010e 0x182c10c818b1685 0x64c1b783a50ab2) (w 0xc8c01480270016 0xc4c077855b06f6 0x70c04380ff031e 0xa609482b6804f))))) (q (q (q (q (w 0x3a207fc41f1779 0x48e180832f06ce 0x59c4b785b104b5 0x3bc04380ff00c2) (w 0x8b42d9825a81ff 0x6220bdc08712de 0x2ef40b4833d029e 0xc440bd8167082a)) (q (w 0xa409180dd020e 0x3bc18080870ab6 0xa6013821300a6 0x3742558399098d) (w 0xa418b8253040a 0x3bc043855b0426 0x14f418b82568053 0x131a029c0270052))) (q (q (w 0x5ec0b38bbd0032 0x3a41c2838101fe 0x14c01480ef0602 0x14f4188825680a7) (w 0x14a013c0270052 0x9e2ad802710e6 0xb4c128402983ce 0x37625480ae80a7)) (q (w 0x40441c85bf1075 0x6425740ef8206 0x2b145c0824681ff 0x41e12f80d501fe) (w 0xa1c0d282ef0bc9 0x3fc08380d781ae 0xe5c1f6818301aa 0x17c56281d904be)))) (q (q (q (w 0x60c16580d6820f 0x2b140ec83ed04be 0xcc61f40d780be 0x134429f85e50752) (w 0x41c01380d7048e 0x97c1cb83ed01aa 0xc7206bcac503b2 0x76406b82950516)) (q (w 0xcfc4b440d7958a 0x72c04883690642 0x1c00f81bd038a 0xb4c16a8bab01de) (w 0x35c13b810b0222 0x40c080825f158a 0x97406bc05f04fe 0x42e0c58186820f))) (q (q (w 0xd741b48a1b0e1d 0x2b1415182970e52 0x4463c6811f0bba 0x1ca432d81390d41) (w 0x44415182a70247 0x18bc09b86968223 0x20201ec03d0ca6 0x26404d802100aa)) (q (w 0x3f401b852106b2 0x259c26781850912 0x1952010c4ab0036 0x8201bc69b0ea6) (w 0xc84194815f0632 0x75c606843b08da 0x2f640628c3f02f2 0xbcc3ac87810ede))))))) (q (q (q (q (q (q (w 0x4442df82751756 0x9c00c84ab054e 0x47c0e280e503ce 0xc842178c3e8043) (w 0xa8c010408185e6 0x9d41a087a08043 0x641ec40998b7e 0xa8c2df82c882bf)) (q (w 0xd0435941678222 0x11f40b387a10cd6 0xa9c0888019035e 0x5a2088c2970042) (w 0x238c0b44167810e 0x12c404c86b282f3 0x5ee3c0879301c6 0x95437180690f42))) (q (q (w 0x97c1bf81790222 0x1e040638273158a 0x68c11b858e80d3 0x1f4417881110dc6) (w 0x75c20b83e708da 0x9cc562825f0f26 0x1c0a0bccbd9018e 0x1acc3b781790d76)) (q (w 0x13440bd87a10956 0x21c3de878100d2 0x5e612f8019158a 0xdc40de83a70bf5) (w 0xdfc2f1854d03ea 0x5e4034417b8032 0x191a034c25f0032 0x4ec09b87a1015e)))) (q (q (q (w 0x2be3ac86b31936 0x9520bcc0271589 0xfc0d881ef0b62 0x288c19e828f0402) (w 0x61e04380190006 0x22720c7c01913d5 0x91c0ea8101010e 0x13e067804f0716)) (q (w 0xdc2080c3bf023d 0x641b082d305aa 0x8c19e803e8327 0x30fc08f4023830e) (w 0x56c0e58afa807f 0x7641a1418788a6 0x97c08f41a385aa 0x70e23180fc834b))) (q (q (w 0x25e20e2c47d1169 0x70c14041cb88fa 0x132424381288387 0x56c0e181d7899a) (w 0x65623e81948387 0x8220f7c47d040d 0x11f404b41f588fa 0x80623e827a812f)) (q (w 0x22e2102c47d04f9 0x11f41a2420788fa 0x84e23e84988413 0xda2106c47d0419) (w 0x11f4474421988fa 0x94623e8340845b 0x15da129c47d1845 0x11f4022425788fa))))) (q (q (q (q (w 0x96e1f28442808b 0x12e212ec47d093d 0x11f41ce426388fa 0x9ee23e83a084f3) (w 0x4aa0b9c47d02e5 0x11f4124412b87ca 0x89623e82248493 0x27213ec47d05c5)) (q (w 0x11f4054409d88fa 0x26623e80988153 0xd92034c47d00d1 0xb040ca427f820e) (w 0x1e6c49387328503 0xa1e00c837e850b 0x51a005c00b00ad 0x12a40b040578bea))) (q (q (w 0x3860708b5c828f 0xe22089c4a90225 0x157c08541618276 0x68e0c881a28217) (w 0x214a019c38d0065 0x2de4335873900f6 0x1e84359813b0282 0x24411f83d2851f)) (q (w 0x191c39c802f00b6 0x1e845bc813f0282 0x250a048c6b3025a 0x3a404882a788a6) (w 0x4b43ac883b062a 0x64057866b0512 0xade15082f48123 0x722164c0b7024e)))) (q (q (q (w 0x44c487e709c2 0x191c39c805b0592 0x1e845bc813f0282 0x10cc074845308b2) (w 0x1d64048814f1246 0x19ac14486b3025a 0x722048c019015e 0x1ef410c819d09f2)) (q (w 0x41bc89890fd2 0x16c02f82c90e3e 0x4fc0a086470e72 0x114c22c87a116f2) (w 0x10e421980e9063e 0x4b43ac814f1246 0x2bc33582890d66 0x2f143de414f8032))) (q (q (w 0x1cc3e581250046 0x1e843e8813f0c8e 0x130c21d845308b2 0x244031814f1076) (w 0x1acc00c80af0cd6 0x2bc153866a80c7 0x1ce2039c12d0952 0x19ac5bc814114c6)) (q (w 0x1e8409f86470276 0x2de2039c6b300e6 0x2d41b5409194c6 0x4b43ac80910952) (w 0x12a4147409180e6 0x5041dd87a0816b 0x1acc04887390d1e 0x2d4057866b021a)))))) (q (q (q (q (q (w 0x10c2048c75900e6 0xd4c1a38afb013e 0x179c1b580fd090e 0x4fc34687390f42) (w 0x2443238131027a 0x2d4057866b021a 0x4b43ac806300e6 0xd7c02740638d66)) (q (w 0x7640f584e106c2 0xa2c14a81690dc6 0xb84335827f0532 0x1ce40c187590272) (w 0x36c3e5404f80be 0x60c08f80d50ede 0x9ea039c05f0e72 0x2a7c13f82c101ee))) (q (q (w 0x1cc10c81df0572 0x1acc0f3818300be 0x1cc02786b280e7 0x1ce1ef8728809f) (w 0x25a048c05f05cd 0x8ac21084cf025a 0x87c135826f00ce 0x6c2f1882d06ae)) (q (w 0x75400f81830122 0x27e0d284a90362 0xabc41f803d012d 0x9fc00b80cf013e) (w 0x75400f80e5004e 0x17c0d88091034a 0x242a048c01b0006 0xf7c0e0409f80be)))) (q (q (q (w 0x73c0ec809f0a56 0x69402780e504fe 0x17c00b801d03ce 0x39200bc1ff0036) (w 0x5c02f839b020e 0x6b400f4017834a 0x6ac0f38b7f1006 0x12ac04880170432)) (q (w 0x4fc35640178006 0x50439c401d8c82 0x15ac03e40918d66 0x27e0ef83ee80fb) (w 0x7d205ac0c90409 0x76404e40498092 0xa340ac409d872e 0x156c28781a7032e))) (q (q (w 0x604253809d03ca 0x2760be83010616 0x9c41db81db0e79 0xc043a7854f126a) (w 0x1444108866f0606 0x27c0d98c710a1e 0x5f41808181039e 0x27641d86cb013a)) (q (w 0x21ac26d845301b1 0x153c13886ca813f 0x156c362866f0c36 0x73c41d809d0ac2) (w 0x20bc0648604813b 0x67410280c110d6 0xcb430d40c18bc6 0x5ac2b2866f0d8a))))) (q (q (q (q (w 0x1d6436580c10432 0xe5c42583b10496 0xc140e7809d0c0e 0x3060d2817d0302) (w 0x12204fc019013d 0xe3410c884b033a 0x6940be8397039e 0x1812024c09d0c0e)) (q (w 0x20bc32686cb04a2 0x177a00cc01908e6 0xe5c42581cf0076 0x27430381a50182) (w 0x5f4024873d0432 0x12ac00c86cc8077 0x694024873d0076 0x444159401982fa))) (q (q (w 0x18413481d3032e 0x5f418281810762 0x69406085e50032 0xee165811e8033) (w 0x1260f481f10579 0x18611b823502a9 0x57404a80a7000d 0x4b40a6815514ae)) (q (w 0xbc0d0409d81da 0x4ec05c40a781a2 0x3560ce82008183 0x36e08f80c104e9) (w 0x1972083c275023d 0x1144124402b8056 0x132c266868d0002 0xcdc0cd41258076)))) (q (q (q (w 0x3f209dc30d0826 0xafa0a7c0010446 0xf6c122813301ce 0x2dc442181250492) (w 0x28bc09786670546 0xac01d80af00ea 0x4b4590826b01b6 0x2d6c156407581ba)) (q (w 0x6406c85a707c6 0xc1400780130276 0x2c8413580750012 0x18c200cc05f025a) (w 0x18f203ac69b026e 0xedc00081130bc2 0x191457083b5138a 0x32ac320829d04da))) (q (q (w 0xb4417e821f0472 0x4b425d803b026e 0x36c0158075028e 0xc2206cc0190286) (w 0x2b844e280010226 0x278456e86ad04da 0x12ec01d82fd0472 0x1d406c82d1028e)) (q (w 0xac09680190286 0xb140d4401981b6 0x17c1078019036e 0x220c486401981b6) (w 0x6a203ac0db025a 0x2c4410040d981b6 0x6fc02f81b70706 0x30c03a80d9039a))))))))) (q (q (q (q (q (q (q (q (w 0xac02f820f0d46 0x1d600c821901b6 0x2400981b7013d 0x83c03a809f81ba) (w 0x17c04f407580be 0x1541e5811c813f 0x14c366405585ae 0x9044d18bc700aa)) (q (w 0x8343c14053847e 0x79401183b280ab 0xc02a82cd039e 0x27c4d1821f00a6) (w 0x1d411f82410432 0x36c02f820f025a 0x35434240238032 0xec09780c313d6))) (q (q (w 0x36c015805f041e 0x2e400c82190046 0x6dc000401983ce 0x2bc2df8c728047) (w 0x36c0158019023e 0x51c01140198076 0x136c01d84530992 0x1a32011c03b08a6)) (q (w 0x17f40da402b8492 0x17441cf4053825a 0x11e4150893700a6 0x2e841f080b9076e) (w 0x4b44a184cd0992 0x4c43208647035a 0xf840b683d50056 0x13344a18ba10172)))) (q (q (q (w 0xec22984c902de 0x17c10780190046 0x24ec53b4023825a 0x114c26480010146) (w 0x4b400c80230076 0x114c0db821c8047 0x83c09680190046 0xa8400c402380be)) (q (w 0x14e09683ce8057 0x8fc58283df0dc5 0x64029802b0536 0x2b7409a89a280a7) (w 0x4b45c740558cce 0x14c00c82a100aa 0xac02a40758046 0x1d40118053059e))) (q (q (w 0x62015c0190536 0xf1c34d40538536 0x4e004800f0026 0x1fa02ac13f0c7d) (w 0x52c00c80cd0016 0x283a005c0230056 0x52c16c82a10b6e 0xf4c0f983ce80eb)) (q (w 0x5445b08118813f 0x2b4150801100ba 0x49c021809f00fe 0x64096803b0242) (w 0x14c011802b0296 0xac0a582b70023 0x1fa021c0190046 0xb641e98043078a))))) (q (q (q (q (w 0x8c015814b0022 0x34401840118032 0xd3421b404388ae 0xe202ec03b08ae) (w 0xac00c805d0542 0x2f1c08e40398016 0x4c07a810d070e 0xe403a814b0022)) (q (w 0x14c00c812d0016 0x54a02ec0230056 0x11e41f48bc50fee 0x824109876e80eb) (w 0x7403a800104be 0x115c133821700ba 0xe407a82a50876 0x4c00c812d0016))) (q (q (w 0x7600880230056 0x68c48c805513b5 0x52c00085a1061e 0xeac0f3403988f2) (w 0x4340f0803b0672 0x34401d8339086e 0xc3c0d187ea80ab 0x85c02a80010072)) (q (w 0x17c10f82a5007e 0x4403183d308f2 0x8c015814b0026 0x6400e80d10006) (w 0x741e982d905fa 0xac00c812d0296 0x3403f40018046 0x4fc359400d800e)))) (q (q (q (w 0x62008c7a10c8e 0x3440054013854a 0x8bc5d5400b8032 0x86c261807e803b) (w 0x47a01cc03b104a 0x13da00ec02b003a 0x27ac3cb87e31622 0x1f4c48c87990076)) (q (w 0x17c00986190432 0x7421b831f0f36 0x14c05b82a1001a 0x3c4011802b0296) (w 0x2c01d80190002 0x1842b280388027 0x1e5c0dc88f90432 0x20c04283d50672))) (q (q (w 0x18e402f820f0b42 0xa84006801d086e 0xac0a58053016e 0x6400080f10046) (w 0x44009800b0076 0x5a2000c0230056 0x2b12005c18102fe 0xccc468400d831e)) (q (w 0x16c02c80e9000e 0x130c04940118012 0x4e096803b005e 0xec00984cd02a9) (w 0xec1e88001025a 0xf42009c001025a 0x66000812d0076 0x133c07e81170085)))))) (q (q (q (q (q (w 0x2ec008401d8012 0x55401780a701ea 0x4c00c80d1003a 0x532008c001025a) (w 0x4b401d8011099a 0x7c04940118002 0x5540a6805b025a 0xf0c006811e8027)) (q (w 0xd54009820f0a3e 0x86404d821f0076 0x4b4017809300e2 0x534004810d00b6) (w 0x44229800102aa 0x51406e803c801b 0x4006856d0023 0x3f4264400d8012))) (q (q (w 0xf40aa80b108a6 0x24000812d0076 0x512009c00d06a6 0x4c017856d01ba) (w 0x42009c0090002 0x1ba00cc0090002 0x4a426480fd01c2 0x24002803b0176)) (q (w 0x114c06880f5001a 0x26009812d0032 0x3d400480bf0991 0x6406884530342) (w 0x4c002812d0076 0x18c1ef8890800b 0x142b680d10006 0x2443d040038002)))) (q (q (q (w 0x75c0a784c8800b 0x3600780dc8013 0x4b457d818713e5 0x1afa009c4530006) (w 0x563028015027a 0x7da00cc0370021 0xf7c002401d819a 0x133200fc0011122)) (q (w 0x85409683f1048a 0x8e229803b0826 0x8c30283bb0211 0x401d8413042a) (w 0x8e00f84530006 0x2c400a80130999 0x4b401d84530046 0x6400f80030002))) (q (q (w 0x42001c01f0002 0xc007801f01c6 0x3400140118002 0x3600082e1003e) (w 0xec22980090999 0x44052800d0162 0x4b4001800f003e 0x62400540018002)) (q (w 0x1a0c16383928007 0x1cfc257804b0326 0x2d1407b805f0e4e 0x60c14b828d0d8e) (w 0x1dc42e78ca7035e 0x694083843f0076 0x1e0c1ef87a08013 0x2d5a004c0090017))))) (q (q (q (q (w 0xa041b0400d83be 0x17c00b80e50e4e 0x694159803b035e 0x1104130400f8012) (w 0x392007c00f0023 0x1cfc02f80170326 0x2d12009c03b035e 0x91c07283710d82)) (q (w 0x17c00b828d0306 0x1c7a00ac0210076 0x47c00cc5bf00d2 0x1f2011c015003f) (w 0xd6c1f3826500a2 0x1ac3fe852f04fa 0xae00983270bc6 0x1e3411b8c0d0c6d))) (q (q (w 0x77c006841b06e2 0x5e4179802b0432 0x1c3c3ae811f158a 0xec2f180c50046) (w 0x5401080130956 0x694004800f0172 0x44245400d820e 0xdc2007c03b001a)) (q (w 0x31cc33e829d1106 0x84006803b0246 0x4bc00f81a50012 0x240d2800f002a) (w 0x2608380b9001a 0x3fa006c6430f25 0xbb2007c1a5022a 0x2724175858d07ce)))) (q (q (q (w 0x94412e878c8023 0x1e4412886b0802b 0x178c043822c8047 0x1c3c1288694805f) (w 0xbc00a81dc806f 0x8c01b8497063e 0x6bc0d28009069e 0x47a00ac00f0076)) (q (w 0x2b1412b4039994a 0x22a00ac0150072 0xcec1d181671776 0x178c043802f050e) (w 0x19c2c685ac8073 0x1e4101808b07ce 0xec0d780770656 0x10c0e282188087))) (q (q (w 0x1ca408f803904f2 0xdc2fb82510e86 0x2407f834f0046 0xec00781af034a) (w 0x2f200ac1e7002a 0x1e5c35182e509e2 0xefc20b831f005e 0x6bc388811f018e)) (q (w 0x2400a879f0076 0x74200ac00f034a 0x30400a402385aa 0xf7c3c040158016) (w 0x32017c03b0ee2 0x7c387400d94f6 0xe400880b88073 0x4601781a504c2))))))) (q (q (q (q (q (q (w 0x31c01d800d038d 0x36004802f0022 0xbcc3ae8327082d 0x47c13984ab0032) (w 0x44006802704c2 0x41c0f38015005e 0x12c0c9867a801b 0x4c3b984af066a)) (q (w 0x340048771052e 0x69401d873f035e 0x91c18381928023 0xa5c00780e5002e) (w 0x3e0d2800d0076 0x2417883e70415 0x440d28013801a 0x694088800f0552))) (q (q (w 0xd9c1eb400f801a 0x3c05c40119482 0x5600f86a0801f 0x1aca00fc29d0019) (w 0x6bc017c6cf04a2 0x952021c03b00be 0x2b1404383510022 0xdc40218743023e)) (q (w 0x12bc0d28111003e 0x24006800f00be 0x26408f40118076 0x44021c7830d46) (w 0x3c02f803b035e 0x92c46382048023 0x76426982b90432 0x47c5828ac5059e)))) (q (q (q (w 0xbc35087430026 0x6bc00485e3006e 0x44402f803b069e 0x3c008800d034a) (w 0x17c01d81af0086 0x6940144011801e 0x34c3ae40138022 0x5408f801905e6)) (q (w 0x4425580130072 0x3c02f81af0012 0x1ec1e640098076 0x3c006804100ae) (w 0x7c00740118012 0xdc451780468027 0x8400a81370026 0x2409681a50022))) (q (q (w 0x3401d800f00be 0xe9c47f4009820e 0x5d40fa400d915a 0xa7c004400f82ee) (w 0x4e11b810a8023 0xec14d861906e1 0x79a00ac1a50012 0x2407681a5049a)) (q (w 0x41417d80768033 0x2a7c03380ad004a 0xa1c02684e1102e 0x7e0d280090322) (w 0x91c13b800d09c1 0x74c0d2803b0bc6 0x7c444c8104801b 0x3403b841b0092))))) (q (q (q (q (w 0xec2f1837103a6 0x1382010c01f034a 0x69401d824702e2 0x6f416d80aa804b) (w 0x62c00f84e103be 0x5ec0f3401f8042 0x3b40d280ff003e 0x3fa00fc0190012)) (q (w 0x2407681a50042 0x13416983908043 0x5ca017c1a5050e 0x47c5d58c3f04a6) (w 0x226410f81bb013a 0x3fc2f1800d0836 0xec1b881d305aa 0x3b400c801f005e))) (q (q (w 0xaea01bc1a50012 0x6f403c80398d82 0xb72020c30709c2 0x9403b804102f6) (w 0x6400f80ff006e 0xde00480ed034a 0x69401d802306e1 0x10e0bd81008047)) (q (w 0x1c440cc824b0169 0xb5400685cb0572 0x8c4d18bc703a6 0x1dcc35181a501fe) (w 0x24076802f0076 0x1dc0208042801b 0x6400f800d004a 0x2407681a501fe)))) (q (q (q (w 0xa94159400d806e 0x69400485e309a6 0x241508014803f 0x641508020802b) (w 0x24076800d002a 0xc1c14a8192801b 0x2401d8017048e 0x3200bc00d034a)) (q (w 0x30fa00cc1a50052 0x5ec26883a90066 0x3401d811f158a 0xc2010c019034a) (w 0x3bc08780e90692 0x121c2448ac51066 0x444267811f0046 0x6c017802108ca))) (q (q (w 0x34072800902b6 0x1e42010c019034a 0x8f416087290396 0x324035832704fa) (w 0x12ac08f82f307d6 0x39400b82b5035e 0x6401d81a5001a 0xea2011c0210432)) (q (w 0x47c56282f30056 0x8410c80230222 0x5c0d782b50192 0x69401d80e50032) (w 0x7c1cf4021801a 0x5600482a1002a 0x7bc1938c2b0945 0x47c04782f3187e)))))) (q (q (q (q (q (w 0x5410c83a900d6 0x8402f81af0032 0x7e05c800d0076 0x69424385a50729) (w 0x3ec0af4021801a 0x1ce2010c021099e 0x47c19085bf027a 0xe2011c01f0466)) (q (w 0xdc40de809500da 0xec0bd80230026 0x39401782b3002e 0x4e00c81a5001a) (w 0xbc00984e10041 0x39400f812d0036 0x4e00c81a5001a 0x93c193823d023d))) (q (q (w 0x5c15a80c90466 0x122c00681a501ca 0xbca011c03b003e 0x8f457740258d76) (w 0xbcc61f832709ee 0x122c064811f011e 0x5c15a803b003e 0x86400681a501ca)) (q (w 0x82009c0190026 0x3400d81a5050e 0xea200bc01f025a 0x862009c00d0026) (w 0x2341be80350046 0xdc42f185271872 0x4440dd819f0076 0x12ac0d280e50022)))) (q (q (q (w 0x240098465099e 0x3400f812d0036 0x341d481e70032 0x20408f40118172) (w 0x86401d848b075e 0x4b400483a9002a 0x640068011003e 0x134401280888027)) (q (w 0x83c00c8013002e 0x86401d848b00be 0x4400f83a9002a 0x2400882a5001a) (w 0xf22006c9550013 0x244f540118012 0x560048a108027 0xe3a00bc4170ca5))) (q (q (w 0x4aa00cc3b90906 0x3410c401b84b6 0x70c285803c801b 0xbda00fc009025a) (w 0x2418a40218012 0x96004802c8047 0x7ea014c0090521 0x240e1402b8012)) (q (w 0xb6000848a8013 0xbe3af80450ed9 0x7a00bc9b7002d 0x8c200fc12d0556) (w 0xa0c5e24031837e 0x6400d40338d62 0x6e075811e8033 0x24ca006c00d03cd))))) (q (q (q (q (w 0x5c39b4035830a 0xde34c811e802f 0x65201ccb750019 0x6600c82210586) (w 0x7c0a280f30161 0x10bc399401f825a 0xee392872f0c5e 0x1cba020c1a5004d)) (q (w 0x194c34b870501f2 0x194c05981608087 0x6435b40478e56 0x19943d486d70f96) (w 0x11c5ba879b0ed2 0x63c0d78a2d001a 0x11e020856d034a 0x340238b750085))) (q (q (w 0x32024c03f0ada 0x46c17240438086 0xad2025cb75056a 0x10c006804b06e6) (w 0x10e05c80470092 0xac00b80d50485 0xb84107803d069e 0x10c0968001005a)) (q (w 0x5e00680470092 0x5c0d28073009d 0x192434080188087 0xb041c580d70cfe) (w 0x3c1038195012e 0x340d2802500d6 0x3e0d2804f023e 0x10c00780390d59)))) (q (q (q (w 0xfa007c0170ada 0x66021800d16ea 0x1ac09c8b090cc9 0x9fc0e7800d004a) (w 0xcc3564039834a 0xac02182430072 0x4b401682e1007a 0x5c009800f0032)) (q (w 0x46008800f83ce 0xe3401280890e09 0x1cc464581a5001e 0xfc5ba80118022) (w 0x10400d4017801a 0x5c00881390ada 0x6415882428033 0x5c107802d001a))) (q (q (w 0x694007838d004a 0x71412140198022 0x6432586b3006e 0x5c016820f0022) (w 0x3c1c68025001a 0x23c050400f834a 0x3c006801300be 0x3c02f8157023e)) (q (w 0x3c02f82b5020e 0xc4c01a400f83ce 0x320c2fc8c3e8023 0x5e0068477001a) (w 0xb7c0068a0b0525 0x2a400b82e68033 0xa640074017801a 0x961ee871e8037)))))))) (q (q (q (q (q (w 0xa4c17989c307d5 0x6bc064811f1906 0xc840b280288067 0x4461f822712ae) (w 0x3c232808f034a 0x47c4b48013001a 0x6401f4011802e 0x4600882e7001a)) (q (w 0x3400880250e1d 0x25a423b40118172 0x76417c81f9044a 0xa2c12c856b03da) (w 0x340d2800f052a 0x98a008c0110036 0xa14008800512d2 0x320c13140178022))) (q (q (w 0x4400b8141000a 0x1605c8011050a 0x69406580cf072d 0xa2c0184017801e) (w 0x78c0ec801703aa 0x5e00781a504fe 0xedc0c684a306e9 0x845768b190076)) (q (w 0x3400f80130056 0xb84002802d025a 0xbcc04440198022 0x5c1078005004e) (w 0x6e00881a505c2 0x6c0ce8a830059 0xb8400b820f001a 0x240a4401b8022)))) (q (q (q (w 0x6c51686a9033a 0x5c10780050032 0x34008800105c2 0x47c562800f034a) (w 0x1600783d30003 0x2600782a50001 0x3c0008163075d 0x47c51d83ea8023)) (q (w 0x7f200bc8ab0016 0x1411f81d90aaa 0x8c14480e900b6 0xb44515800301a2) (w 0x69400e803f002e 0x40098009001e 0x240ab82b50066 0xe000805f0026))) (q (q (w 0x161e0823b023d 0x2a00bc3eb005d 0x34035803f000a 0x2eac0224005805a) (w 0x5c00286a30d62 0xe00980090006 0xc84047822903dd 0x16000805f001a)) (q (w 0xc58d803f023e 0xe0f3800d0026 0x26000829b001d 0x1a001c0150005) (w 0x58c1508a2f0012 0xc92003c00f0002 0x40c24282e901be 0xc92004c001034a))))) (q (q (w 0xb440d2808b0dea 0xa8400480070002 0x600780010022 0xc8461f80650009) (w 0xc000800d1756 0x1461f4003823e 0xc840328ac5004e 0x69400180011756)) (w 0x47c419811f001a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h79 h92 h93 h95 h109 h120 h123 h125 h126 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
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
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576054 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1135,(R u98 Z2145 98),Z3328⟩,⟨(R Z352 u79 79),(R u92 Z1370 92),Z2341,Z3953⟩,⟨(R u93 Z650 93),(R u98 (R u65 Z1689 65) 98),Z2632,Z4032⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z2948,(R Z4123 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1187,Z2200,Z3866⟩,⟨(R u65 Z440 65),(R u92 Z1437 92),(R u63 Z2398 63),(R (R Z3971 u79 79) u109 109)⟩,⟨Z720,Z1751,Z2693,Z4065⟩,⟨Z949,Z1991,Z3007,(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z1225,Z2233,(R Z3914 u120 120)⟩,⟨Z512,Z1500,Z2470,Z3992⟩,⟨Z787,Z1795,Z2745,(R Z4083 u109 109)⟩,⟨(R u82 Z999 82),Z2019,(R u63 Z3135 63),Z4159⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1306 18),Z2266,Z3934⟩,⟨(R Z564 u79 79),(R u63 Z1563 63),(R u34 (R u18 Z2551 18) 34),(R Z4015 u126 126)⟩,⟨Z819,Z1866,(R u127 Z2849 127),Z4106⟩,⟨Z1065,(R Z2060 u120 120),(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u191 191),Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1155 u55 55) u151 151),(R u98 Z2154 98),Z3496⟩,⟨Z383,(R u92 Z1421 92),Z2370,(R Z3957 u120 120)⟩,⟨Z699,(R u34 (R Z1729 u2 2) 34),(R Z2642 u123 123),Z4037⟩,⟨(R u82 Z903 82),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),(R Z4127 u109 109)⟩⟩,⟨⟨Z139,Z1192,Z2209,Z3899⟩,⟨(R u65 Z447 65),(R u92 Z1441 92),(R u127 Z2414 127),(R Z3975 u79 79)⟩,⟨Z735,Z1765,Z2709,(R Z4069 u109 109)⟩,⟨Z953,Z2002,(R (R Z3092 u59 59) u188 188),(R Z4145 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1233 u120 120),Z2250,Z3918⟩,⟨Z531,Z1520,(R Z2484 u128 128),(R Z3997 u109 109)⟩,⟨Z791,(R u98 Z1827 98),(R Z2751 u125 125),Z4092⟩,⟨(R u82 Z1009 82),Z2026,Z3195,(R Z4163 u120 120)⟩⟩,⟨⟨Z310,(R u82 Z1323 82),Z2275,Z3938⟩,⟨(R u92 Z594 92),Z1606,(R u98 (R u82 Z2583 82) 98),Z4020⟩,⟨Z823,Z1882,Z2878,(R Z4110 u120 120)⟩,⟨(R u82 Z1103 82),Z2065,(R u63 Z3266 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1167,(R u98 Z2163 98),Z3641⟩,⟨Z400,(R u92 Z1426 92),(R (R Z2380 u109 109) u126 126),(R Z3962 u79 79)⟩,⟨Z705,(R u98 Z1735 98),Z2647,Z4041⟩,⟨(R u82 Z910 82),(R (R Z1979 u55 55) u167 167),Z2968,(R Z4131 u109 109)⟩⟩,⟨⟨Z176,Z1201,Z2218,Z3905⟩,⟨Z455,(R u93 Z1478 93),Z2435,(R Z3979 u79 79)⟩,⟨Z779,Z1780,(R (R Z2724 u55 55) u181 181),Z4074⟩,⟨Z963,Z2008,Z3111,(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),(R u93 Z1267 93),Z2255,Z3923⟩,⟨Z547,(R u93 Z1529 93),Z2488,Z4006⟩,⟨Z795,(R u98 Z1837 98),Z2767,Z4097⟩,⟨Z1027,Z2039,(R Z3200 u190 190),(R Z4167 u126 126)⟩⟩,⟨⟨Z332,(R u82 Z1332 82),(R Z2298 u173 173),Z3943⟩,⟨(R u92 Z607 92),(R (R Z1631 u28 28) u160 160),Z2604,(R Z4024 u109 109)⟩,⟨(R Z827 u79 79),(R Z1903 u109 109),(R (R Z2884 u55 55) u184 184),(R Z4114 u109 109)⟩,⟨(R u82 Z1113 82),Z2094,(R u63 Z3270 63),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1179 u95 95),(R (R Z2195 u59 59) u171 171),Z3800⟩,⟨Z404,(R u92 Z1430 92),(R u63 Z2390 63),(R Z3967 u79 79)⟩,⟨Z716,(R u98 Z1740 98),Z2665,(R Z4046 u120 120)⟩,⟨Z917,Z1985,Z2989,Z4136⟩⟩,⟨⟨(R Z190 u66 66),Z1213,(R Z2222 u123 123),Z3909⟩,⟨Z489,(R (R (R u93 Z1495 93) u95 95) u125 125),(R Z2460 u176 176),Z3983⟩,⟨Z783,Z1790,Z2732,(R Z4078 u126 126)⟩,⟨Z967,Z2013,(R (R Z3118 u123 123) u128 128),Z4155⟩⟩,⟨⟨Z287,Z1277,Z2259,Z3929⟩,⟨(R Z559 u79 79),Z1540,Z2525,(R Z4010 u120 120)⟩,⟨Z815,Z1850,(R (R Z2805 u120 120) u126 126),(R Z4102 u126 126)⟩,⟨(R u93 Z1058 93),Z2046,(R u63 Z3236 63),(R u93 Z1058 93)⟩⟩,⟨⟨Z345,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3949⟩,⟨Z622,Z1646,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4028⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R (R Z2935 u59 59) u185 185),Z4119⟩,⟨(R u82 Z1120 82),(R Z2115 u109 109),(R u63 Z3274 63),(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1151 u55 55) u151 151),(R u98 Z2148 98),Z3445⟩,⟨Z362,(R u92 Z1375 92),Z2343,Z3954⟩,⟨(R u93 Z652 93),(R u98 (R u65 Z1692 65) 98),Z2633,(R Z4033 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1944 98),Z2958,(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1189,Z2201,Z3895⟩,⟨(R u65 Z441 65),(R u92 Z1438 92),(R u63 Z2399 63),(R Z3972 u79 79)⟩,⟨Z721,Z1752,(R Z2696 u120 120),Z4066⟩,⟨Z950,Z1995,(R Z3016 u126 126),Z4142⟩⟩,⟨⟨(R u65 Z225 65),(R Z1230 u120 120),Z2236,Z3915⟩,⟨Z518,Z1513,Z2472,Z3993⟩,⟨Z788,Z1796,(R Z2747 u125 125),(R Z4084 u109 109)⟩,⟨(R u82 Z1000 82),Z2020,(R u63 Z3136 63),Z4160⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1316 82) 92),Z2267,Z3935⟩,⟨Z565,(R u63 Z1571 63),(R u34 (R u18 Z2557 18) 34),(R Z4016 u126 126)⟩,⟨Z820,Z1867,(R u127 Z2850 127),Z4107⟩,⟨(R u93 Z1069 93),(R Z2062 u120 120),(R u127 Z3260 127),(R u93 Z1069 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1156,(R u98 Z2157 98),Z3602⟩,⟨Z386,(R u92 Z1423 92),(R (R Z2376 u109 109) u126 126),Z3959⟩,⟨Z700,(R u98 Z1730 98),(R Z2644 u123 123),Z4038⟩,⟨(R u82 Z906 82),Z1955,(R (R Z2964 u123 123) u125 125),(R Z4128 u109 109)⟩⟩,⟨⟨Z146,Z1196,Z2211,Z3900⟩,⟨(R u65 Z449 65),(R u92 Z1442 92),(R u127 Z2416 127),(R Z3976 u79 79)⟩,⟨Z736,Z1766,Z2710,Z4070⟩,⟨Z960,Z2005,(R (R (R Z3093 u28 28) u59 59) u188 188),(R Z4146 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2252,(R Z3919 u79 79)⟩,⟨Z541,(R Z1525 u29 29),(R Z2485 u128 128),(R Z3998 u109 109)⟩,⟨Z792,(R u98 Z1828 98),(R Z2752 u125 125),Z4093⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2028,Z3196,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z320,(R u92 (R u82 Z1325 82) 92),Z2282,(R Z3939 u126 126)⟩,⟨(R u92 Z597 92),(R (R Z1628 u28 28) u160 160),(R u98 (R u82 Z2586 82) 98),Z4021⟩,⟨(R Z824 u79 79),Z1888,(R (R Z2880 u55 55) u184 184),Z4111⟩,⟨(R u82 Z1107 82),Z2076,(R u63 Z3267 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1168,Z2170,Z3756⟩,⟨Z401,(R u92 Z1427 92),Z2382,(R Z3963 u79 79)⟩,⟨Z707,(R u98 Z1736 98),Z2652,Z4043⟩,⟨(R u82 Z912 82),(R (R Z1982 u55 55) u167 167),Z2969,(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨Z184,Z1202,(R Z2219 u123 123),Z3906⟩,⟨Z460,(R u93 Z1481 93),(R Z2456 u176 176),(R (R Z3980 u79 79) u126 126)⟩,⟨Z780,Z1781,(R (R Z2726 u55 55) u181 181),(R Z4075 u120 120)⟩,⟨Z964,Z2009,(R u92 Z3112 92),(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R u93 Z1268 93),Z2256,Z3925⟩,⟨Z548,(R u93 Z1532 93),Z2499,Z4007⟩,⟨Z796,(R u98 Z1838 98),Z2768,Z4098⟩,⟨(R u93 Z1051 93),Z2041,(R Z3201 u190 190),(R u93 Z1051 93)⟩⟩,⟨⟨Z333,Z1341,(R Z2299 u173 173),Z3944⟩,⟨(R u92 Z611 92),(R (R Z1632 u28 28) u160 160),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4025⟩,⟨(R Z828 u79 79),(R Z1904 u109 109),Z2912,Z4115⟩,⟨(R u82 Z1114 82),Z2100,(R u63 Z3271 63),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1180 u95 95),(R (R Z2196 u59 59) u171 171),Z3823⟩,⟨Z405,(R u92 Z1432 92),(R u63 Z2392 63),(R Z3968 u79 79)⟩,⟨Z717,(R u98 Z1742 98),Z2671,Z4047⟩,⟨Z922,Z1986,Z2994,(R Z4137 u120 120)⟩⟩,⟨⟨(R Z191 u66 66),Z1214,Z2223,Z3911⟩,⟨Z498,(R (R (R u93 Z1496 93) u95 95) u125 125),(R Z2461 u176 176),Z3984⟩,⟨Z784,Z1791,Z2733,Z4079⟩,⟨Z970,Z2016,(R u63 Z3125 63),Z4156⟩⟩,⟨⟨Z288,(R u93 Z1280 93),Z2261,(R Z3930 u109 109)⟩,⟨(R Z560 u79 79),(R Z1552 u126 126),Z2537,Z4011⟩,⟨Z816,Z1852,(R u127 Z2843 127),Z4103⟩,⟨Z1059,Z2052,(R u63 Z3239 63),Z1059⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2332,Z3950⟩,⟨Z631,(R u92 Z1649 92),Z2623,Z4029⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),(R (R Z2938 u59 59) u185 185),(R Z4120 u120 120)⟩,⟨(R u82 Z1121 82),(R Z2116 u109 109),Z3317,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1153 u55 55) u151 151),(R u98 Z2151 98),Z3493⟩,⟨Z373,Z1381,Z2345,Z3955⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1694 65) 98),Z2636,Z4035⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1190,Z2203,Z3896⟩,⟨(R u65 Z443 65),(R u92 Z1439 92),(R u63 Z2401 63),(R Z3973 u79 79)⟩,⟨Z722,Z1754,(R Z2699 u120 120),Z4067⟩,⟨Z951,Z1997,(R Z3017 u126 126),Z4143⟩⟩,⟨⟨(R u65 Z226 65),(R Z1231 u120 120),Z2241,Z3916⟩,⟨Z519,Z1515,Z2474,Z3994⟩,⟨Z789,Z1799,(R Z2748 u125 125),Z4086⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2021,(R u63 Z3138 63),(R Z4161 u126 126)⟩⟩,⟨⟨Z308,(R u82 Z1319 82),Z2268,(R Z3936 u120 120)⟩,⟨(R (R Z588 u28 28) u140 140),(R u63 Z1572 63),(R u34 (R u18 Z2561 18) 34),Z4017⟩,⟨Z821,Z1868,(R u127 Z2852 127),Z4108⟩,⟨Z1072,(R Z2063 u120 120),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1158,(R u98 Z2160 98),Z3632⟩,⟨Z392,(R u92 Z1424 92),(R (R Z2378 u109 109) u126 126),(R Z3960 u126 126)⟩,⟨Z701,(R u98 Z1731 98),(R Z2645 u123 123),Z4039⟩,⟨(R u82 Z907 82),Z1958,Z2965,(R (R Z4129 u109 109) u120 120)⟩⟩,⟨⟨Z159,Z1199,Z2214,Z3901⟩,⟨(R u65 Z450 65),(R u92 Z1444 92),(R u127 Z2425 127),(R (R Z3977 u79 79) u120 120)⟩,⟨Z777,Z1777,(R (R Z2721 u55 55) u181 181),Z4072⟩,⟨Z961,Z2006,(R (R (R Z3094 u28 28) u59 59) u188 188),Z4148⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1262 93),Z2253,Z3921⟩,⟨Z542,(R u93 Z1527 93),(R Z2486 u128 128),Z4000⟩,⟨Z793,(R u98 Z1829 98),Z2753,Z4094⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2030,(R Z3198 u190 190),Z4165⟩⟩,⟨⟨Z329,(R u92 (R u82 Z1328 82) 92),Z2293,(R Z3940 u79 79)⟩,⟨(R u92 Z603 92),(R (R Z1629 u28 28) u160 160),(R u98 (R u82 Z2587 82) 98),Z4022⟩,⟨(R Z825 u79 79),Z1894,(R (R Z2881 u55 55) u184 184),Z4112⟩,⟨(R u82 Z1108 82),Z2077,(R u63 Z3268 63),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1176 u95 95),(R (R Z2191 u59 59) u171 171),Z3773⟩,⟨Z402,(R u92 Z1428 92),(R u63 Z2385 63),(R Z3964 u79 79)⟩,⟨Z713,(R u98 Z1737 98),Z2653,Z4044⟩,⟨(R u82 Z914 82),(R (R Z1983 u55 55) u167 167),Z2977,Z4134⟩⟩,⟨⟨Z185,Z1210,(R Z2220 u123 123),Z3907⟩,⟨Z472,(R u93 Z1490 93),(R Z2458 u176 176),Z3981⟩,⟨Z781,Z1782,Z2727,Z4076⟩,⟨Z965,Z2010,(R u92 Z3113 92),Z4153⟩⟩,⟨⟨Z275,(R u93 Z1273 93),Z2257,Z3927⟩,⟨Z554,(R u93 Z1534 93),Z2512,Z4008⟩,⟨Z797,(R u98 Z1839 98),Z2789,Z4100⟩,⟨Z1053,Z2042,(R u63 Z3232 63),Z1053⟩⟩,⟨⟨Z336,(R (R Z1362 u28 28) u155 155),(R Z2300 u173 173),Z3946⟩,⟨Z613,(R u92 Z1643 92),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4026⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R (R Z2933 u59 59) u185 185),Z4117⟩,⟨(R u82 Z1115 82),Z2106,(R u63 Z3272 63),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1181 u95 95),Z2197,Z3848⟩,⟨(R u1 Z423 1),(R u92 Z1433 92),(R u63 Z2394 63),(R Z3969 u79 79)⟩,⟨Z718,(R u98 (R Z1745 u66 66) 98),Z2681,Z4048⟩,⟨Z935,Z1988,Z2995,Z4138⟩⟩,⟨⟨(R Z193 u66 66),Z1216,Z2229,Z3912⟩,⟨(R Z509 u66 66),(R (R (R u93 Z1497 93) u95 95) u125 125),Z2463,Z3987⟩,⟨Z785,Z1792,Z2736,Z4080⟩,⟨(R u82 Z997 82),Z2017,(R u63 Z3126 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z293,Z1285,Z2262,Z3931⟩,⟨(R Z561 u79 79),(R u63 Z1560 63),Z2538,Z4012⟩,⟨Z817,Z1855,(R u127 Z2846 127),(R Z4104 u109 109)⟩,⟨(R u93 Z1063 93),Z2055,(R u63 Z3240 63),(R u93 Z1063 93)⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1367 u59 59) u155 155),Z2333,(R Z3951 u109 109)⟩,⟨Z633,(R (R Z1656 u95 95) u128 128),Z2624,(R Z4030 u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1938 98),Z2946,Z4121⟩,⟨Z1126,Z2117,Z3321,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1154 u55 55) u151 151),(R u98 Z2152 98),Z3495⟩,⟨Z381,(R (R Z1393 u95 95) u123 123),Z2368,Z3956⟩,⟨Z671,(R u98 (R u65 Z1695 65) 98),(R Z2641 u123 123),Z4036⟩,⟨(R u82 Z902 82),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1191,Z2207,(R Z3897 u79 79)⟩,⟨(R u65 Z446 65),(R u92 Z1440 92),(R u63 Z2402 63),(R Z3974 u79 79)⟩,⟨Z723,Z1763,Z2700,Z4068⟩,⟨Z952,Z1999,Z3071,Z4144⟩⟩,⟨⟨(R u65 Z227 65),(R Z1232 u120 120),Z2242,(R Z3917 u126 126)⟩,⟨Z522,Z1516,(R Z2482 u128 128),Z3996⟩,⟨Z790,(R u98 Z1826 98),(R Z2750 u125 125),Z4090⟩,⟨(R u82 Z1008 82),Z2025,Z3194,(R Z4162 u120 120)⟩⟩,⟨⟨Z309,(R u82 Z1322 82),Z2273,Z3937⟩,⟨(R (R Z590 u28 28) u140 140),(R u63 Z1573 63),(R u98 (R u82 Z2577 82) 98),Z4019⟩,⟨Z822,Z1881,(R Z2855 u120 120),Z4109⟩,⟨Z1076,Z2064,(R u63 Z3265 63),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1159,(R u98 Z2161 98),Z3639⟩,⟨Z395,(R u92 Z1425 92),(R (R Z2379 u109 109) u126 126),(R Z3961 u79 79)⟩,⟨Z704,(R u98 Z1732 98),(R Z2646 u123 123),(R Z4040 u109 109)⟩,⟨(R u82 Z909 82),Z1959,Z2966,(R Z4130 u109 109)⟩⟩,⟨⟨Z172,Z1200,(R Z2217 u123 123),Z3903⟩,⟨(R u65 Z452 65),(R u92 Z1446 92),(R (R Z2430 u79 79) u109 109),(R Z3978 u79 79)⟩,⟨Z778,Z1778,(R (R Z2722 u55 55) u181 181),Z4073⟩,⟨Z962,Z2007,(R (R (R Z3096 u28 28) u59 59) u188 188),Z4150⟩⟩,⟨⟨(R u65 Z237 65),Z1265,Z2254,Z3922⟩,⟨Z546,(R u93 Z1528 93),(R Z2487 u128 128),Z4004⟩,⟨Z794,(R u98 Z1836 98),Z2755,(R Z4096 u120 120)⟩,⟨Z1023,Z2031,(R Z3199 u190 190),(R Z4166 u126 126)⟩⟩,⟨⟨Z330,(R u92 (R u82 Z1329 82) 92),(R Z2297 u173 173),Z3942⟩,⟨(R u92 Z605 92),(R Z1630 u160 160),Z2594,Z4023⟩,⟨(R Z826 u79 79),(R Z1900 u109 109),(R (R Z2883 u55 55) u184 184),(R Z4113 u126 126)⟩,⟨(R u82 Z1109 82),Z2093,(R u63 Z3269 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1177 u95 95),(R (R Z2193 u59 59) u171 171),Z3774⟩,⟨Z403,(R u92 Z1429 92),(R u63 Z2388 63),(R Z3966 u79 79)⟩,⟨Z715,(R u98 Z1739 98),Z2664,Z4045⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1984 u55 55) u167 167),Z2978,Z4135⟩⟩,⟨⟨Z186,Z1211,(R Z2221 u123 123),(R Z3908 u109 109)⟩,⟨Z486,(R (R u93 Z1494 93) u95 95),(R Z2459 u176 176),Z3982⟩,⟨Z782,Z1789,Z2729,Z4077⟩,⟨Z966,Z2011,(R u92 Z3117 92),(R Z4154 u120 120)⟩⟩,⟨⟨Z281,(R u93 Z1274 93),Z2258,Z3928⟩,⟨Z558,Z1538,Z2513,(R Z4009 u120 120)⟩,⟨Z814,(R u98 Z1841 98),(R (R Z2800 u120 120) u126 126),(R Z4101 u126 126)⟩,⟨(R u93 Z1057 93),Z2044,(R u63 Z3235 63),(R u93 Z1057 93)⟩⟩,⟨⟨Z342,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2302 u173 173),Z3948⟩,⟨Z618,(R u92 Z1644 92),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4027⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R (R Z2934 u59 59) u185 185),Z4118⟩,⟨(R u82 Z1119 82),(R Z2112 u109 109),(R u63 Z3273 63),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1182,Z2198,Z3854⟩,⟨(R u65 Z437 65),(R u92 Z1436 92),(R u63 Z2396 63),(R Z3970 u79 79)⟩,⟨Z719,Z1746,Z2682,(R Z4049 u126 126)⟩,⟨Z948,Z1990,Z3001,Z4139⟩⟩,⟨⟨Z194,Z1222,Z2230,Z3913⟩,⟨(R Z510 u66 66),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2466,Z3988⟩,⟨Z786,Z1794,Z2739,Z4082⟩,⟨(R u92 (R u82 Z998 82) 92),Z2018,(R u63 Z3127 63),(R Z4158 u120 120)⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1293 18),Z2265,Z3933⟩,⟨(R Z563 u79 79),(R u63 Z1562 63),Z2539,Z4014⟩,⟨Z818,Z1860,(R u127 Z2847 127),Z4105⟩,⟨(R u93 Z1064 93),(R Z2058 u120 120),(R u63 Z3246 63),(R u93 Z1064 93)⟩⟩,⟨⟨(R Z351 u79 79),(R u92 Z1369 92),Z2339,Z3952⟩,⟨(R Z639 u29 29),(R u34 (R u1 Z1669 1) 34),Z2626,Z4031⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),Z2947,Z4122⟩,⟨Z1129,(R u34 Z2131 34),Z3325,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
