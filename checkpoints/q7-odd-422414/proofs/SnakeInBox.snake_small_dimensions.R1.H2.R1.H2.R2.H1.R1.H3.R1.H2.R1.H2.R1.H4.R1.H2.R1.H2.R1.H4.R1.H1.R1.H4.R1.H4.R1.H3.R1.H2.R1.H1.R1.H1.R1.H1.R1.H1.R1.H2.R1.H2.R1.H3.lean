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
private def s2576109 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129206509478091) (lf 1007711) (lf 9518817198302440800262)) (node (lf 30238650343447) (lf 16443449557) (lf 15435874332) (lf 30238650343447)) (node (lf 127005875364007) (lf 6510338135) (lf 13825065024) (lf 127005875364007)) (node (lf 4362592311) (lf 549498535348551722) (lf 133056611369066) (lf 4362592311))) (node (node (lf 13356032135) (lf 423382350740144198) (lf 3244369) (lf 13356032135)) (node (lf 10805780631) (lf 122609976533143) (lf 15435874334) (lf 10805780631)) (node (lf 15772016811) (lf 4722803383716721328160) (lf 1597530) (lf 15772016811)) (node (lf 1663171) (lf 130307833233612) (lf 1663171) (lf 1663171))) (node (node (lf 1171471) (lf 62127843434513) (lf 9664413712) (lf 1171471)) (node (lf 53328528793625) (lf 136903762043093) (lf 15704809578) (lf 53328528793625)) (node (lf 62126769446959) (lf 8929278099347788546210) (lf 13825253454) (lf 62126769446959)) (node (lf 56630687899719) (lf 549502933931933778) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 2951695242168969052168) (lf 1728595) (lf 15369175064) (lf 2951695242168969052168)) (node (lf 811043) (lf 9150593986187708924056) (lf 11677859886) (lf 811043)) (node (lf 279253416822489110) (lf 1071984270166999238) (lf 16241279066) (lf 279253416822489110)) (node (lf 8486466157489704943750) (lf 70376865300584) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 1597575) (lf 1053954476615417994) (lf 1958111) (lf 1597575)) (node (lf 100615582834835) (lf 48934106587207) (lf 16643981340) (lf 100615582834835)) (node (lf 8486322021408760414342) (lf 6376087631) (lf 827456) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 130307900334251) (lf 4228309023) (lf 4228309023))) (node (node (lf 110512261243017) (lf 114912858300615) (lf 3244397) (lf 110512261243017)) (node (lf 50029859676187) (lf 999917878962077846) (lf 16643981342) (lf 50029859676187)) (node (lf 7315267629) (lf 123710025212065) (lf 15435874371) (lf 7315267629)) (node (lf 1646787) (lf 16040911055) (lf 1646787) (lf 1646787))) (node (node (lf 43432789794823) (lf 62128917192721) (lf 9664593936) (lf 43432789794823)) (node (lf 35736342732825) (lf 123709622509721) (lf 100067235512366) (lf 35736342732825)) (node (lf 11879694504) (lf 1876195) (lf 13825343566) (lf 11879694504)) (node (lf 56630687883271) (lf 134156727894226) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 7674638256168252833928) (lf 50033618214931) (lf 136349643374616) (lf 7674638256168252833928)) (node (lf 1859747) (lf 4501428942933745877066) (lf 12214362166) (lf 1859747)) (node (lf 100617260679318) (lf 1908841) (lf 128657893703776) (lf 100617260679318)) (node (lf 14027399367) (lf 136905574121688) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1335443) (lf 14832738507) (lf 8658034753) (lf 1335443)) (node (lf 118209782145171) (lf 423386199232135190) (lf 524318) (lf 118209782145171)) (node (lf 15637749927) (lf 6375989279) (lf 917568) (lf 15637749927)) (node (lf 576496490592469024) (lf 1071986469458690250) (lf 576496490592469024) (lf 576496490592469024))) (node (node (lf 13624254603) (lf 8781587041621250719886) (lf 9663905808) (lf 13624254603)) (node (lf 34636696870935) (lf 66526963769431) (lf 1335360) (lf 34636696870935)) (node (lf 279249018239107086) (lf 1013431976446263456) (lf 917571) (lf 279249018239107086)) (node (lf 1745097) (lf 62129722695761) (lf 1745097) (lf 1745097))) (node (node (lf 96216999387271) (lf 114912858316945) (lf 95667712540696) (lf 96216999387271)) (node (lf 53330676293661) (lf 136904298930389) (lf 113261375242286) (lf 53330676293661)) (node (lf 12282388627) (lf 1892455) (lf 123159664394326) (lf 12282388627)) (node (lf 118210990497927) (lf 2007157) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 14161207443) (lf 133605092909203) (lf 524316) (lf 14161207443)) (node (lf 1368103) (lf 4501428942383386017818) (lf 12214550582) (lf 1368103)) (node (lf 16711491737) (lf 136904835915945) (lf 15705350250) (lf 16711491737)) (node (lf 14564335817) (lf 16443613405) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 11208351879) (lf 15906513101) (lf 3162371) (lf 11208351879)) (node (lf 963870386017198226) (lf 122610110881991) (lf 14362001438) (lf 963870386017198226)) (node (lf 1908905) (lf 123160269340878) (lf 13826023502) (lf 1908905)) (node (lf 614467) (lf 1071985919098699946) (lf 614467) (lf 614467))) (node (node (lf 11476885643) (lf 1712209) (lf 100065222246416) (lf 11476885643)) (node (lf 35736342749213) (lf 66526963769429) (lf 14362632278) (lf 35736342749213)) (node (lf 1071953480082833550) (lf 106994141370980030466244642) (lf 16644595832) (lf 1071953480082833550)) (node (lf 1876181) (lf 576522881959002160) (lf 1876181) (lf 1876181))) (node (node (lf 113811198697607) (lf 123709085556881) (lf 113259898847256) (lf 113811198697607)) (node (lf 53330676293649) (lf 123709622395033) (lf 11677769774) (lf 53330676293649)) (node (lf 1499191) (lf 56631426072614) (lf 1876058) (lf 1499191)) (node (lf 127008023044231) (lf 16712114389) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 15944596496403) (lf 14564368595) (lf 14362001436) (lf 15944596496403)) (node (lf 100616656707719) (lf 15101305037) (lf 12214730806) (lf 100616656707719)) (node (lf 16644374680) (lf 1049465172316979368) (lf 16644874360) (lf 16644374680)) (node (lf 1663051) (lf 16376496348) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1138823) (lf 129206375243915) (lf 1007679) (lf 1138823)) (node (lf 47830836387863) (lf 16443482325) (lf 15704342556) (lf 47830836387863)) (node (lf 127005875298439) (lf 6510338127) (lf 14362001472) (lf 127005875298439)) (node (lf 4362592303) (lf 131407546245347) (lf 136355146301546) (lf 4362592303))) (node (node (lf 1122313) (lf 423382350740144142) (lf 3318163) (lf 1122313)) (node (lf 14563877015) (lf 999917878962176198) (lf 15704342558) (lf 14563877015)) (node (lf 129204361715851) (lf 4722803383716452892704) (lf 15033172035) (lf 129204361715851)) (node (lf 1728707) (lf 16040943847) (lf 1728707) (lf 1728707))) (node (node (lf 25840603766799) (lf 62128917192781) (lf 123154966773776) (lf 25840603766799)) (node (lf 35736342749201) (lf 119311441764505) (lf 917539) (lf 35736342749201)) (node (lf 62125695688721) (lf 827491) (lf 15369617486) (lf 62125695688721)) (node (lf 56630687948871) (lf 549502383035138098) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 7674566190327676371080) (lf 50033618231379) (lf 126454038577176) (lf 7674566190327676371080)) (node (lf 1368227) (lf 67626206978131) (lf 133052584837166) (lf 1368227)) (node (lf 12282388647) (lf 1071984270166999206) (lf 16643981402) (lf 12282388647)) (node (lf 1646665) (lf 70376865300568) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1204363) (lf 1679437) (lf 1949918) (lf 1204363)) (node (lf 100615582834823) (lf 423386749323591750) (lf 1335326) (lf 100615582834823)) (node (lf 7046766631) (lf 6376087583) (lf 1876032) (lf 7046766631)) (node (lf 4228243487) (lf 130307900137643) (lf 4228243487) (lf 4228243487))) (node (node (lf 900812294115631238) (lf 122609439694991) (lf 3252619) (lf 900812294115631238)) (node (lf 50029725442067) (lf 999917328870719638) (lf 11677319203) (lf 50029725442067)) (node (lf 1433647) (lf 1013431976714764496) (lf 15436636262) (lf 1433647)) (node (lf 1679555) (lf 16040911023) (lf 1679555) (lf 1679555))) (node (node (lf 43433863667727) (lf 101553310987325458780586000) (lf 10200776728) (lf 43433863667727)) (node (lf 53328528777241) (lf 136903762043081) (lf 11677466670) (lf 53328528777241)) (node (lf 11879694480) (lf 1908965) (lf 133054732320846) (lf 11879694480)) (node (lf 118211393167559) (lf 134156727894194) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 12013707411) (lf 63228026183699) (lf 245788) (lf 12013707411)) (node (lf 1384611) (lf 3468402267056396386330) (lf 13087719478) (lf 1384611)) (node (lf 12282306713) (lf 66528037642343) (lf 15033303136) (lf 12282306713)) (node (lf 14564270279) (lf 8255332459) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1597587) (lf 15906480331) (lf 8657969249) (lf 1597587)) (node (lf 118209782145159) (lf 122610110882003) (lf 548894) (lf 118209782145159)) (node (lf 1450153) (lf 15101321431) (lf 16241279040) (lf 1450153)) (node (lf 576496490592469024) (lf 1071986469458690218) (lf 576496490592469024) (lf 576496490592469024))) (node (node (lf 10403045515) (lf 8781650092566125297806) (lf 9663922192) (lf 10403045515)) (node (lf 1318945) (lf 53332287348761) (lf 1335363) (lf 1318945)) (node (lf 792729753094504590) (lf 1013430876934635680) (lf 1597552) (lf 792729753094504590)) (node (lf 1876169) (lf 62129454063665) (lf 1876169) (lf 1876169))) (node (node (lf 113809185431687) (lf 123709085573321) (lf 100065759117336) (lf 113809185431687)) (node (lf 35736342700049) (lf 123709622493337) (lf 117659421818926) (lf 35736342700049)) (node (lf 16308953267) (lf 57731273252903) (lf 14362214486) (lf 16308953267)) (node (lf 127008023109831) (lf 16712114419) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 12013756563) (lf 963886882651390098) (lf 548892) (lf 12013756563)) (node (lf 56628540203047) (lf 1810525) (lf 123157516910646) (lf 56628540203047)) (node (lf 12215189656) (lf 128108608430249) (lf 917605) (lf 12215189656)) (node (lf 15638077641) (lf 2007277) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 13355835527) (lf 15906611405) (lf 3178821) (lf 13355835527)) (node (lf 963870386017198214) (lf 122609976631495) (lf 737310) (lf 963870386017198214)) (node (lf 15637749897) (lf 1843297) (lf 14362001475) (lf 15637749897)) (node (lf 680003) (lf 1941613) (lf 680003) (lf 680003))) (node (node (lf 13624369291) (lf 53331750412361) (lf 9664200720) (lf 13624369291)) (node (lf 53328528793629) (lf 66526963769417) (lf 1335386) (lf 53328528793629)) (node (lf 1071952929991475342) (lf 133606435250403) (lf 117661569302606) (lf 1071952929991475342)) (node (lf 1026937276964864194) (lf 576522881958805552) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 783705509597364358) (lf 123709085524113) (lf 117657945423896) (lf 783705509597364358)) (node (lf 123705863905425) (lf 136904298930329) (lf 15369355310) (lf 123705863905425)) (node (lf 34088551858214) (lf 131407277777123) (lf 15435874394) (lf 34088551858214)) (node (lf 7896134315035445444742) (lf 1117027414004498644) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 46731190542357) (lf 14832804051) (lf 737308) (lf 46731190542357)) (node (lf 127005875314855) (lf 123160135106764) (lf 136351656640566) (lf 127005875314855)) (node (lf 1466539) (lf 1117020815994978472) (lf 15435956326) (lf 1466539)) (node (lf 50033081294923) (lf 1056891) (lf 50033081294923) (lf 50033081294923))))) (node (node (node (node (lf 1204359) (lf 129206509461643) (lf 778303) (lf 1204359)) (node (lf 47832447000599) (lf 16443416725) (lf 917532) (lf 47832447000599)) (node (lf 6715398561535624495238) (lf 6510338079) (lf 737344) (lf 6715398561535624495238)) (node (lf 4362592287) (lf 131407546245323) (lf 16241279088) (lf 4362592287))) (node (node (lf 92919001391241) (lf 423382350740111374) (lf 3309923) (lf 92919001391241)) (node (lf 7969714099905612644488) (lf 999917878962176150) (lf 917534) (lf 7969714099905612644488)) (node (lf 15771984011) (lf 123710025212121) (lf 15033983072) (lf 15771984011)) (node (lf 1859779) (lf 16040943823) (lf 1859779) (lf 1859779))) (node (node (lf 43432789811215) (lf 53331750395921) (lf 126453501706256) (lf 43432789811215)) (node (lf 53328528793617) (lf 123709622509769) (lf 1335408) (lf 53328528793617)) (node (lf 62126769446929) (lf 860261) (lf 126457662455886) (lf 62126769446929)) (node (lf 47834057990151) (lf 134706483716307) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 7674638247921714299016) (lf 63228026200147) (lf 128653061865496) (lf 7674638247921714299016)) (node (lf 1400995) (lf 67626206978123) (lf 136351119769646) (lf 1400995)) (node (lf 12282388631) (lf 1071984270166769830) (lf 15369764960) (lf 12282388631)) (node (lf 5436416071) (lf 70376865202264) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 1335435) (lf 7315628109) (lf 8658034801) (lf 1335435)) (node (lf 118207768879239) (lf 423386749323591702) (lf 11677319198) (lf 118207768879239)) (node (lf 11879653543) (lf 6376054863) (lf 15435874368) (lf 11879653543)) (node (lf 70373106761776) (lf 131407411962027) (lf 70373106761776) (lf 70373106761776))) (node (node (lf 1138699) (lf 8781650092566125297862) (lf 3187075) (lf 1138699)) (node (lf 10403070090) (lf 1777753) (lf 11678277678) (lf 10403070090)) (node (lf 279249568330498062) (lf 1013431976714764448) (lf 15704342595) (lf 279249568330498062)) (node (lf 1745091) (lf 16040714415) (lf 1745091) (lf 1745091))) (node (node (lf 96216999387275) (lf 101553901350691461164236816) (lf 10200793112) (lf 96216999387275)) (node (lf 35736342732817) (lf 119311441666201) (lf 11677491246) (lf 35736342732817)) (node (lf 11879645328) (lf 1941733) (lf 136353267253326) (lf 11879645328)) (node (lf 127007486189767) (lf 134156727763122) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 10403111059) (lf 133605092925651) (lf 11677319196) (lf 10403111059)) (node (lf 1876137) (lf 4501428942933745877018) (lf 113261912113206) (lf 1876137)) (node (lf 16711606441) (lf 108807751488355205353373736) (lf 136354475212896) (lf 16711606441)) (node (lf 15638012103) (lf 8255332443) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 873787397950750854) (lf 13758980237) (lf 8657969217) (lf 873787397950750854)) (node (lf 819738705199775878) (lf 119311441748167) (lf 1597470) (lf 819738705199775878)) (node (lf 15637815465) (lf 15101321423) (lf 16643981376) (lf 15637815465)) (node (lf 1597507) (lf 1071986469458493610) (lf 1597507) (lf 1597507))) (node (node (lf 11476787339) (lf 8781650092566125265038) (lf 10939924496) (lf 11476787339)) (node (lf 18144022470681) (lf 66526426882121) (lf 1597603) (lf 18144022470681)) (node (lf 1071953480082866342) (lf 1859683) (lf 16241942642) (lf 1071953480082866342)) (node (lf 1745101) (lf 70926083956785) (lf 1745101) (lf 1745101))) (node (node (lf 113811198713999) (lf 114912858284177) (lf 10201071640) (lf 113811198713999)) (node (lf 53328528744465) (lf 136903762026649) (lf 11677679662) (lf 53328528744465)) (node (lf 133602945163411) (lf 57181517660230) (lf 136353804124246) (lf 133602945163411)) (node (lf 118211393151111) (lf 136905641320661) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 14161240211) (lf 1089987672217763986) (lf 1597468) (lf 14161240211)) (node (lf 100617059377319) (lf 53332555816989) (lf 15369420854) (lf 100617059377319)) (node (lf 16644489384) (lf 136904835670185) (lf 1876080) (lf 16644489384)) (node (lf 15638143177) (lf 2007261) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 11208417415) (lf 14832738445) (lf 3227973) (lf 11208417415)) (node (lf 963870385950048390) (lf 122609976631447) (lf 15033171998) (lf 963870385950048390)) (node (lf 1400875) (lf 4722803383716721393744) (lf 14362894422) (lf 1400875)) (node (lf 811075) (lf 13429720636300764741676) (lf 811075) (lf 811075))) (node (node (lf 13624500363) (lf 62128917192783) (lf 13087408144) (lf 13624500363)) (node (lf 18144022437905) (lf 66526963769369) (lf 15033720928) (lf 18144022437905)) (node (lf 1450033) (lf 8634112179769926238370) (lf 13825163342) (lf 1450033)) (node (lf 1630279) (lf 576522881690370096) (lf 1630279) (lf 1630279))) (node (node (lf 927820697673220230) (lf 941365585509941392) (lf 10201284632) (lf 927820697673220230)) (node (lf 10805772432) (lf 136903761928345) (lf 126455514972206) (lf 10805772432)) (node (lf 34088551858198) (lf 131407143526599) (lf 15704342618) (lf 34088551858198)) (node (lf 8486430125394151096454) (lf 2039929) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 14228299922) (lf 16443416787) (lf 15033171996) (lf 14228299922)) (node (lf 127004935774343) (lf 1826911) (lf 548928) (lf 127004935774343)) (node (lf 1400987) (lf 1925227) (lf 136354877866086) (lf 1400987)) (node (lf 58829979639883) (lf 1056863) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 1335431) (lf 927853687049044106) (lf 70376932229182) (lf 1335431)) (node (lf 47832447049751) (lf 1761367) (lf 16241279004) (lf 47832447049751)) (node (lf 8486285992611741450374) (lf 6376087639) (lf 15033172032) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 130307900334283) (lf 16643981424) (lf 4228309039))) (node (node (lf 110511187435657) (lf 423381800648753166) (lf 3309929) (lf 110511187435657)) (node (lf 1269787) (lf 972895731106496662) (lf 16241279006) (lf 1269787)) (node (lf 1053937981793255562) (lf 123710025212113) (lf 1876163) (lf 1053937981793255562)) (node (lf 11953940565911115726914) (lf 16040943791) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 43433863553039) (lf 62128917192777) (lf 128652524994576) (lf 43433863553039)) (node (lf 53330676293663) (lf 136904298930391) (lf 16241680498) (lf 53330676293663)) (node (lf 97318524493969) (lf 893029) (lf 128656685744206) (lf 97318524493969)) (node (lf 56630151012359) (lf 134706483585203) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 7674638256168252850312) (lf 63228026216531) (lf 10201464856) (lf 7674638256168252850312)) (node (lf 1466531) (lf 67626072694859) (lf 12214337590) (lf 1466531)) (node (lf 12282290327) (lf 1071983720075411622) (lf 126458870415456) (lf 12282290327)) (node (lf 5973352521) (lf 16712114393) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 1597579) (lf 14027432139) (lf 8658034785) (lf 1597579)) (node (lf 118209782161559) (lf 423386749323493398) (lf 12214255646) (lf 118209782161559)) (node (lf 1384615) (lf 6376054815) (lf 15704342592) (lf 1384615)) (node (lf 70373106761760) (lf 129207851638955) (lf 70373106761760) (lf 70373106761760))) (node (node (lf 9597722763) (lf 8191291231262545068174) (lf 83572547584016) (lf 9597722763)) (node (lf 414348759850500116) (lf 66526426882133) (lf 524323) (lf 414348759850500116)) (node (lf 279249568330465294) (lf 1013431976714698912) (lf 15705071722) (lf 279249568330465294)) (node (lf 1679561) (lf 1076488969238724782) (lf 1679561) (lf 1679561))) (node (node (lf 113809185431691) (lf 123709085573325) (lf 10939990040) (lf 113809185431691)) (node (lf 53328528777233) (lf 136903762043033) (lf 13087653934) (lf 53328528777233)) (node (lf 1466419) (lf 2007269) (lf 14362034262) (lf 1466419)) (node (lf 127008023060679) (lf 133605831098546) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 12013723795) (lf 133604958691475) (lf 12214255644) (lf 12013723795)) (node (lf 15302197410) (lf 4501428942933745811482) (lf 117659958689846) (lf 15302197410)) (node (lf 16711606425) (lf 136904835915977) (lf 15436914790) (lf 16711606425)) (node (lf 13490512009) (lf 8255266907) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 10134610055) (lf 14832771277) (lf 8657838145) (lf 10134610055)) (node (lf 963853893275631750) (lf 119311441748119) (lf 13825064990) (lf 963853893275631750)) (node (lf 1384585) (lf 14967038159) (lf 13825065027) (lf 1384585)) (node (lf 581699) (lf 1062978719843958954) (lf 581699) (lf 581699))) (node (node (lf 13624270987) (lf 8781650092016033906830) (lf 95667175669776) (lf 13624270987)) (node (lf 18144022470673) (lf 66526426882073) (lf 13825761358) (lf 18144022470673)) (node (lf 1071953480082866318) (lf 63229100089443) (lf 16643981379) (lf 1071953480082866318)) (node (lf 1876173) (lf 576522881959002192) (lf 1876173) (lf 1876173))) (node (node (lf 113811198697611) (lf 123709085573265) (lf 13087473688) (lf 113811198697611)) (node (lf 53330676293657) (lf 136904298930377) (lf 123156980039726) (lf 53330676293657)) (node (lf 16308920467) (lf 57181517660198) (lf 15033172058) (lf 16308920467)) (node (lf 127007486173319) (lf 16443662549) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 14161436819) (lf 1744981) (lf 13825064988) (lf 14161436819)) (node (lf 127005338443943) (lf 15101305045) (lf 128655075131446) (lf 127005338443943)) (node (lf 16644489368) (lf 1117020816129425576) (lf 16242221170) (lf 16644489368)) (node (lf 8560262142083443769480) (lf 1941725) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 13355901063) (lf 1695823) (lf 3293509) (lf 13355901063)) (node (lf 1253401) (lf 118211661586583) (lf 1875998) (lf 1253401)) (node (lf 11745452171) (lf 4722803383716721393696) (lf 737347) (lf 11745452171)) (node (lf 1630403) (lf 15906726093) (lf 1630403) (lf 1630403))) (node (node (lf 13691363466) (lf 53331750412305) (lf 113259361976336) (lf 13691363466)) (node (lf 35736342749209) (lf 123709622509781) (lf 15436374118) (lf 35736342749209)) (node (lf 35737416622097) (lf 8929260084949279064226) (lf 123159127523406) (lf 35737416622097)) (node (lf 47834058006599) (lf 1990771) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1187857) (lf 1008921229187940496) (lf 123155503644696) (lf 1187857)) (node (lf 15033704600) (lf 8265118743802991411352) (lf 128654538260526) (lf 15033704600)) (node (lf 34088551759894) (lf 131407143526567) (lf 917594) (lf 34088551759894)) (node (lf 8486466154191170060422) (lf 576527280542384216) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 1237015) (lf 14832836821) (lf 1875996) (lf 1237015)) (node (lf 100617059360903) (lf 6510338139) (lf 1597504) (lf 100617059360903)) (node (lf 11946770586) (lf 549498535348551754) (lf 15704391786) (lf 11946770586)) (node (lf 50033081278475) (lf 1056831) (lf 50033081278475) (lf 50033081278475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e0a181450995 0x50c21b81410875 0x4b22c4c3bd0287 0x4fc0c9458b8086) (w 0x163e07983588b1b 0x16462b3836b0ad9 0x161c2b582bd08cd 0x16e01a805a8b27)) (q (w 0xd822cac1450325 0xb340dd45978676 0x16661b583de859b 0x166e0c181810991) (w 0x56a2cec10f02d1 0x3c41ab415b8302 0x1686088837a8b3f 0x6ea2d1c0170469))) (q (q (w 0x10a212ac25104aa 0x69c1ce841d0856 0x10a6090813a873b 0x64a2d2c2390645) (w 0x35419145a78282 0x62424845a98492 0xdac2c445ab89ce 0xbfc182849a8b13)) (q (w 0x155c185849c860b 0x30c2214305860a 0x55c00a45ad818e 0xdac1f245af81ce) (w 0x16ce215841c8b63 0x6422dac3d30799 0x12e400a45b7830a 0xc1c24d44b98a3a)))) (q (q (q (w 0x148425d80148b73 0x13fc25880148977 0x12f429280148963 0xbdc12981ba897b) (w 0x16ee196833105f2 0x16f617c82f70375 0x153a161c2c30599 0x102a166c309061a)) (q (w 0xeb426545bf875a 0x93c0dd45c18a02 0x171628585010b87 0xb3424b830f0a75) (w 0xd341a783f8859b 0x13bc15884fa8b8f 0x60424745c989e6 0x1736189840a8b97))) (q (q (w 0xd242e7c34f0795 0x38c07381688ba3 0x175609081348ba7 0x175e0cf81a30555) (w 0xe522ecc1870995 0xf4c1e545db8242 0x177e19d83928bbb 0xfa22f0c3150815)) (q (w 0x105428a45e387a6 0x103c28a45e5881a 0x10442b645e78a0e 0x13422f3c5e7082e) (w 0xc4424645e9844a 0x16e424c45eb89a2 0xc3c185854e8b73 0xeac1b2454f8b72))))) (q (q (q (q (w 0x60c24645b98202 0x62c26545ed8922 0x158a2f6c5ed030a 0x522f7c4a90616) (w 0x522f8c4ad099e 0x522e9c5d70ba6 0x128a25bc519096e 0xf222f9c4a7066e)) (q (w 0x4ba2fac349069e 0x38c08345f78316 0x134c15884e4820f 0x6c40da825e8bf3) (w 0x17f60eb82348bf7 0xf8a2ffc2b707c5 0x49c0bf43e3857a 0x106621684188c03))) (q (q (w 0x8d2216c08102bd 0x2cc0c74603803e 0x181e0a7815c8c0b 0xcfa304c0f102bd) (w 0xe6219fc0e90692 0xfe2305c035006e 0x2040ae460d87a2 0x184608681368c1f)) (q (w 0xf0a309c39b07f1 0x394300461584c2 0x4fc224460182fe 0x4ac0a0861789c2) (w 0x185e0a186168c33 0xf8230dc3fd0b61 0xbf4205461d87a2 0x124418585048c3f)))) (q (q (q (w 0x188e0e582a88c43 0x43c0834625858a 0xea40e98236820f 0x13fc12985c48c4f) (w 0xdac1f045c58a02 0x18ae13f81ba8c53 0x6ea316c0210551 0xaaa317c2bf058a)) (q (w 0xb5c0dd463183aa 0xee61b583b88c67 0xde61f4811906f1 0x170a31ac33506fd) (w 0x41c0b445c384a6 0x115c22780148c6f 0x420c841a889f 0xe9c19e4001834e))) (q (q (w 0x3ac00a44198756 0x106e19a83ca81d7 0xef231cc15302d1 0x54c0bf463b86d6) (w 0x18fe14083f88c7b 0x1906268830d09a5 0xcf2321c3d307f1 0x924191433d8692)) (q (w 0x100c1fd818e8c8b 0xdd416583e88c8f 0x192608c83e886eb 0xa322efc3a30bbd) (w 0x54c1e744018802 0x15ac16385868c97 0x2326c4170822 0xf22327c1fb03fe)))))) (q (q (q (q (q (w 0x192407746518676 0x1956208818e8ca7 0x108232bc3d107bd 0x92e12581a70b66) (w 0x613482630001 0x9a616c82d30375 0xbba2d9c2d10c65 0x18ce1f781fd0152)) (q (w 0xf9232cc23f0645 0x4ea32dc36b057a 0xe42308c3ad0c22 0xf2a32ec201073e) (w 0xfcc1e4465f82a6 0xe4c0ed81b104e6 0xeda330c33b0812 0x4440774663847a))) (q (q (w 0x136c256836106ce 0x6ea332c33b0812 0xa6c0e783c907ae 0x81410186650cc2) (w 0x102426784db0732 0x80e092800b0676 0xa3a330c085051d 0x181c1e64665856e)) (q (w 0x62415382810c0f 0x70c33246678102 0x254040866709a6 0x137400582fd091a) (w 0x199626484510406 0x199e26580c7031d 0x123426b84c90312 0x940ba46698626)))) (q (q (q (w 0x19b612084e08cd7 0x19ac21b80450bd2 0x19ae24684d105fa 0x62405282850c0d) (w 0x132c30b85b6850b 0x19ac14280b301b6 0xc6404e808705a6 0x13241ee800b091a)) (q (w 0x70c26781dd0cca 0x1374268866909a6 0xbf414742858406 0xb5404284508c0f) (w 0xb0426981c30c0e 0x136c1ea8379055a 0x1382332c4dd0992 0x13941428669881a))) (q (q (w 0xa1610184d10cca 0x181e18b860709a5 0xbf402785a50461 0x135c060804f8812) (w 0x13822d2c48d062a 0x3042d284370c8a 0xde415682d508a2 0x135c17e84db07aa)) (q (w 0xa322d2c48d062a 0x91617e82450002 0x13e18a804f09ad 0x13c21b82450645) (w 0x133430381c10392 0xb417e84d90956 0xc5426b84d509ba 0xc5c269848d010e))))) (q (q (q (q (w 0x13e06384ca805b 0xc5c2d285f9005a 0xb618a84d7091a 0xb40e0c41309c1) (w 0xc5c18a81df09ae 0x80c26484cf050a 0xf541608378805b 0x13841b586628393)) (q (w 0xbd418f42038736 0xa16060848c848b 0x16961aa836b09c1 0x7261ea86510391) (w 0x135a303c1250c79 0xc5c26883130406 0x136c0e484e509ba 0x80e1eb83c88393))) (q (q (w 0x8ec19146658676 0x72633281c88477 0xc8a335c6070059 0xab416a8451050a) (w 0xbf426d83d506f2 0x135c17e8322850b 0x17e40278239062a 0x123426b8239050a)) (q (w 0xcc20483150462 0x19be0a983cc850b 0xcd42d2467187aa 0x102401c83990ce7) (w 0x137426984d10386 0xa1433884e50cca 0x133c0e481df0cd6 0x135a016c02d0cca)))) (q (q (q (w 0xf541bc85b30382 0xb40e0c66909ca 0x6d426784db0cca 0xb41c38202805b) (w 0x7260e1828e805b 0x16bc1e7838902fd 0xf5c1e64285899e 0xb400a828500e6)) (q (w 0x702016c4ad099e 0x7060da84cf09b6 0xc7c142c2f508d9 0x135424680c10713) (w 0xb5426b845105fa 0xf541bc82ad0b66 0x19ae0da84cf09b6 0xa14338c04f063d))) (q (q (w 0x135424684d70bf2 0x19d617e8317062a 0x12321c4c2fd0711 0x19de18984d7009e) (w 0x19ce1eb86730791 0x114404682a7037a 0x19dc1c482ad057a 0xb418984d509ae)) (q (w 0x134c0e18672805b 0x139433a84d1005a 0xd8a016c4dd0cd6 0x704016408d8042) (w 0x1664270402d8cca 0xa9e1d2840a8383 0x13721c4c36b06a9 0x62430745a58b4a))))))) (q (q (q (q (q (q (w 0xf241c1840a8c1f 0x4942d7466587ae 0xcb406d825c8cd7 0xb433246738656) (w 0x199619a85a4805b 0x10dc24680450bd1 0xcb419580db0472 0x70426e45e989a2)) (q (w 0x19de11c83b68ceb 0xa922f4c5e908a1 0x134233cc2a3003e 0x19f62d2867b8386) (w 0x19fe119801b0459 0xde2340c58909c9 0x5c11b468389b6 0x1692342c63103aa))) (q (q (w 0x108c0de84250672 0x69c029841f046a 0x91c1248243086e 0x136425584cd0472) (w 0xab415b85e88487 0x19e40ee82a2848f 0x8b433f81de8bd3 0x1a1e163832a83bf)) (q (w 0x1144344c083051d 0x1a361cf81ba8d17 0xb626784db005a 0x9e4347c27d06f1) (w 0x133c26d839f0376 0x104c3314691805a 0xe9433b81de8cc7 0x6ec136866309a2)))) (q (q (q (w 0x1a44272836b073e 0x133c26d84e10826 0x135c26e802d0736 0x1a4e0e1828a8d23) (w 0xb413e82790d05 0xedc12184e08d07 0x198c2688205002a 0x104c34184e506d6)) (q (w 0xdf41df84ad09c2 0x9bc13b83850736 0x136c26782130376 0x135c34884dd005a) (w 0x9de05d83208487 0xcaa1c2c3a503bd 0x6ec341c21b0432 0x1a5613682c70d23))) (q (q (w 0x86419582ad0515 0x190426982610436 0x16cc3474697874a 0x19ec34b468f8376) (w 0x1a4a33dc4d3074a 0x19ec0ef84d10c82 0x86c10c832b055a 0x134c130868f0426)) (q (w 0x133c01682430d2a 0x1392320c4dd09b6 0x19a419582ad0b62 0x90c10c821b09ca) (w 0x19ee26e864109c2 0x6ec13c827b0655 0x90c33d84db099e 0x13841b58677005a))))) (q (q (q (q (w 0x190427286690736 0x9b4346424389ba 0x190601684cf09b6 0x17e41b5841307c9) (w 0x9e413e837909ca 0x136c320839f0376 0x138426e802d099e 0xccc06d84368c83)) (q (w 0xc5426882390cda 0xa2c15b8451076e 0x9e413d84e506d6 0x136c1cf81bb0d1e) (w 0xb4130839b099e 0x13440e184e105fa 0x135c18984d3062a 0x90e26e82430c82))) (q (q (w 0x19a4272839f0d1d 0x136c32084d70486 0x102a121c02d099e 0x19a612186418746) (w 0xdc4336c10f06c5 0xdc407d83628cef 0x6ec13c86528cf7 0x69a347c39f07a6)) (q (w 0x1a3c016441d883a 0x1a3e25684db099e 0xd841b1802103b5 0xd842d083668d2b) (w 0x134c2fc828a8b43 0x98417f86690536 0x1a3c2d081bd005a 0x136c121833b0746)))) (q (q (q (w 0xa54348469789aa 0x133c26d829b04da 0x4641bd402d805a 0xb433483150d2a) (w 0xe8c34785a1099e 0x135c26d82430676 0xbcc18e402d8d2e 0xbfc01683d307f2)) (q (w 0x8f426785e9055a 0x90e1d284e109a2 0xbcc23680cb063d 0x90c20546698c86) (w 0xa9c2f4424389aa 0x133c12184d7058e 0xab405d831e8487 0x190c1bc82f308da))) (q (q (w 0xc4c26b848d07a6 0x136c016824305fa 0x135c2de86428487 0x1a3e26784db0826) (w 0x1a4611e83010639 0xe942e1820103bd 0x1a4426841df8376 0xbe4156838509ae)) (q (w 0xde41798211042e 0x133c0dd83d30c86 0x1a3c12184d309b6 0xe52121c02d09c2) (w 0x190c1e6821102f6 0xb4121840907a6 0x90e26d84cf0376 0xa8c155808f05c1)))))) (q (q (q (q (q (w 0x1a5e20f81a68d23 0xd5234cc5a509c9 0x94402d469b8386 0xd540de822d046e) (w 0x1a141ca8391066a 0x6ec01683a50402 0xf2202dc4db099e 0xdac20683350cae)) (q (w 0x1832128c4e109ba 0x103418e859905e6 0x17a411e82ad0b33 0x135c17f805b09a2) (w 0x13941b584cf005a 0x16e26e84e10486 0xf7a342c0c9031d 0xf4415385e9055a))) (q (q (w 0xb402d85bd07f2 0xdac20684db099e 0x1374270824309ca 0x70c12885a480b7) (w 0x17e4153825189a2 0x169626984e509ba 0x1a761b5840d07bd 0x9642c4469f89ca)) (q (w 0x1a7c156832b0472 0xfe41e884e5081a 0x16c2d284d70b7a 0x6ec26e802d09aa) (w 0x138412184db099e 0x4a6094839c80b7 0xedc1de82bb0572 0x103426c84cd0b32)))) (q (q (q (w 0x82c270823d06d6 0x135c268837d09ba 0xbf42728313062e 0x195c0bd83cc873b) (w 0xdac2068201072a 0x13742fc82510812 0xe7426984e509c2 0x109419c835484a3)) (q (w 0xabc0d3841f0846 0xfe41e8869d056a 0xc5426881c30b7a 0x12ac266825109ae) (w 0x82c1be83bf09b2 0x137427084e506d6 0x90c02d839d09a6 0xb426d84cf0376))) (q (q (w 0xd64085836c80b7 0x114111410b86aa 0x90e0228224834f 0x12b4321827f0ca5) (w 0x16c1ea802d09b6 0x17a42fc81c084a3 0x139426e84cf054e 0x16c14083d104a2)) (q (w 0xe9433283908383 0xa8c2f481bd0452 0xf7a114c32b099e 0x1384228836b056e) (w 0x134c20583a50ce6 0xb40e084d70452 0x137412884e5036a 0x16c141828107a2))))) (q (q (q (q (w 0x16c13f83f88383 0x1a6a114c02d0382 0x1384269836d86d6 0x133c1d284d10bd2) (w 0xcd412884e509ba 0x102c11481c10792 0xe4401e82068383 0xbdc1fc42298726)) (q (w 0x135c1efc3d7073b 0x19941e4441f881e 0x139426884dd0386 0xbcc33844ab89a6) (w 0x135c2fc841f07f2 0xbf42558315091a 0x944272841f0382 0x1372255c02d00b6))) (q (q (w 0xc5411483350cfa 0x12b620484e5099e 0x12b426b85f90ce9 0x6d426984ab07a2) (w 0x944272841f0382 0x11b2255c02d00b6 0x8f41fc82f304ee 0x1234272841f09c2)) (q (w 0xc5c26b84d107ae 0x70417e84ab0626 0x16c12884e5083e 0x16f41fc405b805a) (w 0xcec0bd83ce8383 0x16e016805b0bbe 0x702128c1d30545 0x136c267802d078a)))) (q (q (q (w 0x91c1f2427780b6 0x16f432184e506d6 0x133c26d84d30386 0x138420484dd005a) (w 0xe9426884d50612 0x9b417c81ba848f 0x16c12384db099e 0xb1c33a84e4878b)) (q (w 0xf1c0e0441f855a 0x1a021e3c4db099e 0xcac11c82590c86 0x107c270840909ba) (w 0xf141e383cb07a2 0x136c123826d0376 0x9dc02d802d099e 0x1a3c20684e4848f))) (q (q (w 0x91e01684e1048e 0x1f213bc1a5067d 0x3a419e406b80d6 0x4160718104867b) (w 0xf6a139c1a304e5 0x3a41a0433f869e 0x7860cf81e08683 0x9d20edc19f03b5)) (q (w 0x39409342758346 0x81e0d08206824f 0x772084c0e30211 0x68410441dd833e) (w 0xe861a683a08413 0xdea1bbc34b06ed 0x3a420c437b8696 0xf1e20a864c878b)))))))) (q (q (q (q (q (q (q (w 0xce21edc3130d0d 0xc5c31840e181c2 0x106618986248673 0x16a21f1c40f07c5) (w 0xc542dd441f8826 0x12ae209864488db 0x193a256c301051d 0x105c18f45998332)) (q (w 0x16a618183228b4b 0x90a000c19b0001 0x103c32d42438622 0x189615986608b77) (w 0x1072318c4110325 0x108c34b441d8856 0x38e07180148847 0x52074c0e90029))) (q (q (w 0x39c00a40e581ca 0x10ae259801481cf 0x52245c48b0029 0x131c00a44b3897e) (w 0x13162628014897f 0x52260c4c10029 0x1c0774015886a 0x3600680ee800f)) (q (w 0x3ba008c01101dd 0x67407040ef896a 0x69419e40e18686 0xd061a48340867b) (w 0x3a21a1c3490789 0x65421540e9834a 0xf1629380ee832b 0x12ca215c4950915)))) (q (q (q (w 0x14d425f44358a56 0x12ce29984c48917 0x5225ac52f0981 0x10342c44015887a) (w 0x6ec13e81c0887b 0x136c267802d00b6 0xda41f48698897f 0xcd41458355055a)) (q (w 0x137402d82610796 0xad415784228983 0x91e123840a855f 0xc4c26983150cf9) (w 0x109407042b589ba 0x138434e82af056a 0xc4c26984cd09b2 0xf441e984e509ba))) (q (q (w 0x82c1be83bf0982 0x6d4139807705fa 0x13440e1805b097e 0x91c18984d3062a) (w 0x91e32080e189ba 0x76c1b381110021 0x81c0da8273000a 0x91c18983150d2a)) (q (w 0x177c1d18391007a 0xb402d80e10676 0xf2a070c4db099e 0x1c073424780ee) (w 0x91c13942af801a 0xc2c24642478792 0xfbc20382b589aa 0x38607084df09aa))))) (q (q (q (q (w 0xba2212c3ef080d 0x1c431b42e983fa 0x17b407044bf800a 0x13060fe82f081c3) (w 0x13161e5827d079d 0x9ca1cec3a10739 0x9040d344c780e2 0x136608c837a834f)) (q (w 0x17c2293c42509bd 0x14d60068011000e 0x5e22c4c39b0c69 0x106a2efc63901f6) (w 0x9c4155441b829e 0x18d620a84ca8be3 0x1662070c4e101c2 0xcd41e0426b84d6))) (q (q (w 0x19161cd83b68c6f 0xfb4203464d87f2 0x194e2d884dc8c9f 0x1a4a32bc69309b9) (w 0x7f4110466184ce 0x138c32784d48ccb 0x19c618a82a689c7 0xf64339c3a107f1)) (q (w 0x12fe03b84be8ceb 0x14d219fc33f07f1 0x9fc31f453589b6 0x1c413a463f867e) (w 0x8a233ec2a90546 0xe8c2cb4681835e 0x1a1e19d83908b2f 0x9b41e4468f8746)))) (q (q (q (w 0x854031469387ae 0xef41068128842b 0xa8a094c36b076e 0x7b41b1420d839e) (w 0x8f4191469786ce 0x1a6e1fa83cc8d33 0xcec34382110451 0x7460e881ba8453)) (q (w 0xbea333c6670919 0x1a2a343c1af0362 0x195a345c2ad05b2 0x165c26e465784c2) (w 0x8940fe81c309be 0x7a421b80450446 0x1a7e11c825b03e6 0x1a860d881e90cf9))) (q (q (w 0x1a8e0d881cf0cf9 0x7a42cb843d09b9 0x38411c81f304b6 0x194c27046a589c2) (w 0x7d42cb86528d4f 0x1a9419882ad03d6 0x139420383ef09be 0x135c27180e109aa)) (q (w 0x382329c4e10cce 0x70c345469f8d3e 0x7ac0fa859709ba 0x1a7c199468b81c2) (w 0x1a961f882468d3f 0x1a9a354c2290676 0xdda353c451056e 0x90421e43778232)))))) (q (q (q (q (q (w 0x1ac34d4437886e 0x1400f8273014a 0x6c401381f703c2 0xddc19384370d4e) (w 0x6c420486a909ba 0x1a2c34f84cf043e 0xfbc272848d09be 0x134c27084d5080e)) (q (w 0x138c07086530626 0x88a035c66709ae 0x185c0c941e183fa 0x132c302806a86ef) (w 0x10de11e832080d7 0xb2e16582c10375 0x13961b081eb0d29 0xb5616e82d50375))) (q (q (w 0x1322302c15102d1 0x99413544c9810a 0x139414a805a84d7 0x165c19d83a303d6) (w 0x8a43214295899e 0x133c1d1836f005a 0x194e06b85a489cb 0xb3c1cf866908a1)) (q (w 0x135c26d84cf0596 0x133e271806b055a 0x7d4272865700b5 0x136e26982ad043e) (w 0xb7422881530991 0x12b4130805b079a 0x13740e182ad0516 0x135c10f84db052a)))) (q (q (q (w 0x134c271806b07a6 0x16e26a8527099e 0x14d2145c2fb0c85 0x16c14ac3d30c92) (w 0x64a02dc06b09c6 0xb5c14a42dd8166 0x16c03584e301c2 0x16c15384d080b7)) (q (w 0xea40e9836080d7 0x132610081ba895b 0x133e0ea85a30551 0x134e0d883d906f1) (w 0xcfa26dc6750375 0x19f219fc1bb073e 0x18aa26ec1b10396 0x109426a44e58422))) (q (q (w 0x149a035c06b09be 0x24415244df874a 0x8041c2452784e2 0xa542fc4385835e) (w 0x134418b831f055a 0x135c03584e300b6 0x13e26b848d009e 0x1ae08181d706c9)) (q (w 0xc5c154807104a1 0x7d42d0429583a6 0xa1426b44e386c2 0x102a027c4d5009e) (w 0x99c1464285862e 0x13442f0804e89af 0x9c4151404f80b6 0x20c26b45358396))))) (q (q (q (q (w 0xcfe2de833e8b47 0x16c26884df009d 0x16f2027c63509aa 0x16e198832f05ae) (w 0xd5a027c04f09c1 0xcec2d044d5866a 0x7403880e289bf 0x17e60a0863089c3)) (q (w 0x5fa318c2f50641 0x2e40c846358242 0xa0413c83c88caf 0x9ca334c33b0ccf) (w 0x42409d467584f2 0x3dc1b141098c22 0x131e13c84c68c23 0xe641c98213040d))) (q (q (w 0x61420b84068d17 0x1a7e07b81348d37 0x8ba353c1fd05dd 0xef2354c1d500a6) (w 0xea430f46ab828a 0xa8c27082a88d5b 0x1826304836689c3 0xa94357c1eb03b9)) (q (w 0x38c09d46b18556 0x44408246b381ca 0xaa2082c36106ce 0x7560ea833904f2) (w 0x17f235ac1410ad5 0x7641b345fd8752 0x1ae60fa83648d6f 0xa9a35dc1d306cd)))) (q (q (q (w 0x12b42b746bd85fa 0xaa2256c3490696 0x4ba2b7c1f503da 0x19240b946bf808e) (w 0xa9400d86ae8d83 0x6c1b346af8556 0x3cc2b340198032 0x2ac03c80ae8d87)) (q (w 0x2ae1e9865e80f3 0xfe4108817b072d 0xb2c12346c5873e 0xf2c1e486c50346) (w 0x5ca363c66707a6 0xd34123828b0592 0x1b1433386c701da 0xaba145c3d30796))) (q (q (w 0xa2c32483e90696 0xf2c1e481a300ee 0x84c1cc407787a6 0x90435542138726) (w 0x904121428b882a 0x11c02584328593 0x17ae2f5804e8d8b 0x139a363c1c30449)) (q (w 0x13ca2cdc59b0bb2 0x104c34c45d98d86 0x1b0e0a085b68d33 0x10ea364c0870519) (w 0x1b2e2838491018a 0x1242366c1410a01 0x122a367c5010096 0x1b462bb800d000e))))))) (q (q (q (q (q (q (w 0x12ea369c49f0021 0x3236ac00d000e 0x1a36bc42b093e 0x1b4e36986d7093e) (w 0xd241a781b9048d 0x16ac0c285ca8daf 0x16ac0b586d28b57 0x3400884b08b97)) (q (w 0x61436cc50b000e 0x172e2d5816b0b96 0x78236dc23f0641 0x140a0f0c405047e) (w 0x76a36ec50504ce 0xcec1b346df8d2e 0x14340e185028dc3 0x1b9619d83628dc7))) (q (q (w 0x1b9e089810f0269 0x4ca374c27b04e5 0x1522375c113021e 0x5a211fc23f0492) (w 0x16ec288424981c6 0x1bbe1a183ca8ddb 0x5a2378c3ab0815 0xe9c34546f381fe)) (q (w 0x7fc0fd80008deb 0x7fe09086f48003 0xe62214c3a70851 0x48437346f58242) (w 0x1be6189849c8def 0x1bee15286790129 0x1bf612c825b0375 0x1bfe00b801d0271)))) (q (q (q (w 0x5041dc47018812 0x129c1f6849a8773 0xc6c18286528e07 0x7d40f585968ca7) (w 0x8041cf868e83eb 0x81433583988e0b 0xe8c24a826f0856 0x6ec101833b098a)) (q (w 0x12540eb81cd0e0a 0xd8a101c33b093e 0x136434a426f8232 0x76c002827289b3) (w 0x764138842a8e0b 0x1c1c34087048e0f 0xf40bd83cf098a 0xcec1d184950716))) (q (q (w 0x1b14113438b8406 0x7e4305803100ca 0x43407b848d040e 0x7bc34b82cd0da6) (w 0x125c0de81e9039e 0xe8c1c582130406 0x1a4c0ed40318676 0xc40dd82070006)) (q (w 0x127c24a838b0426 0xc6101833b0746 0x9ba032c33b0d25 0x4941cc41ef81f6) (w 0x1254032868c859b 0x1364018868f093e 0x80c19d83a3092a 0x1a5c08786d28063))))) (q (q (q (q (w 0xc619d83a30062 0xe8c03b867b0da5 0x1b4a018c0310676 0xcec1d183670222) (w 0x1da018c0310b2e 0x15411940658676 0x8c2101c31504ae 0xdea117c22f0812)) (q (w 0xadc22f423183e6 0xacc2b642338562 0x116a119c23308d2 0x102a1c5c551057a) (w 0x6d412e44d9874e 0xe2c2aa425d8362 0x174c25c42338466 0x1546048842a8717))) (q (q (w 0x140a018c031094d 0x12722e9c4ef0302 0x16b62d6843301b2 0xb7a33dc0bb0489) (w 0xd02340c1af036a 0x6941a14341834a 0xa5e14b84c68687 0x189a263c3a70bb5)) (q (w 0x16b436545db862e 0x13960d084e48b5b 0x942101c3ad0405 0xc5c3544251862e) (w 0xabe00882ae8c4f 0x1b220eac31703a9 0xc1c26b46a9861e 0x135e1d5869e860f)))) (q (q (q (w 0x1bca34fc3a90d75 0xc2431946bb8126 0x7c60f886a08c67 0x133a330c3090cc1) (w 0xc5c26e44cf862e 0x10de209843689bb 0x18921dcc40d0771 0x6e426943018602)) (q (w 0x4261d6810889a7 0x77a312c1810b4d 0xc440d341df862a 0x168e18585a2834f) (w 0x1a22350c1810325 0xc340e4430f861e 0x1b160c185a68d13 0x26604c80050135))) (q (q (w 0xe441c9803d040d 0xabe1e282ae8137 0x10da29ac3170a69 0xc0c34c44378606) (w 0x189620a86248d33 0x8a2364c3090849 0xe8c26f42298746 0x1b2e20a86c489bf)) (q (w 0x101a094c40d0251 0x2340ed46f3830a 0xaa2046c5970676 0x1d41e741dd83ba) (w 0xd8c34b837a8e0b 0x72620281c886c7 0x16fa383c017012d 0x90429f45bf862e)))))) (q (q (q (q (q (w 0x15c21547098886 0xeb42f0470b80b2 0x143431d85148e1b 0x1ace00886b28e1f) (w 0x72236fc6df06cd 0x1405641c9856e 0x3400880e88e23 0x38a389c349000e)) (q (w 0xf1400687158022 0x1c6606883208e2f 0x4ea38dc4370949 0xcc215471d80a2) (w 0x5a40bf801700da 0x5b42ff84a88e3f 0x12641e683d10da6 0x1bfc215809100e2))) (q (q (w 0x16ac1ff81530c72 0x172c22685ed023e 0x9be13786d28bff 0x126415b83070935) (w 0x1134302809100fe 0x17fc2d584a70b96 0x198424d47218952 0x196424e4723892e)) (q (w 0xffc13082ab0626 0x10cc06983c3080a 0x1c2c00d8051092e 0x3fc35d8139029e) (w 0x1244201842b0dfe 0x172c22685ed023e 0x3d436943c38b56 0x17b42d585ff0cb3)))) (q (q (q (w 0x16ac32c85ec8bff 0xaf437c82a88e4b 0xf0c37f801b055a 0x113425487210856) (w 0x9bc25085f30b96 0x47c39283410272 0xf0e1df85ed0242 0xf0c37cc16d0da5)) (q (w 0x1c2c39143c38b56 0x1be42548721056e 0x16ac09c826f0942 0xefc1a085cb089a) (w 0xf0c24c85ed0242 0x9be2f685ab0cb2 0xaac2eb81eb0c55 0x1c7c09943c3854a))) (q (q (w 0x17fc13784a68baf 0x17b4089810f026a 0x72424c426f8da6 0x126430a86ae8393) (w 0x59425385f306da 0x175c099814f02a6 0x1024089810f0806 0x12841d68497074e)) (q (w 0x12940b684a90756 0x4ce36985ed04de 0x1fc0e486bb0aa1 0x4cc08f817b02d2) (w 0xeac1d684a1092e 0x5b42f684a904de 0x172c22686d3021e 0x1b40bf41338b56))))) (q (q (q (q (w 0x9be1d383988393 0x10a41b6c3a70c15 0x129e1d485e08733 0x1c4a2a8c6e70e25) (w 0x4422745d782da 0x11840038461001a 0x3400384b48bc3 0x39225ac5710022)) (q (w 0x12da2f9c011000e 0x150c008800d000e 0x151407984ec8bff 0x21c040845a8c2b) (w 0x18ae207840688b7 0x3400880070979 0x33c065842e897b 0xc241858496819f))) (q (q (w 0x114c04184ee8cb3 0x304221445b88b6 0x159425e40bd817a 0x13be00886d0897b) (w 0x13ee27d80f30af9 0x57a2b2c311044d 0x5040c6457d810e 0xd5c1e8841a8d5f)) (q (w 0x63a0adc3e102b6 0x1ad42fb441b817e 0x1b46025853e8d6b 0x1b0a2fbc04b0bed) (w 0x61409946f98172 0x1c2e0c581328dff 0xd2e1a7834b07d1 0x186630c81430a21)))) (q (q (q (w 0x161a0a4c1130291 0x140238fc4150822 0x1bc15247218dfe 0xd0c1c6812680df) (w 0x47432283928e47 0x12fe25f82728e4b 0x4da11dc2bb0475 0x6436f41238246)) (q (w 0xc5412b83308033 0x1b7e0fe837e8577 0x1c9e1e784c504e5 0x64a394c4150aa5) (w 0xb4c37e472b882a 0x18a2169c32d065e 0xd0c2054629881a 0x1cbe07986be8e5b))) (q (q (w 0xb4a398c45b0931 0x2e424c42d381b6 0x1c00682488e67 0x92615783c50022) (w 0x4e202ac0550631 0x66c148473580b2 0xb8c200419b832e 0xab43544401863e)) (q (w 0x163e0e1858e8e6f 0x112238ec1210e39 0x8fe11f843f047a 0x11321b8c37106c9) (w 0x1ce6143845b010a 0x17ce1e2800d0be5 0x91a39dc5a709f1 0x34056473d87a6))))))))) (q (q (q (q (q (q (q (q (w 0xfbc2c0473f8022 0x684264458187da 0x104c28844c98722 0x15aa3a0c4170827) (w 0x1d042838743882a 0x1d1e0b582488e8b 0x15aa3a4c3ef0ad1 0x15dc277474b8b4e)) (q (w 0x14f41f7854689df 0x6e417d85c68e9b 0x63c36c474f836e 0x1d4e21b85108ea3) (w 0x1d5624280a90abd 0x1d5e2c685a70891 0x1d662af864f0b09 0x1d6e2f9873f02fd))) (q (q (w 0xd823aec04b025d 0x1b0a3afc1a5033e 0x9123b0c0c7082e 0xfac2b04245855a) (w 0x1c4a1f5c5810aba 0xc388455d82d6 0x1c46157875a8ac3 0x31c20b84010d35)) (q (w 0x105c0c2818e8d37 0x1d0c379475b818e 0x1d2c02746f38eb6 0x1d6c37983fb030a) (w 0x1bcc05c847c8de7 0x108412646f38eb6 0x102408c866c849b 0xcec07e86b68843)))) (q (q (q (w 0x102400c466d8812 0x1a2e204868a8033 0x9ae177826b05d9 0x1ade2bf83ef0abd) (w 0x11aa3a1c3ef0945 0x105c0c7874b81a2 0x105e379848d0306 0x12ca246c1830321)) (q (w 0x1d8e00680070022 0x12723b2c0d108ed 0x141220bc6f3082e 0x166c2034425884a) (w 0x1d9e1f785048de7 0x1322212c4250a1d 0x11c2264c1bb073e 0xac420087698176))) (q (q (w 0x141c03b876b8a2a 0x144c2738491010e 0x19223b6c50507da 0x11c436c80bb048a) (w 0x1442122c50507a6 0x14541ab876f86d6 0x1db419a824506af 0x141c28283ed0a26)) (q (w 0x139c28680f30922 0x1c940984245880e 0x1454288823d06d6 0x1434079840900ee) (w 0xfb4289850109ce 0x192436c41318a0a 0xcd41ab82cf07a6 0x14141f685130262))))) (q (q (q (q (w 0x91428183170d9e 0x139c28680f30a0e 0x132c2cd8425080e 0x105c2838413082e) (w 0x105c2cd84248263 0xd5e1f68504848b 0x6ec1e7866b0425 0x19b408281cf0536)) (q (w 0x102418c86930db2 0x144c19d84ff0a16 0x4c420b86f306ae 0x1943b5429b848a) (w 0x21c28283ed0a26 0x101c27383170a06 0x91414d859b0922 0x104c20b85070262))) (q (q (w 0x1442098c4170a0e 0x5ac36c4245847a 0x69a098c4170262 0x4439341a783fa) (w 0xfbc2b1429b855e 0xabc39344138b06 0x109611e8630882f 0x126a265c62b0a99)) (q (w 0x35c288462b8e86 0x30422a466b88ce 0x35c226466d818e 0x1a6c2af46f3818e) (w 0xacc200469b8aa6 0x140c200c083080e 0x141424884550cda 0x1c2c18d812b0262)))) (q (q (q (w 0x1c4c20b4725862e 0x4436a44178022 0x1134065846a8dab 0x15d43b140cb8cda) (w 0x116415e854c8e87 0x1a9e1f786a68ec7 0x141236ac5590da9 0x19b423882450c62)) (q (w 0x4c439284910a02 0x10c2122c31b0256 0x33e067844b01aa 0xc3a06ac2af0bb9) (w 0xa7c1b345dd8386 0x24c074463182ce 0x1a7424047258122 0x138c35185a08903))) (q (q (w 0xd461a881d3095a 0x74c128827d0cf9 0x138e0e982a8895b 0x341e280070e29) (w 0x158c21284888e2b 0xb82212c54d0b0e 0xa9615282ab03d6 0x1092155c71b092d)) (q (w 0xc543904425854e 0x4c617e81308e37 0x1ce230cc12b0c31 0xc34363472182b2) (w 0x19961848664861b 0x2321c2c1ab0709 0x60420d408d8746 0x1b1e20a85a68837)))))) (q (q (q (q (q (w 0x8ea2a8c3430aa1 0x60c2c6423b8606 0x163617f867a8607 0x12b22fcc1870bf1) (w 0x60c0c644ad862e 0x19ee18884068307 0xd42135c3ed04d5 0xbfc3274351862e)) (q (w 0x15f60c4857c85ff 0x1c7211dc40f0475 0xc24353471d874e 0xe761eb839c8d4f) (w 0x19ea350c4110d41 0xc24135418b8316 0x110417a843084d7 0x1ce60de81f68613))) (q (q (w 0xc323b5c1a30791 0x66c28d430d8482 0x3d41d385d48337 0x4041d583628edb) (w 0x67c0d686908ee3 0xd461d48350835b 0x1282106c20d0375 0x1a4625284a90d3a)) (q (w 0x161c2a982b10ad5 0x167e19a859e8d3b 0x6b60d481a30359 0xa92091c04d0245) (w 0x55404883cd0502 0x18e2140c2710a4e 0x1bfc28842a5820e 0x41e08386048a4f)))) (q (q (q (w 0x14321c5c08f0715 0xcf439345b18b62 0xaf42e584548ee7 0x1bac39f45b18b62) (w 0x54c08f817f0066 0x149c37f85b08e7f 0x11c42c685048a4f 0x143432d84548b63)) (q (w 0x144c17f85048cb7 0x16c424842ff854a 0x140c04782fe8b63 0x149c32d85b10562) (w 0x149c365804e85ff 0x54c39345b185fe 0x1d2e063874a8cb7 0x121217fc2ff0b62))) (q (q (w 0x164c252855f0b1a 0x12922c9c2ff0636 0x1fc047869d0d36 0x1d622d8c5110636) (w 0x149c2c985b1054a 0x1da424842ff85fe 0x3d41a6800c8b27 0x47c1d383990726)) (q (w 0x54c13b840707d6 0xbfc293811f02fe 0x149e29384068733 0x9ba2d8c26d0799) (w 0xec39f83eb04ee 0x197c2c0469b8072 0xd241a7855904de 0x149c01c803b0d36))))) (q (q (q (q (w 0x181201cc39905fe 0xe2c227426f8122 0x4840a8817e8717 0xfb432d848a8733) (w 0x5e2245c0e90976 0x6b41c580eb013e 0x6b6245809f850e 0xd3c30280f50be5)) (q (w 0xfac325865f00e2 0x5441cc817f067a 0xbfc18d8527035a 0xc6c0d6438b8072) (w 0xd343738010835b 0xfac1d381210726 0x1cb4325401184ee 0x149c0d680750022))) (q (q (w 0x4617f80390716 0x140201cc74b0b25 0x6b628785050982 0x101c28a81850951) (w 0x109420942ff8022 0x12a217fc01105fe 0x4428a82ff018e 0x6c413c81dc8023)) (q (w 0x1402063c6b104ea 0x27c25c41dd8dc6 0x1ce0398704813f 0x36606c80d7085d) (w 0x196424d83110a79 0xbfe36584a484f3 0x4e409d81130be5 0xe942e1867e8623)))) (q (q (q (w 0xe2e004830505fa 0x19e4154826d03a1 0x2418282fd0c5e 0x156c18584a083a3) (w 0x1aec2b086008727 0xce413a800302a6 0x24c13c81d5000a 0xc2c2ac43998a9e)) (q (w 0x9d419c4425893e 0xe2a0eac00503aa 0x702100c1b50402 0x9e213ac1af073e) (w 0x153c04981d10402 0x9e20e8c4250732 0x153c04981d103aa 0x10ac18584ba83a3))) (q (q (w 0xbf41fa832a8403 0xd3c14b85c3060a 0xc141e583cf098a 0x244100800f04f2) (w 0xa5e19e81d10a9e 0xce62af830b0949 0x9e43388165052d 0xf5c2d84297860a)) (q (w 0xe661d682a48717 0xc1417e85bd0655 0x102c0e8839887af 0xf3a14bc2fd052e) (w 0x9e20aac15504e2 0x7440834297852e 0xc1413c80910e1a 0x41e0e882010a9e))))))) (q (q (q (q (q (q (w 0xcbc05986cb0c41 0x3c17e82bf0b86 0xad42128339020e 0xc142a782790e1a) (w 0x8e412b843c83a3 0xe4c17e81d10656 0xc1413c870d0672 0xb1426e41d18bde)) (q (w 0x3c2de81d0865f 0x9e41978425020e 0x74618282970a9e 0xc1426985c307ad) (w 0x3c0e882c70733 0x9e41978425020e 0x41e14b83050a9e 0x7460d1819f0545))) (q (q (w 0x80600780130401 0x1682083c6ad020d 0x1a7a0d4c1a9033e 0x74c14a84e101d2) (w 0x3a439285f0852f 0x86431f432f8682 0x18c21ebc2c70c5e 0x9e221ec2510752)) (q (w 0x64c3104107820e 0x123c18584f08917 0x50c245430b820e 0xff400b829700ae) (w 0x74c15481d1080a 0x2cc2a782fd04f2 0x7405080948287 0x74c14a869f0552)))) (q (q (q (w 0xb1c13c810705fa 0x9e2083c54f060a 0xd041a841d38d5a 0xe4c30d8338852b) (w 0xbf419582ad052a 0x17bc18282790a9e 0x8060048200852b 0x153c18283db0529)) (q (w 0xff430e8672852b 0xd441c9836b049e 0xce42f783410a9e 0xa5e13c8305052a) (w 0x11b414b81070731 0xa54129824f0c5e 0x109413c854f0682 0xcfa083c201060a))) (q (q (w 0xf6c19582bf058a 0x176a14ac30505fa 0x12b41fc83870286 0x11b419c825706a2) (w 0x153c083829507ae 0x9e418284250402 0xdac1fe864c8287 0xce42f781430726)) (q (w 0x109410082950472 0xdac30e854f020e 0xff42f781430726 0x74c1cc41438672) (w 0xa5412983d70286 0x9e42128201020e 0x1cc2083c3050a9e 0x186c1c941438e42))))) (q (q (q (q (w 0x17bc156833903a6 0xcac2a7830507b6 0x170a0e9c30505fa 0xc140e9824f073a) (w 0x41c100842504f2 0x16f2083c2790d7a 0xab41f241d38396 0x106403f815e852b)) (q (w 0xe4c15a80f30b7a 0x101430f83a9075a 0x109413c8107060a 0x41e2a782010616) (w 0x806108821b0721 0x38e07180eb06c5 0x10ba13cc3d30d81 0x18bc23642978b2a))) (q (q (w 0x42608f8108856b 0xafe2ba85330375 0x101a03ec07d0149 0x5c15440a5820e) (w 0x2e421842fd8036 0x16dc28243058186 0x2f424e430b8936 0xc8205ec0cf08be)) (q (w 0x2e423d4321820e 0x2d424843398936 0x120a19fc47108aa 0x112a1a8c4a30172) (w 0x41c18f4387817e 0xe6608386da8727 0x36422f80d30885 0x3662fa820c81a7)))) (q (q (q (w 0xde20e3c1c70b31 0x2e41c3420d8696 0xbb608382ec86f3 0x96e12d80db0661) (w 0x140424b80c3087d 0x1404208854c870f 0x179438f851087af 0x11f405c849c87fb)) (q (w 0x1dc201cc0390a0e 0xc4c098816b0e26 0x86c34982fa880b 0x1b02212c2290676) (w 0x16c05083cb02ca 0xdbc0f9856f067a 0xf4c1f4834b0b7a 0xaa400e810488fb))) (q (q (w 0xe8c19d81cf0d2e 0x12b616285bc8917 0x116225cc7650a01 0x15c225dc5010ca6) (w 0x19aa260c5430d92 0xc7c18e84b9047a 0x124218ec1070e82 0x140428784710c66)) (q (w 0x1134064846a863f 0x101a064c33f06f2 0x18b415241818302 0x3cc21c433f8c72) (w 0x1bc37d4379888a 0x14fc3b184ba80df 0x11162d78600880f 0x12e608180930c71)))))) (q (q (q (q (q (w 0x18e226ec6c90a1d 0x149e33780fb053a 0xdc61d580f706e1 0x13b422c80d70c49) (w 0x153e29f85010a92 0x13b22adc23f0641 0x84426341818302 0x9fc2f445618436)) (q (w 0xa0c337457184f6 0x3cc27c427b84f6 0x35c21b45818af6 0xa0e14186c08b27) (w 0x122a2ccc4110835 0x3141cc448b83ea 0xf5c0c040c5881e 0x606083874d0a02))) (q (q (w 0x15e428584110981 0x18cc25443998ab2 0x143a207c4890b06 0x15fa260c4710c66) (w 0x14122bcc4830df2 0x165422344dd89ba 0x2e42cc846504b6 0x1b2424184a30afe)) (q (w 0xff4207831f0626 0x5142db431f85e6 0x158c2cc845c881f 0x96c2ca8440888f) (w 0x126c2af80b9088e 0xc4c18f847b0a0a 0x16f4256818107fa 0x18cc247431f8732)))) (q (q (q (w 0xc7c278846f09ee 0x6062d5818105e6 0x41c29f874d0995 0x15fc21b8568863f) (w 0xe662f382f30d92 0x1b2424180d10ad1 0x1c62068c5e70732 0x11ec2af8557047a)) (q (w 0x41c2f382f301a2 0x60418f85e709ba 0x122c0dd40d18b56 0xc4c17c834d0de2) (w 0xcec21282290d26 0xdac30a815a8303 0x153427685490a8a 0xafa0adc3fd0a02))) (q (q (w 0xc7e17b82f90b4e 0x185c2bd872f0891 0x57c040846704b6 0x13c2bd84a501e6) (w 0x13ec3ae4399820e 0xe640a085f90952 0x41c162804f0626 0x13c0ad83fd063e)) (q (w 0x3440c0831309b2 0x186435f42c5820e 0x10b4248431f8876 0x3cc18f825b08aa) (w 0x142c28685bd095a 0x1364027815b058a 0x41c06881810626 0xb1439d84e6858b))))) (q (q (q (q (w 0xc4c26c804f07fa 0x127a162c10701a2 0x10ca1ccc47f0172 0x336182846b019a) (w 0xe6425683310dfa 0xc1605982f70626 0x1bf427380f3063d 0x142c28684ad0662)) (q (w 0x56c16280b3060a 0x13640c082f7009e 0x166c08380d10626 0x346068831309b2) (w 0x63a0adc6cb0a91 0x34401c80d10bce 0x14041798752858b 0x34416280390a0e))) (q (q (w 0x80417d40d18b56 0xb1c23e42018d26 0xc1625d853e858b 0x15ac22181a70939) (w 0xc740d3c5570ad2 0x45c0344305860a 0xabc06f8113060a 0x85c10e82ad059e)) (q (w 0x1a4c17d820d036e 0x1bc4205833d0dde 0xb1434383d305e6 0x9fc141430581a2) (w 0x1d04067855a8507 0x153c067c069034e 0x37c0278149022e 0x164c2f04149820e)))) (q (q (q (w 0x1b6425e87430bfe 0xbec10b821d0292 0x34416282f30506 0x1c4c06a41a7860a) (w 0xb3c1a58649058b 0x69e06883d3034e 0xf2419e83710291 0x1c4432482930532)) (q (w 0xa0c17d8217043a 0xc4c3a783d305e6 0xb3c32487108293 0x69c189874f0292) (w 0x5262d580d107a6 0x15bc02d80a10d81 0xb1c2de83e903e6 0x52403b834907a6))) (q (q (w 0x34c24641a781a2 0xc7430c8507078e 0x37c089811700d2 0x1c4c32482ad059e) (w 0x15c417d8217043a 0x166c02781a70d0e 0x6041e982f309b2 0x41c068814900ee)) (q (w 0x192414985b481a7 0x8441ca871102f6 0x10241e982fb07ee 0x9fc10641a78626) (w 0x34c1898687034e 0x5240c080770692 0x197a068c0d107a6 0x16dc24b40d387ea)))))))) (q (q (q (q (q (q (q (w 0xfbc17441498a02 0x15e42514181820e 0x60418541a78a1e 0x1bf430c8149034e) (w 0x324389811703ee 0x9842f685eb011e 0x3641ad83fd0552 0xd0c2de84ad039e)) (q (w 0xbe40698349067a 0x344205827b05e6 0x37c067840681b3 0x34089811702d6) (w 0xbcc14384b9013e 0xbec10e8217036e 0x27e06880d904f6 0x27c067c33d01a5))) (q (q (w 0xd74358409f81a2 0x9c40448155065e 0x27c002800b0502 0x27e068840b01b2) (w 0x18e415087250b41 0x36620481010e7e 0x37e00683f50a4d 0x11142ef80910159)) (q (w 0x12e420280d901be 0x33c18986870e9e 0x152204fc0d1013e 0x71a067c5010d8a) (w 0x1e4175838900f6 0x14442868455015e 0x12bc282851508e2 0x984067818f0a12)))) (q (q (q (w 0x19bc2f685eb0192 0xcfc1fa80a7011e 0x16f4256863d03c6 0x136419a8349071a) (w 0xbcc06985cd0c82 0x41c068809f07fa 0x15ac361849c80f3 0xcfc04980110a0e)) (q (w 0x17b42f583fd05c2 0x1c152407b820e 0xe403d808f02d6 0x109417d81b70ac2) (w 0x27c13d80790d0e 0x3e4152407981a2 0x49438887250c72 0x86c1088561072a))) (q (q (w 0x1d3c100842505f6 0xc4c20480d104f6 0x2aa03cc09f00f2 0x1e606880790bae) (w 0x6940d183f50791 0x41c191407980f2 0x27e083841e80f7 0xa3a053c10705dd)) (q (w 0x41c14840af820e 0x34e083828c81a3 0x88a06cc10705e1 0x41c11240df820e) (w 0x526083822081f3 0x16920aac107044d 0x41c2554181820e 0x71e083864e834f))))) (q (q (q (q (w 0x1002027c107009d 0x41c1224201820e 0x66e083819a8437 0x6b2008c1070021) (w 0x1b9c1244107820e 0x5b400641ad8812 0x8860d2876a843b 0x50e22d8143091d)) (q (w 0x88e273808501a5 0x2ba112c085015d 0xf543244227837a 0x9260e180d0848b) (w 0x44c0f7876d0681 0x4041d58169055e 0x1aec0b682ae83df 0xa0602580f884f7))) (q (q (w 0xa0e001800b012d 0x169a146c31709c5 0xa46201828f87f6 0x159214cc4d9009d) (w 0x9a4199404b8096 0x2c4083426981b6 0x2c6068821f0806 0x1242083c04102a9)) (q (w 0x2c60e1837d0162 0x1442150c2390291 0xacc1c942e1861a 0xbd41ff85cb08aa) (w 0xba607f84288567 0xb861d582e10a19 0x142c18886890b81 0x20c28685ed0e16)))) (q (q (q (w 0xbae24885cb08aa 0x1454177c16d0db1 0x11542d582eb056e 0x1dbc1f242eb8b96) (w 0x3d436c42f187fe 0xbee2d585ed01eb 0x10ec15e81a70a21 0x32c10e804d0a2a)) (q (w 0x5c04784b108aa 0x17b428581ad0276 0x16ac17d826f0812 0x1440f0843a809b) (w 0x39428783110082 0x9bc0268121023e 0x17b427f850b05f6 0xc5c28084090b56))) (q (q (w 0x11c401c82b2809b 0x141c282804d0a06 0x4ee0a881c8809b 0x7260de85b90dc5) (w 0x78604182b7015d 0x5b422a81c90a2a 0x1c6c24885cb0232 0x1b6402683130a06)) (q (w 0x3e2026c5ab0bda 0x13420541c98482 0xace285800c843b 0xaf628182670161) (w 0x16ac2f680f502d1 0x17b4170840a81eb 0x7fc28742e1809a 0x2c628082670162)))))) (q (q (q (q (q (w 0x14428082e10875 0x17b4175804100b2 0x54427f80e702c6 0x13407a86f10b56) (w 0xbc428a41638bda 0x5e40bd86ea85c3 0x9ec07a85ed0b96 0x3d40a884ff01ce)) (q (w 0x140c28585ed0b56 0x27c288427b82c6 0x172c22a82c70a0e 0xab421d82e1055a) (w 0x140c13d82fd00a2 0x39c378850d02c6 0x17b427f80f502a2 0xaf2028c04d0b56))) (q (q (w 0x7bc2868505018e 0xc02685ab0a16 0x17b402b85010016 0xdb2026c51300a2) (w 0x1340f7850f04ee 0x16ac2f680510a16 0x16ac2f6811f0c7a 0x1b62026c0510066)) (q (w 0x14408f804d0dd6 0xcc258404d8bda 0x1340b2813b02fe 0x1c1c17540518b56) (w 0x1340b385cb050e 0x17b410e83ab0b56 0xacc02886ea813f 0x14604984b1023e)))) (q (q (q (w 0x192c038809f0a06 0x8741a185ab009a 0x9bc028409f8bda 0x17b42d5804d02ce) (w 0xa0c058850480a3 0x27c28980510a06 0xeb41d583430a1a 0x17b42e5804d043a)) (q (w 0x14610d8506809b 0x34419a867703b9 0xc5420483fb0782 0x140c133864907a2) (w 0x144c3a285050626 0x140c041864907a6 0x27e3a284910626 0xe6c19a837f0a1d))) (q (q (w 0xf4c12386510002 0x7740e281bf0c86 0xc1c05782610a26 0x12bc28483fb01a6) (w 0x140428283130a06 0xc941688745062a 0x1244041809f055a 0x27e3a283130a06)) (q (w 0xff404f817108a9 0x5bc273409f8db2 0x2c6041808708aa 0x10241fd86370ced) (w 0x31c124857a818f 0x31e0b684f9010e 0x1d0a073c08301a1 0xf242c240f58c92))))) (q (q (q (q (w 0xdfc1838261066a 0x20c2bf81fd01b2 0xb6c2d98467073e 0x12941fd80f5055a) (w 0x152429985750abe 0xe6c1898553062a 0x99c063874282a3 0x5441e883d30b0a)) (q (w 0xc542a4855f094a 0x15fa063c3130aa6 0x7e40fe83350722 0x99c1fd80d90782) (w 0x3661e883d30b0a 0x3641fc832501e9 0x157c2a48553018e 0x1024252875507fa))) (q (q (w 0x10543a283150626 0x774187409f813e 0x3661088206818f 0x3600680070d65) (w 0xdc25984150961 0x1c42678235045a 0xde04f82a30552 0xdc1d2847d0cf9)) (q (w 0xff41a585c30656 0x74c3a2809f03a2 0xd2c3a285c30656 0xde04f81d107fa) (w 0x19241a0843d02e5 0xf64050825104da 0x27c0e8874508da 0xff4269828d0372)))) (q (q (q (w 0xde01b809f054e 0xff401b82c70e89 0x171420a82be806f 0x105428940f58e8a) (w 0x99c2af41518b0a 0x58e36e84150aa6 0x59e3a184150db1 0x6f40a8816301a1)) (q (w 0x74e0fb85e3010a 0x45c08c84f908ce 0xafc3a1816d02e2 0xff401b84150aa6) (w 0x27c19582f905ee 0x74c22a41ef8e8a 0xff40b881170232 0x13fc2de80370a06))) (q (q (w 0x27c3a2832b0a16 0xbbc0f784e702ce 0xe720e9c3fd03de 0x98413381510ca2) (w 0x129c26941ef8e8a 0x74c129824f01ea 0x3d61fe821f0e8a 0x74e1fe82d70e89)) (q (w 0x13fc0dd41f781ea 0x81e15f84150a16 0xff40b3816d0445 0xcf439e815104ce) (w 0x6ac0db82ad03be 0x140c0fb82d1040e 0x105422a8505006e 0xff407a874505b6))))))) (q (q (q (q (q (q (w 0x1292108c745094e 0xcf439e81510b46 0x157c23384a703be 0x6dc0d582110aa6) (w 0x1d1416882db040e 0x3d4156803707fa 0x1054238403783ee 0x10542af40f5890a)) (q (w 0x105424841df8a0a 0x105422a41f7894a 0x1ca4281421188ce 0xf4c33786c08437) (w 0xbb4130816302a2 0x77c1fe82f307f6 0x190c2c4873c843b 0x143420a857a8447))) (q (q (w 0x84404181f6845b 0xff4163821b05b6 0xab413380d30e8a 0x1d141fe82c70436) (w 0x8d41118150846b 0x81c17c82c707f6 0x1d140e983fd05a2 0x1522111c1df03fa)) (q (w 0x8d601b8501082a 0x77c33086410459 0x15fc1cf864302a2 0x86c156809f082a) (w 0xb4410382f9058e 0x88c3a281d307fa 0x168c0fb4249846a 0xe7c32181510a0a)))) (q (q (q (w 0x8d411182490a1e 0x86c108820705f2 0x74c16382db05a2 0x74e156874507fa) (w 0x96c1b780c70421 0x1d1414383fd006e 0x19ca063c09f03a6 0x70410686830c82)) (q (w 0x178c1e980c70b7a 0x74c04f830702a2 0x13fc285874507fa 0x34c00080de818f) (w 0x11412181c5037e 0x1424063843b0482 0xff40588511095e 0x16f412d821c8163))) (q (q (w 0x2a414384ff0a16 0x27c0e9874501ea 0x6fe3248166818f 0xcac103c6fd07b2) (w 0x142c27f80c707fa 0x31e04f81d30e8a 0x59a0dfc1d3037d 0xff406e820d82e2)) (q (w 0x27c0e9832d018e 0xa24176421d8e8a 0xbcc07a80a90592 0x2c4063843b043a) (w 0x13a058c51107f6 0x4741d383b5025a 0x1241cb809b01f2 0x29c135850f03f2))))) (q (q (q (q (w 0x2a41f483f10d4e 0x54413b81bd03da 0x78c351867d01ea 0x16f417b82f900f2) (w 0x27c1ff83fb05e6 0x142c3a281d3006e 0x1444257850909fe 0x2c61fe80b10436)) (q (w 0x372063c1bf07f9 0xf6436c86fd02e2 0x13fc28583fd018e 0x27c0e9832d0656) (w 0x7dc0ef80b10e8a 0x31e10683fc8163 0x10540fe86410afd 0x4b604f81df0162))) (q (q (w 0x37a0dfc09f0de1 0x4b40df804f008e 0x8b4195823907fe 0x2c420a84490386) (w 0x81c3a2809f03a6 0x10542ba853307fa 0x27c0e9832b0162 0x7bc073412d8e8a)) (q (w 0x1bf40fb83d909a6 0x74c19583fd04b2 0xa62073c745013e 0x199407c857f008e) (w 0x4b40738449008f 0x10542ba853307fe 0x74c19582390162 0x8440ef8745013e)))) (q (q (q (w 0xffc02340e7818e 0x27c3a2832b0472 0x2c420a81df03a6 0x11e05884150892) (w 0x15d4299820707f9 0x1d1404f81d30656 0x9e40b68166825b 0x97402381bd0cfa)) (q (w 0x31c0738553025a 0x2c420a83fd006e 0x1d1404f81d30656 0x8b419a810a808f) (w 0xf4c32883c9084e 0x7ec0a88423038a 0x9840b182630002 0x18cc17680a70afe))) (q (q (w 0xfec10d81f70eaa 0x14c426183fd07ba 0x16f40f182f30ae6 0x2c420a85750a66) (w 0x1d1402380f503be 0x107412680f88003 0x29c13581fb0092 0xf0c05080dd00be)) (q (w 0x1d041fd826104ca 0xbcc2b985310986 0x5440ef81e305f2 0x74c17b867d037a) (w 0xdc03c81f100b6 0x27c2ba80010b7a 0x7dc3aa83fd0a66 0x1d1402380b1082a)))))) (q (q (q (q (w 0xfec0fb875505da 0x2c420a81df05e6 0x132000c235008e 0x405240378dfe) (w 0x13cc20d845e808f 0x13a024c0010a0e 0x83c04d405b8b36 0x18341e0409b8722)) (q (w 0xd8204fc54b04ce 0xeea050c69503d2 0xfb404f839b0d9a 0x8641d040a78a96) (w 0x1bf41c386c48163 0xcec05883df0a02 0x15242a18519014e 0xcd411c83d70a7a))) (q (q (w 0xc54189853b064e 0x10fc1c38594814f 0xe6c1ef85010dfa 0xc542a485430a32) (w 0x15f427640b18e36 0x47409a80f10202 0x2c41dd8381027a 0x15243a685470682)) (q (w 0xcd411c83d7092e 0x134420483130a76 0x1c42058c315014e 0xe6c1dd813d09ae) (w 0x4842a583ed013e 0x29c26880b10676 0x14f42a48543066a 0xc541eb83130a76)))) (w 0x53c3270472 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,129),(3,15302197383),(6,8781677106465160364174),(8,74961887318280646809354337),(10,657604719695413264),(12,69823805015486530030190735),(22,8966185102140568354862),(24,129208119345182),(27,63),(28,1835041),(35,999486),(36,1008906382290452511),(37,355825057190502431),(38,524351),(39,11677450286),(40,1008928920667947055),(42,8265145765398272155791),(45,12215238702),(50,1121529913650503862),(53,8781695141206782566535),(55,67103352950441142543343768),(57,133605830647955),(59,1121529913650462902),(60,133605495595214),(61,576514084523606048),(62,65289816399337291370348680),(70,73450914556265487358607560),(76,117659959230615),(77,8781713157805590585550),(79,4908927498280767628940996858536014),(80,589329584920792352575486279874),(82,8590934078),(83,74961924234309888082845774),(85,136905506963639),(87,48384350666774),(94,123155504037921),(98,4464548965584403161105),(100,1245217),(101,10201341985),(102,9664208929),(103,927811897217376288),(104,47834259308566),(105,48384350765078),(106,1121529913180700840),(108,121509860958346),(111,43985767317518),(112,1094498417932353582),(113,614090199095229369017886130310),(114,873792345753075846),(116,124804368777350),(117,873791246241448070),(119,15302418600),(130,71939609680754869359984774),(131,78620383592518),(132,69520872399639042279432326),(145,8781708621766947119243),(147,128654538793098),(148,20106865611006487074551378498111995970),(152,123160269013145),(153,516126),(157,100616723685523),(161,117659959230487),(164,43985767317574),(170,43435675926542),(173,927784408554266656),(192,436899747295928352),(193,70373106647087),(197,576527827814703135),(202,80273610948675),(205,14361845782),(211,508960090112655377),(212,9150657044280147460291),(214,8412719700945518542998),(224,9003074082841747325122),(227,70376462442558),(228,508950193299922958),(232,122060287959235),(234,1089989321216409735),(237,963883583378350214),(238,1035945575864393792),(240,544983388365512729),(250,1094503917571219657),(255,1058470171071864970),(256,316941969865882273801390252057),(257,1013423729169260689),(260,128656552321162),(265,1071985919098724522),(266,62871706699349633019265160),(272,16376553667),(274,396364600662482969),(275,109407313256470),(276,73450951463264434129584322),(279,936862535504150670),(280,136355079921832),(281,1117015867252736089),(285,544988886527975456),(287,113259362132049),(289,360331405596811281),(290,1121529912375287977),(291,1099011914909532372),(293,2028478670243140771177216585777168),(298,8412670175645416308881),(301,8302034751047320412305),(308,564568668108990981562980049041),(313,117661972979858),(314,9003069579242119995586),(315,16242229475),(320,360331405596942367),(322,15973671119),(325,508963937799643153),(327,4538407984628731600928),(328,554004880936001568),(330,119305602539624),(331,376377297995137155585450180632),(333,1094500068944953512),(336,114904267309126),(338,8966153548354129412230),(339,15772401871),(341,927794855726546974),(343,15302287528),(346,68917073721254765286408352),(349,1013428677307007121),(351,116561924391024),(353,8412692696941886718105),(354,136905506980008),(356,508950193300037649),(357,9187505488733838868674),(358,1071985919098699915),(361,68917073752787108832157841),(362,9187505488733100589209),(366,725149913113411632),(372,1058446529491222663),(383,35737282281502),(384,436896997308817433),(385,576496489585704977),(388,79171347521552),(390,4169428079254035374094),(392,1071982067385155726),(400,576514084792041504),(412,6040330273),(414,15705358563),(417,16040878255),(421,16711983320),(424,128649974521889),(427,8255332416),(433,9150657044280012767398),(442,1121530462063894697),(443,6420115526370372075552),(444,8486322008206566809616),(445,136355079848104),(450,71032878404550149388493005),(453,133605092925618),(457,576514084792107040),(460,15368462369),(462,1094503367412719820),(464,15906717900),(476,4464621031976145002543),(482,1597608),(491,136353267327054),(493,1121520017039089872),(495,133606502310101),(497,66528238903321),(501,16242262139),(519,4722875425363813720081),(521,136355146326136),(523,133605965349032),(524,1013428127551529110),(528,127008761438377),(532,129204361674894),(533,80273610948638),(538,1035908187906162790),(539,508960090381475872),(551,684627416971264024),(576,8486047273240564006940),(600,80273610948672),(601,80273610948720),(602,15704850538),(603,927821796849270862),(607,8486466160789045043374),(608,8633490607694869430303),(610,133605831123122),(611,129758144315567),(612,589330491504476598005464105154),(618,124801549918246),(619,1040428282691272873),(620,15772401839),(621,75264266374178837206991042),(623,74962366992199753001402566),(624,67103352950434546278785162),(626,1026942225639629000),(631,16241721458),(637,9150620988537844391975),(666,8966090515553747280019),(680,15235145898),(686,15235211417),(702,47832447107103),(704,1035927977369919527),(709,2287612463763440263185),(710,4722803382067185049629),(711,3800470679781707800623),(712,9150621011627119288416),(715,1094503917638443206),(718,100617260703894),(719,124805777784935),(724,4722803380417381130272),(726,15033565217),(727,1094481374092542086),(729,9187505493132019597506),(731,576496489652813855),(733,544997684231807001),(734,1026944424931295426),(735,14430101679),(736,131396874534958),(737,8412728724089973891266),(739,1876188),(740,9150593984536427307062),(743,133606032556210),(744,16309330098),(745,117659958689855),(746,1071985915743035558),(747,16711966903),(748,8486511180284925698087),(750,3800425643785433899033),(753,136905507012824),(761,15302221992),(763,355810761995763743),(764,4464621008333423632416),(765,123159598211216),(766,8523395675534191083655),(767,13825802318),(769,71939277558301695017074823),(771,1094503914349478027),(772,71939609680754861305946134),(773,1071985919098216587),(775,30239925461017),(776,8781695141208057569449),(777,16376365165),(780,9664077871),(785,8191327264457946112150),(786,508942495712141344),(787,7933036814230610911367),(788,66528239034471),(789,15704481822),(794,129204563075226),(796,133602945056918),(797,4722911480553876881456),(798,133602945089690),(800,15772475614),(801,136905507045596),(802,1067423488015138896),(803,8254922784),(804,136905573990569),(805,133605831098551),(810,66524816064544),(811,4722659250933506236445),(814,1071985919098740941),(815,134156727894199),(817,508966138500882511),(819,133605831155925),(820,1094503917571219669),(822,83569393541151),(823,134156727763127),(824,15772426447),(825,134156123865292),(826,119311374639250),(829,576527827814826015),(832,1008925627905581208),(834,576496490592313369),(835,15034196169),(837,8670987650768647307402),(838,8744815162209313816770),(839,1094504467595583690),(840,1117019159210426398),(841,133605831139541),(843,1071983720075436198),(844,508960090113040416),(846,1117015867252408409),(848,544971292731113504),(850,8966185097194175643860),(851,481935743771074586),(852,396364601467789343),(853,4722875446807511965713),(855,576522879072976943),(858,67703387966041202870181902),(859,15704481904),(860,8781690629910171271334),(866,576522879072854048),(867,508942496181903392),(868,576519582283063358),(869,62126769430560),(871,113253993013263),(872,8265069139324829949967),(873,1376286),(874,1376346),(875,16309330134),(876,1376320),(879,4501492001575336108111),(880,8966189605742276296870),(881,1035945567341568064),(882,8966189605742343676070),(883,130853629149353),(884,121510397894802),(886,544992186270744601),(888,15503966383),(889,83569393803297),(890,1071985919098699951),(891,130857655722153),(894,8412728724089973784721),(896,1004399485672153223),(897,16241352734),(900,8265069165717538734161),(901,516143),(903,74961886894903795305152560),(904,1867944),(905,1859752),(906,15302197415),(907,125355601223814),(909,123710024040511),(910,1058442130840756359),(913,131406874632330),(915,1094498968627724434),(917,508942496181911584),(921,963817603619627037),(922,8781582520977380917383),(923,977328953398583327),(924,8560262142083443261511),(926,1121529913046384852),(927,1094500066058952843),(929,1376368),(931,125356607742102),(932,1053965466362183771),(934,128656685883470),(936,92367567175712),(939,5313238789718943326240),(941,6510092319),(943,130857454854339),(944,508960088569274399),(947,8255266880),(950,1058446529558601897),(953,8966171588593846730898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2840f9842106f5 0x14641898409014e 0xf5c1de40a1862a 0x2842a2836b0472) (w 0x29e18a854d0a92 0xe6c2a58337013d 0x1d342a383b7073a 0xf5c189853b0a7a)) (q (w 0x15141b583270472 0x9642a685490142 0xc542a185190dfa 0x27c322809a813f) (w 0xdac11c83d70812 0x15342a480a10a8a 0x514280409b862a 0x29c04d843f013f))) (q (q (w 0x1bda04dc3150a92 0x1aac28040a78812 0x15141b5823907ae 0x10fc2a685490142) (w 0xe6c1ef40b1862a 0x9dc05886fd076e 0x2842a2836b0136 0x15242a185190472)) (q (w 0x26e18a83d70a9a 0x1a2a050c71b0149 0x48409181350b3e 0x1d34280814109a2) (w 0x1534204836b0142 0x135a058c13d062a 0x50414d84d10242 0xfb42a5833b0a02)))) (q (q (q (w 0x14f42a183130e9a 0x1514052813d062a 0x2c618a871b0162 0xbc0ed81af007d) (w 0xd9403380690036 0x102408c810f022e 0x17fc18a83130136 0x1524058850105ba)) (q (w 0x6e18a871b07ae 0xc5411482f70d49 0x1512063c33b0626 0x17fa00dc3150036) (w 0x6e00d8113062a 0x39e280865708ed 0x1524058863b0035 0x6e18a83d70a9a))) (q (q (w 0x48406c83f70729 0x14040a084d10246 0x2943a680e7027a 0x125c38d85490812) (w 0x13b2058c31507ae 0x20c04384590e8e 0x2bc041c54300fe 0x14ec24b81e703ca)) (q (w 0x191a06cc3150626 0x11640508501017e 0x364125820b04d2 0x150428c831b04c6) (w 0x14ec29e85430a2e 0x17c18a8313092e 0x36615b86a880bf 0x116406d87370665))))) (q (q (q (q (w 0x125c29d84ed01b2 0x36618a83130a9a 0x36c3a380a30665 0x34a051c3150a86) (w 0x3640518459056e 0x153424b853b0106 0x2c402f83150626 0x26c18a83d70036)) (q (w 0x1c6c04f80e68037 0xf5c00d843f092e 0x16ca00dc3150a92 0x1d341e985e304ea) (w 0x17e18a85430a32 0x6c02f80010141 0x152c1f680468037 0xc5429e871b0036))) (q (q (w 0x6c08c85fe8037 0xdc052401b862a 0x11a041c00100bf 0x1ccc281409b8e16) (w 0xecc03d409f88f2 0x140a050c3e50326 0x27c00085d3031e 0x28e16c825a813f)) (q (w 0xb7a058c2d30b7a 0xd5c28940d984fe 0x3d60b5874281cf 0x124207cc3390a09) (w 0x42e01b80010326 0x89208bc66d0a0d 0xdfc2964123856e 0xe4a096c199033a)))) (q (q (q (w 0x21c06841358562 0x4ce0c4813282a3 0x1b520b1c20f0429 0x37a0b3c4ef07da) (w 0x6fe1fd832105ca 0xe9c09b810d0851 0x2e40c7410d8242 0x121c381840307f6)) (q (w 0xe9c37b413781ce 0x13220b3c16707d6 0xa3c2af41c3874a 0x13c073813707da) (w 0x3e2073c40302ce 0x39e073813707da 0x45a09bc3a70de9 0x32c22f849d017e))) (q (q (w 0x59e07380a4822f 0x8220e2c0e70105 0x1c242b541d385f2 0xc5c04b41df847e) (w 0xa1403c41e38262 0x43c2f941e58812 0x4ce09980a483cf 0x86010801f0c71)) (q (w 0x173a0f4c6c5009d 0x54c31e81e70e26 0x68c32541e7821e 0x192a0f6c0e501d2) (w 0x2c09d80710e46 0x54c0f381688277 0xd0c1af82a483cf 0x4ec0b481e700e6)))))) (q (q (q (q (q (w 0x60a039c153000a 0x4ee2a485010282 0xd7c027833d054e 0x102c00080370686) (w 0x1a0c1c15302d2 0xf2c1a78169021e 0x5a4087871702a6 0x54c0c183cb069e)) (q (w 0x25c2ae872682d3 0x54c205816900e6 0x13c15380ce8307 0x401b8343067a) (w 0x12742db8506819f 0x8bc12a85c30c32 0x1cfc1cb804f075e 0xa7c1a783f30022))) (q (q (w 0x33c32583cb0156 0xec01980c90716 0x102c0008037001e 0x60c047817d02a6) (w 0x2fc0f4401182d2 0x10ac25b844f075a 0x23c00884b10966 0x1cc00080370306)) (q (w 0x10ea008c1690816 0x2f40c884910b16 0x8bc12a85c30c32 0xee0008097053e) (w 0xd3c01d808f0e4d 0xebc32583cb098a 0x181c08f833d009e 0x7b401a803d001e)))) (q (q (q (w 0xdc008863d023a 0x54c205816900e6 0x152435785008023 0x441d583a9009e) (w 0x462058001006e 0x1dca01dc0010275 0x13c01d83a50752 0xee0398153006e)) (q (w 0x5b405f86550a99 0x17042ff849708b2 0x24c01d812b075a 0x102c01b80110116) (w 0x1a14232401182d2 0x120c20183fb02d6 0x63a01dc50f096a 0x100c1fd850501f2))) (q (q (w 0x10ea01dc03b07de 0x3342388491016e 0x22e3a48556807b 0x3e2047c3510a1d) (w 0xf22047c08f07de 0xe8c37240ab87a6 0x3360da839c817b 0x1842028c00100a1)) (q (w 0x74427040cf8756 0x47e0db8274823b 0x57a09dc31503c5 0x105420741698312) (w 0x361e2800c82d7 0x292060c0c10401 0x1044050404d809a 0x5f620880a48143))))) (q (q (q (q (w 0x60e0c280010321 0x5aa08fc1ab023d 0x402640c38186 0x5ae3b3850e809b) (w 0xfbc2974185831e 0x1a6427941898a42 0x23c323419189f2 0x11ea0dbc16b011f)) (q (w 0x6120e8c48307de 0xfe20c2c40307f6 0xd3c1a6857700f2 0x32c17a82aa83c7) (w 0xc4c24e846b062e 0x182c08640cb8936 0x45426b41e983fe 0x55c1e740cf819e))) (q (q (w 0x2040b4411584e2 0x2c02e408181e6 0xa4c324400b800a 0x78c1e980ab01aa) (w 0x115206ac317077e 0x32c0c784e70c1e 0xc5c20481e90262 0x197c1e5814f006e)) (q (w 0x55e18980390002 0x143c28286c90a01 0xc5c06580490eb6 0x4c20f7c3130002) (w 0x55c0f781f18dce 0xdc1e5865f02f6 0x20a0abc3130812 0x4c40f481ef836e)))) (q (q (q (w 0x7ce20483170626 0x12428a83e308a9 0xe401b8001031e 0x3541e883130196) (w 0x145437684548093 0x292065c5070a1a 0x16ec25241f7836e 0x127425084a9089a)) (q (w 0x55c0f9804883f3 0x12408786388093 0x7c40bb4049853a 0x354189840902f6) (w 0x126024864b079e 0x1c4206ac6cb0ad5 0xc5c1df81e30092 0x10ca0abc7130093))) (q (q (w 0x5de24884a5028a 0x55c0a384090ba9 0x9120bdc157021e 0xdc39541e38582) (w 0xdd434641f18922 0x78e1e9864303c6 0x10cc252814503e1 0x7ce18985ad0922)) (q (w 0xd240d281e503c5 0x63a0abc1570092 0xb9433d41e38002 0x10ec02280c501be) (w 0x141c28285010a2a 0xc5c0ab800103c6 0x7cc18985ad006e 0x44c3b640c582f6))))))) (q (q (q (q (q (q (w 0xc5c0ef80c481bf 0x1272062c31302f6 0x5040f8417b8da2 0x796323808283bf) (w 0xcec0ab81f18196 0x31409881170092 0x4641b240498626 0x55e00081f6818b)) (q (w 0x102c024c04903dd 0xb4c05184e483e7 0x28e18a82030576 0x7de24f84950b79) (w 0x7ee000870f0a21 0x64e00080370325 0x9040fd41fd8a0a 0x7ee288843b0a02))) (q (q (w 0x7241b480230e71 0x514120828b00c2 0xc9c2af80450047 0xc5429e849b064a) (w 0x15642de80f90a0a 0x3e40fe40618a42 0xbe017803e81f3 0x4f4033c06700d2)) (q (w 0xca419382f901f2 0x16f40308441004e 0x1c42013c5210ab2 0xc9c17c80670226) (w 0x19e24f80618652 0x11c2017c2f9005d 0x4f401b8001031a 0x3e432b86d881f3)))) (q (q (q (w 0xbc034813d0226 0xdc0008329064e 0x6cc030402f80ce 0x1b5c0e3857680c3) (w 0x18c01f800f0b7a 0xbe41898061005e 0xdc0008329064e 0x3b40a6402f804e)) (q (w 0x14bc09b814a807f 0x6940d085190d4e 0x432b40618152 0x1b8a031c037027a) (w 0x90c2898067818e 0x144412084c1038e 0xc4c00d80630876 0x9c01780610002))) (q (q (w 0x18618a82f3006e 0x16f402280230909 0x11d423b84710862 0xf4192831500c2) (w 0x8e193802f007e 0x8e01181130da5 0xbc248803d03c9 0x144c0338280807f)) (q (w 0x130428881c70482 0xc4c27f843b0a02 0xdc027800105e6 0x43ab4061862a) (w 0x18401b804f007a 0x4e4087875080c3 0x1024011803f00c2 0xf401380370002))))) (q (q (q (q (w 0x5940bf4023805e 0x27402e8033006a 0x8c005807d002e 0xbdc1898315005e) (w 0x13ba005c3250652 0x8e18986d7038e 0x9401180ef0b79 0x9c00580370002)) (q (w 0x14ac18682be805f 0x5408d80450ebe 0x4c28e85190056 0xc542048009001e) (w 0x7dc17c82f70626 0x16f40768022802b 0xdc000802f002a 0x1c4200ac00b004e))) (q (q (w 0x2c00a81b30052 0xc4c36b84168017 0xf4c3244015838a 0x9cc03886388047) (w 0x292013c66f01f6 0xdc014c001030a 0x132015c00b0192 0x9c25f402f82d6)) (q (w 0xc4c06f83f50cde 0xac00a81c505ee 0xce15b85dc804f 0xadc057818f0dc5) (w 0x63c28a40358002 0xd604f8001006a 0xfe000818f08a9 0x1024063833b0351)))) (q (q (q (w 0x71401183130dae 0xae00a802b064a 0x50c0158035007d 0x54011801b004e) (w 0xdc1928313038a 0x13fa005c00b0192 0x1bf413440158172 0x9c00a8474804f)) (q (w 0x16cc0114015807a 0x190c1cf800b0b8e 0x8c162402b8016 0xfe2e38710806b) (w 0x2c2e380350389 0x8840158028806b 0x41f380c902ce 0xfc01a82db006e))) (q (q (w 0x840ed40298016 0xd607d80c48057 0xcec088801902c5 0x660d7808d0d1e) (w 0x20c31580b903a1 0xf401280b30032 0x120424440198192 0x2e43484025890a)) (q (w 0xc4c18a8019004a 0xf437e8333055a 0xa42e381e50166 0x6ac0da803f038a) (w 0x6600583f907a2 0x1b8c02582e701a1 0x167401a80e100fe 0x10240a9802b01be)))))) (q (q (q (q (q (w 0x12441898503062a 0xb9c0a840258a0a 0x137c0ee402b82aa 0x4340274045837a) (w 0xac026c0410d9e 0x29401284e7008a 0x140c2488505005e 0x171c18983150032)) (q (w 0x2c01f81c50052 0x6bc00d80370002 0x143c0b586de8033 0x23c052405d8a0a) (w 0xfcc123833500ba 0x6d400c839b073e 0xdc00081c50626 0x2e424240198036))) (q (q (w 0x29c027405d894a 0x8e402e83bb0282 0x794064803d04d2 0xe6c1f983a10442) (w 0x2c01f81c50b8e 0x17600c80370002 0xf400a8495004d 0x1741ef81e50192)) (q (w 0x6400581c50b8e 0x7741b98596802b 0x78422a405d837a 0x174164843b004e) (w 0x13fc18a81bb005e 0xc4c00585c70a06 0xdc02640278922 0x9401584e6809b)))) (q (q (q (w 0x140c01b8001014a 0x13428284910626 0x6c40668045062a 0x5428a8511004e) (w 0xc5401f801b0032 0xa400585c70626 0xd2c162400b838a 0x47434b40158046)) (q (w 0xcec02481cf03ea 0xac406940198746 0x1b82013c515004b 0x16bc31a40298746) (w 0x19a40fa81ba8057 0x1161d4806a807f 0x59a026c31500a1 0xdc027804d0022))) (q (q (w 0xba2028c001043e 0x12c4028805d80b2 0x440e2402f805e 0x11a030c21f00a3) (w 0x5e2031c0370076 0x4c420481d7006a 0x41bb4035862a 0x16b40018005005e)) (q (w 0xc54031805d006e 0x2b431e405d80c2 0x14001822f071e 0x352010c02100a6) (w 0xcf4010823900f6 0x4c439381170466 0x40088153062a 0x1740018005005e))))) (q (q (q (q (w 0x1610f8037009e 0x712010c0c10951 0x4641184005800a 0x17f2017c005008a) (w 0x14c002802f006a 0xec052400580ba 0xdc00280ff0e3a 0x1a002c05d0002)) (q (w 0x712002c00502da 0x141a4834f0cbe 0xbe00b8602800b 0xd6002809303a9) (w 0x4201dc317054d 0x87c01a8005062e 0x1d403881e6806b 0x54c3258727008b))) (q (q (w 0x1b42ce871080a7 0x158a02ec1530ba2 0x15542b684690042 0x45c00083d30caa) (w 0x18d4044804f009a 0xdc337805d03ce 0x1240a981b7062a 0x86022821f0022)) (q (w 0x4ea022c1ad0549 0x3a409280450e7e 0x6dc029833b0042 0x440a980490ba2) (w 0x860738035043e 0xd600180570211 0x2c2022c3990a15 0x5c214404d8016)))) (q (q (q (w 0x324365405d803a 0x1bc4233845108aa 0x103414a40618626 0x118c163846906d6) (w 0x10ba030c46700c2 0x74a031c6fd0186 0x37400186270ce2 0x106415a8011012a)) (q (w 0x1e410f82530a6a 0x118417c85bd038a 0x46030831308ae 0x1184037838b00c5) (w 0x113422a846708ae 0x18400883130656 0x9b437e829680c7 0x422b846100c6))) (q (q (w 0xdc19580c908aa 0x184008831308ce 0xe2c37e80dc80c7 0x115c230806302a6) (w 0x44030832d0656 0x712008c1c50626 0x1bcc22f40298052 0x18e03b81c480c3)) (q (w 0x19e0d281a1026d 0x13e2034c0f30af9 0xe4a035c467010a 0x712036c1a70612) (w 0x1be1308335079e 0x71203bc00b0c81 0x13140e2407b8796 0x4010805e80fb)))))))) (q (q (q (q (q (q (q (w 0x11427f804c8043 0x17e01c803d0192 0x17c05c84750099 0xe401e80c9008a) (w 0x11424a804c80bf 0x17c01c803d0192 0x15602a8130808b 0x3620481470019)) (q (w 0x62a02fc0010265 0xf240e2408d8002 0x2561e681c4811f 0x712052c33b0389) (w 0x40c640a98b5e 0x2c61e981c4815b 0xf8205cc00107c9 0x41dd40c38002))) (q (q (w 0x31e00083b6818b 0x712066c1530389 0xb40e240d58c96 0x38600085a8805b) (w 0x712076c6430389 0x1a4c0e240ef8c72 0x3ee12381c481f3 0x71207fc4df0389)) (q (w 0x1940e241098cce 0x44e000858c80cb 0x30208cc0010605 0xa940e240c18002) (w 0x4761c581c48237 0x712099c73f0389 0x105c0e2407980f2 0x51e39e81c48277)))) (q (q (q (w 0x712055c0ab0389 0x2f40e2414b8442 0x4d60008134817b 0x712073c3bf01cd) (w 0x1cc0e2414d83da 0x8e01181c480e7 0x712024c0490389 0x7cc0e24115822a)) (q (w 0x6600c81c482a3 0x71201fc03f0389 0xac0e24015802a 0x14e02981c48057) (w 0xcb2000c00100d9 0x35c030406d8016 0x35e026843880c3 0x114c23780b5091d))) (q (q (w 0x2dc06b84f2816b 0x123c27584f50176 0x30a05ac46f016a 0xa9c03c40b787a2) (w 0x7ac35c40bb8092 0x2d40c884ec8187 0xd3c1a480fa816b 0x2ec2e340d78372)) (q (w 0xdc06b8047036e 0x126401284a8808f 0x95c06d8332804b 0x6d41d2867281af) (w 0x8dc18a85fa81b7 0xe6c06240fb845e 0x12940bb80c58382 0x15ea0a9c0470346))))) (q (q (q (q (w 0x70402e802d00d2 0x7c00e802909f2 0x11c04f80c5008e 0x186439a804e805b) (w 0x7401b802d027a 0x54c18a802f0472 0x82418a802f0472 0xc06d80fb036a)) (q (w 0x27400f80170346 0x1ba413981b104fa 0x4c2016c02100e2 0xb412f802f00ba) (w 0x26406d80fb0412 0x27400b801f0006 0x6d40d886e90042 0xb6038827304fa))) (q (q (w 0x1fc24e80150049 0x34c3b0869c804b 0x13c04f8027013e 0x98403f803700ba) (w 0x27404c802d01ae 0x19d437480150042 0x6d4104802500e2 0x7c11b800304e6)) (q (w 0x26401680d7002e 0x1ba41308021013a 0x31a012c0710cea 0x942b585910c26) (w 0x74014827d002a 0xc13981b50412 0x8e400b801f046e 0x26401680d7005e)))) (q (q (q (w 0x1c404e86750dd2 0x34380401d8042 0x35c06d801d0262 0x1ba4139827d005a) (w 0x27404c80170cea 0xec023802100e2 0x6ea00bc03702ae 0x11c161401d808e)) (q (w 0x9602385b2803f 0xb2a003c047000d 0x11c26d4027808e 0xbe02382d4805b) (w 0xaba02ec04701fd 0x11c37e4069808e 0x266023871080e3 0x4ea04ec0470621))) (q (q (w 0x11c02640c5808e 0x31e02381c2809b 0x28a069c0470e29 0x11c01f40a3808e) (w 0x36023800c807f 0x147a023c0470265 0x21c0cd40d787de 0x133206dc4930a36)) (q (w 0xda405b404b8096 0x5040c380ac816f 0x2b627e84cd0a62 0x2b207dc0fd0051) (w 0x4b206dc0db0b7e 0x3c402083b10852 0xd541ac81550292 0x2b40ce8199032e)))))) (q (q (q (q (q (w 0x36c28b85310a52 0x35e06b852c8083 0x2b40cc81070851 0xd6407880db0a2e) (w 0x35c2948197033a 0x34c1b140418082 0xeac0908065019e 0x2b40ac8065814a)) (q (w 0x10602f804101ae 0x65c03c82a107b5 0x52056c21f0332 0x18407080cf855a) (w 0x5bc0568523047a 0x1024028853109fa 0x14a030c04109d2 0x13a403080ad8bae))) (q (q (w 0x13a405681510082 0x6c02840618082 0x124c023804a8037 0x65c0498091032a) (w 0x11e02084e90332 0x146c158811308e5 0x6c18b85230926 0x104274851700a2)) (q (w 0x6e03085370a3e 0x1fc00d80470335 0x3bc08780d28037 0x6e02084e90036) (w 0x412020c0e70105 0x62403380d50746 0x69400481a3033e 0x12e005832a808f)))) (q (q (q (w 0xc62030c16d000d 0x1140f1407f8092 0x13c2048c4030a22 0x1414053804f0c4a) (w 0x20c20181b702da 0x2fc24d40938abe 0x24c0b8850508ba 0x5c400581168127)) (q (w 0xb7c13f802c815b 0x8c34084090186 0x2c08780b10296 0x51a016c04902e2) (w 0xcf205fc0490212 0xb601180bf005a 0x160427c806b02bd 0x1ae024809f0d8e))) (q (q (w 0x141c22a80c10921 0x12404f870b00d6 0x1ac053805a80d7 0x52c016803f02da) (w 0x12401180b10d02 0x2c0b880ad0126 0x43411581e88047 0x1242048137018a)) (q (w 0x2f405b807a805b 0x53c07881b7014a 0x17201fc15d02be 0x64014810300c6) (w 0xe052800303b2 0x20a00cc0490c81 0x244041405b8116 0x1ae039840a80bb))))) (q (q (q (q (w 0x582039c037025d 0x6c094407b806e 0x13e01b804e8037 0x302048c0370c11) (w 0xdc0be4093806e 0x28601b80a0814f 0x32201bc037007d 0x2cc01c803d0146)) (q (w 0xf61d581268073 0x1d7c1b3811101a5 0xfe07280e9033e 0xf601f83a30079) (w 0x23c1e886290965 0xf421a80ab0a72 0xf607280e90346 0xf201fc0670311))) (q (q (w 0x3409c403d8026 0x5e00b82a2801b 0x8ca033c39f01d9 0x1ba047c049019e) (w 0x3cc2c7807b029e 0x1ee005808e80df 0x157a010c02100fd 0x12a2047c0930142)) (q (w 0x242050c5630126 0x123a048c409014a 0x7e2051c4f10126 0xc040de8091011e) (w 0x1ec0a180a10146 0x23e0108049013e 0x29a050c4130105 0x23e04780a10c8e)))) (q (q (q (w 0x27c24880930a09 0x23e04780490042 0x12740b483530171 0x48c0de80910ace) (w 0x13cc04180850116 0x23c2b68049013e 0x2c08b802100f6 0x1174089844a810b)) (q (w 0x113422f808500f6 0x8203dc00b010a 0x1ec01181730016 0x22402b814c8043) (w 0x14077809d0aa2 0x124204810100a6 0x1fc0ba80058042 0x3202bc0210262))) (q (q (w 0x4c4024840900aa 0xac4000400d8042 0x3404186b70826 0x194024809f01ee) (w 0x84098807f000a 0x2fa000c057008a 0x401180150e26 0x1602480c48003)) (q (w 0x12402980df0679 0x1d41f980948047 0x3ac01580a9098e 0xcf408680590456) (w 0x140118035034a 0x1401681ee800b 0x4010813100fe 0x64c0a284428003))))))) (q (q (q (q (q (q (w 0x26407b800d0ad6 0x1fc29285070072 0x3600080210262 0x4c4002802d00b5) (w 0x4006807f0042 0x1626c80018016 0x1902005c001054d 0x5040c1400d8002)) (q (w 0x16002804e8043 0x198a011c0010815 0x6a015c345068e 0x1a6421b823b0572) (w 0x7200dc02b047a 0x52015c01f0c46 0x34a013c067004e 0x4015402d81fa))) (q (q (w 0x740e5801f002e 0xe9432e80f90002 0x7e0008384802f 0x1aa015c00100a1) (w 0x3a407140018002 0xe60958104806b 0x13a024c12b0235 0x3c01e403f807e)) (q (w 0x1e4013403d8012 0x7c10b8066804f 0x2bc0de8038803f 0x68401e8396809f) (w 0xbfc248403d834a 0x13b42e4869880a3 0x123c350849080a7 0x140f740558952)))) (q (q (q (w 0x13ec2fb854c800b 0x16603780d080af 0x1242010c0210009 0x1b2c002405b83be) (w 0xe9410282cc80cb 0x5434380d880d7 0x9c011838301da 0x25c024402380c6)) (q (w 0x34000802700c2 0x92000c023000a 0x2c400a8001023e 0x2940e780388003) (w 0x32a011c0050746 0x402e80190d96 0x13a00cc005022e 0x27c00283a3014a))) (q (q (w 0x13e42c0857c804b 0x32c013c6cb094a 0x89c0144049822e 0x124012800701fa) (w 0x6404f81430466 0x1432003c001000a 0x6624884e70102 0x1dc02280110d96)) (q (w 0x4602e8005000e 0x114013801908a9 0x1c03b8011013e 0x45c0f84007800a) (w 0x12c03880dc8023 0xdac05c82ad00da 0x33408e85150a1a 0x3400880bb00ba))))) (q (q (q (q (w 0x192008c0070002 0x4602e8011008a 0x77428a81e10a05 0x15ea00cc49108aa) (w 0x161c23385530066 0x1401580830522 0x114008801905fe 0x140008007001a)) (q (w 0x145401b80828003 0xdc27c400789ce 0x2340c181410b0e 0x14003815b000a) (w 0x1292003c0410062 0x6dc046401180ca 0x1d3404d4019800a 0x600280010032))) (q (q (w 0x424880450021 0xe2005c00b0003 0x31c0e68697005a 0xac00280a500fa) (w 0x3ea008c3a5043e 0x1ac054806903ae 0x139a008c0a50022 0x410f802b00be)) (q (w 0x1b2c005850f0ece 0x6022800500ba 0x141c2ec817b0d69 0x77402c400b893a) (w 0x21c00285010a1a 0x640c0800a8033 0xbcc05a809f000a 0xbc00f806700a2)))) (q (q (q (w 0x1400a82ad059e 0x6fa005c00d0002 0x4941094019847a 0x3e40118035003a) (w 0xe8c0528003022a 0x1e04380068007 0x27c00880410062 0x14c279401d8006)) (q (w 0x2c0018011003a 0x7400384f8803b 0x2c0088003013e 0x1402001c0410062) (w 0x5a003c6cf0032 0xdac000800709aa 0x1428680f30106 0x1aa41718134800f))) (q (q (w 0x20c003809f0562 0x139c28385150a0a 0x15a001c00b0006 0xa003c1410bf2) (w 0x174002805b0042 0x2e0b780008007 0x141c28a801b0a19 0x2008c02b00ca)) (q (w 0x2c006801101ea 0x52001c00306fa 0xc005c00105b6 0x10c30c8072801b) (w 0x4002804d0876 0x14273850d01e6 0x172008c00300ee 0xc03b8005000e)))))) (q (q (q (w 0x10e2003c011001a 0x1c006c04d0232 0x440018001000a 0x561bc8168800f) (w 0x21c00a813f0305 0x14026803b013e 0x4400380770002 0x3400040078006)) (q (w 0xc0088007000a 0x4fc0058054800f 0xc000804d0866 0x1e00280070922) (w 0x40b7818303f5 0x1430c802b043e 0x13403b86190216 0x1400380030002))) (q (q (w 0x604181b7008a 0x240004003834a 0x1e0d18000800b 0x2004c00f0001) (w 0x11c000400b8026 0xee427f400d8106 0xf41cd80ab0a72 0x3429584b30312)) (w 0x2400380030002 0xe04180050016 0x4001803f0105 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h55 h59 h79 h92 h93 h94 h95 h109 h120 h123 h125 h126 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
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
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1881,(R u63 Z3239 63),(R (R u1 Z18 1) u2 2)⟩,⟨Z518,(R u98 Z2157 98),(R Z3955 u78 78),Z518⟩,⟨Z961,(R u63 Z2388 63),(R Z4067 u96 96),Z961⟩,⟨(R u63 Z1560 63),(R (R Z2722 u55 55) u181 181),Z4159,(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1979 u55 55) u167 167),Z3691,(R u65 Z130 65)⟩,⟨(R u92 Z597 92),Z2214,(R Z3975 u79 79),(R u92 Z597 92)⟩,⟨(R u93 Z1064 93),(R Z2459 u176 176),(R Z4084 u109 109),(R u93 Z1064 93)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z2802 u86 86) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z300,Z2021,(R Z3908 u109 109),Z300⟩,⟨Z784,Z2252,Z4008,Z784⟩,⟨Z1191,Z2539,Z4106,Z1191⟩,⟨Z1754,(R (R Z2933 u59 59) u185 185),Z1754,Z1754⟩⟩,⟨⟨(R Z378 u136 136),Z2064,Z3933,(R Z378 u136 136)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2275,(R Z4030 u120 120),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2641 u123 123),(R Z4130 u109 109),(R (R Z1367 u59 59) u155 155)⟩,⟨Z1798,(R (R (R Z3093 u28 28) u59 59) u188 188),Z1798,Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1903 u109 109),(R u127 Z3260 127),(R u65 Z27 65)⟩,⟨Z541,Z2172,(R Z3959 u78 78),Z541⟩,⟨Z967,(R u63 Z2396 63),(R Z4071 u96 96),Z967⟩,⟨(R u63 Z1572 63),Z2733,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z187,Z1985,Z3813,Z187⟩,⟨Z622,(R Z2221 u123 123),(R Z3979 u79 79),Z622⟩,⟨(R u18 Z1089 18),Z2465,Z4091,(R u18 Z1089 18)⟩,⟨(R u98 Z1730 98),(R u127 Z2849 127),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z318,Z2031,(R Z3914 u120 120),Z318⟩,⟨Z789,Z2256,Z4017,Z789⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R u98 (R u82 Z2577 82) 98),(R Z4110 u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z1766,(R (R Z2959 u123 123) u125 125),Z1766,Z1766⟩⟩,⟨⟨Z405,Z2077,Z3938,Z405⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2297 u173 173),Z4036,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2647,Z4136,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),(R (R Z3118 u123 123) u128 128),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1936 98),(R u63 Z3271 63),(R u65 Z31 65)⟩,⟨Z554,(R (R Z2196 u59 59) u171 171),(R (R Z3966 u79 79) u96 96),Z554⟩,⟨(R u82 Z1000 82),(R u63 Z2402 63),(R (R Z4075 u96 96) u120 120),(R u82 Z1000 82)⟩,⟨(R (R Z1630 u30 30) u160 160),(R Z2747 u125 125),(R (R Z1630 u30 30) u160 160),(R (R Z1630 u30 30) u160 160)⟩⟩,⟨⟨(R u65 Z227 65),Z2007,(R Z3896 u78 78),(R u65 Z227 65)⟩,⟨Z736,Z2229,(R Z3988 u96 96),Z736⟩,⟨(R (R Z1155 u55 55) u151 151),(R Z2486 u128 128),(R Z4095 u120 120),(R (R Z1155 u55 55) u151 151)⟩,⟨(R u98 Z1736 98),Z2871,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z332,Z2041,Z3922,Z332⟩,⟨Z793,Z2261,Z4022,Z793⟩,⟨(R u93 Z1273 93),Z2594,Z4115,(R u93 Z1273 93)⟩,⟨Z1781,Z2965,Z1781,Z1781⟩⟩,⟨⟨(R u65 Z447 65),Z2106,(R (R Z3946 u78 78) u96 96),(R u65 Z447 65)⟩,⟨Z917,(R Z2302 u173 173),(R Z4040 u109 109),Z917⟩,⟨(R u92 Z1440 92),Z2682,Z4144,(R u92 Z1440 92)⟩,⟨(R u98 Z1836 98),(R u126 Z3220 126),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1943 98),Z3317,(R u65 Z126 65)⟩,⟨(R Z561 u79 79),Z2201,(R Z3970 u79 79),(R Z561 u79 79)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2430 u79 79) u109 109),Z4080,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z2752 u125 125),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z237 65),Z2011,Z3901,(R u65 Z237 65)⟩,⟨Z780,Z2235,Z3996,Z780⟩,⟨(R Z1180 u95 95),Z2513,Z4100,(R Z1180 u95 95)⟩,⟨(R u98 Z1742 98),(R (R Z2881 u55 55) u184 184),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z345,Z2052,Z3928,Z345⟩,⟨Z797,Z2267,Z4026,Z797⟩,⟨Z1341,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4126 u109 109),Z1341⟩,⟨Z1792,(R u126 Z3003 126),Z1792,Z1792⟩⟩,⟨⟨Z460,(R u98 Z2145 98),(R Z3950 u78 78),Z460⟩,⟨Z951,(R u126 Z2369 126),(R Z4046 u120 120),Z951⟩,⟨(R (R u92 (R Z1446 u90 90) 92) u96 96),(R Z2696 u120 120),Z4150,(R (R u92 (R Z1446 u90 90) 92) u96 96)⟩,⟨Z1852,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1888,(R u63 Z3240 63),(R u65 Z24 65)⟩,⟨Z519,(R u98 Z2160 98),(R Z3956 u78 78),Z519⟩,⟨Z963,(R u63 Z2390 63),(R Z4068 u96 96),Z963⟩,⟨(R u63 Z1562 63),Z2727,Z4160,(R u63 Z1562 63)⟩⟩,⟨⟨Z141,(R (R Z1982 u55 55) u167 167),Z3756,Z141⟩,⟨(R u92 Z601 92),(R Z2217 u123 123),(R Z3976 u79 79),(R u92 Z601 92)⟩,⟨Z1065,(R Z2460 u176 176),Z4085,Z1065⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u127 Z2843 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z308,Z2025,Z3909,Z308⟩,⟨Z785,Z2253,(R Z4009 u120 120),Z785⟩,⟨Z1192,(R u34 (R u18 Z2551 18) 34),Z4107,Z1192⟩,⟨Z1763,(R (R Z2938 u59 59) u185 185),Z1763,Z1763⟩⟩,⟨⟨Z401,Z2065,Z3934,Z401⟩,⟨(R u82 (R u65 Z859 65) 82),Z2282,Z4031,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u92 Z1369 92),(R Z2642 u123 123),(R Z4131 u109 109),(R u92 Z1369 92)⟩,⟨Z1799,(R (R (R Z3094 u28 28) u59 59) u188 188),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1905,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z28 65)⟩,⟨Z546,(R (R Z2191 u59 59) u171 171),(R Z3962 u79 79),Z546⟩,⟨(R u18 Z974 18),(R u63 Z2398 63),(R Z4072 u96 96),(R u18 Z974 18)⟩,⟨(R u63 Z1573 63),Z2736,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨(R Z190 u66 66),Z1999,Z3854,(R Z190 u66 66)⟩,⟨Z625,(R Z2222 u123 123),Z3981,Z625⟩,⟨Z1129,(R Z2482 u128 128),Z4092,Z1129⟩,⟨(R u98 Z1731 98),(R u127 Z2850 127),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z320,Z2033,(R Z3918 u78 78),Z320⟩,⟨Z790,Z2257,(R Z4019 u96 96),Z790⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R u98 (R u82 Z2583 82) 98),Z4111,(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z1777,(R (R Z2960 u123 123) u125 125),Z1777,Z1777⟩⟩,⟨⟨(R u65 Z440 65),Z2083,(R (R Z3940 u78 78) u79 79),(R u65 Z440 65)⟩,⟨(R u82 Z901 82),(R Z2298 u173 173),Z4037,(R u82 Z901 82)⟩,⟨(R u92 Z1428 92),Z2652,(R Z4137 u120 120),(R u92 Z1428 92)⟩,⟨(R u98 Z1827 98),(R u63 Z3135 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1937 98),(R u63 Z3272 63),(R u65 Z32 65)⟩,⟨Z558,Z2197,(R Z3967 u79 79),Z558⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u127 Z2414 127),(R Z4076 u96 96),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R (R Z1631 u28 28) u160 160),(R Z2748 u125 125),(R (R Z1631 u28 28) u160 160),(R (R Z1631 u28 28) u160 160)⟩⟩,⟨⟨(R u65 Z231 65),Z2008,(R Z3897 u79 79),(R u65 Z231 65)⟩,⟨Z777,Z2230,Z3991,Z777⟩,⟨(R Z1176 u95 95),(R Z2487 u128 128),(R Z4096 u120 120),(R Z1176 u95 95)⟩,⟨(R u98 Z1737 98),Z2878,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z333,Z2042,Z3923,Z333⟩,⟨Z794,Z2262,Z4023,Z794⟩,⟨(R u93 Z1274 93),Z2604,(R Z4120 u120 120),(R u93 Z1274 93)⟩,⟨Z1789,(R u126 Z2992 126),Z1789,Z1789⟩⟩,⟨⟨(R u65 Z449 65),(R Z2112 u109 109),(R Z3947 u78 78),(R u65 Z449 65)⟩,⟨Z935,Z2329,Z4041,Z935⟩,⟨(R (R u92 (R Z1441 u90 90) 92) u96 96),Z2683,(R Z4145 u120 120),(R (R u92 (R Z1441 u90 90) 92) u96 96)⟩,⟨(R u98 Z1837 98),(R u126 (R u94 Z3221 94) 126),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1948 98),Z3632,(R u65 Z127 65)⟩,⟨(R Z563 u79 79),Z2207,(R (R Z3971 u79 79) u109 109),(R Z563 u79 79)⟩,⟨(R u82 Z1012 82),Z2435,Z4081,(R u82 Z1012 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2753,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z238 65),Z2016,(R Z3903 u96 96),(R u65 Z238 65)⟩,⟨Z781,Z2240,(R Z3998 u109 109),Z781⟩,⟨(R Z1181 u95 95),Z2525,Z4103,(R Z1181 u95 95)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R Z2883 u55 55) u184 184),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R Z347 u79 79),Z2055,Z3929,(R Z347 u79 79)⟩,⟨Z821,Z2268,Z4027,Z821⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2621,(R Z4127 u109 109),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1794,(R Z3015 u90 90),Z1794,Z1794⟩⟩,⟨⟨Z472,(R u98 Z2148 98),(R (R Z3951 u78 78) u109 109),Z472⟩,⟨Z952,(R (R Z2377 u78 78) u109 109),Z4048,Z952⟩,⟨(R u94 (R u93 Z1478 93) 94),(R Z2699 u120 120),(R Z4154 u120 120),(R u94 (R u93 Z1478 93) 94)⟩,⟨Z1854,(R u63 Z3232 63),Z1854,Z1854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1894,(R u63 Z3246 63),(R u65 Z25 65)⟩,⟨Z522,(R u98 Z2163 98),(R (R Z3957 u78 78) u120 120),Z522⟩,⟨Z964,(R u63 Z2392 63),(R (R Z4069 u96 96) u109 109),Z964⟩,⟨(R u63 Z1563 63),Z2729,(R Z4162 u120 120),(R u63 Z1563 63)⟩⟩,⟨⟨Z184,(R (R Z1983 u55 55) u167 167),Z3773,Z184⟩,⟨Z613,(R Z2219 u123 123),(R (R Z3977 u79 79) u120 120),Z613⟩,⟨(R u93 Z1069 93),Z2462,Z4086,(R u93 Z1069 93)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u127 Z2846 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z309,Z2026,Z3912,Z309⟩,⟨Z786,Z2254,(R Z4010 u120 120),Z786⟩,⟨Z1202,(R u34 (R u18 Z2557 18) 34),Z4108,Z1202⟩,⟨Z1764,Z2946,Z1764,Z1764⟩⟩,⟨⟨Z402,Z2070,Z3935,Z402⟩,⟨(R u82 (R u65 Z862 65) 82),Z2284,Z4032,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u92 Z1370 92),(R Z2645 u123 123),Z4134,(R u92 Z1370 92)⟩,⟨(R u34 Z1800 34),(R (R (R Z3096 u28 28) u59 59) u188 188),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1922 34),(R u63 Z3269 63),(R u65 Z29 65)⟩,⟨Z547,(R (R Z2193 u59 59) u171 171),(R Z3963 u79 79),Z547⟩,⟨(R u82 Z997 82),(R u63 Z2399 63),(R Z4073 u96 96),(R u82 Z997 82)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u160 160),Z2739,(R (R (R Z1628 u28 28) u30 30) u160 160),(R (R (R Z1628 u28 28) u30 30) u160 160)⟩⟩,⟨⟨Z194,Z2005,Z3866,Z194⟩,⟨(R (R (R Z666 u78 78) u79 79) u109 109),Z2223,Z3982,(R (R (R Z666 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1153 u55 55) u151 151),(R Z2484 u128 128),Z4093,(R (R Z1153 u55 55) u151 151)⟩,⟨(R u98 Z1732 98),(R u127 Z2852 127),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z329,Z2037,(R Z3919 u79 79),Z329⟩,⟨Z791,Z2258,Z4020,Z791⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R u98 (R u82 Z2586 82) 98),Z4112,(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z1778,(R (R Z2961 u123 123) u125 125),Z1778,Z1778⟩⟩,⟨⟨(R u65 Z443 65),Z2093,(R Z3943 u78 78),(R u65 Z443 65)⟩,⟨(R u82 Z909 82),(R Z2299 u173 173),Z4038,(R u82 Z909 82)⟩,⟨(R u92 Z1429 92),Z2673,Z4139,(R u92 Z1429 92)⟩,⟨(R u98 Z1828 98),(R u63 Z3136 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1938 98),(R u63 Z3273 63),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z559 u79 79),Z2198,(R Z3968 u79 79),(R Z559 u79 79)⟩,⟨(R u82 Z1009 82),(R u127 Z2416 127),(R Z4077 u96 96),(R u82 Z1009 82)⟩,⟨Z1659,(R Z2750 u125 125),Z1659,Z1659⟩⟩,⟨⟨(R u65 Z232 65),Z2009,Z3899,(R u65 Z232 65)⟩,⟨Z778,Z2231,Z3992,Z778⟩,⟨(R Z1177 u95 95),Z2488,Z4098,(R Z1177 u95 95)⟩,⟨(R u98 Z1739 98),Z2879,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z336,Z2044,(R Z3925 u96 96),Z336⟩,⟨Z795,Z2265,(R Z4024 u109 109),Z795⟩,⟨Z1277,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4122,Z1277⟩,⟨Z1790,Z2994,Z1790,Z1790⟩⟩,⟨⟨(R u65 Z450 65),(R Z2115 u109 109),(R Z3948 u78 78),(R u65 Z450 65)⟩,⟨Z948,Z2333,Z4043,Z948⟩,⟨(R (R u92 (R Z1442 u90 90) 92) u96 96),Z2693,(R Z4146 u120 120),(R (R u92 (R Z1442 u90 90) 92) u96 96)⟩,⟨(R u98 Z1839 98),(R u126 (R u94 Z3222 94) 126),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1949 98),Z3635,(R u65 Z128 65)⟩,⟨(R Z564 u79 79),Z2209,(R Z3972 u79 79),(R Z564 u79 79)⟩,⟨Z1023,(R Z2456 u176 176),Z4082,Z1023⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z2778 u62 62),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z239 65),Z2019,Z3905,(R u65 Z239 65)⟩,⟨Z782,Z2242,Z4000,Z782⟩,⟨Z1182,Z2537,(R Z4104 u109 109),Z1182⟩,⟨Z1746,(R (R Z2884 u55 55) u184 184),Z1746,Z1746⟩⟩,⟨⟨(R Z348 u79 79),(R Z2060 u120 120),(R Z3930 u109 109),(R Z348 u79 79)⟩,⟨(R (R (R Z824 u78 78) u79 79) u96 96),Z2269,Z4028,(R (R (R Z824 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2632,(R Z4128 u109 109),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1795,Z3071,Z1795,Z1795⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R u98 Z2151 98),(R Z3952 u78 78),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨Z953,Z2382,(R Z4065 u96 96),Z953⟩,⟨(R u94 (R u93 Z1481 93) 94),Z2700,Z4156,(R u94 (R u93 Z1481 93) 94)⟩,⟨Z1866,(R u63 Z3235 63),Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1900 u109 109),(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u191 191),(R u65 Z26 65)⟩,⟨Z531,Z2170,(R Z3958 u78 78),Z531⟩,⟨Z966,(R u63 Z2394 63),(R Z4070 u96 96),Z966⟩,⟨(R u63 Z1571 63),Z2732,(R Z4163 u120 120),(R u63 Z1571 63)⟩⟩,⟨⟨Z185,(R (R Z1984 u55 55) u167 167),Z3799,Z185⟩,⟨Z618,(R Z2220 u123 123),(R Z3978 u79 79),Z618⟩,⟨(R Z1072 u86 86),Z2463,Z4090,(R Z1072 u86 86)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u127 Z2847 127),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z310,Z2028,Z3913,Z310⟩,⟨Z787,Z2255,Z4012,Z787⟩,⟨Z1214,(R u34 (R u18 Z2560 18) 34),Z4109,Z1214⟩,⟨Z1765,Z2948,Z1765,Z1765⟩⟩,⟨⟨Z404,Z2076,(R Z3936 u120 120),Z404⟩,⟨(R u82 (R u65 Z864 65) 82),Z2293,(R Z4035 u96 96),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u92 Z1375 92),(R Z2646 u123 123),Z4135,(R u92 Z1375 92)⟩,⟨(R u34 Z1810 34),(R u92 Z3113 92),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1932 98),(R u63 Z3270 63),(R u65 Z30 65)⟩,⟨Z548,(R (R Z2195 u59 59) u171 171),(R Z3964 u79 79),Z548⟩,⟨(R u92 (R u82 Z998 82) 92),(R u63 Z2401 63),(R Z4074 u96 96),(R u92 (R u82 Z998 82) 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u160 160),Z2745,(R (R (R Z1629 u28 28) u30 30) u160 160),(R (R (R Z1629 u28 28) u30 30) u160 160)⟩⟩,⟨⟨(R u65 Z221 65),Z2006,Z3895,(R u65 Z221 65)⟩,⟨(R (R Z694 u30 30) u142 142),Z2226,(R Z3987 u96 96),(R (R Z694 u30 30) u142 142)⟩,⟨(R (R Z1154 u55 55) u151 151),(R Z2485 u128 128),Z4094,(R (R Z1154 u55 55) u151 151)⟩,⟨(R u98 Z1735 98),(R Z2855 u120 120),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z330,Z2039,Z3921,Z330⟩,⟨Z792,Z2259,Z4021,Z792⟩,⟨Z1235,(R u98 (R u82 Z2587 82) 98),(R Z4114 u109 109),Z1235⟩,⟨Z1780,(R (R Z2964 u123 123) u125 125),Z1780,Z1780⟩⟩,⟨⟨(R u65 Z446 65),Z2100,(R Z3944 u78 78),(R u65 Z446 65)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R Z2300 u173 173),Z4039,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨(R u92 Z1430 92),Z2681,Z4142,(R u92 Z1430 92)⟩,⟨(R u98 Z1829 98),(R u63 Z3138 63),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1942 98),(R u63 Z3274 63),(R u65 Z125 65)⟩,⟨(R Z560 u79 79),Z2200,(R Z3969 u79 79),(R Z560 u79 79)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u127 Z2425 127),Z4079,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z233 65),Z2010,Z3900,(R u65 Z233 65)⟩,⟨Z779,Z2233,Z3994,Z779⟩,⟨(R Z1179 u95 95),Z2499,Z4099,(R Z1179 u95 95)⟩,⟨(R u98 Z1740 98),(R (R Z2880 u55 55) u184 184),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z342,Z2046,Z3927,Z342⟩,⟨Z796,Z2266,Z4025,Z796⟩,⟨(R u93 Z1280 93),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4124 u109 109),(R u93 Z1280 93)⟩,⟨Z1791,(R u126 Z2997 126),Z1791,Z1791⟩⟩,⟨⟨(R u65 Z452 65),Z2117,(R Z3949 u78 78),(R u65 Z452 65)⟩,⟨Z950,(R u126 Z2367 126),Z4045,Z950⟩,⟨(R (R u92 (R Z1443 u90 90) 92) u96 96),(R Z2695 u120 120),Z4148,(R (R u92 (R Z1443 u90 90) 92) u96 96)⟩,⟨Z1850,(R u126 (R u94 Z3223 94) 126),Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1958,Z3639,(R u65 Z129 65)⟩,⟨Z565,Z2211,(R Z3974 u79 79),Z565⟩,⟨(R u93 Z1063 93),(R Z2458 u176 176),(R Z4083 u109 109),(R u93 Z1063 93)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u126 Z2787 126),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z2020,Z3906,(R (R (R Z298 u66 66) u78 78) u86 86)⟩,⟨Z783,Z2250,Z4006,Z783⟩,⟨Z1190,Z2538,Z4105,Z1190⟩,⟨Z1751,Z2912,Z1751,Z1751⟩⟩,⟨⟨Z353,(R Z2063 u120 120),Z3931,Z353⟩,⟨(R (R (R Z826 u78 78) u79 79) u96 96),Z2271,Z4029,(R (R (R Z826 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2633,(R (R Z4129 u109 109) u120 120),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨Z1796,(R (R Z3092 u59 59) u188 188),Z1796,Z1796⟩⟩,⟨⟨Z512,(R u98 Z2154 98),(R Z3954 u78 78),Z512⟩,⟨Z960,(R u63 Z2385 63),(R Z4066 u96 96),Z960⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2721 u55 55) u181 181),(R Z4158 u120 120),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z1867,(R u63 Z3236 63),Z1867,Z1867⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
