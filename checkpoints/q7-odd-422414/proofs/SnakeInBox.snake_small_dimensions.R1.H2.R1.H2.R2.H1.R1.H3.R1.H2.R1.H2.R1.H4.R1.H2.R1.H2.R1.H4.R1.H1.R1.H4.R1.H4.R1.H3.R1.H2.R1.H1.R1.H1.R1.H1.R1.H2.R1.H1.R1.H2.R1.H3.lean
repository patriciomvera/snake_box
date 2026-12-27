import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1238218 : Store4 := (node (node (node (node (node (lf 1204359) (lf 129758144512202) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 13825064990) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860061) (lf 133605092925651)) (node (node (lf 13624369291) (lf 134156727894226) (lf 13624369291) (lf 13624369291)) (node (lf 15772016811) (lf 123156980039726) (lf 15772016811) (lf 15772016811)) (lf 450607) (lf 66526963769431)) (node (node (lf 12013756563) (lf 136904835801273) (lf 12013756563) (lf 12013756563)) (node (lf 11879702673) (lf 12482986042) (lf 11879702673) (lf 11879702673)) (lf 56630687948871) (lf 139103322218701)) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (lf 101167352135830) (lf 43985767284750) (lf 128658297348290))) (node (node (node (lf 1597587) (lf 1941613) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 15435874334) (lf 123708011454617) (lf 123708011454617)) (lf 12685107357) (lf 14564368595)) (node (node (lf 96216999387275) (lf 133605831098546) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450155) (lf 136351119769646) (lf 1450155) (lf 1450155)) (lf 106115557171361) (lf 136903762043081)) (node (node (lf 1237015) (lf 136904768684216) (lf 1237015) (lf 1237015)) (node (lf 1581233) (lf 133053390143546) (lf 1581233) (lf 1581233)) (lf 14564270279) (lf 1843415)) (node (node (lf 102814874558611) (lf 105563317338136) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719513) (lf 1712209) (lf 57181517660198))) (node (node (node (lf 11208351879) (lf 16980484301) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 16912449566) (lf 1368103) (lf 1368103)) (lf 16980123837) (lf 16443449557)) (node (node (lf 113811198697607) (lf 136905641320661) (lf 113811198697607) (lf 113811198697607)) (node (lf 1941681) (lf 13087719478) (lf 1941681) (lf 1941681)) (lf 106115221553312) (lf 50583642390554)) (node (node (lf 118209782161559) (lf 139104664527069) (lf 118209782161559) (lf 118209782161559)) (node (lf 102816619585683) (lf 113262583201856) (lf 102816619585683) (lf 102816619585683)) (lf 1663051) (lf 53332488683600)) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (lf 136352328261784) (lf 15101206735) (lf 127008761233574))) (node (node (node (lf 109961364447366) (lf 15570960560) (lf 109961364447366) (lf 109961364447366)) (node (lf 126455515504774) (lf 13087653934) (lf 126455515504774) (lf 126455515504774)) (lf 532511) (lf 48384350666774)) (node (node (lf 12013707411) (lf 138555110105300) (lf 12013707411) (lf 12013707411)) (node (lf 96768768688270) (lf 105565599039546) (lf 96768768688270) (lf 96768768688270)) (lf 1859779) (lf 53332555816989)) (node (node (lf 963853893275631750) (lf 139104060407996) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957911) (lf 126456722931776) (lf 101717107957911) (lf 101717107957911)) (lf 14832738507) (lf 15101206689)) (node (node (lf 35736342749209) (lf 12214255646) (lf 35736342749209) (lf 35736342749209)) (lf 103366643826842) (lf 15101206729) (lf 16712016073)))) (node (node (node (node (lf 1597575) (lf 129758144512170) (lf 1597575) (lf 1597575)) (node (lf 106113677893785) (lf 14362001438) (lf 106113677893785) (lf 106113677893785)) (lf 12953559227) (lf 133604958691475)) (node (node (lf 13624500363) (lf 134156727894194) (lf 13624500363) (lf 13624500363)) (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (lf 450591) (lf 53332287348761)) (node (node (lf 14161240211) (lf 136905574121688) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 123157785346106) (lf 1450159) (lf 1450159)) (lf 7896134315035445444742) (lf 139103322218653)) (node (node (lf 50029859676187) (lf 10200793112) (lf 50029859676187) (lf 50029859676187)) (lf 101167352037526) (lf 43435675926542) (lf 133056343859394))) (node (node (node (lf 106662426919046) (lf 1941739) (lf 106662426919046) (lf 106662426919046)) (node (lf 123708011454609) (lf 15704342558) (lf 123708011454609) (lf 123708011454609)) (lf 16980091067) (lf 16443416787)) (node (node (lf 96216999387271) (lf 2007157) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548459) (lf 138550143057966) (lf 1548459) (lf 1548459)) (lf 106115490054320) (lf 136904298930389)) (node (node (lf 47830836387863) (lf 68727262249052) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450129) (lf 136351925076026) (lf 1450129) (lf 1450129)) (lf 13490512009) (lf 1843407)) (node (node (lf 102814874558603) (lf 10469228572) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184567) (lf 53331750412305) (lf 127558852821190))) (node (node (node (lf 11208417415) (lf 15839592656) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 100067235512366) (lf 100617059360903) (lf 100617059360903)) (lf 532539) (lf 16443416725)) (node (node (lf 927820697673220230) (lf 139104664576213) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1548429) (lf 113261912113206) (lf 1548429) (lf 1548429)) (lf 1630403) (lf 50033282596890)) (node (node (lf 118209782145171) (lf 139104597410012) (lf 118209782145171) (lf 118209782145171)) (node (lf 133603213631667) (lf 117660629778496) (lf 133603213631667) (lf 133603213631667)) (lf 58829979639883) (lf 53332488683552)) (node (node (lf 18144022470681) (lf 105563585773596) (lf 18144022470681) (lf 18144022470681)) (lf 1531963) (lf 14027448465) (lf 1908841))) (node (node (node (lf 10403045515) (lf 63779392733234) (lf 10403045515) (lf 10403045515)) (node (lf 126456052375686) (lf 113261375242286) (lf 126456052375686) (lf 126456052375686)) (lf 483383) (lf 47834259308566)) (node (node (lf 10403111059) (lf 66528238829624) (lf 10403111059) (lf 10403111059)) (node (lf 96768768655502) (lf 13087752250) (lf 96768768655502) (lf 96768768655502)) (lf 1745097) (lf 68725718605853)) (node (node (lf 1253401) (lf 95667175669776) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 128655746220096) (lf 101717107859607) (lf 101717107859607)) (lf 14832771277) (lf 1859683)) (node (node (lf 53328528793617) (lf 12482723870) (lf 53328528793617) (lf 53328528793617)) (lf 103366643761306) (lf 15101206673) (lf 136355080093896)))) (node (node (node (node (lf 1204363) (lf 129758144315562) (lf 1204363) (lf 1204363)) (node (lf 123708011454621) (lf 737310) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 963886882651390098)) (node (node (lf 1171471) (lf 134156727763122) (lf 1171471) (lf 1171471)) (node (lf 102816082649227) (lf 128654538260526) (lf 102816082649227) (lf 102816082649227)) (lf 385055) (lf 66526426882073)) (node (node (lf 14161436819) (lf 136905574121656) (lf 14161436819) (lf 14161436819)) (node (lf 12953460911) (lf 126456320278586) (lf 12953460911) (lf 12953460911)) (lf 8486430125394151096454) (lf 139103053717661)) (node (node (lf 50031738724379) (lf 95667712540696) (lf 50031738724379) (lf 50031738724379)) (lf 100617260679318) (lf 114912858267791) (lf 133056612294850))) (node (node (node (lf 13355786375) (lf 16980484331) (lf 13355786375) (lf 13355786375)) (node (lf 1008894837687255184) (lf 16241279006) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139100906021021) (lf 14295916693)) (node (node (lf 113811198713999) (lf 68727597867123) (lf 113811198713999) (lf 113811198713999)) (node (lf 1941675) (lf 102266795671606) (lf 1941675) (lf 1941675)) (lf 106115490054304) (lf 136904298930377)) (node (node (lf 100615582834835) (lf 68727262117948) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953460881) (lf 138550948364346) (lf 12953460881) (lf 12953460881)) (lf 15638077641) (lf 1761487)) (node (node (lf 85772310036618) (lf 95667980976156) (lf 85772310036618) (lf 85772310036618)) (lf 136901614297241) (lf 14027448525) (lf 127558852821158))) (node (node (node (lf 13356032135) (lf 15839592624) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 102266258800686) (lf 127005875364007) (lf 127005875364007)) (lf 532535) (lf 48384350765126)) (node (node (lf 114909770817679) (lf 139104933028053) (lf 114909770817679) (lf 114909770817679)) (node (lf 1941693) (lf 123157516910646) (lf 1941693) (lf 1941693)) (lf 1663171) (lf 1810525)) (node (node (lf 118209782145159) (lf 139104597409980) (lf 118209782145159) (lf 118209782145159)) (node (lf 133602945163411) (lf 12885639232) (lf 133602945163411) (lf 133602945163411)) (lf 129206509478091) (lf 53332488618016)) (node (node (lf 35736342749213) (lf 123155772080156) (lf 35736342749213) (lf 35736342749213)) (lf 846779546229620890) (lf 15101206733) (lf 16712016103))) (node (node (node (lf 11476787339) (lf 134706483716307) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (lf 483375) (lf 972895731106496662)) (node (node (lf 12013723795) (lf 66527433523256) (lf 12013723795) (lf 12013723795)) (node (lf 96218677297294) (lf 113262180548666) (lf 96218677297294) (lf 96218677297294)) (lf 1745101) (lf 68725987057693)) (node (node (lf 88520954929289) (lf 100065222246416) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 133053792796736) (lf 100617327796375) (lf 100617327796375)) (lf 15906611405) (lf 63229100089443)) (node (node (lf 53330676293663) (lf 12885426206) (lf 53330676293663) (lf 53330676293663)) (lf 102816283967642) (lf 1728595) (lf 59380809351242)))) (node (node (node (node (lf 1597579) (lf 129207784521898) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 15033171998) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472891) (lf 1089987672217763986)) (node (node (lf 43432789811215) (lf 1099011914909499570) (lf 43432789811215) (lf 43432789811215)) (node (lf 129205167055019) (lf 133052584837166) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 66526963769369)) (node (node (lf 116558702747794) (lf 136905573990584) (lf 116558702747794) (lf 116558702747794)) (node (lf 11879702673) (lf 128655343566906) (lf 11879702673) (lf 11879702673)) (lf 14027399367) (lf 139103053652125)) (node (node (lf 50031738740763) (lf 102264782405656) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 14027448463) (lf 57181517660230))) (node (node (node (lf 10134610055) (lf 2072813) (lf 10134610055) (lf 10134610055)) (node (lf 1008911880453062808) (lf 16643981342) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 12953559197) (lf 14832836821)) (node (node (lf 113811198697611) (lf 139104933028083) (lf 113811198697611) (lf 113811198697611)) (node (lf 1548465) (lf 105565330604086) (lf 1548465) (lf 1548465)) (lf 106115489988768) (lf 50583642456090)) (node (node (lf 100615582834823) (lf 68726725247036) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466419) (lf 13087801408) (lf 1466419) (lf 1466419)) (lf 15638012041) (lf 15034138830)) (node (node (lf 17044242358287) (lf 100066027552796) (lf 17044242358287) (lf 17044242358287)) (lf 136351858475160) (lf 14027448521) (lf 127558852591782))) (node (node (node (lf 109960827576454) (lf 15839396016) (lf 109960827576454) (lf 109960827576454)) (node (lf 100067236438150) (lf 105564793733166) (lf 100067236438150) (lf 100067236438150)) (lf 532527) (lf 48384350765078)) (node (node (lf 7674638256168252833928) (lf 138554908754132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768768688294) (lf 138550679928886) (lf 96768768688294) (lf 96768768688294)) (lf 1728707) (lf 68725987057755)) (node (node (lf 819738705199775878) (lf 139104597278908) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957927) (lf 123158187999296) (lf 101717107957927) (lf 101717107957927)) (lf 927853687049044106) (lf 53332220182560)) (node (node (lf 53328528793629) (lf 11677319198) (lf 53328528793629) (lf 53328528793629)) (lf 103366643826858) (lf 14027432081) (lf 136904835915977))) (node (node (node (lf 13624270987) (lf 133605898215603) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 11677679662) (lf 12550791339) (lf 12550791339)) (lf 483359) (lf 1777753)) (node (node (lf 14161207443) (lf 136905641238713) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 117660227125306) (lf 12953460911) (lf 12953460911)) (lf 116561924391106) (lf 139103322218709)) (node (node (lf 7969822186296669536392) (lf 105562780467216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167352135846) (lf 138551351017536) (lf 101167352135846) (lf 101167352135846)) (lf 43985767317518) (lf 133606435250403)) (node (node (lf 35736342732825) (lf 1597470) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 63228026216531) (lf 58830449360938)))))
set_option maxRecDepth 65536 in
private def p1238218 : Prog := (q (q (q (q (q (q (q (q (w 0x13e027809301c5 0x3da170c16903ad 0x68411d42e381a6 0xabc091827c85cb) (w 0xb9e0628130855f 0x2a08dc11b04f5 0xaec00542e9859e 0x4b405781308577)) (q (w 0x7040df813e85d7 0x44c08f827c85db 0xbc6158800a85df 0xbce052802f0179) (w 0x9e217ac01b0179 0x29c1024115822a 0xbe6062812a85ef 0x6ba17dc1df0405))) (q (q (w 0x32409742fd82fe 0x3a404482ea85ff 0x9dc08f82948603 0x49408e827a8607) (w 0x2540f7411d8606 0xc0e04a80bc83df 0x45e13e811704ed 0x45c08c8125052d)) (q (w 0xc1605680b6822f 0xbd605282f501f5 0x77614681dd0515 0xc1e01780a50171) (w 0x85c10a814d03f5 0xa740d082a88613 0x2ac05a82048617 0x3e405580fc861b)))) (q (q (q (w 0xa44116828e861f 0xc4e07f824c8623 0x9320b7c16f027d 0x7c10343158202) (w 0x2bc05c4317803a 0x7cc11e43198156 0x7ee0fd82128637 0x3920bcc179027d)) (q (w 0x8ac126421381a6 0xc7e1178252863b 0x74a127c1bb049d 0x52c00c43218346) (w 0x5d40bc400d801a 0x54c03181b08033 0xc8e0d3823c82f3 0x57e013816b02bd))) (q (q (w 0x662192c1b903a5 0x6f40e941998282 0x436086826c83a7 0x752193c1230525) (w 0x5a40e8432982d2 0xcae0dd81b083a3 0x34c149432d84da 0x472197c11d0246)) (q (w 0x50a198c117020e 0x560f581ed002a 0x38a0f5c061035d 0x6dc0ea41ed81d6) (w 0x8860ed82208667 0xc3219ac17503f5 0x8bc18f825502b2 0x8140548216845f))))) (q (q (q (q (w 0xa6409f815502da 0x5440af41558416 0x2a4065820504b6 0x1ec0ea40a9842e) (w 0x2a40b4817704b6 0x4fc11782ab036e 0x55414d820b0532 0x45a054c2a104ee)) (q (w 0x2a40ba82170192 0x2a614c813f0416 0x19c031810d0529 0xaac198825880cf) (w 0x96c13b807b0666 0x640ad81770542 0x82c05481fb02d2 0x582054c299027e))) (q (q (w 0xa7a065c25b004e 0x33412d40a98152 0x1ee03e807b052e 0x894066c32f04ed) (w 0x5560548231021b 0x45a0adc1d103f5 0xc9c13b41758112 0x6fe0df825282ef)) (q (w 0x32e0bd81690195 0xa6c13b814103f6 0x56a0e8c2a30396 0xa84185829f036e) (w 0x43411982ab03a2 0x82c0548155053a 0xca403d830882b7 0x8cc15581b703f6)))) (q (q (q (w 0xa8413b829f021a 0x2a40aa815b0392 0x334114407b8416 0x6ba03dc07b03be) (w 0x3ac12340a980c6 0xa4c06581fb021b 0x9dc08b81410246 0xa8c10581cb0536)) (q (w 0xa6409f818b0312 0x78a065c29d00f6 0xe402341558272 0x11e09b81848073) (w 0x61a0a1c1330285 0x4d40ab4137826e 0x4ce0998144826b 0x2a0a2c13903c1))) (q (q (w 0x604065415784fe 0x32e14c807b027e 0x67c0f982430669 0x88c0ed819503ce) (w 0x1ec065817d0416 0x1bc0b1415b8546 0x8040a881b30336 0x5f4105815b043a)) (q (w 0x11c0228277053e 0x50403d80cb027a 0x72414e81cb0536 0x2ac12c406f8546) (w 0x25c070823f0472 0x1140a1822303e2 0x5640238001007e 0x72c00a8135027a)))))) (q (q (q (q (q (w 0xbec10080230392 0x82c03d806f03be 0x10c18740158532 0x88c0c582288047) (w 0x8a40118046807f 0x93a011c0cd023a 0x6ec0bc40478202 0x184082832c80df)) (q (w 0x7fc04e80fd01ee 0x45c01f807b83b6 0xa940a9811d019a 0x72c14d8299027e) (w 0x88201fc015053e 0x8240d981fd02fa 0x8cc12b81bf00ce 0x4fc01f82ab05da))) (q (q (w 0xa6c0a982770532 0x54152829f0396 0x47403d8116807f 0xa940a980cd0046) (w 0x7240e5829b002a 0x96200ac03f027a 0xaac19881c10422 0x5614f803f002a)) (q (w 0x65a011c1c90539 0x99413b81a50096 0x2a01fc17f02ea 0x40c17f404b8022) (w 0x45c03dc11d00cf 0xa9c01f8022812f 0xa7c1548097002a 0xfe03081b28047)))) (q (q (q (w 0xa4c04bc0eb05d5 0x8c13b81170246 0x9b40dd80a8813b 0xa7c13b8117010a) (w 0x2a40bf829c8153 0x27400a82a70392 0x8d40864015853e 0x6ac00a82ab022e)) (q (w 0x8c0bb8299027e 0x7140e3813e802b 0x85c0a682148047 0x2a606980de813b) (w 0x4aa065c1bd03a9 0x344072410181d6 0x4ec09e8014826b 0x4f61078254802b))) (q (q (w 0x2620a1c1030255 0x8b4126409983ea 0x5660b6816e829b 0x56e10b80b5025d) (w 0x65a0b6c20f04b1 0x6e40d8416f82fe 0x33606682a682eb 0x9140bcc191046d)) (q (w 0x6160de824c8303 0x2e20c3c0e902ed 0x2d410b41898186 0x31e06380b88317) (w 0x10607d804101ed 0x2a0cac0c30611 0x254071419b807a 0x49409082788357))))) (q (q (q (q (w 0x33609280cc8243 0xab415c83010585 0x46c13c41af84ce 0x6c02081568237) (w 0x3ec05c80b70022 0x6c02541b1813e 0x27c025c0b9016e 0x27c02081230562)) (q (w 0x40c04f81b101f6 0x4840c341b381d2 0xab20c3c1b301d2 0x46c0d9c123023e) (w 0x61e0748187037b 0x61a0bac15302e9 0x4840bb4187817e 0x3a607481870243))) (q (q (w 0x5de07d80410095 0x45615781190229 0x6c20c3c1dd03d1 0x2dc04a8309016a) (w 0x6fe13d809f0186 0x8ac18882230519 0x45c17781be8383 0x6fe074811501da)) (q (w 0x3ec0e2c0c30095 0xae404f82cf038f 0x464074811705de 0x35c07a41d1837e) (w 0x1040e840f5816e 0x45c17782b9013e 0x7460df811901d2 0x6520eac1bb0639)))) (q (q (q (w 0x76e05a80b7012a 0xae404f81d1015e 0x45407681bf0232 0x3a607482ef022e) (w 0xb4a032c06502e9 0x652076c2d90282 0x5040b04175841e 0xbc409181568283)) (q (w 0x6fe097811482c3 0x3140df81030229 0xa120dfc1150242 0x4c05d41d18376) (w 0x2c40d841df801e 0x75414241e1816a 0x10c1358291044a 0x2bc084810b0096))) (q (q (w 0x34c07b80fd01fe 0xb9414141d584fe 0x2b405880b683c7 0x41e083812a8163) (w 0x44408582ef04f5 0x7760ee821a83cf 0x24c0ab83170171 0x7ee075814283d3)) (q (w 0x9220fec0f30379 0x25c14741ff81d6 0x7241318283034a 0x98a100c1fd023e) (w 0x25c1478287034e 0xbbc0fe811f0402 0x2fc088812a812f 0x6dc18982f88403))))))) (q (q (q (q (q (q (w 0x7405b421b8456 0xbe40888290803b 0x3ac143821b0223 0xa1c0d3828f021a) (w 0x86e1428263033e 0x47c13581bb0629 0x67c08681110456 0x7f410d8085050a)) (q (w 0x25e08f809705de 0xa0a088c0ab03b5 0x69614781a50392 0x7f410d8263012e) (w 0x69204bc11f05de 0x86c131809701d6 0x47408f81fd05de 0x224173409781e6))) (q (q (w 0x3a417341a581d2 0x2fc05081e883b7 0x4dc032821f0516 0x7340228281050a) (w 0xa0c0ce80e101c6 0x52c0ff828f0342 0xa1c074813b029e 0x20c135819f034a)) (q (w 0x9f408e81db00ba 0x47c079811b0226 0x24c00b4045812e 0x3a402e804501c6) (w 0x9f408e81db010e 0x3cc08d80970226 0x7340994017823e 0xa3c0d08283033a)))) (q (q (q (w 0x4ec0c68193021a 0x17c04a80930072 0xe60cf80e301c2 0x3fc10081850521) (w 0xa3c08682f90456 0xe402882830342 0x76c041826b002e 0x3a40cf81a5050e)) (q (w 0x47c13e811b012e 0x5e079811d0226 0x3d200ec01d0175 0x79201cc12b013e) (w 0x6fc0d940458272 0x176077814280a3 0x74a02fc16902b5 0x8f41474065802e))) (q (q (w 0x43c09580e701d6 0x9ac0f981fd002e 0x19608f829100ca 0x5a410c805f00e2) (w 0x72402c80e0812f 0x47c0238284817f 0x25c143808504d6 0x82402f811f0522)) (q (w 0x85c1078169042e 0xc22023c2ef02d2 0x2e405683190202 0x50202fc0bb012a) (w 0x47402f8025008e 0x25e0fe82ef01e6 0xcc0978035042d 0x2dc00e80ab015a))))) (q (q (q (q (w 0x25c14480ef812a 0x47408f805f0502 0x25e0fe82ef01e6 0x85c022816503e1) (w 0x39405080ad01aa 0x89a022c095016e 0x8ac188828d0306 0x5c40ac828703c6)) (q (w 0xa1a004c009051e 0x2410c80650396 0xc1409780d700e2 0x5d410580b5028a) (w 0xbc0ab80450612 0x17c0738283012e 0xbbc079811d023e 0x70411d400983fa))) (q (q (w 0x82c0a2830501ae 0xa3c00b830902ea 0x47c0fe811d01ce 0x240e680ef01e6) (w 0xbbc079811d00be 0xc6c10a400983fa 0x24c022c0b7015a 0x39c14780170012)) (q (w 0x3cc0fe811d023e 0x11606d80448013 0x7f400b80e70012 0x47c14780f3023a) (w 0x19600780e28013 0x7f400481110255 0x26079811d05de 0x2407581d90261)))) (q (q (q (w 0xa1a04bc2ef03fa 0x11c00b809703ae 0x3ac0988071023e 0x5e17781fd0012) (w 0x24075818b0255 0x2600b82ef03fa 0xbba00bc0f30239 0x260048017018a)) (q (w 0x9ec06281290361 0x27c0e340178012 0x85a000c0030002 0xec036404783b2) (w 0x9ec00b8066812f 0x2413d81430012 0x40c01c4017818a 0x39c0224039818a))) (q (q (w 0x43c08082f90596 0x14c15f81a3018a 0xe4004804d04ce 0x66416240458076) (w 0x5cc05d82bd012a 0xbe2033c009006a 0xc1406280db0316 0x23403380a1842e)) (q (w 0x31416181a3008a 0x14c01c8267057e 0x2402680490076 0x5c4019805e8073) (w 0xe4050808b018a 0x1600280c503be 0x3e201cc10305f1 0xec0de80390252)))))) (q (q (q (q (q (w 0xe2002c005007a 0x3ac088403981d2 0x314098812f00a2 0x7404f82ba807b) (w 0x77c00480db016e 0x32c1614045818a 0x136004827100e2 0x3740268089017d)) (q (w 0x62c16680b702d2 0x40c10080ab021e 0xbe406281df0012 0x5c01e8005008a) (w 0x5ac06582b6808b 0x41c12e82b504de 0x21c04480830566 0xbc402b830701d2))) (q (q (w 0x77c0028045037a 0xf40388123018a 0xe40de4005802e 0x6f408180008073) (w 0x1160e5808c8003 0x3ea026c09f0379 0x582028c1bd0036 0x6f408280510082)) (q (w 0x15e06280b90002 0x142016c02d0089 0x13405c81bd0206 0x7d402e4045818a) (w 0xcc01a82190136 0x2e402b802d008a 0xf4062804d016e 0x401c81bd002e)))) (q (q (q (w 0xbe406b80f68003 0x40c0628001016e 0x32c0d74039813e 0x5a4004812700b6) (w 0x1140ec808c808b 0x62c1668271006a 0xbe402f8201021e 0x1c409180c50012)) (q (w 0x401c8017007a 0xaf403782c0806b 0xb340748271005a 0xb22016c009058e) (w 0xb34115822d0446 0x21416181a70476 0xb2c1058145005a 0x99c02f8175032a))) (q (q (w 0x39c07480eb01ae 0x3140048095006a 0xe40008017007a 0xc8c0ec82c2805b) (w 0x2b410a821703e6 0xd407380e904ce 0x5c01e80090596 0x31401680b70072)) (q (w 0x14000802d03da 0x48406481fa8003 0x4aa002c001023a 0x8b411d80e70192) (w 0xaa415082ab034e 0x8ea00bc2a704ca 0x4ac18881a701ce 0xa34131828f050e))))) (q (q (q (q (w 0x400b81250192 0x403d4017800a 0xa7417e80cc805b 0xaac0dd81c901ee) (w 0x18c10b80ad041e 0x21400a826d0032 0x56092829f0532 0x69c170831b0431)) (q (w 0x39c03880150542 0x49413282a90252 0x14000811d01d2 0x92a00ac02d0192) (w 0x3dc069828d0622 0x2b410782910376 0x21413580470412 0x4a40648121023a))) (q (q (w 0xa140028001005a 0x5f40f54019802a 0x5c069822501f2 0x47411d822b027a) (w 0xa4200bc0010242 0x5c0da81b702da 0xa3c14381a7050a 0x5400c8263000a)) (q (w 0xb407380e90252 0x324000811d0286 0x3ec010806c8003 0x408a40058082) (w 0x1c4081812c802b 0x3ea00bc08104fa 0x408b40198212 0x2a400980e08043)))) (q (q (q (w 0x7c0ab402d81a6 0x5540d58303001e 0x78417b820303aa 0x7e004827b014e) (w 0x45a01ac16f0509 0x73a01cc0010186 0x4cc021817b033a 0x6c0b381570066)) (q (w 0x904004827b01fa 0x36c10a809d0316 0x2dc008809501ae 0x27c05780b50632) (w 0x3a4004827b01e2 0x6c201ec001022e 0x45c004827b0072 0xf600a803d0002))) (q (q (w 0xe001800702ad 0x1e11a818f048d 0x11601e81f50491 0xa3402281dd0511) (w 0x9ec067801505c6 0x67c19240458012 0x9541158205008a 0x14142815d002e)) (q (w 0x3dc011813f04d6 0x2413d80410006 0xa12003c03d000e 0xa340d4828305fa) (w 0x3ec030801505c6 0x1c0da800904f6 0x5c0fc8248802f 0x772003c007007a)))))))) (q (q (q (q (q (q (w 0x8ac1288289040a 0x6b4124824703ee 0xa1c17681c3000a 0xb8c146803d000e) (w 0xc07b80cf002a 0x16004827b0082 0xb8c146820d03b9 0x8ac07b80cf002a)) (q (w 0x9ec002825904ae 0x192003c2890012 0x7bc01040118022 0x4fc0fb82490292) (w 0x1c1088015007a 0x1412b8259046a 0x2413d80410006 0x16004827b0216))) (q (q (w 0xc62003c0d3046d 0xb8c00bc0fd0036 0x140c8800702f2 0x914004827b002a) (w 0x1e01e802102ae 0x60200dc0930179 0x2413d8007005a 0x160028015007a)) (q (w 0xd2003c0930041 0xb4141828d033e 0x1c07180550092 0x2413d8015007a) (w 0x8e06180b6800f 0x1c04c402d8042 0x61a003c005005a 0x9ec07080d3003e)))) (q (q (q (w 0xd600a803d0012 0x2413d81c501f9 0xa2401a80dd0006 0x7cc0488007012a) (w 0x160168015000a 0x1e00480fd04f5 0x71400380dd0045 0x61a003c0150006)) (q (w 0x7c04880e101a6 0x2413d8023000e 0x9240fa828903e6 0x1600a803d000a) (w 0x3da003c0110035 0x2bc00e4011802e 0x160028020802f 0x76070803b01f9))) (q (q (w 0x9ec002802d81a2 0x1600a803d0012 0x54068803d0039 0x55a00ec00904f6) (w 0x7407080130022 0x37c010800904f6 0x772009c03d002a 0x8c04a8289003e)) (q (w 0x1401e81e70622 0x34c14680cf003a 0x2413d80150026 0xa3c0e8814c803f) (w 0x9ac148828d000a 0x7c08b8331020a 0x2413d801301a6 0x45a002c0ff002a))))) (q (q (q (q (w 0x3ec00080390096 0x9ec00e8003000a 0x27c08b40038012 0xe001800904f6) (w 0xa002c05301c1 0x27c02040038002 0xe08c80028027 0x56001800105a1)) (q (w 0x4200ec0950161 0x2940634011814a 0xc405e401f8052 0x8e04f80c68043) (w 0x6603580a30031 0x52014c07704e5 0x34400240158396 0xa6014827c800b))) (q (q (w 0x3f201ac0530269 0x1f4135403981a2 0xb42014c0290102 0x27c05e403b81da) (w 0x9a4039827c807b 0x1e4130404184e6 0x1d4143404580ea 0xa601482d704ea)) (q (w 0x114131807f04d5 0x3c00d40418082 0x5e00b82f4801f 0x384074832104d1) (w 0xcc18c401b8372 0x24c00581cd0026 0x45c00482b9059e 0x27c01c4033822a)))) (q (q (q (w 0xae416780930016 0xe608a81170012 0x4cc0598147006d 0x7240e68177011e) (w 0x1a4021819d001a 0x27c01980c10072 0x2c00280e9012a 0x45416781170126)) (q (w 0x360cf80090572 0x1040e4832505ad 0x1a407482d504e6 0x2c0068039000a) (w 0x24c00482b9059e 0x552002c115022e 0x81c05a801d05c6 0x54c16d80a705ee))) (q (q (w 0x24c010400d82a2 0x6408480130016 0xc401e4019813e 0x7605281350016) (w 0x2415c82cf0031 0x57a018c115022e 0xba4015825f001a 0x9f401a8017017a)) (q (w 0x27c0e682d1022a 0xae00482b9022e 0x140af801f04bd 0x9f400482b9001a) (w 0x7341688115022e 0x4400540058056 0x24c002805301ba 0x2415c82cf0056)))))) (q (q (q (q (w 0x3f2002c115022e 0x27c00c8011012e 0x140e780dd0033 0x2415c82d705aa) (w 0x7e08a8117059e 0xae4052802f0311 0x6a015c1170012 0xa4015800b01a2)) (q (w 0x24c00f803104e6 0x45c00482b9059e 0x140e782d3022a 0x2a00dc2d705aa) (w 0x7401e8021005e 0x68c0cb400b826a 0x13c16e826902fe 0xb3c06c819b01a6))) (q (q (w 0x45408b80090572 0x64024800505a6 0x45c08a800b05aa 0xbcc16780090572) (w 0xb5400281cf0036 0xb5c08b80090572 0xec0068162800b 0x2415c8017012a)) (q (w 0x72c00a8115022e 0x2e00282d50392 0xb4005800705d1 0x45c00482b9013e) (w 0x8c12f4007822a 0xae40038025004e 0x5408b827d0012 0x3c02c4007800a)))) (q (q (w 0x5c06b80108017 0x3ec0bf803e801f 0x2dc10980af05ba 0x2c00682e90126) (w 0xb540e482d3002a 0x3c04f80e9000a 0xae408b8115000e 0xcac16f40078012)) (q (w 0x42c006806104e6 0x34400980fd0212 0x2415c809f000e 0xb5400a8115022e) (w 0x8003000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1238218 : (runProg 5 (evenMask 217) (s1238218,get4 s1238218 0) p1238218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  intro h31 h79 h84 h86 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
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
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u66 := Z3894
  have good : Claims4 f s1238218 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2747 u119 119) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,(R Z3969 u79 79),Z793,Z793⟩,Z1510,Z2093⟩,⟨⟨(R u65 Z238 65),(R (R Z2959 u123 123) u125 125),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1053 86),Z4025,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u63 (R u31 Z1571 31) 63),Z2229⟩,⟨⟨(R u65 Z449 65),Z3117,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1211 86),(R Z4055 u109 109),(R u86 Z1211 86),(R u86 Z1211 86)⟩,Z1763,Z2369⟩,⟨⟨Z618,Z3918,Z618,Z618⟩,(R (R Z1390 u95 95) u123 123),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z2537 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z822,(R Z3975 u79 79),Z822,Z822⟩,(R u86 Z1534 86),(R u98 Z2145 98)⟩,⟨⟨Z329,(R (R Z2964 u123 123) u125 125),Z329,Z329⟩,⟨(R u86 (R u82 Z1103 82) 86),Z4032,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,Z1644,Z2257⟩,⟨⟨Z512,(R (R Z3122 u123 123) u128 128),Z512,Z512⟩,⟨(R u120 (R u86 Z1223 86) 120),Z4062,(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩,(R u98 Z1827 98),(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨Z650,Z3925,Z650,Z650⟩,Z1426,Z2011,(R (R (R Z2616 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u86 Z2799 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z917,(R Z3980 u79 79),Z917,Z917⟩,(R u86 Z1541 86),(R u98 Z2157 98)⟩,⟨⟨Z345,Z2994,Z345,Z345⟩,⟨(R u86 (R u82 Z1115 82) 86),Z4037,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,(R (R Z1657 u95 95) u128 128),(R (R (R Z2300 u47 47) u61 61) u173 173)⟩,⟨⟨Z548,Z3220,Z548,Z548⟩,⟨Z1273,Z4067,Z1273,Z1273⟩,Z1852,(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,⟨⟨Z777,Z3945,Z777,Z777⟩,(R (R Z1446 u84 84) u90 90),(R u120 Z2045 120),(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R (R Z966 u81 81) u84 84),Z4021,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u63 (R u31 Z1563 31) 63),(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨(R u65 Z440 65),(R (R Z3017 u90 90) u114 114),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1179 u95 95) u119 119),Z4050,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u98 (R u65 Z1695 65) 98),Z2333⟩,⟨⟨(R Z560 u79 79),(R (R Z3227 u125 125) u128 128),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1370,Z4073,Z1370,Z1370⟩,(R u98 Z1936 98),(R u111 Z2470 111)⟩,⟨⟨Z783,(R Z3964 u79 79),Z783,Z783⟩,(R (R Z1496 u95 95) u125 125),(R u120 Z2054 120),(R u120 Z2690 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2748 u119 119) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z815,(R Z3970 u79 79),Z815,Z815⟩,(R u86 Z1528 86),Z2100⟩,⟨⟨(R u65 Z239 65),(R (R Z2960 u123 123) u125 125),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1057 86),Z4028,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u63 (R u31 Z1572 31) 63),Z2230⟩,⟨⟨(R u65 Z450 65),(R (R Z3118 u123 123) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z4056,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,Z1794,Z2371⟩,⟨⟨Z622,(R Z3919 u79 79),Z622,Z622⟩,(R (R Z1392 u95 95) u123 123),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z2538 u81 81) u114 114)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u120 (R u86 Z2783 86) 120),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z823,(R Z3976 u79 79),Z823,Z823⟩,(R u86 Z1535 86),(R u98 Z2151 98)⟩,⟨⟨Z332,Z2965,Z332,Z332⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4033,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,(R (R Z1654 u95 95) u128 128),Z2261⟩,⟨⟨Z519,(R (R (R Z3198 u61 61) u64 64) u190 190),Z519,Z519⟩,⟨(R u120 (R u86 Z1224 86) 120),Z4063,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,(R u98 Z1829 98),(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨Z652,(R Z3940 u79 79),Z652,Z652⟩,Z1427,Z2020,(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,Z4017,Z960,Z960⟩,(R u63 (R u31 Z1557 31) 63),(R u98 Z2163 98)⟩,⟨⟨(R Z348 u79 79),Z2997,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4038,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2302 u47 47) u61 61) u173 173)⟩,⟨⟨Z554,(R (R Z3224 u125 125) u128 128),Z554,Z554⟩,⟨Z1274,Z4068,Z1274,Z1274⟩,Z1866,(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨Z778,Z3946,Z778,Z778⟩,Z1447,(R u120 Z2047 120),Z2647⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4022,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u63 (R u31 Z1566 31) 63),(R (R (R Z2196 u47 47) u59 59) u171 171)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1180 u95 95) u119 119),Z4052,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u98 Z1736 98),Z2339⟩,⟨⟨Z565,Z3900,Z565,Z565⟩,⟨Z1375,Z4074,Z1375,Z1375⟩,(R u98 Z1942 98),Z2488⟩,⟨⟨Z786,(R Z3965 u79 79),Z786,Z786⟩,(R (R Z1497 u95 95) u125 125),(R u120 Z2057 120),(R (R Z2697 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2750 u119 119) u125 125),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z819,(R (R Z3971 u79 79) u109 109),Z819,Z819⟩,Z1529,(R Z2112 u109 109)⟩,⟨⟨Z300,(R (R Z2961 u123 123) u125 125),Z300,Z300⟩,⟨Z1063,Z4029,Z1063,Z1063⟩,(R u63 (R u31 Z1573 31) 63),Z2233⟩,⟨⟨(R u65 Z452 65),(R (R Z3119 u123 123) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u120 Z1217 120),Z4059,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z1795,Z2374⟩,⟨⟨Z628,Z3922,Z628,Z628⟩,(R (R Z1393 u95 95) u123 123),Z1991,(R (R Z2539 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u86 Z2788 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z825 u79 79),(R Z3978 u79 79),(R Z825 u79 79),(R Z825 u79 79)⟩,Z1536,(R u98 Z2152 98)⟩,⟨⟨Z336,Z2966,Z336,Z336⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4034,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,(R (R Z1655 u95 95) u128 128),Z2266⟩,⟨⟨Z541,(R (R (R Z3200 u61 61) u64 64) u190 190),Z541,Z541⟩,⟨(R u120 Z1228 120),Z4064,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u98 Z1837 98),(R u127 (R u111 Z2425 111) 127)⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z3943,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,Z1430,(R u120 Z2040 120),(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z961,Z4018,Z961,Z961⟩,(R u63 (R u31 Z1560 31) 63),(R (R (R Z2191 u47 47) u59 59) u171 171)⟩,⟨⟨Z388,Z3003,Z388,Z388⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4041,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,(R u98 (R u65 Z1692 65) 98),Z2329⟩,⟨⟨Z558,(R (R Z3225 u125 125) u128 128),Z558,Z558⟩,⟨Z1277,(R Z4069 u109 109),Z1277,Z1277⟩,Z1881,(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨Z780,Z3952,Z780,Z780⟩,(R Z1494 u95 95),(R u120 Z2051 120),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2946,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z4023,Z1023,Z1023⟩,(R u63 (R u31 Z1568 31) 63),(R Z2220 u123 123)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1181 u95 95) u119 119),Z4053,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u98 Z1739 98),Z2345⟩,⟨⟨Z596,Z3901,Z596,Z596⟩,⟨Z1381,Z4076,Z1381,Z1381⟩,(R u98 Z1948 98),Z2499⟩,⟨⟨Z787,(R Z3966 u79 79),Z787,Z787⟩,(R (R Z1499 u95 95) u125 125),Z2064,(R (R (R Z2721 u55 55) u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z2752 u119 119) u125 125),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z820,(R Z3972 u79 79),Z820,Z820⟩,Z1530,(R Z2115 u109 109)⟩,⟨⟨Z309,(R Z2962 u123 123),Z309,Z309⟩,⟨Z1064,Z4031,Z1064,Z1064⟩,Z1606,Z2242⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z3120 u123 123) u128 128),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u120 Z1218 120),Z4060,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u98 Z1826 98),Z2375⟩,⟨⟨Z634,Z3924,Z634,Z634⟩,Z1394,(R u111 Z1993 111),(R (R (R Z2615 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u120 (R u86 Z2794 86) 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z826 u79 79),(R Z3979 u79 79),(R Z826 u79 79),(R Z826 u79 79)⟩,(R u86 Z1540 86),(R u98 Z2154 98)⟩,⟨⟨Z342,Z2992,Z342,Z342⟩,⟨(R u86 (R u82 Z1113 82) 86),Z4035,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,(R (R Z1656 u95 95) u128 128),(R (R (R Z2299 u47 47) u61 61) u173 173)⟩,⟨⟨Z546,(R (R (R Z3201 u61 61) u64 64) u190 190),Z546,Z546⟩,⟨Z1235,Z4066,Z1235,Z1235⟩,(R u98 Z1841 98),(R u111 (R (R Z2430 u79 79) u109 109) 111)⟩,⟨⟨Z735,Z3944,Z735,Z735⟩,(R (R Z1444 u84 84) u90 90),(R u120 Z2043 120),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z964 u81 81) u84 84),Z4019,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u63 (R u31 Z1562 31) 63),(R (R (R Z2193 u47 47) u59 59) u171 171)⟩,⟨⟨Z405,(R (R Z3016 u90 90) u114 114),Z405,Z405⟩,⟨(R (R Z1177 u95 95) u119 119),Z4049,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u98 (R u65 Z1694 65) 98),Z2332⟩,⟨⟨(R Z559 u79 79),(R (R Z3226 u125 125) u128 128),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1369,Z4070,Z1369,Z1369⟩,(R Z1900 u109 109),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨Z781,(R Z3963 u79 79),Z781,Z781⟩,(R (R Z1495 u95 95) u125 125),(R u120 Z2053 120),Z2681⟩⟩,⟨⟨⟨(R u65 Z233 65),Z2958,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1051 86),(R Z4024 u109 109),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u63 (R u31 Z1569 31) 63),Z2223⟩,⟨⟨(R u65 Z447 65),Z3112,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1210 86),Z4054,(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2367⟩,⟨⟨Z615,Z3903,Z615,Z615⟩,⟨(R (R Z1389 u95 95) u123 123),Z4078,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R (R (R Z1982 u47 47) u55 55) u167 167),Z2525⟩,⟨⟨Z789,(R Z3968 u79 79),Z789,Z789⟩,Z1500,Z2076,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1238218 ok1238218)
