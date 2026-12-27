import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2522281 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469810204) (lf 90119) (lf 90119)) (lf 7315267629) (lf 14027432139) (lf 13577380161131920359472)) (node (node (lf 113809185431691) (lf 119859250413626) (lf 113809185431691) (lf 113809185431691)) (lf 63225475784723) (lf 1744981) (lf 3187075)) (node (node (lf 10537361547) (lf 131957099724906) (lf 10537361547) (lf 10537361547)) (lf 846779546229620890) (lf 53332555816989) (lf 3440961)) (node (lf 1482925) (lf 1745101) (lf 1941733) (lf 3408249))) (node (node (node (lf 4765048839) (lf 13825761358) (lf 4765048839) (lf 4765048839)) (lf 1360113478899417102) (lf 114912858300615) (lf 2007157)) (node (node (lf 82209907429036952849072136) (lf 128655746220096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 93091568025198314593337364) (lf 9003002018649834406036) (lf 3211535)) (node (lf 51131384569883) (lf 68723570810909) (lf 139103322218715) (lf 3244363)) (node (lf 92370185240710) (lf 5973286983) (lf 108807456308923179341512744) (lf 3473791))) (node (node (node (lf 5033287691) (lf 16912449571) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 62127843434513) (lf 1693423836420964440)) (node (node (lf 14161191059) (lf 128656685744206) (lf 14161191059) (lf 14161191059)) (lf 31339772813337) (lf 53332287234073) (lf 3326245)) (node (lf 10335993998) (lf 139101174472861) (lf 9298167940976408625308) (lf 3490145)) (node (lf 12416524425) (lf 14564270217) (lf 1062978719843958954) (lf 128652524994576))) (node (node (node (lf 86321394720907) (lf 12482723894) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607919) (lf 132506252353737) (lf 139104060407996)) (node (node (lf 1237139) (lf 15033319520) (lf 1237139) (lf 1237139)) (lf 12416614568) (lf 12765570287955624935450) (lf 3424567)) (node (lf 1335331) (lf 11806492703664302850080) (lf 15101296848) (lf 3309933)) (node (lf 129204361732267) (lf 120410282221707) (lf 139104127639757) (lf 1875992)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 15906513101) (lf 132506990739664)) (node (node (lf 13892722831) (lf 12483084346) (lf 13892722831) (lf 13892722831)) (lf 63225878437907) (lf 6241853525) (lf 3293443)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 51133398229021) (lf 3547567)) (node (lf 1368103) (lf 1630279) (lf 57731273252903) (lf 3539321))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 114363102478534) (lf 68727329415253)) (node (node (lf 792713258540826760) (lf 13825065027) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685090997) (lf 14564253847) (lf 3277079)) (node (lf 51131384569869) (lf 106115557187765) (lf 139103053766813) (lf 3490127)) (node (lf 7046766631) (lf 5436416009) (lf 1925227) (lf 85771570872336))) (node (node (node (lf 80396297311661228071944203) (lf 105564793733166) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 35737416572945) (lf 62128917192721) (lf 2072701)) (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 4362543159) (lf 15101272265) (lf 3244331)) (node (lf 10335993998) (lf 9298023808194401697964) (lf 1843297) (lf 3342691)) (node (lf 32438747504683) (lf 58829174317131) (lf 62129722712141) (lf 10469212184))) (node (node (node (lf 918828891648401546) (lf 14630469686) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030833297) (lf 8855378520966094717072) (lf 25636634718)) (node (node (lf 48929945346057) (lf 15704342629) (lf 48929945346057) (lf 48929945346057)) (lf 32439015923739) (lf 121510733373595) (lf 3359035)) (node (lf 811043) (lf 12953551032) (lf 63229100089443) (lf 3408241)) (node (lf 129204361715851) (lf 129207314768011) (lf 139104127393965) (lf 933912)))) (node (node (node (node (lf 1335443) (lf 11678277678) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 1695823) (lf 1085497268139327664)) (node (node (lf 113811198697611) (lf 138550948364346) (lf 113811198697611) (lf 113811198697611)) (lf 1482805) (lf 14564368595) (lf 3449251)) (node (lf 14698111115) (lf 68723570860085) (lf 68725987057741) (lf 3260741)) (node (lf 30239724199943) (lf 12027736542807803314182) (lf 1612345298024710182) (lf 3391869))) (node (node (node (lf 13356032135) (lf 835619) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 1712209) (lf 112434676543674628493180980)) (node (node (lf 936845489248239752) (lf 15704342595) (lf 936845489248239752) (lf 936845489248239752)) (lf 16443220149) (lf 1728663) (lf 3490073)) (node (lf 121508719730829) (lf 139100906021045) (lf 123709890863261) (lf 3359067)) (node (lf 7046766601) (lf 14027399367) (lf 1630362445917470762) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 123156980039726) (lf 10403045515) (lf 10403045515)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 14020102025498824900668)) (node (node (lf 10182981059645553156114) (lf 131956025983066) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737953542169) (lf 52233044189211) (lf 3440943)) (node (lf 35736342732817) (lf 35738222010417) (lf 53332287299617) (lf 3457383)) (node (lf 58827831894059) (lf 58829174300683) (lf 68727060930637) (lf 442392))) (node (node (node (lf 25839664226311) (lf 835638) (lf 25839664226311) (lf 25839664226311)) (lf 132504104607889) (lf 63227623530515) (lf 8658067521)) (node (node (lf 32437539397651) (lf 933989) (lf 32437539397651) (lf 32437539397651)) (lf 1414162721943142426) (lf 120960977617050) (lf 3506491)) (node (lf 1859747) (lf 581699) (lf 15302680738) (lf 3506545)) (node (lf 8633913990596238000266) (lf 1679437) (lf 1974385) (lf 95667980976156)))) (node (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (lf 26941189349391) (lf 12322848423588720623686) (lf 1666395641519816786)) (node (node (lf 13892968591) (lf 123158187999296) (lf 13892968591) (lf 13892968591)) (lf 4094107701) (lf 16443449557) (lf 3383707)) (node (lf 1286173) (lf 35738221977629) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 13893165191) (lf 7047274569) (lf 3359103))) (node (node (node (lf 109962438189190) (lf 16107044899) (lf 109962438189190) (lf 109962438189190)) (lf 62125695688749) (lf 62127843434569) (lf 7852597337)) (node (node (lf 3422773267) (lf 123159127523406) (lf 3422773267) (lf 3422773267)) (lf 1396146674501730326) (lf 6510288981) (lf 3195173)) (node (lf 990895282651873420) (lf 106115557138589) (lf 8265136760400524181660) (lf 3244381)) (node (lf 15637749927) (lf 14564335817) (lf 129758144512202) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 128654538260526) (lf 13624369291) (lf 13624369291)) (lf 106114751783081) (lf 123709085573265) (lf 139104127525053)) (node (node (lf 1237015) (lf 15369764960) (lf 1237015) (lf 1237015)) (lf 4362543145) (lf 52232909905995) (lf 3211569)) (node (lf 53328528744465) (lf 70922862469153) (lf 106390194929471083827036192) (lf 3441003)) (node (lf 90068884478223274941366282) (lf 99740291233316286277107722) (lf 110016824881924623227781164) (lf 13825064984))) (node (node (node (lf 43433863536647) (lf 16912449590) (lf 43433863536647) (lf 43433863536647)) (lf 1466419) (lf 14698586323) (lf 8657969249)) (node (node (lf 50031738724379) (lf 15704342630) (lf 50031738724379) (lf 50031738724379)) (lf 846779546229620890) (lf 1810525) (lf 3326269)) (node (lf 1482915) (lf 11953940565911115726914) (lf 893029) (lf 3309941)) (node (lf 4094009387) (lf 6241787981) (lf 62129454063665) (lf 10469531676))))) (node (node (node (node (node (lf 155659) (lf 15369207836) (lf 155659) (lf 155659)) (lf 4094009357) (lf 14832738507) (lf 132507057856721)) (node (node (lf 9731956871) (lf 123157785346106) (lf 9731956871) (lf 9731956871)) (lf 32439284424723) (lf 5973385299) (lf 3195139)) (node (node (lf 12550643867) (lf 15704408170) (lf 12550643867) (lf 12550643867)) (lf 102816283967642) (lf 68725718605909) (lf 3473729)) (node (lf 1876141) (lf 1876173) (lf 2007269) (lf 3424633))) (node (node (node (lf 9597689991) (lf 14630469667) (lf 9597689991) (lf 9597689991)) (lf 1360113478899384334) (lf 114912858300559) (lf 8389566579)) (node (node (lf 97316511015053) (lf 131954281152576) (lf 97316511015053) (lf 97316511015053)) (lf 12416622771) (lf 14564352199) (lf 3375377)) (node (lf 51129505521685) (lf 68723570745373) (lf 123709890977949) (lf 3342667)) (node (lf 1384489) (lf 7047028807) (lf 132506789159081) (lf 3506559))) (node (node (node (lf 2885902347) (lf 16912769148) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 62128917192781) (lf 1693423836420964408)) (node (node (lf 10403111059) (lf 131955220676686) (lf 10403111059) (lf 10403111059)) (lf 3825655861) (lf 6510288921) (lf 3162407)) (node (lf 1261718) (lf 139100905971869) (lf 6510338139) (lf 3514795)) (node (lf 15637881001) (lf 15638012041) (lf 129207784521898) (lf 131951059927056))) (node (node (node (lf 112709673787531) (lf 12885426230) (lf 112709673787531) (lf 112709673787531)) (lf 132503030849681) (lf 123709085524113) (lf 1139544861982818492)) (node (node (lf 1237127) (lf 138553498501216) (lf 1237127) (lf 1237127)) (lf 12886417576) (lf 12765570287405265141786) (lf 3473719)) (node (lf 319523) (lf 96718788228420168508112928) (lf 15101264080) (lf 3342701)) (node (lf 129205167038635) (lf 129207314800843) (lf 139104127639725) (lf 835608)))) (node (node (node (node (lf 1335431) (lf 10469916700) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 14027432077) (lf 132506990739632)) (node (node (lf 113811198713999) (lf 128655343566906) (lf 113811198713999) (lf 113811198713999)) (lf 102816485367955) (lf 7852466261) (lf 3326211)) (node (node (lf 12550627475) (lf 16912449650) (lf 12550627475) (lf 12550627475)) (lf 35738222026781) (lf 68725718605853) (lf 3178821)) (node (lf 30239724216359) (lf 56630151028807) (lf 1612345848116297798) (lf 3187075))) (node (node (node (lf 13355835527) (lf 1876003) (lf 13355835527) (lf 13355835527)) (lf 96768768688294) (lf 114363102478478) (lf 68727329415221)) (node (node (lf 936828446616682632) (lf 15033172035) (lf 936828446616682632) (lf 936828446616682632)) (lf 12416622741) (lf 1777815) (lf 3293463)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 139103322218709) (lf 3162451)) (node (lf 3825606697) (lf 7047159881) (lf 59930565173291) (lf 10939924496))) (node (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (lf 62126769446953) (lf 123709085573325) (lf 68727329366077)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 31339772715033) (lf 123159866671304) (lf 3309867)) (node (lf 18143888220177) (lf 9298010295745849426076) (lf 53332555800657) (lf 3359079)) (node (lf 58827026571307) (lf 58829040082955) (lf 62129722712109) (lf 286744))) (node (node (node (lf 918828892453707914) (lf 15033172022) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751733905) (lf 8855446076609772716176) (lf 1056893)) (node (node (lf 84628054252200188107210772) (lf 15705350250) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414163272303001642) (lf 120410684874907) (lf 3391803)) (node (lf 1368227) (lf 12953551024) (lf 106993846205060452603936802) (lf 3441009)) (node (lf 129205167022219) (lf 981897982156300426) (lf 8855504637150434525356) (lf 16912449560)))) (node (node (node (node (lf 89070240874630) (lf 442403) (lf 89070240874630) (lf 89070240874630)) (lf 15906349229) (lf 44535523139655) (lf 64329148555347)) (node (node (lf 11745222791) (lf 12885450816) (lf 11745222791) (lf 11745222791)) (lf 3825639475) (lf 14832804051) (lf 3482023)) (node (lf 14698373275) (lf 33539064438813) (lf 53332555702301) (lf 3293509)) (node (lf 56628540203047) (lf 13893181639) (lf 1908841) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 1335398) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 53331750412365) (lf 138554908639412)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 16443154581) (lf 1630359) (lf 3490077)) (node (lf 846763051944411276) (lf 103916399599773) (lf 139103322218653) (lf 3391835)) (node (lf 89464347826477860678582280) (lf 14564270279) (lf 1630362445917274154) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 11677769774) (lf 11476787339) (lf 11476787339)) (lf 106114751783085) (lf 132505178595529) (lf 14020102025498824769596)) (node (node (lf 99516339626131) (lf 14630666330) (lf 99516339626131) (lf 99516339626131)) (lf 4362543157) (lf 51133398278219) (lf 3457327)) (node (lf 53328528777233) (lf 35738222010401) (lf 106390194929471084095537232) (lf 3211625)) (node (lf 58827026554891) (lf 58829979607051) (lf 68727060930605) (lf 12482723864))) (node (node (node (lf 43431850270727) (lf 15704342582) (lf 43431850270727) (lf 43431850270727)) (lf 7084346957107568115856) (lf 63228026183699) (lf 1056881)) (node (node (lf 50029725442067) (lf 1876082) (lf 50029725442067) (lf 50029725442067)) (lf 103916399648923) (lf 120960977551514) (lf 3522875)) (node (lf 10773348927599370633250) (lf 614467) (lf 1876069) (lf 3359091)) (node (lf 8633913991695749628042) (lf 5436448843) (lf 62129722695761) (lf 10469425180)))) (node (node (node (node (lf 4764852231) (lf 12885426211) (lf 4764852231) (lf 4764852231)) (lf 26941189316623) (lf 12322848423588720623630) (lf 1666395641519816754)) (node (node (lf 7600842263877932630150) (lf 12885729344) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3825639445) (lf 14564368533) (lf 3490059)) (node (lf 18143888236565) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3260743)) (node (lf 88859811120682653817520134) (lf 113263121064070) (lf 7047274537) (lf 3383707))) (node (node (node (lf 109962438246537) (lf 16107462768) (lf 109962438246537) (lf 109962438246537)) (lf 35737416622121) (lf 44535523123217) (lf 7852597305)) (node (node (lf 5570453523) (lf 13825253454) (lf 5570453523) (lf 5570453523)) (lf 1396146124410372118) (lf 53332287332377) (lf 3227941)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 9298167940976811344028) (lf 3318163)) (node (lf 12416589993) (lf 15638077641) (lf 129758144512170) (lf 123154966773776))) (node (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (lf 97318524493969) (lf 132505178595473) (lf 139104597410012)) (node (node (lf 30238247673875) (lf 15033221216) (lf 30238247673875) (lf 30238247673875)) (lf 4362543129) (lf 50033349713947) (lf 3424565)) (node (lf 53330676293657) (lf 11806492703664571351088) (lf 123709890961617) (lf 3457387)) (node (lf 90068884532266470469812234) (lf 120410416455883) (lf 139104396091627) (lf 14630469656))) (node (node (node (lf 9961593089371192508422) (lf 105565599039546) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 32439284441139) (lf 14295916691) (lf 8657969217)) (node (node (lf 50031738707987) (lf 16107044966) (lf 50031738707987) (lf 50031738707987)) (lf 103366643826858) (lf 53332555817045) (lf 3350935)) (node (lf 1417385) (lf 1679561) (lf 958565) (lf 3342709)) (node (lf 7315234859) (lf 7315529805) (lf 13577380161132188991568) (lf 113260167282716))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469818396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 15906480331) (lf 132507057856689)) (node (node (lf 113809185431687) (lf 12483076154) (lf 113809185431687) (lf 113809185431687)) (lf 63225878470707) (lf 6241820755) (lf 3219847)) (node (node (lf 14698127515) (lf 138554169589866) (lf 14698127515) (lf 14698127515)) (lf 1548349) (lf 51133398294557) (lf 3506497)) (node (lf 1876149) (lf 1876181) (lf 57731273482311) (lf 3449251))) (node (node (node (lf 13355786375) (lf 14631067738) (lf 13355786375) (lf 13355786375)) (lf 1360112928808026126) (lf 114912858267791) (lf 7852679253)) (node (node (lf 114910844559503) (lf 12885835840) (lf 114910844559503) (lf 114910844559503)) (lf 12685058227) (lf 1777875) (lf 3490065)) (node (lf 51131384602653) (lf 95507501207548606221221916) (lf 139103053766869) (lf 3359055)) (node (lf 3288670247) (lf 5973352521) (lf 131957033566376) (lf 3539327))) (node (node (node (lf 5033385995) (lf 11677384750) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 62128917192777) (lf 1693423836420833336)) (node (node (lf 12013723795) (lf 13825359950) (lf 12013723795) (lf 12013723795)) (lf 35737953558569) (lf 5973286937) (lf 3522857)) (node (lf 1261710) (lf 139100905906333) (lf 6510338127) (lf 3162467)) (node (lf 15637749897) (lf 1663051) (lf 1941613) (lf 9664610320))) (node (node (node (lf 112710479093899) (lf 548918) (lf 112710479093899) (lf 112710479093899)) (lf 106114751766673) (lf 132506252353681) (lf 1139544861982818492)) (node (node (lf 31338296188951) (lf 835685) (lf 31338296188951) (lf 31338296188951)) (lf 1531963) (lf 121510733439179) (lf 3506487)) (node (lf 352291) (lf 106115557171377) (lf 123709823844560) (lf 3285391)) (node (lf 102816082649227) (lf 120410416439435) (lf 139104396091597) (lf 15704342552)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 15906611405) (lf 132506990543024)) (node (node (lf 11745222795) (lf 131953878499386) (lf 11745222795) (lf 11745222795)) (lf 102266662445218) (lf 5973385237) (lf 3350935)) (node (lf 14698111123) (lf 68723839311931) (lf 68725987057749) (lf 3195205)) (node (lf 56628003282983) (lf 56630151012359) (lf 1612345848116297766) (lf 3219847))) (node (node (node (lf 11208417415) (lf 1335397) (lf 11208417415) (lf 11208417415)) (lf 96768768688270) (lf 114363102445710) (lf 8389566549)) (node (node (lf 936845489248256140) (lf 1876035) (lf 936845489248256140) (lf 936845489248256140)) (lf 16443187381) (lf 1728711) (lf 3375385)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 123709890928797) (lf 3277139)) (node (lf 7046832169) (lf 5973286921) (lf 59930564976683) (lf 95667175669776))) (node (node (node (lf 10403029131) (lf 113261375242286) (lf 10403029131) (lf 10403029131)) (lf 62125695639569) (lf 132505178595533) (lf 68727329235005)) (node (node (lf 14161436819) (lf 14630568026) (lf 14161436819) (lf 14161436819)) (lf 3825655849) (lf 1794139) (lf 3359023)) (node (lf 35736342732825) (lf 9298023808193998979228) (lf 53332555800609) (lf 3408231)) (node (lf 58827831877675) (lf 58829979639883) (lf 68726792478797) (lf 1335320))) (node (node (node (lf 1171471) (lf 827446) (lf 1171471) (lf 1171471)) (lf 132504104607913) (lf 1728595) (lf 8658067569)) (node (node (lf 84628054252200188107210760) (lf 16107044965) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1414163272303001626) (lf 120960977617098) (lf 3440955)) (node (lf 1400995) (lf 12953518256) (lf 106994141352965631956762658) (lf 3457393)) (node (lf 6862972516324592599178) (lf 1053955576194228362) (lf 9298226494919463764140) (lf 10469269532)))) (node (node (node (node (lf 1105927) (lf 1335350) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 44535523106831) (lf 64329148424243)) (node (node (lf 13892706439) (lf 113262583201856) (lf 13892706439) (lf 13892706439)) (lf 4094074931) (lf 16443416787) (lf 3514795)) (node (lf 120409073868947) (lf 68723570860077) (lf 68725987057693) (lf 3342661)) (node (lf 56628003266567) (lf 113812943986823) (lf 7584161895) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 15704342563) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 62127843434573) (lf 134705476960436)) (node (node (lf 3422740499) (lf 933955) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828646) (lf 118761350283414) (lf 3244321)) (node (lf 990878240020267148) (lf 139100906021037) (lf 139103053717661) (lf 3473755)) (node (lf 11879653543) (lf 15638012103) (lf 1630361895557480490) (lf 9664225296))) (node (node (node (lf 13624270987) (lf 15369355310) (lf 13624270987) (lf 13624270987)) (lf 97318524526737) (lf 114912858284177) (lf 14020102025498287898684)) (node (node (lf 117108525670547) (lf 138553095848026) (lf 117108525670547) (lf 117108525670547)) (lf 3825639449) (lf 51133398278171) (lf 3506479)) (node (lf 53330676293661) (lf 35738221944865) (lf 106390194929471084095537184) (lf 3359083)) (node (lf 58827831861259) (lf 99739700883462732043010058) (lf 110016382146554406048989228) (lf 12885426200))) (node (node (node (lf 43433863553039) (lf 16107044918) (lf 43433863553039) (lf 43433863553039)) (lf 8855234388183685070992) (lf 12470404363979179180050) (lf 1056865)) (node (node (lf 32437539397643) (lf 16912449637) (lf 32437539397643) (lf 32437539397643)) (lf 103916399583387) (lf 990912328639266970) (lf 3244349)) (node (lf 1384611) (lf 680003) (lf 827491) (lf 3391859)) (node (lf 1417261) (lf 6241755211) (lf 62129722695729) (lf 102265050841116)))) (node (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (lf 25841409253391) (lf 12322848423588720590862) (lf 1666395641519685682)) (node (node (lf 1187857) (lf 15369502784) (lf 1187857) (lf 1187857)) (lf 7852204085) (lf 16443482325) (lf 3178765)) (node (lf 51129505521691) (lf 68723839311917) (lf 123709890978005) (lf 3293511)) (node (lf 96218610196615) (lf 1646665) (lf 7584161865) (lf 3408255))) (node (node (node (lf 1138699) (lf 933923) (lf 1138699) (lf 1138699)) (lf 26941189333009) (lf 62128917192783) (lf 7852466233)) (node (node (lf 10134659219) (lf 15369617486) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 5973385241) (lf 3260709)) (node (lf 990895282651824268) (lf 106115557073053) (lf 9298167940976811278492) (lf 3375457)) (node (lf 11879653513) (lf 14027399305) (lf 1062978719843958954) (lf 15369109520))) (node (node (node (lf 9887797121270329483274) (lf 11677876270) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849705) (lf 132506252353741) (lf 139104597409980)) (node (node (lf 30238247673863) (lf 128657893703776) (lf 30238247673863) (lf 30238247673863)) (lf 3825541145) (lf 12765570287955625001034) (lf 3359031)) (node (lf 53330676293649) (lf 11806492703664571351072) (lf 123709823844560) (lf 3178861)) (node (lf 102816082665643) (lf 129206509478091) (lf 132507057873101) (lf 15033171992))) (node (node (node (lf 9731956875) (lf 12482797626) (lf 9731956875) (lf 9731956875)) (lf 63225610018867) (lf 14698569875) (lf 8657838145)) (node (node (lf 50031738707979) (lf 933990) (lf 50031738707979) (lf 50031738707979)) (lf 103366643826842) (lf 53332555817037) (lf 3375425)) (node (lf 1482921) (lf 1745097) (lf 1876195) (lf 3252619)) (node (lf 4094042157) (lf 5436448781) (lf 13577380161132188991536) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 14832771277) (lf 132507057660081)) (node (node (lf 11745239183) (lf 15369453626) (lf 11745239183) (lf 11745239183)) (lf 63225610002451) (lf 7852433491) (lf 3285391)) (node (node (lf 120407060603019) (lf 16107061360) (lf 120407060603019) (lf 120407060603019)) (lf 35738222026805) (lf 68725718605901) (lf 3522881)) (node (lf 1026919682631073954) (lf 125358554317000) (lf 57731273482279) (lf 3473785))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 113813078204559) (lf 7852679221)) (node (node (lf 114910844559501) (lf 138551351017536) (lf 114910844559501) (lf 114910844559501)) (lf 16443154611) (lf 1777863) (lf 3277077)) (node (lf 51131384569877) (lf 95509714816837451367415836) (lf 139103053766861) (lf 3457359)) (node (lf 3825541159) (lf 7047094345) (lf 128108407095464) (lf 9663873040))) (node (node (node (lf 5033517067) (lf 102266258800686) (lf 5033517067) (lf 5033517067)) (lf 62125695672337) (lf 62127843385361) (lf 1693423835615526968)) (node (node (lf 14161207443) (lf 138552290541646) (lf 14161207443) (lf 14161207443)) (lf 35737953558553) (lf 15101272277) (lf 3162411)) (node (lf 1228942) (lf 7084401006900703232156) (lf 6376087631) (lf 3309923)) (node (lf 1400875) (lf 50033081294923) (lf 68727060930667) (lf 138548129792016))) (node (node (node (lf 95118293082253) (lf 13825065014) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 8265082710607389065360) (lf 1056863)) (node (node (lf 48930482233367) (lf 1876070) (lf 48930482233367) (lf 48930482233367)) (lf 33539064487979) (lf 121510733439131) (lf 3522871)) (node (lf 417827) (lf 106115490054320) (lf 1859683) (lf 3375473)) (node (lf 129205167055019) (lf 129206509461643) (lf 139104396091565) (lf 16107044888)))) (node (node (node (node (lf 1335435) (lf 11677319203) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 14832738445) (lf 132506722107568)) (node (node (lf 13892706443) (lf 12483182650) (lf 13892706443) (lf 13892706443)) (lf 98968060313746) (lf 7852499029) (lf 3416479)) (node (lf 12550627467) (lf 33539064504349) (lf 53332555767837) (lf 3227973)) (node (lf 56628540153895) (lf 12027628456416746422278) (lf 1612345848116068390) (lf 3375485))) (node (node (node (lf 13355901063) (lf 1876131) (lf 13355901063) (lf 13355901063)) (lf 96768768655502) (lf 113813011087502) (lf 8389566517)) (node (node (lf 936845489248256136) (lf 835651) (lf 936845489248256136) (lf 936845489248256136)) (lf 12685058197) (lf 14161600663) (lf 3424537)) (node (lf 121508719730843) (lf 139101174472891) (lf 139103322218701) (lf 3293523)) (node (lf 7046897705) (lf 7047028745) (lf 1630362445917470794) (lf 9664118800))) (node (node (node (lf 11476770955) (lf 119858445107246) (lf 11476770955) (lf 11476770955)) (lf 62126769446929) (lf 114912858316945) (lf 14020102025498824900700)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655833) (lf 52233044189259) (lf 3408175)) (node (lf 53328528777241) (lf 1581121) (lf 53332555735073) (lf 3424615)) (node (lf 32438747488267) (lf 50033081278475) (lf 68726792478765) (lf 11677319192))) (node (node (node (lf 25839664226315) (lf 1876022) (lf 25839664226315) (lf 25839664226315)) (lf 132503030800529) (lf 63228026200147) (lf 8658067553)) (node (node (lf 1269787) (lf 16108003440) (lf 1269787) (lf 1269787)) (lf 1414163272302936090) (lf 990912328639266970) (lf 3473723)) (node (lf 1466531) (lf 106115490054320) (lf 106994141370980030466244642) (lf 3482023)) (node (lf 8633859947400709554314) (lf 1053962173263995018) (lf 9298240007367613317292) (lf 10940022812)))) (node (node (node (node (lf 1543626759) (lf 12482723875) (lf 1543626759) (lf 1543626759)) (lf 26941189349415) (lf 52232104534087) (lf 63228563054643)) (node (node (lf 113811198697607) (lf 119859653066816) (lf 113811198697607) (lf 113811198697607)) (lf 7852171315) (lf 14832836821) (lf 3547567)) (node (lf 8043618171440365453450) (lf 68723570860061) (lf 68725718556701) (lf 3162439)) (node (lf 56628540137479) (lf 13490512007) (lf 62129454243913) (lf 3539325))) (node (node (node (lf 110510650499207) (lf 15704809578) (lf 110510650499207) (lf 110510650499207)) (lf 26941189365777) (lf 53331750412361) (lf 1135041811574325428)) (node (node (lf 5570224147) (lf 119860592590926) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828630) (lf 1777753) (lf 3178789)) (node (lf 990895282651873428) (lf 139100906021021) (lf 139103053652125) (lf 3490139)) (node (lf 12416524455) (lf 13490512009) (lf 130307900137643) (lf 113259361976336))) (node (node (node (lf 11476885643) (lf 11677777966) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 132506252353743) (lf 139104664395965)) (node (node (lf 116560313360530) (lf 15033213024) (lf 116560313360530) (lf 116560313360530)) (lf 35737953443865) (lf 51133398212635) (lf 3522863)) (node (lf 35736342700049) (lf 35737953509409) (lf 106390194929471084095471648) (lf 3391851)) (node (lf 90067113590792198824411146) (lf 99740291179273090748661770) (lf 110016824868412175078228012) (lf 548888))) (node (node (node (lf 43433863536651) (lf 933942) (lf 43433863536651) (lf 43433863536651)) (lf 8855301943827363070096) (lf 12470512450370236071954) (lf 1056833)) (node (node (lf 50029725442059) (lf 16913309820) (lf 50029725442059) (lf 50029725442059)) (lf 102816351084699) (lf 120410617757850) (lf 3277117)) (node (lf 1417379) (lf 811075) (lf 860261) (lf 3424627)) (node (lf 3288703019) (lf 7315497035) (lf 62129722499121) (lf 105563585773596)))) (node (node (node (node (lf 4764917767) (lf 13825064995) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 12322848423038629232654) (lf 1666395090623021106)) (node (node (lf 82208726765350394861289480) (lf 12885737536) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7852236853) (lf 14832803989) (lf 3326221)) (node (lf 51129237069845) (lf 68723839311901) (lf 123709890977997) (lf 3162443)) (node (lf 95668787273890) (lf 5436416071) (lf 7584161833) (lf 3441023))) (node (node (node (lf 2885804043) (lf 1335410) (lf 2885804043) (lf 2885804043)) (lf 35737416622097) (lf 53331750412305) (lf 7047159865)) (node (node (lf 10403094675) (lf 13825261646) (lf 10403094675) (lf 10403094675)) (lf 35737953558581) (lf 6510288969) (lf 3309861)) (node (lf 10403111055) (lf 139101174472877) (lf 9298154428528259072156) (lf 3440993)) (node (lf 15637815465) (lf 15638143177) (lf 129758144315562) (lf 9664512016))) (node (node (node (lf 9887797121271134814221) (lf 138550143057966) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751783057) (lf 123709085556881) (lf 139104597278908)) (node (node (lf 1252013892092182534) (lf 131956428636256) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12886417588) (lf 12765570287955625000986) (lf 3408183)) (node (lf 10625756967207516209168) (lf 11806492703664571285536) (lf 15101296856) (lf 3244397)) (node (lf 96218878664843) (lf 129207314784459) (lf 132507057873069) (lf 827416))) (node (node (node (lf 96216999387275) (lf 113262180548666) (lf 96216999387275) (lf 96216999387275)) (lf 63225878454323) (lf 119860996235410) (lf 3162371)) (node (node (lf 10537361555) (lf 16912449638) (lf 10537361555) (lf 10537361555)) (lf 103366643761306) (lf 68725987057755) (lf 3408193)) (node (lf 1876137) (lf 1876169) (lf 1908965) (lf 3375481)) (node (lf 3288702989) (lf 7315628109) (lf 13577380161132188794928) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24363dd824310a1 0x243e121824f1091 0x243c3d682410f65 0x10f42a28418921f) (w 0x244e1dc83869223 0x245621783b10855 0x1d2a48bc90f0c01 0x1e1436849198f36)) (q (w 0x24762ca88da9237 0x1bf248fc4c30fc5 0x130c3f349218f36 0x113c215492391be) (w 0x1c1e34b8706924b 0x1e0a48fc91f11b5 0x1c0638089278f0a 0x24a63c187850ed5))) (q (q (w 0xd82495c6430c02 0x1e6c366492d849e 0x1e0c3c2873e925f 0x1902498c5590f07) (w 0x1e6433449338b2a 0x1e6c3bf49358d32 0x24e63cd8798926f 0x156449dc6690e7a)) (q (w 0x246648c877e927b 0x1d4249fc79b0dd1 0x250e2c889418d26 0x19a449cc9390efd) (w 0x1b724a3c933128b 0xf8c2764937926e 0x9c02a80129293 0x253620089129297)))) (q (q (q (w 0x1e644a7c79b0ecd 0x254e334860112a3 0x113e2278455070d 0x1aec4aac77d0ebd) (w 0x1c3a4abc1730bae 0x175e1bc85d712aa 0x1a963b887430d49 0x87a3b8c1e70461)) (q (w 0x71c17f49558326 0x256e497876692b3 0x257646885011011 0x20223d1c7a30cd1) (w 0x30c0a2495f8616 0x245a4b1c14712c3 0x74411049178b2a 0x259e16482b492cb))) (q (q (w 0xd6a4b4c3b50b4d 0xc44328496b861a 0x1d2a4b6c66b0c5e 0x24a42fe496f929e) (w 0x19ac2e385950c8e 0x824105865c92e3 0x25d649f86fc92e7 0x225c44c8521114d)) (q (w 0x25e62ed860892ef 0x1ff43fd83e3100d 0x25f61a0813892f7 0x157c2b084911299) (w 0x1c3a4bfc4f309e2 0x14641bc87390efa 0x26062ed85b88a33 0x158a4c1c26106d9))))) (q (q (q (q (w 0x2640a2498588ae 0x20540468012930f 0x1a643c74989908a 0x1d063a187409317) (w 0x158a393c76f0e4d 0x1d0c394498d88c2 0x1b8236ac6d50e53 0x1e4c37f498f8d22)) (q (w 0x1e6c39846ff8f22 0x1a5634a86f08e63 0x1cda378c7930dd5 0x209400946958d2a) (w 0x264e42180129323 0x4a4cac81d0025 0x206400949979052 0x266e07f81011333))) (q (q (w 0xdb44cec20d0695 0x1a3438a499f86d2 0xe1a4d0c6c106f2 0x14bc29589a388a2) (w 0x268a4d2c55f0ac6 0x11f400949a38a3e 0x1e7e3cf8668934f 0x26a6297852b070d)) (q (w 0x19844d5c20f06d5 0x26445b49ad867e 0x23c45b49af909e 0x14844bf49b19322) (w 0x26d634986d29367 0x22e24dbc7030446 0x1e3a4dcc997011e 0x264428492f925e)))) (q (q (q (w 0x269c27b49bb9172 0x26f6259842e934f 0x22544dfc44b070d 0x20bc00949c1913a) (w 0x4a4e1c387105f 0x232a4e2c10d0222 0x23524e3c8d90a86 0x1b724e4c8e30a86)) (q (w 0x1c0432249cb8f36 0x16042c1865a939b 0x18d4204865a939f 0x205400949d1870e) (w 0x1b4c3b787a093a7 0x275611186d38cd2 0x8b236bc6970dad 0x94c1b541df83be))) (q (q (w 0xe1a4ecc33f13af 0x1e4c3c849db8a4e 0x21ac164889893bb 0x278604c814893bf) (w 0x43c4f1c08f0289 0x279e04c822c93cb 0x19724f4c70b06f1 0x61a4f5c5810b06)) (q (w 0x1b024f6c8f71086 0x1c54346c1730d1a 0x51214dc3790536 0x81c17d46c1811a) (w 0xbf24f7c32b06ce 0x23c4ca49f1865e 0x23c046884c93e7 0x43c085899093eb)))))) (q (q (q (q (q (w 0x79c11549f78226 0x27ee046814893f3 0x4a4f9c9f31129 0x16fa4fec10f0216) (w 0x1bc436f49ff83ce 0x280e15d82ed1403 0x50a502c5450fb1 0x1e6c3924a07821a)) (q (w 0x282623089a88e4b 0x10b2399c7930e65 0x22f44d44a0b8726 0x21d2506c45708c2) (w 0x282643788791412 0x283e33b86751131 0x1b82508c67510d5 0x99c1b5491b9236))) (q (q (w 0xe1a50ac33f1427 0x285e2b084290806 0xc2c4064a198896 0x24843cc4a1b861a) (w 0x20123ccc66906be 0x223a490c8890616 0x217a50ec80b0616 0x241250fc7f1063e)) (q (w 0x163a510c807063e 0x25bc3004a238b2a 0x2896408801292df 0x236a513c8210025) (w 0xeec2d34a298cea 0x237a515c60d0c16 0x183a516c6730cea 0x1db2517c3b9077e)))) (q (q (q (w 0x142c4644a318d26 0x16fa519c7ff11c6 0x17ba51ac2090426 0x11aa51bc5810812) (w 0xdaa51cc37d0702 0xab416f82e10376 0x28f63cd87549477 0x24a43234a3f8efe)) (q (w 0x7441774a418bf6 0xb7a522c3171487 0xb8216fc2e302fa 0xd82171c17b0302) (w 0x26dc1b04a47847e 0x13da4dbc667047e 0x1dda524c3c508da 0x82c2f64a4b8f0a))) (q (q (w 0x183c305822b0812 0x6240c988df10a2 0x190c15a8593123a 0x1a64347877f0dbe) (w 0x199c30d87730eea 0x237446d856911b2 0xfba526c8e30c46 0x10b4527c42f0802)) (q (w 0x237c130885094a3 0x190c15a891d0326 0x1a64347877f0dbe 0x186c52687730eea) (w 0x237446d85690cce 0x1d52529c8e30c46 0x24742d885fd129e 0x7bc13088df0b8e))))) (q (q (q (q (w 0xbf417d81c700ae 0x20a4333823306ca 0x182c46f494f91ba 0x17b252ac5c50b8e) (w 0x13b4307860b080e 0x11b448e88c911be 0x186432183c509b2 0x1d543b987810b5e)) (q (w 0x1e3c3c886990d1e 0xb840e18a550ca2 0x253c1b583050552 0x15a446c866705c6) (w 0x238c31188dd11b6 0x294c142888304f2 0x136643588e1057a 0x1bf43aac79b0ee5))) (q (q (w 0xb7e26c82de8f37 0x17b226cc5c50c15 0x70c307860b0812 0xe64216494f82fe) (w 0x295e20183ec94ab 0x26452cc4f109ee 0x297610a89af14b7 0x4a52fc3990065)) (q (w 0x1bfc1ae4a61812a 0x145418f86ff8ca6 0x21a40c988cc94c7 0x299e0c989b694cb) (w 0x298e333815514c5 0x1b7a51eca3d0f1d 0x1dca534c7750f26 0x186c4c5c6531316)))) (q (q (q (w 0x29ae3338285062e 0x29aa536c399085d 0x5e41704a6f8a2a 0x23c0098a7182ea) (w 0x125c25a4a73812a 0x13c41ed84270a82 0x384086847d09ee 0x2204085814294eb)) (q (w 0x188c2b4851514d6 0x21a446688d30ffa 0xb7c2a18a75119e 0x50a53aca7301c2) (w 0x29cc0708a7501fe 0x29d6154834a94e7 0x295a53bc77f0c8d 0xc0c27b84f100a6))) (q (q (w 0xa14236887f0226 0x295e30d861904f2 0x191453cc4c30fb1 0x295c3b986990efe) (w 0x22fc46286230ad2 0x29cc45b88c110ce 0x15142a182bd0cce 0x3840094a7385be)) (q (w 0xf9453ec0e314f7 0x241a53fc4f70292 0x16042f64a818c1a 0x171c2ca8a409507) (w 0x38c0094a418cce 0x51c0a280c30222 0xa8c15482fc950b 0x2a264ee8780950f))))))) (q (q (q (q (q (q (w 0x2a12545c6430c9e 0x27da538ca7314e2 0x2a360a3814501c6 0x1dcc30d82851102) (w 0x130c322877f0d32 0x15a431187db151f 0x233c43488cd11a6 0xaf43338a7314e2)) (q (w 0x2a12538c2df0a86 0x38450348439086 0x23c04a8993140f 0x2724463884314e7) (w 0xb7e16f854514e2 0x254421ca070025 0x12c453f4a71811e 0x3640a34a7f8292))) (q (q (w 0x2a4e4ba82ec9523 0x5744db4a9586ba 0x2a5e48d82b4936f 0xa140e88a99844a) (w 0x2a7610481ee9537 0x27f454fc2fd0606 0x2a72550c08f012a 0x2a7617e830300a6)) (q (w 0x2a8e45c85471191 0x20a454e8aa10226 0x2a9e3c5867e954b 0x2aa60b980050d6e) (w 0x220a0e5c1cb03a6 0x1b44708a9b154a 0x1912552c279042a 0xde425d8aab8c4a)))) (q (q (q (w 0x37c0e985b50796 0x1c2c34186a9000a 0x1c6c34086850d0e 0x7c1c787170e32) (w 0x16442bb83710746 0x1b843a782b90b1a 0x1a3c348877f0eae 0x1b3436786d10d32)) (q (w 0xf2e2b485450cce 0x1a1643f80890f61 0x44c4fb80830f71 0x15142a186850606) (w 0x44c1b688968d0b 0x1a1e0e382790606 0x21fc440881914e1 0x1a1c354c5450a86))) (q (q (w 0x71c1198685136e 0xa1c1e582250446 0x59c03682df1536 0x234a1e5c54304f2) (w 0x1a1641f88c514e2 0x2a942a185450796 0x2304550888a8797 0x20dc4818545050a)) (q (w 0x9e410a83cb11ba 0x1a1e26186448797 0x88c1198a4d11c1 0xad437086910da2) (w 0x183a38dc06d0796 0x3140a149b78846 0x5bc152828f149b 0x2544fb830305fe))))) (q (q (q (q (w 0x188c2b48a569543 0x2a8446388c5116e 0x71c36f868f0eea 0x89438d85450a86) (w 0xad437086910da2 0x233a52bc06d0796 0x2a8641b88c114e2 0x1aa2552c5450a86)) (q (w 0x89455281d114ae 0xad437086910da2 0xf2e38d806d0796 0x296238dc7930ee9) (w 0x265c0868a5788fa 0x151c04680931192 0x26ee4dd88510822 0x289c086847d14b9))) (q (q (w 0x27d44d7884d0126 0x2ab6070814294bb 0x26404a88111085 0x15144d789f514ba) (w 0xf2c421c9bb0a86 0x186c53482b68797 0xf2c0c988429377 0x23324fac8db0797)) (q (w 0x297645f883314e2 0x50a534c5450a86 0x2ac615b8aaf81b2 0xf2e1e58a6913e9) (w 0x20544348a7110cd 0x15142a183cb13eb 0x2ace0e8822494d3 0xf2e1e58a6910d5)))) (q (q (q (w 0x21ac534c2cf0fb9 0x2ade3678224956b 0xd2a55ccab50795 0x4c1b4817702f2) (w 0x27dc0868105132a 0x29bc3fd4abb80a2 0x44c08280950d52 0x150c16f8abb0a8a)) (q (w 0x1f6c55c83cb0592 0xf2c1678ab90a86 0x289c3e68a708d53 0x29c404787d894e3) (w 0x1f62538caad1362 0x150c3548a71012a 0xf2c1678ab90a8a 0x29cc46343cb8ad2))) (q (q (w 0x15141e586a99392 0x15142a18a5d1572 0xb2445043cb9572 0x1aa631186a894bb) (w 0x150c2a28aa10796 0x15142a186851572 0x150c2a289f51572 0x19fc00243cb9572)) (q (w 0x4140a2467f8d02 0x1d36378874c8d0b 0x1da24fac2cf0571 0xc141b44a7393ba) (w 0x2ae6017842c9543 0x265a55dc6230c39 0x81c0f84abd821a 0x2b060168146957f)))))) (q (q (q (q (q (w 0x1bac561c7930d9d 0x8c455f822e958b 0x5ac0b68230957f 0xbba55fcabf158f) (w 0xc341ae897592ea 0x5ac0cf4ac98cce 0x15a43118a6e833f 0x20cc41f87ef1032)) (q (w 0x265c0098837102a 0xef401d4a6f9326 0xd9a01dc19f14be 0x5ec0be826d0696) (w 0x5bc1818a6e833f 0x38c070800f02da 0x297e1e5814914fe 0x434537800b1509))) (q (q (w 0x1a1452f81110226 0xb244244a5f8796 0xb245314a6f908a 0x188c2a288950ff6) (w 0x23842a288c494c7 0x21ac2a288669597 0x231c2a288e2959b 0x2b4608984f0959f)) (q (w 0x298c569c8291509 0x298e3428acb159a 0x64c02d82311099 0xae451384f70312) (w 0x36407180e10962 0x44c34c81490dba 0x29ac322887f0efe 0x15a428a82cf0986)))) (q (q (q (w 0x230445f87fb0fb2 0x2b5631186670a8a 0x265c56bc05b09ed 0x52407180e10962) (w 0xa1444181130606 0x1f741678a5304f2 0x2b3c531868515aa 0xf2c52f8acb159a)) (q (w 0x150c2a288b694a7 0xb3c5474a5f9546 0x188c43486670fb6 0x234c2b4854311a6) (w 0x298e2a188cf119a 0xc1418683691131 0x194c26882ec951f 0x1a443c786ed151e))) (q (q (w 0x186c3b987770d32 0xa3a268c667050a 0xbfc18180e1054a 0x16d408181c70292) (w 0x220c41484cf1466 0x23742b4862309a2 0x21ac47088c911b6 0x294c4e48a6305be)) (q (w 0x29a44dd44cf8796 0x2384435814901b2 0x10b422683ee9377 0x27f40878399085e) (w 0x193c2e388df1376 0x1a443c78759099e 0x186c3b987770d32 0x134444188290cce))))) (q (q (q (q (w 0x236c46e85690c46 0xb7c43588e11192 0x294c4e48a5f14c6 0xe6452844cf8796) (w 0x29464fe810f1377 0x384217805b132d 0x52418184b301c6 0x220c267827914a2)) (q (w 0x23242b4862309a2 0x237443588db11c2 0x272452f8a631052 0xb7e1e582df14a6) (w 0x194c1e5ca3d0b69 0xbf41818305038e 0xc144ac44cf8cce 0x1e3c3ac86530b6a))) (q (q (w 0x1dcc3bb86990d22 0xf1426782790c36 0x199c27884f709f2 0x13460c982b8899f) (w 0x17bc4acc453070d 0x12b423c840d0852 0xbc251ec4f709e6 0x64c1124a51850a)) (q (w 0x1a5e34b86f294a7 0xc5c379c6230ca5 0x29b456787fb0a2a 0x199c08681050026) (w 0xc5c3fe4a638a8a 0x17144c8865101fe 0x10bc2dc83990c46 0x271c4e48a5f0ae2)))) (q (q (q (w 0x150c16f866714c6 0x145418b865294c7 0xb3c3224a8f8cce 0xe6425a84b70fb6) (w 0x1ff407f899101c6 0x188c30e846d151e 0x150c33389c914be 0x1a643c7877f050a)) (q (w 0x1bb434887770dd2 0x2b563118a8e9547 0xf8c0828acf0ff6 0xb7c02b8a631546) (w 0x1a643c7816d0a8a 0x29fc3fd4a638dd2 0x2b5453f88c69547 0x29fe2a286851546))) (q (q (w 0x29fc551c2cf0fb5 0x298c0a480d9056e 0x1e3c142816d0a86 0x1a3c36f86e90d32) (w 0x294c4664a638dd6 0x29c253fc06d135e 0xf8c42682cf0126 0x1aa430e846d09ee)) (q (w 0x1aa62a2854305be 0x269e1f18095134d 0x1b7c14286a91561 0x29fc37686910eee) (w 0x1bac34786cf14c6 0x1aa62a18545038e 0x4c04980951099 0x14c0b686a9021a)))))))) (q (q (q (q (q (q (q (w 0x1a3c3678a6314fe 0x150c2a281c70dd6 0x15c41f185b88d53 0x7b447388bf0416) (w 0x1aa410a82250326 0x15142a182df14fe 0x1b3c17281c702da 0x14c03686eb0d1e)) (q (w 0xb3c34346a994c6 0x289a531c7d90d0f 0x269c0a1802701c2 0x5b42a282df00a6) (w 0x12c456b801294e3 0x52407180e11563 0x29ea538c16d14e2 0x5140a18053012a))) (q (q (w 0x3bc0b68a7114be 0x1aa60e386a914a2 0x1b3434c877f14c5 0x188c4268193044a) (w 0x4c56788bf0126 0x5240368053134e 0x71c2a282df0cce 0x2ac24d3caad02da)) (q (w 0x5b455689a701c6 0xf8c04a8a6c934f 0x43443f801314e3 0xb7c4d3811300ae) (w 0x269e0b686a90a8a 0x150c4fb80951519 0xae406c814894f7 0x1a6436686dd14fe)))) (q (q (q (w 0x1f6c16786870efe 0x79c427819314f6 0x297c46688810c46 0x199c35489a71392) (w 0x71c2a2854305be 0x4c04c8a6c8d53 0x44c02b810d03da 0xf8c2dc820b147a)) (q (w 0x21bc43389a78ae2 0xb7c354886902da 0x269a354c5450a86 0x151416f88c511e6) (w 0x1aa446986a902da 0x15c42e146a98a86 0x2314479883f07c6 0x28f60c98590934f))) (q (q (w 0x150c16f89a711a5 0x15c24d3c6a90a8a 0x298a53fc1710afa 0x193c3c8868f0f02) (w 0x199c23e84f109f2 0x188c56685bb0b8a 0x170c1f18acf0a8a 0x269c16f86a914fe)) (q (w 0x2ac44a581429563 0x170c1f185451042 0x52416f86a914fe 0x15141f1882114fa) (w 0x1aa453f85c307d2 0x24fc3c7494b85be 0x2a3c56ac2ed1563 0x21fc3fd8285062e))))) (q (q (q (q (w 0x252c0778113020a 0xf8c5668acf0c46 0x151416f8a7f0b86 0x1f6a4a5c9a70d52) (w 0x1e4434787810d0e 0x2b3e2a186230cce 0x264456bc095028d 0x2b3c54787fd01fe)) (q (w 0x29f43118a7b1102 0x29f40a18543104a 0x21a42b885c307ce 0x271c4e48a5f104a) (w 0x150c35489a71296 0x1a4c37146a985be 0x26e41f3842e9297 0x12cc07180e114fa))) (q (q (w 0x170a4d3c4111052 0x194a4e4c05700b2 0x28cc3ff831715aa 0x220c142899701fe) (w 0x238c414866713fa 0x17142dd4a7b81de 0xb7c4d38146951f 0x29ec04a8a5f0d52)) (q (w 0x188c4d381431392 0x297c4358a7f11c2 0x29ee35488e305be 0x199c32185870569) (w 0x1ddc30d88db14d2 0x1a3c348877f0dbe 0x1ba437586ed0d32 0x1ba6354828505da)))) (q (q (q (w 0x2382567c5c50ca1 0x10ba374c6a90dd2 0x38c4cb4ad587c6 0x2b6e31188e095b3) (w 0x1ffc18b886b0dd2 0x238c08981051106 0x1ba60778a7b0d52 0x20a456eca7d0285)) (q (w 0x2b8635486e915bf 0x2b8e02980550b85 0x2b8616f8a7f15c2 0x2b84572c4b10291) (w 0x2b9e53d86e909ee 0x29f2574c4b109ed 0x2b840a48ae707d2 0x1aa44148a7b0dd2))) (q (q (w 0xb241b042df85be 0x1ba62ca8a768d53 0x29de22482430c01 0x2b7253dc5950c8d) (w 0xf8c1f485451042 0x2b9e2ed85ba95c3 0x89448681c711be 0x1b8434886d10446)) (q (w 0xb7c4288193056a 0x2bb6349870295d7 0x2b7e1f48ae115bd 0x2b7c52f89a70285) (w 0x8cc30788d095c3 0x191c11185930b2a 0x1a64348877f0da2 0x2b72577c6dd0dc2)))))) (q (q (q (q (q (w 0xf9c5708543104a 0x2baa56ecadf14be 0x1b4041809314d2 0x4344cb88db14fe) (w 0x44c441828500b2 0x2b7e470886b15ba 0x8c2570c6210cb5 0x2a52578c189038e)) (q (w 0x2a1254ac6670616 0x8b256fc82915be 0x2bb43b64af383ce 0x27f414288828edb) (w 0x264044809515d6 0x21ac53f814700da 0x20a453e88e111b6 0x2b7c52f8add00b2))) (q (q (w 0x21a256fc86b14d2 0x2b7c2a183e31546 0x2b3416787d89547 0x2a8e56f85451546) (w 0x208641083e31049 0x12d415a84b715dd 0x64c44080cb050a 0x23344d789f71322)) (q (w 0x108c213886911a6 0x2a8c33383e3012a 0x208453e814700da 0x16456f85430a8a) (w 0x16544614aeb95ba 0x1dfc2dd86470bb6 0x1b744d6869903da 0x12dc53382b5112a)))) (q (q (q (w 0x213425a81530326 0x20c049802b0f6e 0x21fc00987fb050a 0x13a4089810d020a) (w 0x2b3456588bf09d6 0x51c0368aeb14be 0x29fc16f86671546 0x150c2a2882114fa)) (q (w 0x208656e805915be 0x299e31083050cbd 0x1dfc375868705da 0x1b7436f86990d1e) (w 0x280415a4aa38cce 0x2b762ed865a9403 0x4a54ac2851529 0x44c08681ed0126))) (q (q (w 0x2a140298a7d0286 0x170c2dc816d0bc6 0xa1430f4adf94fe 0x15c029814495d7) (w 0x15c60b8857095db 0x25404c89f703d9 0x5b402b8a7d028e 0x50c0478a7c95df)) (q (w 0x150c0b68aef028a 0x16e42f185c314be 0xb7c41089c70ae2 0x2644fe81ec95df) (w 0x50c0a38057012a 0x297c57789a715eb 0x16e42f185c302da 0xb7c41089c70ae2))))) (q (q (q (q (w 0x2bbe0b68af4934f 0x10bc215839308d5 0x276e29289da95eb 0x271427b4af789da) (w 0x2b9257cc4ad072e 0x11f427b4ae589ce 0x2b7c16f4afb822a 0x25ca410c9a71042)) (q (w 0x18d24d3c1810c6a 0x64c54d4adf8932 0x2bf656187749537 0x2bfe30c85c515c1) (w 0x2a7417f8331051d 0x13e4310865e8663 0x2c0e08a84f09603 0x10bc276839313b5))) (q (q (w 0x1dbe3b7875a960b 0x2c262da8b078dde 0x196a585c1d114a2 0x8b2586c6610562) (w 0x8b2587c209041a 0xb40d04b11836a 0x6d61168231036a 0x444086882f1609)) (q (w 0xe642598149095a 0x20a42a18824960b 0x20a62598146904b 0x2c4e55f80570461) (w 0x164415a894b0ea1 0x64c58988509297 0xac431a4b158312 0x101458bc6610cb6)))) (q (q (q (w 0x22f427483811633 0x208416f8a5f07da 0x100c58c4b1b80b2 0xb7c4e383ef0702) (w 0xa1417649c79042 0x1a4c42386ef1633 0x7c4303875b045a 0x171410985eb0b5e)) (q (w 0x126432f865b060a 0x2c07184b5129a 0x273c08980ef1042 0x2c6c21683db05be) (w 0x13a42758ad30a8a 0x20a41e28059138e 0x4c5638a24963b 0x1644e3810d163a))) (q (q (w 0x2c2c40c8a84963b 0x271c08980ef163a 0x2162542c3c500b2 0x7c43038193045a) (w 0x2a8c10985eb056a 0x1f9432f865b059e 0xa1425a894d0932 0x20dc551c88b14fa)) (q (w 0x44c0778821150a 0x10b41ed82df139e 0x13ac56985451636 0x20a402c89c709d2) (w 0x22245858b1c950b 0xf144108a8511f2 0x1644e3811301de 0x2c2e0e885b2950b))))))) (q (q (q (q (q (q (w 0x8b434988570eb6 0xbb40f886070dde 0xc142e282130bd6 0x253424c865f0cb6) (w 0x222453e8285096a 0x3bc41085691066 0xf6c16f89cf0226 0x2b4c2a28b1b085a)) (q (w 0x1644e384e909d6 0x2a165428829078a 0x2a1441b8aa311f1 0x273c08980ef1042) (w 0x2c6c21683db05be 0x13a42758ad30a8a 0x2a164148059138e 0x7442d98b0705dd))) (q (q (w 0x181c116885d1547 0x171410985eb03e2 0x126432f865b060a 0x223c53e84b5129a) (w 0x3bc4108903107e 0xf6c16f89cf0226 0x2b4c2a28b1b085a 0x1644e384e909d6)) (q (w 0x290a583c829078a 0x8b434988450dde 0x16bc0f886070eb6 0xc142e282130bd6) (w 0x253424c865f0cb6 0x218453e8569096a 0x2a14439881510e2 0x2c6c1ed842d160e)))) (q (q (q (w 0x13ac4e78ad30a8a 0x1644e3811309d2 0x20a441082df01de 0x150c434475b878a) (w 0x1d6e3ad8144938f 0x1b7c521c7930ead 0x2b4e5748148950b 0x2ba64cb8545144d)) (q (w 0x189c2cd81cd02e5 0x1a1c3238a510d6e 0x1c5c3bf86eb0d02 0x1b7c1c786990d1e) (w 0x62415a894b0dba 0xe741e082cf0066 0x149c25b83870fb2 0x199c27684b5092e))) (q (q (w 0x22ec454881f002a 0x151445f8569117a 0x298a340c285085e 0xbb4182865f0c42) (w 0x1a64348877f0dda 0x2b9430f87730eee 0x15a4142868108da 0x151446088bf10fe)) (q (w 0x2b3441082df0cce 0x38c08980ef1596 0x2b4c088810d15d2 0x20a43ad842f14be) (w 0x1714310865c8d03 0xbb42d7861b060a 0x1a3c37587570eea 0xad44a586df082e))))) (q (q (q (q (w 0x220c2b48285162a 0x237446d8a691172 0x2b4c07781130d02 0x10bc52f8acd1596) (w 0x20a441082df0eb6 0x1d6e229842c8d03 0x1d623b9c6070bd5 0xbaa3acc7770f0a)) (q (w 0x256c11047758d2e 0x20a656187568eef 0x2ab408689f71101 0x50a4a5c0090a86) (w 0x244a5888313fa 0x29824a5c0e10022 0x205640a8acd011e 0xcc443f85451105))) (q (q (w 0xb7c0098051011e 0xc0a4adc6811042 0x209440c89fd8226 0x150c4d8481982de) (w 0x297c20880951372 0x151404a887e904b 0x2064340888312b6 0x256c089833092b7)) (q (w 0x1a0441082df104a 0x85455683319032 0x8544a583309033 0x22042a188829297) (w 0x252a4adc10d0216 0x23724a5c1c703a2 0x1a04410894b154a 0x26c62e286089297)))) (q (q (q (w 0x26e646d85431199 0x234a4e3c9c710d5 0x1bac52888e10a86 0x271c52986cf0d1e) (w 0x2ab4077810d1372 0x26e64a5868100da 0x20664dc895b1031 0x269c4adc49d0cc1)) (q (w 0x60c10489730416 0x34008881903de 0xb7e10a882105be 0x44c54e8181051d) (w 0x5b402981f303de 0x4c04a88c083e7 0x22fa40cc8dd0a8a 0x28124d3c8db0a8a))) (q (q (w 0x269a4dcca69059e 0x25456589b91536 0x205403688190026 0x1a0441281f30662) (w 0x2a5a40cc2151042 0x26e44d38a530326 0x1b40478acb050a 0xb3c3e649a78d02)) (q (w 0x20dc419883f1536 0x7cc19889a71032 0x252c16f8815104a 0x1a040368821042a) (w 0xb7e3c5872a83e7 0x7cc42143318e16 0x1c7a0f9c6811042 0xf5438586818f16)))))) (q (q (q (q (q (w 0x188c463471f86f2 0x205628e89a28e57 0x289240cc4570ab9 0x289a410c0950132) (w 0x434410884d0126 0x51c0a18051135e 0x210e1f184f6904b 0x252e181816d153d)) (q (w 0x24b24d1c3c10161 0xcbc32f492d8cce 0x26be30788a2934f 0x1f0a4dcc2430b26) (w 0x9044e3c85b047e 0x243c4e34a05842a 0x294e3338a7a938f 0x228a52fc5c70ca9))) (q (q (w 0x105c2c84a618c12 0x1a443ab874f0b6a 0x89436786d10d1e 0x17fa20bc56903a2) (w 0x1e143a7468f8b8e 0x225422889c08e9f 0x270628f83868eaf 0x1fda531c51f09d9)) (q (w 0x125c1c34a97862e 0x2a7604c842a9537 0x27ca54fc3930851 0x13c24f9c895012a) (w 0x4340a44aa58806 0x9de0c082769587 0x87c2c685ab0bf9 0x18340df85a68b57)))) (q (q (q (w 0x12641c34acb8c12 0x22542a38896959b 0x131c264838695cb 0x2c1e1d9838695d3) (w 0x22741bd83811431 0x158a50cc147084e 0x227450c8b1595d2 0x12d250cc1470846)) (q (w 0x13a40a14b1b95d2 0x286650c81f2963b 0x50a530c5c514c1 0x51c40e802b138a) (w 0x286444a8547112e 0x100c2728b1a963f 0x2c6c200856089cb 0x12942af4b2189ca))) (q (q (w 0x2c7c2728b211647 0x15142a38899112e 0x286644e8a19112a 0x7cc50c8b2309d9) (w 0x246648c858c963f 0x27cc23d87570851 0x28642a18899085e 0x2c7c44b8547112a)) (q (w 0x2c6c22584289643 0x150c44a88991642 0x227458f88970a8e 0x124c58d4b219432) (w 0x7cc203889d0eae 0x286444a84291642 0x164c2ca8a608eaf 0x1dfc3c786430c9e))))) (q (q (q (q (w 0x139c0a14a618cce 0x226444b851f1636 0x22743ab85450a8e 0x14744e047579642) (w 0x163c11989b89643 0x1d2e366874b0446 0x151c44b8af91641 0x1d5c50c881d113a)) (q (w 0x1a641678a609373 0x64c311874b0faa 0x227c43188a5114e 0xe2444e83931352) (w 0x22442487b309f2 0x2254215806d153a 0x1d2e3ab8a191372 0x1d5c3a584a70ab9))) (q (q (w 0x225421281468e97 0x2c7c212c8970a8e 0x10924dcc74b0eae 0x26e420383870a3a) (w 0x1d5c44e874b0762 0x15a4450442583e6 0x207453e474b913e 0x26e657f85ae8eaf)) (q (w 0x16aa50cc55d1131 0x1a4c3b386d10ea2 0x1b8437186990d22 0xb3c2ca82b90dba) (w 0x16ae12181930cce 0x71c2e183e714f9 0x1d9c34c86cd043e 0x1ecc4518243122e)))) (q (q (q (w 0x2074333845908ae 0x85453f81f3084a 0x10c4431889f0326 0x27141f484f68d23) (w 0x151c44b8a7d01c6 0x1a4e21284b1103a 0x1a4c44a86910ac5 0x1a4621284ab03e6)) (q (w 0x133c3fb8a6b10f5 0x25dc29184e90c46 0x152421284b109f2 0x227c2b4886303e6) (w 0x228a267c897114a 0x116422b87b30b56 0x29f404787d5085a 0x12cc0f980d9103a))) (q (q (w 0x228444f8863084a 0x133c27b46938d22 0x225c07189c509e2 0x228434988950a8e) (w 0x1094258881d0d22 0x10bc27b8ae4899f 0x2340da805b00ae 0x12c4259881d14fa)) (q (w 0x10962678849084a 0x26fa267c76f0b65 0x24bc32a469188a2 0x199c0e885c70442) (w 0x28dc10989aa8d27 0x1b3604c842e8d33 0x232a368c7cd0025 0xdaa36ec8bd0a8e))))))))) (q (q (q (q (q (q (q (q (w 0x1d461b686e18552 0x1f360be818104ea 0x2aa40ec7670bfd 0x1f4056826b0072) (w 0x14553870a925f 0xa0c554470b86f2 0x25bc2c649ab84f6 0x18da4b7c5950326)) (q (w 0x25ba31bc6570562 0x5d400946578cce 0x26442a38a2682eb 0x26fe0dd82e092df) (w 0xe1a530c36b06d2 0x1f40a24aa788c2 0x21a42a3886695cb 0x1f642a387da95f3))) (q (q (w 0x158c203855e95ff 0x2c8e0618146963f 0xda24d0c9a102e5 0x157a592c36d041a) (w 0x196a593c5610772 0x142c32a4b298932 0x14f2595c6670b8e 0x156229dc53b0702)) (q (w 0xf8c214453d8892 0x2cbe290865e965b 0x13da598c65f10bd 0x117c2b04aa5954a) (w 0x19a449c86449667 0x155259ac6231273 0x1ccc3ce4b379276 0x2cee33484dd1673)))) (q (q (q (w 0x2cf61e383cf0e15 0x13c4276805907d9 0x19c418f835c87db 0x19dc4e6835c967f) (w 0x17b620685ec939b 0x187a5a0c11305f9 0x12825a1c5b505d2 0x182a257c4af0952)) (q (w 0x171c2d74b4584da 0x941db8038968f 0xc3443c40258382 0x2d262c9860e876f) (w 0xb6c1b086470466 0x2a9e22e8aa69697 0x183c304820f0bd9 0xe1c20485bc969b))) (q (q (w 0x191a2dec3b9129a 0x24c62ca84c31262 0x2c405680230071 0x2c4658882308047) (w 0x2d3e02c80510855 0xf5c34586fb0e45 0x17842dc43d7800a 0x17ea5a8c3dd0e47)) (q (w 0x26a5a9c597088a 0x9c44244b5595c6 0x2d6621e85fa96af 0x2d6e0a781010fe1) (w 0x1f3a5aec4370ab1 0xda25afc7ad02b2 0x1e743344b618682 0x2d9628a8b3696c7))))) (q (q (q (q (w 0x140442f83370fe1 0x13fc5988b6789fe 0x2da627f8b369663 0x1f3a598c4f91661) (w 0x1e4c3ce4b6b8986 0x193c3c8c6690f22 0x1c5638a83788f3b 0x2db6424815b0f9d)) (q (w 0x1e925b7c08f0291 0x2dc633482f10d2e 0x2dce49989290bf5 0x2dd642b885b0b2a) (w 0x1b9a5bbc0550289 0xadc3d286e78e12 0x20444e24b798cd2 0x2dee0ad8b36938b))) (q (q (w 0x2df6215802b0851 0xbb25bfc93b0aa5 0x1ac0564b81862e 0x2e0e0e1836c80d7) (w 0x19a25c2c26d0c1e 0x1e4c5b147a18f42 0x2e1e21885608f27 0x15725c4c6e70575)) (q (w 0x19a25c5c40d0812 0xb6c3e7495192a2 0x1c4c39d8778971b 0x162a5c7c3790c62) (w 0x1c3c1bc4b918b2a 0x17ec539864e8e1f 0x1bae3c986ea9727 0x204453e479385de)))) (q (q (q (w 0x71c1e285be9023 0x298e1ef8a6294fb 0xd72389c71306f1 0x175a5cac2db029a) (w 0xcc41bc45d78402 0x1cde3a187368663 0x2e5e42b894710b5 0x16ec2dc805b07d5)) (q (w 0x1bae37582ec9733 0x155a5cdc65b10bd 0xc141b34b9d9276 0x19a459c84de973f) (w 0x2e8e24b85629743 0x2ce42704ba58ac2 0xbf259cc0f90cd2 0x26a432d4ba7865a))) (q (q (w 0x50c02881469753 0x2eb616383609757 0x245e2188459122d 0xa3a31ac5830c69) (w 0x5b40f6428f82de 0x7c60b681f083db 0x6820f7c16d03dd 0x15fc4b441a182d6)) (q (w 0x18ce2c1863292d3 0x17aa146c16f0519 0x15fc2d245eb8b02 0x17be2c085ee8b4b) (w 0x271a2d3c57f0b4d 0x23c41049c7869e 0x2b7e2c18ade9043 0x76231bc49d0c6d)))))) (q (q (q (q (q (w 0x19cc49941d982ca 0x16862bb85a09267 0xe42318c57b0c61 0xdcc1ec439186e2) (w 0xf561b983d487b3 0x17620edc16503b5 0x15e42ea45d98af2 0x11d61ba84748bab)) (q (w 0x75a23bc37508ed 0x58c0cd41d782ca 0x6660b181988337 0x15b21c7c371071d) (w 0x5a42b5456d82d2 0x15be0b4856e8ad7 0x1dca343c6750d0d 0x2b1c0da47738b02))) (q (q (w 0x14f633c853c836b 0xf5a563c52d0abd 0x5940e543d786e6 0x2cf61b98b3c8397) (w 0x24c25b4c54316d1 0x273c4e849318cea 0x1a26344800493a3 0x12345c68b0009)) (q (w 0x1a6c02440058d06 0x1a0e35b81728093 0x5ca34dc6b902e5 0x1af40b946b78d76) (w 0x5ce35f81728d73 0xa820d9c6c50365 0x1c341bc42a18db6 0xde638883788d77)))) (q (q (q (w 0x1aba334c7a50cd1 0x1e1415046af8f0a 0x1ac63a186b08543 0x122359c7430d65) (w 0x1c240d940498e86 0x1af63c587448367 0x1b0a35fc78b0e2d 0x1e2c36346c38f16)) (q (w 0x163c680048d8b 0x1aea34dc78d0d35 0x1df435b46bb8f1a 0x1b1e3be870e8d6f) (w 0xde235cc7650d71 0x1cec35543798eca 0x1b6e39d871c8d57 0x1a22384c73b0e5d))) (q (q (w 0x1cec38946898e76 0x1a7e37d869e8e1b 0x1a2a37cc6fb0df1 0x5ac009468b8df6) (w 0x5e60bc801282d7 0x4a0b8c1710025 0x5b4009416182c2 0x5be0b7801282db)) (q (w 0x4a0bbc1770025 0x20cc00946fb905a 0x1c4641f80128e1f 0x4a389c83b0025) (w 0x20dc00947178fde 0x4e3d580128e3b 0x61a005c00b030d 0x440c3400f801e))))) (q (q (q (q (w 0x61e1bb856c8023 0x15ba2b5c3770ad5 0x15d40c3456d86ee 0x15ae2ba856a830f) (w 0x25a22b6c5750ad9 0x160c31b456f8372 0x1cbe20487728c6f 0x2da239dc67112d5)) (q (w 0x12442af47438cde 0x1d962d3860e8e8b 0x2b2c541820f02f6 0x1df607c8b808ee7) (w 0x1e16007800b02dd 0xd723c5c4f90ac1 0x1ccc5b1478d8616 0x1eae1e68b3a8f4b))) (q (q (w 0x26823f7c3a51341 0x7ba416c5990b36 0x32c4a5483380ae 0x24d437e4837801a) (w 0x20fe4a885fe9077 0x5124b4c5e51595 0x1384036896b81de 0x1e8c39387370836)) (q (w 0xfba59dc3cd0f42 0x2da6216842900aa 0x1824307820f1505 0x2d1c3b787a09703) (w 0x17aa5d7c85910b6 0x1a325d8c65f0426 0xcf41b54bb3863a 0x2ede4a885fa976b)))) (q (q (q (w 0x35a5dcc83b06c1 0x4d409c80bd055e 0x14c45994bbb8286 0x2efe02981ee977b) (w 0x1c043234bc18656 0x2c5124bc386c2 0x24e25e2c00f0022 0x2408b4bc7859e)) (q (w 0x2f2e19786609793 0x20fa5cfc2bd173d 0x11b4278483f8b8e 0x10042764bcd81de) (w 0x2f46182836a979f 0x3840b64bd38466 0xf9c2108b1b01c6 0x1a642dc8b990b76))) (q (q (w 0x171c42c8a7f0926 0x13e428e84311726 0xe1c295885f10b6 0x2774329442190aa) (w 0x212448b8a1f0ed2 0x216421085c51732 0x216c2ca8b930b8e 0x188c28e852d09f2)) (q (w 0xe1c295885f10ba 0x10c453f885710aa 0x1cc1c6841c8843 0x245e2398b3c80e7) (w 0x2cf62a384df09c2 0x50c0a280e316a9 0x16640398b3d01de 0x1c9439889270c86))))))) (q (q (q (q (q (q (w 0xdb43c78795057a 0x2e642e286070c9e 0x2174311880f10a6 0x11943d6843114fe) (w 0x115c426854710ae 0x2cec42c4073909e 0x217c27c848100e6 0x21342a384310a56)) (q (w 0x1474427842108ae 0x194a039c855070e 0x1cc4248a1f0f22 0x108422b884d0a8e) (w 0x1474427852d09f2 0x14ac42f885d0c46 0xe1a039c855070e 0x1ce03988551746))) (q (q (w 0xa3a210c2bd06d1 0x1c9617f82fb0216 0xd8a398c5c50c19 0x137a1b1c7970e0e) (w 0x1856329877d0c2a 0x16545cc85c51725 0x188c266885714fe 0x82c2f7479590ba)) (q (w 0x1ce039855e967b 0x2d5611982bd06cd 0x26825d1c5c50bf5 0x25b42ce859f03fa) (w 0x1e3c2fd85ff0ca2 0x171c5ba4bd58ece 0xa40b54b758c46 0xe1c263807297af)))) (q (q (q (w 0x176c5cc407390aa 0x1754386876097b3 0x1d4c2d045d5840a 0x2dd442d4bdb8d36) (w 0x2f76041814696eb 0x15a44998a3f168d 0x16e442c4a3f8c46 0x2d3c5be8a2497bf)) (q (w 0x2f1c4224be189d6 0x131c2af4bc78c46 0x174c2e889a097c7 0xdb4119860097cb) (w 0x9d231dc2bd0c76 0x2f9e1b68369041a 0x1d9c3bf863b0c8d 0x2aba31dc77f0c82))) (q (q (w 0xcac1b54aaf81de 0x171c2fd4be984ce 0x2ec65d8865a97d7 0x18525f6c30d0f31) (w 0x180230ac50b01f2 0x2fbe1b0876d8eda 0x2e6a3b6c76d06bd 0x19825cdc6210c46)) (q (w 0x2c344e84bf18562 0x2fce158863493a3 0x35a5facb1f00e5 0x2fe09e8139017e) (w 0x216c42c83cd147d 0x15c442b8acb0b72 0x21542068403080e 0x2f7a51fc07310ba))))) (q (q (q (q (w 0x102422e857116ea 0x28fc2b084310802 0x12dc039885d10aa 0x158420489d08ae3) (w 0xe042b8885f0a5e 0x2fd4427884d00e6 0x27465e387ce8ae3 0x28fe32d8bf30cc1)) (q (w 0x17625bac4030b71 0x2f1e2da85af03f6 0x11da5e2c8551789 0x2d9c33043318662) (w 0x2e3449c4b6789f2 0x1fc45efc3411092 0x13e42808b9b0cc2 0xe4600d839097e7))) (q (q (w 0x244621e841b1222 0x211c18281f705dd 0x189c598865f02e6 0x13e440788530c42) (w 0x2cc426986189663 0x24441e684d70ad6 0x1aec38687190e8e 0x17fc2ca859f0b3a)) (q (w 0x13f442588530bf6 0x19a434b843d09f6 0x1e8c394879f1496 0x198226bc9350ece) (w 0x135c2e28b9b17be 0x135e28087f109f2 0x1682488c43d16fd 0x168649c8641035e)))) (q (q (q (w 0x1e7c49385690c26 0x1b1c3a9875f178e 0xf343d5846f0d76 0x16ba309cb631486) (w 0x176c42c83cd0ad2 0x2fcc598c8570b8a 0x2d8c52184d710b6 0x191a26bc84d10a2)) (q (w 0x1824138859314de 0x1eb442c85db0c1a 0x10dc219843f0c26 0x249c3a085530862) (w 0x212c429879f0f46 0x135c488885b10be 0x213c426885110ba 0x14dc1c344d790be))) (q (q (w 0x2dac26b45358a6a 0xe0426544d790a2 0x29be34687628997 0x18843f883430cb9) (w 0x2f14424864102aa 0x9bc13482710b26 0x10fc3d6860d0c12 0x1d0449385530862)) (q (w 0x217c3d1879f166e 0x2ca624b8b2896ff 0x9a613782691789 0x138a137cb29147d) (w 0x10cc3094b439686 0x190a309c553086e 0x2f1e2cf86010356 0x186c32185950ad5)))))) (q (q (q (q (q (w 0x2f1c0b982950532 0x174c2e8870d0e8e 0x12fc25c864f0ca6 0x292c49389dd1462) (w 0x1e7c5b187a11222 0x193a5efc43d0c46 0x188c5ef8bf38b8e 0x2f7e5b189dd09fe)) (q (w 0x13342a4841109ad 0x214c425880f17be 0x2f7e1a0836a89af 0x2dfe42f85db16fd) (w 0x193c4d8c5931361 0x249c5bf86230c82 0x10c45b189dd0f3e 0x2dfe3d187410aa6))) (q (q (w 0xa640d785cf02e5 0x1c34320864f0ca6 0x184c2378623166a 0x10cc5bf88590f56) (w 0x27745b58553086e 0x1e7c5b18741124e 0x203c42588530f46 0xdaa309c4d710b6)) (q (w 0x1fc41a08b7f84e2 0x5640a788490f5a 0x2cc442f4bf582b6 0x18345a58b569663) (w 0x1564218843f0f5a 0x217c59887cf17ea 0x28fa598c7a30e82 0x290c5984b5786fa)))) (q (q (q (w 0x1e7c5b18707124e 0x216c30984ff0cd2 0x182226bcb6b09ae 0x182a309c3b50762) (w 0x10621ddc60d0776 0x183a1c8c41b0722 0x2fd43e74b3184e2 0x18c25fbc85f17eb)) (q (w 0xa763208647053a 0x21725fcc34106dd 0x9a423344d789ae 0xdf41c086090c16) (w 0xac43208593147e 0x9a6330865b0c42 0x1d4c3cf89270b41 0x41427844678d76))) (q (q (w 0x17fc0fe86508b43 0x186c14981730ba6 0x167438687470ad6 0x188c59a8bc70c82) (w 0x27743cf89271496 0xa4e3d08a3116c6 0xd5c14c81fd0649 0x188c59a865117aa)) (q (w 0x2f161358bc48ea7 0x26b41b4836d0676 0x5540a988490f5a 0xd5c5fc884897ab) (w 0xffc1abc5ff0466 0x2fee0a787ce97f3 0x146e36387390a35 0x1ce65ea87f117f2))))) (q (q (q (q (w 0x186c30c80bb08e9 0x11f40838a2497ab 0xd7a083c4ed09e6 0x5cc18e86510402) (w 0x9c41b6431d85a6 0x1eb418e884917f3 0x203c429843f0a9e 0x1041ec431d857a)) (q (w 0x16142b4841d0832 0x1c8416f831d17aa 0x1664363870d13d2 0x2cd431186410b36) (w 0x19a4383884b10a6 0x27743cf89271496 0x14443d1872916c6 0x119c42d831d8a1a))) (q (q (w 0x212c4298437087a 0xf66311850d0a22 0x135c42e831d10ad 0x1bd43a985fe863b) (w 0x167414986c70b8e 0x156418e885b1266 0x2174311864107b2 0x214c28a85110a1a)) (q (w 0x24d426b880f1096 0x2d8c4ee879f124e 0x1e8451887a30e82 0xe5c01b80328527) (w 0x6244e280e30106 0x10fc20987ad0b22 0xf142798bf50ab2 0xe1c42b85690b5e)))) (q (q (q (w 0x179442c83ed08f2 0x215413485c50bb6 0x1d3c27c85490822 0x2d8c521879f124e) (w 0xa4c42f87a30e82 0x1ce2019c4d7109e 0x24e432082bd0b3a 0x249c27c884b10a6)) (q (w 0x217c3d08a310f3e 0xde3d187410ab2 0x5cc2ca86db0721 0xd041fa8849048a) (w 0x16745fd87f10a36 0x17142fd85ff0b3e 0x18843138b9b0cbe 0x203c4258853006e))) (q (q (w 0x1e84518872909f2 0x1d0421e855910be 0x17141ab40378f46 0x2aac51f87f1057a) (w 0x156401b84810a1e 0x13e4019885b087a 0x1e8c3a0879f124e 0xa4c42f87a11462)) (q (w 0x175a019c85d09ae 0x16542fd860107fe 0xffc1fa85ae806f 0xce5b5803284d3) (w 0xc14424827106dd 0x24e432982bd06a6 0x2172149cb6313ba 0x2fdc59b82930c46)))))))) (q (q (q (q (q (q (q (w 0x1d042a9843f0f5a 0x244442d87a3166e 0x188c5f940338066 0xc765fd87f08527) (w 0x50a019cb6b0065 0xfa427943538226 0xdbe19782fe86af 0xbfc1c8c2a5051d)) (q (w 0x132a1ffc30307b3 0xefc4bc446786f6 0x1bf41b044cb8772 0x153e553856089af) (w 0x161630483bf0ac5 0x20da2ebc5c50c21 0x2e3459a46db819a 0x287c5ca46f5896e))) (q (q (w 0x81c41947398fe2 0x1d4e17d836b05fa 0xbfa39cc7390f9d 0x153a0f1c32b03c6) (w 0x1bd42af483797c6 0x2174424803310a2 0x1c1c39c46f590be 0x148c50f86530f2e)) (q (w 0xcc42886f509f2 0x217c42e86231092 0x2716264898c8e73 0x21442088aab8ae2) (w 0x29fc5cc4b8d8066 0x287c2e28531172b 0xa4c329864f10b2 0x2e3442d8b6313ba)))) (q (q (q (w 0x188c39c86f509f2 0x214442f841110ba 0x20da37ac8490066 0x1ce6019885110aa) (w 0x1cc39c851f1555 0x271401988510822 0x274239cc03310a2 0xcc428855f096e)) (q (w 0x15c24e2c85f10ba 0x104403989c50a3e 0x18622b8c03310a2 0x165424187490ad6) (w 0x180459a8be50d1a 0x10c411982bd178e 0x188c2b1836b06d2 0x28c43cf89271496))) (q (q (w 0x1fc419085d30f42 0x203c42588530a46 0x15c4264839d0dea 0xa4c327803310a2) (w 0x271427c8653060a 0x1ce442d8b6313ba 0xc8642f885d0c46 0x213c2b184310f29)) (q (w 0x13e414988590642 0x15c41bd84c9138a 0x1ce442d8b6313ba 0x214442f841110ba) (w 0xe0451f43218066 0x2c9c2b080730812 0x1bd6265898c8ae3 0x216439ccba31731))))) (q (q (q (q (w 0x16543d08b3b1462 0x216c42b8a7f0862 0x213c2648aab0ac6 0x13e44d4852f0a42) (w 0xc8420888550ae2 0x28fa019c03310a2 0x176c5ca43218bca 0x24e4533835c8ae3)) (q (w 0x136611984d88f2b 0x16e42e1840d1679 0x1adc36481d8938b 0x1f40ac87ac83b3) (w 0x50c0a288110f9e 0x287e036814493a3 0x13cc23683c51371 0x101c48949b989e2))) (q (q (w 0x17743044913892e 0x178c51a866094cf 0x2aae186835c946b 0x1c8a59dc30d06bd) (w 0x1b140eb472387be 0x292c30c4b3d8d06 0xd143304b8d8f3e 0xe040394b9b8bc6)) (q (w 0x11bc48b4ba386fa 0x14045cd87f0922f 0x2a9c5334b9b89f2 0x103420284ec94cf) (w 0x2fce2038386978f 0x19725f5c43d17d5 0xcac1b34bf58bce 0x1af635e868297ef)))) (q (q (q (w 0x51230ac3170c29 0x2ffe0778bfd8112 0x2d6c0448811028d 0x20460ac89d10f5a) (w 0x252238fc0470e3d 0x204459b49d18922 0x2046019884d0f9e 0x7b25adc3dd070d)) (q (w 0x1a6c36c4c018416 0x204512425184a2 0x178c32e469b810a 0x127424a89488db3) (w 0x18ac13e861a9807 0xe1c2f08a3e980b 0x274624b89d0980f 0x30264a4847d1041))) (q (q (w 0x15525f0c0cb17c1 0x2dac40847838f06 0x17f40fb85b09023 0x1c340d381730b96) (w 0x189431386470b1a 0x2e5c2ca84450886 0x203c425885310b6 0x24d43bf87670ad2)) (q (w 0x2d8c521879f0e9e 0x1aec38c4c0b90ae 0x914125868c8d77 0x166c0c7858c8e33) (w 0x20464088850981b 0x208254dc4031535 0xf9c2154c0f822a 0x289634d8a251823)))))) (q (q (q (q (q (w 0x1a6c22a842d072a 0xe1c1ee892488ab 0x115642a84550d36 0x24962c68021071d) (w 0x2a7a4acc44d12b1 0x2ca41c34a9f88a6 0x512594c5db0996 0x30562178c1380b2)) (q (w 0x1de24a2c9450c8d 0x2d4c38f4c178e1a 0x2ebc5218a310b62 0x214c2b48b630f42) (w 0x216c2e380331096 0xe9c2c5471f90b2 0xe64604842e96a7 0x1fc427c83e3020e))) (q (q (w 0x204427f884f0a2a 0x41e019884d10a2 0x1434083871f10ad 0x214440884ff0a22) (w 0x16d2083c85f10ba 0x114c505471f83aa 0x11e423e83871042 0xf6c2788855020e)) (q (w 0x14543f8810509e6 0x213c019884d09f2 0x2144408885f09fe 0x289434d8a54820f) (w 0x188425384a08d37 0xe1c23d80d5172e 0x10ac21683dd0726 0x13e442a869b0112)))) (q (q (q (w 0x213440885010fe2 0x1eb42ac84310066 0x216c49a873d0a7a 0x302c42844a190a2) (w 0x14f425088588a7b 0x214449a873d0ab2 0x16ec1f381ec8943 0x176c5cd8b670b72)) (q (w 0x11cc010868a8a7b 0x7542c6858b0ec6 0x211c2c985d91686 0x16d45b3860903f6) (w 0x2da41e285e50b5e 0x1924407884b0852 0x15a42f8884f09fa 0x3fc067469b90b2))) (q (q (w 0x3543108279095e 0x208430c861f08f6 0xe1c1e284d30856 0x18242e285e50b5e) (w 0xe241c9858b0b26 0x1d3c2ac84310d36 0x1cf439b8a430e36 0x24d43d18b630f3e)) (q (w 0x128429e88590ad2 0x217442a885714fe 0x214442785010fe2 0x213440884f9020e) (w 0x33e4288b6b0066 0x10b2250c77f0c81 0xe0419044d38112 0x14f608688208643))))) (q (q (q (q (w 0x164c2f9860910b5 0x10b42e283890b16 0x156429e85af0862 0x1e7c39e8a430e9e) (w 0x21642b4893516c6 0x13b42788949078a 0x213440884f910a2 0x217442b80cf0066)) (q (w 0x26e42188be08d37 0x1cf4521871b0ab2 0x21642b4893516c6 0x7b4607842e8ec7) (w 0x13cc2e189c9095a 0x204427c83e3146a 0x41c0678033109a 0x1a6c3b1869b14fe))) (q (q (w 0x41c40884f910a2 0x215c019884d019e 0x302457a44ad90ba 0xbd432f8c0308aa) (w 0x272406585db03da 0x28d427985c30b72 0x13e44a483e30e46 0x41c0678033109a)) (q (w 0x162a22ac81114fe 0xb7c5ea8639124a 0x214c25f89e90d7e 0x1c6c3a782691096) (w 0x15a45b1879f1486 0x1334428845510b2 0x217442b80cf0066 0x33e40884ad0912)))) (q (q (q (w 0x17aa22ac969070d 0x17e41b044ad8702 0x249c37e85590c8e 0x1e8c3cf89350e82) (w 0x197c1568bc48d37 0xd044d6836906d6 0x2d7c5fd87f116da 0x204427c80cf020e)) (q (w 0x188c5cb40cf90a2 0x1c8e31189cc820f 0x33c5d186910ac1 0x1d8e42a8033109a) (w 0x2c52374c9350dd1 0xcc4268ba30d22 0x33c3b1853110aa 0x1a4456581068ec7))) (q (q (w 0xcc42680cf1746 0xdec20684b710aa 0x1a442b185610a7e 0xcc42680cf1746) (w 0x41e3b1885f10aa 0x13ba34ac69505dd 0x10a421584a30a7a 0x1a44574851f07b6)) (q (w 0xcc42680cf1746 0x1a442b1810710aa 0xcc42680cf1746 0x1582083c85d10aa) (w 0x1a4408383db9352 0xcc42688551746 0x26a460344a3819e 0x21545d184c90a7b))))))) (q (q (q (q (q (q (w 0x2da23b1c0cf020e 0x1d8c251837b0766 0x21340678ba30d22 0xc82251c8550066) (w 0x132c5b447639352 0x158a265c37b0766 0x21345d186910946 0x128e06788550066)) (q (w 0x128c3d6c5210ac1 0x21545d18691020e 0xce019884d019e 0x217a067c67510a1) (w 0x157a083c0330cd6 0x19cc42d44a39352 0xefc1ed47f18066 0x1794574480f90aa))) (q (q (w 0x158c42a880f0c12 0x1fc40838033019e 0x21542638aa6901f 0x203c553852b0abe) (w 0x33c42a81070fe2 0x103430440338066 0xab41b440cf870e 0x1fc6107865c820f)) (q (w 0x51a407c2ad0cb9 0x18b45f248118112 0x9405748218c5e 0x2be26187d0804b) (w 0x7fc1fe848d0535 0x4ae096812b0356 0x1f420ffc0ff13a5 0x79c181429b82ae)))) (q (q (q (w 0x15c016816c87fb 0x211e0a787d0891b 0x1952429c14d0fa1 0x167c5f24859862e) (w 0x4040ff49258b3a 0x25260f5830283ff 0xd724b4c4c3166d 0x1a0a4dcc2d30636)) (q (w 0xe1a505c2350476 0x1762512c5310a5a 0xb441ae4a3587f6 0x8ec0b942d1860e) (w 0xa941814af5846a 0x4400789d29687 0x14ac3304b5f90de 0x2d7e0058b5e96cf))) (q (q (w 0x2dae58881a10461 0x27025b6c2a50cbd 0x32c27649c1892e 0x40c0a244ed89e6) (w 0x125c24884f0972f 0x2ebe04c842c9737 0x42c4e94a4f949e 0x10141f54bc5821e)) (q (w 0xa725f0c5c30b76 0x21bc5af429d982e 0x2fee22c856096bf 0x274a5dac2651769) (w 0x10b45a780c3005e 0x2d3e0448145028e 0x10ac2168403160d 0x301e19c8368960f))))) (q (q (q (q (w 0x2d7a604c08b045d 0x2f0a605c33d0672 0x8a5e1c2410b2a 0x71605881c50786) (w 0x193a1e1c1b90341 0x32417d4c0f8c72 0x8343064c1785fe 0x21d422087ae9833)) (q (w 0xe64042842c9837 0x30764ed84f0810b 0x17fa60fc3050cb9 0x9c0b74c218b8a) (w 0x95c5154c23818a 0x1b5c1104c2582f6 0x1a3c0e88776984f 0x30a65a388e28eef))) (q (q (w 0x2942561c0e11585 0x3140b74a51838e 0x13cc2498bf29857 0x7c25f9c3b109ee) (w 0x2afc5b581a102f6 0x8a2616cb6b00ae 0x91c0b94c2f8466 0x30c60f283fe848f)) (q (w 0x30ce0b6816b0461 0x30d6215805b16d5 0xbba60ac08f1829 0x38c0a34ac5958a) (w 0x30e60ab892c986f 0xbb255ec1111579 0xca41474a019402 0xda261dc2ff0606)))) (q (q (q (w 0x16e261ec2750376 0x16ca600c5c31802 0x3843684c3f9052 0x10bc5f9842a9883) (w 0x310e088814497e7 0x2aa2622c1930e1d 0x1862623c195031a 0x90c3d846198ad2)) (q (w 0xf142e285be9893 0xdc435d838e9897 0x11ae203846a8d77 0x195a30ec71b0c39) (w 0x1b5c10f46578486 0x313e14282b4989b 0x2aa25d6c2411759 0x2fda628c3770aea))) (q (q (w 0x292430f4bf784ce 0x2926521871b0b6a 0x241a629c2130bdd 0x8fc59d4c558892) (w 0x41429484f298af 0x31660c988da89e7 0x2d221cac3950eb5 0x2a6c2b0475b8862)) (q (w 0x316e2f486609693 0x31762b18ba5160d 0x317e044845917f6 0x2352630c0950289) (w 0x512631c8d30c46 0x15a430d4c658202 0x16ec20285c298cf 0x31ae220860098d3)))))) (q (q (w 0x2752369c6d30449 0x1d0c44b49d58326 0x316662c886a98db 0x50a637c31f0ffd) (w 0x177c2dd4c718206 0x31d633685fa98e7 0x2d6263bc43d0835 0x44c17f4b598cf2)) (w 0x16ec62982fe98f3 0xc5398d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(17,7674746351356946292876),(18,7674741852705658118286),(25,11677712430),(27,4103511361706824287961695936856609728141787202),(29,517521504752677636828984098951),(36,129660024460957366941220875),(53,515044718053547159299254501514),(57,8301953677456122576942),(66,114363102011527),(87,6510288950),(95,8117522258919379148940),(103,72846340947973834312122568),(131,134703127953589),(149,212523165492200682788326650029407069528578917757329434),(176,80273610948643),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,99515601338502),(195,194621209362531),(204,10847144907794660253702),(205,10847144912192706764806),(207,76171218835662161023672476),(208,11275657350),(217,130870057148278909912268808),(218,96218677174414),(226,1049453074198962316),(229,2170465435547780508135207559380998),(235,10994520702001000833034),(236,2150183021712667094620374800023562),(237,10994736881380184383498),(239,792729753295634571),(241,1058452027854921882),(246,837765199746654346),(247,1053937981860438154),(248,1053944578930204810),(249,1835103),(255,86322065752118),(291,1000289707586574404255930925073),(296,2271877479334687806636249575604240),(308,1630361895557636173),(311,139104060408025),(315,8855301946026721869968),(326,12483723443),(327,12081062034),(329,114852675792885824166387804),(333,35737752051729),(334,511805950012325080320407124920532285849666),(336,127243722429311588778786836),(360,96718788228419618550841369),(367,3187027),(369,1515693),(398,783712103579369505),(400,139104395952333),(408,282280555201983913344918634514),(425,14698373270),(427,1058466873409224843),(433,115154906977543263422382112),(439,1139516821147566234),(444,14794739153262386675778),(455,1468216364308684806),(456,12685041810),(458,1085481323139809415),(475,1134942844319391798),(477,132506990485680),(481,15637733510),(485,1715930288477519914),(490,12175256455500821782538),(491,262466865186225991416331452422),(492,842271548018737298),(493,1139536065151500488),(502,8634067138824709456076),(510,1058448728716075162),(511,102815746965650),(523,2332742054721694262400277683683342),(528,12953550905),(530,12885680192),(551,1026937277300465809),(554,9335137994165783757000),(563,15034163405),(565,8855446083207178027152),(570,1522266157712302098),(571,1522279351851835410),(582,770207355904385170),(592,1855553423006302296),(593,1139536065151566024),(598,1080994218402029740),(599,9003002016999626956948),(613,76473450403172853042766025),(615,1914089222441615402),(616,11437445227251558113302),(617,114363102445713),(619,15200693613226860347424),(620,132506721296433),(626,68917073748282960053321878),(630,120960977551507),(633,139102919409821),(652,2028478672963555933725056765018140),(653,2515266406971510306941989988876316),(666,1139536064882999453),(669,1135030266232520860),(670,9335110972568891982024),(679,1085492869623152852),(693,194620672491619),(694,194621209395299),(695,15637995687),(696,9335137998014477091020),(706,1085497267669565641),(720,120960977617053),(722,16108036264),(723,15638003880),(725,2292177235514390813459393577926673),(734,71032804635589902595661994),(746,2271899778577775247328590166507581),(747,1085495067505197165),(748,13429788193594314162220),(757,1080994218401956012),(758,9298226494919463903404),(759,1135039063399170220),(777,132506990485703),(778,63145348290971402350547985950191345693),(780,13651113095330943262802),(782,1878064824006098994),(792,13724936101522781667380),(793,16913440948),(794,16443408564),(795,16443482301),(797,124526480440042138572095568),(811,279805582334340743224279556113),(820,28992077918),(831,14351864145614343323654),(832,3187019),(833,14315123789751604543522),(834,14698127502),(835,1693417238075727897),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,111225898334040836727767088),(840,1026944424327389391),(841,20771479611372406942638275606601916430),(842,1562782060006162458),(843,3547451),(844,1135039063399211201),(845,316946805790553200695861248032),(847,3350797),(850,3023121),(852,11806492703664235741216),(853,3318039),(855,3449113),(856,3514649),(857,3514653),(859,14647165183078376472610),(860,14794739135668052885538),(861,30226244894692669781499910),(862,13097638680886774136866),(863,3187015),(864,11745312907),(865,3186983),(866,3186987),(867,14647165200672710262850),(870,113813011087535),(872,80273610948632),(873,4722789847075960176654),(874,2744623),(875,3547439),(876,1139544861915447469),(877,1053958323832209555),(878,125908712800351),(880,106115288703152),(883,3547447),(884,4722875446258695864376),(885,4722789854223926706202),(888,3416379),(889,14020102025498757660732),(890,1139543212648308937),(892,3350845),(893,80273610948709),(895,316950433268979299540374323232),(896,3088705),(899,3547457),(900,3318099),(901,2028448957264014187361744988487686),(902,14942313105852063088706),(903,80273610948710),(904,80273610948722),(905,1080944184179867760),(906,15052993570294320398402),(907,702641815480746012),(908,123616834470152191827386402),(909,3416435),(910,1053922586415644778),(911,13355924648406880313355),(913,37783175010446620269936672),(914,103366643843242),(915,3481935),(916,3514703),(917,1135020363647705166),(919,1067481768574460076),(920,132505111232621),(921,3416411),(923,3514715),(924,61149254731977780111262996990020878416),(925,11806479192865622130736),(928,3514721),(929,563003285842886688),(930,123709823819987),(933,1053947873639292992),(934,2941243),(935,3449191),(936,12953493680),(937,8633945524590796488878),(938,3383667),(939,105563250835520),(940,3039595),(941,132502963167313),(945,9335137994166656147656),(946,1085481872828793000),(950,316946806048744554688292454432),(951,3481963),(952,1058448728514674830),(953,76171219020332837100945608),(954,1950091627960090666),(955,2596457948433337526999429979430926),(958,11585118278274758623261),(961,113945981302062516437450784),(962,8412526043962317013138),(965,15101198429),(966,96718788228419618752167965),(968,25569525854),(969,4722789854223926640666),(970,6490997537324055806756441469419552),(972,4722789856972772868128),(973,3039553),(974,4722929496601989464156),(975,28186771550),(976,28455207006),(977,28723642462),(978,23287824478),(981,38689574254288856049926223),(982,139103322202320),(998,1080970025589129360),(1015,16617155289764583561958767352223170594),(1016,1139544858761240749),(1031,1139540460714795189),(1032,13892763793),(1034,8412728729038447321295),(1036,1085491220020134095),(1038,15200693639618629337136),(1040,2535590912581827826698625258684450),(1042,82469412519982),(1044,2973999),(1046,2129908054257763068531062230843426),(1047,125903880405126),(1049,1053937981860438171),(1051,132506453811420),(1053,21542994014),(1055,38690238422652149052342320),(1057,1058466323049865370),(1059,53329938096157),(1065,35737752051741),(1068,114852675792881974466011165),(1158,8264925050529462878257),(1159,864786795631353905),(1160,38689795628729639025442895),(1161,125359158403281),(1162,113813011112078),(1163,2332724719933924086383570313297926),(1164,1697914241036337190),(1165,2548015),(1166,123152886472800),(1167,15033221209),(1168,837755299443515453),(1169,131956428636249),(1170,2535581007852440150095804284436514),(1171,3449209),(1172,3088753),(1173,38689906381257172073250864),(1174,96718234961208694821617681),(1175,62871522186864652977266822),(1176,279805582297442751477300068377),(1177,1693417239149863000),(1178,27717009502),(1179,3088695),(1180,576524530286788664),(1181,23690477662),(1182,4722803383716452892704),(1183,3383611),(1184,3481959),(1185,1914086473058533414),(1186,576517933217022008),(1187,4722888962555740143704),(1188,1058448728715903115),(1189,8633918497494601515146),(1190,1026940026280878283),(1191,76171219020309195453202601),(1192,24764219486),(1193,4722875446808451612720),(1194,11142297321521979711530),(1195,2515288693821595256373964144181282),(1196,1085492868750647503),(1197,1139545411738575036),(1198,8855419025868775497821),(1199,8855139778499468304443),(1200,10134642830),(1201,1204366),(1202,11142315338119512449038),(1203,1396151622304153638),(1204,4722803383716720934937),(1205,1163291),(1206,1711436585125765173),(1207,8043708237934213775455),(1208,37783101309059610951745584),(1209,139104596893867),(1210,1445688469694529562),(1211,8154325639884241059904),(1212,1139543212648366288),(1213,7490080713748104462364),(1214,9335043399328464060556),(1215,1026944424864342170),(1216,1139543212648317130),(1217,132504104665263),(1218,132506252411087),(1219,13892968602),(1220,657604169670508590),(1221,13688060632172052840508),(1222,132506252411081),(1223,3449143),(1224,981864992377716826),(1225,1134987379708313724),(1226,864771402066083904),(1227,1008886590141939808),(1228,837749804301860922),(1229,837755852756664378),(1230,9298010295745849467036),(1231,9298028310144627409052),(1232,2028448957264014187371642338213922),(1233,8006823787225169404044),(1234,1139536065151566031),(1235,1139544860908855483),(1236,1139536065151606984),(1237,16616688732438838669006218255830958086),(1238,139102986444973),(1239,8560226104488653357120),(1240,132505110683753),(1241,1139536065151590554),(1242,3481903),(1243,8892375592454631850127),(1244,11806492736650255704096),(1245,8634058125023820988551),(1246,113813010702478),(1247,12416614577),(1248,8412728729038447386824),(1249,7822338331537795268742),(1250,9298240006267967611082),(1251,1080959577744744497),(1252,129207784136843),(1253,3383607),(1254,4280040977605979471904),(1255,16980418780),(1256,1058466323519676623),(1257,80273610948662),(1258,38689426680315922522431502),(1259,106115489980589),(1260,139101174358189),(1261,1139536064883155144),(1262,3416445),(1263,123158187999289),(1264,113811198787734),(1265,13892796555),(1266,13893066891),(1267,113811266068650),(1268,14315123807345938333762),(1269,16980418748),(1270,1135006073687965820),(1271,869297544769192109),(1272,1139516821147631770),(1273,864771402401169472),(1274,1396146123604959254),(1275,102814740168794),(1276,1058448728581857446),(1277,96217603424395),(1278,120409074057386),(1279,1062978718233223343),(1280,18136064262251954405949466),(1281,18136064257745605194104854),(1282,1080943079768596527),(1283,1794195),(1284,8302030243594234626102),(1285,117269494144196338226946082),(1286,9335137992517120303182),(1287,15033958529),(1288,15033442358),(1289,132504104698029),(1290,139104395731117),(1291,68917073707744516361486534),(1292,8117540284313809715264),(1293,1134992872366907451),(1294,837755300248821821),(1295,1261583),(1296,9298212941231439749181),(1297,1612350795918393382),(1298,1026944424931295389),(1299,927821796849270862),(1300,15033442406),(1301,1085497267870630056),(1302,16107962497),(1303,132505715417264),(1304,3481969),(1305,9298167939323382202461),(1306,13429788193594314203180),(1307,1135039063399211180),(1308,1080987070167130256),(1309,16443211961),(1310,13208332681418425950255),(1311,139104060408020),(1312,309519165923816336767138267192),(1313,3416427),(1314,94905289007684416478355482),(1315,96718788228417968880746513),(1316,1032508187134746197703323435050),(1317,3449203),(1318,12013748371),(1319,70730204160225930346872970),(1320,11585325457051757240346),(1321,13872460506818700574776),(1322,114363101986951),(1323,8634062628074497925258),(1324,8634062630277010899082),(1325,70730241067212230855090314),(1326,1053947873034969143),(1327,114852675792884724251983932),(1328,12953551028),(1329,1058469622188753101),(1330,119852807610407),(1331,72846451646456524242059469),(1332,123151745228855),(1333,2535588437305806314868764947439645),(1334,113813010628743),(1335,13466573562360965169186),(1336,129207314800775),(1337,3121521),(1338,9298010295746184970396),(1339,111225898279992692725637137),(1340,113256207949902),(1341,13872528066311206142008),(1342,129758143275051),(1343,227),(1344,1062963873080819824),(1345,1135037413930401964),(1346,2974007),(1347,102816753819802),(1348,3121529),(1349,38690238436163498361454648),(1350,12550520922),(1351,129207784259693),(1352,1163287),(1353,1445688469694595098),(1354,2332712332674627857776404397793306),(1355,7084252354570109820987),(1356,16926990841658739207225358),(1357,1026942225639629000),(1358,114363102478511),(1359,132505044336841),(1360,12953518141),(1361,32644945066126123295170586),(1362,120410617782426),(1363,1085492869623087313),(1364,2028404384168011861222355525255174),(1365,96718788498638895130804256),(1366,1261715),(1367,221207),(1368,3121467),(1369,11142315338119445266446),(1370,15033172025),(1371,1873523286328262670),(1372,936862532081139847),(1373,1666400589322010674),(1374,1008926723457204320),(1375,8633913992245169733770),(1376,11208343687),(1377,14698045582),(1378,1364623676401860634),(1379,123709555384477),(1380,309513724207903388917081309210),(1381,1085497267870892232),(1382,1103507267595632840),(1383,14020592919508079771708),(1384,120960977617083),(1385,120410080493710),(1386,1058466322848465038),(1387,13892763783),(1388,1008889339457912928),(1389,123153691877472),(1390,1139544862318485724),(1391,16443449524),(1392,139104060407925),(1393,129207784038539),(1394,10335953035),(1395,1139543212648317098),(1396,125359426838732),(1397,13651108582383788974135),(1398,1400971),(1399,113810997600406),(1400,96216797241383),(1401,1058448728581857422),(1402,122105197422654854925770786),(1403,9335079442422691348680),(1404,119860592631862),(1405,120410080764051),(1406,3039535),(1407,119860592631832),(1408,139100838338653),(1409,990912328639144083),(1410,9335038903428438352014),(1411,68916926156312123912347790),(1412,1418692713071067178),(1413,13355929156954310008879),(1414,139104060407989),(1415,103915594293390),(1416,96218677321870),(1417,8633913992245169840270),(1418,125359426765004),(1419,1139540463399436500),(1420,11585073225236054728730),(1421,8412728722990126645398),(1422,121510733373590),(1423,15101264077),(1424,1026944424931451080),(1425,10403078286),(1426,12953518253),(1427,15101296841),(1428,9335137998015148269772),(1429,940872212958198064136441004061),(1430,1058466322915647686),(1431,1139544861244612796),(1432,1085495067505336465),(1433,123709823754385),(1434,4722929496051294076984),(1435,4722803383716721393696),(1436,38689094629935189449990173),(1437,96718788498638895130738720),(1438,2028384577127457100133599765872650),(1439,11806479192865420607517),(1440,120409141239986),(1441,851283146058317978),(1442,1085497268139204777),(1443,13356005721448725102666),(1444,8412728726838685819080),(1445,7626978365443625776605308049948697),(1446,76171219020335037466517712),(1447,114363102011446),(1448,1139539913509298381),(1449,13208332681419164295238),(1450,106115489013809),(1451,139104060408009),(1452,13577312604388730871887),(1453,8670996651920655474888),(1454,871548476862227118711013711904),(1455,98967590600758),(1456,139101174431901),(1457,27918336094),(1458,38690238350587407785787421),(1459,1139540463198052540),(1460,8634058125577939419334),(1461,96218677100678),(1462,1139544860908757171),(1463,113809789468811),(1464,4722789853673566847002),(1465,316947713075276781219874537552),(1466,1062978719844114637),(1467,13624361099),(1468,4722789852024635015190),(1469,38689205319407381657427993),(1470,114363102478471),(1471,132504104698001),(1472,9298244509318241714380),(1473,128106058088617),(1474,132505111371945),(1475,15101296721),(1476,1950088878576943126),(1477,130307229155533),(1478,4722888963654916227154),(1479,2515308503280075497729613917339700),(1480,1612350795918622790),(1481,316950433269073898775002185808),(1482,1062978719307120844),(1483,12550643854),(1484,8707921672962785788108),(1485,120411087610010),(1486,4722803383716721328160),(1487,106114683740217),(1488,4722789871818260496410),(1489,1013427025824710702),(1490,15101239504),(1491,869297544366366874),(1492,9335151509363786260680),(1493,1228939),(1494,792320314938127968942891991065),(1495,114363102445743),(1496,9335151511563212128460),(1497,1012672734756945604285477224482),(1498,106114483200145),(1499,4722875449008146071632),(1500,4722789856972504432672),(1501,990908476791406732),(1502,123708816728209),(1503,1053937981860438159),(1504,70729281741951404195799183),(1505,316946806011887095337623871520),(1506,102814740168758),(1507,130306826453197),(1508,8043618171440365387911),(1509,1139540462862344379),(1510,120960976576539),(1511,990912328639324365),(1512,12953452605),(1513,12952510513),(1514,111838108835827811588194388),(1515,91819019985034),(1516,76473450479738995181469900),(1517,2271889873848535090615370251567138),(1518,10067517575),(1519,139101174366365),(1520,8670987648019868237962),(1521,15101296853),(1522,20771479616325677961960456857401491490),(1523,8855306451275415355536),(1524,132504104689837),(1525,911162559152462534475478999119),(1526,38690238337060664039047200),(1527,316946806048744554688024018976),(1528,1139545411738632373),(1529,8412701699742960402574),(1530,1139544862318100653),(1531,1085473625619234989),(1532,132504104665233),(1533,123709823770769),(1534,13892796561),(1535,13892722715),(1536,8670987639222433071242),(1537,1103511116020621519),(1538,13651153627726985224245),(1539,106115221594269),(1540,932341891634348177),(1541,869298643206905910),(1542,1612345298024587305),(1543,114852675792881975338696793),(1544,1058460275534053515),(1545,13624262795),(1546,13893157003),(1547,103366643761299),(1548,1085497266528559277),(1549,1080943080842584118),(1550,9335079442422691332250),(1551,139104597409853),(1552,13577871061738244931632),(1553,98416425296010),(1554,1085497267870621869),(1555,1950085030084952078),(1556,896344759033901351275193958474),(1557,98416425255046),(1558,8633913992244431536262),(1559,788223404419432497),(1560,842269347921674379),(1561,788210208669253766),(1562,7674777876002837192838),(1563,1163399),(1564,96718234961208694821560337),(1565,869297543829471378),(1566,72542670466864250772357264),(1567,1364650067902414890),(1568,83022390018072),(1569,14698004619),(1570,5387070839942736633895),(1571,17115838850114959986196219847254360074),(1572,6862837375892594237487),(1573,129204025663563),(1574,1950085030084952102),(1575,11437499272096421175334),(1576,245127845437653925773738852358),(1577,76171182131347188388020378),(1578,1080926589241925649),(1579,792320315380849828910944485393),(1580,123151745146919),(1581,1139531665762648237),(1582,8412728729037709107342),(1583,125359426756753),(1584,13892796551),(1585,138553095790682),(1586,10537255051),(1587,13651113095330943262770),(1588,129207784546474),(1589,111225898279992691517685777),(1590,65893541281724880130670624),(1591,8264843975289668640829),(1592,12550643862),(1593,1085496717980573866),(1594,13577366650333306880080),(1595,100949475338883040650280974),(1596,120409141239978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522281,get4 s2522281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc343bac7750cd1 0x75c34486ca98f7 0x1f1412f88a48d97 0x3c005871098fb) (w 0x94c0054c7f91e6 0x2c4cc4c8184b2 0x51a641c887001e 0x5ac1154c858126)) (q (w 0x5ae007800b02da 0x8b4115805117ad 0x320e0088c8297af 0x13e4285866110f1) (w 0x322608782fe990f 0x5aa645cc1717ad 0x322c17f416b8022 0x139c249847e9917))) (q (q (w 0x142c1b18a5e991b 0x18d21b1c31f02a2 0x323e330865d093a 0x2c00780111329) (w 0x24c4ca4c91913a 0x183c2048a829927 0x2346494c958c16 0x1e0e3c186449927)) (q (w 0x325e085810f1329 0x8aa64cc2a905f5 0x1c9264dc1bb036e 0x256c31a4c9d866a) (w 0x8c40f08abe92b7 0x32862f38c24993f 0x328e0ee8b0f05fd 0x18ca64cc2a31931)))) (q (q (q (w 0x1124461463392b6 0x1404406495b887e 0x42c4cb4ca589fe 0x1f22653c883021e) (w 0x130c3ed4ca98986 0x32b6553860e9957 0x32be44185010fe9 0x682658c5db0c15)) (q (w 0x8b41158093036e 0x1b8637082e09967 0x61a123c70d048d 0x106265ac68d0e92) (w 0xf3420d4cb7879a 0x32ee02b81b49973 0x4f265ec0ff1559 0x32fe29885610816))) (q (q (w 0x4a660c10b1559 0x330e0498087011a 0x331607180930291 0x5b423e8a5b1585) (w 0x79c0f28113198a 0x2b0e615830294b7 0x2352663c05b02d9 0x332665287fd0a2a)) (q (w 0x1f12665c72b1189 0xbfa666c7c70c46 0x333e087814500a6 0xbe2668c28f0605) (w 0x308c17e4cd38546 0x15a44384c23828a 0x308e6678c2299ab 0x17aa66bc14b0f5d))))) (q (q (q (q (w 0x19740f38cd9881a 0x336e1568c990cbe 0x8ba66ec10f0289 0x103c0344cdf836e) (w 0x158a207c133026e 0x32641b44ce1896e 0x170a672c32919c7 0xb43b84ce783ce)) (q (w 0x197c51d836899d3 0xca464d816a99d7 0x3452b4ced8656 0xdec1be853e99df) (w 0x33ce113836a99e3 0x28ca67ac32f06de 0x33c45934a339992 0x197466c865e99e3))) (q (q (w 0x157a67bc2ad19b3 0x79c64a4cf9896e 0x10c46704cfb8456 0xca466d836899fb) (w 0x117c231838699b7 0x9c016822e99ff 0x26a44ed85389a03 0x14e624e8535080e)) (q (w 0x6ac14c83f90fdd 0x194432785fb03fa 0x155a3f7c66d0bfa 0x14c0f84d03887a) (w 0x5ec64d8d05845e 0x17f2683c1bb036e 0xcbc1b34d098b2a 0x176c5f88adc9a17)))) (q (q (q (w 0x197429c866097e3 0x3436553855c8a73 0x1382687c5db0cb9 0x171c5db4d11879a) (w 0x7442d84bb78cda 0x34561f1842a9a27 0x345e22c808b0855 0x3466335867511c5)) (q (w 0x56c33e82c71771 0x15a44a187a09a37 0xdf41c084689287 0x147c1f084ee9a3b) (w 0x94c19f836687c3 0x347e029822a89df 0xe0429585eb0cc9 0x2460488c349a43))) (q (q (w 0x8ba61acd1f045d 0x30ca0dcc1bf0372 0x7946154d1f81c2 0x28ca691c2fd05fe) (w 0x2d7a692c4f909e2 0x219a693c26d04ce 0x2d7a694c875087a 0x25fa695c26504d6)) (q (w 0x131c3484d2d8a46 0x33fc13a4d2f8ac2 0x13244e04d31954e 0x21bc2088af91a67) (w 0x83c3974d3583e6 0x32360658c8c8e5f 0x6822f6c5810bd9 0x19c459d4d378062)))))) (q (q (q (q (q (w 0x1a3e336868e9677 0x1bca3c2c0110f09 0x19b452f46f38cd6 0x32860c18ca094bf) (w 0x26e21dcc3b90995 0x5a462844cb8cd6 0x314633c8d029373 0x2faa198c3750661)) (q (w 0x1c0484beb8cf2 0x2c1e24b8b068123 0x336a365c1650d95 0x4346774cdb8302) (w 0x251e339894699df 0x2cd2497c007125d 0x19b45c94b358cd6 0x244633c89109727))) (q (q (w 0x2f9237fc6710dfd 0x15dc4924be58af2 0x20862bc8820924b 0x20b2623c163188d) (w 0x19ec1b1482d8aee 0x2dee33e8b7a86c7 0x2d2a31dc6730c75 0x151463b4b4b8cee)) (q (w 0x31462a28c5098ef 0x315a149c6730525 0x60c6124c578ce2 0x30c60068c30984b) (w 0x24425d6c67b1759 0x151c3d549118a8a 0x15c61bd85708f57 0x2fb2681c099149d)))) (q (q (q (w 0x19c463d4bed8ce2 0xd8e127836298f7 0x1dda5e1c67b1785 0x19cc01b47778cda) (w 0x34e61858798806f 0xfba69dc2ad06cd 0x320a69ec05909d2 0xc7c37f4c83910e)) (q (w 0x8b26a0c8911a7f 0x3fc2074d438412 0x34e006833901a6 0x1632207c80f06d1) (w 0x1c5e4480f8ad2 0x351617183669793 0x306e12f82611835 0x351e463843f0f8d))) (q (q (w 0x35263d4843f0ff5 0xfaa541c37b1505 0x16043054d4b8802 0x2a0c2d34d4d8afe) (w 0x353e0a787f69507 0x2e1a6a8c05717ad 0x165447f4b8789f2 0x35560468c649aa7)) (q (w 0xe0424984690ab9 0x142c52f4d5786fa 0x16e402d81ec9ab3 0x2541ca4d5b8b76) (w 0x1eec22088b8872b 0x357e04381469abb 0x1bca04bc0971571 0xf8c48a4ab9862e))))) (q (q (q (q (w 0x16ec63485ee9ac3 0x358e2ca88fc8bdf 0x3c6b2c0111865 0x359e12982591902) (w 0x35a632988210ca9 0x322a6b5c3cd0b69 0x15bc2164d6d83ce 0x30c17e4d6f845e)) (q (w 0x35ce41982fc9ae3 0x2fd216ec2dd1341 0x2ba25fac5e70c66 0x188c47b4d758a62) (w 0x188c63f4d7791e6 0x2c00780111326 0x1a940504d799aee 0x3c00881708143))) (q (q (w 0x2312352c57d0016 0x241a6bdc7c50882 0x234a6bec9090c46 0x2cf26bfc80b0a16) (w 0x1ae437b4d8183f2 0x1bde60d88668d73 0x190a60dc0cd05f9 0x29cc3474d838b2a)) (q (w 0x3616518868e94e7 0x33da6c3c7190e29 0x12b431a4cf78302 0x17f2256ccd9191e) (w 0x2a0c64a4d898b8a 0x19ac3c886f29507 0x362e14282b68f23 0x16fc0e38ac50441)))) (q (q (q (w 0xc5c07c86930fca 0x1e9c66082430fa6 0x23c04487e70da2 0x2df42158acb00da) (w 0x1f2454e87cf0fc2 0x2ba454d840d0a62 0x1f843ed8aff0992 0x7ca349c55b09f2)) (q (w 0xf2c3794a9d8ac6 0xbf41818305038e 0x1f443118a6b0fa6 0x13a41f280271856) (w 0x10a421683c509ca 0x1fac29187c909f2 0x1f8c3f485690a42 0xe1c1c98b2d0fca))) (q (q (w 0x7cc28f87e10a3a 0x7cc3498a9c8797 0x13244d243cb8796 0x1f841e587eb1352) (w 0x93c3b643cb83e6 0xf963338151063e 0x1fa2272c6f30fd1 0xda415e86430c46)) (q (w 0x277449384e5060a 0x199c30087690ed6 0x5144b1848c89cb 0x264116822f028e) (w 0x139411982430f9e 0x1f242ca83e50faa 0x1f9c29687a70fd6 0x115c34884591352))))))) (q (q (q (q (q (q (w 0x1f8c1e5843108a2 0xf2e0f984f90fc2 0x31040888b7709ed 0xf963f08b1b01c6) (w 0xf9427384b10285 0x147c28e83870762 0xf2c57f81f30fc2 0x2bfc28f8ae9153a)) (q (w 0xf2e3f081f30796 0x35ba1f2c0e31881 0x44368448d8132 0x1f8400587e1001e) (w 0x3c005871c89cb 0x5b2273c8eb0022 0x219a349c0110016 0x25923b5c8bf0326))) (q (q (w 0x186a3b6c1d1187e 0xa142b48d130eb2 0x186c57e821e8eb3 0x2c6e2b488cc95fb) (w 0x2dde45c83cd1191 0x64c6898a850569 0xbea542c2850ad2 0xcbc32e4c3f865e)) (q (w 0x35be6a6816a9883 0x6246c6c1c70455 0x364603a88c49b1f 0x364e43081d110e5) (w 0x25a26cac6751739 0x7cc47087e90cea 0x265c280899092d3 0x2c4cb4d978e2e)))) (q (q (q (w 0x1f726ccc00f0022 0x366e3dd87ff0296 0x36760a9814f0f4d 0x4f409b804d00d1) (w 0x368633a893c9b3f 0x32e64398cb910cd 0x1c3a6ccc8d91b31 0x239c00780110016)) (q (w 0x87c48d8c4e9b47 0x237446d81d10326 0x246e470886b1106 0x31fa6d2c2cf0fc9) (w 0xb3c3f44c7f8022 0x88436a841a9b4f 0x313662686688dab 0x36226d4c66d0f41))) (q (q (w 0x6ec6cc4d898466 0x36b601381429b57 0x228a6d7c24106bd 0x23e2487ca05121e) (w 0x25944398a058326 0x171c6894db18446 0x2ee61648bb89b67 0xdaa6dac25f06d5)) (q (w 0xecc2b14db784ca 0x19b4220883e9b73 0x1a5634a84e09b77 0x1c32357c6af0e7d) (w 0xc6c5d9473f8a1a 0x308e61181429767 0x1c643bd4dbd8206 0x144428687148e33))))) (q (q (q (q (w 0xfa61f485c29b7f 0x1cfa5aec4bf16b9 0x18bc65a473f8a22 0x640cd4dc18c46) (w 0x2e5a0cdc21f0442 0x740cc4dc3810e 0x303e60785528333 0x371616682c30d19)) (q (w 0x40c5fe4dc78ba6 0x190c32585fc9b93 0x1a0c361819a8c97 0x372e04381448337) (w 0x155a6e6c76f0b61 0xf8c2764dcf89fe 0x374e0808ae49ba3 0x2f526eac3e316f9))) (q (q (w 0xcb46de4dd785be 0x171c6e68da89bb3 0x17741ef85be9bb7 0x377622c856287bf) (w 0x157c6efc52d19fd 0x340a6f1c5631bc3 0x8c45b580070062 0x379e1198d009bcb)) (q (w 0x13826f4c4130b15 0x373a6f5c6550b5a 0x361a6e7c66d0892 0xeec4ed44438886) (w 0x37b601483c29b0f 0x2b72361c6c30d05 0x126c09e4def8c42 0x158467f80a7027b)))) (q (q (q (w 0x126432f40a78abe 0x37c62af856119fe 0x1baa6f9c56103e5 0x24fc58c4df5850a) (w 0x11ac2154df78dfa 0xab432f446b922a 0x70c6588d06922b 0x360a6fdc36d1bf3)) (q (w 0x2b8c5f94dfd8ce6 0x2fce1f18c010222 0x1834517840d070d 0x38060c38d129bff) (w 0xad20e2c1c50c21 0x26aa701c2cd0316 0x7240e781910316 0x381e27f86529c0b))) (q (q (w 0x29d23bac1d10ee9 0x189c30d4e0985c6 0x382e3a381730ad6 0x1832706c2330445) (w 0x11942b04e0f8bb6 0x37fe24b8dfe9c23 0x1972709c1d105d5 0x9746fc4e158552)) (q (w 0x38561568e149bf3 0x18c270bc0750835 0x122e32186470916 0x254a537ca6f0bb1) (w 0x168c1c349538b2a 0x2c2e1e68b0a9c33 0x259270dc49507d9 0x1c0a562c1d1158a)))))) (q (q (q (q (q (w 0x188c4064d859b0a 0x31b44534e1d9016 0x387e11f86a898db 0x62410d822f0065) (w 0xc9a10dc23300da 0x10f43e143278d72 0x22da35cc95b0f6e 0x15542ac84ff087e)) (q (w 0x95612a822c92b7 0x388616482db0fa1 0x388e16482cf0fa9 0x1a4a712c2410f31) (w 0x2d6c2dc4693801e 0x35ce6b982fa96b7 0x1eba63fc8f318fd 0xd7c1ae823f0592))) (q (q (w 0x225403a87b29c4f 0x1f1c27f87b89c53 0x202418f89089c57 0x144c28787149c5b) (w 0x15ec2bb86409c5f 0x38ce2ed86609c63 0x193c32983fb0ba9 0x38d66a688ee8bab)) (q (w 0x1ea271bc2a70f09 0x9045dc4e398616 0x24943004e3b8cee 0x389633d8e249c7b) (w 0x137e270891709bd 0x2d7a48bc2c910cd 0x4438b4e3f8592 0x1c4a720c00f0016)))) (q (q (q (w 0x390e007800b0022 0x34e633e81551a71 0x20e447688b31341 0x39160c58bda9343) (w 0x391e30582131929 0x392648284ff119d 0x392e07d80fd0d11 0x2e4a27ac46d09e9)) (q (w 0x14043fb4b938b8e 0x393e10386929c9b 0x64c4074e51837e 0x3836706836c9ca7) (w 0x395647c8d831201 0x395e4448d831119 0x39660c0833b19b1 0x396e44681d11201))) (q (q (w 0x39760be818104e9 0x356a624cc491119 0xcac6db4e5f8b02 0x3c00589909cc3) (w 0x23bc7214e638022 0x39962ca87e29c87 0x398a733c43d1279 0x130c3d34e639196)) (q (w 0x15542ab8a79087e 0x39ae3498c3e9cd3 0x36743e481590f51 0x13940a78e409b3b) (w 0x36de19f8db69cdb 0x1f4a737c4c30fd5 0x13fc6a34e718986 0x39ba739c5590aaa))))) (q (q (q (q (w 0x39ce7398e6909fe 0x155c53c843d1245 0x24ec73ac5490aaa 0x22dc03a87b89277) (w 0x39dc12182229cef 0x1fea73bc8d10f72 0x1faa73cc7d9029e 0x38ac0ac87db09fe)) (q (w 0x1f9c0a788089cf7 0x200a488ce791222 0x39b673684e5029e 0x4cc09c849f01ad) (w 0x249c247829c8273 0x16544a3844507f2 0xa766d08b370f3e 0x256a24fc5db1ab5))) (q (q (w 0x39cc71588d51956 0x10fc3e2495b9cd2 0x2cd44834e73918a 0x1fc466c4e799212) (w 0x1b6619f86d88fe3 0x198431a85e91c35 0x18cc36c4e1b8cbe 0x22022f1c33f0bc6)) (q (w 0x38f42ff4e7d995e 0x90c4a88c6a9c7b 0x29de2ca8a7692a3 0x241c4808d7d18cd) (w 0x3a06224868e9cff 0x170a741c5c70f39 0x200c7204e8582da 0x351c28a8d489c83)))) (q (q (q (w 0x3a1e08089e29a93 0x310a0f6caed03d9 0x1f46094aed80fa 0x24464888b369827) (w 0x2a405683bd0071 0x284e19e8a12877b 0x34f2621cd910f89 0x8544874d3d8806)) (q (w 0x33de1548cf6921f 0x178a65bc547196d 0xe0c53345e38302 0x35c60628d7094cf) (w 0x2d72069c18101a5 0x19cc68445458a8a 0x150e2a18dce96bb 0x28aa53bc67314ed))) (q (q (w 0x6045fa4a2b9a9a 0x34262488d5697eb 0x360259ec1651679 0x5a46e04d5782ca) (w 0x36460b38e049b03 0x26aa537c57914dd 0x19d460749ab82ce 0x37063358e3c981f)) (q (w 0x381a2a2c6750a89 0x151c6884dcf8cde 0x36062bd8d809a23 0x2ee2702c6771c3d) (w 0x19b441f4bb98cee 0x37fe6a68dfe907f 0x106a26fc54709bd 0x39fc47d4e07887e)))))))) (q (q (q (q (q (q (q (w 0x4e4051836a9c3f 0x39fe10586929c7b 0x1f4a735c7851cd5 0x2592744c7b102b2) (w 0x234250fc0ef143e 0x3a2e46687b914ee 0x2e9a746c5c711b9 0x90c3e041098212)) (q (w 0x265a5d3c1d11cb6 0x29cc1494e5b9ba6 0x3a3e028809a94e7 0x354a748c51d154d) (w 0x157a749c945166a 0x1e4209ec52d027a 0x3a5647088e31466 0xcae195832918fd))) (q (q (w 0x3a3e0a38e8f0285 0x3a5e2af8adf0cbd 0x2d7274cc06d028d 0x11043bb4e9b8b8e) (w 0x158c4d180229d3b 0x268e10985ee8047 0x3a7e40280f91199 0x24a65ae89291265)) (q (w 0x3a4e4a28e931ac5 0x39e2541ca831455 0x2e1c2fd4e799d26 0x2774518830514be) (w 0x8cc3c0878706d6 0x16542e389710c8e 0x275e19e89d692e3 0x1aea486c90d11bd)))) (q (q (q (w 0x1efa010c58d0042 0x368a35dc8fb0486 0x390c6bc86430b2a 0x3a4e65487fe970f) (w 0x3a723f7cbe50fdd 0x142c55c4e9d8486 0x3a8631a87f09573 0x3442682cd050455)) (q (w 0xd0474b4ea381f2 0x1cbc3304e978a66 0x14cc1a0856106d6 0x3a9e0b685ee9d4b) (w 0x1eca5e1c2db1785 0x56c3e94ea982b2 0xa645f24eab90f6 0x3abe26187d49d5b))) (q (q (w 0x36f2331c5c50cc5 0x40c38b4eb1866e 0x42c3894eb38216 0xb6c3f44eb5821e) (w 0x2060408c109d6f 0x122a608cea90fa9 0x7a41f447198e32 0x5bc0b6830287d3)) (q (w 0x393672688969d73 0x2fd241dc83b148d 0x3aee24f8ae70412 0xdec1c184051595) (w 0x1152202cb690852 0x3092226c381089a 0x1bf43ca45df8bbe 0x82424f4795926a))))) (q (q (q (q (w 0x19646c34c2595ce 0x2db61538b6c9b0f 0x3af60ae815b0f4d 0x225475fc5691ad5) (w 0x3b0e13f8c469d83 0x3b164668547117d 0x3b1e46885471185 0x318a764c5470f71)) (q (w 0x2aea631cccb0a8e 0x60c72f4ccb8f36 0x35043fa4e5f8afa 0x278e08889e29a83) (w 0x30ca765c11116dd 0x286c37f4ecd8132 0x77c0074d419a82 0x26a42ae41df9ace))) (q (q (w 0x38e43d84ecf83e6 0x386a496c35d125a 0x28fc2f581810426 0x7cc29083ed08f2) (w 0x350616d8d408bd7 0x23dc6bb85c716e5 0x2dce2ca866711d6 0x1152496c6671259)) (q (w 0x1dca22ac4c70992 0x11523b9cb810afe 0x16043044e1b88ae 0x386c767457f8afe) (w 0x386e0f984570afe 0x319a71cc31f1399 0xbfc13c83051316 0x22024c5c6670606)))) (q (q (q (w 0x231a767c87f0a8e 0x2c0a768c8d50a8e 0x151c427447d88fa 0x3b243db484d909a) (w 0x2c0e10381ec909f 0x3b263fd85470ff9 0x3b4e574840904dd 0x2f3c1f64ed58abe)) (q (w 0x28fc5c585ea979f 0xaf46c545eb83e6 0x332c39d4a3f81b2 0x17aa5c5c2c9050a) (w 0x129453145eb954e 0x2dcc4774ccb95d2 0x93c5c54b7391ce 0x3b5e1ee8ae89717))) (q (q (w 0x132456585dd15d1 0xb3c1e54ed99032 0x3b7616787e09db7 0x23ac5c38a890525) (w 0x60c47788f711e6 0x2e4a544c18502fe 0x35dc47388eb0b2a 0x1a4a5c3c8ef11ee)) (q (w 0x24dc6c5469384ce 0x2a2e3338a8a926f 0x38e274ec0751d39 0x259a71cced118c6) (w 0x44c6114edf8326 0x286c18f88911dc3 0x5443d34ee3860a 0x2f760718bdc9dcb)))))) (q (q (q (q (q (w 0x2eea71cc14d1c71 0x273c29e4ee781fe 0x34d44334ee9898e 0xc7c0a689cc9a6b) (w 0x273647b8d771006 0x148c29084b71382 0x2a244e04eeb83e6 0x148427c86670ee6)) (q (w 0x1d923b9c1f30a3e 0x30042e18b85044e 0x4442748773138a 0x51c0a184250226) (w 0xb3c53f84ab1dd6 0x12ae0f983cb0a42 0x50a3b2c547119d 0x1d94460477381c6))) (q (q (w 0x3b1c21289710ecb 0x2b2c2dc8e391d8a 0x10342988ec914fe 0xb3c4d48ae91da2) (w 0x34d425586dd1536 0x199c25b8df30796 0x296c18144ab83e6 0x270613e896692e3)) (q (w 0x93c61c84411b09 0x1fec3d487c9100e 0x1f8252dc809101a 0x12ac54e4d35829a) (w 0x37ce503882e8957 0x1ea271ccc8d0285 0x23ea775c14d02ae 0x234a776c8751dbe)))) (q (q (q (w 0x33346be890306c6 0x2a2a1b1ce1d0c46 0x201c40285c70b2a 0xd8c37f831f1c5a) (w 0x2e942538a1686c7 0x285e25581f30ac6 0xf2c167857f1511 0x285c437856109f2)) (q (w 0x30b250bc1f30cce 0x12a461989e10216 0x2645d780910732 0x285c1ed81f29513) (w 0x64c48c864687b7 0x2a241e58855059e 0x16542b18561096e 0x386c47388ef0ad2))) (q (q (w 0xf6c43788eb11e6 0x12ac0f98667142e 0x2344285836287b7 0x1f0c0a888091212) (w 0x3b943e449199012 0x1f1c69f87a8942f 0x38c25a4a89999a 0x10a270ec3991c37)) (q (w 0x12ac253ced7094e 0x12a44084e2d83e6 0x51a76bc089085a 0x2f9c04c8baf0952) (w 0x3b5c3de8c39084a 0x239c52987890e0e 0x1f8472182e1059e 0x5fc0c1886f0afe))))) (q (q (q (q (w 0x2a7425b8e2d030a 0x3a9a1edc4ab07b6 0xe5c70d44a982ee 0x13241be847f12de) (w 0x151c469439783e6 0x13242b144ab918a 0x12a21edc3db03e6 0x4441ab44a982e2)) (q (w 0x151e18f8a5e86af 0x4a42dceed10b5 0x2a763688a5382ae 0x2afc0f8817b1a6d) (w 0x386e01584b49a6f 0x3a9e0718e2d828e 0x43c0a280531315 0x3b3c6608ea712de))) (q (q (w 0x318c764849314d6 0x26a451283871da2 0x156c27c8af90dba 0x15a41ed840703e6) (w 0x3b5e76287650956 0x7cc2ad8e390969 0x32ec3604ee587b6 0x16ac57f4eed811a)) (q (w 0x3841cb8eed109a 0x3b1c4278ee501b2 0x3b5c23084630762 0x7cc57c87651d8a) (w 0x361461c439787b6 0x30e61ed8431049e 0x29026c2c189189d 0x20dc2af8ec7096e)))) (q (q (q (w 0xf6c21881f3059e 0x29067688af90dba 0x3b5e07080e312dd 0x3b1457f8ed51481) (w 0x1b743b283db03e6 0x115c48c4397872e 0xf6c0f9839708b2 0x2fbc1b18d528ecb)) (q (w 0x3bac3b28a89049e 0x115c21886671c42 0xf6c0f9839708b2 0x12dc5b98ae886c7) (w 0x7cc22b844b0862 0x157c0f9491987b6 0x2ba4512855e9483 0xf6c0f984510896))) (q (q (w 0x2dcc4d2876496e7 0x23bc43a82c915d2 0x7cc1cb84570896 0xd8c1e5476587b6) (w 0x157c27c8b8716e6 0xe5c22b84311232 0x2fba1b1c3db03e6 0x39042ca824f02a2)) (q (w 0x239c3de85331c7e 0x157c0c2817f0306 0x11642188667134a 0x2ba25f7c3db03e6) (w 0x112c5f7855b139e 0x1d941b181f307b6 0x23c3894363872e 0x223475a8cc1028a))))))) (q (q (q (q (q (q (w 0x24246be8e1d14d6 0x269440484f90926 0x2ba45b985691482 0x21d448088fb0d22) (w 0x115c22588ef120e 0x337a3b2c1f307b6 0xdb442b82e10132 0x29cc11982430ea2)) (q (w 0x23f447f88f90f7e 0x10c427c876508b2 0x246452083db03e6 0x3304667871090af) (w 0x2164595888f060a 0x171c2fd876913ba 0x199c40588d31216 0x5123b4c3db0862))) (q (q (w 0x195a595c099185a 0x5b232bc3db0862 0x5144b18b6b021e 0x2e4a5f7c0991656) (w 0xf6c21887c7199a 0x195c53988789727 0x1da42b48b930486 0x1da62ca83db0862)) (q (w 0xb3c12186231255 0x21cc48187c1120a 0x116442b85950ed2 0x2e8c1e58b730eca) (w 0x199c2498e1d17de 0x290427c8b870d22 0x10c41b184251232 0xf6c0f9839708ae)))) (q (q (q (w 0x215e57489a48ed3 0x24ae04c8c371655 0x15a4495865700e5 0x239c3de88f31882) (w 0x160c2c0886f11d6 0x10943b2876910ae 0x1164225866706c6 0xf6c0f9839708a2)) (q (w 0xe5e23c8bce86c7 0x7cc2308b21106d 0x54469f476587b6 0x33fc40487c30ed3) (w 0x7cc27c851d0a46 0x1da4401492b87b6 0x1da60f984f90a46 0x157c595c4a5179d))) (q (q (w 0x21d41648d7d1256 0xd8c1ed81f30eca 0x2a9c28e839696e7 0xf6c0f98b731212) (w 0x1e6c1b0439786c6 0x1f8423681570c32 0x8cc3de8769179e 0x35dc4738e3f08ca)) (q (w 0x23dc4778d4d11e6 0x6140bf818311d6 0xf6c0f98667072e 0x30c45e0439786c6) (w 0x3b84546898b0e26 0x3b9444680e30226 0x2c8440483b114d6 0x13341ed84f90a46))))) (q (q (q (q (w 0x23ec2b48875140e 0x7cc3b28901120e 0x2cac520461986c6 0x1d946be86190ed3) (w 0xd8c1cb842507b6 0x18643b289088c33 0x2efc181461986c6 0x105c4438113151a)) (q (w 0x1cc03a88e70326 0xa3c23282610f7a 0x23ac4778d4d11e6 0x60c1c188bd10de) (w 0x281c30c818506fe 0x7cc3338397084a 0x1ce1b184cd07b6 0x1f144818c390fd1))) (q (q (w 0xc3412787b0872f 0x277451886510d1e 0x188c32287810f0e 0x171c1ed84310cce) (w 0xe5c3118d3e882f 0xf2c7108eeb14b6 0x13e428e852319fe 0x17c41b183db03e6)) (q (w 0xb241cb461980e6 0x33e420b439790ee 0x2e2c445441783e6 0x388420b88730f82) (w 0xd8c4bf81f2882f 0x1d9408984168ecb 0x11b423c8cff072e 0xf6c0f98619179e)))) (q (q (q (w 0x21721cbc07306c6 0x1c442d581110d82 0x21dc3e2890311fa 0xdaa20bc363140e) (w 0x39522d5c36d1c12 0x29cc439888b126e 0x10c433385ab0466 0x186631185f107b6)) (q (w 0x2a3427b805514b1 0x13de1b184cd0226 0x186476d8a7310e5 0x8cc27c83db0862) (w 0x7cc1b185230b56 0x12c41e5841709ee 0xec477280d901c6 0xf6c28e8b2119fe))) (q (q (w 0x7cc1cb842500e6 0xd8c1ed876906c6 0x217c7768992872f 0x1f1c772865701c6) (w 0x14745908cff0762 0x23fc43c83db03e6 0x23fc2b48769140e 0xf6c1cb89051216)) (q (w 0x37ca1cbc07306c6 0xe0c2348aed17ba 0x1cc2f8839706fe 0x17aa039c36307b6) (w 0x273c5e784791da6 0xf6c0f980730a42 0x20540f9407386c6 0x2464520439787b6)))))) (q (q (q (q (q (w 0x215c1b18073072e 0xf6c0f980730896 0x44c0718c2c872f 0x215404c8145028e) (w 0x31fc47385690cae 0x21bc47588ef0f7a 0xe5c0c2817f0306 0x7cc039845708b2)) (q (w 0xb82039c36307b6 0x377c42743639a0e 0x1bfc0a681571d92 0xf6c0f9830d18c6) (w 0x3b3c36e8ed109f2 0x2c621cbcaf9059e 0x1b9c34b8d8b155e 0xc5c25586f30f2e))) (q (q (w 0x2be476884f91d92 0x118434c8b94882f 0xe5c2128417144a 0x1b7457c8ecf059e) (w 0xf6c20381f300e6 0x24246be892a872f 0xf6c0f9851d154e 0x13de0718cc6882f)) (q (w 0x281c77285bb0b72 0x2c841d8807314fe 0x28c461083db03e6 0x24b45448703049e) (w 0x199c67f84171dd6 0xf2c27c83db0862 0x7cc28e85231c42 0x200c0a68d40882f)))) (q (q (q (w 0x13e420b88f71aee 0x7cc1e583970a46 0x16ec27b89c4882f 0x1cc5038a7f1dca) (w 0x2c8455383b10d32 0x13de0f9851d07b6 0x6140bf82e1133d 0x105c21284f70bd7)) (q (w 0xf2c0f983970a46 0x16f40778a50872f 0x186c06c85670286 0x1b9c34b87551b16) (w 0x131c32287890efe 0x318c1428a41096e 0x7cc33382cf0956 0x2bfc1cb807307b6))) (q (q (w 0xf2e7678af90dba 0x1fd44478ee30e45 0x2a5448544179592 0x105c43c880d1122) (w 0x10242df8eeb038e 0x131c574894d19fe 0x157c0778105096e 0x1cc1ed81f312fe)) (q (w 0x105e71083970796 0x4dc27880c101ad 0x157c25b89cd020a 0x6140c183850692) (w 0x7cc1a78e21082e 0x17aa060c3970796 0x290466584a50b42 0x1cc0f980c1084a))))) (q (q (q (q (w 0x2902060c3970796 0x7cc06087e11996 0x3061cb83cb00e6 0x51209bc10f15c9) (w 0xe5e4e4834995c6 0x2a9c2498ea712de 0x171454585951d8e 0x330453f8ec51732)) (q (w 0x7cc27c855b080e 0xb3c36e807307b6 0x3b5c74c43cb95f2 0x7ac36b82430442) (w 0x3b1c427884d038e 0x10244ff85bf0f12 0x25343228aa719fe 0x199c25b84c715d2))) (q (q (w 0x1b7403983db03e6 0x318c1e58a4118c6 0x3b4457f8af9059e 0x7ac0b643cb8182) (w 0x38403983910606 0x3b840a18145004e 0x30606083cb0226 0x12a21e5c0950291)) (q (w 0x108c1f3814701c2 0x1a4424989c51c3a 0x7cc22b80730abe 0xf6c2258ae907b6) (w 0x38c4e1441783e6 0x16e457783e701c2 0x60c1c285810bde 0x112c0398a7f082e)))) (q (q (q (w 0x7cc060845108ae 0x38c56b40c187b6 0x7cc76a83da882f 0xe5c76b44258182) (w 0x26a453f83b11dca 0x3041ed81f3084a 0x1092249c6dd00e6 0x7cc0608521139e)) (q (w 0xbd408b44258926 0xf9c577814501c2 0x19742dc85bb0846 0x15f42c181830b02) (w 0xf6c2ad8533134a 0x1cc21280c103e6 0xf6c22588568927 0x10940608493139e))) (q (q (w 0x27442af449383e6 0x124c29089cf0d22 0xf6c03980c1084a 0x3bac50b407383e6) (w 0x286c549835a8183 0x1f4c0a687f483e7 0x1096039893487b7 0x2422249ce2310c5)) (q (w 0x2352252c6730cd6 0x12ae48288c71a22 0x297a27bc7a51a21 0x1cc5f6456797a6) (w 0x344403987a48b43 0x159e2b3868e8b7b 0x28922f5c0e31855 0x55c3dd4619931a))))))))) (q (q (q (q (q (q (q (q (w 0x1f1a32bcebd0fba 0x1cc4638d471c2e 0x1cc0c986d28ccf 0x22e427b88dc8da7) (w 0x103456544f780e6 0x2e0c3054407880e 0x1bfe13887508dbb 0x158a381ccab166d)) (q (w 0x63c15c472388c6 0x8240f64755859a 0x1da60398b9c8ecb 0x23423c0ce8d11bd) (w 0x2d1a3c3c8b7087a 0x19dc4514789879a 0x2de443147978ce6 0x23223cdc0730926))) (q (q (w 0x39d2381c0730e06 0x1f405547a580e6 0x213e2ed83ba909b 0x215632b8c111131) (w 0x234242fc6731201 0x1a1c3ed48e78ce6 0x246633a88b891ef 0x2372495c6751b31)) (q (w 0xcc0e8892d8cea 0x19d4464493580e6 0x25fe33988fa92df 0x228a4c5c4c91351) (w 0x19dc453495f92be 0x4dc3d349c38cd6 0x4de0a681510da2 0x1c5c0878ae51dd5)))) (q (q (q (w 0x30209bc1370f92 0x4dc07181470106 0x64c3d741379982 0x3aac44149cd8f7e) (w 0xf3421e890093ff 0x285e039841f083a 0x5b23c0c78111c5 0xc146454a4183ca)) (q (w 0x26fa528c35d0466 0x1f361b583690f9a 0x26fe47d819310e9 0x2ee23cfc0730f3d) (w 0x34d44014a5b80e6 0x2946528836094d7 0x1cf249dc0731275 0x1cc5d04a73884a))) (q (q (w 0x1a4e13686929513 0x27ac2ed85391595 0x2ae4558877c9517 0x1e0e0398782951b) (w 0x15522acc0730ab1 0x1cc270455580e6 0x137603984dc89c3 0x154a2abc0730aad)) (q (w 0x1cc271455380e6 0x106e039841a89c7 0x106220ec0730839 0x1cc20f441980e6) (w 0x2a4e0398b36883f 0x24c254ac0731669 0x1cc5bc493180e6 0x24e60398938955f))))) (q (q (q (q (w 0x2d8a334c0730cd1 0x1cc3d14ab180e6 0x1e8603987a08f47 0x1852564c07316e1) (w 0x1cc019461580e6 0x24f6039893c8067 0x2ce2571c07318f5 0x1cc5db4aef80e6)) (q (w 0x250e039894295f3 0x2dea57fc0731719 0x1cc68d4b2b80e6 0x251e0398946966b) (w 0x1b5259bc0731971 0x1cc3ce46d580e6 0x1e4603987908f3b 0x1a52375c0730dd5))) (q (q (w 0x1cc6dd469580e6 0x2d8e0398da09673 0x36a25b8c0731b29 0x1cc6ed4b7380e6) (w 0x2dee0398dea96f3 0x20fa3bac0730ee9 0x1cc3cc483f80e6 0x2e1e0398c0e8f33)) (q (w 0x27525c5c0731899 0x1cc10d49d580e6 0x1e4e03987928437 0x34e25c6c0731cd1) (w 0x1cc71d4b9380e6 0x2e860398e24973b 0xa725d1c0731be9 0x1cc73c429d80e6)))) (q (q (q (w 0x1ba603986e8976f 0x25425dcc0731d05 0x1cc74a495180e6 0x2f3e0398e069783) (w 0x25124adc07312b5 0x1cc5b2494580e6 0x2446039891096cb 0x399a41dc0731075)) (q (w 0x1cc34d4bed80e6 0x254e03989528d37 0xca039c0730f29 0x3e434a4795845a) (w 0x6ec2f6861097df 0xc5c4444c0f82f6 0xa40d04c11900a 0x180c5cc4c21845a))) (q (q (w 0x37b4116460388ba 0x130438a4c398456 0xe2420e44bb8976 0x38c07087108983) (w 0x1b52620cc65028e 0x158a36ac3cd03a2 0x130c3f44c4d9bfe 0x10cc27e855698c7)) (q (w 0x242c18f880a98f7 0x87e0d3821e9957 0x66a60cc5e71831 0x1f4388419b843e) (w 0x2454530421f8106 0x331e5b08cb98682 0x5643e2821f1881 0x1fa2665c0e10fd2)))))) (q (q (q (q (q (w 0x332e665880b029e 0x51a667c26b18fd 0x337e0a180ff043e 0x5640a787c51016) (w 0xdb2665cccb0fd2 0x333e5da8c07199e 0x28e05183650265 0x1adc6c882390441)) (q (w 0x26d4373827b0572 0x19b45b98669155e 0x384409880b08473 0x8e444740b188ca) (w 0x704058832d120e 0xd0463f890b0346 0x21dc051836b0ea2 0x21c10f885d017a))) (q (q (w 0x22d4478806d027e 0xaf406c8bb5107a 0x1ad466f8c41199e 0x332c470834f02be) (w 0x1582051c09d0232 0x332c47088f31aea 0x102c77387108163 0x2ba4263808d0126)) (q (w 0x244c66588e11882 0x23f2058c8f30162 0x19cc43b80bd93aa 0x21741218c4100da) (w 0x2c605187c50162 0x241c098c8f3106d 0x57e66588e10162 0x391211cc26d1bfd)))) (q (q (q (w 0x884111865503f2 0x10944a286d70f1e 0x23c462189d50cd2 0x1c421b2c66b107a) (w 0x17141b28395182a 0x8cc130885d0c12 0x31fc14880d30ea2 0xefc43b82cf0472)) (q (w 0x2894485839d0766 0x57c27c855b0a66 0x12dc05889071426 0x28c66588e111e6) (w 0x358c63540b18fd2 0x34e299890b0cda 0x9341b583051ad1 0x1d9c3c780d30466))) (q (q (w 0x1f1441e88b5084a 0x23cc512839d09f2 0x2384299890b0cda 0x114448388c51996) (w 0x157c2b18a250c32 0x238447980a30162 0x1d5441040a39996 0x190c2fd80e7098a)) (q (w 0x22d447e8d63176e 0xb3c32485f1107a 0x1dfc3b386690dce 0x1fa42188877084a) (w 0x1c3421a85fe8163 0xc8c1b581730466 0x18b45f28655060a 0x1e3c2cf859d0c5e))))) (q (q (q (q (w 0x10944a289390ece 0x22d44788877059e 0x158425b84f9107a 0x332c47080b10ac6) (w 0x231405187e91016 0x158c4c585608163 0x34e66588e111e6 0x34c67f852b17c5)) (q (w 0x1f1466588e111e6 0x1fa4051880b0296 0x19cc62f80b11216 0x1f1466588e111e6) (w 0x1fa4051880b0296 0x31fc10880228163 0x2dfc3a885630472 0x241c13884651c22))) (q (q (w 0x202c0a587c50162 0x332c47087e90146 0x28e08789488047 0x2ac2058c4090b7d) (w 0x346a840d393ba 0x8e6383866882bf 0xb411481c70f25 0x30c44780ef0e22)) (q (w 0x21c6af8dc31b96 0x53440581570f8a 0xd541ac82330fd2 0x1862114c023114a) (w 0x241c2328e111bfe 0x8cc114885d0482 0x1f1466588e111e6 0x1fa40a6880b02ae)))) (q (q (q (w 0x2072114c023114a 0x71c17c4323884a 0x1b410f80c50442 0x223c0818b9718e2) (w 0x26d41ad873b060a 0x202c21287a10dfa 0x1fa40ab87c5029a 0xb6c01188a50ce2)) (q (w 0x31601188a50fd2 0xd6c2ff83050cc5 0x109416d86fd0ece 0x10c467f84990cf6) (w 0x38442b0855f120e 0x23cc062890b0a66 0x55c3e28ccb11c2 0x22943f4814d1016))) (q (q (w 0xd0c05340c58046 0x25d439d40a78a66 0x31fc053890b061a 0x8c464f825b038e) (w 0x21dc0168d01058e 0x30c44780ef0e22 0x21c6af8dc31b96 0x23cc11480c50066)) (q (w 0x55c3e2814d1016 0x238401188a50fd2 0x18442640a79996 0x28942ad83c1014e) (w 0x1f140a6880b1bc6 0x8c45287e902ae 0x3164798ccb11c2 0x29c03081010269))))))) (q (q (q (q (q (q (w 0x3142b08cff0936 0x5343e2880b1bc6 0x8c45287e902ae 0x8e4798ccb11c2) (w 0x26aa030c5e10b7d 0x74456440a78322 0x8a626084b4818b 0x182039c67700e5)) (q (w 0x2cd43f4406187ba 0xd0e0638a5884b7 0x188c4534359822a 0x328c588800e86cb) (w 0x62461743c183ca 0x126620183ea87bb 0x2e007800b1ac9 0x1c92007c2c70fcd))) (q (q (w 0x3084115449b9932 0x198e17d888c8983 0xca33bc6771921 0x1cdc68846b58462) (w 0x207623984e28eab 0x21360c9828515f9 0x283a4a4c4c7141d 0x273c4e14afd954e)) (q (w 0x2c444a48afc9623 0xbba4a4ca0f0ab6 0x124a57ec20503f6 0x60c33b44939c42) (w 0xc8233bc18502fe 0x25242b04b118a5e 0x270c33b898b141e 0x33fc2b04949941e)))) (q (q (q (w 0x25264a4879697c7 0x128a5f2c5330abd 0x26342514c218e46 0x270c50786770947) (w 0x334233bc7971292 0x3b0a3cbc00d00b6 0x27a24a4c0b9008a 0x109426b49c38a12)) (q (w 0x22244ea886089af 0x1e343ff4a0f9b62 0x30be33b88991106 0x14e211cc23906b9) (w 0x195c44c4c9f8bb6 0x10045cc4ca39b3a 0x292c3cf4ccb8b72 0x10943b34ccf8c36))) (q (q (w 0x294266fc60119a3 0x245c44a4a5183ce 0x9560f08254922f 0x316a68dc0d30ca1) (w 0x90426b4c5b866a 0x187630e8ab09a6b 0x1e8269cc6770f31 0x33b41b64d3f8e4e)) (q (w 0x33b60f382611916 0x38426a0c5c51689 0x1e826a3c465189a 0xcb417f44cf899e) (w 0x359668e8bba9aa3 0x1e826b4c4ff0aa9 0x19b468d4d778ede 0x83c6b64d1b8b8e))))) (q (q (q (q (w 0x406f4d7d8426 0x11242ab40018006 0x37e33d8d348007 0x13826cac43d0ab1) (w 0x93c7404da18a02 0x36ee0f38ae69b53 0x2f6a6edce15191d 0xb3c49c4bdb835a)) (q (w 0x37ae24d83689bbf 0x1dfa6f6c2c90471 0x176c4194df3884a 0xda470a8c99150e) (w 0x133e1e684ce9067 0x27526fac4ff0ed1 0x14cc7194e0780ea 0x15c2704cea50682))) (q (q (w 0x176c33089a90a42 0x15c643c887510de 0x2824306840f1a4d 0x21d433588790cc2) (w 0x385633b8a110ce6 0x1d43b6883310c1 0x98413888450f5e 0x179c2e282331a4e)) (q (w 0xdac2908869079a 0x2da46dc89a88edb 0x1484504876d10ce 0x21cc508867710de) (w 0x21d433588790bca 0x181c2b0476d8ce6 0x19cc43a876d06d6 0x1db670a86771422)))) (q (q (q (w 0x26a429083b90ac5 0x176c2b8866108ae 0x19ac43c886f0eda 0x15c6508867310ea) (w 0x21d443c8b831961 0xcfc36e8b5e8edb 0x21e42b8833b1a4e 0x19dc339866b10ea)) (q (w 0x2a8c6fd80329067 0x38243f983cd01f2 0x28262e2887310c2 0xfb44378745154d) (w 0xcbc4338a0910d2 0x20cc2f28659060a 0x349c19f8b5f0eda 0x21d443c85710676))) (q (q (w 0x19dc50886730cd6 0x1d14574855c8e8b 0x21d42f28a1110de 0x21e441986590ce6) (w 0x20623a2c5710cd6 0x179432c874515d2 0x21d443c85711066 0x21bc50886730cd6)) (q (w 0x17966ff85608ae3 0x2612069c0d30ca9 0x2e9c62443bf877e 0xf523a2c223044a) (w 0x734554476d87e6 0xbd43c988609033 0x20ce0778305038e 0x28263398a7b10e1)))))) (q (q (q (q (q (w 0x29ee37e877f1695 0x2d2e21c84350e29 0xdac1b481bb1c9d 0x2e9e2b88a929707) (w 0x36e604c8bc50289 0x1da2704c099186d 0x2daa70ac66f0a2a 0x12cc5b74e178132)) (q (w 0x26470b8d3700ae 0x68269bce091b72 0x6860f88abf02f6 0x26469b842f00b6) (w 0x2645b58e091b72 0x2c8c4c34d379c12 0x38767048e169b73 0x7a44e980991645))) (q (q (w 0x5147048d371c3a 0x3e46d041e98132 0x51465d81469647 0xd7a65dc96313a6) (w 0x1fcc430830b12ea 0x321c3aa497581de 0x21a426785c50f46 0x1dc408982f510e6)) (q (w 0x19dc431814d12ea 0x51407781e910ce 0x71c68082330fa2 0x1fcc65d802d0462) (w 0x21cc41f887892eb 0x1dc643a877119b6 0x3bc18b866d0f25 0xcec2908cea990f)))) (q (q (q (w 0x218408b8c8710f2 0x98437b88750ee2 0x8cc0e389751902 0x21bc0168d010462) (w 0x32ec004800703d2 0x1e62118c7f3028a 0x8c40a34771849e 0x5441858d388463)) (q (w 0x312c2ff4975869e 0x1ca43b38b370836 0x21d42b887a3084a 0x25d443182610dee) (w 0x7a44338233044e 0x21c3d7806d0fe6 0x42c086886910c2 0x8c4049808d13a6))) (q (q (w 0xdb44198cb28def 0x1fcc4ba886306d6 0x42c43080870f5e 0x8c4049808d13a6) (w 0x2c445744c4b8dee 0x20cc1b54c818946 0x93c59b886317c2 0x29fc64088750882)) (q (w 0x1e8c394886910de 0x29f4439483390ce 0x344427087930b8a 0x21e428583170caa) (w 0x109439b878f1066 0x21a407788670f46 0x218437b85711896 0x1fcc0f4810b021a))))) (q (q (q (q (w 0x24c04689d300da 0x2ab411880870f5e 0x8c4049808d13a6 0x1bde12785a08463) (w 0x50c04980e113a5 0x30da419c1450d82 0x20cc0ff8a7d8126 0x2fb443a42318462)) (q (w 0x53c68084c304c6 0x30c3f989d30fa2 0x372c57681470d0a 0x15c40f48867010e) (w 0x21a43d7823110d6 0x2e9c2ac8501087e 0x15c40f48867029e 0x8c443587d10986))) (q (q (w 0x50c070898883d3 0x1cf40f44231828a 0x8c40ff87f3084a 0x7a653e8571042a) (w 0x1e72069c30d01a5 0x2c9433b42318c46 0x20ce2648ee88ae3 0x16d24c4c23309ad)) (q (w 0xb2443d4b259aee 0x28c0f583d8974f 0x84c32c85ec87b3 0x2e265c486689897) (w 0xe440668d250f21 0x238c18288e10606 0x321c0898bc0990f 0x7445848e12990f)))) (q (q (q (w 0x21ac260828510a2 0x28b2584c8db0ad2 0x32ee33b8d19142a 0x236a675c2e106cd) (w 0x32ec5924d258ad2 0x34e60c087249a6f 0x2264623819b0e75 0x99c05d828504fe)) (q (w 0x1e040208aff0c36 0x238c68989650c46 0x1bf4521871b136a 0x2ac43d08b8b0cba) (w 0x60465d8633084a 0x235c41388ab03ea 0x34e444181d11a6e 0x8cc106820f040e))) (q (q (w 0x23820cdc8e111ba 0x2374428819b1a4a 0x8341038d388337 0x188c1868d1a840f) (w 0x2384319865d11c6 0x237c44c82071106 0x83c0cd825704a6 0x66e46e8181041a)) (q (w 0x8ac2e28d1310a1 0x188c47189730cba 0x1c6c521861b0c42 0x83669288dc840f) (w 0xa144b38189040e 0x32ec33486e71562 0x21ac44c88dd0336 0x66c0bd818119d6)))))))) (q (q (q (q (q (q (q (w 0x1dd44a482ee840f 0x624115885103a2 0x247437889410b1a 0x15a446f8ab10f42) (w 0x32ec46d8a2b1612 0x235c45581f502f6 0x84c182819b11ba 0x321a103c2070412)) (q (w 0x1c9464e83050666 0x81e10388830302 0x28ac2b487810b61 0x323c5588a4311b6) (w 0x81c0e382090416 0x23740bd81811976 0x28aa0cdc8e10336 0x2b22103c17b0bce))) (q (q (w 0xb3c3d3420f850a 0x1d4466d8e5c84af 0x126c0dd8e7e8667 0xdac1b483331bb6) (w 0xb1c3f44333865e 0x29fc75d449b89ae 0x276c6018adc8c67 0x2962229c45312b2)) (q (w 0x45600681150db6 0xda40dd82ad18fd 0x6fc4bc491d86d6 0x2a1c5c141bf9c1e) (w 0xcdc17f8b611293 0x30f41b549738206 0x322252cc52b19fe 0xe545ad4a8783d6)))) (q (q (q (w 0x343c2dc849d0932 0x2c2654385db0cc2 0x37fa498c43d1261 0x15a46674b5b9226) (w 0x30f62978c5a9807 0x1e8a058c4010161 0x31bc44c4c5b8cee 0x1ae46ae88de98df)) (q (w 0x321e18f87a88d73 0x16ea18ec31d10a1 0x19d43c1485183ce 0x322633a88828f07) (w 0x22f41c34935926a 0xdb265dc46308b2 0xe8c2fd4ccf84be 0x2646dc4ceb873e))) (q (q (w 0x10bc200842c9a4b 0x34e63398e429a6f 0x242a6bbc66b13d9 0x19d43dd4da18cd6) (w 0x15841dc89a89b73 0x115c2bf89a50f5a 0x376e22b857e8773 0x228444f8c031149)) (q (w 0x44c4b84c038cee 0x32760c08c9c92e3 0x34326ffce191959 0x3432704c387145e) (w 0x1eb270cc52115d2 0x52270ec55f1da6 0x160473f4d719ae2 0x299e1c08a669c4b))))) (q (q (q (q (w 0x32ea719c10f1d65 0x149c1904cbb88be 0x149e3388aaa8643 0x1582555c67b1b5d) (w 0x19e40014daf8a66 0x35a63378d688007 0xd626cac6791b29 0x35f44284359801a)) (q (w 0x2d6e6a68b5a9afb 0x2b2a5a6c57f1699 0x27ac29c4acb8afe 0x38ee22b8ed88a73) (w 0x303a203c37b080d 0x5940ec4c0f8386 0x16602c879683b3 0x2ee23cbc57717b5))) (q (q (w 0x19bc5b2466d8cda 0x254e339895296cb 0xf621e0c10f0781 0x19f434d43d9801a) (w 0x1a6e33b879a8cfb 0x2eda325c6730c95 0x224215479b894a 0x19cc3744bb788b2)) (q (w 0x101e1c184068dd3 0x34a118c66b0461 0x19e45f640d38ce2 0x180e22b86028ce3) (w 0x3b4a1e0c08d0781 0x179c6b9455b8ab6 0xb8c4f746798cc2 0x2ee623c8e1893df)))) (q (q (q (w 0x28aa5edc0f90ffd 0x168c3084bed8416 0x124459483ec9c33 0x1eb44e7854f08ba) (w 0x138c30b8d6a8f5b 0x399e33588d49cab 0x142628485050e19 0xdaa734c66b0f8d)) (q (w 0x712587c253161e 0x18320e2c2110426 0x846133836b0426 0x344273ac66b1121) (w 0x10c436787330f16 0x39aa36ac6d512ca 0x4e23c5c32f13d6 0x3a841b541398096))) (q (q (w 0x39ae4d6833f0a56 0x223273cc6731011 0x35245494e7f8ce6 0x39443044d49927a) (w 0x31a42ee8ccb0c1a 0x7860f084c08bbb 0x2182241c4830661 0x3c4514ba7974e)) (q (w 0x17745ec400f90ea 0x394616485268bbb 0x31de20d8c771ab9 0x24c26aec4ff118d) (w 0xc7c4484931859e 0x22da50dca1b0fea 0x20b43cb4d5d9aba 0x16e471285c28f2f)))))) (q (q (q (q (q (w 0x2edc5a48ddc9c4b 0xb725a4ccf108b2 0xb7625e84c505aa 0x12e425f8ead1b9d) (w 0x124c06c84d0976f 0x2652268c14910c6 0x2afa6e7c111021a 0x444016802f15aa)) (q (w 0x5140a381131b9e 0x56449e4ddd8132 0x305407189949d03 0x3a0e04c81471a4a) (w 0xbc4ca805716d5 0x51c0a28d251d06 0x35fc4854e838132 0x6240c986b49aff))) (q (q (w 0x125c48980ce9d1b 0x228c21e8894819f 0x3a8621e888c9d2b 0x15542ac84371b7d) (w 0x10c0fb81d89d4b 0x4aa0fbc2ed05d6 0x2c9c566412b874a 0x3782566c53317ca)) (q (w 0x37865de8b1515d2 0x21ca546c2851519 0x106a354c8a10d52 0x171c63a4ea7879a) (w 0x3aae02a849898eb 0x26a2756c89d1351 0x2982759c5331006 0x3b0e0c08ebd867e)))) (q (q (q (w 0x2982762c1d10f25 0xb1c44b4ec78682 0x2aac0074ec98fb6 0x16ba555c67706ba) (w 0x22841e687a10ede 0x162a767c677112e 0xb3c3f940218042 0xfec2d74ed18f92)) (q (w 0x69c2c643f387e6 0x28430041a7835e 0x1e72050c3ab075a 0x2cac6a741af8cde) (w 0x1f740aa87d48757 0x56c72643ad8f92 0x5343ff43ab8756 0xeb41d588990b1b))) (q (q (w 0x222c2b488888757 0x335666a88729657 0x25526f2c0991bc9 0x19dc3344ed383a2) (w 0x3b5e53f85c29dab 0x9ca76cca250ac1 0x2f620dfce0f037e 0x1c2a5bac5db16ea)) (q (w 0x11bc6b58043071a 0x107c1f9839f08e6 0x3a9c3d585691a22 0x1e843b78727079a) (w 0xffa1cfc7a30e6e 0x225c43d81150226 0x170c45083cd03a2 0x1b4c0e38a7f078a))))) (q (q (q (q (w 0x45644a82150cee 0x107e2c98595135d 0x227474a8b151131 0x152c50c446f8862) (w 0x188c27c8641096e 0x11bc57388a70462 0x22842dd8c690b8a 0x106c218841f1ca6)) (q (w 0x8cc4528a7f022a 0x225436989d5038e 0x1dfc3d089410e4e 0x251208ac677084a) (w 0x44c268441f8926 0x124c627446f913e 0x19fc28289c28b87 0x40c14384df0fee))) (q (q (w 0x134444b82b501de 0x170c43d846f1c46 0x454036807700f2 0x206c449889b112a) (w 0x1cdc4318193114a 0x227c33486e70f46 0x36456b41158cee 0x64c26882b9192e)) (q (w 0x1b9c4318e23113e 0x33044f9446f9daa 0x163a237c41108de 0x4544a0838b0b32) (w 0x227c0c986770f42 0x170a08ac89510c6 0x11bc43d86690dce 0x227c33b8193022a)))) (q (q (q (w 0x1e4a08ac8a510c6 0x3a02237c6eb1b22 0x36b434244d1887e 0x83461444df820a) (w 0x169a282c8df11ba 0x240a1dfc5a5077e 0x169647e890b1d36 0x210a2e1c9590809)) (q (w 0x34a063c0c70186 0x34e2d087690bee 0x9da385c73709c1 0x18fc3f7427782fa) (w 0x8c23f7c2d305b2 0x109439e85530be6 0xc546e287f28aa7 0xc563f688010fea))) (q (q (w 0x2aec15b80b708e9 0x7f434682950fe6 0x2f542b58d1b107e 0x19a43cf86e71496) (w 0x1dfc3218d830b3e 0x27a43a382df084a 0x12fc2a58dbf0e7e 0x14342888ed1152a)) (q (w 0x1fe43f68801194a 0x1ffc31186490ce6 0x249414a8e0a88eb 0x19cc3218d830b3e) (w 0xc922a5c5d30c46 0x1fbc14c831505ca 0x1c5438686f90a96 0x1e3c52585d30ba2))))))) (q (q (q (q (q (q (w 0x1e7c3c882310ece 0x1fe43f68801084a 0xc56311866d0ce6 0x3a4c21285530941) (w 0x188c33987ff08ea 0x19cc7688644864b 0x11d63398df30c46 0x1f22250c4c50f91)) (q (w 0x1dfc2508315097a 0xc563398475084a 0x12dc18a84f90abd 0xc561928ed1152a) (w 0x17ba192c9a30b75 0x1f40a044759afa 0x7945a141418202 0x22820f2cd230782))) (q (q (w 0x4a1e0c7c1049e 0x38407183e502b2 0x374c68f81468943 0x24c4cc44c5810e) (w 0x26c22a5c1450d82 0x35ac41a45d38862 0x5aa2f7c16502d2 0xdb43a88be90386)) (q (w 0x19bc6fa45f39a9a 0x1be65f68c388c8b 0x2c521b1c75106c5 0x1c423f7c8371d22) (w 0x51c0a280e3021e 0x30fc5848bbe9347 0x3684483832f142a 0x26be04988f30ce6)))) (q (q (q (w 0x241c19581c31c8d 0x30fc5f082fb06da 0x27540e382330486 0x1b443b89af0da6) (w 0x338a195c09310ba 0xcac147839105ee 0x1c4456b88fd14fe 0x1f140a18113021e)) (q (w 0x87e66089a3043e 0x1c4417bc05307fd 0x268c10f813f004e 0x35fc2de421f9982) (w 0x3702195c8d31b42 0x1b405e45bd99a2 0x115c4c28561160e 0x21dc1198da111e6))) (q (q (w 0x4f40338d20817b 0x15845de8cff159a 0x37ac44740678a66 0x217463f8b0b0672) (w 0x35ec63e826b04ca 0xd3c11985ff1672 0x10443d0876f1462 0x268e2e384cf038e)) (q (w 0x297c27c8cf90f35 0xdb41b582bd060a 0x241c55889dd1346 0x91a4d1cda11216) (w 0x191c317883f0b3a 0x157c3e28431096e 0x140c0d18bfb0ac2 0x346c63f84f90a0e))))) (q (q (q (q (w 0xaf4182833d14be 0x20f43a8836d06d6 0x2ac44ee88f1116a 0x242c6d0879f124e) (w 0x91c11985a4848f 0x28c42d489a3118a 0x91e4838da10f42 0x9a42d981cd1b01)) (q (w 0x16542ce851907ea 0xcb468d888f091e 0x8cc0d6836b060a 0x10c441f8af90ace) (w 0x91c46985230ac2 0x2ac4518876f13ba 0x46447888b50f42 0x241c2e38da10a92))) (q (q (w 0x32f438842479216 0xcc219ecbdd1ba6 0x1eac33680f3090e 0xcf44058d7f0656) (w 0x242c2668da111e2 0x104421a84391af6 0x10d616388768663 0x1c4221cc1e708e9)) (q (w 0xda223ac093011a 0x64c47e45038546 0x4ca283c8771716 0x941b645198556) (w 0x9c422d84d30112 0x16961368dfe804b 0x19d447083b91b41 0x171427c826e9347)))) (q (q (q (w 0xdac1828aa317de 0x26c648e865e935f 0x270e1a08a130a66 0x8cc1388c430da9) (w 0x74425189af118a 0x268c46288f3079a 0x36844e1880b01f2 0x234c447867511c2)) (q (w 0x1b5431989028dab 0x1b5610f8da110ba 0x1b544d1c673120d 0x2bf43a38e008dab) (w 0x2b2414189ab0d12 0x1b4037814501de 0x3b4c11081910316 0x23c445a883d1716))) (q (q (w 0x1a5c36b81d110ee 0x1d1e3d0876f0cd2 0x26ac0c880710449 0xc143ba8ec501fa) (w 0x8cc11e823706d6 0x21dc47888b50e8e 0x26be33486d703a2 0x31fc2328c0f1c21)) (q (w 0x202c1a08bb5048e 0xdb41828ec501f2 0x1f142d4836b0ea2 0x3b4c47e4247935e) (w 0x234c43b82470466 0x91e33486d7111e 0x2abc4d7c3050841 0x8841118d9108de)))))) (q (q (q (q (q (w 0xae24e1c6690dae 0xdb418282bd08de 0x270c1198a1386d6 0x2f824e1c6690dce) (w 0x23f453f86d3038e 0x3fc080871115ae 0x22d44e180d90286 0x310250cc87711e2)) (q (w 0x91c4818a1900da 0xb040b94a19911e 0x6440c58aaf1c96 0x88411181c905d2) (w 0xae2160c6690dae 0xdb415e8aaf014e 0xb04119823d046e 0x50c03680d90fd2))) (q (q (w 0x286407780fd12d6 0x22d441e86690dce 0x1f14469887711e2 0x217410f888f0daa) (w 0x2f61dc80bc814f 0xae4111801707ad 0x11bc141804707ee 0x2bbc42c82bd0f26)) (q (w 0x35fc4cf83170efa 0x23c445a883d1216 0x202c07c824710ee 0x1b9c36b88d3111e) (w 0x2ac44ee86690d2e 0xb0403088568583 0x23cc11980bd1cba 0x29c42e82471206)))) (q (q (q (w 0x18620886d5043e 0xee422b82110695 0x1b41118243120e 0x11bc15c80d9028e) (w 0x1d441b68305057a 0x21dc47888b506d6 0x234c447880b01f2 0x2f633486e70dae)) (q (w 0x1f1405e8b0300c1 0x29c42e821f0daa 0x50c5e48e8e80c3 0x18462189c301b2) (w 0x22d4053880b01f2 0x234c447887711e2 0x18642e821f0daa 0x6440c582911551))) (q (q (w 0x88c63f81cf0392 0x8cc13582650442 0x21dc47888b5107a 0x1fa406e89aa814f) (w 0x23c445a8c7f0346 0xb7c23b40bd90ee 0x121c1e3805d0d3a 0x2a24577812d0ca6)) (q (w 0x2f419f890b1afe 0x1e4c37581cf0392 0x29c1b58751060a 0x14408b806d0166) (w 0x27406c8143028e 0x19a436b87a30d66 0x202c07c8ab113ba 0x17601188d3111e))))) (q (q (q (w 0x29e33486e71425 0x26ac15c82cb0fd1 0x1e4c375846f0392 0x23c443b86690dce) (w 0x262c32f40bd916a 0xc5c48e890b1842 0x29c13280bd060a 0x1744e1807900ee)) (q (w 0x21dc47988f1116a 0x234c447880b01f2 0x317c462405d867a 0x2174479806100ba) (w 0x26c202ec6d5043e 0x140440589ad0682 0x1d0c549890b09f2 0x234c3f480230986))) (w 0x17602e88e10daa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,152833727062027),(1,12987016787981905428497),(2,14499438098204019736582),(5,8412526041763293757582),(7,131954281152569),(8,1026919682631073939),(9,657604719695413264),(16,7261360160768999016160686343028808),(17,933921),(18,132505044263057),(25,1425454),(27,500916249433730844048614312445708524388418),(29,517521504752677636828984098951),(36,129660024460957366941220875),(44,111612981051531),(46,119859720863858),(51,626470204061682467768225734801),(53,515044718053547159299254501514),(57,9335043341597928783904),(64,1058460275534078091),(66,114363102011527),(72,114363102257291),(75,936862533691826311),(80,2596428230617843604473831256891406),(81,129205167079563),(83,32071195419344213765582636496432873494),(87,6510288950),(88,129206643695786),(95,8117522258919379148940),(96,85771571175457),(98,4722848400468722704410),(99,1058466322848080019),(103,8892375604000712237256),(105,316950433158321367939996409888),(111,508942495779250208),(131,134703127953589),(132,986394433817034909),(138,12885426223),(149,25942769225122153660669548427196984680334556897306),(152,132506252443762),(155,102814806712353),(156,56826155056903920341344395),(158,1013427026764472460),(160,86321730297995),(175,96768768565387),(176,80273610948643),(181,8412526042313250930856),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,99515601338502),(195,194621209362531),(204,10847144907794660253719),(205,128657894252640),(207,76171218835662161023672476),(208,70729023424475179238113414),(211,1612345298024603689),(215,563013732344275036),(217,130870057148278909912268808),(218,96218677174414),(220,128104850071694),(223,626470506329940769437509845136),(226,8892267496166158344337),(229,2170465435547780508135207559380998),(235,10994520702001000833034),(236,262473513392659557448776220682),(237,10994736881380184383498),(239,68915892971990466314748043),(240,1058442681200779432),(241,1058452027854921882),(242,68915671588532037650309254),(244,1433654),(246,102266259734699),(247,1053937981860438154),(248,1053944578930204810),(249,5111553496100502555621359379415066),(251,52174349017582079009859655311515041832),(255,86322065752118),(259,139104395591853),(262,1053965465825337440),(263,4722884429266077171738),(269,3288653839),(271,12953542770),(276,100953275877099769103507470),(280,68727195140188),(284,576496490458316832),(296,2271877479334687806636249575604240),(298,1058442131310518414),(299,79168662855696),(301,513463688196710448),(308,1630361895557636173),(311,139104060408025),(315,1080969475833340048),(326,12483723443),(327,12081062034),(329,14020088509202183315548),(333,35737752051729),(334,21270163233633991685543990853955502112),(336,127243722429311588778786836),(360,96718788228419618550841369),(366,247614909260764848597254815769),(369,1515693),(379,842257802512687243),(394,702630269064978460),(398,1008901984511967265),(400,139104395944141),(401,576522881958805552),(402,9298240006267967348906),(403,2515266397298923014271456770277404),(405,76170370118761996584869914),(408,76166533002336031656779855),(409,9335133490564881146000),(417,70730241049186287272222858),(420,129207784128651),(425,14698373270),(427,129207382007947),(428,8634062628076712550547),(433,8633945523491150626991),(434,1135012667066310720),(439,1139516821147566234),(444,14794739153262386675778),(455,1468216364308684806),(456,12685041810),(458,132505044328583),(459,15772434571),(463,174243681686432774924282416076835116040206),(469,8265123235304231862305),(470,1008911880116510744),(475,1134942844319391798),(476,139104395993295),(477,132506990485680),(478,6494010598407284031622),(479,128108205826216),(480,8633940996796946661425),(481,15637733510),(485,113809789468807),(490,12175256455500821782538),(492,129205166882955),(493,837755296960430113),(494,788223402808057895),(495,1085496717511073962),(496,8302021236950171861131),(498,10134568984),(500,1058470171944280203),(502,8634067138824709456076),(505,1630361895557537869),(510,1058448728716075162),(511,102815746965650),(514,8892384605701536342214),(515,16175046861),(519,1139540461050364085),(523,1695879),(524,1504246261309063238),(525,1504246261309063182),(526,1504246261309030414),(527,105561707053144),(528,12953550905),(530,3383424),(538,62676525326361),(540,9298240006267967332527),(545,153824247165813226898073070772647151149090),(550,9335137994165448188104),(551,1026937277300465809),(553,76473450479740094760231119),(554,9335137994166656245968),(563,15034163405),(565,72543814313632103021019278),(567,2596396037224760788993072257359898),(570,96217066496114),(574,120960977428627),(577,34458075608697675058839570),(581,931043344366755119139970809908),(582,1049453076279591087),(585,1572921),(588,995415378242396298),(589,4722879928964984733728),(591,76473450479738993033724076),(592,680122717831962657),(593,1139543212178546904),(594,16913399937),(595,8670996659068152185039),(596,9298240006262598221958),(597,856730678146176996341057290266),(598,9335133493863080427692),(599,9003002016999626956948),(605,123314123386405014953541657),(608,96768768688296),(610,96217804710022),(613,1441220604597805088),(615,4722852930459380867114),(616,4722803380417313579025),(617,114363102445713),(619,576496490189815840),(620,132506721296433),(622,1558296054712647754),(623,14698127495),(624,1558296054712582170),(625,1558295504352788506),(626,98967590600728),(627,1053941280395296874),(630,120960977551507),(631,1139516820946280621),(633,139102919409821),(634,990912328102002771),(635,579423645832091459789945266202),(641,106115490029747),(642,896344759624742161511382515786),(643,576523427687817258),(644,122407429003680743806222365),(652,6936809037162194616460),(653,2515266406971510306941989988876316),(659,11806479192865622130720),(666,1139536064882999453),(668,1139540462124204220),(669,1135030266232520860),(670,9335110972568891982024),(673,106390084321065885076029457),(674,1585320400450560032),(675,114852565058373786924490781),(677,837765748294303802),(679,1085492869623152852),(681,316950433232180408977845878872),(682,12987084341976316444704),(683,12987084341976316379168),(684,12987084341976047943712),(685,1139536065151574225),(691,940945658153299779342303985744),(693,194620672491619),(694,194621209395299),(695,15637995687),(696,12349448321),(703,16175112400),(706,1085497267669565641),(710,8264843959344669401113),(720,562985691509030944),(722,72846193360505497414279337),(723,15638003880),(725,1135013221453136028),(734,2596457948432488976775887899197474),(737,72846414734948479882879174),(745,132498466873425),(746,4237315833064222388369022851401518292576829506),(747,1085495067505197165),(748,13429788193594314162220),(750,626470506330030860124707995828),(751,132506923163821),(753,139103993077933),(754,1085491219818741936),(757,12013723786),(758,1135037413930541228),(759,1630431714076123171),(761,8892380088356604084399),(769,72846451650959024357851345),(777,132506990485703),(778,7708172398800220013494626989596701),(780,8892357587952935305373),(782,576524531696025650),(792,13724936101522781667380),(793,1139543212647989422),(794,16443408564),(795,16443482301),(797,15200986373594140049488),(802,563003285842821152),(805,931042135330205494972193898544),(811,123154966519841),(817,8855283929978474725434),(819,827020116169976890161529176111),(820,3539072),(822,563013732679901276),(824,508960090113040416),(827,1572993),(828,626470506293101322287468396718),(830,4169401058205087760416),(831,14351864145614343323654),(832,3187019),(833,14315123789751604543522),(834,14698127502),(835,1693417238075727897),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,13577366650333239574576),(840,1026944424327389391),(841,8892357570357997478059),(842,27808651491857247890653210),(843,3547451),(844,1135039063399211201),(845,105557411643414),(847,3350797),(850,124806650757288),(852,96722699510158334359896096),(853,3318039),(855,2892057),(856,3514649),(857,3514653),(858,93469629595694),(859,14647165183078376472610),(860,1080987069696835665),(861,1080943082251624495),(862,13097638680886774136866),(863,3187015),(864,11745312907),(865,10884029392041627942946),(866,3186987),(867,14647165200672710262850),(869,163425616307353245215308726278),(870,113813011087535),(872,80273610948632),(873,4722830383870988599310),(875,3547439),(876,1139544861915488429),(877,1053958323832209555),(878,1085497265521819817),(880,106115288662184),(883,3547447),(884,62129319903288),(885,576493741612089370),(888,3416379),(889,1711436585595797564),(890,1139543212648308937),(891,4612194960923368357905),(892,8892380079009949917352),(893,80273610948709),(895,132504104640657),(896,3088705),(897,8265123200115564822560),(899,3547457),(900,3318099),(901,1932094823784333338),(902,14942313105852063088706),(903,80273610948710),(904,80273610948722),(905,1080944184179867760),(906,15052993570294320398402),(907,702641815480746012),(908,4192714342500967080268905242941738442690011170),(909,3416435),(910,1053922586415644778),(911,13355924648406880313355),(913,123709555286161),(914,103366643843242),(915,3481935),(916,3514703),(917,1135020363647705166),(919,130307833077937),(920,132505111232621),(921,3416411),(923,3514715),(924,61149254731977780111262996990020878416),(925,11806479192865622130736),(927,122408351372412926619615298),(928,3514721),(929,563003285842886688),(930,747788327911460538984306098190),(931,38689832567234538311639057),(933,1053947873639292992),(934,2941243),(935,3449191),(936,12953493680),(937,8633945524590796488878),(938,15827788350986566361114),(939,105563250835520),(940,287236849716500806075570118703),(941,132502963167313),(945,9335137994166656147656),(946,103916332499115),(948,576514084792041504),(949,113254932537383),(950,12175256457150223441930),(951,3481963),(952,4722875425365692776465),(953,1261703),(954,4722848401019082522671),(955,309519165923712734181814820878),(960,9298240005718076661856),(961,4280081524847911829536),(962,1026919683100868776),(963,8855419053355559501905),(964,109412398870107956041179215),(965,9334921798841533825192),(966,96718788228419618752167965),(968,68727195009084),(969,576493741612023834),(970,96768432914478),(971,18611321801994104493192790222855045154),(972,576496490458251296),(973,138554571948088),(974,576529479565672540),(975,3440768),(976,3473536),(977,3506304),(978,106394327491054646451732512),(981,4722848418613416312911),(982,76473450434699700440080590),(998,1080970026058891408),(1015,1085492869623144652),(1016,9335151511563211866289),(1031,13208386729564038815782),(1032,13892763793),(1034,8412728729038447321295),(1036,145657469730894100294003807565203273498630),(1038,12765664862996902658067),(1040,309520375071023889232731373602),(1042,82469412519982),(1044,2973999),(1046,259998541189180248672323338274),(1047,125903880405126),(1049,1139539913442296025),(1051,132506453811420),(1053,4722659247634904252433),(1055,563012083009585200),(1057,1058466323049865370),(1059,53329938096157),(1062,2353044271366085089298874074783786),(1063,1139543212648112304),(1064,1062978719843836079),(1065,35737752051741),(1066,123158188392481),(1067,1139536065151492300),(1068,114852675792881974466011165),(1069,11438062285275519262770),(1071,131957099864170),(1139,131956026122330),(1147,13872933391926534291511),(1158,8855446057364291846193),(1159,1080969473349263407),(1160,72543149938068035941924952),(1161,125359158403281),(1162,1139531664621772981),(1163,113262583201849),(1164,123159127793742),(1165,70730425426523139606970415),(1166,1103488024195727474),(1167,15033221209),(1168,837755299443515453),(1169,131956428636249),(1170,309519165997612314212440637474),(1171,3449209),(1172,4280153591239049674800),(1173,1008905284121591937),(1174,128657893892202),(1175,7674746360701251584139),(1176,34155954870285056608567321),(1177,1693417239149863000),(1178,8634085135078860529707),(1179,13909362977973501091862),(1180,70376529526840),(1181,8855364967279077589024),(1182,576514084523606048),(1183,3383611),(1184,3481959),(1185,4722884455657577693222),(1186,70375724220472),(1187,63779258556504),(1188,68915893008025861544566938),(1189,8633918497494601515146),(1190,1026940026280878283),(1191,76171219020309195453202601),(1192,4722875446807444709393),(1193,62129319837744),(1194,11142297321521979711530),(1195,2515288693821595256373964144181282),(1196,1085492868750647503),(1197,871585958027251672001020698656),(1198,8855419025868775497821),(1199,8855301932278463569979),(1200,10134642830),(1201,1204366),(1202,11142315338119512449038),(1203,1396151622304153638),(1204,123152953475104),(1206,1711436585125765173),(1207,123159933100122),(1208,120409074057391),(1209,1139536063003844765),(1210,292766414593564689),(1211,8154325639884241059904),(1212,1139543212648366288),(1213,7490080713748104462364),(1214,9335043399328464060556),(1215,16107184230),(1216,1139543212648317130),(1217,132504104665263),(1218,132506252411087),(1219,13892968602),(1220,797207507151290400),(1221,1139536065151607001),(1222,132506252411081),(1223,3449143),(1224,981864992377716826),(1225,1134987379708313724),(1226,864771402066083904),(1227,1008886590141939808),(1228,837749804301860922),(1229,837755852756664378),(1230,9298010295745849467036),(1232,594245071879327059109264850984),(1233,16107184242),(1234,1139536065151566031),(1235,1139544860908855483),(1236,1139536065151606984),(1237,2028404386284037923462673126735878),(1239,12952510521),(1241,1139536065151590554),(1242,3481903),(1243,8892375592454631850127),(1244,29922832695026112912244742),(1245,8634058125023820988551),(1246,113813010702478),(1247,131948911910951),(1248,11437499275394888933414),(1249,32070221794348320157681831456136151054),(1250,9298240006267967611082),(1251,1080959577744744497),(1252,129207784136843),(1253,3383607),(1254,79167991635984),(1255,16980418780),(1256,1058466323519676623),(1257,80273610948662),(1258,4722830383871055749134),(1259,106114617548957),(1260,139101174358189),(1261,1139536064883155144),(1262,3416445),(1263,123158187999289),(1264,113811198787734),(1265,14698537099),(1266,13893066891),(1267,113811266068650),(1268,14315123807345938333762),(1269,16980418748),(1270,1135006073687965820),(1271,106115422896301),(1272,1139516821147631770),(1273,864771402401169472),(1274,1396146123604959254),(1275,102814740168794),(1276,1058448728581857446),(1277,96217603424395),(1278,120409074057386),(1279,1008911882129981473),(1280,18136064262251954405949466),(1281,18136064257745605194104854),(1282,1053900590612340775),(1283,1794195),(1284,1693415588204314678),(1285,117269494144196338226946082),(1286,9335137992517120303182),(1287,91282533294870901417173006),(1288,15033442358),(1290,139104395731117),(1291,827016490425324027076103684110),(1293,1135009371148263485),(1294,837755300248821821),(1295,11142315338119512449051),(1296,9298212941231439749181),(1297,1612350795918393382),(1298,1026944424931295389),(1299,927821796849270862),(1300,15033442406),(1301,132506990280872),(1302,16107962497),(1303,132505715417264),(1304,3481969),(1305,1135030266030686301),(1306,13429788193594314203180),(1307,1135039063399211180),(1308,1080987070167130256),(1309,16443211961),(1310,13208332681418425950255),(1311,11437814574651831443511),(1312,842269349062525062),(1313,3416427),(1314,94905289007684416478355482),(1315,96718788228417968880746513),(1316,1032508187134746197703323435050),(1317,3449203),(1318,12013748371),(1319,70730204160225930346872970),(1320,792352656434416219274722344992),(1321,44131105699797613446176793),(1322,114363101986951),(1323,8634062628074497925258),(1324,42041703709571509027373612883984629932),(1325,35737819283488),(1326,1053947873034969143),(1327,14020088508102268911676),(1328,12953551028),(1329,1058469622188753101),(1330,119852807610407),(1331,1085496718383653069),(1332,123151745228855),(1333,125904550895649),(1334,113813010628743),(1335,307042983687456028022492430370),(1336,129207314800775),(1337,2891904),(1338,9298010295746184970396),(1339,13577312601639481630737),(1340,113256207949902),(1341,124528251687747438365638681),(1342,1433735),(1343,227),(1344,1062963873080819824),(1345,9298244509314483323048),(1346,284758853980834193189330411567),(1347,129205234262155),(1349,1139543212648104124),(1350,4612203982416274448413),(1351,129207784259693),(1352,1163287),(1353,576514084792107040),(1354,68727194976312),(1355,7084252354570109820987),(1356,16926990841658739207225358),(1357,1026942225639629000),(1358,5387097863744825860129),(1359,132505044336841),(1360,12953518141),(1362,120410617782426),(1363,1085492869623087313),(1365,96722920871052581171224608),(1366,1261715),(1367,576491542320398358),(1368,3408000),(1369,11142315338119445266446),(1370,15033172025),(1371,1873523286328262670),(1372,14020088509200706527261),(1373,1666400589322010674),(1374,1008926723457204320),(1375,8633913992245169733770),(1376,11208343687),(1377,6899847980176555196550),(1378,32340979549718945017839630),(1379,123709555384477),(1381,132506990543048),(1383,14020592919508079771708),(1384,120960977617083),(1385,120410080493710),(1386,1058466322848465038),(1387,13892763783),(1388,1008889339457912928),(1389,123153691877472),(1390,1139544862318485724),(1391,16443449524),(1392,139104060407925),(1393,562985691509047338),(1394,10335953035),(1395,1139543212648317098),(1396,125359426838732),(1397,13651108582383788974135),(1398,14698029195),(1400,96216797241383),(1401,1058448728581857422),(1402,122105197422654854925770786),(1403,9335079442422691348680),(1404,563012083009781840),(1405,120410080764051),(1406,1414190210337841178),(1407,576524531696156754),(1408,139100838338653),(1410,9335038903428438352014),(1413,109411771653779054783848495),(1414,139104060407989),(1415,106114617548942),(1416,139104395993293),(1417,8633913992245169840270),(1418,125359426765004),(1419,1139540463399436500),(1420,11585073225236054728730),(1421,981847947866824794),(1422,121510733373590),(1423,15101264077),(1424,1026944424931451080),(1425,12765583798203610259485),(1426,576519582752784426),(1427,15101296841),(1428,9335137998015148269772),(1429,1053944575104409658),(1430,1058466322915647686),(1431,1139544861244612796),(1432,1085495067505336465),(1433,123709823754385),(1434,436884901674221593),(1435,100953939941839588544659470),(1436,4612194984014454849553),(1437,11806479192865622065184),(1438,247605539200129040543652315146),(1439,11806479192865420607517),(1440,120409141239986),(1442,1085497268139204777),(1443,13356005721448725102666),(1444,76170739364449026380628113),(1445,123314603015258981840576578),(1446,9298244509318241820880),(1447,114363102011446),(1448,1139539913509298381),(1449,13208332681419164295238),(1450,106115489013809),(1451,139104060408009),(1452,13577312604388730871887),(1453,132505983983792),(1454,1657386792527913008),(1455,98967590600758),(1456,139101174431901),(1457,53332220182560),(1458,563003285641101341),(1459,1139540463198052540),(1460,8634058125577939419334),(1461,96218677100678),(1462,139102986346675),(1463,113809789468811),(1464,53332488618016),(1465,28455182449),(1466,76473450479738995382894798),(1467,8265123242997524987979),(1468,563012083009732650),(1469,63145347830456800377835441619514777626),(1470,114363102478471),(1471,132504104698001),(1472,9298244509318241714380),(1473,1026926830530494635),(1474,132505111371945),(1475,940940819941187561208723243088),(1476,576490992228941846),(1477,576487143736950822),(1478,106393072833234457305251872),(1479,2515308503280075497729613917339700),(1480,1612350795918622790),(1481,436884901942657053),(1482,1062978719307120844),(1483,12550643854),(1484,8707921672962785788108),(1485,120411087610010),(1486,508942495712141344),(1487,106114683740217),(1488,508942496047685664),(1489,4722884429816101527578),(1490,15101239504),(1491,105565598990393),(1492,9335151509363786260680),(1493,1228939),(1494,96718234826095207838384153),(1495,114363102445743),(1496,9335151511563212128460),(1497,123617277192009961460531234),(1499,4237311748180376987190259328016845738881646626),(1500,76473450448213248101212364),(1501,990908476791406732),(1503,1053937981860438159),(1504,9298167939323382202428),(1505,34155954829744962843967513),(1506,102814740168758),(1507,130306826453197),(1508,981886983818403975),(1509,1139540462862344379),(1510,120960976576539),(1511,12322861933837510909966),(1512,12953452605),(1513,12952510513),(1514,111838108835827811588194388),(1515,792729753094414482),(1517,8264843959346414444571),(1518,1187975),(1519,139101174366365),(1520,8670987648019868237962),(1521,1026944424864284817),(1522,139103322177693),(1523,8855306451275415355536),(1524,132504104689837),(1525,111225787599529900205940815),(1527,27808651491857247890653213),(1528,1139543212648267957),(1529,71032804635591001771557038),(1530,139104395690157),(1531,1085473625619234989),(1532,132504104665233),(1533,123709823770769),(1534,13892796561),(1535,13892722715),(1536,8670987639222433071242),(1537,1053947873706115122),(1538,13651153627726985224245),(1539,106115221594269),(1540,932341891634348177),(1541,869298643206905910),(1542,1612345298024587305),(1544,837755300987322429),(1545,13624287371),(1546,13893157003),(1547,103366643761299),(1548,1139543210836074669),(1549,950362888018804883),(1550,9335079442422691332250),(1551,139104597409853),(1552,1139536065151565969),(1553,12617998490),(1554,76473450479738993235148974),(1555,1950085030084952078),(1557,98416425255046),(1558,8633913992244431536262),(1559,792349332072929274772731658272),(1560,102816082509963),(1561,788210208669253766),(1562,96768768655499),(1563,1163399),(1564,128104917229738),(1565,869297543829471378),(1566,1139534414541709485),(1567,1139516821147631786),(1570,5387070839942736633895),(1571,2089335797133173826439968242941962),(1572,8855274904080005603375),(1573,130307833176253),(1574,1085491220087177392),(1575,11437499272096421175334),(1576,12987016787981905813536),(1577,76171182131347188388020378),(1578,1080926589241925649),(1579,96718677547955175890878481),(1580,123151745146919),(1581,3506368),(1582,8412728729037709107342),(1584,13892796551),(1585,7651205209),(1586,10537255051),(1587,13651113095330943262770),(1589,111225898279992691517685777),(1590,76170370280882236046180384),(1591,8265006121920630620221),(1592,12550643862),(1593,1085496717980573866),(1594,13577366650333239771216),(1595,827011653689239581708784320526),(1596,120409141239978),(1597,106390194929469433955590176),(1598,797233348962942992),(1599,98967590600818),(1600,139104396017889),(1601,837768498281513018),(1602,11745280135),(1603,5756032738067560767504),(1604,123157785616442),(1605,846779546095444138),(1606,14832787611),(1607,139104060145844),(1608,864790096045736000),(1609,864787345521631296),(1610,9298244509318241452204),(1611,864793943195304000),(1612,102816753819818),(1613,101716571013289),(1614,139100771688618),(1615,76473450479740094089068732),(1616,139104395583661),(1617,1008911880117420065),(1618,1134992874514653275),(1619,1008891537675518010),(1620,85768417255452),(1621,1134992875655274557),(1622,8892375604000980631728),(1623,8264979100320718872634),(1624,1139543212648366256),(1625,101716638163114),(1626,282281160255261575416230772770),(1627,12322906976431257542726),(1628,1139531664957317277),(1629,1013426478417846350),(1630,1286291),(1631,1013422628717961364),(1632,1532051),(1633,96217066496016),(1634,11745312903),(1635,139102986444957),(1636,1135026963334570077),(1637,8707921672962785812686),(1638,138548129734672),(1639,106115221545105),(1641,6936818046562083356826),(1642,128650578780214),(1643,648548035370131481),(1644,9335151511563211866284),(1645,9335133471323024957615),(1646,12550520971),(1647,576522881690370096),(1648,15101198425),(1650,106115422920874),(1651,1058470170803527855),(1652,8670811983991209574535),(1653,13577380161132188737607),(1654,8892389114797715054767),(1655,128657558978707),(1656,1135030815786868892),(1657,869298093920968847),(1658,9334921798841198133391),(1659,1139542662825058485),(1661,623994626140594960057253593254),(1662,15100223569),(1663,1026944424327389329),(1664,96768768532615),(1665,8634058125027579388042),(1666,8633913992795529773222),(1667,1053944579802652841),(1668,8855450582408893153424),(1669,1139516821147680944),(1670,8892357587952868196564),(1671,1139544862318485692),(1672,12765628834750780792858),(1673,13355929156955920621615),(1674,1058466322915647630),(1675,1013423729169260689),(1676,16913268865),(1677,563013732679901244),(1678,1080981022584717456),(1682,13892968595),(1683,1085473625149415478),(1684,1080977166776803382),(1685,869293696008462390),(1686,1026944424796725402),(1687,1026944424864325839),(1688,564568667813847565138505597096),(1689,1026944424931451097),(1690,4722875425365424463904),(1691,113813212414094),(1692,1080962878159519873),(1693,1103488024195801264),(1694,128657693171867),(1695,2744448),(1696,1085495066498506861),(1697,851277098341736590),(1698,106115489988781),(1699,132506252083345),(1700,623984045235574551670631890976),(1701,981899631557959818),(1702,16175112368),(1703,7084252339176946802713),(1704,869297543829495962),(1705,138546787524713),(1706,11745337483),(1707,247606446115881703097323814922),(1708,114852565058373786857340957),(1709,8707921672960638042284),(1710,9298140911124588765262),(1711,11745280145),(1712,1058466322848489614),(1713,7651336297),(1714,594277717488728187212018090124),(1715,8412584591307564245134),(1716,12987070831177367224352),(1717,13355924648408021327914),(1718,1058449279075877039),(1719,8892141388229699272872),(1720,846779544618819726),(1721,8633923006042299809964),(1722,1026944424931434653),(1723,1135006073687965825),(1724,1135006073687965813),(1725,927820695726858321),(1730,11437733490063571353655),(1731,76473450448211049077776560),(1732,13577871088677286715496),(1733,11437499272096421175318),(1734,96768768655403),(1735,96768767647783),(1737,1053944571010342955),(1738,12987016787981637378080),(1739,67707889381477186628796509),(1740,1008905284121591904),(1741,1008892088102420513),(1742,85771571437601),(1743,66498447197157976588845200),(1744,16912490610),(1745,98967590600806),(1746,128649974456375),(1747,7650877495),(1748,111225787599529899735916561),(1749,8264974609920868843616),(1751,139103322112157),(1752,11142887295272188502030),(1753,109412398870107956040917039),(1754,106115489980561),(1755,139101174341777),(1756,123154967044112),(1757,9335137998015013806255),(1758,12617998493),(1759,123315045737123898500644930),(1760,7464236253308889878523228207841314),(1761,102816082534545),(1763,1012672735236759130026342277154),(1764,113812004118673),(1765,11745312913),(1766,1914089222441812010),(1767,986393881913376832),(1768,1058466873409659027),(1769,10537279627),(1770,1058466322915647623),(1771,117581687070618017579352148),(1772,12953542813),(1773,132506520920271),(1774,986402130733948992),(1775,576524529883865113),(1776,125359426347153),(1777,1026944424595398801),(1778,1053962173465092266),(1779,96217401974833),(1780,108202698242201285848326219),(1781,106115490078890),(1782,576496490458308640),(1783,1139543212648267893),(1784,9335079445721897205905),(1787,11843327642267988451354),(1788,9335137971074227364009),(1789,76473450290565817780527273),(1790,1693417239149862968),(1791,72846193360505497414140073),(1793,1396146124410445865),(1794,11806208971389616259089),(1795,38689426612761928111874065),(1796,72846193360509895997751472),(1798,11142702716406875865102),(1799,1139543212648169648),(1800,132506252443793),(1801,11585037196439035723823),(1802,563003285104230429),(1803,113811198918790),(1804,8892393607402762928297),(1805,972892978300444807),(1806,1139536065151598811),(1807,13651725653608265285682),(1808,532537),(1810,1058470170803470504),(1811,96719378807960052785602592),(1812,7600923328665922953231),(1813,9298140877039728304144),(1814,118761349890183),(1815,123314123386407213708361757),(1816,206716776783960),(1817,102814740168732),(1818,15369371760),(1819,1103507265045233832),(1820,14832787606),(1821,8892389114799862808783),(1822,477901681319213690031403311247),(1823,810742502201499705),(1824,810742502202245148),(1825,1080962878159519856),(1826,152463948567078497995445275019153089290274),(1827,9298244509318241558704),(1828,9298212975316300472413),(1829,122407096840672632358789126),(1830,8043645193034236928064),(1831,1026919682966642856),(1832,11806479192865622122528),(1833,108203104088588605979025455),(1834,60154584807748857885839356254906302490),(1835,113647882318670430227349560),(1836,9335151511563211907253),(1837,8264848490437457002592),(1838,1080963428250927248),(1839,129207985717422),(1840,106115422855313),(1841,981883686357368922),(1842,7584161816),(1843,138553095888986),(1844,138548129832976),(1845,76473413581746696701247661),(1846,6641602578040792817697),(1847,138546787393625),(1848,102261091672122),(1849,927820695726727249),(1850,138550948405306),(1851,747788327321254800621033611302),(1852,131951865372700),(1853,9298140877039728304161),(1854,8265123232005697019962),(1855,131953878638650),(1857,113812339810368),(1858,8670987639219748421766),(1859,13892821131),(1860,837748702038147105),(1861,111230030823565154772009007),(1862,765690008891220007),(1863,927837190817448070),(1864,8892357587952935330001),(1865,123155772022812),(1866,8855365002463449587776),(1867,1139534413736345757),(1868,1228815),(1870,37783101309046414865981457),(1871,981870487519322139),(1872,8855274878243026100282),(1873,104576031414278396255363101),(1874,67797767510161627584789409332214644768),(1875,12322906976431257542670),(1876,7084198295981418356761),(1877,995415378242396303),(1878,9335065932722649694272),(1879,105559626555456),(1880,16980074653),(1881,1139534415615557660),(1882,1080966725309087856),(1883,7650943033),(1884,842257802512646278),(1885,9335137998015013798062),(1886,139101174399149),(1887,109412029908202684592807978),(1888,7342742365850772844723108072390698),(1889,16980123821),(1890,4722848401019082498074),(1891,139101174399133),(1892,981890277923299383),(1893,120410416005259),(1894,932341339932147846),(1895,70730204092622452745166912),(1897,91277847448039477437923375),(1899,15772237994),(1900,1026944424058880157),(1902,15368396855),(1903,11437445232199360462895),(1909,702640711069343769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d40118c631279 0xdb40e18b3080c3 0x71463f40bd84e2 0x9c45bf8751017a) (w 0x10c421e8e73120e 0x387205ec41100c2 0x34b2096c8f30a42 0x8cc2d581c5820a)) (q (w 0x377c317862d0b7a 0x15842af8431096e 0x368448588b5107a 0x1fa443b88f3025a) (w 0x87c02e80bd11c2 0x3a415c4211920e 0x24940c589450366 0x194c317862d1042))) (q (q (w 0x16ac18b88590466 0x2c84291839d1016 0x20f4483821109f2 0x19a4373890b116a) (w 0x4b46d08ab113ba 0x21dc16788f3111e 0x17405e88e10fd2 0x1fba074c85d043e)) (q (w 0x3a441b88f30a3e 0x23cc02e80bd11c2 0x3a60638142817b 0x29fc5f9412d821a) (w 0x2f4462821f11e6 0x19cc3a341b380ba 0x846481888f0486 0x19d444781d10a0d)))) (q (q (q (w 0xbaa123c90311c2 0x26ac40582f10242 0x1b4038806f0d0a 0x8f411b88fd0da6) (w 0x19d455886f1048e 0x23c445a88e112d2 0x223c48181d110ee 0x3684119874680df)) (q (w 0x158c1dc856116b6 0x844483806f08ae 0x6cc4818023111e 0x231402e821f10ba) (w 0x396463f406f817a 0x994135890b123a 0xbbc0538a45060a 0x364077880b0de2))) (q (q (w 0x51c0a286851562 0x23c445a80890ce6 0x241c48181d110ee 0x223c42e81b3004a) (w 0x2f4462805d043e 0x2172012c06f0f8a 0xb6c0ad86771a6a 0x29ca02ec025114a)) (q (w 0x1e5a037c0250cee 0xa7c0fe848f074e 0x8e426b8939128a 0x1bc2aa855907f2) (w 0x56c33b88b5107a 0x130c01288a505b6 0x1c5202ec7e900ba 0x2a4c49e84fb086e))))) (q (q (q (q (w 0x1e8c3a08c7b0976 0x8ec16b84d680df 0x29e21a88a480e3 0x238405ecc4d0ac1) (w 0x94053412180ba 0x119409040a78fd2 0x135c3e289070466 0x8c0538a471a6a)) (q (w 0x21743348707114a 0x17447080250cee 0x6fc60c8bf4804b 0x8e4359812a80bb) (w 0x14543d18b651c2a 0x374c5438a1c814f 0xb1c26b4121860a 0x340443b82330257))) (q (q (w 0x51c06181210e22 0x21c6e58677114a 0x8c18280251b6a 0x19ec09588768243) (w 0x8c3e28907049e 0x6ce07187108257 0x34940dfcd7b0645 0x171411980250366)) (q (w 0x6fa0d9c9070ce6 0x19cc0d981470132 0x28ec119865d0b8a 0x4ac452836906d6) (w 0x4844838305004a 0x29fc4e441218fd2 0x4840d9c6c10257 0xd4438c4121804a)))) (q (q (q (w 0x255a0dfc8f1107a 0x17f430082d907f6 0xc2418381bf06c2 0x21420dfc8f1107a) (w 0x6fc4478d6d1b12 0xc142d480250b2a 0x30ac08583fc837f 0x33a2108c0250e22)) (q (w 0x94108821f8126 0x79647981e48423 0xd7c4524237804a 0x9410f81e4847b) (w 0x4ae108812b0422 0x2b0a0f2c10f046d 0x8460f287110186 0x3a9c2188d7b1501))) (q (q (w 0x1e8c26787290b8a 0x368210fc8c51206 0x372c10f867719ea 0xd6446981c70186) (w 0x1b40f287110256 0x25841088025044e 0x2582108c1e50e22 0x79438880250132)) (q (w 0x9843f841e58422 0xcbc4ec836b123a 0x9433b8da10423 0x8461088024843f) (w 0x941638de709ad 0xcac68188c4846f 0x51410880ef0226 0x21dc10f8237114a)))))) (q (q (q (q (q (w 0x240c0128b970fd2 0x794013802f000e 0x2afa095c0230256 0x94003802d004e) (w 0x43402b8710805b 0xd0a0f2c0251b96 0x31f2108c7110186 0x79411682330b42)) (q (w 0x946bd844100fe 0x242c095888f0046 0x369c15c407f918a 0x87e0c4887703cb) (w 0x943478233186a 0x8de4818b731462 0x8dc03f833111a5 0x240c33486e701b2))) (q (q (w 0x4ac485802d118a 0x5140368ea680ff 0x2dcc39388d30662 0x6240f242479216) (w 0x30c108824683cb 0x2314016807f0e22 0x32d2016c9030256 0x8cc2fe8b5d0b3e)) (q (w 0x2d1c0e381cd045a 0x20f421583c50b66 0x2dcc3b78a3111e2 0x10943c785c712da) (w 0x9203fc0251216 0x7d465a42118132 0x8b40e381f10b62 0x8dc119859f0b2a)))) (q (q (q (w 0x1fc218868f18ea 0x171c4b6802d0422 0x94478883d1206 0x2dcc3b78a3101b2) (w 0x1b9c212878f1216 0xb6095888f0cd2 0x8cc03fc21f045d 0x7d601280d90bfe)) (q (w 0x9403fc0d900fd 0x23842868768843f 0x180449284810d22 0x22d441e843103ea) (w 0x84433486e711e6 0xf9c4b0871083eb 0xa440fa80970856 0x8cc2d088a51ace))) (q (q (w 0x8c4798211043e 0x1b9c4858b731462 0xb4095888f0cd2 0x12f46ef402d804a) (w 0x167449288210fd2 0x31ac14885ff0b3e 0x20f463e8d670882 0x242c01288f3116a)) (q (w 0x8ba04bc8a510ee 0x168443b809703ca 0x2dcc51880d90046 0x223c33486e71216) (w 0x1fa04bc0250256 0x19a437380970466 0x38423a407f804a 0x9401688c500fe))))) (q (q (q (q (w 0x8cc130823c805b 0x25e21e8e1480ff 0x13020f2cd8715b9 0x1d441a5817b0412) (w 0x920fac02506d6 0x213c64f407f80fe 0x8de130836a843f 0x2fc450a8dfb18fd)) (q (w 0x23cc427802513b6 0x91e6b18600847b 0xb062f888f300cd 0x357a0eec1dd1939) (w 0x1f141608a1d0256 0x9409084d7049e 0x486182867b0be2 0x229463e826118a9))) (q (q (w 0x16c52742c1804a 0x149c44742cb885e 0xb24011802514a2 0xb665d98dec85af) (w 0x241a12dc25b10ed 0x191c33e85930c1e 0x1e7c493802318c6 0x8cc03084310cea)) (q (w 0x23f212dceb704b6 0x10b40c483891446 0x23143e2808b1812 0x10c4012843d0892) (w 0x2dfc1098c7e85bf 0x241c3068e730ea2 0xb0445288c5087a 0x84e030843104b6)))) (q (q (q (w 0x183c10980870371 0x2314739843d120e 0x96c1608431004a 0xb7c48341b980c2) (w 0x8bc216856f0c1e 0x1e7c3a780250116 0x96c16084310cea 0x183a109c1b900c2)) (q (w 0x1f142248907091a 0x96c16081b90426 0x18601280610862 0x26da0dcc21f1c1d) (w 0x2bcc67380290786 0x2d6c30c402993f2 0x26a45128caa8427 0x87e03088e111e6))) (q (q (w 0x8c1a786770935 0x242c19d853884b7 0x94c4838c7f107e 0x96c452826104b2) (w 0x240c01282330e5e 0x1ba448342c18862 0x31fc2af8df9096e 0x23cc4ec89a9065e)) (q (w 0xaf43a8836b11fa 0x9403088e106da 0x1e6c2c98e4685bf 0xaf41b584b7128a) (w 0x7d2191cda106da 0x297c483860b0be6 0x157c27c8a251896 0x3684212878f0646))))))) (q (q (q (q (q (q (w 0xdac18282df1216 0x184470802511e6 0x37b2160c2c11206 0x2384011855f043e) (w 0xb7e33b88a500c2 0xc8e2188d6318e9 0x244c1918837120d 0x18447088f305be)) (q (w 0x19dc21287671206 0x4c447042df8582 0x358c20f413180c2 0x4c448384b70cee) (w 0xb7c48589a90abe 0xb0403088e111e6 0x195403f87308263 0x13e44d4821f1216))) (q (q (w 0x184470802311e6 0x1fa203fc34f0cee 0x1fc2ae84b714f6 0x19dc21286fd0f1e) (w 0x23840988023069e 0x1794470407f80c2 0x1fc452826100c2 0x17b210fc131004a)) (q (w 0x82c10f855d1352 0x984307860d1872 0x94479807f114a 0x1fe098806111c2) (w 0x4c4030856311c1 0x35ec108842a843f 0xc144528db50ace 0x1d9c3c78a5f0a8e)))) (q (q (q (w 0x242c6d0880b084a 0x13e44d48a251536 0x184470802511e6 0x1fc48381311206) (w 0x1844708561043e 0x370c447407f8262 0x242c59f85271016 0x1fa416382390242)) (q (w 0x1844708023004a 0x126a090c4250dfa 0x8c09087c5049e 0x323460d847e8243) (w 0xed468684b50a42 0x28743078a2f0256 0x135c11c8233060a 0x2a9c01187e9058e))) (q (q (w 0x1fc1be8121120e 0x36bc479806111c2 0xdf40908907154e 0x23cc03088e100fe) (w 0x4c637c8a828257 0x2e042d18a5b0466 0x4844838aa70256 0x2384011802511e6)) (q (w 0x1fc1be837b00c2 0x2e046ff81308243 0xdf41bd8aa704c2 0xb3c67086e88257) (w 0x241c47e806111c2 0x22943f480250256 0x184470807f0242 0x358c57c413191e6))))) (q (q (q (q (w 0x4ac48381310862 0x238401288f31216 0x229403f890300c2 0x3cc241412b8242) (w 0x234c31d8d110f56 0x202c5ab84f90a42 0x8cc2e285c917be 0x23146b182470bf6)) (q (w 0x10c42308451120e 0x240c03088e111e2 0x10943b3807f073a 0x48445287a30e6e) (w 0xdec58a41218256 0x484479806111c2 0x984517412180fe 0x942b18673120e))) (q (q (w 0x4ae03088e10cee 0x4ac098c4611345 0x184470807f0242 0x18409888e080ff) (w 0x27140168b1c8243 0x29fc03088e10a42 0x1d9c39c402d920e 0x23f42ca802d084a)) (q (w 0x241c218837b14fe 0x2c9c090845108c2 0xb603f806111c2 0x8cc130825b1149) (w 0x184470898d145e 0x6fc11c4121804a 0xb3c374412b85ae 0x158c3f484b70263)))) (q (q (q (w 0x23840168121120e 0x7d2016c8fd00c2 0x289430084390466 0x158c2af84311352) (w 0x17c40128a7f11e6 0xb403f806111c2 0x48409588a48243 0x12dc37e87670efe)) (q (w 0x19cc2ca86e9084a 0x1fc53f88fd0046 0xb5c0dc890a8243 0x8e437e8233060a) (w 0x19dc452842514b6 0x241c03f802311e6 0x289441b40238242 0xb44798ced0b56))) (q (q (w 0x98403f806111c2 0x8f4301402d804a 0x23846dd8e0f1962 0x941308a7f00c2) (w 0x4844838023005a 0x30e2011cda700fe 0x8c43b40258c0a 0xb609c81448047)) (q (w 0x187a030c0f90fed 0x19fc363828108e2 0x1764537875d0ebe 0x6c10081ad0bea) (w 0x8945c583a30082 0x250433486d7101e 0xfdc558871b0f42 0x129a00dc569164a)))))) (q (q (q (q (q (w 0x2c5a03fc7d90fc2 0x2e444d48ceb0b8a 0x1d9c4a087eb0042 0x10943d086230c4a) (w 0x1f7c3398595128e 0x2ba41f884c9096e 0x48601184c70fc2 0x16c414c81f91059)) (q (w 0x1e3c3b786410ca2 0x10943d084850efe 0x19ac54a823115fe 0x2b2c3f585c50c46) (w 0x1f843eb87cb089a 0x4ae3f1856907e2 0x15a409581210fcd 0x132425b87e30046))) (q (q (w 0x1f843ec869115d2 0x1a4403f87e5098e 0x1fe26387e10fb2 0x346a090c3170f21) (w 0x156c2b0412b8c46 0x251c31187eb1352 0x1f9c3f084c9096e 0x115209cc7e30046)) (q (w 0x1f842638139154e 0x19ac2498938835b 0x381c3e741bf8fd6 0x7d63e8823304c2) (w 0xd9c3088305159d 0x2fe42c987a703ea 0x1dfc3c782bd0c82 0x12dc0df84251272)))) (q (q (q (w 0x4e455387e300fe 0x1fac33587e1098e 0x188c011407f835a 0x6b43f5807f0273) (w 0x1e9c0fa836c80ff 0x26143ec41ad97f2 0x1fac335807f035a 0x32520d6c2bd0fc6)) (q (w 0x6fe1308e471a8a 0xca43288d4109c9 0x9e44f78d73060a 0x6fc3e78193056a) (w 0x1e3c0d686430b26 0x19a421286e70efe 0x4e43f1866b0fa2 0x18643e441ad8fd6))) (q (q (w 0x13e4329831f03eb 0x1fac335807f0fc2 0x1fc212878f0abe 0x19ac09c81ad0faa) (w 0x181c64541ad8fd6 0x194427c83050aba 0x10942e2878f0f3a 0x29fc01188510c46)) (q (w 0x1fac335807f03ce 0x87e1e28ed68423 0x1d4369841b038e 0x1f6421884650f4e) (w 0x1fc3f08e3b0aba 0x332a11ec7a10e4e 0x8cc3068e9108ae 0x17142dd81c712aa))))) (q (q (q (q (w 0x1e3c11e84f90c9e 0x29fc33484250dae 0x1f443f5866b0fc2 0x1fac09c82110f9e) (w 0x7d20d6c7e3035a 0x1f8427c8653062e 0x10943c7855f00fe 0x1f4c3f5866b00fe)) (q (w 0x6b63f58139035a 0x6b20facd3f196d 0x6b603f87e10946 0x357c6e5810f07c9) (w 0x8f60468cdc8423 0x91e33b849309ad 0x8f412dc3e50285 0x40c09b8246847b))) (q (q (w 0x8443d3824f047a 0x8463ea81ad0fce 0x1f5411ec241048d 0x8443e781ad0fce) (w 0x91e3ea8103026e 0x19dc140c9d50fc5 0x1f9c3ea87cf0482 0x5243e8806d035a)) (q (w 0x91e10883e5048e 0x1b4140c2810fa1 0x1f3c1208677028a 0x6b43f387d50422) (w 0x8a108c247021e 0x4043e4830b1746 0x19dc3e8814501de 0x91e10887d30faa)))) (q (q (q (w 0x2343e789c70501 0x6b4123806d00fa 0x91e12d87d50cee 0x96e0118ba30fa1) (w 0x30843f5830d01de 0x1f5433b807f0fc2 0xa0612382110fa6 0x1f24299830d0fd5)) (q (w 0x1f444ba855f1746 0xa043d3824f0046 0x8443e9824701de 0x19dc0d687e700fe) (w 0x93c3d342118faa 0xa062b48788848f 0x2f4c3398e650c01 0x109401187670f22))) (q (q (w 0x13e44d484310fd6 0x1f84391855f0ac6 0x6b43f3867300fe 0x90c4a942998422) (w 0x1f8c53f84390f9e 0x8c311866d0fca 0x13e40d687eb0fce 0x1e9c2b184310abe)) (q (w 0x296214cc07f0532 0xcbc7618a6119b6 0x1f842af85630532 0xa6610881ad00fe) (w 0x26a43ed8a8d0fd5 0x2b1c3e4855f1642 0x1f4403f87e106fa 0xca160c2990fa6)))))))) (q (q (q (q (q (q (q (w 0x90c17581b71b1a 0x1d443d3830505c2 0xb0467f836b06da 0x19a434b82850fc2) (w 0x180411982110fa2 0x1f4c01184250ece 0x1f8c21885950532 0x158c0d687e70ce6)) (q (w 0x171458541ad80fe 0x2e8c26a861c8533 0xb0631182850f22 0xb5e6278d8f05d5) (w 0xb7e14286e70d2e 0xc8e08080ff02d9 0xc143b782990cb9 0xf3468886950e6a))) (q (q (w 0x32f4368429983a2 0xeb4195cbdd1ba6 0x25f2198c657069e 0x2f3430e433d8a52) (w 0x2e1a1a1c285041e 0x15442a684b9124a 0x1cf43118a950c86 0x19bc212878f0efe)) (q (w 0xaec0c987e286b3 0x1f4c33482850dce 0x1fac0118c3b0cde 0x12c06c87cf067a) (w 0x1b4402981430d82 0x137c5038685020a 0xcc43ea87d10fba 0x2f7450386d0867b)))) (q (q (q (w 0x1f7419e8d9d15da 0x1f3c33a80c4867b 0x29fc4e481b50fca 0x1f443ee8023050a) (w 0x1f4c02b80ef028e 0x1b4403e8145021e 0xc1412d435f97ba 0x8a212dc0f916fe)) (q (w 0x1e8c4888729096e 0x1f6412d87e7087a 0x50c03680890196 0x330407087d3028e) (w 0x19d43e4850106be 0x1f6c3ee83310faa 0x336c3c540cb867a 0xcbc1b5826104b2))) (q (q (w 0x19d43ee41dd83ba 0x5bc06688428453 0x31e476583cb03de 0x3362066c1131682) (w 0x96e6b984ad054e 0x32021afc6750ab1 0xe8e33a88dd11d6 0xee425185210f59)) (q (w 0xe8e1d189008787 0xe8c1e3c66b1209 0xe8c2f8885e8747 0xf2e10a89348747) (w 0x7444438c811cfd 0xcbc6f543d78746 0xf5e0e3867707ae 0xfc60c2817f1aed))))) (q (q (q (q (w 0x253a1fdcce50ced 0x12945f48d7704da 0x71c1eb83fb0cee 0x12941368d7687fb) (w 0xfec1fe836d0ae2 0xfee1eb81c70cee 0x1b721fec66b118d 0x9f40e5441f84da)) (q (w 0xfec73a442b850e 0xe8e1d181d107ae 0xdac64c81bb0f15 0x2fa468c832f06d2) (w 0xe8c1e58a2d0cee 0x19cc43a43a3838e 0xf5e2c18e368797 0x19da1fdc66b10f1))) (q (q (w 0x19dc1b482a314c2 0x10de1b58676886b 0xa3414782f31499 0x13c2146c435054a) (w 0xb8c4a742a58a42 0xdb415482e1086b 0x19ac47f444d8cee 0x1136226843688ab)) (q (w 0x115c1df8b4d0ac1 0x35ac2b4802288e3 0x2c842f6858488eb 0x11d473388371d22) (w 0x1b3c521847107fa 0x8cc136845512aa 0xfc41fd83a31a32 0xf1c33b844d04ce)))) (q (q (q (w 0xf1c4c584a2878f 0x11361e38a0d0afe 0x1134238c9cf1901 0x1d34175444d878e) (w 0x8c23ac285101e 0x28a462c8c89060a 0x164c0e18d0b06ce 0x11de33b826d1422)) (q (w 0x120e6448a850045 0xf1c508892d065e 0x12362e2844d0cee 0x28a42468d730905) (w 0xb3c0bd828d042a 0x182c2e28a110452 0xf1c496867508ee 0x19dc136844d0746))) (q (q (w 0x120e1978d7288ef 0x8c31087591451 0xcec586865f0b8a 0x2844496819b1256) (w 0x11dc2268677078e 0xed42e1419b8cea 0x24aa1bec5a706fa 0x123633b833f0676)) (q (w 0x123433c819b1911 0x1134146821508ee 0xdf426c419b878e 0xb3c46c891b150a) (w 0x2464508892d0cea 0x113451482e50452 0x29240368ab68453 0x64c2b48d3d085a)))))) (q (q (q (q (q (w 0xe1c5148a9f0726 0x149419089eb12b2 0x66c49683a30452 0x28441428919091a) (w 0xae2114c3c7089a 0x1d4c644437d96aa 0xa3410a80230452 0xf1c33b844d091a)) (q (w 0xe4e50a8d728453 0x64c18284751911 0x70c51485391a16 0x2d1430683bb0b26) (w 0xeee33b826d1422 0xaf46448a851451 0x171462583671ae6 0x5ec508892d0776))) (q (q (w 0x8a4011867704da 0xa341e3844d0336 0x19da0cdc2150746 0x9b421b4229883e) (w 0x15a451443bb8cee 0xbac377876f0b62 0xc141978c89050a 0x16c220fc6771422)) (q (w 0x64c2b482251052 0x8c20f83ba889b 0x24b41d182290b8a 0x11345144229878e) (w 0x8c49683a31422 0x10dc1388db88777 0x322220fc67700ea 0x19743108d73109a)))) (q (q (q (w 0xa3410a8a290ad2 0xe8c1198a11125a 0xeec2e282670046 0x8a4246819b083e) (w 0x24aa226c3c70cee 0x123450a865d1a76 0xeec2e2844d0cee 0xf1c114848d083e)) (q (w 0x45c0a242298336 0xa6607c82988777 0xf1c11485811901 0x19742078634883f) (w 0x19dc1e3822916ce 0xa64731440f883e 0x11c427c85210c6e 0xcec2738c831c82))) (q (q (w 0x103c1978341067e 0x8a40cd8677078e 0x26a45538e188337 0x5fc114852b1896) (w 0x19dc1e3819b04da 0x8a40bf88368533 0x9b421b82990336 0x239a0cdc6770336)) (q (w 0x28b407780f91366 0x41e0838d388453 0x60c69c42998cee 0x34e21e3c18502fe) (w 0x64c4bf440f9d7a 0x1bb44c782bb083f 0x51c07780d905e2 0xa141d1806d028a))))) (q (q (q (q (w 0xa340bd84831cfe 0x19dc1e58023042a 0x107c112444d8336 0xf2c1d186ef136a) (w 0xbc220fc44d0336 0xe8c73c841f0452 0x120c73f8285078e 0x19dc10a828d02f6)) (q (w 0x3a5c0cd83cb0046 0x66c516867702fa 0xa641568e6a851b 0x1fc4516867706d2) (w 0x34e214cc67706d6 0xe8e33b833f0676 0xa360cd828d0532 0x129214cc9630775))) (q (q (w 0xbb20cdc19b051a 0xd9a146c30f04fe 0xb842b8430f8546 0x181c5ca43bb9aee) (w 0x101c3f78b1508ae 0x6140cd84a5106e 0x10da1e3c6770ea2 0x26a220fc6770676)) (q (w 0x66c0c28bf10dea 0x34c458a444d878e 0x604297852b08e3 0xf1c20f8215030a) (w 0x397419d81851be2 0xf1c20f8215089a 0x64c22a43c78cee 0x19dc1e3840e883f)))) (q (q (q (w 0x1a943c5849e881f 0x11360cd82150cee 0x60c133833f0371 0x66c33b840f089a) (w 0x15c46bb440f878e 0xf1e1e382e1081e 0x84c24c80590695 0x117441b87ef1dae)) (q (w 0x1dca02cc0bd08ae 0x330402c817505ea 0x20dc109834b0146 0x5fc0bd817d04f2) (w 0xf1c252826d0336 0x87c20d40598cee 0x2a6437181c70e4e 0xaf41fd8059056a))) (q (q (w 0xff403a843106da 0x351c73480bd08ae 0x12941e3867704da 0x10dc1fd841f0336) (w 0xf1c33b84a504da 0x28e763867680b3 0x280c1fdc2850045 0xc141e5897f0326)) (q (w 0x29841978e7f0452 0x5f40518e790cee 0xff602c83c702fe 0x1bbc15e89b51c19) (w 0x8c1428b191402 0xff406c814700da 0xc141978e7f0452 0x64c0bf867714c2))))))) (q (q (q (q (q (q (w 0x28c73c83cb12fe 0x28e1e3817d00b2 0x9b40dc832f0c65 0xf1c02c80a302fe) (w 0x1660cd82150cee 0x25ba051c18307e1 0x1ccc07784e909c2 0xf5c6ad86cf13e2)) (q (w 0x8cc133826d12aa 0x19840dc8d0f09f2 0x19dc508821513d6 0x2b9c0e38a290bb6) (w 0x34645168981078a 0x3092114c19b00b2 0x85433b8229065e 0x16468c8a2d0336))) (q (q (w 0x8dc516405994fe 0x66e33b80590066 0x94c12c8cdb1a71 0x164019843704c2) (w 0x33dc1b442298cee 0x98412982591a72 0x19dc02c8033086e 0x94c12c8106846f)) (q (w 0x164019843704c2 0xfac76b41078cee 0x6cc14c82270132 0x2cbc32f852f0a66) (w 0x8a40cd8237020e 0x41e02c8033086e 0x41c6c385211459 0xcc04c8eaa8337)))) (q (q (q (w 0x5fc495422980b2 0xcec19f85210336 0x16e20cdc677020e 0x8bc114823794fe) (w 0x66c1b683a3036e 0x16401981070cb2 0x37e4515419b8cee 0x19dc19780590066)) (q (w 0xdb40cd81070cb2 0x37ec516419b8cee 0x66c4e7816b065e 0xcec02c8033067e) (w 0x37ea114c677020e 0x66c4e7816b065e 0xcc083833b067e 0x14f2133c67700b2))) (q (q (w 0x8bc04c80871a3a 0xdb45938561036e 0x273c0b5822904ce 0x164019833f0336) (w 0x66e33b81070676 0x8a613082590745 0x41c02c80330336 0x8a4019419b8cee)) (q (w 0x8a633b810700b2 0xe8a133c67706da 0xcfc02c80331ade 0xe8e33b81070676) (w 0x41c1978d0704cd 0xcc11483a30336 0x391a083c67700b2 0x12920cdc36b0be6))))) (q (q (q (q (w 0x19dc02c80331306 0x35409a4229820e 0x16ac0b683230426 0x28c6568c9b0126) (w 0x299c034822f19f6 0x6dc61a817b037e 0x8a40e1860f08ca 0x19dc02c803304c2)) (q (w 0x28e0838d19094a 0x129413087510775 0x19dc02c8033020e 0x44436040598146) (w 0xe0c1c2853e8147 0x19a206acb4917f6 0x4d6373810780b2 0x2d4c0fa41bf8576))) (q (q (w 0x1b2c364838d0d8e 0x1d3c1e68b2503ae 0x1f520ebc0590f3e 0x1643d141f58662) (w 0x99e02c8cde8453 0x6ac14282bf03ed 0x7de03a87b08357 0xe8e02c80d9155d)) (q (w 0x83c142821d1711 0x1d43b543bb80b2 0x2c0454943c7939a 0xf2e02c84c31bbe) (w 0xd6a1b0c05906c1 0x1642aa435b80b2 0xfc602c864687af 0x190a1fec0590c81)))) (q (q (q (w 0x1642ff440f80b2 0x10de02c85fa883f 0x17f2226c0590ca9 0x164328445580b2) (w 0x11de02c855688eb 0x18021aec05906b9 0x164549448d80b2 0x129602c8aae8937)) (q (w 0x24e2212c0590849 0x1643cf44a780b2 0x12f602c8ab08977 0x185226ac0590f41) (w 0x16416844d980b2 0x13c602c894285a3 0x1baa283c05915fd 0x1645bd450d80b2))) (q (q (w 0x149602c87748a3f 0x122a295c0590f31 0x1645c5448b80b2 0x151e02c8e308a73) (w 0x17522a6c05913a9 0x1643c9455180b2 0x155e02c8b8c8aab 0x395a2acc0590f49)) (q (w 0x1645d1455d80b2 0xa7602c829c8adf 0x256a2b8c05912a1 0x1644a2458580b2) (w 0x167e02c89108b3b 0x1b4a2d1c0591075 0x16438145b980b2 0x7ce02c81f28b87)))))) (q (q (q (q (q (w 0x283a26bc05909ad 0x16410745d580b2 0x176602c878c841f 0x2c922f2c0591c4d) (w 0x16426745f380b2 0x17ee02c8d48899f 0x24ea2fec0590c39 0x1643b845ff80b2)) (q (w 0x8e602c82388c03 0x377a062c0590189 0x164752460380b2 0x28602c80a08c0b) (w 0x262230ac0590d51 0x164038461980b2 0x187602c8ec480e3 0x13da237c05908dd))) (q (q (w 0x1642a944f780b2 0xe7e02c839e8aa7 0x16f2069c05901a5 0x16403745bd80b2) (w 0x189602c89c280df 0x29a268c05909a1 0x16416c40a780b2 0x6e02c801a85b3)) (q (w 0x34fa160c0590581 0x1641a1463380b2 0xd0e4af888c80b3 0x83a31ac15b1d51) (w 0x24a443a4637838e 0x1906684847e8c77 0x1c321c3991a05 0x227c76088968c8f)))) (q (q (q (w 0x19461e68e548c9f 0x10e2329ce4d1a21 0x5bc0b88261187e 0x79c085810f17ae) (w 0x10e42c08cec8cab 0x19541b78a7f10a2 0x66a21cca7d03ce 0x195621c819b84c2)) (q (w 0x342a32cce6f11c5 0x19541b7832f1292 0x141232ac2611a9a 0x25c44c8450596ee) (w 0x110439482791d4e 0x289c3898229094a 0x274c16780130e3a 0x26466080d907ca))) (q (q (w 0x372c0a1806d011a 0x195421c8a7d028a 0x197e212878e8cab 0x19a628587550451) (w 0x5e4197816d0e49 0x38cc07786691326 0x289c21c871d13ee 0x42c53e810f1d9a)) (q (w 0x53411c44398caa 0x330c0a88a5a8cab 0x2f5c6198bc50466 0x38cc21c8c971482) (w 0x10e60878a7d0216 0x19ae6608a7d1d72 0x19aa336c2c70471 0xbba21cc4391862))))) (q (q (q (q (w 0x3e428583170a3e 0x19ae6aa87f68a3f 0x1e3c39b86f10a3e 0x21ec2128229097a) (w 0x1d5c0a3466f8872 0x13643fb46738366 0x1bc45038cbd112e 0x8a425e878f0e6e)) (q (w 0x19cc6498023084a 0x19ce21c887b114e 0x30b40a4866f0ead 0x377404c8647112e) (w 0x2062323c4391142 0x18ac0d380f1032e 0x362c2b782bb05d6 0x8c1428c030ad2))) (q (q (w 0x206c449889b062e 0x13544a088a1113e 0x12ec4c784bd0de2 0x1d5c01e866b10f6) (w 0x51a078c43901b2 0x3fe0a180ff1926 0x33144fd8a571329 0x19ae2b78022834f)) (q (w 0x147c44b81a701de 0x3c407f87f7062e 0x1e3c39b86f10c8e 0x22842128229097a) (w 0x10e443d88a70ce6 0x3fe10883ac81e3 0x3bc11983fb03e5 0xb1c38b8dcb02be)))) (q (q (q (w 0xf6c07f814d1dd6 0x3fe07180e10872 0xf940ab84c50025 0x38407180ff1aaa) (w 0x330c0ab86d081ff 0x57e049808d197a 0x57c6518eeb0421 0x3fe07f8147010e)) (q (w 0x135a09ac1350571 0xa14252415f9c42 0x13542b48dcc834f 0x133c58d85b083e7) (w 0x41a1d6c4d50ede 0x109437e43db8dae 0x222c278888887f7 0x384c14f85fc898b))) (q (q (w 0xa7e083869704fe 0x2182267c595101d 0x17f644588891ca6 0x126a221c4450885) (w 0xa14601464789f2 0x2f744cb466f90c6 0x19d65ee8e5a8ce7 0x227c4508e5310c5)) (q (w 0x220c338887e8cef 0x19c44334679911a 0xa14062467b90ea 0x1a5664684b48d1f) (w 0x262c43584b70c8d 0x262c435884710de 0x53c5b2464790de 0xc7c1b488628d3b))))))))) (q (q (q (q (q (q (q (q (w 0x2a543c882bd060a 0x12dc27c864710f2 0x171423a46478fe6 0x388454a46a5860a) (w 0x2ccc3d746a9896e 0x1d8c43c46b38296 0x12dc5e186a910ea 0x132443884390066)) (q (w 0x21bc57481ad0d66 0x96a359c7f30c8e 0x14f461e832f1622 0x251c2a7887484b7) (w 0x218c12d88790c46 0x2ba426484c70d66 0x10e432384b710de 0x2dfc3d7425b90e2))) (q (q (w 0x1e440a98875060a 0x188c28a8b65128e 0x120a0a9c7f3096e 0x18ea2f0c5e10bd2) (w 0x342c6b982331652 0x171415685e10302 0x2f2c3108adf054e 0x54c43c832f134e)) (q (w 0x1ca0a9c4b710de 0x21e443184b70926 0x54c43181550d52 0x10e4438825b10d6) (w 0x24920a9c7f30c8e 0x11d41fe851705aa 0xc5c3118121152a 0x1fcc25b88651026)))) (q (q (q (w 0x2184212878f0efe 0x96c2ad887884b7 0x131c2a7856110ea 0x21bc3238153035a) (w 0x1db44168de884b7 0x16bc0ea81cd0c4e 0x21c466a81f317aa 0x12ec525874f1026)) (q (w 0xde439684d50ede 0x219443689e90d02 0x19c443a42ad8b52 0x12dc1568b6285ab) (w 0x2cb433d42ad873a 0xecc15688731652 0x12dc5b1843110de 0x2ca433d42ad90d2))) (q (q (w 0xece25b886f13a2 0xecc4398cd50b5d 0xe1c23c8af7078a 0x9bc2e28467055a) (w 0x1404289850f10d2 0x126c3b7887909f2 0x12dc43784d50d3a 0x21ac0a7815310c2)) (q (w 0x54e3e887f304b6 0x218a12dccd70fa1 0x102c5dd426f90a6 0x8dc43942ad870e) (w 0x24c0198243158a 0x10244a6814700da 0x2f8c3d78b27070e 0x1584263854f10ea))))) (q (q (q (q (w 0x38c081886101de 0xece0a9886f03fe 0xacc4318665076d 0x32fc05f82ab180e) (w 0x40c43083b3060a 0x131c1c3840b0812 0x54c2b08b2710de 0x2c9c2b084c7055a)) (q (w 0x124a05fc15310de 0x2a543c882bd1542 0x2fc27c853310f2 0xff205fc153096e) (w 0x53c43542b38aa6 0x21bc29a89a90fe6 0x32f46e989d28767 0x1ba443843b797ba))) (q (q (w 0xaf443a84c307fb 0x1fcc5b0834116fe 0x5640a788630f5e 0x262c391440b82b6) (w 0x14cc3f9814b0f5e 0x1f441d9840b10d6 0x2ccc57443b390de 0x1fcc0a7886b1842)) (q (w 0x102e3e883b310de 0x2d841b589151a55 0xff443a44678682 0x2f9470884b70926) (w 0x119c431815b10d6 0xff620587d10766 0xece5b083b31971 0x1ebc1d9829b10c5)))) (q (q (q (w 0x52c3e8429b87fa 0xff43d7829b0fe6 0xece423886a8537 0x18bc3c789250899) (w 0x142c25384250b3a 0xaf4568830510d2 0x204c1b685ab06d6 0x120414d887910ca)) (q (w 0x12dc70888750922 0x21ac437855f17c6 0xff63f987d1029e 0x8cc69582910b79) (w 0x120443a843107fa 0x21ac5f18e110ac2 0x219440987d1029e 0x1fcc14d887910de))) (q (q (w 0x1fca1fec7f304b6 0x2fc01143b38766 0x102e1d98b1f017f 0x21e4233c7910045) (w 0xc141fe84f90536 0x10c42de449186d6 0x204c29f8481174a 0xff414d887910ca)) (q (w 0x21d4119840b0766 0x1244695829104e2 0x2c8426487228817 0xecc1fe886f0816) (w 0x1fcc13787f304b6 0x1f404189d284b7 0x96c4378de084df 0x21841828dbc8767)))))) (q (q (q (q (q (w 0xa6c43c873b06b6 0x1e3c22643fd84b6 0x21d421284a71042 0x14c424b839d0b4a) (w 0x219440984f9144a 0x96c14d887910de 0x28221cec1a3096e 0xe7441b440b8efe)) (q (w 0xc14605836d057a 0x218c437825b06d6 0xe763e887af02ae 0x21d421284b70815) (w 0x218c1b682bd073a 0xe763e887af02ae 0x111c3b3882108a9 0x251c4a98595084a))) (q (q (w 0x298460581a310e2 0x96c25b88651026 0x21d4119829b10f2 0x55c431839d1a4e) (w 0xe763e883b30f5e 0x218c530830508cd 0x157c3d784f902ae 0xa6c43c886f1bc6)) (q (w 0xe761ce87d104b6 0x21ac0ac83b70f5d 0xe763e8825b073a 0x1ebc1d9c3b704b5) (w 0xede43587d102b2 0x367c29681e908e1 0x301c1558cbf0766 0x5f412d886f0672)))) (q (q (q (w 0xece1db839d0302 0x124c21286fd07f9 0xece11983b310c6 0x218c0ab8de10f5d) (w 0xedc3e8825b10de 0x96e1ce83b30ea2 0x2c521cecd2f0abd 0xe74512853108a2)) (q (w 0xece0f48844873b 0x51c0a280e303fd 0x29fc4e243b780da 0x1ca459b841b078a) (w 0x148c43484310452 0x219c2968aa717ca 0x21bc2af8a2508a2 0x2fe05f83b70ac6))) (q (q (w 0xede01980750a99 0x220a1fec0ef0add 0x2e9c11c81550786 0x23e21e1c87b0fea) (w 0xa1429288a11dbe 0xcc08386e70786 0x60c53f8ca11d76 0xd1419a8305142a)) (q (w 0x323a1e1c02317ea 0x153219ac181066a 0x53444c440b80da 0x7d41d58e930986) (w 0x60c640833f068a 0x7d219fcbf50786 0xf2c3ea43ab82b6 0x179c33085331132))))) (q (q (q (q (w 0x81a1a2c33f068a 0xd14103c2c90c32 0x250426a4345867e 0xd1650a8344888f) (w 0x3e42ec830b1bed 0x233c40388a11116 0x114611c887a889b 0x2fd419a8ba7060a)) (q (w 0xcd650a833f0bce 0x227c238c30b0add 0x1762240ce9f100a 0x41c383833f0592) (w 0x18843374491866a 0x71c1828ae70cba 0x225c07c820f0ade 0xf0c50a85e70922))) (q (q (w 0x8e219ac33514fe 0x81c3fb43c38592 0x28541a2833f066a 0xcd64ef8c2e840f) (w 0x2322030c061112d 0x1c041ae433f97b6 0x8a1a2c2c9081e 0xe340e54207840e)) (q (w 0xc1432a80008923 0x1aac36282fb03b6 0x8d457a8a0b038e 0x222c74c854d0b72) (w 0x313c13c827d01b2 0x23e40c989670572 0x41c3738a5d11d2 0x303421589668003)))) (q (q (q (w 0x394c2bb81930ad2 0xb1411d835a83b7 0xa1c17d81cb060a 0x10ae0e3827904fa) (w 0x16441b8838d03b5 0x1b9c2b481931ad6 0x1dbc25d874f020e 0x183442d41db89aa)) (q (w 0x8cc12085c50862 0x3a6411083ad1d4e 0x135439386d70396 0xad40c88e03099a) (w 0x129406c81070dce 0x3cc40e438d8592 0x46c0918d1081e7 0x189c18c82a10472))) (q (q (w 0x3cc16484bb071a 0x3ce25e8733079a 0x54087810b0e1d 0x22bc0e3842b0606) (w 0x8e208dc27911ca 0xbf426e8305023a 0x19446b580ef0c2e 0x3cc44482790236)) (q (w 0x22bc47284810592 0xd3c00083cd03b6 0x41c3838119099a 0x1dbc2f784bd0e66) (w 0x1244278400189aa 0x15a40c98d6b181a 0xadc0cc82b481e7 0x47674488828237))))))) (q (q (q (q (q (q (w 0x32f46e98bdd1329 0x7d444c86350247 0x311462741998a66 0x25cc4cc81070dce) (w 0x374c5ee8033105e 0xaf465e83411b6a 0x3aec47c42a196c2 0xcc3e6868f0a9a)) (q (w 0xc0e5f08cf6856f 0xadc1308099044e 0xade530823300da 0x30dc0a384a1132d) (w 0x1a407781328633 0x298417182b70556 0x47418c834114fe 0xdac29b853312e6))) (q (q (w 0x2d842948cbd0682 0x1ef208ec29b0542 0x4ce46c87e102b2 0x319402585190059) (w 0xa84099811d0202 0xd042998cbd16c2 0xe8c0a0411d8536 0x5060708ad88267)) (q (w 0xa140998cbd0ce5 0x27fc12d815b058e 0x7d40cc86571d62 0x163208ec533023a) (w 0x353c44c413382b6 0x1c8a099c1f50266 0x3ab40a587b315d2 0x14bc44e87f70faa)))) (q (q (q (w 0x30820ccc11d0266 0x30453581f595d2 0x474099852f0332 0xa8629781f48333) (w 0x3e41428c1f0a19 0x1604401878b1906 0x4740c2817f0b06 0xa840cc8db70536)) (q (w 0xa8446581f48543 0x1f6a0fac52f0a42 0xa863dc87fd0296 0xa1437480e70949) (w 0x95c19987b10557 0x1ef464087c30f7e 0xade0cc829b0296 0xccc16782ab0fe9))) (q (q (w 0xa6c6408809100a 0xadc08e88030332 0x12920fac1ad03ea 0xa6c19d8369057a) (w 0x39c5bf859e8557 0xc742868625060a 0xa14077806d010e 0x1fd44088143028e)) (q (w 0x1fe44008cc101c2 0x7041b640e7829e 0x39b413580a98152 0x3643fa82850556) (w 0x5140a3810f009a 0x2f74073871700fa 0x13e40a78db70536 0x39e0cc811d03ea))))) (q (q (q (q (w 0x2f745768a07132d 0xaae53f8be08383 0x3bc04381ed09ee 0x20440a181471982) (w 0x2f746db8141132e 0x189215bc1c11192 0x235c14d831d0776 0x97c116429b9156)) (q (w 0x15c65380d90536 0x1f40a2814701de 0x13e40738bdd056e 0x32c0cc811d03ea) (w 0x366a073c11d03ea 0x4740fa80e71b3a 0x47619d8d9881cf 0x218c0ccc54d113d))) (q (q (w 0x21242f8890f00da 0x22820fac0831926 0x106c2e285ad0b7e 0x1d9c3948221083e) (w 0x41c21282290dae 0x110442485f1121e 0x154029807d0f66 0x27cc64981f5132a)) (q (w 0xb5443541f580da 0x2a5215bc25b10ce 0x292c25d42d5859e 0xb5e14282d685c7) (w 0xd6a18ec2c906b9 0x142c3c8433387f6 0x434088899886b7 0x286c54b88a686bb)))) (q (q (q (w 0xe8e32f8a5e871b 0x1f821d6c521139d 0x17446fe894705ba 0xb76456882b0ae6) (w 0x9cc1868439110d 0x60c0bf81851922 0x9cc13083b684e7 0x376c11987bd117a)) (q (w 0x23bc5658d4d08ca 0x81425d892705ba 0x368c1188d790f22 0x16041bf802310de) (w 0x6140c1817f13da 0x3b746fe427389f2 0x35e425d89271b46 0x21bc0c1817f030a))) (q (q (w 0xede21c803285bb 0x71c02c8955110e 0xe0c2be85bb1732 0x368c43780230b02) (w 0x1b5c0c2817f0306 0x3cc1db4059820e 0xa141f688871196 0x186c23680bb04fa)) (q (w 0x16447585690a0e 0x12f43a78a4b1486 0x21bc6d18d790976 0x376c11988bd0046) (w 0x9cc16e88ef1a9a 0xe0c0c1817f030a 0xca02cc8ad0ae6 0x1e2c21c8c910002)))))) (q (q (q (q (q (w 0x344407c886f110e 0x5fc0c284bd0e66 0x13e41bf8eb30306 0x1641d688cb139e) (w 0xbd467a400191d6 0x8bc61a889d03e2 0x1ef4119824f0982 0x2da42188cbb091a)) (q (w 0x394c0c483890066 0x15a42ca84cf1722 0x5fc0c2886f1b46 0x19741c283830306) (w 0x12ec3a785810b06 0x376c47784d51462 0xeb44758001117a 0x39c5d0400180b2))) (q (q (w 0x1e2c4288c910066 0x376c5f788ef110e 0x16ec5cc83c5038e 0x15f40c280011c4a) (w 0x3acc1c1818302fe 0x160c32e830506fe 0x232c4e784f90b02 0x60118059075a)) (q (w 0x60c0bf81851cd9 0x160c32e834111b2 0xca02cc0010b02 0x23ac45e8525130e) (w 0x71c47785bb18a2 0x3bc21882eb0afe 0x15bc5b8873d0d2e 0x23642be8425020e)))) (q (q (q (w 0x273c27c83050002 0x1642c085830cba 0x221c011886f050a 0x2e644c38e5e80b3) (w 0x2ee2c083830afa 0x1641a3812f130d 0x160c32e8183030a 0x1ef2079c9cf0b02)) (q (w 0x5146e5806d179e 0x236407988bd079a 0x23ac26a87270002 0x14a409788cb0176) (w 0x60c0c28059068e 0x273c2c085830cba 0x8cc1208e3481e7 0xcc0a2806d12ca))) (q (q (w 0x23ac08386d701e6 0xd1c09785290176 0x61444380591922 0x160c32e818302fe) (w 0x8e202cc9cf0b02 0x200c0aa83051c7e 0x16042c1865d066e 0x1e2c648800111b2)) (q (w 0x60c0c2817f00b2 0x2ee2e381f280b3 0x12ec49386870fc1 0x446c886f1af2) (w 0x6140c1817f00b2 0x1662218b708003 0xb5a079c2330a99 0x21ea097c2bd060a))))) (q (q (q (q (w 0xa0aac38d1436 0x1ebc43487f30a02 0x13c20bfc86b10ea 0x274c387871d0326) (w 0xcc1ed85d48307 0x9ce0008de0830b 0x14e408383c7184d 0xb76000838685af)) (q (w 0x269219bc0011299 0x44ed43478002 0xe0e000869086ff 0x2a9a1c2c00115d1) (w 0x400843878002 0xe360008ba88023 0x20da1d6c0011651 0x42a743bb8002))) (q (q (w 0xf6e0008912878f 0x14d2215c0010a79 0x43c244438002 0x12460008af68903) (w 0x33fa26ec0011839 0x440a45078002 0x145e00089588a1b 0x5aa29ac0011535)) (q (w 0x42ad416b8002 0x77e00081de8a6f 0x2c8229ec0011315 0x46ba454f8002) (w 0x156e00086928aa7 0x28922b9c00110ad 0x4005457d8002 0x15fe0008c208017)))) (q (q (q (w 0x2f8a2c0c0011bc5 0x425145838002 0x163600089728947 0x2e0a2cfc0011629) (w 0x472745a58002 0x113e000844e8b5b 0x3872229c00108a5 0x45dc45bd8002)) (q (w 0x33e00080ce8ba3 0x31722eec0010bb9 0x476c45e18002 0x19e00080668bcf) (w 0x7922f4c00117e5 0x43f741e58002 0x18360008c808bdf 0x84a30bc0011c11))) (q (q (w 0x40dc42138002 0xab600082ac8373 0x7121cec0010739 0x469941c58002) (w 0xdec2be83c68003 0x316429c437b8702 0x8cc130803303a2 0xca1c0c88311ba)) (q (w 0x3bc30e43c798b2 0x2e7c2924619860a 0xf1c0118285189e 0x12ec4c7803311ba) (w 0x220c1b183c790d6 0xb7c01143638702 0x21ac0838a69060a 0xe041e3836306ce)))))))) (q (q (q (q (q (q (w 0x33bc5bb42df9106 0x21c63b899706c7 0x1ca4036808d0126 0xd9e45c88dd0452) (w 0x8b61168b0f03e1 0x2c4c0c48a910571 0xe0643584bb131e 0x2324519864309ed)) (q (w 0x40c0878113194e 0xf1e07782e503ba 0xe0446f809906cd 0x237a1c0c3c705be) (w 0xe044c382df06ce 0x1ca41b18c7686cf 0x7740cd822911be 0x24c043899706ce))) (q (q (w 0x22e446e806d011a 0xe040a28381130e 0xda412c811c811b 0x23208ec4ef06da) (w 0x71c2aa408d956a 0x149c0d58b3a8337 0xc140dc41ab861a 0xb241b0831d0466)) (q (w 0x110c6f7834483bb 0x6e44278593060a 0x2baa12cc5db0c16 0xb8e171837506ee) (w 0x36f43fc43458046 0x135c1998151060a 0x98413188930f6a 0x2144012860f0466)))) (q (q (q (w 0x29fc1a2887d03ce 0x546171887c804b 0xa445486330831 0xdcc1b888510c0e) (w 0x940a8843114fe 0x111c2c840258046 0x94014c84b0326 0x96457837706e2)) (q (w 0x224a0a8c2c70fad 0xaf43eb82c71306 0xddc1b88029004a 0x174c2d74025915e) (w 0x1c9c3b7858b0832 0xdc425d84d50e9e 0x22c4457837706e6 0x5741b041e7804a))) (q (q (w 0x8cc083870702a2 0x22ac22d87b50c16 0x162c2c9860908ae 0x17141b884bb0e9e) (w 0xddc26a876f0b5e 0xdcc45780251162 0x224a0a8c1e71152 0x1714305815104c2)) (q (w 0x1dbc2c585af0b26 0xdc425d84d50e9e 0x94458837706e6 0xdc44578029115e) (w 0x111c5c8402586ee 0x94459837706e2 0x1faa012c865115e 0x20c0a4402985b6))))) (q (q (q (q (w 0x3844c9415181c6 0x2c14217415d81c6 0x11e424841e787c6 0x2db414742db85ba) (w 0x130c167879a85c7 0x2edc159434584b6 0xc4412d8359059a 0x1f9c31187910462)) (q (w 0x1f4c3ed87eb0f96 0x10943bf878f068a 0x130c24d42b3804a 0x71c10f84e0868b) (w 0x8a427b820f0e6e 0x8c19f88c910d6 0x5ee0bd81e0843f 0x1404012835500b1))) (q (q (w 0x166122824b064e 0x9427e84fb171d 0x90411d8a6e83c3 0xa5434643558402) (w 0x129411c8071046a 0x56c1638b3500de 0x2ccc1c24071804a 0xd8e0a685d886b3)) (q (w 0x228c43a8e511119 0x1bf455543679212 0x245c06f4371884a 0xd3c11e43739186) (w 0x1e403b867e86eb 0xb9c3314077804a 0x282c03b8225038e 0x296c13c80b5052a)))) (q (q (q (w 0x26fc00782b9056a 0xdd4476883910ea 0x26d425d898f06e6 0xd3c1b8830509aa) (w 0x9840e285aa801f 0x1e629b855e80ef 0x288a14acb7517e1 0x7ac57342e78712)) (q (w 0xa5614a85dc83d7 0x8e2040c44f0101 0x24021a1c8a30686 0x26c0a2434f8ad2) (w 0x26fc1678c4e86e7 0x41c37387e70066 0x18dc5b5437790ea 0xddc4f0809901de))) (q (q (w 0xdde011800910ea 0xae21b1c2c706c5 0x41c3738875137e 0x349401982cf0703) (w 0xddc06c88750fce 0xda41818a6086ef 0x136418281c71212 0x8c53f856f041e)) (q (w 0x1a5c39b83631146 0x41c11486fd0f1e 0xddc3f3800d084a 0x234465e880901f2) (w 0x2232181c875140e 0x2422181c3031982 0x14bc2b04363861a 0x940e543778b3e)))))) (q (q (q (q (w 0xf1e01286888397 0xda20cc0250d15 0x9428d4037804a 0xde601283788887) (w 0x27a2227c0250e19 0x9438a44ef804a 0x14be012867e8a37 0x311a002c0250009)) (q (w 0x9439f458b804a 0x174e0128dbe8b23 0x38ba2eec0251355 0x942a84609804a) (w 0x18ce0128e4a8aa3 0x370214ec0250539 0x945a54635804a 0x142601285088c6f))) (q (q (w 0x11ba302c0250c09 0x941cf446f804a 0x1be012806e873f 0x29a312c0250c49) (w 0x9400d40a7804a 0x9601281d68037 0x20ca0ebc2790949 0xcbc1c9463b8002)) (q (w 0xb6006802c8727 0x1eba144c2890189 0xe43a886b0006 0x21cc4508e511115) (w 0x10d40cf4643920a 0x278c6e88e84833f 0x10d627689e302e2 0x203a323cabf0065)))) (q (w 0x14342b14447888e 0x161c22a450d8abe 0x194621285390ece 0x181e22b86071995) (w 0x1f9a32ac3d10e3d 0xc1c341852f01b6 0x195e41c88ed111a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123709890978009),(1,106394327572128235501568032),(2,1769933346462318598),(5,810744151738220686),(7,1080977164629041184),(8,98967590600851),(9,657604719695413264),(13,168799163856272483143475468774585410043938),(16,7261360160768999016160686343028808),(17,114),(18,9774940824157369249809953751065154881345405730826),(20,138546787131449),(22,846775696529506443),(25,1425454),(27,61147003104703472173903114312220278856),(29,517521504752677636828984098951),(36,129660024460957366941220875),(44,1382800026556064465334179592058067002629431330),(46,76473450479729097831727248),(48,8043645193032022056987),(51,76473413581746696365514897),(53,515044718053547159299254501514),(55,123314123386406114666217497),(56,16617317566371968456529763497272352790),(57,9335043341597928783904),(59,76171218979795491645505711),(60,139103322210513),(63,15101272088),(64,1058462474557333643),(66,114363102011527),(70,1053965471060451424),(72,114363102257291),(75,4612194978516896579613),(80,279801350429790208583092281358),(81,14698274955),(83,20771215915279690560926875017260802074),(84,7121235938904768626828),(87,6510288950),(88,129206643695786),(93,4612203994514123972650),(94,132506252345520),(95,15100780598),(96,85771571175457),(98,481917599077490714),(99,1058466322848080019),(101,1008892088169013272),(102,66196326422727009030733974),(103,1085495068377948360),(105,37783101264017565820608544),(106,9298172442926432616593),(111,508942495779250208),(115,139103052914721),(116,1058466322848104595),(120,1135012670958207031),(121,797193762584780814),(127,9298023800489699106849),(131,432),(132,986394433817034909),(138,12885426223),(141,767611684168065468537604784168),(142,9335061413728785653856),(144,563013181514407965),(145,105563653546048),(149,563013182924087356),(150,129207314800787),(151,6369444195499552513718124802433079),(152,508963388647727129),(153,123158188490785),(154,30790016876566),(155,102814806712353),(156,1024117),(158,1013427026764472460),(160,123155436879968),(168,10335953031),(169,119307481538614),(170,1135012671697158205),(174,138548599668860),(175,4362469408),(176,80273610948643),(181,810744701695393960),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,99515601338502),(189,129204428857517),(191,871582331471207806791682801696),(193,70727547518295753483665455),(194,1053944579063414798),(195,194621209362531),(204,7083837984920410906638),(205,94012271190042),(207,623994626214408963447481245852),(208,70729023424475179238113414),(211,517946396499173398),(213,435613604393221749886849273765242627014688),(214,1843224),(215,563013732344275036),(217,15772016779),(218,96218677174414),(220,1139543212648005808),(223,30239925518358),(224,123160000340064),(226,15101288605),(229,264949393471234821048244518918),(235,98410049232918),(236,262473513392659557448776220682),(237,284758551601751304742552133679),(238,96723400707168338184691744),(239,7121253956603356496011),(240,2515308503280075556285756197109812),(241,1058452027854921882),(242,76473561187229983072297136),(243,1139539913039536270),(244,1433654),(245,9335137998015013806219),(246,102266259734699),(247,1053937981860438154),(248,1053944578930204810),(249,517973337956999210),(250,864771402401456192),(251,6862837357200896548879),(255,86322065752118),(259,139104395567159),(262,1053965465825337440),(263,517946396431958042),(264,15101067288),(265,1085491220086915229),(269,3288653839),(271,67707889606662662736543803),(276,428),(278,70729281728434558066606218),(280,68727195140188),(283,15839617226),(284,35738154893344),(286,864753255224565792),(291,648580473110798360),(296,2271877479334687806636249575604240),(298,1058442131310518414),(299,79168662855696),(300,626470506329796635000664678432),(301,442401),(307,62129386946608),(308,1630361895557636173),(311,80274080784438),(313,15100780689),(315,1080969475833340048),(320,896306371617738378730550288463),(324,4243233054552072863763),(326,11585073224685896048666),(327,12081062034),(329,14020088509202183315548),(330,9335137998015014060238),(332,981886983818297482),(333,344402977622807606460170261961614718877718),(334,307043588298061411508531429408),(335,4243233067197262110767),(336,981870490338148385),(338,1139534415481421978),(341,1058465773025312906),(342,8117522270465593417882),(345,623994323392626685196125306913),(347,1080987069696376886),(352,4612203982416341590071),(357,70730204160225930347110542),(360,11806208973589042167833),(362,563013181245939737),(363,927820691297132586),(364,1012672734756945600986136985632),(365,1139531115939840200),(366,14228750536),(367,8892384608999064420448),(369,139102986330258),(371,1612398075589746726),(379,842257802512687243),(385,16107331696),(391,869298094323687600),(394,702630269064978460),(396,8264798949741843005473),(398,1441187618913443872),(400,139104395944141),(401,94018781536390),(402,9298240006267967348906),(403,2515266397298923014271456770277404),(405,10537279512),(408,123149664657432),(409,35738154893360),(410,96722330575308749361905696),(411,119311240405195),(414,123159999422488),(415,8265123215508995792923),(417,72542633564357355064721440),(418,53332488224793),(419,139103322177743),(420,129207784128651),(423,8855491060922825105507),(425,14698373270),(426,307042075775556668590215520290),(427,129207382007947),(428,123709823852689),(429,563013181447307293),(430,986390583378493498),(431,1585320401054597152),(432,1441187618644951072),(433,9298239938637196664891),(434,1135012667066310720),(435,96723363809152959758860320),(439,1139516821147566234),(440,8855301882247194730528),(441,7600842269375557877894),(442,62126769430560),(443,16980386000),(444,1805998431794724936),(445,132506252320925),(446,93698872310053182730715158),(447,139103053766856),(448,1080925486978555926),(449,123709286916303),(450,15101272268),(451,132506252378321),(454,1139544861982859464),(455,1468216364308684806),(456,12685041810),(457,76473450475217251531636910),(458,132505044328583),(459,15772434571),(462,15101190301),(463,2332742054721878788405404268511246),(465,563012083009683516),(469,1008911876157349921),(470,1139543212648243404),(473,442414),(475,1531950),(476,139104395993295),(477,16175079644),(478,6494010598407284031622),(479,128108205826216),(480,8633940996796946661425),(481,35738154885152),(483,1823976541990764550),(485,9334899231356983967769),(490,12175256455500821782538),(491,1585320401323098144),(492,129205166882955),(493,14832836817),(494,788223402808057895),(495,1085496717511073962),(496,8302021236950171861131),(498,10134568984),(500,1058470171944280203),(502,8634067138824709456076),(504,206715166064696),(505,1630361895557537869),(509,321),(510,698121168188039223),(511,102815746965650),(514,8892384605701536342214),(515,16175046861),(517,644071375254192175),(519,206715971502136),(523,1695879),(524,1841990940500246534),(525,1504246261309063182),(526,1504246261309030414),(527,1657386792527724592),(528,12953550905),(530,413),(533,1139539913442230472),(538,8670960626971927199878),(539,1657386792527921232),(540,1532079),(545,307039356319764441765379637276),(547,517972787999858726),(550,38884340917427581238689006064270499872),(551,1824012830304206920),(552,7084387426824400338976),(553,9335137998014544224463),(554,1657386792527921200),(563,8389361724),(565,72543814313632103021019278),(567,30225359365397192252907546),(568,4243043903368260198426),(570,1711436585663037500),(571,1585320401323032608),(574,120960977428627),(576,98968060395688),(577,76473192036149335736828076),(581,113652751979875015265288244),(582,1657386792259289136),(584,1139531116342493384),(585,1572921),(588,995415378242396298),(589,53332488683552),(591,76473450479738993033724076),(592,680122717831962657),(593,139104395993304),(594,30790016974870),(595,7785349176),(596,9298240006262598221958),(597,856730678146176996341057290266),(598,9335133493863080427692),(599,9003002016999626956948),(605,420),(606,416),(608,96768768688296),(610,8633913959253377761318),(613,1441220604597805088),(615,13208386732862775025702),(616,436897547668365329),(617,114363102445713),(618,424),(619,35737886392352),(620,940939013525403965817992208413),(622,1139531116342476954),(623,14698127495),(624,1558296054712582170),(625,1558295504352788506),(626,98967590600728),(627,1053941280395296874),(630,120960977551507),(631,1747451636638908488),(632,517972787932479526),(633,139102919409821),(634,990912328102002771),(635,70730425516595134570651674),(641,106115490029747),(642,60152678570769512752397334941371555936),(643,123709286916241),(644,14942313110800872046621),(646,123709756735695),(651,132505379938511),(652,6936809037162194616460),(653,1837523629186318408),(655,940939013525403961419945697309),(658,481918149437308975),(659,11806479192865622130720),(661,35738154827808),(663,1751918947952836614),(666,121510599155912),(667,139103322185937),(668,26391433527334),(669,1135030266232520860),(670,139103322218713),(673,106390084321065885076029457),(674,1585320400450560032),(675,25233760344),(677,837765748294303802),(678,463901001410535438),(679,123709890977992),(680,63140865388219903370051416335550390344),(681,123709890961565),(682,32989308600346),(683,12987435648586110173216),(684,12987588805058301231136),(685,1085473625149415595),(686,13873032509602518220856),(691,940945658153299779342303985744),(693,194620672491619),(694,194621209395299),(695,517946946456313882),(696,508963937799495697),(697,139103322104012),(702,123709890822301),(703,139103322177681),(704,123709554925713),(705,123709823811729),(706,106394770266998495117058080),(709,255045873156951779398740230154),(710,139101174456477),(712,14942425704640249831496),(718,6980042808),(719,15101198540),(720,562985691509030944),(721,292764765259038737),(722,106115490021547),(723,15638003880),(725,1135013221453136028),(726,98967926169768),(732,463901001343385614),(734,139103322210523),(737,1008926169473171488),(744,9335137992516986101964),(745,15053106169082507141192),(746,11142887365091176865806),(747,1085495067505197165),(748,11806208973589243494429),(750,247605841542286926641138581510),(751,132506923163821),(752,1013431426153570446),(753,139103993077933),(754,11806564761258609205280),(755,123709018407069),(756,8670987648569691291822),(757,12013723786),(758,1135037413930541228),(759,132506252435660),(761,58830449360938),(765,76169927396920719559032864),(766,108207494769468566795665455),(767,1080977166776893472),(768,508942496047562769),(769,63777580441625),(770,1010265462141132823407404638240),(771,72846451619433276740608177),(772,15052993577442286829597),(774,16980517089),(777,132506990485703),(778,11806970155047147929632),(779,8892344074404670046384),(780,851265548905308207),(782,481918149437284378),(786,477875080486610676357930336270),(792,13724936101522781667380),(793,14942272559708702466054),(794,911161652015245346498477948962),(795,15053052125886106181711),(797,1139539913442287833),(800,72543851193611650849718416),(801,96723363782131361994588192),(802,563003285842821152),(803,8633913987295756763182),(805,931042135330205494972193898544),(807,896334482500707629042877595690),(808,34156139364758386114945066),(809,57493532858407334707833202927762669594),(810,13355924648407215857675),(811,326701979066793750471126912718056376582150),(812,138553498501209),(819,827020116169976890161529176111),(820,4612167953620597448730),(821,32989308706842),(822,292766964819165209),(823,8633940981403917746235),(824,508960090113040416),(826,1008892637992853600),(827,108207494796490164559937583),(828,72543814246066556087255072),(830,4169401058205087760416),(833,14315123789751604543522),(834,14698127502),(835,1693417238075727897),(838,15089887040847405711394),(839,4243233054552609906714),(842,995414278193504406),(843,3547451),(844,1135039063399211201),(845,105557411643414),(847,3350797),(850,1711498163213279348),(855,2892057),(856,3514649),(858,93469629595694),(859,14647165183078376472610),(860,1080987069696835665),(861,1080943082251624495),(862,13097638680886774136866),(863,3187015),(864,11745312907),(865,10884029392041627942946),(870,113813011087535),(872,80273610948632),(875,3547439),(876,1139544861915488429),(877,1053958323832209555),(880,106115288662184),(883,3547447),(884,62129319903288),(888,3416379),(889,1711436585595797564),(891,4612194960923368357905),(893,80273610948709),(895,132504104640657),(899,3547457),(900,3318099),(901,1932094823784333338),(903,80273610948710),(905,1080944184179867760),(907,702641815480746012),(910,1053922586415644778),(913,123709555286161),(914,103366643843242),(916,3514703),(917,1135020363647705166),(921,3416411),(923,3514715),(928,3514721),(929,563003285842886688),(930,747788327911460538984306098190),(933,1053947873639292992),(935,3449191),(936,12953493680),(939,105563250835520),(941,132502963167313),(946,103916332499115),(949,113254932537383),(951,3481963),(953,1261703),(955,309519165923712734181814820878),(960,9298240005718076661856),(961,4280081524847911829536),(963,8855419053355559501905),(968,68727195009084),(970,96768432914478),(973,138554571948088),(998,1080970026058891408),(1032,13892763793),(1042,82469412519982),(1055,563012083009585200),(1063,1139543212648112304),(1066,123158188392481),(1147,13872933391926534291511),(1158,8855446057364291846193),(1159,1080969473349263407),(1167,15033221209),(1168,837755299443515453),(1169,131956428636249),(1175,7674746360701251584139),(1176,34155954870285056608567321),(1177,1693417239149863000),(1179,13909362977973501091862),(1183,3383611),(1184,3481959),(1189,8633918497494601515146),(1194,11142297321521979711530),(1198,8855419025868775497821),(1201,1204366),(1202,11142315338119512449038),(1203,1396151622304153638),(1211,8154325639884241059904),(1212,1139543212648366288),(1213,7490080713748104462364),(1216,1139543212648317130),(1218,132506252411087),(1219,13892968602),(1222,132506252411081),(1223,3449143),(1224,981864992377716826),(1225,1134987379708313724),(1226,864771402066083904),(1227,1008886590141939808),(1228,837749804301860922),(1229,837755852756664378),(1230,9298010295745849467036),(1232,594245071879327059109264850984),(1235,1139544860908855483),(1239,12952510521),(1242,3481903),(1244,29922832695026112912244742),(1245,8634058125023820988551),(1246,113813010702478),(1247,131948911910951),(1248,11437499275394888933414),(1250,9298240006267967611082),(1252,129207784136843),(1253,3383607),(1254,79167991635984),(1257,80273610948662),(1259,106114617548957),(1260,139101174358189),(1262,3416445),(1263,123158187999289),(1264,113811198787734),(1265,14698537099),(1266,13893066891),(1267,113811266068650),(1270,1135006073687965820),(1272,1139516821147631770),(1274,1396146123604959254),(1275,102814740168794),(1278,120409074057386),(1279,1008911882129981473),(1282,1053900590612340775),(1283,1794195),(1290,139104395731117),(1291,827016490425324027076103684110),(1295,11142315338119512449051),(1296,9298212941231439749181),(1299,927821796849270862),(1304,3481969),(1305,1135030266030686301),(1306,13429788193594314203180),(1307,1135039063399211180),(1308,1080987070167130256),(1309,16443211961),(1310,13208332681418425950255),(1311,11437814574651831443511),(1313,3416427),(1317,3449203),(1321,44131105699797613446176793),(1322,114363101986951),(1325,35737819283488),(1326,1053947873034969143),(1327,14020088508102268911676),(1328,12953551028),(1329,1058469622188753101),(1330,119852807610407),(1332,123151745228855),(1334,113813010628743),(1336,129207314800775),(1338,9298010295746184970396),(1339,13577312601639481630737),(1340,113256207949902),(1341,124528251687747438365638681),(1342,1433735),(1343,227),(1349,1139543212648104124),(1350,4612203982416274448413),(1351,129207784259693),(1354,68727194976312),(1358,5387097863744825860129),(1359,132505044336841),(1362,120410617782426),(1366,1261715),(1369,11142315338119445266446),(1372,14020088509200706527261),(1373,1666400589322010674),(1374,1008926723457204320),(1375,8633913992245169733770),(1376,11208343687),(1381,132506990543048),(1385,120410080493710),(1386,1058466322848465038),(1387,13892763783),(1389,123153691877472),(1392,139104060407925),(1393,562985691509047338),(1394,10335953035),(1395,1139543212648317098),(1398,14698029195),(1400,96216797241383),(1402,122105197422654854925770786),(1404,563012083009781840),(1405,120410080764051),(1406,1414190210337841178),(1416,139104395993293),(1417,8633913992245169840270),(1420,11585073225236054728730),(1423,15101264077),(1425,12765583798203610259485),(1427,15101296841),(1429,1053944575104409658),(1430,1058466322915647686),(1434,436884901674221593),(1436,4612194984014454849553),(1438,247605539200129040543652315146),(1439,11806479192865420607517),(1443,13356005721448725102666),(1447,114363102011446),(1448,1139539913509298381),(1452,13577312604388730871887),(1455,98967590600758),(1456,139101174431901),(1457,53332220182560),(1458,563003285641101341),(1463,113809789468811),(1464,53332488618016),(1465,28455182449),(1468,563012083009732650),(1470,114363102478471),(1471,132504104698001),(1474,132505111371945),(1480,1612350795918622790),(1481,436884901942657053),(1484,8707921672962785788108),(1485,120411087610010),(1486,508942495712141344),(1491,105565598990393),(1493,1228939),(1494,96718234826095207838384153),(1495,114363102445743),(1496,9335151511563212128460),(1501,990908476791406732),(1503,1053937981860438159),(1504,9298167939323382202428),(1506,102814740168758),(1507,130306826453197),(1508,981886983818403975),(1512,12953452605),(1513,12952510513),(1514,111838108835827811588194388),(1518,1187975),(1520,8670987648019868237962),(1522,139103322177693),(1523,8855306451275415355536),(1524,132504104689837),(1525,111225787599529900205940815),(1528,1139543212648267957),(1530,139104395690157),(1531,1085473625619234989),(1532,132504104665233),(1533,123709823770769),(1534,13892796561),(1535,13892722715),(1536,8670987639222433071242),(1537,1053947873706115122),(1538,13651153627726985224245),(1539,106115221594269),(1542,1612345298024587305),(1544,837755300987322429),(1545,13624287371),(1546,13893157003),(1547,103366643761299),(1553,12617998490),(1557,98416425255046),(1559,792349332072929274772731658272),(1561,788210208669253766),(1563,1163399),(1565,869297543829471378),(1567,1139516821147631786),(1570,5387070839942736633895),(1572,8855274904080005603375),(1575,11437499272096421175334),(1576,12987016787981905813536),(1577,76171182131347188388020378),(1579,96718677547955175890878481),(1580,123151745146919),(1581,3506368),(1584,13892796551),(1586,10537255051),(1587,13651113095330943262770),(1590,76170370280882236046180384),(1591,8265006121920630620221),(1592,12550643862),(1593,1085496717980573866),(1601,837768498281513018),(1602,11745280135),(1603,5756032738067560767504),(1606,14832787611),(1607,139104060145844),(1608,864790096045736000),(1610,9298244509318241452204),(1611,864793943195304000),(1618,1134992874514653275),(1619,1008891537675518010),(1620,85768417255452),(1623,8264979100320718872634),(1625,101716638163114),(1628,1139531664957317277),(1630,1286291),(1632,1532051),(1635,139102986444957),(1636,1135026963334570077),(1638,138548129734672),(1639,106115221545105),(1641,6936818046562083356826),(1642,128650578780214),(1655,128657558978707),(1656,1135030815786868892),(1657,869298093920968847),(1662,15100223569),(1664,96768768532615),(1666,8633913992795529773222),(1667,1053944579802652841),(1672,12765628834750780792858),(1673,13355929156955920621615),(1674,1058466322915647630),(1675,1013423729169260689),(1678,1080981022584717456),(1682,13892968595),(1684,1080977166776803382),(1691,113813212414094),(1697,851277098341736590),(1701,981899631557959818),(1704,869297543829495962),(1705,138546787524713),(1706,11745337483),(1707,247606446115881703097323814922),(1708,114852565058373786857340957),(1710,9298140911124588765262),(1711,11745280145),(1712,1058466322848489614),(1714,594277717488728187212018090124),(1716,12987070831177367224352),(1720,846779544618819726),(1721,8633923006042299809964),(1724,1135006073687965813),(1730,11437733490063571353655),(1733,11437499272096421175318),(1737,1053944571010342955),(1738,12987016787981637378080),(1739,67707889381477186628796509),(1740,1008905284121591904),(1742,85771571437601),(1745,98967590600806),(1746,128649974456375),(1748,111225787599529899735916561),(1749,8264974609920868843616),(1752,11142887295272188502030),(1753,109412398870107956040917039),(1754,106115489980561),(1755,139101174341777),(1763,1012672735236759130026342277154),(1764,113812004118673),(1765,11745312913),(1767,986393881913376832),(1769,10537279627),(1770,1058466322915647623),(1771,117581687070618017579352148),(1772,12953542813),(1774,986402130733948992),(1778,1053962173465092266),(1788,9335137971074227364009),(1790,1693417239149862968),(1794,11806208971389616259089),(1800,132506252443793),(1801,11585037196439035723823),(1802,563003285104230429),(1803,113811198918790),(1805,972892978300444807),(1807,13651725653608265285682),(1808,532537),(1812,7600923328665922953231),(1813,9298140877039728304144),(1814,118761349890183),(1817,102814740168732),(1820,14832787606),(1822,477901681319213690031403311247),(1824,810742502202245148),(1825,1080962878159519856),(1826,152463948567078497995445275019153089290274),(1828,9298212975316300472413),(1832,11806479192865622122528),(1833,108203104088588605979025455),(1836,9335151511563211907253),(1838,1080963428250927248),(1840,106115422855313),(1841,981883686357368922),(1847,138546787393625),(1848,102261091672122),(1851,747788327321254800621033611302),(1853,9298140877039728304161),(1854,8265123232005697019962),(1857,113812339810368),(1859,13892821131),(1861,111230030823565154772009007),(1862,765690008891220007),(1863,927837190817448070),(1865,123155772022812),(1866,8855365002463449587776),(1870,37783101309046414865981457),(1871,981870487519322139),(1872,8855274878243026100282),(1873,104576031414278396255363101),(1875,12322906976431257542670),(1879,105559626555456),(1882,1080966725309087856),(1884,842257802512646278),(1885,9335137998015013798062),(1887,109412029908202684592807978),(1891,139101174399133),(1892,981890277923299383),(1894,932341339932147846),(1895,70730204092622452745166912),(1897,91277847448039477437923375),(1899,15772237994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197e175804305d9 0x1d4430781c305c1 0x14bc34141c386da 0x37541f184348c1f) (w 0x70e13081c2886b 0x7ca331cac11d99 0x29c29546738036 0xc1467940a7863e)) (q (w 0xa1407782eb028a 0x186a18fc1c7041e 0x86c1cf467b8b0e 0x2bc4178421b888e) (w 0x2fc4448439f92ce 0x2dc2223c4f909fe 0x1ca4219841b07ea 0x1e1c20e43f58452))) (q (q (w 0x13fc118441d942e 0xc240d282508463 0xc7452d8967060e 0x19fe13885aa834b) (w 0x2f744c984ff1321 0x1a0665e8e2b1ba6 0x180a344c0e7198d 0xb52345cccd0986)) (q (w 0x2f746e989930986 0x96c65e86890d16 0x183a0acc02302b2 0x15bc10781f9039e) (w 0x50c04380ef0066 0x37406d81a9028e 0x1fd46c58c4f01b2 0x188431380e7134e)))) (q (q (q (w 0x129c2ce880d0dce 0x20041678a95020e 0x5646ce8ca90fda 0x53e12d814f0046) (w 0xa1462780e50575 0x566667803281cb 0xa142b789af0949 0x51c63284a08353)) (q (w 0x1b9c0c980e483f3 0x15240658d9c8943 0x17c46ec82b28197 0x88c2a68e448567) (w 0x2a542078033097e 0xaf411982610522 0x1f9c1b4836b14c2 0x8c418282050566))) (q (q (w 0x1fac73d86230f22 0x1f6c3e587df0d12 0x41c36b84250efe 0x1b42a4833d04b6) (w 0x53c065832b03f2 0x6b43ee40cb8046 0x7e665e8674829f 0x3a1c0a08ad7132d)) (q (w 0x14640164205997a 0x50c0a281410096 0x237a016c34116c2 0x220c46e82df1d3a) (w 0x1b9c07280228463 0x24c0198c59020e 0x40444189970632 0x32f40a7825b0206))))) (q (q (q (q (w 0x8c2072c0cb03f2 0x238c0fc87bb1dae 0x51402a8053005a 0x50c0a08d550066) (w 0x32c10288b901ca 0x5140a080531aa2 0xb606580e50286 0x33046538ae5132d)) (q (w 0x19aa072cbdd05ca 0x220c19f87ff062e 0x238c14d80228463 0x220c19f825b0462) (w 0x5f41de825f0196 0x53c3ff814b0f76 0x36ac1b4429b8196 0x8c44718db706d6))) (q (q (w 0x7045ee825b0536 0x3640a2804d01ca 0x52c3dd807d028e 0x32c0a7802d0ffe) (w 0x8c419d88e28537 0x8c613582651b32 0xa6c11880a90779 0x96c03e8145009a)) (q (w 0x1eec07281c117ba 0x53c01687ff0296 0x49410f40a98196 0x50440880230ade) (w 0x394441833f0152 0x1ffc0a587bb0382 0x32c0a7825b005a 0x15fc29e8358805b)))) (q (q (q (w 0x14bc2bd86828153 0xa140e481cf0c36 0xb54448412582ca 0x73c4dc81248383) (w 0x6440c581c10392 0x1b5c52582210446 0x12ec1488023096e 0x2940088563020e)) (q (w 0x16ac119826b04ca 0x45c03680b30152 0x128408340118532 0x281c1ae80230e1e) (w 0x9cc00840a584b6 0x32c0a7825b014a 0x1292008cbdd005a 0x8c052c285059e))) (q (q (w 0x3640708999024b 0x53c12d80110286 0x50a008cbdd0196 0x64608989fd0bd6) (w 0x7065ee8cc11d71 0xbec182835b0045 0x6444c88c3f1326 0x7047198cc102da)) (q (w 0xa8c240421f97ba 0xbcc1b5836904d6 0x4473081c1043e 0x159c76b888a8023) (w 0x223444887670f1e 0x13e401181a9084a 0x119422f83850abe 0x33c406c892f0862)))))) (q (q (q (q (q (w 0x3bc0878057009a 0x2bb457280a9028e 0x44609807d1ba6 0x1fd2008c02d04b6) (w 0x8a026c7b10296 0x87e06c81c18352 0x51c06c81c10099 0x96c077810100a2)) (q (w 0x14600880cb029e 0x29612d80a50099 0x8c626385531775 0x6143a281930d75) (w 0x158c29683871dae 0x41c36b82310abe 0x53c12d8023014a 0x36400882150196))) (q (q (w 0x14c036802d0286 0x1440a280550096 0x33c13683be80a3 0x26141dd80bd0992) (w 0x52c404405588ae 0x1ba43df40a58f86 0x2f62b184b704ae 0x1efc2d5806d01e5)) (q (w 0x131c2b9850d0532 0x2f605e83830896 0x143414c840b1009 0x2012067c383098e) (w 0x33c2b184b70262 0x29405e814b0486 0x32c0a7825b00aa 0x2f60288011005a)))) (q (q (q (w 0x1d4121854d1009 0xe343108602819f 0x1fec06787a881e7 0x33e05e801104b6) (w 0x8c07381210f8d 0x26720c2c55f09f2 0x95e3e685ab1cba 0x95c1bb840901e5)) (q (w 0x61425b84c9070a 0x96c2f880cf0296 0x44026802d042a 0x2b2a067c0cb029e) (w 0x13241c283db081a 0x26c5e4877281e7 0x3cc58f85ef0532 0x2f406780a50776))) (q (q (w 0x85401680cb029e 0x18d205ec0510022 0x33e446862f0c5a 0x88c0b1846f1122) (w 0x8cc0ba8c3700da 0x1d9c10a836d17ce 0x3ce08386d7084a 0x15540e481cf0bb9)) (q (w 0x616083869705da 0x224440b8c49019d 0x68c0ba8015030a 0x151c30180f305c2) (w 0x1d9c10a87cd060a 0xd0419c84250efe 0x10c415687cd01de 0xe142a985e706f6))))) (q (q (q (q (w 0x85425b84c70992 0x1e440ae4015997a 0xec43e684b5060a 0x8c291838708fe) (w 0x2f9427c852d0afa 0x32f400a855f0ac6 0x53c12d8051017a 0x4410a802d0196)) (q (w 0x1f1c0a5880c802b 0x1e44285831480a3 0xc141508023017b 0xcb41978051014a) (w 0x4400a82150f9a 0x642067c0cb029e 0x3ce089877302da 0x51407980531875))) (q (q (w 0x142079ccc10226 0xc14196815d8f22 0x14c252827905f2 0x8c0a280d909f2) (w 0x43c747860d0776 0xb3c10a800713ca 0x1dcc1b9418584b6 0x12d425b8a948323)) (q (w 0x85404d813f0056 0x4c0a58e32827f 0x14409f814701c6 0x8540c88103191a) (w 0x8c12d82cf1982 0x61402a860d0776 0x44065814f019e 0x46016801501e6)))) (q (q (q (w 0x139c1b682331671 0x170476382e113da 0x289c0bc81750026 0x29f4389817102da) (w 0x179c1bd84090802 0xe7465e84c9070a 0x1c7200ac9d71aaa 0x27144c9878f0526)) (q (w 0x29fc53e8713084a 0x14b429183eb070e 0x158c5f284f90046 0x355400a855f163e) (w 0xc5200accbd073a 0x16ac13080a50242 0x13401180e700a2 0x440198439002a))) (q (q (w 0x157c27c80cb029e 0x2a3418a40cf805a 0x405280230542 0xddc2b081c300a2) (w 0x96c00a8439009a 0xcc06780cb029e 0x87a073c02d0022 0x1340a2814701de)) (q (w 0x32c0a780150872 0xb4008803304b6 0x12dc5708602809b 0x1f040a5880681e7) (w 0x8cc113883f0b7e 0x13407980510b56 0xf6c19b8409014a 0xe14073843108ba))))))) (q (q (q (q (q (q (w 0x96c00a80cf098e 0x10e401680cb029e 0x29d2026c0110066 0x21c13980a91a86) (w 0x1346678db504be 0xb400880330872 0x9cc12f85aa8023 0x13662c81be805b)) (q (w 0x14640683151011 0x127a052c0d90571 0x62415d40cb94fe 0x39e2c88172819f) (w 0x1692079ca651ced 0x8cc2ea413f8eca 0x12d471c855e830b 0x103411b419181c6))) (q (q (w 0x68e1c284c90a6a 0x15820dfc00717c1 0x243c11081c70162 0x41c36b81a30776) (w 0x4442a838500da 0xcc03685d48163 0xeec48783530126 0x1b5c26480e30a9e)) (q (w 0x24c01980b1020e 0x20c42a802b0322 0x76c3df41a38022 0x96c3db87b90f82) (w 0x2c40d1811502ae 0x215401981ad0322 0x20c049802b012a 0x52c3fb40838022)))) (q (q (q (w 0x51a058c0c10f66 0x20e01180e30106 0x1474011850702b9 0x6b42af856309f2) (w 0xf84060899482bb 0x131c1c280010b06 0xa94503808302ba 0x7140aa8011038a)) (q (w 0x842000c011054a 0x4146e78717029a 0x20c00880010222 0x11c412d4001940e) (w 0x4146e7835d0e2e 0x20c00880ef0222 0x13920aec023140e 0x5e40bb8175029a))) (q (q (w 0x281c04187170323 0x68c57680c08347 0x52c57687b28347 0x68c3fb8995035a) (w 0x52e50380830022 0x148c59382ad0bcd 0x423c815d0296 0x265c1d589948003)) (q (w 0x450380830022 0x52c57688548297 0x15ba000c0010022 0x44099414b82aa) (w 0xcc20aec1f90267 0x4cc008812302b6 0x6f401c413382ba 0x215201cc0ab015a))))) (q (q (q (q (w 0x2b600880ab8266 0x4ce00880b10359 0x56e3d8815710f5 0x55c3e3830d08cd) (w 0x56e008815b09f2 0x19608080650461 0x1fc0328a531329 0x442988cbd0aca)) (q (w 0x196099859f0106 0x265400981570421 0x1fe65e80830022 0x4520abc3bb1ac9) (w 0x8c45f2815702b6 0x3194019804b035a 0x1fc6aa81011d0e 0x2b409980650022))) (q (q (w 0x1fdc09088a68097 0x1e44406406590f6 0x154c0aa8065029a 0x441bb856109f2) (w 0x1960d685630046 0x5d40a685811c81 0x444ca817902ee 0x12d203fc9630106)) (q (w 0x4ce070847b0736 0x28dc3bb85c109cd 0x5d44c987130482 0x5b44cc817902ee) (w 0xcc099899502e2 0x15fc03f806d010e 0x10c404180110a0e 0x6b4231846508b2)))) (q (q (q (w 0x116422f8d4b070a 0x12c056800100ca 0x4407f80f08003 0x117c1c2857f04b6) (w 0x2024120833280cb 0x96c08a814d058e 0x374c0aa81ad08ca 0x117c1c2857f0022)) (q (w 0x12c00080650066 0x18c01c4065815a 0x20c2b184c9070a 0x12c000806500fa) (w 0xc0c3894001815a 0x12e077820e8073 0xca031c68d0a35 0x7d4451406584c6))) (q (q (w 0x330454e899480ff 0x2b604180110002 0x33044ca8273026d 0x2b404180110002) (w 0x43c17b81448107 0x2ac0008cc10106 0x1c44c840118022 0x1bec21c80330107)) (q (w 0x27f2055ccc102c2 0x36405540ad8bd6 0x372451389d30656 0x38c660816d015a) (w 0xda2055cdd318e2 0x48c1968e3d19a6 0x374c0a2816d0156 0x330408180e501c6)))))) (q (q (q (q (q (w 0x4944e940ab98e2 0x32f41f280d91332 0x17a056cdd317ba 0xf3c02485550406) (w 0x36c34f8419039e 0x8a41fa806f01ba 0x46400886250656 0x58437d89d3013a)) (q (w 0xcc5ee8cbd1ba6 0x1b40438a271322 0x51c40880ef020a 0x374c4cc80ad0286) (w 0x4d2024cbdd197a 0x3641f28193058e 0x22401981470e1e 0x17e5ee89d31d9a))) (q (q (w 0x1a1406c808307c9 0x32f40b086fb028e 0x2b9c72889928107 0x9040e887130e3a) (w 0x10942a685b90dfa 0x1c3c0b681710022 0x2b40368082815b 0xcc65e8a271332)) (q (w 0x124091805f13a6 0x17e5ee8cbd1ba6 0x36437383dd0571 0x51c08382c7166a) (w 0x48c02f80870656 0x374c4e9816d0092 0x2ac5ee8cbd03f2 0x17e16382b88093)))) (q (q (q (w 0x2dc2041c62f01cd 0x130c3f240ab887a 0x1f042248b62815b 0x44130825f1202) (w 0x2d8c3ad859c81cf 0x39c374890101e3 0x1f94167801111f2 0x1a1a056c0ad10e6)) (q (w 0x2414212877f0272 0x201c3f288731d8e 0x129405c855481cf 0x193435381c901a2) (w 0x6c422183790106 0xfc41d483f9091e 0x3b41af83d70d0e 0x1ab439e877f01d6))) (q (q (w 0x133421284c3059e 0xcc00888e9106a 0xa4443987e5015a 0x69c0f0408381ce) (w 0xf5c34383f1075e 0x1cf43bf80ed1ad2 0x20c46784250d5a 0x21cc167801111d2)) (q (w 0x39c14887e50986 0x8c31187828107 0x442c689051c92 0x1f942618873059e) (w 0x42205cc88b100e 0x20c44580b903ae 0x201c43987e5059e 0x105c26888c08107))))) (q (q (q (q (w 0x50c3e081010e3a 0x20c06c8cbd0092 0x1f942618549100e 0x3d40e782ee8107) (w 0x269c1e5888b060a 0x182448286f10832 0x12f41d3862109f2 0x180c2ce849b16ca)) (q (w 0x44474883516c6 0x130c16780ad0066 0x21cc06d80dd0106 0xa5c25240ad8fca) (w 0x2e622787790c62 0xebc1af86af01d9 0xb3c2ce80b9074e 0x21cc3f280ad0986))) (q (q (w 0x144c28788e90022 0x130c30180830a2a 0x130c24d88730fca 0x1f9205cc0110fca) (w 0x2c62068c011068a 0x1bc4075811f024e 0x362c37286df0d62 0x222c19783ca81cf)) (q (w 0x34428a890501ce 0x130c04180ad0172 0x4443987e5059e 0x313c2c3856a8107) (w 0x182427e832717aa 0x1a34384844f0e92 0x1142f940ad82e6 0xc3433640438086)))) (q (q (q (w 0x346129817a8173 0x2d8a073c30507f9 0x1bf40d540eb888a 0x3b625e86f1084a) (w 0x3d6438886d0539 0x69207fc6c30235 0xeb42514101850a 0x2a5444841099622)) (q (w 0xc3411c411b974e 0x2e9c33e8882823f 0x10cc28884768247 0x79424a84dc824b) (w 0xc840dc884f05ba 0x55428a8790824f 0x3fa099c8910fea 0x3fe18483070496))) (q (q (w 0x4d6229837f0869 0x8e209bceaf0ce1 0x2fc3f9830b1c42 0x210447a81008273) (w 0x15e45ac410190f2 0x3fc18e414d8aee 0x146c25c860481ff 0xaea092c1250a8a)) (q (w 0x14842de415785d2 0x57627b88c882b7 0xb6a0bdc3fb03b9 0x189c02c41a3953e) (w 0x296c18e855d0972 0x1664308ba70246 0x48e4e5893f073d 0x1d9c25c84bf006d)))))))) (q (q (q (q (q (q (q (w 0x151425c8036834b 0x53421e867118a2 0x223402c8880806f 0x1dfc37e8885102e) (w 0x2e7407f4059884a 0x21c41428a5b0592 0x1bf447d88e51062 0x3fe25d898f084a)) (q (w 0x1d0c2a284b90aa1 0x21fc31184ff0c8a 0x1cf444288911102 0x15420d3c4250f1e) (w 0x19143a184b9097e 0x6ae212878f09fe 0x6b60e685cf0b61 0x354c32c802907e1))) (q (q (w 0xa6212877f1212 0x6c60e682010b61 0x16743e384b70b01 0x1d820dec59b0492) (w 0xe9451a84b9089e 0x70e5b8849b07e6 0x726346877b0915 0x176c4bc83b51595)) (q (w 0x1ce25b8072839b 0x10d20ebc4b70dd1 0x6945b841db8862 0xd820d2c4250ce2) (w 0x191444841e18496 0x3a8443f41e59102 0x78616281e083eb 0x3b647480ed1209)))) (q (q (q (w 0x196a0fccae311fd 0x18842368bb1178e 0x2102100c61b0c3e 0x5940b4883516f2) (w 0x242405c87e682d3 0x157c391854e8407 0x230428f87fa8423 0x8261048d04843f)) (q (w 0x188c16789370d0d 0x87a118c7db11aa 0x87e4ee87330de2 0x237211bca5f1121) (w 0x64c1be42418106 0x13e42ff42539da6 0x3ae25f80ea84c7 0x16e2136c4f90005))) (q (q (w 0x14920abc19302ae 0x1ec2139c27f0622 0x16aa108c4b70422 0x4c43e9429384c2) (w 0x231a098c889111a 0x1a8210fc8b7043e 0x5c002c07b000a 0x22c12f822c802f)) (q (w 0x8b627c8b7080f7 0x12a214bc08915a9 0x2b54248845b005e 0x12c40638d151ac2) (w 0x278c1f188110112 0x1d440db800a818f 0x97c117825502b2 0x202005c2150116))))) (q (q (q (q (w 0x45c29d8c15095e 0x301c19d82af0562 0xda413582651906 0x64c15c82bd06da) (w 0x204406180d91112 0x1b9c005803317fa 0x2ffc0e080c7020e 0xd72005c81101b2)) (q (w 0x1a3c011408197ba 0x1ec01982410102 0x2c5ff8bfd13c6 0x341c15481de8103) (w 0x564045807b1b6a 0x32bc11b407b8066 0x22346418c070676 0x9c41358265060a))) (q (q (w 0x2222045c36d06d2 0x22c15e82b90326 0x1e3c08386e71102 0x36403d8241084a) (w 0x2bf435e408b9022 0x17cc2d98575030e 0x64002818b0082 0x94c11989650a72)) (q (w 0x9ec141830506d6 0x744062861d02ce 0x204406c808b0d1e 0x1b5c208808100f6) (w 0x290c08386970dce 0x9045ff809d097a 0x12cc36640058016 0x2e2088033104a)))) (q (q (q (w 0x17a40968a7102e1 0x13341f1800b042a 0x198c589400b93c6 0x664c380991a4a) (w 0x266203dc41706b9 0x1ec0a28095140e 0x28fc1b4407b93c6 0x384c07783050286)) (q (w 0x1ec040c2850d1e 0x90408386970dce 0x278c00580190066 0x6c51e407b8046) (w 0x6cc20b816c8037 0x385a045c099036a 0x22c00c800700ae 0x261c04c8d25028e))) (q (q (w 0x71c547841e8117 0x312444689550892 0xcc53f88891d76 0x1d9c08386d70f62) (w 0x29dc3d440c3884a 0x313c15e8b611012 0x32f440240c58326 0x3a2c59180c50e1e)) (q (w 0x105c76b83c507ce 0x3aec01985e303da 0x1b9c114873714fe 0x30c2128767020e) (w 0x102c0a340c38116 0x13475d80d9121a 0xa140198a7f11b6 0x13604580c31106)))))) (q (q (q (q (q (w 0x1124061c6230355 0x22043d881e51122 0x23da062c5a9110a 0x23fa063c8d50c46) (w 0x64c4e689bf0a86 0xda40738142822f 0x313c15d82bd01b2 0x17c406140e7850a)) (q (w 0x8a43a080c7022e 0x239447f84250efe 0x41c37380e70326 0x22c2d48033018a) (w 0x316002807b009a 0x238c26c82050ffd 0x13406288831192 0x41c34b82290e6e))) (q (q (w 0x1ec00284250f1e 0x1367388b62800b 0x133c44684050862 0x28f42c483891112) (w 0x1d3c59585fd1112 0x1a5c01980810976 0x20444181070dce 0x1a5c04580330482)) (q (w 0x1ec00281070dce 0x15c00c40058046 0xdaa02bc9871bca 0x1b411981450c32) (w 0x41c36b8ab30a72 0x6cc766407b83a2 0x184c596408b9a4a 0x31622981350bb6)))) (q (q (q (w 0xdb43a88df902d5 0x51a063cebb04c2 0x26404582611a02 0x13b45fe826c826b) (w 0x105c4e94159821a 0x8a0acc9e302b2 0x5641e285f319aa 0x364c12082290e82)) (q (w 0x2c4f180190066 0x16d41e281a282b3 0x364c0118cd50642 0x290c4f180190066) (w 0x36c20b3c00b097a 0x114020861d17a6 0x1adc2e6872107aa 0x9cc0f981ad0b6a))) (q (q (w 0x1b5c409886d19aa 0x21c425e8a43020e 0x6340b3887910ee 0x364c266841110e2) (w 0x278c00c803300f6 0x9040ac800b10c2 0x9d2020c0050016 0x28ec5fe81bb0db2)) (q (w 0x2d841a081ff06d6 0x30041e28b230fe6 0x512022c1e910c2 0x1120acc08f1392) (w 0x21a453f8159082e 0x10c45a7404590d6 0x21e427f86450006 0x1cdc434886b008a))))) (q (q (q (q (w 0xbc2001c2290e82 0x1a5c13f829f09b6 0x18cc1444045820e 0x1140acc1730b16) (w 0x7cc2da85cb07a6 0x290c409886d19aa 0x21c40ca818d097a 0x192405780f482cf)) (q (w 0x2f4c32840f590ea 0x13fc2e38b790746 0x1ec0b380f510f2 0x90402b80331b26) (w 0x21ac43088710006 0x21e2001c87510d2 0x21b453f8ebb0186 0x8c2d485f110d2))) (q (q (w 0xe001886b026a 0x5640d88a1f15f9 0x1a5c52183d3008a 0x17cc0c681950dae) (w 0x7cc03d8107097a 0x21c4409886d19aa 0x15c0198d930046 0x218443480030482)) (q (w 0x692001c0050082 0x21fc444888d03ea 0x1c4a002c649110a 0xf94642870f006e) (w 0x8a43a08a790986 0x30ca020c4250ece 0x2d8c35c808717ba 0x16a41f48a070082)))) (q (q (q (w 0x106001864914fe 0x7ec31c863f0159 0x107c050856f051a 0x3bc03682d704ce) (w 0x50c0a386bb0f7e 0x137c0718bdd100a 0x1a5c3738a070e1e 0x10f425d8a4b020e)) (q (w 0x12242128767029a 0x19c4114874118a2 0x62c62884f906ae 0xcc3b589bf0326) (w 0x1407381630082 0x8a408387410dce 0x1632480030b52 0x3640a18c851579))) (q (q (w 0xcc08e82bd094a 0x41c37380e718b2 0x160028883050a 0xfa45038a7d0951) (w 0x14022ca7f0083 0x1ae470a866680f7 0xf1426f8bdd00a2 0x8a43948c010952)) (q (w 0x39a050ca070066 0x2b638789990326 0x1ec0028a7f0141 0x98c1ab407b8006) (w 0x8b203dc00300f6 0x28657683570d72 0x39c62c80410065 0x220c08386e714fe))))))) (q (q (q (q (q (q (w 0x31a002c00500f6 0x137c0b64041840e 0x1d441b58cb30696 0xfa4068826106da) (w 0x12dc2758e1a80f7 0x2f742fd8143028e 0x300405684df01c6 0x1b9c503807b0066)) (q (w 0x2b653f8041020e 0x2b4063c1110691 0x281c03d40ad94fe 0x1b9c0738c590066) (w 0x1040568883020e 0x1653f8003000a 0x39f4020c04b0285 0x5b42ff8cbd01c2))) (q (q (w 0x6cc53e8be1038e 0x6040f6407b94fe 0x39c433c40ad827e 0x2b41cb82aa81a3) (w 0x1ee53f807b01eb 0x10fc4c986451321 0x35746648681197a 0x4d605682aa823b)) (q (w 0x1ee001800500f5 0x39a09fc1f503c9 0x41c373888114ca 0x50c0e3804a829b) (w 0xcc0d9814117c2 0x1b9c53f80e718b2 0x29f44cb404b820e 0x12c44141418366)))) (q (q (q (w 0x12e002800300f6 0xdb41b5812f034d 0xa542f885a904c2 0x41c34b86e714fe) (w 0xca03dca7f01ea 0x1ffc62c8cbd0282 0x1b9c34b84d901ce 0x8a4083878f0e6e)) (q (w 0x220c46488e3084a 0x12c53f829500f6 0x3292002c003000a 0x161411885590092) (w 0x24c4368404b81b2 0x29f43878713144e 0x34404080330146 0x90408386970dce))) (q (q (w 0x146778003000a 0x3ac010407b8006 0x15a42ca84fd09f6 0x22fc45d88b71186) (w 0x2332010c4bb0e9e 0x3a9c20e848d0b12 0x2afc682806d0466 0x8a4394843d0312)) (q (w 0x29f401c84250ece 0x36407781a881eb 0x8407a8bab0d82 0x39c01989d90bfe) (w 0x1a5c37380d10102 0xc03d8241020e 0x1cac633407b800a 0x16545f540f5917e))))) (q (q (q (q (w 0x4be53e89930e1e 0x1b9c09780810065 0x10943b381070d2e 0x12ec525828501ea) (w 0x247c0ab868e825f 0x51406c803300da 0x4bc0888bab0146 0xa1470f80f50ce2)) (q (w 0x41c3738a0701a2 0x34612084bb1496 0x4ba088c06d0d09 0x2eac628811d0012) (w 0xa140258e1f01ea 0x90403d80d1027e 0x12ec52582290e82 0x344a025c0050006))) (q (q (w 0x31640e88db30036 0x23446d820d0066 0x235c441882711be 0x290c25d874f0482) (w 0x6e002804b097a 0x281c2a58a7d06b9 0x9a46eb84ee8097 0x2d8c5b884890c72)) (q (w 0x12f452184bb1496 0x16bc13885d680f7 0x10c421f84130f62 0x17f451e859300f6) (w 0x1d3c266804b0066 0x221425e8a430976 0x1d042a28b2b1112 0x32cc1b6407b8452)))) (q (q (q (w 0x13416f408d84c2 0x10540c28610809b 0x28f42c9804d0862 0x171404680330bfa) (w 0xf3475f85af038e 0x1b5c120807b1102 0x290c25d874f020e 0x222443f82df097a)) (q (w 0x8241b5404d9656 0xcc0c48261011a 0x904026808101ce 0xc08386970dce) (w 0x16011801b000a 0x1e1c484851f1011 0x33245b88c5103ea 0x1a5c11487410e6e))) (q (q (w 0x6e212878f020e 0x21c2026c21f10fd 0x21d42d4886d034a 0x21ac69488670c92) (w 0x274a03dc0050006 0x1fcc26f8105155a 0x219c43580970142 0x1914434408d90ea)) (q (w 0x34a403d8879011a 0x1ee001800510d6 0x23650a81e90195 0x385420d81110fe5) (w 0x2d7a04bc2290e52 0x10fc5c287af0dfe 0x31cc1e280970862 0x7a405680c71802)))))) (q (q (q (q (q (w 0x30a04bc86b14fe 0x21a42f885a910da 0x8c433886b012e 0xc03d808d10f2) (w 0x2bc15b407b800a 0x2bc5b1408d90d6 0x1aa050c86b012f 0x9c4576826f0682)) (q (w 0x10c421f87af16fe 0x33bc19080a1142a 0x1342035c86710d6 0x2dfc3e887af0986) (w 0xf3459187f30682 0x8a439b806b10d2 0x219c4358861011a 0xc002807b0482))) (q (q (w 0x14001808c80d7 0x10fc5fc87ae80f7 0x2bc54a8b63057a 0x21ac035887900f6) (w 0x8c001800510ce 0x17a404c81e68007 0x64c111400594fe 0x1ea440280750486)) (q (w 0x28ca035c7fb1012 0xf5c5b184f903b6 0x1fea03dc2290e82 0x1f243d48e9309a2) (w 0x39bc28a8556811b 0x1302046c5fb011a 0x7440198261033e 0x19ec20740a1838e)))) (q (q (q (w 0x31e1428623189e 0x157a065cb510ae5 0x32e2068c5210c76 0x2e62088cb610a66) (w 0x2c7c21884370b8a 0x165437484b70ac6 0xec425a411d94fe 0x347429b80d90856)) (q (w 0x2a41bb86411b16 0xb3c08e8303111a 0x29fc0658549029e 0x10943b381070dce) (w 0x2eac5f0411d81a2 0x362c10780d9038e 0xb3c08e88891d3e 0x32c06881070dce))) (q (q (w 0x44453f8549029e 0x2f244c340cb8046 0x32c00140d18116 0x20450280e68197) (w 0x20608386970dce 0x20409884b7068d 0x8c0ad80570066 0x165410d82668223)) (q (w 0x205c440887f1116 0x1654246411d910a 0xc7c0c4822b0466 0x1a5c373811d01ce) (w 0x4762128767020e 0x20244618ea31201 0x13e408e888d11a2 0x10c40ad82290e6e))))) (q (q (q (q (w 0x1e41bb411d86ee 0x22fc68888f880f3 0x47444488cd1d3e 0x1cdc00a807909f2) (w 0x2a40ad81110452 0x22242ca85fc80f3 0x1d3c0408111911a 0x1e4019411d8976)) (q (w 0xc0658023023a 0x32e142820080f3 0x188c2b882111265 0x222443f80330b2a) (w 0x12e446804b1122 0x298c2cf86990b75 0x64c47f8abb08da 0x39c0228033015a))) (q (q (w 0x1b9c53f804b050a 0x292c212877f020e 0x1e4011800b0976 0x1084325400b8006) (w 0x312405e8595060a 0x64c073888d1122 0x39e55c88fe808b 0x1dfc3c780451112)) (q (w 0x41c21286e70ece 0x3540288033029a 0x11620b839d0116 0x11645fd80890bc1) (w 0xc02280228117 0x1672022c0790016 0x1654167848d19fa 0x2332097c4250ece)))) (q (q (q (w 0x8cc097888901ce 0x53c00a80510b56 0x6cc53e8039005a 0xe6212878f0a92) (w 0x23fa073c9c915c9 0x27d40c988890582 0x53c07387cd060a 0x4d40a68bab01b2)) (q (w 0x1b9c2a480390066 0x1140118a7f020e 0x2e03c800b0006 0x8c00c811d0065) (w 0x35412b403993c6 0xe601c8057073a 0x289c38e844115f1 0x29f42ca80131326))) (q (q (w 0xcc70f80a3005a 0x281c025811d050a 0x292c212877f0046 0x3042022c0390976) (w 0x23fc011812b038a 0x11602288fb11f2 0x12dc58f84690ac5 0x5467882cf0f36)) (q (w 0xcc2a4814f005a 0x8c0228039023a 0x2e03c80030016 0x56005860d0005) (w 0x1dc05683df0bdd 0x15f430385aa805b 0x101c2cf8a7f08c2 0x2c001802d0776))))))))) (q (q (q (q (q (q (q (q (w 0x2843e9402d802a 0x36415c8da5059e 0x1754036821d028e 0x16ac33f823305ae) (w 0x1b5c03b81c50066 0xe602a81070dce 0xeec2a9898d0af9 0x2040fb85d4808b)) (q (w 0x16ac33f80330466 0x8c022804d0526 0x15408386d7097a 0x2c001802d0072) (w 0x674019400b802a 0xb60498032802b 0xca01cc2150135 0x8bc019404b8456))) (q (q (w 0x1de12e8032809b 0xca03cc21503dd 0x2640194081810e 0x24e1138032810f) (w 0xca04cc21504e9 0x85401d409b9626 0x28636680328077 0xca051c2150db5)) (q (w 0x345c01940918122 0x39e4f08032815b 0xca08ecd010065 0x357c019412b975e) (w 0x4c610a8bbe825f 0xca09ac2151d75 0x8544a5413f8bbe 0x5366e580328283)))) (q (q (q (w 0x35ca0a7c9e70065 0x37740194157842a 0x59e741803282b3 0xca02ec21500b9) (w 0x8543e6416b9bca 0x61e10a8392830b 0x3320c5c2cb0065 0x85424140cd842a)) (q (w 0x6560d98032831b 0xca0cececd0065 0x854486419f9a0a 0x6860d080328347) (w 0xca00cc0190065 0x48c019405780ae 0xce06880328247 0x62001c0110005))) (q (q (w 0x2a00cc05713c6 0x90c3d7400b8022 0x123443c83b30afe 0x1d9c27c84310242) (w 0x54c212855f0ac6 0x165401180bf0fe6 0xc430887510e2 0x13e409040578016)) (q (w 0x54c251855f10f2 0xc05f87f310c2 0x2c02b88770016 0x2e00881a48007) (w 0x53c269819305cd 0x10c422482330f66 0x16ec2e2843708aa 0x36434d40578b2a))))) (q (q (q (q (w 0x5c15d40bf81ce 0x2fc0c98a770b72 0x83c07780fd01f6 0x1b9c3a78057038e) (w 0x109408384bb0ece 0x22644518897050a 0xc43d881b113e 0x220a00bc41114fe)) (q (w 0x13202bc00300b2 0x259c0c48193010e 0x296c07f86e70466 0x4402b8285020e) (w 0x160028649002e 0x135c0c482330099 0x5e08386e7189e 0x225202bc0870592))) (q (q (w 0x22644518e950016 0x166001889b113e 0x22340fa800b10fd 0x2e44288831112) (w 0x15ec3dd81a50f6d 0x1ae41818dfd049e 0x12c016808102da 0x3fc0ca8233002e)) (q (w 0x19242d4800f14b6 0x624212877f0592 0xa1408386e712ce 0x16a402c800b0022) (w 0x59a002c0050c92 0x111c1eb400b8006 0x96403b8e710b5a 0x22040ee87050e82)))) (q (q (q (w 0x3bc073402d818a 0x220c01680328097 0x44573800b018a 0xb60028a7f026a) (w 0x362c09180d90095 0x1bf44e5802d050a 0x21c00882c903ba 0x1453f81350016)) (q (w 0x49c04981488017 0x21ec3ab820f01de 0x2b9c0e381950006 0xb653f8295026a) (w 0x2c016801102f5 0x39c43744005800a 0x2e9c44688891106 0x14011400b8006))) (q (q (w 0x91418381c8800b 0x296c11c877f0496 0x4aa019c2c9084a 0xc14295404b839a) (w 0x2240e6842c80b3 0x3abc636409388b6 0x10c432240bf82b2 0xe2414b84d3112e)) (q (w 0x64c53b858f0f66 0x16545188941017e 0x226445188a716e6 0x8a05fc003113e) (w 0x2fc04382c9002e 0x238a062c0050016 0xd8c1b840d1823e 0x314001800b173a)))))) (q (q (q (q (q (w 0x31a05fc005017e 0x174c21b80231b8e 0x28c43bf86e71496 0x41c25d80eb16e2) (w 0x229c2ca8b73084a 0x227c44c88a31d2a 0xc43d881b1136 0x23fa062c0bf000a)) (q (w 0x242447188c7006e 0x1094186873d0ece 0x314164800b0472 0x4400285a9017e) (w 0x1dfc0638022817f 0x292c08386e7084a 0xc43d88a70976 0x31644f80030926))) (q (q (w 0x182a075c003000a 0x5405085a70b6e 0x39c19183950062 0x1340c482b901b2) (w 0x8cc3738155029e 0xc52d81070472 0x3ac16480bf000a 0x15b451e4015810e)) (q (w 0x1a3462783890e92 0x1b9c3a78307085a 0x116c04482350476 0x296c08384bb0472) (w 0x23fc2d181930f8e 0xb24448884111ea 0x8e4024815481f7 0x47c00185a30f62)))) (q (q (q (w 0x142d4801501f6 0x5607582c9017e 0x92407dc0490f61 0x1cf40aa812505b2) (w 0x21fc52d84250472 0xc40b88851122 0x19645b140fd8592 0x109437e8101087e)) (q (w 0x8c080c1070dce 0x3f405f85f1118e 0x47c00280eb002a 0x3ac00a80fd0592) (w 0x1243e340bf800a 0x168c11c8155061a 0x1400180fd017e 0x5600a80eb0592))) (q (q (w 0xb2400a80d11105 0x16008800501d6 0x93c25b857f0f61 0x1bf40ee888d0dd2) (w 0xc43d842514b6 0x12e22b804a802b 0xc4448ba70029 0x71c7464015800a)) (q (w 0x1840118c4f041e 0x12dc5f28159010e 0x3e40cd85be817f 0x25dc2908499060a) (w 0x10dc2e2865b0cba 0x1ecc05f88950882 0x18845f2857f0fee 0x15243748dfd096e))))) (q (q (q (q (w 0x10943bf87670c92 0x124c2ca81070dce 0x2fe0ca889f1146 0x1ce5f2853300e5) (w 0x1ea42bf81d71241 0x17640398809049e 0x2fc1648a5b0472 0x1bf400a80050006)) (q (w 0xb40114015884a 0x1bf400a81dd0096 0x1ba200ac005084a 0xb644f88a30926) (w 0x12dc01682c900e5 0x2e741a1402d97ca 0xc01681150592 0xb453f8134805b))) (q (q (w 0x31200ac015000a 0x4744cd402d8006 0x12e3d8812f029a 0x1f1c0198081002d) (w 0x149c42088f51aa6 0x8cc12781550096 0xb41648a5b0472 0x1bf400a800306ce)) (q (w 0x7ec0ec4017884a 0xbac23a82cd0586 0xa1431180c70cbe 0x229c02281550046) (w 0xc43d889b113e 0x10943c7877f0b52 0x292c08386970dce 0x1a409e40338976)))) (q (q (q (w 0x1a61098617013a 0x942025c37b0096 0x23d447f81bd00d2 0x12c29383071082) (w 0xc140aa81fd06f6 0xb2452d82390466 0x5c2f8813f0066 0x540028003032a)) (q (w 0x45200bc4250dfa 0xce00b8003173a 0x1ec4025c2131c21 0x149c02587c680d3) (w 0x8e4119815500d2 0xb416485a314b6 0x1bf400b803306ce 0x540028003084a))) (q (q (w 0x562f08560800b 0x52002c0110009 0x15d430d401788b2 0xc4ff402d8af6) (w 0x12e2cb80628067 0x229c74a8645112d 0xc240c7868c80d3 0xb1c33682d1189e)) (q (w 0x1b9c21286fd00de 0x12ec525802d020e 0x1be46a87eb050a 0x226445181371129) (w 0x276077814c8103 0x39a05fc45b09a5 0x1a444c40c5821a 0x25ec2b4820080d3))))))) (q (q (q (q (q (q (w 0x284490830b09d2 0x3bc08280310ade 0x36406280e7033a 0x278c32381890576) (w 0x1b9c00184cd02b2 0x1425d8a4b020e 0xc60438411050a 0x83c07784b301cd)) (q (w 0xc40b581c70316 0x802018c005010e 0x3a543a58b7109f2 0x28625d8a4b1132) (w 0x2404460803711f1 0x10943b3873d11ba 0x12ec52580ca806f 0x14a42ff8334818b))) (q (q (w 0x3fc2b480c509f2 0x192421286fd006e 0x2c14280310142 0x183a050c003000a) (w 0x65c05b8245060e 0x362c26b823902c6 0xb408386e7189e 0x78425d8a4b050a)) (q (w 0x18f405bc4250dfa 0x1cf40108d950caa 0x292c30d861f084a 0x12f452182850976) (w 0x2682010c0ff0ad2 0x303431385450362 0x9a40108a5b1186 0x1d3c212873d0bfe)))) (q (q (q (w 0x187c24384bd1486 0x292c07f85690c36 0x2da010c2850976 0x237c45c80c58caa) (w 0x15a430f802113be 0x12ec525803701fe 0x8614284bd1486 0x20201bc0490d71)) (q (w 0x192401880a10042 0x8600580050006 0xc07781050295 0x191c06c80ce8063) (w 0x1404389e301ce 0xf1427c84f48143 0x1d2c5a38c510c3e 0x229c45188951142))) (q (q (w 0x292c212873d1132 0x32e25e8a430976 0xb2401480c701fd 0x41c37384250efe) (w 0x28406584bb1496 0xa1401881070dce 0x2c00280210006 0x4ec13b80d68053)) (q (w 0x13c0268a3908d6 0x624070809100b6 0x36401782bb0342 0xc140aa80e7029a) (w 0x62c10782eb01de 0xc043816b038e 0x1408386970dce 0xa4010800b050a))))) (q (q (q (q (w 0x23fc03788c6805f 0x38ac04e856e809b 0x1346d4830d01a6 0x3b4212876702d2) (w 0xc014802f00d2 0x13600580050042 0x234400d80370c89 0x3b402689091186)) (q (w 0xc014802f00d2 0x141400580050042 0xa4017806901da 0x290c001800b0042) (w 0x2e0088005097a 0xc6c6ab401b82b6 0xafc1228b3c8043 0x11c01084510a56))) (q (q (w 0x6c44880bb168e 0x222c43d888d03c2 0xc44288891656 0x12f452184250dfa) (w 0xd3c47d4029800a 0x1b9c01880a0805f 0x6c0148285020e 0x2be4126804a806f)) (q (w 0x18a42208b390792 0x1ecc0d68b470c56 0x2254450874b0cde 0x206c44f88a71146) (w 0x1efa025c4bd1486 0x312026c8ff0dee 0x12f452180f50592 0x12ec52585690c3e)))) (q (q (q (w 0xb1c05b404f850a 0x290c46387eb0caa 0x292c2b4861f097a 0x1682034c2850976) (w 0x13403480b9048e 0xc40a6804b01da 0x292c142802d006e 0x1400d80030976)) (q (w 0x53402582030052 0xb400d80370062 0x292c0018029050a 0x6200dc0050976) (w 0x1643324019800a 0x344420d84f90bee 0x18840128043007e 0x187c30d848708e6))) (q (q (w 0x292c11487370e52 0x172c2e28ebf0976 0x290c1e685af0b92 0x121431b4025897a) (w 0xfc68884e30836 0x9f459e868d0086 0xf342d785cb004a 0x1ca400c887f1d7e)) (q (w 0x12f452182290e6e 0x2cac4448885102e 0x78400d88811116 0x1421286fd111a) (w 0x1ec2012c00310f6 0x21fc05680210c02 0x2d1c14083c5008e 0x78401288910176)))))) (q (q (q (q (q (w 0x222c43d888d1102 0xc44288891656 0x12f452184250dfa 0x8600d800b000a) (w 0x3034313838b00c5 0x172c2e484871722 0x1d2c3378ecf0c3e 0x227c45188951142)) (q (w 0xa14016874f1036 0x19a012c4bb1496 0x8e422683c1060a 0x1bf40018a5d0c2a) (w 0x140128005084a 0x19541c740298006 0x1ba405b81970742 0x1afc16484cf1722))) (q (q (w 0x12f4521874f0d06 0x109437e81e1005a 0x12ec52585690c3e 0xb61848307050a) (w 0x5944118ebf103d 0xc401683c28063 0xa425e8a4301fe 0x6c0108019004a)) (q (w 0x2e00180050016 0x19546c581970cad 0x3034164831d12ce 0x296c461802f0362) (w 0x9400588fb1202 0x1b9c21286fd0006 0x290c25d874f020e 0xa1400d8005097a)))) (q (q (q (w 0x2282005c0190042 0x228c44a88970502 0x3fa012c89f114e 0x6401280ed009e) (w 0xc25e8a430036 0xd9c01080050016 0x109437e80030016 0x1d3c088400b8022)) (q (w 0x6600580050976 0x19dc76985f51a25 0x227c45188a10e96 0x2eb400287e48037) (w 0x6c21286fd1202 0x12f4521800b0032 0x41c36b84bb0e9e 0x313a010c003000a))) (q (q (w 0x14940c98ed306a2 0x8407f8025850a 0x1b5c00180190036 0x12ec3a781070dce) (w 0x2c00284bd1486 0x940fc400b8022 0x8a00cc28503a2 0x124c6c2400b8016)) (q (w 0x14032801b833e 0x86001800b10f6 0x21ec00282330035 0x39a00dc6e70006) (w 0x2254012c0870136 0x130c06c818909a2 0x124c3ea869b189e 0x41c37380210f66))))) (q (q (q (q (w 0xa140058005040e 0xc44c800310f6 0x17441f640298046 0x27a016c5210642) (w 0x14bc0368683006a 0x4a40e381d50d6a 0x15bc1078d110626 0xa44016889700c2)) (q (w 0x9403b88951922 0x62400887f7033e 0x364022801d01b6 0x843d9869b189e) (w 0x1a8c373801b0e6e 0x81c21281070452 0xa14450889b1036 0x21ec01487d50926))) (q (q (w 0x8c00180050016 0x3c200dc003022a 0x6c52d82331ce2 0x220c0018ba70016) (w 0x1424688401d8066 0x220420d80f70876 0x1b443f802d07a2 0xf40f88795029e)) (q (w 0x5cc3e980dd0a5e 0x1ec412483270d06 0xa1c13e80d9025e 0x67c0c482b50572) (w 0x1ca439b823303fa 0x4452d82390dce 0x81c32481070452 0x221440b800b0036)))) (q (q (q (w 0xc5d380051116 0x8cc0cf401d803a 0x144b38a5b0312 0x41c373801b040e) (w 0x44005801d050a 0x64c4e0401d8046 0x205c4428889064e 0x36410b80408043)) (q (w 0x19240108d8b189e 0x41c37382c90472 0x7452d823b046a 0x7ca010c1190036) (w 0x7c30481cb0386 0x2d413e868d0b32 0x2cac3fa85fd098a 0x259c40b88851116))) (q (q (w 0x24840c98c4f0572 0x8e400585f1000a 0x1d3c08386e70592 0x8d425e8a430976) (w 0x846178a5b0476 0x1bf400182c90c92 0x8c00d801d084a 0x2a43d840218022)) (q (w 0x2a43d440258042 0x168c01285d900e6 0x8421286fd0592 0x6e008801b003a) (w 0xc08d8e711105 0xd94601401d8036 0x40402b88c68043 0x841e1830d11c6)))))))) (q (q (q (q (q (w 0x2c2f8801d050a 0x76002801b0006 0x220c70280fb0265 0x9600d800310f6) (w 0x9414280190041 0x1bf40018643003a 0x41c37386d7084a 0x6600880050036)) (q (w 0xc43d82850041 0x552002c0050036 0x2c00183c3008a 0x4400280190036) (w 0x2e1d980058046 0x21d200ac4570029 0x14431825b047a 0x2b2a00cc00b0006))) (q (q (w 0x2df41e285b30b8a 0x10c453d87d08037 0x7621280af16c6 0x6400e801510d5) (w 0x56002800310c6 0x88411181cf0b15 0x8fc18383090166 0x23c3d785e513a6)) (q (w 0x1b5c00a806d0112 0x218c21281070dfa 0x21c443688610006 0x21e200ac00b000a) (w 0x179462b83051516 0x116c04240218f5e 0xe5421286fd0042 0x7422b8c588043)))) (q (q (q (w 0x116c3d7823f0a72 0x846c988730036 0x12f400a8a43072a 0x14001886310c2) (w 0x1412d80190016 0x218c09c88608017 0x1f5200ac0050006 0x2bd200dc0c10162)) (q (w 0x132c18686f30b22 0x130c078401d8b42 0xc43584930fa2 0x640328019000a) (w 0x1ebc21f80968043 0x2c002886b10ce 0xb4c1aa40218042 0x13cc3f985d91726))) (q (q (w 0x3afc1fb83c510d2 0x21cc6c98d130b6a 0x7443c813519aa 0x1cf43c7876f0a8a) (w 0x21c421284d50dfa 0x204c436886b10ce 0x14001886310c2 0x840058a7f0032)) (q (w 0x60118001002a 0x1e040f9400385ca 0x2002c8dd11b6 0xca4000400b8516) (w 0x660898000802b 0x200ec10f0001 0x42c00040218206 0xa617d8000804b))))) (q (w 0x2016c2ff0001 0xbf4000402f8602 0xce19780008063 0x201ac2f50001) (w 0x2fa4000403793ee 0xfe0518000807b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(1,59),(2,76171182126842484416577578),(5,12148170899),(7,1080977164629041184),(8,33),(9,657604719695413264),(10,12953559221),(11,123708950847630),(12,1794203),(13,105563586428961),(14,1269899),(16,1286299),(17,114),(18,1269907),(20,12617924778),(22,12617859226),(23,103366039781530),(24,12617924762),(25,16980123837),(26,12684976283),(27,10402971738),(28,7600707155339020124207),(29,517521504531235639852507652143),(30,16174817453),(31,128657021624367),(36,15033671825),(40,1135039057962623004),(42,132506252337345),(44,103908211294240),(46,76473450479729097831481391),(47,11437274089914821189654),(53,747788326878307762868287037468),(56,16617317566371968456529763497272352790),(60,1053936882281431087),(61,623992812456807693926334660640),(63,1080969473484251200),(64,8855446074959698853920),(65,128655813328993),(69,15101190289),(70,871585958248612607483678826528),(73,1139543212648161425),(76,8855234387083904811055),(82,1396198901371297830),(83,309515236545796537423426199578),(84,16980385937),(85,508960090381475872),(87,6510288950),(94,5755947164180304060476),(95,132505044304017),(97,309519770571207098367086387232),(102,66196326422727008896335919),(106,9298172442926432616593),(111,508942495779250208),(114,123157852856416),(116,1058466322848104595),(121,91282754799957861403934767),(131,432),(132,139104396075233),(138,12885426223),(139,58491143576011162394281212066996215840),(150,129207314800787),(152,1053936882281472047),(160,8633918497493259206703),(168,10335953031),(171,8633923006042299793455),(174,70730425570698803507068954),(175,4362469408),(176,80273610948643),(182,94018043199622),(183,98416089710726),(184,124804368777350),(186,92918531571846),(187,95117554827398),(188,99515601338502),(191,871582331471207806791682801696),(193,70727547518295753483665455),(194,1080970026058645551),(195,76473450475217251531636783),(198,76473192036149335736811567),(200,5387070839943407607837),(204,7083837984920410906638),(209,8855446040868395819055),(215,563013732344275036),(220,1139543212648005808),(223,8670987648019868237959),(229,264949393471234821048244518918),(241,1058452027854921882),(245,9335137998015013806219),(259,139104395567159),(262,1053965465825337440),(276,428),(284,35738154893344),(288,128657894416490),(311,80274080784438),(327,12081062034),(330,9335137998015014060238),(366,14228750536),(369,139102986330258),(385,16107331696),(391,869298094323687600),(398,1441187618913443872),(402,9298240006267967348906),(418,53332488224793),(429,563013181447307293),(439,1139516821147566234),(440,8855301882247194730528),(442,62126769430560),(448,1080925486978555926),(456,12685041810),(475,1531950),(476,139104395993295),(477,16175079644),(483,1823976541990764550),(485,9334899231356983967769),(492,129205166882955),(493,14832836817),(511,102815746965650),(514,8892384605701536342214),(515,16175046861),(523,1695879),(530,413),(571,1585320401323032608),(574,120960977428627),(585,1572921),(588,995415378242396298),(589,53332488683552),(597,856730678146176996341057290266),(598,9335133493863080427692),(605,420),(606,416),(618,424),(619,35737886392352),(624,1558296054712582170),(627,1053941280395296874),(632,517972787932479526),(641,106115490029747),(651,132505379938511),(661,35738154827808),(678,463901001410535438),(683,12987435648586110173216),(685,1085473625149415595),(706,106394770266998495117058080),(721,292764765259038737),(732,463901001343385614),(737,1008926169473171488),(754,11806564761258609205280),(758,1135037413930541228),(774,16980517089),(777,132506990485703),(807,896334482500707629042877595690),(809,57493532858407334707833202927762669594),(812,138553498501209),(820,4612167953620597448730),(825,20605366676720917908702815054700265506),(842,995414278193504406),(850,1711498163213279348),(860,1080987069696835665),(861,1080943082251624495),(872,80273610948632),(875,3547439),(880,106115288662184),(883,3547447),(893,80273610948709),(899,3547457),(901,1932094823784333338),(905,1080944184179867760),(910,1053922586415644778),(914,103366643843242),(923,3514715),(928,3514721),(935,3449191),(949,113254932537383),(1032,13892763793),(1159,1080969473349263407),(1167,15033221209),(1169,131956428636249),(1184,3481959),(1198,8855419025868775497821),(1203,1396151622304153638),(1216,1139543212648317130),(1223,3449143),(1225,1134987379708313724),(1242,3481903),(1245,8634058125023820988551),(1246,113813010702478),(1248,11437499275394888933414),(1254,79167991635984),(1265,14698537099),(1270,1135006073687965820),(1272,1139516821147631770),(1290,139104395731117),(1296,9298212941231439749181),(1299,927821796849270862),(1305,1135030266030686301),(1310,13208332681418425950255),(1313,3416427),(1317,3449203),(1322,114363101986951),(1325,35737819283488),(1330,119852807610407),(1332,123151745228855),(1334,113813010628743),(1343,227),(1362,120410617782426),(1381,132506990543048),(1385,120410080493710),(1389,123153691877472),(1395,1139543212648317098),(1398,14698029195),(1402,122105197422654854925770786),(1405,120410080764051),(1439,11806479192865420607517),(1463,113809789468811),(1464,53332488618016),(1485,120411087610010),(1486,508942495712141344),(1494,96718234826095207838384153),(1504,9298167939323382202428),(1506,102814740168758),(1512,12953452605),(1518,1187975),(1520,8670987648019868237962),(1530,139104395690157),(1531,1085473625619234989),(1534,13892796561),(1538,13651153627726985224245),(1542,1612345298024587305),(1547,103366643761299),(1553,12617998490),(1557,98416425255046),(1563,1163399),(1565,869297543829471378),(1567,1139516821147631786),(1570,5387070839942736633895),(1577,76171182131347188388020378),(1580,123151745146919),(1581,3506368),(1584,13892796551),(1591,8265006121920630620221),(1603,5756032738067560767504),(1606,14832787611),(1607,139104060145844),(1610,9298244509318241452204),(1611,864793943195304000),(1619,1008891537675518010),(1630,1286291),(1632,1532051),(1656,1135030815786868892),(1672,12765628834750780792858),(1691,113813212414094),(1705,138546787524713),(1708,114852565058373786857340957),(1720,846779544618819726),(1724,1135006073687965813),(1739,67707889381477186628796509),(1745,98967590600806),(1772,12953542813),(1794,11806208971389616259089),(1800,132506252443793),(1812,7600923328665922953231),(1813,9298140877039728304144),(1814,118761349890183),(1817,102814740168732),(1824,810742502202245148),(1825,1080962878159519856),(1833,108203104088588605979025455),(1836,9335151511563211907253),(1840,106115422855313),(1841,981883686357368922),(1847,138546787393625),(1861,111230030823565154772009007),(1865,123155772022812),(1882,1080966725309087856),(1887,109412029908202684592807978),(1892,981890277923299383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2020c1e30001 0x305c0004043978a 0x11e6298000808b 0x2025cc3b0001) (w 0x308c000404d86de 0xe0018ca6809f 0x202bcc970001 0x30fc00040619982)) (q (w 0x1965fb800080c7 0x2033ce610001 0x3ad400040699c66 0x1ce6ec800080df) (w 0x203bc1410001 0x55c00040858e4a 0x2461ec8000810f 0x204bc47d0001))) (q (q (w 0xffc000409b9ae2 0x27e4f88000813b 0x2050c1870001 0x63400040a3819a) (w 0x2c61db8000815b 0x2059cafb0001 0x39400040b583d6 0x21a475f88668003)) (q (w 0x15e40d740b790e2 0x140468840b98af6 0xdc3348a268177 0x9400e80ef00d2) (w 0x31632788a08183 0x31e1c8830f051d 0x229a05bc0b710e5 0x225444b87f70cd2)))) (q (q (q (w 0x31bc5e040cb9142 0x45c62c40cd91c6 0x354c72940cf94ca 0x34643c88ff120a) (w 0x27b47318d591c81 0x82c25640d389ce 0x3403c40d7991e 0x28542ad828f0372)) (q (w 0x36026809f0066 0x71c2dd86a50059 0x2b41538e5881b7 0x26d411040ad8302) (w 0x39603680dd89aa 0xb7428b8613085a 0x100c24c849d0466 0x198432e81b909d2))) (q (q (w 0x2d44c081c7006a 0x29fc0588ae70bb6 0x71c0638062816b 0x31e11182250466) (w 0x16e406381c70089 0x72a022c0330326 0x188c606861b050e 0x12ec5258c050b72)) (q (w 0x192073c4d51282 0x7c64a82b9057a 0x263c2a680e70466 0x164c0c984f10976) (w 0x19626a89411ca6 0x2840648503051d 0x19cc27840a18066 0x32410c8a5a8193))))) (q (q (q (q (w 0x7c1e340e78326 0xb244b382b9050e 0x2704073822315ea 0x74c08386e70dae) (w 0x7e0c984f10192 0xe2064c16d0139 0xe60a28143004e 0x15c0378bad0da1)) (q (w 0x39e012801d0086 0xb404d81c701c9 0x1e2072c3050137 0x1dc04e828f0302) (w 0x396072852a81d7 0xbe0b6816f005d 0x3e058800f0101 0xc0a040c1150161))) (q (q (w 0x37c1c040ed86ea 0x37e5b780d90926 0xc1406f80ed005d 0x20400780b106e2) (w 0x15a007c00f18c2 0xbe021806f173a 0x237c4ae89230935 0x64010811506ea)) (q (w 0x3e00880b1001e 0x32402d805315a5 0x1c43f140df813a 0x1c64728831119a) (w 0x17e3b5805f0fb1 0x3b241638ebf0fc9 0x17c03881930572 0x290c08386e7016e)))) (q (q (q (w 0x244064405f897a 0x2cfc1a287d480e3 0x28cc24d86591d26 0x1d0424985850092) (w 0x24608387070452 0x3140a480d900bd 0x27406481c700a6 0x12f452180710162)) (q (w 0x124637405f81be 0x381418e801f0f76 0x226443588db11ba 0x2c402f882711ae) (w 0x18403881070e0e 0x218c2dc889e80bf 0x1b5c11289cd047e 0x524036810701ba))) (q (q (w 0x71c05880e302a2 0x2602f8009013a 0x5244c0842300b9 0x2c40708a7f0126) (w 0x176007800900e2 0x226c44b80c3114d 0x9e44e682b480bf 0x26c018823f06a2)) (q (w 0x1b9c38385e5060a 0x17c44c4031820e 0x21e4061886880bf 0x17c018886d10d6) (w 0x2c407081490112 0x1c407485a90be2 0x318402e800f0012 0x12cc0a4405d8012)))))) (q (q (q (q (q (w 0x26f202fc089017e 0x4c45b7805b80b6 0xc145fa802d00f2 0xb608a805f0bca) (w 0x39411f80310f5d 0x2c44f1808101d6 0x1e9c71583448063 0x124c08a85a30f76)) (q (w 0x1c1c016805f0062 0x17400780b1020e 0x30ac03b40098012 0x162016c0b113c6) (w 0x2440664031847e 0x2400c8021016a 0x194c4504059801e 0x17644c8895112e))) (q (q (w 0x1f943f187cb003d 0x2ec439405f8fbe 0x21ac43387f310d2 0x8e418283ca80f3) (w 0x17e324849300be 0x235c46e801f11b5 0x174324805f104e 0x84114873700f2)) (q (w 0x57202ec0ef0032 0x8402e8a330122 0x2c402c80ef0032 0x2d438e40598012) (w 0x368c053801f1326 0x5d40bc817702c2 0x1a400180570df6 0x3bc00780b10086)))) (q (q (q (w 0x7e0048025003a 0x2d451984770199 0x8a41f784310e82 0xe6469b842f085a) (w 0x8400e801f012a 0x3c02c80090032 0x3e029809c8013 0x1c2004c0110011)) (q (w 0xa3c04f401f80c2 0x2ac5134043815a 0x514519807d0e26 0xdb2000c0490002) (w 0x12a024c2710dc2 0x10c0008aed02da 0x60588009003e 0x1cc0e3808d0009))) (q (q (w 0x10c11487410096 0x7c00080b10012 0x16019804e8003 0x9bc03e8c450571) (w 0x50c0a282bd01b2 0x292021c27106da 0x5244358c5914d2 0x1cc0648053011a)) (q (w 0x1b9c11487410096 0x10c0588009020e 0x41c3738001000a 0x603080090162) (w 0xe2021c0750449 0x2c4000800702a2 0x3045f080828003 0x5dc0b8806313da))))) (q (q (q (q (w 0x5bc0b6817502f2 0x9400e80090006 0x2dc2003c0010032 0x10943b38e8b0a02) (w 0x316403a80c68073 0x1ac01c88b90f76 0x8414a86b902fe 0x8a43a08a7f004a)) (q (w 0x6405881070dae 0x240038bdd0002 0x1eec62c80428073 0x2f840e385571172) (w 0x8400e80391466 0x1b5c114874114fe 0x400c80b1020e 0x21201cc00717ba))) (q (q (w 0x28401980ad01ae 0x28cc2ab815c8087 0x1d045ee80390086 0x3bc00480b10452) (w 0x1c00080190042 0x1aec022817e8003 0x41c06e87410dae 0x71c005800d0452)) (q (w 0xcc026809f0146 0x1e0a4806d1022 0x3740bf85b90d75 0x11c11481c70e82) (w 0x39bc05c80c28017 0x28cc2e185a900f6 0x2b6c06d85b8801b 0x3443588e311b6)))) (q (q (q (w 0x17c453f84250f1e 0x1c53f812d0016 0x3840a4881100da 0x2c4038804100e6) (w 0x1e0008c610012 0x12d2002c0050011 0x2a942a084271736 0x52401f80970166)) (q (w 0xb4039807702de 0x2e63080b113c6 0x2745b7808f00b5 0x360008c610192) (w 0x1aec5b885f91ca5 0x5fc06782230346 0x1b5c11487410606 0x28cc25d874f020e))) (q (q (w 0xe2451e80ae805b 0x10c448f84050ad2 0x12ec3a7849b16e2 0x83403240398482) (w 0x235c43588e311b6 0x524036802d0072 0x3465e80e11466 0x904002800b17fa)) (q (w 0x400480b1000e 0x27b42e281ae800b 0x5c403185bb1af2 0x5d40bc81771b2e) (w 0x74001816f02da 0x2400c80250042 0x18c2db8c8e800f 0x1c2c2e1400b8066))))))) (q (q (q (q (q (w 0xa3c0058a330452 0x10b41e2803b02fa 0x38c1cc8bdd14da 0x240588007012a) (w 0x9401080ef0002 0x10a2003c0050032 0x2dc41c483c50862 0xc6cb818309c2)) (q (w 0x8400e80ef006e 0x641148737004a 0xc04a89ba8007 0x1400e8019000e) (w 0x3aa000c0010162 0x440004003801e 0x8e464387c68003 0x124c08a80058b46))) (q (q (w 0x514013801e800f 0x38400140098286 0x240a181450162 0x5e41a680288007) (w 0x740b7817702da 0x2600180250042 0x740b8816d17c1 0x2e0018019004a)) (q (w 0x64402b400d97ba 0x3e012801d00d2 0x5b400980310051 0x74058805702de) (w 0x30da009c003004a 0x42448784d700fe 0x4c01280010162 0x3400180210036)))) (q (q (q (w 0x38a40cc40138926 0x6c48784d710c6 0x1a00fc4930042 0x3400980210036) (w 0x39a003c0030162 0x36083870717ba 0x7438e80c11325 0x2a40004013804a)) (q (w 0x12ac5ee80c0804f 0x8e47088a2109f2 0x316c39b8011001a 0x8407784930196) (w 0x405880270032 0xb8a006c0070006 0x3444103808709f2 0x1edc3dc87af060a))) (q (q (w 0x2042d182390f82 0x124c62d8737003e 0x1c00c802501de 0x84006801b0162) (w 0x1406540118006 0x64010801b0926 0x1c006801101de 0x612002c0030162)) (q (w 0x2c401980a90c1a 0x2f2003c001000a 0x2140248e43060a 0x5b40ba81791326) (w 0x94010801d006e 0x1403380070006 0x29fc0df400d97ba 0x4600c8185006a))))) (q (q (q (q (w 0x101c29f84971c59 0x641dd80e3191a 0x4400080030042 0x1c058800d0016) (w 0x2422005c003000a 0xc14079835b01a2 0x41c36b818500a2 0x2b2a006c4bb0e9e)) (q (w 0xeec2f6869507b6 0x51c015800d007a 0x2c0098bdd01c6 0x84058800719e2) (w 0xc00280010032 0x1e007802e800b 0x243c005c15f0229 0x1c04a80170036))) (q (q (w 0xc01080b10772 0x612003c0050002 0x1c01983b90152 0x1e00280010162) (w 0x1bc069809917a1 0x8400e817702ea 0x2c4212878f004a 0x2a006c0030032)) (q (w 0x22c48780210036 0x1400180010162 0x2404a8a548017 0x40058457000e) (w 0x29fc1924009800a 0x3540588185006a 0xc0108019000e 0x2e0008009000a)))) (q (q (w 0x400480550009 0x5420b800c801f 0x35400781850016 0x405880070012) (w 0x1400180190042 0x46 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h31 h55 h59 h60 h61 h76 h79 h80 h91 h95 h97 h107 h111 h123 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2522281 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3953,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1089 18),(R u98 Z1932 98),(R Z2884 u55 55)⟩,⟨⟨Z330,Z4055,Z330,Z330⟩,Z1245,Z2117,Z3318⟩,⟨⟨(R u79 Z646 79),Z4158,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1498 u125 125),Z2333,Z3616⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1153 u31 31) u55 55),Z1985,Z2965⟩,⟨⟨Z378,Z4074,Z378,Z378⟩,Z1311,Z2166,Z3384⟩,⟨Z681,Z1519,Z2358,Z3665⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1801 34),Z2670,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4015,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,Z2021,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨(R u65 Z441 65),Z4109,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1397,Z2241,Z3496⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1542,Z2381,Z3762⟩,⟨(R u82 Z1010 82),(R u98 Z1840 98),(R Z2751 u125 125),Z3913⟩⟩,⟨⟨⟨Z275,(R Z4034 u91 91),Z275,Z275⟩,Z1217,Z2054,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z4138 u121 121),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,(R (R (R Z1444 u76 76) u91 91) u124 124),(R Z2300 u61 61),Z3575⟩,⟨Z830,(R Z1631 u31 31),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3816⟩,⟨Z1053,Z1887,Z2787,(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u79 Z335 79),(R Z4059 u115 115),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1254,(R u34 Z2128 34),Z3325⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,Z1502,Z2338,Z3620⟩,⟨Z917,Z1746,Z2604,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1176 u95 95),(R (R Z2005 u111 111) u119 119),Z2971⟩,⟨⟨(R Z400 u80 80),Z4079,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u82 Z1325 82),(R u107 Z2205 107),Z3427⟩,⟨Z691,Z1527,Z2365,Z3686⟩,⟨(R u18 Z974 18),(R u34 Z1812 34),Z2700,Z3896⟩⟩,⟨⟨⟨Z218,Z4019,Z218,Z218⟩,Z1199,Z2031,Z3177⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u60 Z1401 60),(R u107 Z2254 107),Z3521⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1548,Z2435,Z3774⟩,⟨Z1025,Z1855,Z2756,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4040 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1224,Z2060,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z574,Z4143,Z574,Z574⟩,Z1464,Z2311,Z3589⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2499,Z3827⟩,⟨Z1065,Z1898,Z2799,(R (R Z3937 u76 76) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1119 82),Z1958,(R Z2911 u128 128)⟩,⟨⟨Z342,Z4064,Z342,Z342⟩,Z1288,(R u98 Z2145 98),Z3333⟩,⟨(R u79 Z659 79),Z1507,Z2343,Z3637⟩,⟨Z934,(R Z1770 u43 43),(R (R Z2620 u55 55) u59 59),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4005 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),Z2011,Z2990⟩,⟨⟨(R Z405 u80 80),Z4093,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u82 Z1332 82),(R u123 (R u107 Z2212 107) 123),Z3437⟩,⟨Z717,Z1533,Z2370,Z3733⟩,⟨(R u18 Z986 18),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4025,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1205,Z2042,(R Z3199 u61 61)⟩,⟨⟨(R Z484 u2 2),Z4129,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1406,Z2280,Z3539⟩,⟨Z791,Z1617,Z2453,Z3789⟩,⟨Z1038,Z1868,Z2767,(R (R Z3923 u76 76) u91 91)⟩⟩,⟨⟨⟨Z306,(R (R Z4044 u91 91) u115 115),Z306,Z306⟩,Z1228,Z2074,(R u63 Z3268 63)⟩,⟨⟨Z624,(R Z4147 u121 121),Z624,Z624⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3831⟩,⟨Z1074,Z1905,Z2859,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1132,(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z346 79),Z4070,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u18 Z1299 18),(R u98 Z2157 98),Z3341⟩,⟨Z671,Z1512,Z2351,Z3644⟩,⟨Z940,(R u107 Z1790 107),(R u60 Z2655 60),Z3880⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4009,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1186,Z2017,(R u60 Z3085 60)⟩,⟨⟨(R u1 Z423 1),Z4105,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1366 u31 31) u59 59),(R u60 Z2235 60),Z3489⟩,⟨(R Z721 u80 80),Z1538,Z2377,Z3745⟩,⟨(R u82 Z1000 82),(R u98 Z1836 98),(R (R Z2747 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4029,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1213,Z2046,Z3223⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,(R u60 Z1412 60),Z2287,Z3546⟩,⟨Z795,Z1626,Z2460,Z3805⟩,⟨Z1046,Z1877,Z2779,(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z319,(R Z4049 u91 91),Z319,Z319⟩,Z1235,(R u107 Z2091 107),(R u63 Z3272 63)⟩,⟨⟨Z628,(R Z4153 u115 115),Z628,Z628⟩,(R Z1494 u95 95),Z2329,Z3604⟩,⟨(R u82 Z903 82),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨(R u18 Z1081 18),(R u34 Z1916 34),Z2878,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3954,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1093 18),(R u98 Z1936 98),Z2897⟩,⟨⟨(R u79 Z331 79),Z4056,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1247,(R u34 Z2119 34),Z3319⟩,⟨⟨(R u79 Z647 79),(R Z4159 u121 121),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z1499 u95 95) u125 125),Z2335,Z3617⟩,⟨(R u82 Z912 82),(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1154 u31 31) u55 55),Z1988,(R u60 Z2966 60)⟩,⟨⟨Z382,Z4075,Z382,Z382⟩,(R u82 Z1316 82),(R u107 Z2198 107),Z3392⟩,⟨Z684,Z1520,Z2359,Z3670⟩,⟨Z970,(R u34 Z1802 34),Z2692,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4016,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,Z2025,(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨(R u65 Z443 65),Z4110,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u60 Z1398 60),(R u60 Z2242 60),Z3498⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1545,(R u63 Z2385 63),Z3763⟩,⟨(R u82 Z1011 82),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨Z277,(R Z4035 u91 91),Z277,Z277⟩,Z1218,Z2055,(R Z3228 u125 125)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4140,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,(R (R (R Z1445 u76 76) u91 91) u124 124),(R Z2302 u61 61),Z3577⟩,⟨(R u18 (R u1 Z833 1) 18),Z1632,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3817⟩,⟨Z1058,Z1892,Z2788,(R (R Z3934 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z336,Z4060,Z336,Z336⟩,Z1267,(R u34 Z2131 34),Z3327⟩,⟨⟨(R u79 Z656 79),(R Z4166 u121 121),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1503,Z2339,Z3632⟩,⟨Z922,Z1752,(R (R Z2615 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),Z2972⟩,⟨⟨(R Z401 u80 80),Z4085,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u82 Z1328 82),(R u123 (R u107 Z2206 107) 123),Z3428⟩,⟨Z694,Z1528,Z2367,Z3697⟩,⟨(R u18 Z981 18),(R u34 Z1813 34),Z2707,Z3899⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1200,Z2039,Z3195⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1402,(R (R Z2275 u76 76) u124 124),Z3524⟩,⟨Z788,Z1551,Z2446,Z3784⟩,⟨Z1027,Z1862,Z2757,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4041 u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1225,Z2063,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z588,Z4144,Z588,Z588⟩,(R (R Z1469 u31 31) u61 61),Z2320,Z3591⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2511,Z3828⟩,⟨Z1069,(R Z1900 u97 97),Z2802,(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3983 u91 91),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1120 82),Z1959,Z2920⟩,⟨⟨(R u79 Z343 79),Z4065,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3335⟩,⟨(R u79 Z660 79),Z1508,Z2344,Z3639⟩,⟨Z935,(R u107 Z1777 107),Z2647,Z3875⟩⟩,⟨⟨⟨Z139,(R Z4006 u115 115),Z139,Z139⟩,Z1182,Z2013,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,(R u82 Z1334 82),(R u123 (R u107 Z2216 107) 123),Z3456⟩,⟨(R Z718 u80 80),Z1534,Z2371,Z3735⟩,⟨Z995,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4026,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1210,Z2043,(R Z3200 u61 61)⟩,⟨⟨Z491,(R Z4130 u121 121),Z491,Z491⟩,(R u60 Z1407 60),Z2281,Z3540⟩,⟨Z792,Z1618,Z2456,Z3794⟩,⟨Z1039,Z1872,Z2768,(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z307,(R Z4045 u91 91),Z307,Z307⟩,Z1229,Z2083,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z625,(R Z4148 u121 121),Z625,Z625⟩,Z1479,(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1666 1) 34),Z2541,Z3833⟩,⟨Z1075,(R u34 Z1906 34),Z2871,(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3987,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1135,(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z349,Z4071,Z349,Z349⟩,(R u18 Z1302 18),(R u98 Z2158 98),Z3368⟩,⟨Z672,Z1513,Z2354,Z3647⟩,⟨Z941,(R (R Z1795 u97 97) u115 115),(R u60 Z2656 60),Z3881⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4010,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1187,Z2018,(R u60 Z3086 60)⟩,⟨⟨(R u1 Z426 1),Z4106,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1367 u31 31) u59 59),Z2236,Z3491⟩,⟨Z722,Z1539,Z2378,Z3756⟩,⟨(R u82 Z1007 82),(R u98 Z1837 98),(R (R Z2748 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4030,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1214,Z2047,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z515,(R Z4135 u115 115),Z515,Z515⟩,(R u60 Z1413 60),Z2294,Z3566⟩,⟨Z796,(R Z1628 u31 31),Z2472,Z3806⟩,⟨Z1048,Z1880,Z2781,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4050,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1236,(R u107 Z2094 107),(R u63 Z3273 63)⟩,⟨⟨Z637,(R Z4154 u115 115),Z637,Z637⟩,(R (R Z1495 u95 95) u125 125),Z2330,Z3613⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R u18 Z1083 18),(R u34 Z1917 34),(R Z2880 u55 55),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3955 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),(R u98 Z1937 98),Z2898⟩,⟨⟨Z333,Z4057,Z333,Z333⟩,Z1248,(R u34 Z2122 34),Z3320⟩,⟨⟨(R u79 Z648 79),Z4161,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1500,Z2336,Z3618⟩,⟨(R u82 Z914 82),(R u98 Z1742 98),Z2597,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1155 u31 31) u55 55),Z1991,(R u60 Z2968 60)⟩,⟨⟨Z389,(R Z4076 u121 121),Z389,Z389⟩,(R u82 Z1319 82),(R u123 (R u107 Z2199 107) 123),Z3397⟩,⟨Z687,Z1521,Z2361,Z3680⟩,⟨(R u18 Z971 18),(R u34 Z1810 34),(R (R Z2695 u115 115) u124 124),Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4017 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,Z2028,(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨(R u65 Z446 65),(R Z4111 u121 121),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1399,(R u60 Z2243 60),Z3515⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1546,(R u63 Z2390 63),Z3765⟩,⟨(R u82 Z1012 82),Z1852,Z2753,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z282,(R Z4036 u91 91),Z282,Z282⟩,Z1222,Z2057,(R Z3229 u128 128)⟩,⟨⟨Z571,(R Z4141 u115 115),Z571,Z571⟩,Z1447,Z2307,Z3578⟩,⟨(R u18 (R u1 Z836 1) 18),Z1643,(R (R Z2487 u80 80) u128 128),Z3823⟩,⟨Z1063,Z1893,Z2793,(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3960,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4061,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1283 u91 91) u121 121),(R u34 Z2132 34),Z3328⟩,⟨(R u79 Z657 79),Z1504,Z2341,Z3633⟩,⟨Z924,Z1765,(R (R Z2616 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),(R u60 Z2977 60)⟩,⟨⟨(R Z403 u80 80),Z4088,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1329 82),(R u123 (R u107 Z2210 107) 123),Z3432⟩,⟨Z695,Z1529,Z2368,Z3703⟩,⟨(R u18 Z983 18),(R u34 Z1814 34),Z2710,Z3900⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4022,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1201,Z2040,Z3196⟩,⟨⟨(R u65 Z452 65),(R Z4127 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u60 Z1403 60),Z2276,Z3536⟩,⟨Z789,Z1552,Z2448,Z3786⟩,⟨Z1032,Z1866,Z2761,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z300,(R Z4042 u91 91),Z300,Z300⟩,Z1226,Z2064,(R u63 Z3266 63)⟩,⟨⟨Z590,Z4145,Z590,Z590⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2512,Z3829⟩,⟨Z1070,(R Z1901 u97 97),Z2804,Z3941⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3984 u91 91),Z88,Z88⟩,Z1129,Z1965,Z2922⟩,⟨⟨(R u79 Z344 79),Z4067,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3337⟩,⟨Z663,Z1509,Z2345,Z3641⟩,⟨Z936,Z1779,(R u60 Z2652 60),Z3876⟩⟩,⟨⟨⟨Z158,Z4007,Z158,Z158⟩,Z1184,Z2014,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R u1 Z420 1),(R Z4097 u121 121),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1363 u31 31) u59 59),(R (R u107 Z2218 107) u111 111),Z3471⟩,⟨(R Z719 u80 80),Z1535,Z2374,Z3738⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4027,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1211,Z2044,(R Z3201 u61 61)⟩,⟨⟨Z492,Z4132,Z492,Z492⟩,(R u60 Z1410 60),Z2283,Z3542⟩,⟨Z793,Z1620,Z2458,Z3801⟩,⟨Z1043,Z1874,Z2776,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z310,(R Z4046 u91 91),Z310,Z310⟩,Z1231,(R Z2086 u43 43),(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨Z626,Z4151,Z626,Z626⟩,Z1481,(R Z2327 u125 125),Z3601⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z1076,(R u34 Z1910 34),Z2872,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3988,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1141,(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3372⟩,⟨Z675,Z1515,Z2356,Z3649⟩,⟨Z949,Z1799,(R u60 Z2664 60),Z3882⟩⟩,⟨⟨⟨Z194,(R Z4011 u121 121),Z194,Z194⟩,Z1188,Z2019,(R u60 Z3087 60)⟩,⟨⟨(R u65 Z434 65),Z4107,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1394,(R u60 Z2239 60),Z3493⟩,⟨(R Z723 u80 80),Z1540,Z2379,Z3758⟩,⟨(R u82 Z1008 82),(R u98 Z1838 98),(R Z2749 u119 119),Z3911⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4031 u121 121),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1215,Z2051,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z520,Z4136,Z520,Z520⟩,(R u60 Z1414 60),(R Z2297 u61 61),Z3572⟩,⟨Z797,(R Z1629 u31 31),(R (R Z2482 u111 111) u128 128),Z3810⟩,⟨Z1051,Z1881,Z2782,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4051,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1239,(R u107 Z2103 107),(R u63 Z3274 63)⟩,⟨⟨Z638,(R (R Z4155 u115 115) u121 121),Z638,Z638⟩,(R (R Z1496 u95 95) u125 125),Z2331,Z3614⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R u18 Z1087 18),(R u34 Z1918 34),(R Z2881 u55 55),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R u98 Z1942 98),Z2901⟩,⟨⟨(R u79 Z334 79),Z4058,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1251,(R u34 Z2125 34),Z3324⟩,⟨⟨Z653,(R Z4162 u121 121),Z653,Z653⟩,Z1501,Z2337,Z3619⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,Z3862⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,Z1997,(R u60 Z2969 60)⟩,⟨⟨Z395,Z4078,Z395,Z395⟩,(R u82 Z1323 82),(R u123 (R u107 Z2204 107) 123),Z3417⟩,⟨Z690,Z1525,Z2363,Z3684⟩,⟨(R u18 Z972 18),(R u34 Z1811 34),(R (R Z2697 u115 115) u124 124),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4018,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1198,Z2030,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨(R u65 Z447 65),Z4113,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1400,(R u107 Z2250 107),Z3517⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1547,(R u63 Z2396 63),Z3773⟩,⟨Z1023,Z1854,Z2755,Z3917⟩⟩,⟨⟨⟨Z287,(R Z4038 u91 91),Z287,Z287⟩,Z1223,Z2059,(R u63 Z3235 63)⟩,⟨⟨Z572,(R Z4142 u115 115),Z572,Z572⟩,Z1452,Z2309,Z3579⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1654 u95 95) u128 128),Z2488,Z3826⟩,⟨Z1064,Z1894,Z2794,(R Z3936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3981,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u79 Z341 79),(R Z4062 u121 121),(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1285 u91 91) u121 121),(R u34 Z2134 34),Z3331⟩,⟨(R u79 Z658 79),Z1506,Z2342,Z3635⟩,⟨Z926,(R Z1768 u43 43),(R (R Z2619 u55 55) u59 59),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),(R u60 Z2978 60)⟩,⟨⟨(R Z404 u80 80),(R Z4091 u115 115),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u82 Z1331 82),(R u107 Z2211 107),Z3434⟩,⟨Z707,Z1530,Z2369,Z3704⟩,⟨(R u18 Z985 18),(R u34 Z1815 34),(R (R Z2721 u55 55) u61 61),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4024,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1202,Z2041,(R Z3198 u61 61)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R u60 Z1404 60),Z2278,Z3538⟩,⟨Z790,Z1606,Z2450,Z3787⟩,⟨Z1037,Z1867,Z2762,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z303,(R Z4043 u91 91),Z303,Z303⟩,Z1227,Z2070,(R u63 Z3267 63)⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,(R (R Z1471 u31 31) u61 61),(R Z2324 u111 111),Z3594⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1658 u80 80) u128 128),Z2513,Z3830⟩,⟨Z1072,(R Z1903 u97 97),Z2805,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1130,Z1969,Z2932⟩,⟨⟨Z345,Z4069,Z345,Z345⟩,(R u18 Z1297 18),(R u98 Z2154 98),Z3339⟩,⟨Z669,Z1510,Z2348,Z3642⟩,⟨Z937,(R u107 Z1781 107),Z2653,Z3879⟩⟩,⟨⟨⟨Z174,Z4008,Z174,Z174⟩,Z1185,Z2016,(R Z3017 u124 124)⟩,⟨⟨(R u1 Z421 1),Z4104,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1364 u31 31) u59 59),Z2223,Z3488⟩,⟨(R Z720 u80 80),Z1536,Z2375,Z3739⟩,⟨(R u82 Z998 82),(R u98 Z1829 98),Z2736,Z3906⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4028 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,Z2045,Z3222⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4133,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1411,Z2285,Z3543⟩,⟨Z794,Z1623,Z2459,Z3803⟩,⟨Z1044,Z1875,Z2778,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z316,(R (R Z4047 u91 91) u121 121),Z316,Z316⟩,Z1234,(R Z2088 u43 43),(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨Z627,Z4152,Z627,Z627⟩,Z1490,(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R u18 Z1077 18),(R u34 Z1911 34),Z2875,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3993,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z374,(R Z4073 u115 115),Z374,Z374⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3380⟩,⟨Z678,Z1516,Z2357,Z3661⟩,⟨(R (R Z965 u91 91) u115 115),(R u34 Z1800 34),(R u60 Z2665 60),Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4012 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1190,Z2020,(R u60 Z3091 60)⟩,⟨⟨(R u65 Z437 65),(R Z4108 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1395,(R u60 Z2240 60),Z3495⟩,⟨(R u79 Z761 79),Z1541,Z2380,Z3760⟩,⟨(R u82 Z1009 82),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4033,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1216,Z2052,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R Z534 u15 15) u43 43),Z4137,(R (R Z534 u15 15) u43 43),(R (R Z534 u15 15) u43 43)⟩,(R (R (R Z1443 u76 76) u91 91) u124 124),(R Z2299 u61 61),Z3574⟩,⟨(R Z801 u15 15),(R Z1630 u31 31),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3813⟩,⟨Z1052,Z1886,Z2783,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z329,Z4053,Z329,Z329⟩,Z1242,(R (R Z2115 u97 97) u121 121),Z3317⟩,⟨⟨(R u79 Z645 79),(R Z4157 u115 115),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1497 u95 95) u125 125),Z2332,Z3615⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨(R u18 Z1088 18),(R u34 Z1922 34),(R Z2883 u55 55),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
