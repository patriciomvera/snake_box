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
private def s1871700 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 103366643826858) (lf 108807456308923179341512744) (lf 11677769774)) (node (lf 114910844559503) (lf 14564270279) (lf 134706483601589) (lf 15369764960)) (node (lf 10335993998) (lf 123709085524113) (lf 3359055) (lf 10335993998)) (node (lf 1433647) (lf 120960977617098) (lf 3539325) (lf 1433647))) (node (node (lf 11208417415) (lf 139100906021037) (lf 129207784521898) (lf 15435874358)) (node (lf 29139004497941) (lf 129207314768011) (lf 1711436585662906428) (lf 29139004497941)) (node (lf 1482921) (lf 133605361377491) (lf 3490139) (lf 1482921)) (node (lf 97318524526737) (lf 139103053766869) (lf 10469212184) (lf 97318524526737))) (node (node (lf 11476885643) (lf 106115490054320) (lf 9298240007367613317292) (lf 133053390143546)) (node (lf 1269787) (lf 14832738445) (lf 3514795) (lf 1269787)) (node (lf 3825606697) (lf 1761367) (lf 3506535) (lf 3825606697)) (node (lf 133603213598867) (lf 123709823844560) (lf 102265050841116) (lf 133603213598867))) (node (node (lf 113809185431687) (lf 47834058006599) (lf 1666395641519816754) (lf 15369617486)) (node (lf 33537319477275) (lf 62127843434569) (lf 3309861) (lf 33537319477275)) (node (lf 129204361715851) (lf 5973385241) (lf 3309941) (lf 129204361715851)) (node (lf 3691307031) (lf 1908965) (lf 14630469667) (lf 3691307031)))) (node (node (node (lf 1204363) (lf 1548349) (lf 1049465172316979368) (lf 131953073193006)) (node (lf 936845489248256136) (lf 15638143177) (lf 1990887) (lf 15704342629)) (node (lf 53328528777233) (lf 8855446076609906933904) (lf 3490127) (lf 53328528777233)) (node (lf 96218744414351) (lf 120410617757850) (lf 10939924496) (lf 96218744414351))) (node (node (lf 22541666230281) (lf 106115557073053) (lf 68726792478765) (lf 16912449590)) (node (lf 117110136348821) (lf 1053962173398212746) (lf 139104597409980) (lf 117110136348821)) (node (lf 1876149) (lf 1744981) (lf 3408225) (lf 1876149)) (node (lf 106114751783057) (lf 123709890928797) (lf 12482723864) (lf 106114751783057))) (node (node (lf 24740957921293) (lf 614467) (lf 1657386792527921200) (lf 119859653066816)) (node (lf 10537361555) (lf 1504246261309063238) (lf 3457297) (lf 10537361555)) (node (lf 11342766217) (lf 14564384979) (lf 3244397) (lf 11342766217)) (node (lf 1482805) (lf 1859683) (lf 15369207836) (lf 1482805))) (node (node (lf 13892706443) (lf 47834057990151) (lf 16309313715) (lf 138552290541646)) (node (lf 85837127663781805736280076) (lf 62127843434513) (lf 3522875) (lf 85837127663781805736280076)) (node (lf 8633913990596238000266) (lf 123709622509769) (lf 3424633) (lf 8633913990596238000266)) (node (lf 4362543129) (lf 1612345848116297798) (lf 15704342563) (lf 4362543129)))) (node (node (node (lf 1105927) (lf 68723570745373) (lf 1630361895557480490) (lf 12885426230)) (node (lf 10134659219) (lf 50033081294923) (lf 7852597305) (lf 138553901154406)) (node (lf 811043) (lf 63227757764691) (lf 3408215) (lf 811043)) (node (lf 96768768655502) (lf 51133398294557) (lf 105562780467216) (lf 96768768655502))) (node (node (lf 5033271307) (lf 9298023808193998979228) (lf 139104396091627) (lf 117660227125306)) (node (lf 10256632912558071889926) (lf 100344827939109294114947084) (lf 3162371) (lf 10256632912558071889926)) (node (lf 88859811120682653817520134) (lf 14564368595) (lf 3514795) (lf 88859811120682653817520134)) (node (lf 132504104607917) (lf 8265136760400524181660) (lf 15033171992) (lf 132504104607917))) (node (node (lf 1171471) (lf 1679561) (lf 132506990739664) (lf 128655746220096)) (node (lf 120407060603027) (lf 114912858300559) (lf 3408153) (lf 120407060603027)) (node (lf 15637881001) (lf 1777753) (lf 3441009) (lf 15637881001)) (node (lf 12685090997) (lf 1053968771944571042) (lf 11677319203) (lf 12685090997))) (node (node (lf 13892968591) (lf 127008023109831) (lf 7852679253) (lf 123159932829786)) (node (lf 990895282651873428) (lf 123709085573325) (lf 3227973) (lf 990895282651873428)) (node (lf 12684992683) (lf 1794139) (lf 3539321) (lf 12684992683)) (node (lf 12886417576) (lf 15504007367) (lf 11677384750) (lf 12886417576)))) (node (node (node (lf 11208302727) (lf 139101174472891) (lf 129207851638955) (lf 14630469686)) (node (lf 12013756563) (lf 99740291233316286277107722) (lf 206715166064696) (lf 12013756563)) (node (lf 1859747) (lf 50033618214931) (lf 3359067) (lf 1859747)) (node (lf 62125695688721) (lf 68725718556701) (lf 123154966773776) (lf 62125695688721))) (node (node (lf 13624254603) (lf 483383) (lf 139104127639725) (lf 15369453626)) (node (lf 31338296188951) (lf 14832771277) (lf 3326211) (lf 31338296188951)) (node (lf 783718705347707014) (lf 16443449557) (lf 3359079) (lf 783718705347707014)) (node (lf 8855234388183685070992) (lf 1585320401323098144) (lf 16912449560) (lf 8855234388183685070992))) (node (node (lf 9731956875) (lf 1876173) (lf 1990771) (lf 14630469699)) (node (lf 14698111115) (lf 113813011087502) (lf 3391773) (lf 14698111115)) (node (lf 129204361732267) (lf 53332287348761) (lf 3539313) (lf 129204361732267)) (node (lf 9002857885867424759956) (lf 860261) (lf 12482723875) (lf 9002857885867424759956))) (node (node (lf 82209907429036952849072140) (lf 7047028807) (lf 8389566517) (lf 128657491050586)) (node (lf 10403111055) (lf 123709085573265) (lf 3162443) (lf 10403111055)) (node (lf 11879686285) (lf 1558296054712582170) (lf 3416479) (lf 11879686285)) (node (lf 103916399648923) (lf 62129454243913) (lf 113261375242286) (lf 103916399648923))))) (node (node (node (node (lf 1138823) (lf 103366643826842) (lf 132506789404873) (lf 15369355310)) (node (lf 792713258540826760) (lf 14564335817) (lf 1135041812513980596) (lf 128657893703776)) (node (lf 18143888220177) (lf 132506252353681) (lf 3408207) (lf 18143888220177)) (node (lf 11142049619144025096206) (lf 120960977617050) (lf 3383707) (lf 11142049619144025096206))) (node (node (lf 13355901063) (lf 139100906021021) (lf 1941613) (lf 15704342582)) (node (lf 46731190542357) (lf 981897982156300426) (lf 1711436585126035516) (lf 46731190542357)) (node (lf 1876137) (lf 133605361344659) (lf 3539291) (lf 1876137)) (node (lf 106114751783081) (lf 121510733455517) (lf 1335320) (lf 106114751783081))) (node (node (lf 13624369291) (lf 12953551032) (lf 1974385) (lf 138550948364346)) (node (lf 50029725442067) (lf 1695823) (lf 3547567) (lf 50029725442067)) (node (lf 7046766601) (lf 1540279456911474758) (lf 3178857) (lf 7046766601)) (node (lf 837768498751226002) (lf 15101296856) (lf 105563585773596) (lf 837768498751226002))) (node (node (lf 11745239183) (lf 56630151028807) (lf 1666395641519685682) (lf 126457662455886)) (node (lf 85835946946058649289785356) (lf 44535523123217) (lf 3326245) (lf 85835946946058649289785356)) (node (lf 129205167022219) (lf 6510288921) (lf 3252619) (lf 129205167022219)) (node (lf 1515577) (lf 1941733) (lf 14631067738) (lf 1515577)))) (node (node (node (lf 1335435) (lf 33539064438813) (lf 1080992018976014504) (lf 133052584837166)) (node (lf 1204243) (lf 14564270217) (lf 1990871) (lf 15705350250)) (node (lf 53328528744465) (lf 8855446076609772716176) (lf 3539279) (lf 53328528744465)) (node (lf 792729753094504590) (lf 1810525) (lf 95667175669776) (lf 792729753094504590))) (node (node (lf 40133852274697) (lf 139101174472877) (lf 68727060930637) (lf 105565599039546)) (node (lf 1237015) (lf 1679437) (lf 139104597278908) (lf 1237015)) (node (lf 1026919682631073954) (lf 5704933397) (lf 3440993) (lf 1026919682631073954)) (node (lf 132504104607919) (lf 139103322218701) (lf 12885426200) (lf 132504104607919))) (node (node (lf 42333143965709) (lf 680003) (lf 1657386792527724592) (lf 123158187999296)) (node (lf 10537361547) (lf 1504246261309063182) (lf 3490065) (lf 10537361547)) (node (lf 12416589993) (lf 14564384919) (lf 3285391) (lf 12416589993)) (node (lf 7852204085) (lf 63229100089443) (lf 128653330300956) (lf 7852204085))) (node (node (lf 11745222791) (lf 56630151012359) (lf 1099011914909499570) (lf 119861129461846)) (node (lf 121508719730843) (lf 62128917192781) (lf 3350935) (lf 121508719730843)) (node (lf 7315267629) (lf 123159866687700) (lf 3449251) (lf 7315267629)) (node (lf 3825541145) (lf 1612345848116297766) (lf 15704809578) (lf 3825541145)))) (node (node (node (lf 1543626759) (lf 106115557187765) (lf 130307900334283) (lf 548918)) (node (lf 10403111059) (lf 58829979639883) (lf 206715971502168) (lf 131957099724906)) (node (lf 1368227) (lf 47834460741651) (lf 3424599) (lf 1368227)) (node (lf 96218677297294) (lf 51133398229021) (lf 113259361976336) (lf 96218677297294))) (node (node (lf 5033287691) (lf 532539) (lf 132507057873101) (lf 119859250413626)) (node (lf 14429642899) (lf 14027432139) (lf 3187075) (lf 14429642899)) (node (lf 96218610196615) (lf 14832804051) (lf 3539297) (lf 96218610196615)) (node (lf 106114751733905) (lf 9298154428528259072156) (lf 1875992) (lf 106114751733905))) (node (node (lf 43431850270731) (lf 1745097) (lf 132506990739632) (lf 131954281152576)) (node (lf 12550627475) (lf 114363102478534) (lf 3473689) (lf 12550627475)) (node (lf 8560118009301034123400) (lf 5973401685) (lf 3457393) (lf 8560118009301034123400)) (node (lf 12416622741) (lf 1089997568963535010) (lf 11678277678) (lf 12416622741))) (node (node (lf 7600842263877932630150) (lf 963883583378350214) (lf 7852679221) (lf 14630559834)) (node (lf 990895282651873420) (lf 132505178595533) (lf 3293509) (lf 990895282651873420)) (node (lf 11611234445) (lf 51133398278219) (lf 3187075) (lf 11611234445)) (node (lf 1531963) (lf 1044962122311188646) (lf 102266258800686) (lf 1531963)))) (node (node (node (lf 10134610055) (lf 103916399665309) (lf 129758144512202) (lf 15033172022)) (node (lf 14161240211) (lf 129206509478091) (lf 2072701) (lf 14161240211)) (node (lf 10773348927599370633250) (lf 63228026183699) (lf 3391835) (lf 10773348927599370633250)) (node (lf 62125695672337) (lf 123709890978005) (lf 15369109520) (lf 62125695672337))) (node (node (lf 10403045515) (lf 483375) (lf 139104396091597) (lf 126456320278586)) (node (lf 84628054144109948558278664) (lf 15906513101) (lf 3350935) (lf 84628054144109948558278664)) (node (lf 1035920284480454790) (lf 14564368533) (lf 3408231) (lf 1035920284480454790)) (node (lf 1466419) (lf 1585320401323032608) (lf 10940022812) (lf 1466419))) (node (node (lf 96216999387275) (lf 1876181) (lf 64329148555347) (lf 117661569302606)) (node (lf 14698373275) (lf 1712209) (lf 3440925) (lf 14698373275)) (node (lf 129205167038635) (lf 5973401673) (lf 3359091) (lf 129205167038635)) (node (lf 3825655859) (lf 893029) (lf 12483584058) (lf 3825655859))) (node (node (lf 82209907429036952849072136) (lf 4899528713) (lf 112434676543674628493180980) (lf 131956025983066)) (node (lf 1261718) (lf 132506252353741) (lf 3342667) (lf 1261718)) (node (lf 15906250925) (lf 1558295504352788506) (lf 3441021) (lf 15906250925)) (node (lf 103916399583387) (lf 7047274569) (lf 117659421818926) (lf 103916399583387))))) (node (node (node (node (lf 1204359) (lf 103366643761306) (lf 132506789159081) (lf 126455514972206)) (node (lf 936828446616682632) (lf 15638077641) (lf 1103514964915290292) (lf 131956428636256)) (node (lf 35736342732825) (lf 8855378520966094717072) (lf 3440975) (lf 35736342732825)) (node (lf 97318524510351) (lf 120960977551514) (lf 9663873040) (lf 97318524510351))) (node (node (lf 13356032135) (lf 106115557138589) (lf 68727060930667) (lf 16107044918)) (node (lf 99516339626131) (lf 1053955576194228362) (lf 139104664395965) (lf 99516339626131)) (node (lf 1482925) (lf 981902380739747986) (lf 3318163) (lf 1482925)) (node (lf 97318524493969) (lf 139103053766861) (lf 11677319192) (lf 97318524493969))) (node (node (lf 13624500363) (lf 12953551024) (lf 62129722695729) (lf 113262583201856)) (node (lf 50029725442059) (lf 44535523139655) (lf 3383707) (lf 50029725442059)) (node (lf 11879653543) (lf 1540279456911474710) (lf 3359083) (lf 11879653543)) (node (lf 1089970077883973778) (lf 15101296848) (lf 119857237147676) (lf 1089970077883973778))) (node (node (lf 13892722831) (lf 56630687899719) (lf 16443662563) (lf 128656685744206)) (node (lf 85837127537679366701088780) (lf 62128917192783) (lf 3162407) (lf 85837127537679366701088780)) (node (lf 6862972516324592599178) (lf 5973286937) (lf 3375481) (lf 6862972516324592599178)) (node (lf 4362543159) (lf 2007269) (lf 15033720928) (lf 4362543159)))) (node (node (node (lf 1335443) (lf 68723570860061) (lf 1925227) (lf 138550143057966)) (node (lf 5570207763) (lf 8560262142083443769480) (lf 1892567) (lf 16913309820)) (node (lf 53330676293657) (lf 1728595) (lf 3391829) (lf 53330676293657)) (node (lf 96768768688294) (lf 68725987057755) (lf 9664118800) (lf 96768768688294))) (node (node (lf 109962438189190) (lf 139101174472861) (lf 68727060930605) (lf 12482797626)) (node (lf 47830433718291) (lf 5436448843) (lf 139104060407996) (lf 47830433718291)) (node (lf 1368103) (lf 7852433429) (lf 3473761) (lf 1368103)) (node (lf 132503030849681) (lf 123709890863261) (lf 13825064984) (lf 132503030849681))) (node (node (lf 918828891648401546) (lf 811075) (lf 1657386792259289136) (lf 15369502784)) (node (lf 12550643867) (lf 1504246261309030414) (lf 3522833) (lf 12550643867)) (node (lf 15637815465) (lf 14430036119) (lf 3375473) (lf 15637815465)) (node (lf 12416622771) (lf 106994141370980030466244642) (lf 131951865233436) (lf 12416622771))) (node (node (lf 13892706439) (lf 56630687883271) (lf 2007157) (lf 128657222615126)) (node (lf 846763051944411276) (lf 62128917192777) (lf 3547567) (lf 846763051944411276)) (node (lf 7315234829) (lf 119311374647496) (lf 3473785) (lf 7315234829)) (node (lf 12886417588) (lf 1612345848116068390) (lf 16107462768) (lf 12886417588)))) (node (node (node (lf 2617434119) (lf 106115557187757) (lf 130307900334251) (lf 13825065014)) (node (lf 12013723795) (lf 50033081278475) (lf 206715971502136) (lf 133056611369066)) (node (lf 1400995) (lf 63228026200147) (lf 3473751) (lf 1400995)) (node (lf 1450033) (lf 68725718605853) (lf 117657408552976) (lf 1450033))) (node (node (lf 5033385995) (lf 532535) (lf 132507057873069) (lf 123157785346106)) (node (lf 14429642887) (lf 14832738507) (lf 3260675) (lf 14429642887)) (node (lf 127005338443943) (lf 14295916693) (lf 3162467) (lf 127005338443943)) (node (lf 132504104607913) (lf 1843297) (lf 15704342552) (lf 132504104607913))) (node (node (lf 43431850270727) (lf 1876169) (lf 132506990543024) (lf 133053792796736)) (node (lf 14698111123) (lf 114363102478478) (lf 3522841) (lf 14698111123)) (node (lf 1400875) (lf 48934106603545) (lf 3482023) (lf 1400875)) (node (lf 16443187381) (lf 1089999767986790562) (lf 442403) (lf 16443187381))) (node (node (lf 1187857) (lf 1035945575462789254) (lf 68727329415253) (lf 15369715802)) (node (lf 8117414155484147122316) (lf 123709085573321) (lf 3342661) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 1558296054712647754) (lf 3375485) (lf 15906218155)) (node (lf 11584825526706189451290) (lf 1908841) (lf 105564793733166) (lf 11584825526706189451290)))) (node (node (node (lf 11208351879) (lf 139100906021045) (lf 129758144512170) (lf 827446)) (node (lf 1220629) (lf 129207314800843) (lf 1711436585663037532) (lf 1220629)) (node (lf 1417379) (lf 133605361361107) (lf 3440987) (lf 1417379)) (node (lf 62126769446929) (lf 139103322218715) (lf 128652524994576) (lf 62126769446929))) (node (node (lf 11476787339) (lf 450607) (lf 8855504637150434525356) (lf 128655343566906)) (node (lf 84628054252200188107210772) (lf 14027432077) (lf 3449251) (lf 84628054252200188107210772)) (node (lf 1384489) (lf 16443482325) (lf 3424615) (lf 1384489)) (node (lf 102816485367955) (lf 1585320401054597152) (lf 95667980976156) (lf 102816485367955))) (node (node (lf 9731956871) (lf 125358554317000) (lf 64329148424243) (lf 119860592590926)) (node (lf 120409073868947) (lf 62127843434573) (lf 3522845) (lf 120409073868947)) (node (lf 102816082649227) (lf 5973401625) (lf 3424627) (lf 102816082649227)) (node (lf 3825655847) (lf 958565) (lf 12886237248) (lf 3825655847))) (node (node (lf 82209907429036952849055752) (lf 99135754527527676485877768) (lf 139104664576213) (lf 133055537627226)) (node (lf 1261710) (lf 123709085556881) (lf 3375437) (lf 1261710)) (node (lf 12684992653) (lf 121510733439131) (lf 3473789) (lf 12684992653)) (node (lf 102816351084699) (lf 7584161865) (lf 119858445107246) (lf 102816351084699))))) (node (node (node (node (lf 1335431) (lf 102816283967642) (lf 1080992019110461608) (lf 128654538260526)) (node (lf 936845489248256140) (lf 14027399305) (lf 1135041811574325428) (lf 138553498501216)) (node (lf 53328528777241) (lf 8855446076609906966672) (lf 3457359) (lf 53328528777241)) (node (lf 97318524477583) (lf 990912328639266970) (lf 85771570872336) (lf 97318524477583))) (node (node (lf 13745036271623) (lf 139101174472885) (lf 68726792478797) (lf 16241279030)) (node (lf 117108525670547) (lf 1053962173263995018) (lf 139104597410012) (lf 117108525670547)) (node (lf 1876141) (lf 1089990970819895442) (lf 3375457) (lf 1876141)) (node (lf 132503030849705) (lf 139103322218709) (lf 442392) (lf 132503030849705))) (node (node (lf 15944059559947) (lf 12953518256) (lf 1657386792527921232) (lf 117660629778496)) (node (lf 50031738724379) (lf 43435743043599) (lf 3375377) (lf 50031738724379)) (node (lf 12416524455) (lf 1540279456911376406) (lf 3391851) (lf 12416524455)) (node (lf 1089973376418857106) (lf 15101264080) (lf 123155772080156) (lf 1089973376418857106))) (node (node (lf 11745222795) (lf 56630687948871) (lf 16309313747) (lf 131955220676686)) (node (lf 85837127663781805736280084) (lf 53331750412305) (lf 3522863) (lf 85837127663781805736280084)) (node (lf 8633859947400709554314) (lf 123709622509781) (lf 3408249) (lf 8633859947400709554314)) (node (lf 3825655833) (lf 1892455) (lf 1876131) (lf 3825655833)))) (node (node (node (lf 89070240874630) (lf 68723839311901) (lf 1630362445917274154) (lf 12482723894)) (node (lf 3422740499) (lf 1663051) (lf 16242229462) (lf 128658296356966)) (node (lf 319523) (lf 50033618231379) (lf 3359063) (lf 319523)) (node (lf 96768768688270) (lf 53332555816989) (lf 102264245534736) (lf 96768768688270))) (node (node (lf 1138699) (lf 9298010295745849426076) (lf 110016824868412175078228012) (lf 113262180548666)) (node (lf 47832447000599) (lf 7315628109) (lf 1139544861982818492) (lf 47832447000599)) (node (lf 56628540137479) (lf 102762974726248130400632852) (lf 3490145) (lf 56628540137479)) (node (lf 106114751766673) (lf 139103322218653) (lf 14630469656) (lf 106114751766673))) (node (node (lf 918828892453707914) (lf 11953940565911115726914) (lf 132507057660081) (lf 126456722931776)) (node (lf 14698127515) (lf 1504245711217672206) (lf 3277079) (lf 14698127515)) (node (lf 12416524425) (lf 972895731106496662) (lf 3408241) (lf 12416524425)) (node (lf 12685058227) (lf 133606435250403) (lf 138548935098396) (lf 12685058227))) (node (node (lf 113811198697607) (lf 127007083520135) (lf 8389566579) (lf 138552827412566)) (node (lf 990878240020267148) (lf 62128917192721) (lf 3178821) (lf 990878240020267148)) (node (lf 11879686315) (lf 123159866687688) (lf 3506553) (lf 11879686315)) (node (lf 12416614568) (lf 1612345298024710182) (lf 16912769148) (lf 12416614568)))) (node (node (node (lf 4764917767) (lf 106115557187741) (lf 130307900137643) (lf 14362001462)) (node (lf 14161207443) (lf 99740291179273090748661770) (lf 206715971371064) (lf 138554169589866)) (node (lf 1466531) (lf 63228026216531) (lf 3490135) (lf 1466531)) (node (lf 62126769446959) (lf 68725987057693) (lf 119856431841296) (lf 62126769446959))) (node (node (lf 10403029131) (lf 532527) (lf 139104127639757) (lf 12483076154)) (node (lf 117657878806662) (lf 15906480331) (lf 3293443) (lf 117657878806662)) (node (lf 127005338427527) (lf 14832836821) (lf 3309923) (lf 127005338427527)) (node (lf 132504104607889) (lf 1585320401323098192) (lf 16107044888) (lf 132504104607889))) (node (node (lf 43433863553039) (lf 1745101) (lf 132506722107568) (lf 138551351017536)) (node (lf 12550627467) (lf 114363102445710) (lf 3375389) (lf 12550627467)) (node (lf 102816082665643) (lf 6510288983) (lf 3506545) (lf 102816082665643)) (node (lf 16443220149) (lf 827491) (lf 1335350) (lf 16443220149))) (node (node (lf 9346855575561) (lf 1646665) (lf 8389566549) (lf 126458467762266)) (node (lf 990895282651824268) (lf 132506252353743) (lf 3375433) (lf 990895282651824268)) (node (lf 12685025453) (lf 1558296054712647706) (lf 3391869) (lf 12685025453)) (node (lf 103916399648939) (lf 7584161895) (lf 11677491246) (lf 103916399648939)))) (node (node (node (lf 13355835527) (lf 103916399599773) (lf 129758144315562) (lf 1876022)) (node (lf 15944596496403) (lf 129206509461643) (lf 1711436585663037500) (lf 15944596496403)) (node (lf 1417385) (lf 133604958691475) (lf 3473755) (lf 1417385)) (node (lf 106114751783085) (lf 123709890977949) (lf 131951059927056) (lf 106114751783085))) (node (node (lf 13624270987) (lf 106115557171377) (lf 9298226494919463764140) (lf 131953878499386)) (node (lf 84628054252200188107210760) (lf 15906611405) (lf 3482023) (lf 84628054252200188107210760)) (node (lf 7046766631) (lf 16443416725) (lf 3457383) (lf 7046766631)) (node (lf 133603213615283) (lf 12986944727638820388896) (lf 10469425180) (lf 133603213615283))) (node (node (lf 96216999387271) (lf 1630279) (lf 1666395641519816786) (lf 123159127523406)) (node (lf 8043618171440365453450) (lf 44535523155985) (lf 3178789) (lf 8043618171440365453450)) (node (lf 129205167055019) (lf 53332287332377) (lf 3506547) (lf 129205167055019)) (node (lf 3825655831) (lf 1876195) (lf 13825761358) (lf 3825655831))) (node (node (lf 97316511015053) (lf 14027399367) (lf 139104664576181) (lf 138553095848026)) (node (lf 1228942) (lf 132506252353737) (lf 3539277) (lf 1228942)) (node (lf 15906349229) (lf 121510733373595) (lf 3506557) (lf 15906349229)) (node (lf 846779546229620890) (lf 7584161833) (lf 123156980039726) (lf 846779546229620890))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6660cc819d0be9 0x6642c581970b21 0x66617282c8832f 0xb520cec28304b9) (w 0x113234cc2d904fe 0x160c29c4197832e 0x1a762b585688d37 0x15a434fc56b0aa1)) (q (w 0x8dc11a85f08d43 0x1a962b5852a8d47 0x1aa61de86a78ad2 0xfdc24946ab892e) (w 0x1abe34d85648d5b 0xe02358c4bf0a7d 0xfc00746b3853a 0xacc0ce46b58036))) (q (q (w 0x1ae62c1854c8d6f 0x1522260c4c10add 0x93c21784f10ac6 0x132e29884ca885f) (w 0x812278c15f0325 0x24c07e45498182 0x42c1de456381fe 0x8d430746bb85de)) (q (w 0xfdc0cb46bd8466 0x45c0e0800e832f 0x6600c802c8d7f 0x1b0622386b90a71) (w 0xfdc24c86a10891 0x10c422846c3884a 0xf1419886b68d8b 0x1ade1c283830786)))) (q (q (q (w 0x14a2363c1ab048d 0x80a364c5770af2 0x1c407e46cb8446 0x17c403886148d9b) (w 0x1b46033800e8d9f 0x1832369c5f10bae 0x15d2368c5ef0da2 0x14c429744c5898a)) (q (w 0x141e2aa85068dab 0x146236bc2ff078d 0x1b6e29386d98b06 0x1b761d7822d01ed) (w 0x15d22f1c5e3001d 0x177400746df8db2 0x17962f2800e8bbb 0x13d22edc5db001d))) (q (q (w 0x1b86271824f0976 0xeac1d382f504b9 0x972371c3c3078e 0x912372c3ab074e) (w 0x8ac25686e782f6 0x197c03885fe8dd3 0xbc6178825c8dd7 0x3a2f3c5e7001d)) (q (w 0x125a376c0d501b2 0x15ac28944c18982 0x1bc62c1850e8ddf 0x125c1a386f38aca) (w 0x175e2eb800e8deb 0x145a273c4c309cd 0x1bbc28244c18982 0x97237cc3470def))))) (q (q (q (q (w 0xd5c30b43a5874a 0x1bf637885268df7 0x4aa37fc5790aed 0x1a342f7860d033e) (w 0x17bc0d1860c8bdf 0x1a36277824e8bdf 0x1c061f183e50951 0x17be314823d0bdd)) (q (w 0x138a381c0d70d7d 0x3f225dc11b0976 0x8f42fa44e380ce 0x191430880710e0b) (w 0x8dc11a86ce8e0f 0x8d42eb47078e0e 0x1c2606b80d30bba 0x1c2e06b80d3001d))) (q (q (w 0x1c3632582350c35 0xefa387c1ab0b6d 0x131428047118d92 0x1c4e06a80fa898b) (w 0x149c38ac5830a01 0x146a38cc2cd0e2f 0x1c76288871b8af2 0x1ac428a471f86ee)) (q (w 0x912390c34707da 0x1832391c22b0362 0x3a107c5bd041e 0x177c00747258ba6) (w 0x12fe25f85528bbf 0x19c2393c3570bf5 0x1ca62e38687072a 0x1cae1f182bb0881)))) (q (q (q (w 0x1cb60f7814b0489 0x1512397c1d503da 0x4840f647318b06 0x4940f741ed83e2) (w 0x15ac2ae41f1823e 0xb6415982a68abb 0x151635c85448e67 0xa922adc5830ab5)) (q (w 0x1cd61c18389056a 0xefa39bc0b70201 0x34c07d43bf8d4e 0x1cee0e8822e8e73) (w 0x103a39ec5650931 0x15ea2a2c44b0a8a 0x12f62b484a1097a 0x10fa39fc2db05ad))) (q (q (w 0x744101474187c6 0x2cc3894743839a 0x1d1e2b984b08e8b 0x1d2608d800109be) (w 0x125a3a5c471092d 0x25407d474d86c6 0x1d4605980fa8e9f 0x1d4e30b848b0c4d)) (q (w 0x12c625984b10001 0x12ce0018009016d 0x153a3aac0cf01f9 0x1d6625187578dfe) (w 0xb5a3adc2090485 0x11bc231475d8046 0x1d860b781688ebf 0x6423b1c02101fd)))))) (q (q (q (q (q (w 0x64a3b2c1930ec2 0x1d943b3c113022a 0x17c40f285f48ecb 0x130e26184e883cb) (w 0x1d32274c46f0941 0x25c07d474d83ce 0xd8c1df874c8ed3 0x1dae01180fe877f)) (q (w 0x1db608c83df07a5 0x10823b7c06d01fd 0x10823b8c0410086 0x14023b9c03d007e) (w 0x1c2c0b246b98d72 0x3fc020806d00e2 0xe923bac11501f6 0x1bb41c443a58742))) (q (q (w 0x1de619c84848eef 0x63a3bdc0dd0705 0x8409d477d828a 0x5160c78193028a) (w 0x1dfe3b280410325 0xe022a3c5790a8d 0x70a1d0c3a1063a 0x1e06255846b039e)) (q (w 0x54a3c1c44f0879 0xcf425647858516 0x13e62b984f88f0f 0x1c923c4c2f70781) (w 0xe223c5c06d00e2 0x864255478d853a 0x1e4621284a28f1f 0x15323c9c06d05b1)))) (q (q (q (w 0x75425747958de2 0xc861908388895f 0x14f23cbc4250895 0x9c416c47998ad6) (w 0x1e7603882d48f37 0x10223cfc2b50705 0x1e862288455029a 0x1e8e1b3836904b9)) (q (w 0xd3a3d2c28104b9 0xfcc24747a78f46 0x1eae15983c48f53 0x11bc3d6c35d092d) (w 0xf1416880fc8f5f 0xbc617a82f08f63 0xbd6395817f0dcd 0xb4a373c07105b1))) (q (q (w 0x168c007472b85ee 0x1ece0e882448b47 0x4940dc87b5848e 0x1d1c27747b78242) (w 0x9c3a3c24f0002 0x2fc051809f0056 0x121a3dcc103017a 0xeca3ddc4a503ae)) (q (w 0x7ba3dec219042e 0x91412187bf8296 0xbfe17f825c8f83 0x1f0e1e382b90785) (w 0x1f16128825706da 0x46a3e3c09301fd 0xa0c1e146e18dc2 0xce425347c9878a))))) (q (q (q (q (w 0x1f3614283c68f97 0x129625281d70461 0x9ca1e8c3df07a1 0xbbc1de42738502) (w 0x1f4629885568f9f 0x18323e9c39d0955 0x1e7c1c447d58956 0xa40f580be8f3f)) (q (w 0x122c24683d28faf 0xa4414a874687a7 0x10fe15f843e8fb3 0x81a3edc0db0405) (w 0x1f7606d83890832 0xeda3efc1b508a5 0xb9416587e18e2e 0xd1c37e83bc8fc7))) (q (q (w 0xc6418787468fcb 0xbee17d82fe8e8f 0xbfe1b186a90931 0x32400746a987ee) (w 0xe341bc47e780da 0x1df63be81928fd3 0x1fae021803b05a9 0x1fb61bb86db0771)) (q (w 0xa5c25c84eb09f5 0x1f4429742978002 0xfe417684468973 0x13ee3b9807289d7) (w 0x18323b9c7170591 0x2bc2d247d18862 0x1f463e886088fdf 0x1a9628986a50771)))) (q (q (q (w 0xfa23f8c1b3048d 0x90a29bc537079a 0x77c1a347f3845a 0x82407a85bc8feb) (w 0x3d624e849f072a 0x1fde35f817502c9 0xe3c30682230b79 0xe2c1c687d5071a)) (q (w 0x1fee1b185a48ff3 0x169227ac4f5049d 0x125c1dc83470172 0x15e42b385290a22) (w 0x18341c6849d0aee 0x1f4205cc46d08fa 0xee41de838d05ca 0xfbc0f083468fa3))) (q (q (w 0x160c2a0850f03c3 0x1ff629785270a62 0x1ffe2fa810d0b49 0x1082400c35d0b49) (w 0x1d342d248038792 0x12742bb85790ace 0x200a402c423071a 0x1abc24c480382ea)) (q (w 0x181430483f707d2 0x1b0636083e88d5f 0x1272403c5310afd 0x18341c683b70d92) (w 0x1fda404c46d08fa 0x1fde2348421007a 0x16f43f380a701d9 0x82410085f3041a))))))) (q (q (q (q (q (q (w 0x14bc298857f0946 0x1834026838d076e 0x3c1858431086a 0x11ac20a806900ca) (w 0xed439388090fee 0xb6412b84230ba6 0x29e13a82d305b6 0x119422081750841)) (q (w 0x16923f3c25708fa 0x202e2f8880983ce 0x15b440588010931 0x154e22385530aaa) (w 0x17fc395860907ee 0x9d416982db014e 0x1814211848b0bf6 0xb9436040a78bfa))) (q (q (w 0x14c428b472b87ee 0x58e0b186be9017 0x11ac21082390be6 0x1c2c103480d8be2) (w 0x11a420a82390be6 0x2e42f8880d101f 0x99c21185d30e4e 0xe542de40b98bf6)) (q (w 0xce419e83c2901b 0x70c00481649023 0x1b9425581cf03ee 0x11ac21081750882) (w 0xf2440486ae9027 0x95c30185d31026 0x1dc439b48098be2 0x1fdc0b181650012)))) (q (q (q (w 0x10d4407846b0842 0x17fc13388111012 0x17e424585fb0172 0x17c430285fd014e) (w 0xc643ec40a78ba6 0x17ec40080a68173 0x29e2e987770916 0x11f4306846d1009)) (q (w 0x1ab4350844682c7 0x1a86302860907ee 0xe4284880701e9 0xa8c13382c90ee2) (w 0xb6c35082f70bf2 0x108c0b185ff0782 0x104c147860504ae 0x122c2fe85fb0be2))) (q (q (w 0xcf419f833908da 0x17ec400847d0c1a 0x8642f940398916 0x1d3a07ac5f50472) (w 0x2662e9800f0132 0x243b8803f0e6d 0x11ac24584130132 0x26605384130072)) (q (w 0x17ca284c5d30dd9 0x11ac35f86a18472 0x14241c146bf867a 0x17c404c82a10d7e) (w 0xb4a04cc0a70826 0xb62053c2d5003e 0xedc3fe825f0f16 0x1400180a705b6))))) (q (q (q (q (w 0xb6412f86c08543 0x29c16d830b00c2 0x99c395450987ee 0x17fc30485090bf2) (w 0x1afe05385f88a13 0x1bd20b1c1630bf9 0x16941ae80af03ce 0x17fc3c485f904ce)) (q (w 0x180c01c87e702c6 0x122c2fd85f10c0a 0xe619e833908da 0x14520b1c0db0d41) (w 0xe0a360c3470aaa 0xcf401c86ed82c6 0x12e41db40398be2 0xb9435f46f5888e))) (q (q (w 0x5943fc86f505b6 0xfdc1e4842102ea 0x108c2e986090a12 0x1afe2ff80030c0a) (w 0x404395c02305b1 0x10840b281fd0f16 0x174c15083c908d6 0x91239bc0050006)) (q (w 0x4ac35185f5036a 0x5943b8c1bf03ee 0x180c2e984690842 0x21a3bbc4350006) (w 0x85c0db805d009e 0xb6c17382010b16 0x8e41db85f50be6 0xf2420a87fd0d46)))) (q (q (q (w 0x17e4133877708d6 0x17c400186050e6e 0x10c4306838d086a 0x17ec01c87270d7e) (w 0x17fc12b80990916 0x1dac16b41b78bfa 0xb6c177858b00c2 0x1e0430640618c12)) (q (w 0x174c1c5838d0ff2 0x1841fb86f48d7f 0x18630284230c12 0x8c12081f90201) (w 0x6d422b82d702a2 0x1fa410485488203 0x160c2bf85190946 0x7e629785270a62))) (q (q (w 0x6d422b8151048d 0xedc1dc82db0ffe 0x174c0df812b03f2 0x122c39385fd0c06) (w 0x10c421a860d0d42 0xa8c23586bf00c2 0x6dc1478413082e 0x95c21185ff0e4e)) (q (w 0xe42f880050006 0x6de24585fd0132 0x99c0fcc7930bf1 0x17ec302880904be) (w 0x6dc24580990072 0x1afe17b80a68a93 0x108239bc6a30be9 0x180c2e9846b0ee2)))))) (q (q (q (q (q (w 0x144429d81e08ed7 0x15e42bb84a283c3 0x3342de81e1072a 0x105410082070412) (w 0x108c3b583c908d2 0x10c43068267086a 0x1a8424585fb0be2 0x18142a486bf0bf2)) (q (w 0x17f404c80390be2 0x122c2fd8801036e 0x78c12081e48a77 0x14642c185650932) (w 0x3342de839506f2 0x5ec0bf82050182 0x17f4301849b0882 0x12ac10c87368a93))) (q (q (w 0x180c2a4860d0dca 0x110437284aa8a93 0x15240e18125039e 0x180c2e9860907ee) (w 0x1cda0e1c0050c0a 0x6fc095878b0202 0x1400186030ba6 0x10d42f886a105ee)) (q (w 0x11ac40082570386 0xa3c20984170546 0xc12b81b70a76 0x26401c848b0bf6) (w 0x142440184408203 0x6de30284230c06 0x11a421081fd02c9 0x83410085f282cb)))) (q (q (q (w 0x15fc25141c38412 0xb6c1db852f0a62 0x73e1c0838b014e 0x128c2bb857903c1) (w 0x70c0e785f904ce 0x59423583c9082a 0x17fc39381b7086a 0xe8c1cd860d0b7a)) (q (w 0xe241c083a10716 0x181412b84230ba6 0x122c2fd85f10006 0xe608080990072) (w 0x2bc08386a5068d 0xe2c1d185bd0b4a 0x1a842f880db0706 0x2662fd85f10e4e))) (q (q (w 0x17fc0b2c39b0dd9 0xa742fc82670132 0x17c42fd81010072 0xe624486050916) (w 0x26616980a704e9 0xe3439382e50de9 0x4061b683c0814f 0x17e41fb80a70bfe)) (q (w 0x122c1c080990bfa 0xafc15b84230c0a 0x183421986090576 0x180c01c825d086e) (w 0x1b6c1dd40398912 0x111c3ca8342814f 0x16f20dbc2e504ce 0x82406080e101e2))))) (q (q (q (q (w 0x1f44251837701c3 0x15ac29385750a3a 0xd0c28785130b06 0x17e20e1c5f904ce) (w 0x18241fb81b700c2 0x13ba030c4230c0a 0x73e12785350ae6 0xfa41708477079a)) (q (w 0x15942a084470d5a 0x145c2c185310a9a 0x99c1fb83430a1e 0x13cc292856084eb) (w 0xbac0e5824f08f6 0x13ac22384930932 0xb861fb854d0aca 0x111a175c3f707d1))) (q (q (w 0xd0c16e85130d3e 0x20041fb826704ea 0x14ac377834484eb 0x111c3ab849c85bb) (w 0xb6c29383b68743 0x9d42fc43a38b06 0x10dc15d80990c1a 0x18042e885f7056e)) (q (w 0x17ec3028423081a 0x18400742758c12 0x1084306829f071a 0x1862e981750872) (w 0x143c209c7ef0689 0x110424d82e10b06 0x1c9c0db85f900c2 0x108c30186010bee)))) (q (q (q (w 0x18241fb85fb0be2 0xb6c2a940618c0a 0x17f403085ff0782 0xc7c18e83310666) (w 0xfdc13a825d0652 0x108c22c86030c12 0x181401c8467061a 0x18624585fb0912)) (q (w 0xdd416d828f0131 0x15ac293851d076e 0x104c28785130b06 0x70c1c685fb0be2) (w 0x18142118727071a 0xf0c2ff41b78bf6 0xcc419985fd036e 0x183412e831d066a))) (q (q (w 0x122c03084310866 0x180c01c830d0912 0xbc414d80988073 0x149429b406184ba) (w 0x43a384b707f2 0xd1c14a83190026 0x143c0cc82cd0686 0x14c42c185410a02)) (q (w 0x99c1db852f0a4e 0x1bf41db401385ca 0x13cc12741b7868e 0x5ae0b5842e8387) (w 0x93e16587170775 0x5418c830f0fb1 0xfbc164834307f6 0x1504280850f07d2)))))))) (q (q (q (q (q (q (q (w 0x14bc29385310b06 0x9d613383b7036e 0x1482170c7190779 0x1f840cc431f8a62) (w 0xf0617b87a0866b 0x26416c80650615 0x106c02282a287f3 0x3842504413883a)) (q (w 0x14742bd83b90fd2 0x1822070c38d0a56 0x129a175c60505d6 0x129c306442f874e) (w 0x9d421ac38b071a 0x9d630085d10bee 0x1f7c22981b10255 0x12de3fa84988873))) (q (q (w 0x15542b285151002 0xbac29c853f0b06 0x17c41b884130792 0xfdc2fc826704ae) (w 0x17f2275c6050c12 0x17c4275816582ca 0x13ae24585fb0072 0x1d1c07e80c106ed)) (q (w 0xa54148805100aa 0x147c28282c9059a 0x14fc29e85550ad6 0x159428a84b689df) (w 0x14e429f85830aaa 0xdda25bc26707d2 0xfbc09783790172 0x203205cc26709de)))) (q (q (q (w 0x80c06080b9019a 0x1f7c0d8812b0426 0x12dc1fa83fb08a6 0x20040f085790a36) (w 0x1a8c11c85f50be6 0x18042e985d10bee 0x17e413383290c06 0x104c1e484690be2)) (q (w 0x10bc306825706e2 0x162c0b2848b0bf6 0x13ac3d0830305b6 0xe42f886050c06) (w 0x4be40085fa8173 0x77c36041658916 0x78617586af0a7e 0x7f43ba86b501f9))) (q (q (w 0x106c235815b0382 0x17cc0f083c9083a 0x17ec2f885d30472 0xe405c81650916) (w 0x11c06280e882cb 0x85c2de83950206 0x10ac12287470412 0x11342238345032a)) (q (w 0x160c2a884db0a1e 0x12642b485650ad6 0x162c2d281e7015e 0x17442fb82db05f2) (w 0xcdc1e340c58c02 0x31425bc3c505d7 0x1a8c11c85f50be6 0x200424585fb0be2))))) (q (q (q (q (w 0x17ec0b2826504da 0xe4217860d0916 0x181430483f70172 0x5961cd86b2818b) (w 0x5942fe83c10189 0x2e601c86030172 0xb94062c3c904e9 0x5961b885f90826)) (q (w 0x7f40e0878b01f9 0x107420d846b008a 0x14641d182d684db 0x30438587e900da) (w 0xfe41478419040e 0xf2423481e104be 0x174c11c85f304da 0x1c9c30481650be2))) (q (q (w 0x181424585fb04ae 0x2e42ff838d0072 0x17c435180f482cb 0x9b630684a901eb) (w 0x104a0b2c03902ca 0x3161b885f9018a 0xe8e06682170405 0x15bc24c81dd07d5)) (q (w 0xa8438541dd8a82 0x84c10082030832 0x114c3ef81b10256 0xf2423481dd07ea) (w 0x1c9c2fd86030ba6 0x17cc35185f50916 0x902150c5f10472 0x4ac3ef81b502a2)))) (q (q (q (w 0x11ac0ad81f7037e 0x17d42f982a1083a 0x180c2e986a30472 0xedc29785310be2) (w 0x95c16d80c5071a 0x180c3d086050bf6 0x17fc245872702ca 0xe413680390172)) (q (w 0x99c1728334818b 0xa3c14e838b0bf2 0x18240b183890706 0x1c9c2fd85f10c0a) (w 0x17f424580b90bfe 0x99c3b9415b818a 0xa741c585f9076e 0x58c1c48383051e))) (q (q (w 0x17f40ad87a105b6 0x2e42ff8727018a 0x17c430280390c06 0x1eaa05cc48b0bf6) (w 0x7841e4841b056a 0x1b9425340c58be2 0x31640080c482b7 0x59630285f904ce)) (q (w 0x1840b282fb0f41 0x97424585fb0072 0x7720b2c6030172 0xf241db852f0a62) (w 0xa6c04c841b05b6 0x17dc21a80130bf2 0x17ec20686010ba2 0x181430483f70556)))))) (q (q (q (q (q (w 0x17f40b1879e8027 0x9d42fe40138026 0x17e420d83810792 0xb6c17982b30572) (w 0x17fc39380130f42 0x180c05c825d02ca 0x17c4302803908b2 0xb22009c48b0bf6)) (q (w 0xacc08040b984ce 0x180c408825d056a 0x122c00984650836 0x99c0cc41018072) (w 0xcf4070860c82cb 0x9742fe847d067e 0x5942fc829b053a 0x1ab42b4856b0a0a))) (q (q (w 0x596147846d0c06 0x149c2de8397076d 0xb242808583019e 0x17e415182670706) (w 0x10e40f24199851e 0x15a4249849707ea 0xa742fe80e10ad6 0xcfc19e860d0332)) (q (w 0xacc12e848108fa 0x59430487a105b6 0xa3c08085ff0e4e 0x119420e841b008a) (w 0x180c2e9801308da 0x122c2fd86050072 0x58c2f840138912 0xb6c17c819681c3)))) (q (q (q (w 0x660a480188203 0x4e20a4c11907a1 0xf9424241398226 0x65e08c83d482cb) (w 0x5a20ccc1170389 0x4540b34169822a 0x4ee089813a82cf 0x120a0e2c117038d)) (q (w 0xf9424341c787ca 0x7861f1843c83bb 0x102a0f2c3e1080d 0xf8c22041f787c2) (w 0x9d61f0840884db 0x1de2150c0690f15 0x4543b042f387ca 0xcfe19e87ba866b))) (q (q (w 0x58a1e0c11907a5 0xf642004163847a 0xf4e1ee847a87a3 0x4c214cc2490531) (w 0x4441e6410f821e 0x4c61f187828223 0xa5a0a2c7670289 0x9243ec42978492)) (q (w 0x92e12587468493 0x46a000c4b50001 0x138408d43cd89be 0x9f627b827c8237) (w 0xac21eac4ff0561 0x143419742b189fa 0xf762bc84d8865f 0x1322197c579065d))))) (q (q (q (q (w 0x13b426643e18aaa 0xfe627684d487c7 0x1392200c4ed09b9 0x152c00044078ae6) (w 0x70e29281c28003 0x3a089c113001d 0x45400741198232 0x45e08b800e822b)) (q (w 0x3a08ec11d001d 0x16ec00744098bda 0x10be2f5800e8817 0x4aa007c589001d) (w 0x2c0954007800e 0x36006812a8017 0x4461eb824d0221 0xcfa095c3df032d))) (q (q (w 0xaec098419787ca 0xccc19883c28263 0x936009860304ba 0xcfe1ad83530385) (w 0xacc13387a10189 0x17ec030841b0bf2 0x93412b848b08ce 0x4c01c86030c0a)) (q (w 0xa4c05c40398912 0x183205cc5f900c3 0x111c211842502b6 0xe4303860307ee) (w 0x3142128758818b 0x140a0adc0390c0e 0x1841bc824d8e36 0x182417b85f90526)))) (q (q (q (w 0xe430382db02b6 0x16f4063820d078e 0x56e1c583370752 0x2e616d82f70171) (w 0x45a159c2390be1 0x59a1a9c00b000e 0x1bcc1a2435b8082 0xcfc08d43d7892e)) (q (w 0x11e42148427027a 0x85425084a30016 0xd1c01e82050412 0xc0c055801b00e6) (w 0x30430480fb01fa 0x1bbc2a68379018a 0x141438a871b0dfe 0xa4c13380610a06))) (q (q (w 0x17dc30086030bf2 0x17f424585fb0ba2 0x31616d80390c0e 0x35c38182a70e55) (w 0x31415080ff01fa 0xe435185f5096e 0x7040df860304ba 0x11ac0ad85f3018b)) (q (w 0xe9c199833d0c1a 0x17ec30281490716 0x17f4245860304ba 0x334078415b8072) (w 0xe54062433f842e 0x17c411c85f30bfa 0x3143c7860c818b 0xce4235833f0b7a))))))) (q (q (q (q (q (q (w 0xf0c2f9833b0662 0x181435182390bea 0x9742f880390292 0xe0a01cc15b0c06) (w 0x9741cd831d02c6 0x1f142f880390c06 0x30407e40398916 0x115c0bd8740818b)) (q (w 0x25c192415b88a2 0x85401e81668677 0xcfe07e8203040e 0xf7e2258757093d) (w 0x2c00680070e49 0x109e00280de87cb 0x91201cc4890071 0x113425081950412))) (q (q (w 0x147c36c84bf0aea 0x31606283788853 0x106c209828f05a2 0xbd421484358bfa) (w 0xe8421286070eda 0xe2c01c839b05b6 0x9741d3860d0c12 0x1bfc25044298c06)) (q (w 0x17d4080820f0a9e 0x181c21484230826 0x18241fb83a1084a 0x11bc1cd83a90716) (w 0x9741d3860d0c16 0xe43b686050c06 0x1574282410185b6 0x15413582cc841f)))) (q (q (q (w 0xc6e18d824884d7 0x13ea1d0c37706f2 0x30407d80fd016a 0xfec097826b0742) (w 0x1b6434e8495092e 0x15d42bd81e30e2a 0x108c227849d048e 0x11bc2e886010826)) (q (w 0x162c16d876d0c16 0xbdc2fc86050606 0x9341ba412f8bfa 0xa4c18b80b90743) (w 0xb2a05cc2f70bf2 0x6ec0288461041e 0xb22107c33f01fa 0x2d428387a704be))) (q (q (w 0x35c1bc87250a3e 0x17cc10780c101a6 0x2e42fd85f10472 0x4bc30383cb0526) (w 0x11bc199838b0652 0xe9c30680390c16 0xbdc2fc860505b6 0x9741cd85fd0202)) (q (w 0x97205cc7370c06 0xdda080c60305d6 0x1c741a2412f8dbe 0x2e4080420f86ee) (w 0x157c18f83768173 0xf2407e845f0182 0x20618284130102 0x20417c81f10371))))) (q (q (q (q (w 0x181c12182450296 0x127425084250412 0x12342fd83170716 0x11bc05c860905ea) (w 0xe9c1cd85fd0c1a 0xe4305860304ba 0x17cc21a833e8103 0x30406383c90376)) (q (w 0x156c1bb845f08c6 0xbd404085750db2 0x17ec18b85bd0716 0xea4306846f091a) (w 0xe6c2fe80b9074e 0xe4305860304ba 0x180c12e84b70e6e 0x40605783d68103))) (q (q (w 0x90c0f185a506ba 0x3f400d84fa8377 0xa4c1e4860701f6 0xddc1ba845f0182) (w 0x12842ba86d90ab6 0x17e423781bb0412 0x17ec2f88737062e 0xe2c17b8303091a)) (q (w 0x20425b860d0bfa 0x9741cd83a70172 0x20601c860b0c06 0x81410080d30331) (w 0x6ee18f85568173 0x17ca175c507059d 0x3342f942b38566 0xbde0ba826c85eb)))) (q (q (q (w 0x2041e142f98842 0xc7e00e81128607 0x17c4080c1e70201 0x3d4255432988de) (w 0x20418b83290c1a 0x17ec2d2833906a2 0x180c12e830306ce 0x125a07ac0390c16)) (q (w 0x9841244329897a 0x17407f439b84d2 0xcc4070838287af 0x204301825d0606) (w 0x1b82040c0f50bfa 0x1132070c42d0856 0x78c2488247032a 0x124c2a685650932))) (q (q (w 0x75c0b240f58aca 0xf92181c4a7095a 0xcdc3e543e58c06 0x10d61e7841a8853) (w 0x124c24c81cb07a5 0x182c24486048397 0x10e615b82a487a7 0x180c12e831d0025)) (q (w 0x10f608385a4863b 0xb3416480330531 0x1134157816a8067 0x1b241dc416b888e) (w 0x10f42de42998942 0x10f606d80fa855f 0xee2220c2190409 0x94c0ee42dd85ba)))))) (q (q (q (q (q (w 0xa0c14486c483bb 0x117e17d83c4889f 0x117e22f83670785 0x56e128840302b5) (w 0xbda181c43b0605 0xbde20d8421057e 0x67619b82b90339 0x20215cc43308a1)) (q (w 0xc6a040c25304ae 0xbec15c431b862a 0x56e141815a8573 0x442141c4230951) (w 0xa0404c4111839e 0x12e422541cf85a6 0x100e35383b88503 0x4e21d8c2530761))) (q (q (w 0x3741c4401d803a 0x10a412e40dd8646 0x3f2191c431089e 0x81a219c2d90086) (w 0x70c2b0443b8382 0x1146405855e889f 0x113212bc2570605 0xc5c1a243038972)) (q (w 0x118e18b834288c3 0x119e23783170201 0x18223dc6e50785 0x12a21d0c2930742) (w 0xa043e7447d83aa 0x42414c428185de 0x85c1594299872e 0x3840f585a48903)))) (q (q (q (w 0x11bc194448385da 0xfdc23783d2890b 0x14ac34e8499092e 0xa240a681f687a7) (w 0x11e423b80e0829b 0x11242418498890f 0x17442fb8601089a 0x5061ff84990282)) (q (w 0x11261ff81eb0931 0xbb617683fd0899 0x11dc1768141090d 0x1a7425084a308f2) (w 0x14a429584bf0dfe 0x17442fb86010a5a 0x90c1048247032a 0xf9411282ae8283))) (q (q (w 0xedc177858b0366 0x91c0bb81410772 0x12042de41418486 0x1fec0a042ed872e) (w 0x506304824305da 0x1832063c0c706ed 0x16f20a0c5ff0282 0x17c4083823905ea)) (q (w 0x162c03280fd0b4a 0xedc17282ef0bf2 0xbd60f183d30772 0x3cc0bc807f0371) (w 0x9140a580cf0eaa 0xe5c17685fd0b7a 0x182417a838b071a 0x17fc30681410ff6))))) (q (q (q (q (w 0x3ce06485d680ff 0xd742d341418076 0xbd608585a685db 0x3821e9c2d90c29) (w 0x3ca240c3fd07fe 0x2cc37d40f38196 0x16340d686248907 0x2c2eb41ad85ca)) (q (w 0x1fb2248c61f001a 0x1c2484493871e 0x17e02f81908923 0x18642df80d1070d) (w 0x64a068c38d072e 0x1c7a1c3c77d0276 0xe0224fc463062e 0xb5a25ac3850136))) (q (q (w 0x57c15244b980e2 0x25c103879f0712 0x19c03586d3012a 0x10f407e80db00e2) (w 0x1a8c11b86bd01b6 0xcc6198833a854b 0x11ac1a3846d0981 0x18840a4848f04ce)) (q (w 0x524235848e8677 0x12f6378873c887b 0xc5c1f9834507ea 0x132624486270256) (w 0xcea25cc7330971 0x12e430a81e90992 0x169c0c981fd02be 0x24c2eb80210046)))) (q (q (q (w 0x1af41a880fd01ae 0x2ac30b86190d46 0xdb219dc2a50662 0xce40cb836b0f92) (w 0x57c0f484c9087a 0x169c10182070312 0x1b4c07c8273012a 0xcc419d807100d6)) (q (w 0x8dc35e83510156 0x185c15286190d46 0x9ce255862883d3 0x1af403587390da5) (w 0x8de0f486a3046e 0xa961bd871d0685 0x3fa0dfc1bf0401 0x9ca0f4c1e9046e))) (q (q (w 0x175a11bc38b072a 0xa8a139c0d701a6 0xce6210841d056e 0x3fa19dc27301f5) (w 0x1ac19d437b8696 0x1af4351834b06f6 0x94c1b741e983d2 0x113c0e5433b86d6)) (q (w 0xd2e30f84908397 0xb5416b82b50f49 0xdae112824285ab 0xdbe11482250695) (w 0xd36011834d016d 0xbe621a83cf05f1 0xd2a1bdc1350319 0x1321e7c2150426))))))))) (q (q (q (q (q (q (q (q (w 0x5f607780f102fa 0x56e19b815b06d9 0x113e31282e90b19 0xf1c1e2815b00c6) (w 0x185c13382db0c42 0xa4c05982cf0596 0x14400d86cf0da6 0x175a0adc6230be2)) (q (w 0xb22167c0930fd6 0xf0c16d83510df2 0x1e42248c267078a 0x45a264c2ef0e22) (w 0xe22266c0950036 0x2d42f244d581aa 0x136e04a811689b3 0x137608a81130325))) (q (q (w 0x3fa034c0690865 0x84c0cc4433816a 0x107a26fc205040e 0x122433e44e18846) (w 0x11c024874889cb 0x30c04f80e6808f 0x5d41d581e089d7 0x13b625484ab0402)) (q (w 0xade20e82b70841 0x1132210c2670599 0x1c1430844ef85d2 0x29c1bc44f38d46) (w 0x67c00340a7871e 0x1c2ed44f78346 0x176a27dc6390016 0x186227ec5d70472)))) (q (q (q (w 0x1a8227fc6330472 0x9341654501847a 0x44c0c6424d86f2 0x44e0058007022a) (w 0xc7a284c3570fd9 0xee0c7818d0076 0xf3c10a823d07c9 0x143600684fa863f)) (q (w 0x18a2287c293014d 0x144e1c58395095a 0xc9a089c00d0225 0xb2a193c37d0666) (w 0xa4c3cb85178d72 0xcf40b2451985d2 0x177219ec4ad0952 0x1934003800b001a))) (q (q (w 0x148603585dc8a37 0x114c22b82bb0e81 0xa4c17380a68577 0x148603385208a4b) (w 0x125a297c06b0229 0xa4c12744038806 0x99c323424f85ce 0x14c6244848b0c9e)) (q (w 0x63229ac1d10401 0x14e60a58537828e 0x1c1a284c3170a11 0x2e229dc051049e) (w 0xccc192453d8442 0x5963c381648667 0x14fe0c981590ec9 0x19a434b838f049d))))) (q (q (q (q (w 0x14d22a0c67f0b9e 0x51c0c54535839a 0x5940e345498296 0xe341c785ce82cb) (w 0x35c06985e4838f 0xfec088454b8c6a 0xfb41f78317061e 0x141438d879906ee)) (q (w 0x93416682910a06 0xd8c249411184ce 0xfb62fe85bd0b4a 0x115a1f7c2e90d51) (w 0xa402342fb85f6 0xb8617382e08aa3 0x42c2a9c2ef0d51 0x18ac11c86108aab))) (q (q (w 0x19c27e455d8d7a 0x8e41a5455f80d6 0x93c2c644fb89f6 0x158631186150c36) (w 0x341a582390c71 0x64c246813a8ad3 0x13f402085490ad7 0x3fc07e80b3016a)) (q (w 0x152611c823b0be2 0x188c22682930a2d 0x18841e0833907ee 0xba424680510c3e) (w 0x6540d581850c4a 0x1c42ae81d1048a 0x1d1427f86cf00ce 0x18c2c6806b0da6)))) (q (q (q (w 0x8e411d85f10a92 0x106c21b87a68a2f 0xb2c166828f04be 0x11740b583768837) (w 0x7d424a836106ca 0x1c6c34e854d01ea 0x140c28287150986 0xfbc30d841b0a16)) (q (w 0x126c30e861307ee 0x1d4c30f83c1081a 0x8e424686210682 0x7d6218845282d7) (w 0x7d431282e902d5 0x82411c815502d2 0x8bc29b855d048a 0x7bc0d18151048a))) (q (q (w 0x26c2df81030a2e 0x3ec27f80c10282 0x1b3c05987450b1a 0x1ac369806300ce) (w 0x15740f1854900a2 0x8ec2f885a703e2 0x51c09d41418472 0x5ae0c7818d00d6)) (q (w 0x11bc1fa81f50c85 0x14ac34e874d0932 0x18bc0b482e7077a 0xd8c280807100ce) (w 0x51c3d981ee831b 0x18fc0b5818d0322 0x1234320863b0aa6 0x7c42ae81e30916)))))) (q (q (q (q (q (w 0x5042d4860f0a02 0xf06246863a831b 0x6340d5863f0aa6 0x183c280855d03c6) (w 0x19020c6c1410b52 0x78c24b846f0916 0xe9c17d43ef8282 0x18fc21bc1ab08be)) (q (w 0x1176246863b07ee 0x12641fa83ef0c86 0x183c280863903c6 0xf021f7c55d0282) (w 0xfd422e44c387ee 0x1dfc07e445d8c72 0xba414982ca8a2f 0x145c02880710c5e))) (q (q (w 0x18f41e583eb025a 0x106a1f5c69b0e2a 0x2cc17480fb0136 0x144038855f0c5e) (w 0x106e30785010c72 0x2d427e80410289 0x145e07f80fd0166 0x106c3a283eb09fd)) (q (w 0x19043b685170abe 0x10dc31f848d0c76 0x1c5431c860f0a02 0x12340f243eb8aba) (w 0x7bc0e882450356 0x117424583eb02a2 0x15740a0860f0a02 0x7dc0a687cc83cb)))) (q (q (q (w 0x7bc0e882450356 0x130c226414d82a2 0xfae0e88245032a 0x8bc2af80eb0ea1) (w 0x68c0a382450322 0xf1c16d83eb03de 0x183c28081f10786 0x1d42075c1410aba)) (q (w 0x8bc2af83eb8192 0x68c0a382450322 0x183c28081f103de 0x1d2220dc55d0282) (w 0xa541ff842d004e 0x13fc226844b00f6 0x22c3a282e90596 0x144038855f0c5e))) (q (q (w 0x14042ec86370c5a 0x1ee42e044c38c1e 0x2d42ed802f0196 0x3fc07e80ab0166) (w 0x3ac3d182ab0986 0x18dc31c862d03c6 0xfe41f185a90bb2 0x15b425f87150ae2)) (q (w 0x9140ca81c90c86 0x15940f2841b03a2 0x5040c6863507de 0x6ac31f402f8aba) (w 0x106c0e88245005e 0x14041f7856503ca 0x5040c686350c1e 0x1042b5402f8aba))))) (q (q (q (q (w 0x3f405980b50bb6 0x92427f43ef81fe 0x22c3a280270596 0x1c42af807b0c5e) (w 0xf8c38a83ef00a2 0x18fc07585590a9a 0x74412281950356 0x176431b841b0242)) (q (w 0xd941b0860f0a02 0xd441e382db0b52 0x63431a855d005e 0x104c0b440eb8282) (w 0x19c0ca842302d6 0x1db428b844d088e 0xe74246854d0c7e 0x122c0f284370dc6))) (q (q (w 0xf1c16d80eb08ba 0xbc1a883c30f86 0x15740c68635029a 0x183c280863903e2) (w 0xd4424c402f8282 0x7941d785650786 0x183c28081e308ba 0x42c31a81030b82)) (q (w 0x15740a085a9005e 0xf1415e80f681d7 0x324076418d875a 0xfbc033855f009a) (w 0x4840e981d1031a 0x18d42e080eb0836 0x7c4017810b0206 0x50430785010b52)))) (q (q (q (w 0x1040c7402f80ea 0x3f405980b50bb6 0x163c0d4806301fe 0x5043078501005e) (w 0x34c3a8402f8aba 0x3ae172850e80eb 0x50638a82490595 0x16d434185530d25)) (q (w 0x8d4311418d8d1e 0xe5c2b041e58ca2 0x16fc30c86290c36 0xbae175851e85cb) (w 0xe5c173846f077d 0xb9c1cb83be86c3 0x17242928680877f 0x195c1c6824e87df))) (q (q (w 0x8d436944138c92 0x106e0c0806b0a42 0x3fc07e80b50e11 0x14ba21bc0750836) (w 0x452223c15d00ea 0x1d422380ff016a 0x5aa0aec02f02ba 0x14d424681ef0346)) (q (w 0xbc21b802f02ba 0x111e11a861882bb 0x11762fe823d0c31 0x130e392823d0bad) (w 0x143e2ff823d0c35 0x71c2e283970cfd 0xe5e2378402838f 0x35c07e803d0409))))))) (q (q (q (q (q (q (w 0x122c0ea81648807 0x59c0dc84310952 0x7ba0b2c14b02de 0x3fc02e81650a6a) (w 0x52c20184c3016a 0x7b40ae8219048a 0x1cb20b2c02f00ea 0x148601781ed0a6a)) (q (w 0x124a1f6c2af07d9 0x169c2df83630206 0x143c1f6823d0b1a 0xc341a483270786) (w 0xc9e22e848b0182 0x18a43a98103072d 0x78c2c685a70b7e 0x17e415783608693))) (q (q (w 0x162c2de860d0c16 0x71c1a4823d0b4a 0x1e8c13a82b88693 0xd24287836706d2) (w 0x4a4193834f06a2 0xd04396848b091a 0x6e40b382450296 0x1484122814b02de)) (q (w 0x59403a81ed02ba 0x7c02e876f0006 0x3ec06680db01fe 0xe213ac02f016a) (w 0x121215cc07f06d2 0x18a43a98349872a 0xd2430543618b7e 0x8f41b3c5bd0c1a)))) (q (q (q (w 0x11741a7835106c2 0x9d4104848b064e 0x17400f80db019a 0x78c05a80ff01f6) (w 0xbc03a815d0682 0x664103401f82ca 0xeca0b2c48b0e86 0x59213ac3c30f86)) (q (w 0x130c06b80fd007a 0xbc03a815d003e 0x18a41a48626803f 0x5961b3823d0b7e) (w 0xee2193c35d08cd 0x143c13382af0ffa 0x94c34c82750bf2 0x4c1e484190c0a))) (q (q (w 0x16f41ca846b0912 0x17c4193860b06ba 0xd2622e85a50c1a 0xc941f680810a1d) (w 0xc962fd8349061a 0x11ac305823d0c4d 0x18221a4c30d062e 0x17ea1a7c625047a)) (q (w 0xcea1b0c617047a 0xecc12483250922 0x94412982770952 0xb6400986050bf2) (w 0x105420c860b086a 0xd2418b830f0632 0x180422e8361061a 0xe543ea43258ba2))))) (q (q (q (q (w 0xd74192820f0716 0x11741b085a50b7a 0xde41fd8248864b 0x1444358871b07d2) (w 0x185413383470a2a 0x189c21a82d90c42 0xc641e484150832 0x83c1a48317061e)) (q (w 0x169c2df835d046e 0xc9411e861d0baa 0x12cc055836102ce 0x117407c80cd0182) (w 0x2dc011801101b6 0x7543a182010126 0xb6600f8125039a 0x9d41ca8351041d))) (q (q (w 0xdc406080cd0b7a 0x80a192c0810c1a 0x143a1cbc0fd099a 0x3041078359064a) (w 0x3342de860d072a 0xfa639684f2864b 0xac12542d985b2 0xf8c38d807b06ee)) (q (w 0xa54148850b0a06 0x144c174824d059a 0x17540d8817b0c4a 0x5ee08181950c3a) (w 0xfec166871504f9 0xde20d8c2e30056 0x1c7c1a1427d85d6 0x9f414a82910496)))) (q (q (q (w 0x75411b835d0362 0x169c133817b000e 0x4430e85d50c3e 0x101c2a1417b8296) (w 0x126409f83d1021e 0x1474273869d0306 0x110c1bb82610a46 0x6e411b8155093e)) (q (w 0x7c40ea853506ba 0x1224313831703de 0x78c279817b0c42 0x17c42d3801f06c2) (w 0x16fc13980110182 0x65406d8619019a 0x17430a858d0296 0x91407f876f00a2))) (q (q (w 0x43e13984f305b2 0x92412580ad041d 0x6c413e82950522 0x144036861504ce) (w 0xd74008861d0baa 0x99c14783d280db 0x1bc436c834706f2 0xc6402380e909ae)) (q (w 0x3fc0558023041e 0x1754309810300da 0x1b61ae80110c3a 0x20c04482bd009d) (w 0x1b42c6805d015b 0x11e423b84890c42 0xe541ae832902ca 0xf3c314813d029e)))))) (q (q (q (q (q (w 0x82411f8219042a 0x36c2df8619021e 0x30406b8273019a 0x7c1b081e309e6) (w 0x994243406d8b4e 0x1bfc1a384a3021f 0x12642b285670de2 0x18843ef862507ee)) (q (w 0xcfc2358489082a 0x594194846d0876 0x175430981e3072a 0x136c10480ab0c3a) (w 0x18a410b85bf0966 0xf3c0a8813d0432 0x3f400d80b7012e 0x1b407d82d906ba))) (q (q (w 0x7c1b085a709e6 0x12142358626827f 0xcfc1c581970832 0x11743bd8389040e) (w 0x18a404b835d027e 0x82410c80b709b6 0x3f425982d90036 0x78c279806d01f6)) (q (w 0x1b62d3801f06c2 0x97c147824903f1 0x2fc1a3837904f6 0x149c1fc86f10db2) (w 0xee418c830f0a66 0x78c1ac82af041e 0x169405785d10c02 0x334060801f06c2)))) (q (q (q (w 0x1c94008816308ba 0x34c036823d01ae 0x12a42188166827f 0x4940ea85350372) (w 0x3fc0a5805d07d2 0xecc3de82d9048a 0x33401c82510f92 0x58c06980d70e4a)) (q (w 0x1b411e808109e6 0xc5c1ae820e82cb 0x169405781650c16 0x8f4060801f06c2) (w 0x143c036816308ba 0x754179413f827e 0x86425583c302ca 0xe541c7860d0a1e))) (q (q (w 0x11742de813f0716 0x8f42798163019a 0x1f2403f413f80da 0x94412987df0766) (w 0xcfc2358013082a 0xd9c194843b08da 0x25c1ae839502a2 0x136c2de860d07ca)) (q (w 0x86410a8213016e 0xb6400d8209042e 0x13cc07d80fd0966 0x169400f836103c6) (w 0xdc409f806d047a 0x1214235860a8027 0x1dec3ee838b032e 0x183404b833f06ba))))) (q (q (q (q (w 0x82410c80b709b6 0x3f425982d90036 0x4fc00985fd01f6 0xd84036823d0b4a) (w 0x4e27981e3003e 0x1b60f3835d0909 0x13cc261803d09bd 0xa743f88072827f)) (q (w 0x25c04a8389067e 0x6c009813f0012 0x8541f280fb01fa 0x11aa04ac4f30426) (w 0xcfc20c831d03ba 0x70406e843b0f3e 0x25405b80fb012e 0x3f400d84f30426))) (q (q (w 0xe5a04ac34101f6 0xfc19040dd8806 0x6c03a84c3027e 0x12cc01fc0fb01fa) (w 0x1e3419f413f81f6 0x175c26d8073012e 0xf3c12381b3027e 0x8641b08095047a)) (q (w 0x3f400d80dd007e 0xfe00984f301f6 0xd1c251810f0941 0x3d42a786f10dfe) (w 0x9d204ac3f7089a 0x2640e7861b04a6 0xd7404a82db05de 0x175430984890c42)))) (q (q (q (w 0x1bc423040998c3a 0x189c274835d0aea 0x6d41ca86250132 0x16fc2d3858d027a) (w 0x17bc0ca8209079e 0xbda04cc2130432 0xb4c1e281cf07e2 0x1fc04082f104ea)) (q (w 0x8f430183e5036a 0xd8422e80650132 0x85410c80ab00ea 0x13cc00982470426) (w 0x13cc109831e80cb 0x6cc03280728133 0x130c26d84f30746 0x37419f82470132))) (q (q (w 0x136c01f801309e6 0x10641a4406581f6 0x81c19f82dd08da 0xd8427984830532) (w 0x11741ca80ab00ea 0x43e2d38103007e 0xf1c15a83370765 0x43c2c6413f8f62)) (q (w 0x143c03f823d0b7e 0x6cc03982d1027e 0x19401f85ef036a 0x82426184db01fa) (w 0x13cc1098219042e 0x4c27982470132 0x3ec00984f30486 0x3ec00d80fc80cb)))))))) (q (q (q (q (q (q (w 0x43e22c875280e7 0x6640878341016d 0x3f401e8009040e 0x1cc03284f30426) (w 0x66415c80b6821f 0x1fc0408275040e 0x3f401e810f047a 0xfc0098247036a)) (q (w 0x85c03980650012 0x26427982130432 0x3ec00984f30486 0xc6c1258752807f) (w 0xa4414a861d0baa 0x138422540658c2a 0x1941bb851f097e 0x91c0ca85190c46))) (q (q (w 0xba4126828f09e6 0x14430a834f0b1a 0x1234310406581fe 0x43e130826306c2) (w 0x140c37f84e10945 0xa3c032810f059a 0x14641748623049a 0x16fc2c68615072a)) (q (w 0xd3c2798247032a 0x1132032c0ff00a2 0x1c542ab82cd04f2 0xac03d84c70996) (w 0xae41b0410f85d2 0x13cc18d824b0c16 0xa4414a85d10c02 0x12841968248827f)))) (q (q (q (w 0x10042ba84eb01ce 0x4fc1bb85230db2 0x9342d28103021e 0xe5404082e904ea) (w 0x16f403f858b0bf2 0x19411e86010ba2 0x117407f876f00a2 0x91c2f781950022)) (q (w 0x932032c34f09e6 0xe5418c830f0492 0x17442de85a5064a 0x117406680c10c02) (w 0x34c261801101b6 0x163209fc03f01ae 0x100412484eb0206 0xddc107852306aa))) (q (q (w 0x93414a82910496 0x18742df85a7072a 0x4409f823d0baa 0x2d41b080ab0bde) (w 0x6d40d9845d00ca 0x84c0fd8099048e 0x36c10484f30432 0x130c00980c1019a)) (q (w 0x4fe01f80d701a6 0x58e11e80570b19 0x12c1ea840101d1 0xc3c12582490856) (w 0xe5402981030632 0x16f42c585a5064a 0x4fc0b186010ba2 0x2ac1a785ef0022))))) (q (q (q (q (w 0x117403280b506c2 0x26412381b50366 0x13cc10c821303f6 0x30406680db0412) (w 0x35c06984c30026 0x8f42c6413f807e 0xba409f41638b16 0x6cc0b181b5069e)) (q (w 0x13cc04c8013048e 0x185411e85f8827f 0x169c081810e82cb 0x15e11e80570b7e) (w 0xc9401c83170c15 0x15c01cc07f0b4a 0xd3c0ca813f04ee 0x19405a83610156))) (q (q (w 0x84c0fd81b508ba 0x33406d82090432 0x35c06984c30182 0x91c0d98163007e) (w 0x15e27980990026 0x36c22e803909e5 0xecc3e44039807e 0x1fc01c808104a2)) (q (w 0xfc06d80cd09e6 0x122404a86208073 0x65410783170c4e 0x18742ea8613069e) (w 0xe411e85bf072a 0x19405580b506c2 0x30410481fb027a 0x35c06984c30366)))) (q (q (q (w 0x17bc0668099036a 0x84c10c8013048e 0xfc06d845d09e6 0x59401180f90e7e) (w 0x2d41b0835d00ae 0x82410981fb00ca 0x130c06d81b30182 0xfc06680d701a6)) (q (w 0x2640098247036a 0x8f42d384f30432 0x2ac05a83610072 0x91c0da81b300ca) (w 0x130c06680c10026 0x82406d80d701a6 0x7ec27982130432 0x4c1218099007e))) (q (q (w 0x7ec0c5401389e6 0x6ec2254039848a 0xa4c21282e906f2 0x12e42da85ad007f) (w 0x1c3c2c2819302be 0xe5401c81950352 0x16842dc80230042 0x30406d85af0b56)) (q (w 0x1ac00180fd01fe 0x78202bc2350026 0x12a40af8065857e 0x75429a807f8956) (w 0x6ac0cf84f70103 0x8410c80390486 0x3f407f85ab0b66 0x4c11a805700d6)))))) (q (q (q (q (q (w 0x14940d680a68073 0xe42d340578526 0x25606b80fc8073 0x19c0c28117040d) (w 0x84c0de81fe8133 0x6140cf81a3001a 0x3e6084824e814f 0xba43c884c50595)) (q (w 0x1d0422985b7022f 0xa4c07c85b10f8a 0x25c39a85af072a 0x16d42dc85ad00a2) (w 0x544103815f01f6 0x74410a8219001a 0x1c403382450412 0x34c053824700ea))) (q (q (w 0x4f603185850b66 0x34c09e84db01f5 0x16ac00980670b46 0xe42d382350b42) (w 0x4fe0a38190827b 0x168a0b1c0d301f9 0x58c09e8039012a 0x29c1224039827a)) (q (w 0x3f403580670b46 0x8d42d580cd042e 0xe400985a70b66 0x3c4160804c8073) (w 0x106c07e409581da 0x3b60668013014f 0x4f612281850409 0x334076821701fa)))) (q (q (q (w 0x26412340ed8026 0x1ac07d80b702ba 0x188204cc0fd0026 0xd2a0aec64f046a) (w 0x170a0b2c51b046a 0x29a0bdc5bf046a 0x118204cc0130132 0x122431380a786ba)) (q (w 0x141c37780610c42 0xf1c28f851d05b6 0x15c149870d06f2 0x12e40c881e90c2a) (w 0x2ac308810501ae 0x8427881e50046 0x185c06d861901fe 0x9cc01c80c1086e))) (q (q (w 0x7a41e140578026 0x15c1c5838f0e1a 0x15e06d86110c32 0x1952030c35d0071) (w 0x1841a384610a62 0x3041bc851d0dde 0x4c41e240618526 0xe3c32b864b095a)) (q (w 0x7ec030838b072a 0x6440c9864502ae 0x3fc01180210972 0xe4057840d01ae) (w 0x10dc32380db0c92 0x1860098057046a 0x794082c76309e1 0x15c11a85dd00c2))))) (q (q (q (w 0x3b4009841b02f6 0x90a02bc09901ae 0x18627b82130a6a 0x1372082c06b0209) (w 0x41408c83390542 0x62a082c18102be 0x1a52030c06b00c2 0xe3c284818d0912)) (q (w 0x122421e4131876a 0x83c34a830d0307 0x13b434b8395064e 0x78c1ae81310d06) (w 0x19b431182430e5e 0x6ac2ce80390206 0x7ec0fe81910352 0x2ac05a802100c2))) (w 0x1a2c33c806b01fe 0x4c08285cb085e 0x36c06b80c101da 0x82c0570132))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1532078),(12,13423141001),(14,95668787273871),(15,1761465),(23,14429929657),(25,827043686533867342118183862342),(28,1531928),(29,792729753094414482),(31,2535581007247497584407426615164945),(35,16616688715103144019930474951534026758),(43,12886433938),(47,792729752825897095),(48,68915893003515663840755847),(50,1080994218402095276),(52,13893157003),(54,37783175028473113407315993),(57,1261703),(58,14429937811),(63,626471413208682846405227020459),(64,626470202364397343411522625708),(74,56825859908998741122744458),(76,12550619282),(83,12618090910408098652182),(86,53199082445646305766228104),(92,1089974476467503274),(98,1558323542570524746),(99,12765561280206010277917),(104,544757093344243792637156106294),(110,103366643630231),(112,20771479616325677961960456857401491490),(117,279806791223248854756226211866),(118,12550643858),(121,86322065752118),(122,15200986373594140049488),(124,264948488252807814147203014670),(128,4280040989702083764249),(130,12550553706),(135,279798327856874156190974746638),(136,1182079708474510607474708582115917115657764878),(137,8412526042313250930856),(138,94018043199622),(139,2535581007247497530361483112882190),(140,124804368777350),(141,14905419600110310195234),(142,95117554827398),(149,16242262243),(151,1715922041670615066),(156,95668787273862),(157,126455112851590),(158,7121289991997915086991),(159,833262699832221838),(160,562163087349244925130239403665013189230598),(162,1035924132972388494),(164,15705358563),(166,1049462421188976815),(173,6774948800129919915668072028356654),(174,15436611686),(177,12550561934),(178,105565197271208),(179,1053937981860438154),(180,1053944578930204810),(181,1035929630933377194),(189,12886179868),(190,66498447057536491931697290),(193,9003105611336935686322),(206,125359158403281),(216,255042247375734223374555160590),(219,29319845722928921377816598),(223,1094478076094881962),(225,14942313105852063088706),(226,133053390676114),(227,1135026963334570077),(229,62476231102963663551733362021586501698),(242,15705047146),(246,1573049),(248,1515693),(250,1139543212648366256),(251,131957033337000),(292,2028466290842674116885172300431366),(293,2028466291749516060052333485178886),(294,27808651518889292021841934),(295,264948488252807814147404341262),(299,1139543762806735053),(309,12322888955985366491143),(310,1135039063399170220),(314,9298172442927037055132),(320,34156139337730741036646417),(321,139104597016685),(331,262466865186225991416331452422),(332,37783211944479808718872593),(338,27506309415048039130251290),(344,124523344331401877609070604),(345,12483674158),(347,129207784546474),(349,9298244509318241452204),(359,7674777865008324853814),(362,68916926156312123912347790),(366,29319845722928921511723030),(368,29319698108434585984573454),(370,41875428505735136145129685579127324686),(374,5973401654),(376,1026944424327389391),(378,53329938096145),(380,76171292834334579537576138),(381,8892375604000980631728),(383,3837359660479665143833),(385,1589832797848731696),(397,2332724719933924086383570313297926),(401,9335137998015148269772),(403,4612203982418153496601),(407,126034796753829742013726740),(408,981904030141407383),(409,995415378779332754),(410,1053944579265749130),(413,15034163414),(414,1139543762470928564),(422,13355901074),(425,8412526043962317013138),(429,1053937981860438171),(437,106115221594269),(439,869298643206905910),(445,1040428282691272873),(451,1035924132972314758),(461,2028466291749552967052931537059858),(464,264950301641537240492568870991),(466,1139536064883155144),(472,8265136760399987286172),(479,2535588431864938970151160241135633),(480,118209983070266),(486,14315123789751604543522),(491,10067517575),(494,3416349),(495,37783212016548399215509552),(496,3481873),(497,3547409),(501,14429692051),(503,4645226443525887355520385957445649),(508,3547417),(512,3547421),(516,1080944184179867760),(517,702641815480746012),(521,41875103907919763490907229648033292302),(528,12322888959833724805134),(531,8043618171440365387911),(532,139104060383445),(537,14429569159),(540,1067481768373346442),(542,9003065076741266096306),(543,9298226494919463903404),(544,1139516821147566234),(547,14630469697),(548,1693415588204191769),(551,1080943080842584118),(552,3039575),(559,1085492869623152855),(560,12618090910408166268950),(561,12618090910408166268998),(573,1139536065151566024),(574,1139540460714795189),(576,2535581007852440150095804284436514),(578,4612203982967976460344),(579,2535590912581827826698625258684450),(594,9039899997201130422428),(599,9335115471767989592245),(600,14351864145614343323654),(601,14362534027),(602,120960977551507),(603,15101239504),(604,70730204160225930346872970),(605,15089887040847405711394),(606,188573224206392),(607,3481969),(608,188574029512760),(612,2535581007247682056356711945732113),(618,120410617757843),(620,8265109701964690702432),(622,788210208669253766),(624,129206173646957),(625,11745312907),(626,127008223674458),(628,1711436585595797564),(630,626471413208890032879679529138),(631,13577312602188029493265),(634,15052993570294320398402),(635,8412584591307564245127),(636,3187019),(637,837768498281513106),(638,102264380407942),(639,14631256154),(640,12483674167),(643,3481935),(646,8412553066109837049914),(651,1035946124278882446),(652,309519165923762284772831928334),(658,264948488215860256965732286481),(666,102816753819818),(668,101716571013289),(669,475412198131677380075600478225),(670,9335142475223274987690),(671,6862977020473640075402),(672,41875428490876227051427729993782927374),(674,34156139382762341008801834),(675,3416427),(677,1008891537675518010),(680,136123913954110099019494177768791812939782),(682,4169428084750050074641),(685,3383667),(686,1573050),(687,102266326630543),(689,1204366),(692,837768498281513107),(749,837749804301860922),(751,927821796849270862),(753,981864992377716826),(755,125903880405126),(838,14315123807345938333762),(846,3449209),(853,4280081522648351703072),(859,1026944424864342170),(860,3023183),(861,12987016787981636935697),(865,37783101309059610951745584),(867,132504104665263),(869,1139513522008596634),(870,13892968602),(871,78620316319790),(872,9297816617319285096494),(874,3514721),(875,132506252411081),(876,3383643),(878,9335065917326600863884),(880,2028448957264014187371642338213922),(882,1139536065151606984),(883,113813011087535),(884,139102986444973),(885,1008884938055467054),(887,3449175),(888,3383639),(889,3088727),(891,2810191),(894,2892119),(895,3416445),(896,16980418748),(899,12886073422),(902,15033958496),(905,14698070163),(906,3383631),(907,2892111),(909,3416411),(911,1544785255830536218),(912,31435871735624143372337174),(913,139104395731117),(916,9298167939323382202461),(919,16443211961),(920,3383659),(922,8634062630277010899082),(925,9298010295746184970396),(928,1135037413930401964),(929,102816753819802),(930,14698602643),(932,2028404384168011861222355525255174),(933,1693416687716180024),(935,12013748371),(937,7651115062),(938,14698127502),(941,12953518141),(942,936862532081139847),(943,1666400589322010674),(945,11208343687),(946,8633913992245169733770),(948,14161232019),(951,13892763783),(959,8633913992245169840270),(962,70125704329901174062129318),(967,1139544860908855483),(971,13577366650333239574576),(973,1040449725315760270),(974,114363102478511),(977,1026944424662982860),(980,8929269091048149794982),(982,1693417237404647449),(983,13872514556610761654297),(986,12953493680),(987,1080970025589129360),(990,66801195268999683409158331),(991,12416614577),(992,12953551028),(993,15101264077),(994,15101247693),(995,10403078286),(996,15101296841),(1001,1139544861244612796),(1003,84628054184646193696653329),(1005,120409141239986),(1007,1085497268139204777),(1009,34155733486843123370377230),(1010,29319698144468883111936022),(1017,139101174431901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1871700,get4 s1871700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1871700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16643438729007d 0x149201fc65f0d0a 0x12a433f4131820e 0x1e20c5c423084a) (w 0x103c0468047058e 0x2f43eb8347068a 0xf8c1fc86f10e62 0x62c22585590a9a)) (q (w 0x197408182e906ba 0x19cc2cb867b0cd6 0x2362e285e10cb2 0x62e14982e90a89) (w 0x198c244812b07e5 0x53427686690d86 0x1034140818b0cbe 0x78c00981ab032a))) (q (q (w 0x4ac3d4418d8486 0xc3413382a48257 0x4ac244843d0d22 0xa4c2928687029a) (w 0x12a42e7866f0cd2 0x4c0c68423084a 0xc120c6c243081a 0x1f141e3827504a6)) (q (w 0xcc40c1419789da 0x6a40a681970256 0x60e12180130356 0x173433381310d09) (w 0x42c1b1818c8263 0x108c0c5418d8072 0x63401f865f0952 0x6a40ca80390262)))) (q (q (q (w 0x3aa01fc0130356 0x16642c9859f020e 0x2340c1803f0b0e 0x8425c806102aa) (w 0xe407f80ab0046 0x36c06b80c101da 0x44082840d0132 0x6ac0d4819500d6)) (q (w 0x73400f81e30392 0x13dc109824303aa 0x90a008c01300ae 0x96c12c83c30f7a) (w 0xfbc3ce8660807f 0x166c12c82550616 0x7bc1b6803e80c3 0x4a402b809901b6))) (q (q (w 0x3fc05a825b04aa 0x19d4153810300c2 0x4412c85c90b36 0xe40d481ab0346) (w 0x36c06b80c101da 0x41420680570132 0x912008c01300d6 0x264008803b03f6)) (q (w 0x90a008c01300ae 0xe2c10c84ab0e5e 0xba428c824d0da2 0x14403885df0526) (w 0x6ac007840909ba 0x4c0c081950352 0x178c08280570182 0x26406b80db0022))))) (q (q (q (q (w 0x84c29c8112801f 0x91c12281fb042a 0x4400780d70bce 0x3e009809900ae) (w 0x1864008c2350c91 0x195c11a86288077 0x163411a8590807f 0x3441c6801080af)) (q (w 0x58c00740118716 0x1c3415e83c480c3 0xe2c00880ef02fa 0x7b40a940118012) (w 0xf1c144828b011b 0xf141d483ad04ba 0xc5c1d040998246 0x34632386490caa))) (q (q (w 0x97414382850119 0x23609183a9075a 0x23407782bd02f9 0x14ec223408d8132) (w 0x234386810b0826 0x24439a82a90022 0x5940f280fb012e 0x86c0af81850312)) (q (w 0xe41018207043e 0x14400780d30012 0x18c02b870700e2 0x4624d801300c2) (w 0x34c00886cb007d 0x10a41b64011801e 0x151c2078423011b 0x1f2416d82cb0a06)))) (q (q (q (w 0xa4c38683c50786 0x2661c5817b071e 0x36e00487690e69 0x2361e187c90119) (w 0xf2c075c2350c4d 0xa141f9815d01a2 0x1294372846b04fe 0x104421183c9011a)) (q (w 0xb2c2818547081e 0x34601d829305b6 0x7b437282890f09 0x25c06883c5078e) (w 0x26407c870d01f6 0x79409180db0076 0x57c0c2818902ca 0x81c110821d02aa))) (q (q (w 0x3c03a80d30406 0x15c383807100a2 0x5ec009806100c6 0x94c1d940998022) (w 0x3ac32a40d184a2 0x12841e4845b08d6 0x151c37f83750822 0x10fc1e240eb8e36)) (q (w 0xb6c174865308aa 0x140c0ad82cb046a 0xe5407c870d01d6 0x4a40eb80970526) (w 0x36c11880fb0076 0x57c0ab818503ca 0x80c103820902aa 0x14400780d30302)))))) (q (q (q (q (q (w 0x18c02b870700e2 0x440bd801300c2 0x34c3a78099007e 0x6141224011801e) (w 0x4f201dc2190882 0x71c394403f81a6 0x1a1c149811680af 0x1bac34186850b32)) (q (w 0x139433b409980a2 0xd643f2826700da 0x19ac08182e7015e 0x197433f85970c32) (w 0xaec333406d8b8a 0x341ac81510992 0x42c12786610cb6 0x984134814081d7))) (q (q (w 0xee4170830f0a4e 0x2bc1ac82e705ba 0x19b433285e90d12 0x42c2a082e501d6) (w 0x167a075c3b50116 0xd643f181510576 0x164c2ca8293001a 0x1b4075859d0b36)) (q (w 0x34606887c880db 0x34412e8305096d 0x3ae3e2874108a6 0x54407582bb0131) (w 0x48c0f74099801a 0x91c007803f0426 0x4c03081850022 0x544075867081db)))) (q (q (q (w 0x1b4076800d0132 0x14403a80390302 0x854104803b00c6 0x36c01f8213042e) (w 0x3c069807102be 0x1840c28011048e 0x54407540398026 0xe402b80ed001a)) (q (w 0x57c0c280db048e 0xec038806300ea 0x84c10b821501a6 0x4c0078061007e) (w 0x1d3c10340118022 0x3e00780d30022 0x1aec23b84810605 0x40c17782990502))) (q (q (w 0x12a403284aa8023 0x1224313401383aa 0x84c04082428073 0x122c1be83328077) (w 0xc0412e403f88d6 0x840c8405785fa 0x944184401b8036 0xf40b44061860e)) (q (w 0x47c29c803d8322 0xb22032c14b028e 0x7da036c3430dee 0xd7408040818512) (w 0xac01486e08133 0x3b60f8824681d7 0x34207cc35d0b51 0xdbc0068305044e))))) (q (q (q (q (w 0x68c0d581770e8a 0x91c2af807100c6 0x1f0c1e385170486 0xd8c246802f0c36) (w 0x169c308861f0c2e 0x8cc0f982ed06a2 0xbe11d82390be2 0x13ba080c28503ed)) (q (w 0x8ac1204105897e 0x5fc0894117833e 0x4f61cf86b68263 0x13dc026822501ed) (w 0x8ec2f881910a7e 0x5060f9861f0aba 0x13ea0a9c00d06a5 0xcdc16a41558ad2))) (q (q (w 0xee092803a82b7 0x38206dc0d501b5 0xf6424040e187b6 0x57e1ed848682bb) (w 0x6c20b1c103077d 0x6740ad416584c6 0x5de246851682b7 0xa9a0b2c36502c9)) (q (w 0x14320bdc04306fe 0x11bc260417d8c72 0xe7425a417f88c6 0x11bc124862909fe) (w 0x175401784970e96 0x157c04586cf0c3a 0xa3c11c823b0be2 0xc3426a84fe8303)))) (q (q (q (w 0x4aa0c1c34508c2 0x6140c3844b09c2 0x6040f18247032a 0x98413480f507ea) (w 0x17c4367802f0682 0xa3c12f82390476 0x11642b2854d0aba 0x61e1fb80f48257)) (q (w 0xbc30b848d0c42 0xe431041898472 0x1b3c0c482670256 0xe62ae82390476) (w 0x92c26781650161 0xdcc08880150002 0x186414a82910526 0x175430980c101aa))) (q (q (w 0xd1c04582390c3a 0xb3428286ef0686 0x2ac07d802f04ce 0xb3428286ef068e) (w 0x189c244862104ce 0x611c8753005e 0x5611c81650b4d 0x7d4123816902d5)) (q (w 0xfd41fb86250356 0x18a437480150396 0xc3c1c583950726 0x3542df8619049a) (w 0x2ac07d80c101e6 0x99c377806d068e 0x122416586210a0a 0xbc31387530002))))))) (q (q (q (q (q (q (w 0x159430e86130aba 0x1ac2af86cf00a2 0x17c4031858d00ce 0x1c4a00ac2390476) (w 0x118c1a384ff0156 0x1b616685050dde 0x60431281e30d8d 0x9842b2855d0072)) (q (w 0x157c00a806d04d2 0x1b3c01780510be2 0x18a201cc2390476 0x44c237806503ea) (w 0x5340f881d1092e 0x6ac123824503c6 0x8ec2f8855d005e 0x70a058c2390c3e))) (q (q (w 0x23408d838b0562 0x1e420a819b088a 0xdec081804707e6 0x44c2df8065028e) (w 0x187c12281d1045a 0x131c30e85d50c26 0x112a046c5a707ea 0x2340ca823f0506)) (q (w 0x11b423784730c52 0x78c0f884970e96 0x18c2c6808b0a9a 0x2c431280f507fe) (w 0x123c01c855d0aca 0x98412f84590682 0x157c00a806d04d2 0x1b3c01780510be2)))) (q (q (q (w 0x38201cc2390476 0x16fc31484e90732 0xdbc0e4808d844e 0x68c104844b001a) (w 0x91c1218195033e 0x187c03682610072 0x15d42a685d50c26 0x17c42af86cf00a2)) (q (w 0x189407a83ff0476 0x8e42b280150162 0x18940c4855d005e 0x15942ae82390162) (w 0xbd41de4015802a 0x17c4031858d005e 0x186a01cc2390476 0x149c11c8039002a))) (q (q (w 0x61c312401583e6 0x13f401081910356 0x122431081450082 0x8e411d85f1005e) (w 0x157407f80fd0126 0x232036c01503e6 0x17543098209044a 0x11bc314408d8392)) (q (w 0x78c0ea84970952 0xff41ff808d0486 0x8e40f9855d005e 0x113422581550846) (w 0x15340ca819f0346 0x1b431385750aca 0x8e411d85f10aba 0x8405b406d83e6))))) (q (q (q (q (w 0x1b4312408d8322 0x17c40bb808d0356 0x3f404982390476 0x540f9855d01fe) (w 0x91c00f808c802b 0x157407f80fd0126 0x16fc008862880db 0x184c104836f044e)) (q (w 0x5540e4861d0baa 0x6542d3819f0346 0x18940d4858d005e 0x157411d85f10356) (w 0x18a2008c23903e6 0xffc24b815f0952 0x90c0f181d507fa 0x12fc34e844d0022))) (q (q (w 0xa04296852b0846 0x5542d3810b0d76 0x67c0d1858d0c4a 0xbc0ca81a90356) (w 0x184c11d85f10aba 0x4611c81f30baa 0x4fc0aa8171031d 0x44123824503a2)) (q (w 0x7cc11d85f10aba 0xa341d240118472 0x92403084a709fe 0x11bc3a587df0c52) (w 0x125c000841508da 0xdec032833b07e6 0xbc0a88147029e 0x18742ea861f0aba)))) (q (q (q (w 0x97c2c6808b0596 0x1884134826103c6 0x7cc00f861704ce 0x17c400a8715059a) (w 0x552030c2390476 0x9140e8806101da 0x157c038855d048e 0x1b3c02885f100c6)) (q (w 0x14ac34e81f30476 0x8e430d80110072 0xc40b6874880c3 0x1ec03c80270286) (w 0x112c22681c90216 0x68c31281550b4e 0x1840ca81ab033e 0x14cc29683e3097e))) (q (q (w 0xe4165808b0b1a 0x144367855f00c6 0x7cc2ae861b0022 0x1754309823b0be2) (w 0x5438a82390c3a 0x17c40c2841e8023 0xb2c14782390476 0xc621180150e2a)) (q (w 0x89405280c90129 0x60c00040098012 0xb2c14786f1005e 0x185c05580150e2a) (w 0x611c81f30166 0x7cc2ae81a90b1a 0xe611c823b0be2 0x1ec03c80270aa1)))))) (q (q (q (q (q (w 0xc4225855907c6 0x35430c82930c46 0x184c165803901f6 0x5438a861d0baa) (w 0x7240d58625032a 0x16fc08185630116 0x67c0d181550012 0x7cc2ae81a90b1a)) (q (w 0x14411c823b0be2 0xaac18240098ac6 0x28c3e483c50d1a 0x3a4071802b0716) (w 0x40c1f1840100fa 0x89c23e8242804f 0x112c211842d0c52 0x11c10580270ab2))) (q (q (w 0x18742ea8613079a 0x18940d4858d032a 0x68c0aa81c90356 0x304161855d033e) (w 0x17c4004855f01fa 0x7cc00882390476 0xbc2b88448804f 0x8ec2f881ab0c4a)) (q (w 0xc60f9855d0472 0x9c01883f90fad 0x1754309802f0962 0x242af80ff0156) (w 0x1634081805300aa 0x17c40f9855d0352 0x2ea013c2390476 0xbc014803107f2)))) (q (q (q (w 0x7cc2ae81a90b1a 0xa611c823b0be2 0x1dc0f1875b01c5 0xfe420080bb017a) (w 0x57c25040318206 0x89c31480e10732 0x184c0f182430412 0x7240d586250baa)) (q (w 0x17c40cf81a302aa 0x7cc2ae82390476 0x90c25786288073 0x38c1c58209041a) (w 0x2f426883dd01ca 0x55401580770072 0x1604081819f0346 0x17c40d4858d0062))) (q (q (w 0x7cc2ae82390476 0x70a015c423005e 0x185c1a283fd0626 0x1874309802f003e) (w 0x8ec2f881ab0c4a 0xe60f9855d0472 0xe64019827909e9 0x39c3148797072a)) (q (w 0xe41218209044e 0xf3408d84bb09f2 0xf7403e804b0092 0x2ec26984d107c2) (w 0x1564225844d0056 0x9c04f80290062 0x1754309802f0206 0x5437887150c3a))))) (q (q (q (q (w 0x18940d4858d032a 0x68c0aa81c90356 0x157407f80ab033e 0x242af80fd0182) (w 0x7cc11c823b0be2 0x1b7417c8620804f 0xa8c13387650c4e 0x1f141a38461009a)) (q (w 0x2d401081d30c2e 0x3cc06586190486 0x6a40178755044a 0x67c0d181550356) (w 0xb0c11c823b0be2 0x157407f80ab01fa 0x834242402983e6 0xbe4314838b0c4e))) (q (q (w 0x1d9431087d30702 0x99c01080df061a 0x2dc25987c5068a 0x78c00f81d50c2e) (w 0x5540d5802f0486 0x2ac07e819f0346 0xa42df855d01fe 0x8ec2f881f30abe)) (q (w 0x7ac070402b8472 0x11bc188848507be 0xbe41c086270716 0x188401080df0eca) (w 0x2dc25987c5061a 0xbc1a0834504ce 0x3f40e485d50c26 0x40c08780ff0156)))) (q (q (q (w 0x18940ca81a90b1a 0x89c31482090356 0xb34165828f0056 0x157c01485bf004e) (w 0x442d380090e2a 0x68c0aa80150de2 0x157411d85f1033e 0x185a013c23903e6)) (q (w 0x242af802702ee 0x7cc11d85f10b4e 0xea40a040098472 0xa7417880df0152) (w 0x8437382d70eca 0x2dc25987c504be 0x187c0178341068e 0x67c0d181550352))) (q (q (w 0x3f411c823b0be2 0x157407f80ab0ac6 0x9c41c3402783e6 0x2d427e80690082) (w 0x3f42b180270c2e 0x2430a86cf01fe 0x1bc411c823b0be2 0x260f98011002a)) (q (w 0x157a008c30f0491 0x144031858d0002 0x7cc004806d0d9e 0x611c823b0be2) (w 0x9240088391018d 0x32406a85bf0c32 0x9a4045800101f6 0x185c16682cb04c2)))))))) (q (q (q (q (q (q (q (w 0x7c02886cf0abe 0x1574004824700da 0x18742ea823b0be2 0x1b6438a823903e6) (w 0xc2134001802a 0xf1c0ad83c48013 0x163431282ef0c36 0x187c0c881a90356)) (q (w 0x6ac227401185b6 0x18540c880158352 0x8ec2f8855d0022 0x46000823903e6) (w 0x17c4000801500d9 0x8e40f9855d0476 0x3fc16780fc804f 0x9c30a82d7004a))) (q (q (w 0x416d82390022 0x115c0a881308023 0x91c12287b508aa 0x542c682e90c4a) (w 0xb6c00886cf00c6 0x15742f8861f0002 0x611c823b03e6 0xd1a008c2510031)) (q (w 0x5613383f7097a 0x1d7200cc06301fd 0xadc136402580de 0x3426e4027883a) (w 0x67c0d184f70016 0xae17382fe8053 0xbe1ae82670e41 0x13a2009c1250025)))) (q (q (q (w 0x16a2018c395025e 0x452019c001001e 0x183a003c00d000e 0x80201cc001047a) (w 0x86425440478432 0x171c08185b08093 0x41c2c2404b8b32 0xdc02640538212)) (q (w 0x64a01bc0f701e2 0x6a4122405580d6 0x4007862e80c3 0x1b60d7824480d3) (w 0x1be06680dd01f5 0x63a03bc06301f9 0x4318407982c2 0x4d401e837a80f7))) (q (q (w 0xde0e98036807b 0x1f60a881f500c9 0xfa046c1f10e75 0x12a201fc46b0136) (w 0x69c03e409583a2 0x2560ea809480fb 0x63a04dc40504b9 0x2c003409f8342)) (q (w 0x11420b8438800f 0xde418d83768017 0x2a60b78006814b 0x2c609081250371) (w 0x161a05dc007008d 0x14e02985a10216 0x18c2036c22b00d9 0xb2063c5a906b2))))) (q (q (q (q (w 0xb60418087050e 0x4a041c2b502f5 0x42c015401383a2 0x21e17382ca8057) (w 0x2ea003c175000d 0x42c2d440bb82a6 0x5bc0b340dd8b1e 0x13bc35c842081c3)) (q (w 0xf1c25b836c81c7 0x18c2072c7c5060a 0xe542e040e781f2 0xba407140e98c66) (w 0x18c41ab863481c7 0x16e02d807881db 0xb2013c115004d 0x16a203cc18f02e6))) (q (q (w 0x1ba078c62b021a 0xe2c16e406f8446 0x3ce1c48385061a 0x9a07ac0b507ad) (w 0x13a013c119023a 0x216042808902f2 0x3aa044c147048d 0x28605e80bf0142)) (q (w 0x2fe2b180b701fd 0x236123808d0489 0xfca075c0210edd 0xc041e340f78042) (w 0x43612883b08217 0x17a087c3690dc9 0x3c431a405f826e 0x90c3db87be81e3)))) (q (q (q (w 0x2cc07f4111848a 0x46e36a83b68233 0x476000800f0c81 0x29c23786f30f59) (w 0x4007862a8243 0xeec38b80868257 0x14d405c408785ce 0x4be1d582568173)) (q (w 0x11ea085c10b08f5 0x56404f41318dae 0x4fe007807a813f 0x6420a0c2190489) (w 0x25419e414380c6 0x1d0c218835a829b 0x183a0a7c0950a6a 0x2a20a9c001001e))) (q (q (w 0x2a612282430296 0xd641de86fd08c1 0x56e3e386cc82b3 0x2c20afc0010c69) (w 0x1a058c7b50076 0x2c40a680b90296 0x1e10c82450486 0x5240248415008d)) (q (w 0x11e244846508d2 0x16a432080af02b1 0x2a2024c6330c6a 0x88c10287f30e86) (w 0xba416640a9819a 0xe1c3cd80b68163 0x24c01184dd0082 0x1b9c03886cd01fe)))))) (q (q (q (q (q (w 0x2de07585da8127 0x176a05cc001053e 0x1b3407f80430042 0xda010c0710002) (w 0x1b3406f836b044a 0x11419a829d0536 0xa40cf80210326 0x4ac0d480710c72)) (q (w 0x56a010c001046a 0x86010803780e2 0xfd41f983f70c75 0x8c01282db089a) (w 0x147c07f8419097e 0x176c05c83790326 0xdfc02180830c66 0xe2c01b86cd0182))) (q (q (w 0x6540d5863f0042 0xa3c03882350256 0x405b40218002 0x840c780450322) (w 0x24c007803700e2 0x3c2f9402180d2 0x54c000823d0042 0x8e092853c8043)) (q (w 0x82012c09b05f5 0x21c010402b8056 0x10e28c8020806f 0x8200ac0150041) (w 0x4940a7402f805e 0x1a608f8078808b 0x1a2038c1030141 0x11c01f40698342)))) (q (q (q (w 0xfe10c82030f1e 0x11e10c87010175 0xab401a82c5052d 0xddc3af808f002e) (w 0x1b642ad834506ea 0xd5c1c683170de2 0x961d48024802f 0xf1a01ac3170131)) (q (w 0x6fa03cc0810202 0x8a400640818426 0x8d40a9400d844a 0x1ac2ed40838256) (w 0x54a047c0fd09c6 0x26e00780938a02 0xd7c0518475065d 0x29418d80c30492))) (q (q (w 0x286173826b04c6 0x41c1ac80af05b9 0x183c32083170b52 0x1224007838d0002) (w 0x28c007863a8147 0x3c1e040a38002 0x28e00080a3027e 0x76c23084510ebd)) (q (w 0x46a052c31703be 0x5fc2b2856f002e 0x3b423780a5092e 0x176409f838d076a) (w 0x432080010c1e 0x4007863b0912 0x2d427e4017881a 0x23c2af80cb01fe))))) (q (q (q (q (w 0x5c00785c107d6 0x5e04d80010146 0x10cc1c381610bb5 0x16a2051c0010abe) (w 0x1c5436c82cd0142 0x21c1dd85270a52 0x18dc2ec838d0212 0x28601082e70002)) (q (w 0x190405083eb0b81 0x144031858f0916 0x26c00080a30232 0x4ea050c01707ce) (w 0x6a403181910112 0x2bc0db4005800a 0xb9c00085a9018e 0x26c002858f0113))) (q (q (w 0x430783e7071a 0x20c050813f04ce 0x222052c021002e 0x99c000860f071a) (w 0x8400b80a1027e 0x4cc3da817c802f 0x27c02d819109fa 0x157c00b858f0352)) (q (w 0x26c0418001014a 0x5740824017801e 0xc41ef857d062a 0x18b42ec846f09d2) (w 0xc601082e90002 0x482044c48d017d 0x4fc1b585a903c6 0x6c21984f70012)))) (q (q (q (w 0x18e424486410112 0x3c07f80ab01fa 0x20c00083710136 0x78c00a863e8013) (w 0x13dc1b581ab01f2 0x58408a80df0036 0x18ec051813f028a 0x3fc2b180ab0012)) (q (w 0x26c007863901fa 0x2600083710106 0x6ac31f83f701c5 0x940774089832a) (w 0x3ec00a80910c7e 0x1f1406480af009a 0x8bc0f785a901f2 0x9143da81e303e2))) (q (q (w 0x122c09f8089048e 0x18e401084890c76 0x96000858f0c1e 0x7c09f83270b51) (w 0x157c01286410c1e 0x24028806300ce 0x5c00780010c6a 0x13624d80830136)) (q (w 0x30407d80b301c9 0x170407480d10062 0x18fc0be800d0392 0x6ac0d1819f0412) (w 0x1341238243032a 0x163c31c80210586 0x19c2af80250c82 0x18d4004805100c6))))))) (q (q (q (q (q (q (w 0x26c00b800f0002 0x2624d83710106 0x312006c2470105 0x153436c836b01d2) (w 0xba4021879700a2 0x67c0d4817d0b1e 0xdc400681950346 0x18f4149809b0106)) (q (w 0x3601080010012 0x26c00686c70c7d 0x44a006c0010106 0x18e40d580650f6a) (w 0xc9c2448640802f 0x5c31f80150c76 0x2bc07381e303e2 0x7c09f860f0b52))) (q (q (w 0x20c04d80090002 0xcac05e4009801a 0x4dc02a400d80e2 0x96067813c802f) (w 0x4c2011c1570045 0x472018c12f0646 0x122c08e40438912 0x32c0648114809b)) (q (w 0x20423f807e80ab 0x6ac0d1819f008e 0x11a032c2190282 0x9140d581a30076) (w 0x8e03280230432 0x123a01dc26f0229 0x1f040ea81cd007e 0x1f6a01fc2190486)))) (q (q (q (w 0x86412187c1039a 0x3fc1a680f680cb 0x4340fb811500ba 0x52c38080a901a6) (w 0x10543c780450222 0x1d0c020824501c2 0x1f0404a853503aa 0xfc03282190486)) (q (w 0xec372405d8046 0x743b181388077 0x1e4069803b07e6 0x3843c7841500ba) (w 0x7543a180950082 0x1f0429a814b008a 0x1c0401f8243048a 0x117a00ec0230432))) (q (q (w 0xe0a01dc131021e 0x24321403f873a 0xb2a004c00109fe 0x11640e240418736) (w 0x1e22c8006808b 0xc2024c4590091 0x5841c3403188b2 0x50a001c00300ce)) (q (w 0x3c202ec135034a 0x8c31d40658002 0x37431a40238002 0x404d806100cf) (w 0x1941d7822d003a 0x1fca030c06f075e 0x1362030c061003e 0x1bc03240798166))))) (q (q (q (q (w 0x212030c3af00c2 0x26c00c80630966 0x42c02b828b0f46 0xeac1d380610dca) (w 0x48c02381548033 0x64041806d0252 0x7411c858e8033 0x163a023c10302a6)) (q (w 0x11c01d80070002 0x11e04181030b36 0x1c02bc0010b81 0x1842e480830076) (w 0x7402b4007808e 0x20c02380070077 0x1e01980610032 0x66083807500ad))) (q (q (w 0x16407e80d700ad 0x41c07a80190816 0x20c03081070076 0x20c00e815e8033) (w 0x152a01dc0070032 0x1e407d80478002 0x11c07e405781ea 0xec07a805700b2)) (q (w 0x6601980070032 0x1c00c80530095 0x1c7c230400780c2 0x11bc0b14019862e) (w 0x18bc31a858f0b52 0x262019c6430b82 0x44027403b88de 0x644034802d015a)))) (q (q (q (w 0xb7c006401180be 0x163c10882cb0206 0x8407e807700a2 0x42ec862d0c6e) (w 0x37401b858e801b 0xe7c03b80510c6a 0x13a400685c10eaa 0x1c5437f838b051e)) (q (w 0x159c1c1838907f2 0x1ebc18685710aca 0x2bc0f380f90076 0x18d2006c0010b52) (w 0xe2c003828f010e 0x25c1c18389007e 0x3ec04780510b1e 0x3432180fd00ee))) (q (q (w 0x401082b300f6 0x19c17383bc800f 0x42c780210c6a 0x2c41748040805b) (w 0x149c01680310c7e 0x145437884710a0e 0x16a407c80a7006a 0x1442c780ab0116)) (q (w 0x3f403b80fb011e 0x176431b86390042 0x1c27f80090002 0xacc000860f00f6) (w 0x2540ec4007801e 0xa41f98415044e 0x3fc00d8137002e 0x176c0228033013a)))))) (q (q (q (q (q (w 0x97c23680bd0abe 0xfe406a80d9019e 0x1243f286ab07ea 0xb4173802b0a66) (w 0x18e42ae858f00ce 0x2bc07c80210586 0x18d430785a903ce 0x15400840178002)) (q (w 0x17402f805b031e 0x1272008c1a900c6 0xfe437f80710856 0xc442b885670422) (w 0x11bc01d87af090a 0x33c1ce85c10c86 0x1f241c5801909fe 0x18b431b863f01ca))) (q (q (w 0x30401082c30bb2 0x79c03d80af01f2 0x42c7860f0b52 0x24067808c8033) (w 0x5c00c81ab0062 0x431c807b0022 0x3642ed40118aba 0x44003401781aa)) (q (w 0x552003c00f0566 0x49c0918129001e 0x9200dc13d0033 0x1f40aa40198032) (w 0x6ac39187b5048e 0x6ac00c808c804b 0x2c03380f28033 0x64422980cf00c6)))) (q (q (q (w 0x51c0a88539045e 0x2401082c3023e 0x431a801f018e 0x7c09f80af03de) (w 0x6ac12287b5048e 0x2400c85a90c1e 0x26c0078001004a 0x660d181548017)) (q (w 0x45c1218247044e 0x3c00f809b004b 0x6a4277858e8053 0x431f8021032a) (w 0x15b425f82470016 0x11bc1fb81e7092a 0x16a4307800b0c7e 0x7c24680010c76))) (q (q (w 0x3c00080290c86 0x2bc00a40298136 0x8c2d480e703ce 0x24c01c813f000e) (w 0x74307800b0c7e 0x62003c0010052 0x45a00cc093033e 0x8a015c11f03de)) (q (w 0x79c0578015007a 0xac0aa85a901ce 0x18fc049813f0032 0xa400e860f0016) (w 0x4a00cc0070002 0x940058019000e 0x1e014801d0126 0x190c04980110019))))) (q (q (q (q (w 0x5431d80070012 0x79c005863f01ce 0xa409f85a9015e 0x1dfa008c0010c1e) (w 0x35400b855f026e 0x4400680930002 0x39c0f380150c76 0x190c005863f0126)) (q (w 0x16a405780070012 0x43078029027e 0x360218007801e 0x1dfc09683f7005d) (w 0x2c31f85a9015e 0x4fc000863b0c1e 0x1ac003800d009a 0x4600780730126))) (q (q (w 0xb0c00080db011d 0x5c00780930042 0x400780090022 0x144044813e8023) (w 0x6c07e8745011a 0x163c0f385550c6a 0x5c01380050b52 0x183c005863f0042)) (q (w 0x4400680030c76 0x400780090126 0x1607380148007 0x2ac05a81e7027e) (w 0x2c31f80ff0b52 0x4006863b0c1e 0x3c049800300d6 0x2c002863e8007)))) (q (w 0x7c09f80af03c6 0x42d4860f004a 0x24c00380430046 0x418003001e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h31 h55 h59 h60 h61 h76 h79 h80 h91 h95 h97 h111 h123 h124 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1871700 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1495 u95 95) u125 125),Z2670,Z4026⟩,⟨Z389,(R u98 Z1827 98),Z3001,Z4134⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2055,Z3680,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1129,(R (R Z2323 u111 111) u125 125),Z3879,Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1535,(R (R Z2752 u119 119) u125 125),(R Z4044 u91 91)⟩,⟨Z471,Z1898,(R (R Z3200 u61 61) u64 64),Z471⟩,⟨(R u82 Z907 82),Z2102,Z3739,(R u82 Z907 82)⟩,⟨Z1211,Z2361,(R Z3918 u76 76),Z1211⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1654 u95 95) u128 128),Z2805,Z4062⟩,⟨Z618,(R u98 Z1949 98),Z3337,Z618⟩,⟨(R u18 Z981 18),Z2170,Z3791,(R u18 Z981 18)⟩,⟨Z1280,(R (R Z2482 u111 111) u128 128),Z3945,Z1280⟩⟩,⟨⟨Z333,Z1751,(R (R Z2934 u59 59) u61 61),Z4107⟩,⟨Z674,Z2017,Z3495,Z674⟩,⟨Z1065,(R u60 Z2239 60),Z3848,Z1065⟩,⟨(R u31 Z1358 31),(R u98 (R u82 Z2583 82) 98),Z3997,(R u31 Z1358 31)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1500,(R Z2697 u124 124),Z4030⟩,⟨(R Z404 u80 80),(R u98 Z1839 98),(R u127 (R u123 Z3055 123) 127),Z4143⟩,⟨Z792,Z2062,Z3686,Z792⟩,⟨Z1167,(R (R Z2328 u111 111) u125 125),Z3899,Z1167⟩⟩,⟨⟨Z158,Z1540,Z2762,(R Z4049 u91 91)⟩,⟨Z504,(R Z1904 u97 97),(R (R Z3225 u125 125) u128 128),Z504⟩,⟨(R u82 Z914 82),Z2117,Z3759,(R u82 Z914 82)⟩,⟨Z1216,Z2368,(R Z3924 u76 76),Z1216⟩⟩,⟨⟨Z261,(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z4069⟩,⟨(R u79 Z645 79),(R (R Z1979 u47 47) u55 55),Z3395,(R u79 Z645 79)⟩,⟨(R u82 Z999 82),(R u123 Z2199 123),Z3813,(R u82 Z999 82)⟩,⟨Z1288,Z2488,Z3954,Z1288⟩⟩,⟨⟨(R u79 Z341 79),Z1764,(R u123 Z2953 123),Z4113⟩,⟨Z695,Z2021,Z3596,Z695⟩,⟨Z1074,Z2254,Z3860,Z1074⟩,⟨(R u60 Z1413 60),(R (R Z2615 u55 55) u59 59),Z4007,(R u60 Z1413 60)⟩⟩⟩,⟨⟨⟨Z88,Z1520,(R (R Z2726 u55 55) u61 61),(R Z4035 u91 91)⟩,⟨(R u65 Z434 65),Z1854,(R u60 Z3086 60),Z4157⟩,⟨(R u18 (R u1 Z840 1) 18),Z2067,Z3718,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2336,Z3903,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z201 1),Z1552,Z2781,Z4054⟩,⟨(R Z533 u15 15),Z1929,Z3317,(R Z533 u15 15)⟩,⟨Z941,(R u98 Z2145 98),Z3763,Z941⟩,⟨Z1223,Z2377,(R Z3931 u76 76),Z1223⟩⟩,⟨⟨Z300,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4074⟩,⟨Z651,Z1988,Z3433,Z651⟩,⟨(R u82 Z1011 82),Z2223,Z3828,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R Z2537 u97 97),Z3981,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z346 79),Z1789,(R u60 Z2968 60),Z4124⟩,⟨(R Z720 u80 80),Z2039,Z3635,(R Z720 u80 80)⟩,⟨(R u82 Z1107 82),Z2276,Z3864,(R u82 Z1107 82)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u124 124),(R u123 Z2634 123),(R Z4017 u91 91),(R (R (R Z1445 u76 76) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1530,Z2745,(R Z4040 u91 91)⟩,⟨(R u65 Z449 65),Z1877,(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2077,Z3733,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,Z2348,Z3909,Z1192⟩⟩,⟨⟨(R u65 Z227 65),(R u63 (R u31 Z1566 31) 63),Z2788,Z4058⟩,⟨Z571,(R u98 Z1942 98),Z3327,Z571⟩,⟨(R Z964 u91 91),(R u98 Z2157 98),Z3784,(R Z964 u91 91)⟩,⟨Z1231,(R (R Z2458 u47 47) u64 64),(R Z3939 u76 76),Z1231⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1740 98),Z2912,Z4083⟩,⟨(R u79 Z659 79),(R (R Z2010 u111 111) u119 119),Z3452,(R u79 Z659 79)⟩,⟨Z1053,Z2230,Z3832,Z1053⟩,⟨Z1337,(R u34 (R u18 Z2557 18) 34),Z3985,Z1337⟩⟩,⟨⟨Z377,(R u34 Z1802 34),(R u60 Z2978 60),Z4128⟩,⟨(R u79 Z761 79),Z2046,Z3661,(R u79 Z761 79)⟩,⟨(R u82 Z1114 82),(R (R Z2300 u47 47) u61 61),Z3875,(R u82 Z1114 82)⟩,⟨Z1479,Z2653,Z4022,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1496 u95 95) u125 125),Z2679,Z4027⟩,⟨(R Z400 u80 80),(R u98 Z1836 98),(R Z3013 u124 124),Z4136⟩,⟨Z788,Z2057,Z3682,Z788⟩,⟨(R Z1152 u55 55),(R (R Z2325 u111 111) u125 125),Z3881,(R Z1152 u55 55)⟩⟩,⟨⟨(R u65 Z129 65),Z1536,Z2753,(R Z4045 u91 91)⟩,⟨Z472,(R Z1900 u97 97),(R (R Z3201 u61 61) u64 64),Z472⟩,⟨(R u82 Z909 82),Z2109,Z3741,(R u82 Z909 82)⟩,⟨Z1213,Z2362,(R Z3921 u76 76),Z1213⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2859,Z4064⟩,⟨Z625,Z1958,Z3339,Z625⟩,⟨(R u18 Z986 18),(R (R Z2191 u47 47) u59 59),Z3793,(R u18 Z986 18)⟩,⟨(R Z1282 u91 91),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3946,(R Z1282 u91 91)⟩⟩,⟨⟨(R u79 Z334 79),Z1752,(R (R Z2935 u59 59) u61 61),Z4108⟩,⟨Z692,Z2018,Z3496,Z692⟩,⟨Z1069,(R u60 Z2242 60),Z3854,Z1069⟩,⟨Z1394,(R u98 (R u82 Z2586 82) 98),Z3998,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1508,(R Z2699 u124 124),Z4031⟩,⟨Z406,(R u98 Z1840 98),(R u127 (R u123 Z3056 123) 127),Z4144⟩,⟨Z795,Z2063,Z3688,Z795⟩,⟨(R Z1176 u95 95),Z2329,Z3900,(R Z1176 u95 95)⟩⟩,⟨⟨Z159,Z1541,Z2767,Z4050⟩,⟨Z512,Z1905,(R (R Z3226 u125 125) u128 128),Z512⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2126 34),Z3760,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1217,Z2369,(R Z3925 u76 76),Z1217⟩⟩,⟨⟨Z262,(R u34 (R u1 Z1668 1) 34),(R (R Z2883 u55 55) u64 64),Z4070⟩,⟨(R u79 Z646 79),(R (R Z1982 u47 47) u55 55),Z3397,(R u79 Z646 79)⟩,⟨(R u82 Z1007 82),(R u123 Z2206 123),Z3823,(R u82 Z1007 82)⟩,⟨(R u18 Z1303 18),Z2499,Z3956,(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z343 79),Z1765,(R Z2963 u125 125),Z4114⟩,⟨Z707,Z2025,Z3613,Z707⟩,⟨(R u18 Z1089 18),(R (R Z2272 u76 76) u124 124),Z3861,(R u18 Z1089 18)⟩,⟨(R u60 Z1414 60),(R (R Z2616 u55 55) u59 59),Z4008,(R u60 Z1414 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1527,Z2732,(R Z4036 u91 91)⟩,⟨(R u65 Z443 65),Z1866,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4158⟩,⟨(R u82 (R u65 Z859 65) 82),Z2068,Z3719,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2338,Z3906,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R u63 (R u31 Z1557 31) 63),Z2782,Z4055⟩,⟨(R u79 Z551 79),(R u98 Z1932 98),Z3318,(R u79 Z551 79)⟩,⟨Z949,(R u98 Z2148 98),Z3764,Z949⟩,⟨Z1225,Z2380,(R Z3933 u76 76),Z1225⟩⟩,⟨⟨Z304,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4075⟩,⟨(R u79 Z656 79),(R (R Z2005 u111 111) u119 119),Z3436,(R u79 Z656 79)⟩,⟨Z1021,(R u60 Z2226 60),Z3829,Z1021⟩,⟨(R u82 Z1328 82),(R Z2538 u97 97),Z3982,(R u82 Z1328 82)⟩⟩,⟨⟨Z349,(R Z1794 u97 97),(R u60 Z2969 60),Z4125⟩,⟨(R Z721 u80 80),Z2040,Z3639,(R Z721 u80 80)⟩,⟨(R u82 Z1108 82),Z2281,Z3866,(R u82 Z1108 82)⟩,⟨Z1447,(R Z2643 u119 119),Z4018,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1532,(R (R Z2747 u119 119) u125 125),(R Z4041 u91 91)⟩,⟨(R u65 Z450 65),Z1881,Z3177,(R u65 Z450 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2083,Z3735,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1198,Z2356,Z3911,Z1198⟩⟩,⟨⟨(R u65 Z231 65),(R u63 (R u31 Z1568 31) 63),Z2793,Z4059⟩,⟨Z587,(R u98 Z1943 98),Z3328,Z587⟩,⟨(R Z967 u91 91),(R u98 Z2158 98),Z3786,(R Z967 u91 91)⟩,⟨Z1235,(R (R Z2459 u47 47) u64 64),Z3942,Z1235⟩⟩,⟨⟨Z329,(R u98 Z1742 98),Z2920,Z4103⟩,⟨(R u79 Z660 79),Z2011,Z3454,(R u79 Z660 79)⟩,⟨Z1058,(R u60 Z2231 60),Z3833,Z1058⟩,⟨(R u31 Z1342 31),(R u34 (R u18 Z2560 18) 34),Z3986,(R u31 Z1342 31)⟩⟩,⟨⟨Z378,(R u34 Z1803 34),Z2990,Z4129⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2051,Z3670,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2302 u47 47) u61 61),Z3876,(R u82 Z1115 82)⟩,⟨Z1481,(R u60 Z2655 60),Z4023,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1497 u95 95) u125 125),Z2692,Z4028⟩,⟨(R Z401 u80 80),(R u98 Z1837 98),(R Z3015 u124 124),Z4137⟩,⟨Z789,Z2060,Z3683,Z789⟩,⟨Z1158,(R (R Z2326 u111 111) u125 125),(R Z3895 u76 76),Z1158⟩⟩,⟨⟨(R u65 Z130 65),Z1538,Z2755,(R Z4046 u91 91)⟩,⟨Z491,(R Z1901 u97 97),Z3222,Z491⟩,⟨(R u82 Z910 82),(R Z2112 u97 97),Z3756,(R u82 Z910 82)⟩,⟨Z1214,Z2363,(R Z3922 u76 76),Z1214⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2872,Z4067⟩,⟨Z627,Z1959,Z3341,Z627⟩,⟨(R u82 Z997 82),(R (R Z2193 u47 47) u59 59),Z3801,(R u82 Z997 82)⟩,⟨(R Z1285 u91 91),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3951,(R Z1285 u91 91)⟩⟩,⟨⟨(R u79 Z335 79),Z1754,(R u123 Z2940 123),Z4109⟩,⟨Z693,Z2019,Z3498,Z693⟩,⟨Z1070,(R u60 Z2243 60),Z3858,Z1070⟩,⟨(R u60 Z1401 60),(R u98 (R u82 Z2587 82) 98),Z4000,(R u60 Z1401 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1510,Z2700,Z4033⟩,⟨(R u1 Z415 1),Z1850,(R u127 (R u123 Z3061 123) 127),Z4152⟩,⟨Z796,Z2064,Z3708,Z796⟩,⟨(R (R Z1177 u95 95) u119 119),Z2332,(R Z3901 u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1542,Z2768,Z4051⟩,⟨Z516,(R u34 Z1906 34),(R (R Z3227 u125 125) u128 128),Z516⟩,⟨Z917,(R u34 Z2137 34),Z3761,Z917⟩,⟨Z1218,Z2370,(R Z3928 u76 76),Z1218⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1669 1) 34),(R (R Z2884 u55 55) u64 64),Z4072⟩,⟨(R u79 Z647 79),(R (R Z1983 u47 47) u55 55),Z3399,(R u79 Z647 79)⟩,⟨(R u82 Z1009 82),(R u123 Z2216 123),Z3826,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),Z2513,Z3957,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z344 79),Z1766,Z2965,Z4119⟩,⟨(R Z718 u80 80),Z2028,Z3620,(R Z718 u80 80)⟩,⟨(R u18 Z1095 18),(R (R Z2273 u76 76) u124 124),Z3862,(R u18 Z1095 18)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R Z2619 u55 55) u59 59),Z4010,(R (R (R Z1443 u76 76) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1528,Z2733,(R Z4038 u91 91)⟩,⟨(R u65 Z446 65),Z1867,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4159⟩,⟨(R u82 (R u65 Z862 65) 82),Z2070,Z3721,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,Z2339,Z3907,Z1182⟩⟩,⟨⟨(R u1 Z212 1),(R u63 (R u31 Z1560 31) 63),Z2783,Z4056⟩,⟨(R u79 Z556 79),(R u98 Z1936 98),Z3323,(R u79 Z556 79)⟩,⟨Z950,(R u98 Z2152 98),Z3765,Z950⟩,⟨Z1226,Z2435,(R Z3935 u76 76),Z1226⟩⟩,⟨⟨Z307,(R u98 Z1737 98),(R (R Z2909 u119 119) u128 128),Z4076⟩,⟨(R u79 Z657 79),(R (R Z2008 u111 111) u119 119),Z3439,(R u79 Z657 79)⟩,⟨Z1023,Z2227,Z3830,Z1023⟩,⟨(R u82 Z1329 82),(R Z2539 u97 97),(R Z3983 u91 91),(R u82 Z1329 82)⟩⟩,⟨⟨Z353,(R Z1796 u97 97),Z2971,Z4126⟩,⟨Z722,Z2042,Z3641,Z722⟩,⟨(R u82 Z1109 82),(R (R Z2297 u47 47) u61 61),Z3873,(R u82 Z1109 82)⟩,⟨(R Z1472 u61 61),Z2647,Z4019,(R Z1472 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1533,(R (R Z2748 u119 119) u125 125),(R Z4042 u91 91)⟩,⟨Z459,Z1892,(R (R Z3198 u61 61) u64 64),Z459⟩,⟨(R u82 Z902 82),Z2096,Z3737,(R u82 Z902 82)⟩,⟨Z1202,Z2358,Z3913,Z1202⟩⟩,⟨⟨(R u65 Z232 65),(R u63 (R u31 Z1571 31) 63),Z2802,Z4060⟩,⟨Z588,(R u98 Z1944 98),Z3333,Z588⟩,⟨Z970,(R u98 Z2160 98),Z3787,Z970⟩,⟨Z1267,(R (R Z2460 u47 47) u64 64),Z3943,Z1267⟩⟩,⟨⟨(R u79 Z331 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z4104⟩,⟨Z663,Z2014,Z3458,Z663⟩,⟨Z1063,(R u60 Z2233 60),Z3837,Z1063⟩,⟨(R u31 Z1346 31),(R u34 (R u18 Z2561 18) 34),Z3988,(R u31 Z1346 31)⟩⟩,⟨⟨Z379,Z1824,Z2997,Z4130⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2052,Z3671,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2309,Z3877,(R u82 Z1119 82)⟩,⟨Z1490,(R u60 Z2664 60),Z4024,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1499 u95 95) u125 125),(R Z2695 u124 124),Z4029⟩,⟨(R Z403 u80 80),(R u98 Z1838 98),(R Z3017 u124 124),Z4140⟩,⟨Z790,Z2061,Z3684,Z790⟩,⟨Z1161,(R Z2327 u125 125),Z3896,Z1161⟩⟩,⟨⟨Z146,Z1539,Z2761,(R Z4047 u91 91)⟩,⟨Z492,(R Z1903 u97 97),(R (R Z3224 u125 125) u128 128),Z492⟩,⟨(R u82 Z912 82),(R Z2115 u97 97),Z3758,(R u82 Z912 82)⟩,⟨Z1215,Z2367,(R (R Z3923 u76 76) u91 91),Z1215⟩⟩,⟨⟨Z249,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4068⟩,⟨Z628,Z1971,Z3392,Z628⟩,⟨(R u82 Z998 82),(R (R Z2195 u47 47) u59 59),Z3803,(R u82 Z998 82)⟩,⟨(R Z1287 u91 91),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3952,(R Z1287 u91 91)⟩⟩,⟨⟨(R u79 Z340 79),Z1763,(R u123 Z2952 123),Z4110⟩,⟨Z694,Z2020,Z3543,Z694⟩,⟨Z1072,Z2250,Z3859,Z1072⟩,⟨(R u60 Z1404 60),Z2594,Z4004,(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1516,(R (R Z2724 u55 55) u61 61),(R Z4034 u91 91)⟩,⟨(R u1 Z420 1),Z1852,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4153⟩,⟨(R u18 (R u1 Z833 1) 18),Z2065,Z3716,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2333,Z3902,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z194,Z1551,Z2778,Z4053⟩,⟨Z522,(R u34 Z1922 34),(R Z3229 u128 128),Z522⟩,⟨Z937,Z2140,Z3762,Z937⟩,⟨Z1222,Z2371,(R Z3930 u76 76),Z1222⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R Z1729 u2 2) 34),Z2901,Z4073⟩,⟨(R u79 Z648 79),(R (R Z1984 u47 47) u55 55),Z3427,(R u79 Z648 79)⟩,⟨(R u82 Z1010 82),(R Z2218 u111 111),Z3827,(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),Z2525,Z3960,(R u82 Z1319 82)⟩⟩,⟨⟨Z345,Z1782,(R u60 Z2966 60),Z4123⟩,⟨(R Z719 u80 80),Z2031,Z3632,(R Z719 u80 80)⟩,⟨(R u82 Z1103 82),(R (R Z2274 u76 76) u124 124),Z3863,(R u82 Z1103 82)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R Z2620 u55 55) u59 59),Z4016,(R (R (R Z1444 u76 76) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1529,Z2736,(R Z4039 u91 91)⟩,⟨(R u65 Z447 65),Z1875,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4161⟩,⟨(R u82 (R u65 Z864 65) 82),Z2076,Z3722,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,Z2345,Z3908,Z1191⟩⟩,⟨⟨(R u65 Z225 65),(R u63 (R u31 Z1562 31) 63),Z2787,Z4057⟩,⟨(R (R Z562 u76 76) u91 91),(R u98 Z1937 98),Z3325,(R (R Z562 u76 76) u91 91)⟩,⟨Z962,(R u98 Z2154 98),Z3773,Z962⟩,⟨Z1228,(R (R Z2456 u47 47) u64 64),(R Z3936 u76 76),Z1228⟩⟩,⟨⟨Z310,(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z4078⟩,⟨(R u79 Z658 79),(R (R Z2009 u111 111) u119 119),Z3451,(R u79 Z658 79)⟩,⟨Z1051,(R u60 Z2229 60),Z3831,Z1051⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),(R Z3984 u91 91),(R u82 Z1332 82)⟩⟩,⟨⟨Z354,Z1799,(R u60 Z2977 60),Z4127⟩,⟨(R Z723 u80 80),Z2045,Z3652,(R Z723 u80 80)⟩,⟨(R u82 Z1113 82),(R (R Z2299 u47 47) u61 61),Z3874,(R u82 Z1113 82)⟩,⟨Z1478,(R u60 Z2652 60),Z4020,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1534,(R (R Z2750 u119 119) u125 125),(R Z4043 u91 91)⟩,⟨Z460,Z1894,(R (R Z3199 u61 61) u64 64),Z460⟩,⟨(R u82 Z906 82),Z2100,Z3738,(R u82 Z906 82)⟩,⟨Z1210,Z2359,Z3914,Z1210⟩⟩,⟨⟨(R u65 Z233 65),Z1643,Z2804,Z4061⟩,⟨Z590,(R u98 Z1948 98),Z3335,Z590⟩,⟨(R u18 Z974 18),(R u98 Z2163 98),Z3789,(R u18 Z974 18)⟩,⟨Z1268,(R Z2461 u64 64),(R Z3944 u91 91),Z1268⟩⟩,⟨⟨Z332,Z1746,(R (R Z2933 u59 59) u61 61),Z4105⟩,⟨Z669,Z2015,Z3488,Z669⟩,⟨Z1064,Z2236,Z3840,Z1064⟩,⟨(R u31 Z1347 31),(R u98 (R u82 Z2577 82) 98),Z3994,(R u31 Z1347 31)⟩⟩,⟨⟨Z382,(R u98 Z1826 98),Z2998,Z4132⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2054,Z3679,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2311,Z3878,(R u82 Z1120 82)⟩,⟨(R Z1494 u95 95),(R u60 Z2665 60),Z4025,(R Z1494 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
