import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2545478 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443154611) (lf 53332555817045) (lf 3440987)) (node (lf 3422773267) (lf 1441187618913452080) (lf 1621357445551554600) (lf 113259361976336)) (node (lf 368681) (lf 5436448781) (lf 16309313747) (lf 128657222615126)) (node (lf 15906250925) (lf 1089990970954113170) (lf 3522845) (lf 15906250925))) (node (node (lf 1140924423) (lf 4362543157) (lf 139103322218709) (lf 3539303)) (node (lf 712727) (lf 56630687948871) (lf 129758144512202) (lf 128653330300956)) (node (lf 127004935774343) (lf 114912858267791) (lf 1892567) (lf 1835104)) (node (lf 96218677297294) (lf 48934106587207) (lf 3277107) (lf 96218677297294))) (node (node (lf 15944059559947) (lf 103366643826858) (lf 12987084341976450695256) (lf 3375473)) (node (lf 12550643867) (lf 7047028807) (lf 139104127639725) (lf 113262180548666)) (node (lf 15637881001) (lf 123709085573325) (lf 1139544861982818492) (lf 15637881001)) (node (lf 106114751783057) (lf 53332287348821) (lf 3408193) (lf 106114751783057))) (node (node (lf 13892706439) (lf 106115557187765) (lf 1892455) (lf 3375485)) (node (lf 10478164998020038606868) (lf 12175328519691929477130) (lf 132506990739632) (lf 131954281152576)) (node (lf 129205167055019) (lf 63228026200147) (lf 3326211) (lf 129205167055019)) (node (lf 7717937171) (lf 12765570287955625001034) (lf 3342667) (lf 7717937171)))) (node (node (node (lf 1204363) (lf 9002857885867424759956) (lf 51133398229021) (lf 3318163)) (node (lf 12013723795) (lf 11806492703664571351088) (lf 128108541313192) (lf 126453501706256)) (node (lf 1482925) (lf 15906480331) (lf 68727329415253) (lf 138552827412566)) (node (lf 1360113478899417126) (lf 6241853525) (lf 3260709) (lf 1360113478899417126))) (node (node (lf 1138699) (lf 12886417576) (lf 139103053652125) (lf 3342697)) (node (lf 3825393685) (lf 118211393167559) (lf 1941613) (lf 102266258800686)) (node (lf 126455112851590) (lf 114363102478478) (lf 68727329366077) (lf 1884262)) (node (lf 26941189333009) (lf 12617996333166656798742) (lf 3473719) (lf 26941189333009))) (node (node (lf 43431850270731) (lf 1548349) (lf 15101305049) (lf 3359091)) (node (lf 120409073885339) (lf 14564270279) (lf 1080994218401956012) (lf 126456320278586)) (node (lf 58827831877675) (lf 132506252353743) (lf 8658067553) (lf 58827831877675)) (node (lf 132504104607917) (lf 5973401673) (lf 3522881) (lf 132504104607917))) (node (node (lf 44533509398543) (lf 139100906021037) (lf 1612345848116068390) (lf 3539325)) (node (lf 14832607389) (lf 129207314800843) (lf 1990771) (lf 117661569302606)) (node (lf 1053944579064430763) (lf 12470404365078758055954) (lf 3482023) (lf 1053944579064430763)) (node (lf 133603213598867) (lf 12765570287405265141786) (lf 3457359) (lf 133603213598867)))) (node (node (node (lf 4764917767) (lf 170428060712982) (lf 53332555702301) (lf 3514795)) (node (lf 14161436819) (lf 630857) (lf 1630362445917470794) (lf 1179664)) (node (lf 56628003282983) (lf 1695823) (lf 139104664576181) (lf 131956025983066)) (node (lf 97318524510375) (lf 16443416787) (lf 3309867) (lf 97318524510375))) (node (node (lf 2885902347) (lf 32439015923739) (lf 6510338139) (lf 3457387)) (node (lf 1261056277933637652) (lf 127008023109831) (lf 68726792478765) (lf 119858445107246)) (node (lf 3825606697) (lf 53331750412365) (lf 139104664527069) (lf 1917034)) (node (lf 35737416605713) (lf 14564384967) (lf 3391803) (lf 35737416605713))) (node (node (lf 9731956875) (lf 68723839311931) (lf 1859683) (lf 3506547)) (node (lf 14698111115) (lf 14027399305) (lf 62129722695729) (lf 1523770)) (node (lf 58827831861259) (lf 132505178579089) (lf 8657838145) (lf 58827831861259)) (node (lf 7084346957107568115856) (lf 123709622509769) (lf 3227973) (lf 7084346957107568115856))) (node (node (lf 10035389090457605734408) (lf 139101174472861) (lf 128108608413863) (lf 3441023)) (node (lf 10335993998) (lf 981897982156300426) (lf 1666395641519685682) (lf 128656685744206)) (node (lf 3288703019) (lf 133605361361107) (lf 3162383) (lf 3288703019)) (node (lf 133053390676114) (lf 120410684874907) (lf 3359063) (lf 133053390676114)))) (node (node (node (lf 11208417415) (lf 466997) (lf 139103322218715) (lf 3408231)) (node (lf 98966516703378) (lf 1745101) (lf 130307900334283) (lf 117658213859356)) (node (lf 56628003266567) (lf 12322848423588720590862) (lf 134706416484532) (lf 126458870415456)) (node (lf 792729753094504590) (lf 14564368533) (lf 3457327) (lf 792729753094504590))) (node (node (lf 13624270987) (lf 11584825526706189451290) (lf 6376087631) (lf 3244397)) (node (lf 32437539397651) (lf 1035941177416278150) (lf 139104396091627) (lf 133052584837166)) (node (lf 12416524455) (lf 53331750412305) (lf 139104597410012) (lf 138554572243056)) (node (lf 106114751783085) (lf 14430134423) (lf 3522875) (lf 106114751783085))) (node (node (lf 11745222795) (lf 68723839311925) (lf 133606435250403) (lf 3252619)) (node (lf 8043618171440365453450) (lf 58829174317131) (lf 132507057856721) (lf 119859653066816)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 3219847) (lf 129204361732267)) (node (lf 3959857203) (lf 123159866671304) (lf 3162439) (lf 3959857203))) (node (node (lf 1204243) (lf 9298010295745849426076) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 1581201) (lf 5436448843) (lf 16443662515) (lf 138552290541646)) (node (lf 11879686315) (lf 133605361344659) (lf 3424537) (lf 11879686315)) (node (lf 3825639445) (lf 120960977551514) (lf 3490135) (lf 3825639445))))) (node (node (node (node (lf 141838208024582) (lf 12685090997) (lf 53332555817037) (lf 3473755)) (node (lf 10403094675) (lf 1441222253865304120) (lf 132506789404873) (lf 117657408552976)) (node (lf 160532187676712) (lf 7315628109) (lf 16309313715) (lf 131955757547606)) (node (lf 15906349229) (lf 1744981) (lf 3178789) (lf 15906349229))) (node (node (lf 4899086345) (lf 4362543145) (lf 139103322218701) (lf 3178857)) (node (lf 14429642899) (lf 56630151012359) (lf 129758144512170) (lf 131951865233436)) (node (lf 127005338427527) (lf 113813078204559) (lf 16242229462) (lf 138553498501216)) (node (lf 1450033) (lf 48934106587159) (lf 3359031) (lf 1450033))) (node (node (lf 24740957921293) (lf 103366643826842) (lf 12987084341976450695248) (lf 3457393)) (node (lf 14698127515) (lf 5973352521) (lf 139104396091597) (lf 117660227125306)) (node (lf 1400875) (lf 132505178595533) (lf 1056863) (lf 1400875)) (node (lf 132504104607919) (lf 5973401685) (lf 3440961) (lf 132504104607919))) (node (node (lf 113811198697607) (lf 106115557187757) (lf 56631493189671) (lf 3391869)) (node (lf 10478164998020038606860) (lf 120410416455883) (lf 132506990543024) (lf 133053792796736)) (node (lf 129204361715851) (lf 63228026216531) (lf 3350935) (lf 129204361715851)) (node (lf 11289920815357093109778) (lf 12765570287955625000986) (lf 3359055) (lf 11289920815357093109778)))) (node (node (node (lf 9799024774) (lf 3825623079) (lf 68725718605853) (lf 3375457)) (node (lf 14161207443) (lf 12953559217) (lf 131957033337000) (lf 128652524994576)) (node (lf 12081004712) (lf 14832771277) (lf 68727329415221) (lf 123159932829786)) (node (lf 1360113478899417102) (lf 5973385237) (lf 3326245) (lf 1360113478899417102))) (node (node (lf 1812062219) (lf 1531963) (lf 8265136760400524181660) (lf 3359083)) (node (lf 3825393673) (lf 127007486189767) (lf 68727060930667) (lf 105564793733166)) (node (lf 1384489) (lf 114363102445710) (lf 14020102025498824900700) (lf 138553901154406)) (node (lf 35737416622097) (lf 12617996332616565440534) (lf 3506487) (lf 35737416622097))) (node (node (lf 43431850270727) (lf 35738222026805) (lf 15101305041) (lf 3391859)) (node (lf 12550627475) (lf 15638012103) (lf 1135037413930401964) (lf 128655343566906)) (node (lf 32438747488267) (lf 123709085573265) (lf 8658067521) (lf 32438747488267)) (node (lf 132503030833297) (lf 6510288981) (lf 3547567) (lf 132503030833297))) (node (node (lf 10035244958226898321416) (lf 139100906021021) (lf 1612345298024710182) (lf 3359103)) (node (lf 1269911) (lf 120410416439435) (lf 64329148555347) (lf 119860592590926)) (node (lf 1053937981860438154) (lf 120410953392339) (lf 3514795) (lf 1053937981860438154)) (node (lf 102266662445202) (lf 121510733439179) (lf 3490127) (lf 102266662445202)))) (node (node (node (lf 10134610055) (lf 170427658059798) (lf 68725987057693) (lf 3162467)) (node (lf 7748434236364146507923) (lf 178126521466952) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 6912548903) (lf 12322848423588720623686) (lf 139104664330421) (lf 133055537627226)) (node (lf 97318524510351) (lf 14295916693) (lf 3359023) (lf 97318524510351))) (node (node (lf 5033385995) (lf 1414163272303001642) (lf 6510338135) (lf 3506539)) (node (lf 1261056277933637640) (lf 118211393151111) (lf 13429734148749316948012) (lf 123156980039726)) (node (lf 7046832169) (lf 44535523155985) (lf 139104664527037) (lf 138554169589866)) (node (lf 35737416572945) (lf 119311441649815) (lf 3440955) (lf 35737416572945))) (node (node (lf 9731956871) (lf 33539064438813) (lf 63229100089443) (lf 3539315)) (node (lf 14698373275) (lf 15638143177) (lf 62129454063665) (lf 138550948364346)) (node (lf 10994520702001000833034) (lf 132506252353737) (lf 3162371) (lf 10994520702001000833034)) (node (lf 8855234388183685070992) (lf 123159866687700) (lf 3260741) (lf 8855234388183685070992))) (node (node (lf 11879456911) (lf 139100905971869) (lf 15504007367) (lf 3473791)) (node (lf 1286289) (lf 1053955576194228362) (lf 1666395090623021106) (lf 131955220676686)) (node (lf 7315234859) (lf 120410819158163) (lf 3490065) (lf 7315234859)) (node (lf 1482805) (lf 120960977617098) (lf 3408215) (lf 1482805)))) (node (node (node (lf 13355901063) (lf 4362543145) (lf 139103053766869) (lf 3424615)) (node (lf 1237015) (lf 14228750536) (lf 130307900334251) (lf 119857237147676)) (node (lf 10847144907794660253702) (lf 12322848423038629232654) (lf 138554908508340) (lf 128657893703776)) (node (lf 96768768688294) (lf 16443482325) (lf 3506479) (lf 96768768688294))) (node (node (lf 11476885643) (lf 1414162721943142426) (lf 6376054863) (lf 3309933)) (node (lf 32437539397643) (lf 1035945575462789254) (lf 132507057873101) (lf 1425454)) (node (lf 15637749927) (lf 62127843434513) (lf 139104597409980) (lf 1982578)) (node (lf 132503030849709) (lf 14430036119) (lf 3277117) (lf 132503030849709))) (node (node (lf 13892706443) (lf 68723839311917) (lf 15705358563) (lf 3449251)) (node (lf 1286173) (lf 58829040082955) (lf 132507057660081) (lf 123158187999296)) (node (lf 102815948431499) (lf 8855446076609772716176) (lf 3227907) (lf 102815948431499)) (node (lf 7717953587) (lf 1794139) (lf 3211591) (lf 7717953587))) (node (node (lf 1812127763) (lf 9298023808193998979228) (lf 1908841) (lf 95667175669776)) (node (lf 1843345) (lf 6241755211) (lf 134706483716307) (lf 119861129461846)) (node (lf 12684992683) (lf 981902380739747986) (lf 3244315) (lf 12684992683)) (node (lf 7852204085) (lf 990912328639266970) (lf 3539287) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 68725987057755) (lf 3490139)) (node (lf 12013707411) (lf 1441222253865304112) (lf 132506789404841) (lf 119856431841296)) (node (lf 1417385) (lf 14027432139) (lf 1099011914909499570) (lf 133055269191766)) (node (lf 1433647) (lf 7852433491) (lf 3195173) (lf 1433647))) (node (node (lf 92368641532038) (lf 12886417588) (lf 139103322218653) (lf 3211625)) (node (lf 14429642887) (lf 12027664488512367419398) (lf 129758144315562) (lf 1277980)) (node (lf 95668787273862) (lf 114363102478534) (lf 2072701) (lf 131956831289446)) (node (lf 35737416622125) (lf 12617996333166656897094) (lf 3408183) (lf 35737416622125))) (node (node (lf 42333143965709) (lf 103366643761306) (lf 12987084341976450662480) (lf 3482023)) (node (lf 102814874558611) (lf 7047159881) (lf 139104396091565) (lf 119859250413626)) (node (lf 32438747504683) (lf 123709085573321) (lf 25636634718) (lf 32438747504683)) (node (lf 132503030849681) (lf 53332287348809) (lf 3473729) (lf 132503030849681))) (node (node (lf 13892968591) (lf 139101174472891) (lf 1612345848116297798) (lf 3416479)) (node (lf 12684861595) (lf 129206509478091) (lf 132506722107568) (lf 1572928)) (node (lf 129205167022219) (lf 50033618214931) (lf 3416479) (lf 129205167022219)) (node (lf 102816485367955) (lf 12765570287955624935450) (lf 3408207) (lf 102816485367955)))) (node (node (node (lf 1543626759) (lf 170428060811302) (lf 68725987057749) (lf 3440993)) (node (lf 12013756563) (lf 12953526449) (lf 1925227) (lf 131951059927056)) (node (lf 1368103) (lf 15906513101) (lf 1675407238955171892) (lf 126458467762266)) (node (lf 1360113478899384334) (lf 14564368595) (lf 3162407) (lf 1360113478899384334))) (node (node (lf 2885804043) (lf 33539064487979) (lf 9298154428528259072156) (lf 3391851)) (node (lf 5973155863) (lf 113812943986823) (lf 62129722712109) (lf 113261375242286)) (node (lf 3288670247) (lf 113813011087502) (lf 14020102025498824769596) (lf 131957099724906)) (node (lf 62126769446959) (lf 119311441748167) (lf 3522871) (lf 62126769446959))) (node (node (lf 43433863553039) (lf 35738222026797) (lf 15101272273) (lf 3424627)) (node (lf 14698111123) (lf 14564335817) (lf 1135039063399170220) (lf 131953878499386)) (node (lf 58827831894059) (lf 132505178595473) (lf 8657969249) (lf 58827831894059)) (node (lf 132504104607913) (lf 6510288969) (lf 3178821) (lf 132504104607913))) (node (node (lf 10035389073414974177288) (lf 139101174472885) (lf 15638257891) (lf 3383707)) (node (lf 1269903) (lf 129206509461643) (lf 1666395641519816786) (lf 123159127523406)) (node (lf 1053944578930204810) (lf 133605092925651) (lf 3547567) (lf 1053944578930204810)) (node (lf 133053390684339) (lf 121510733439131) (lf 3162451) (lf 133053390684339)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 123709890978005) (lf 3342691)) (node (lf 1946329107) (lf 1679561) (lf 1630362445917274154) (lf 105563585773596)) (node (lf 3154436103) (lf 12322785372643846045710) (lf 138554908754132) (lf 1785946)) (node (lf 97318524477583) (lf 14832836821) (lf 3408175) (lf 97318524477583))) (node (node (lf 10403045515) (lf 1414163272303001626) (lf 6510338127) (lf 3539307)) (node (lf 1261056277933621256) (lf 127007486173319) (lf 13429788191944845393964) (lf 126455514972206)) (node (lf 7046766601) (lf 53331750412361) (lf 139104664395965) (lf 133057014022256)) (node (lf 62126769446929) (lf 14430134471) (lf 3473723) (lf 62126769446929))) (node (node (lf 11745239183) (lf 68723570860061) (lf 194620672491619) (lf 3277173)) (node (lf 120409073868947) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 113262583201856)) (node (lf 10994736874783114616842) (lf 132505178546321) (lf 3187075) (lf 10994736874783114616842)) (node (lf 8855301943827363070096) (lf 119311374647496) (lf 3293509) (lf 8855301943827363070096))) (node (node (lf 14026940559) (lf 139100905906333) (lf 15504007335) (lf 3506559)) (node (lf 1581213) (lf 1053962173263995018) (lf 16443662563) (lf 133054732320846)) (node (lf 3288702989) (lf 133605361377491) (lf 3522833) (lf 3288702989)) (node (lf 4094074931) (lf 990912328639266970) (lf 3424599) (lf 4094074931)))) (node (node (node (lf 13356032135) (lf 532537) (lf 139103053766861) (lf 3457383)) (node (lf 188435) (lf 1630279) (lf 130307900137643) (lf 123155772080156)) (node (lf 96218610196615) (lf 114912858300615) (lf 1990887) (lf 131956428636256)) (node (lf 96768768688270) (lf 9003002018649834406036) (lf 3522863) (lf 96768768688270))) (node (node (lf 13624369291) (lf 103916399583387) (lf 70925010313297) (lf 3342701)) (node (lf 50031738724379) (lf 1646665) (lf 132507057873069) (lf 138550143057966)) (node (lf 12416589993) (lf 53331750395921) (lf 139104597278908) (lf 138554706460786)) (node (lf 106114751783081) (lf 972895731106496662) (lf 3350935) (lf 106114751783081))) (node (node (lf 113811198697611) (lf 68723839311901) (lf 16242229475) (lf 3187075)) (node (lf 51131384569883) (lf 58829979639883) (lf 132506789224625) (lf 126456722931776)) (node (lf 129205167038635) (lf 1728595) (lf 3285391) (lf 129205167038635)) (node (lf 3959840787) (lf 52232909905995) (lf 3342663) (lf 3959840787))) (node (node (lf 3422740499) (lf 1581121) (lf 62129454243913) (lf 102264245534736)) (node (lf 1843393) (lf 7315497035) (lf 134706483716275) (lf 123159664394326)) (node (lf 15906218155) (lf 1089988771796639890) (lf 3391773) (lf 15906218155)) (node (lf 12416622771) (lf 120410617757850) (lf 3359067) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 16443220149) (lf 53332555816989) (lf 3539291)) (node (lf 10403111059) (lf 1441222253865271344) (lf 132506789159081) (lf 123154966773776)) (node (lf 1482921) (lf 14832738507) (lf 2007157) (lf 1753174)) (node (lf 25841409253391) (lf 5704933397) (lf 3227941) (lf 25841409253391))) (node (node (lf 109962438246537) (lf 12416614568) (lf 139103053717661) (lf 3309929)) (node (lf 117657878806662) (lf 12027736546106405347334) (lf 129207784521898) (lf 138548935098396)) (node (lf 126455515512999) (lf 936862535504150670) (lf 68727329366109) (lf 133056342933606)) (node (lf 35737416622121) (lf 12617996333166656897046) (lf 3424567) (lf 35737416622121))) (node (node (lf 1171471) (lf 102816283967642) (lf 12987084341976316444752) (lf 3539313)) (node (lf 102814874558603) (lf 14027399367) (lf 139104127393965) (lf 123157785346106)) (node (lf 58827026571307) (lf 132505178595529) (lf 8658067569) (lf 58827026571307)) (node (lf 106114751766673) (lf 6510288983) (lf 3506497) (lf 106114751766673))) (node (node (lf 7600842263877932630150) (lf 139100906021045) (lf 1612345848116297766) (lf 3506557)) (node (lf 14832345243) (lf 129207314784459) (lf 1085497268139327664) (lf 138551351017536)) (node (lf 837765199746654346) (lf 63228026183699) (lf 3449251) (lf 837765199746654346)) (node (lf 133603213615283) (lf 12765561280206010400794) (lf 3440975) (lf 133603213615283)))) (node (node (node (lf 2617434119) (lf 170428060811286) (lf 68725987057741) (lf 3490145)) (node (lf 14161240211) (lf 106115490054320) (lf 59930565173323) (lf 133050571571216)) (node (lf 3154452519) (lf 15906611405) (lf 139104664576213) (lf 128657491050586)) (node (lf 1360112928808026126) (lf 14832804051) (lf 3244331) (lf 1360112928808026126))) (node (node (lf 5033287691) (lf 33539064422427) (lf 9298167940976408625308) (lf 3441003)) (node (lf 5973155849) (lf 118210990497927) (lf 68726792478797) (lf 117659421818926)) (node (lf 7046766631) (lf 1712209) (lf 14020102025498287898684) (lf 133056611369066)) (node (lf 62125695688721) (lf 14564384979) (lf 3359035) (lf 62125695688721))) (node (node (lf 9961593089371192508422) (lf 35738222026781) (lf 123709823844560) (lf 3473779)) (node (lf 12550627467) (lf 15638077641) (lf 1974385) (lf 133053390143546)) (node (lf 58827026554891) (lf 132506252353741) (lf 8657969217) (lf 58827026554891)) (node (lf 132504104607889) (lf 123709622509781) (lf 3195205) (lf 132504104607889))) (node (node (lf 10035389090457605750792) (lf 139101174472877) (lf 15638257831) (lf 3408255)) (node (lf 1237135) (lf 129207314768011) (lf 1666395641519816754) (lf 126457662455886)) (node (lf 1417261) (lf 118211795902611) (lf 3383707) (lf 1417261)) (node (lf 133052988022930) (lf 121510733373595) (lf 3342675) (lf 133052988022930)))) (node (node (node (lf 13355835527) (lf 4362543157) (lf 123709890977997) (lf 3359079)) (node (lf 5704491029) (lf 1745097) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 6912598055) (lf 12322848423588720623630) (lf 138554908754100) (lf 138553095848026)) (node (lf 96218744414351) (lf 16443449557) (lf 3440943) (lf 96218744414351))) (node (node (lf 11476787339) (lf 1414163272302936090) (lf 6376087639) (lf 3178861)) (node (lf 1269787) (lf 963883583378350214) (lf 13429788193594314162220) (lf 131953073193006)) (node (lf 11879653543) (lf 62128917192783) (lf 139104127525053) (lf 1966192)) (node (lf 91882494649641645491191848) (lf 118211661586583) (lf 3506491) (lf 91882494649641645491191848))) (node (node (lf 13892722831) (lf 35738221977629) (lf 194621209395299) (lf 3342709)) (node (lf 120409073868939) (lf 1663051) (lf 13577380161131920359472) (lf 117660629778496)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 3195139) (lf 102816082665643)) (node (lf 1466419) (lf 123159866687688) (lf 3342661) (lf 1466419))) (node (node (lf 14027202705) (lf 7084401006900703232156) (lf 15503777959) (lf 3539327)) (node (lf 1843357) (lf 1679437) (lf 16443662547) (lf 1687630)) (node (lf 7315365933) (lf 120410953375891) (lf 3375385) (lf 7315365933)) (node (lf 7852171315) (lf 120960977617050) (lf 3473751) (lf 7852171315)))) (node (node (node (lf 7305658333200028598407) (lf 466985) (lf 139103053766813) (lf 3506535)) (node (lf 188423) (lf 56630151028807) (lf 129207851638955) (lf 126454307012636)) (node (lf 127005338443943) (lf 114912858300559) (lf 1990871) (lf 133055940280416)) (node (lf 96768768655502) (lf 1761367) (lf 3211569) (lf 96768768655502))) (node (node (lf 13624500363) (lf 102816351084699) (lf 12986944728738600517712) (lf 3285391)) (node (lf 10404224881745549475850) (lf 5436416071) (lf 139104127639757) (lf 105565599039546)) (node (lf 15637815465) (lf 62128917192721) (lf 139104060407996) (lf 2064508)) (node (lf 132503030849705) (lf 1777753) (lf 3375425) (lf 132503030849705))) (node (node (lf 11745222791) (lf 95509714816837451367415836) (lf 16242262243) (lf 3219847)) (node (lf 10478164980977407000588) (lf 12175328513094859710474) (lf 132506990739664) (lf 128655746220096)) (node (lf 102816082649227) (lf 50033618231379) (lf 3293443) (lf 102816082649227)) (node (lf 7718002739) (lf 50033349713947) (lf 3162443) (lf 7718002739))) (node (node (lf 5570224147) (lf 35738222010417) (lf 62129454243881) (lf 105562780467216)) (node (lf 123158188490896) (lf 7315529805) (lf 134706483585203) (lf 126458199326806)) (node (lf 12685025453) (lf 1089990970819895442) (lf 3490077) (lf 12685025453)) (node (lf 12685058227) (lf 1810525) (lf 3391835) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0634381af0d65 0x1aae0d781b50d55 0x1aac33d81ad0cfd 0x1d0e166829a8d57) (w 0x1d1619682c70651 0x165a3a3c66d0c2d 0x19b42df47498cb6 0x17262b685c88e97)) (q (w 0x164a3a6c1b5050d 0x19ac2a2474f8cda 0x19b433547518ade 0x11143a9c5450c16) (w 0x1d5e33685ae8eab 0xcfc34447598c16 0x15a430e475b8e4a 0x164a3afc46b0ebb))) (q (q (w 0xba41f947618e96 0x1d9618287428ec7 0x19b432047678656 0x196431c47698cd6) (w 0x12d614984b50ba2 0x6822b9c6110ae5 0x45c0c445d182c2 0xfcc27d84a08c73)) (q (w 0x1dae0d6828689f7 0x1db638884070d45 0x111233ac6750a89 0x10cc37d476f867e) (w 0x10dc38546fb8862 0xcb237dc6fb0dfa 0x7a400547678ece 0xb2c23884888ee3)))) (q (q (q (w 0xae41a1829a88e3 0x7f40f54773858e 0x5ec0be853a8eeb 0x1de63ab85be8eef) (w 0x12823bdc4b909bd 0x1844307477d8972 0x1e0622185c70eff 0x17aa3c1c6450bd1)) (q (w 0x1e162cd85eb8c22 0x17023c3c5670b4d 0x17f23c4c6630cca 0x1e2e30585fd8cda) (w 0x16c23c6c56b0b6d 0x1e34302478f8cca 0x1e063c082848f1b 0x162c14985630bad))) (q (q (w 0x105c1a2829a8f23 0x1e561bb800a8f27 0xa6a338c6710a89 0x1baa3cbc4230842) (w 0x1baa358c6b100ca 0x16623ccc00b00b6 0x17140c6879b8ad2 0x2c02d86ec8f3b)) (q (w 0x10d421d86fc8f3f 0x1bb403286b28f43 0x1e563ca83fc8f47 0x1e9636d84330dad) (w 0x10cc37480650d5d 0xeec19647a78f46 0x1eae1a0829a8f53 0x1eb606680d10015))))) (q (q (q (q (w 0x1ebe39184310e2d 0x16fc3d8c66d0b45 0x16aa3dac2110f67 0x196c2fa456b8ad6) (w 0x17c633685f08beb 0x15142cc86450ce5 0x16723dbc18d0b33 0x17ec0c6859d8ada)) (q (w 0x1eee2fa85e68f73 0x182a3dec41d0535 0x199433147bf8be2 0x1f0603280f08cc7) (w 0x6723e1c1b90215 0x15742d047c580ca 0xa4a0f1c58903c6 0x158c2c5455d8b9a))) (q (q (w 0x7e42eb85638206 0x22c1fb41f98526 0x16860de87c28b17 0x98c14781790481) (w 0x1f1e13282428f87 0x1b0a3e4c0d301e1 0x1ab23e5c6c70866 0x2a3e6c05b00b2)) (q (w 0x3c23e7c0cf0196 0x1f4e06787d180b2 0xa3a3eac1610949 0x1e3c2d247d78386) (w 0x1f6e10982350fb3 0xa123eec4590945 0x19b42f147df8f3a 0x17fe33285fe8bc7)))) (q (q (q (w 0x152c37247e18be6 0x1f962a786e48fc7 0x1c823f3c5490e41 0x154439047e98a9a) (w 0x1d242d347eb8dca 0x1fb617583f28e93 0x1fbe128824f0d4d 0x1514142874b0cd5)) (q (w 0x1b8a3a5c25d0cd7 0x1cca3f8c6d906c6 0x1c6a350c6a104ba 0x1dcc272473388a6) (w 0x138416784888ee7 0x1fa439b47f389c6 0xb3416984e48feb 0xb34182835a8fef))) (q (q (w 0x190a3fcc32b065a 0x102c38546438ad2 0xb523fdc69d0e46 0x129216ac3470906) (w 0x13323fec17b0306 0xa641ad47ff861a 0x19b43154801852e 0x200e15a832a8c57)) (q (w 0x892402c4330e41 0x89a112c229020e 0xa1a114c1050212 0x1e7414348078356) (w 0x19323cec5430356 0x202e2d988098cb6 0x2036196830505e9 0x19b4324480f8656)))))) (q (q (q (q (q (w 0x204625484e08cdb 0x1394270830d0995 0xbca40ac1411027 0x205e1fb83fd060e) (w 0x614358881980ca 0xdc05380f09037 0x7e159801e903b 0x1e2629687890505)) (q (w 0x1e7240fc1170e19 0xacc1964821822e 0xef2412c00b1047 0xb8c191842f072a) (w 0x3341bb83fd07ee 0x28c00548278146 0xbac415c0a51053 0x1cd2416c3fd01e2))) (q (q (w 0x1a0a417c7030a3e 0x132a418c68f0a3e 0x20ce27284e10686 0x20d6290851f0e4d) (w 0x20d437f851d0e09 0x20d614a84ca8dff 0x205441984890fe6 0x7f410182429067)) (q (w 0x2c07a8826906f 0x20b2413c05b00c2 0xef2416c0f10772 0xcb441cc7f907e2) (w 0x344075800b0566 0xa34419882d019a 0x1484413822901f2 0x89437b87070e2a)))) (q (q (q (w 0x20143908431086a 0x20ee2df82829067 0x20f614187790469 0x20fe0c787490419) (w 0x20fa420c749031d 0x5aa421c1df029a 0x90c123884582f6 0x16c03087cf108f)) (q (w 0x91c01b88449093 0x10e438548458486 0x2124069884b8dda 0x19742a9484d908a) (w 0x40c0018583109f 0x214e0a3814f10a3 0x1c7c421884d0d8d 0x21360eb8185008e))) (q (q (w 0x12b608184ad0901 0x142427683870169 0x40409a847f096e 0xb6c14983cb095a) (w 0xc0a78493092e 0x173431186370aae 0x176c2aa85590b06 0xb0400882a50bb2)) (q (w 0x186c108846708d6 0x15dc316864b0b4e 0x165c2b785650ace 0x10cc21a85930b2a) (w 0x15c33e40b588a6 0x14c34241018d82 0x40412380d30f9e 0x91a09ac4350862))))) (q (q (q (q (w 0x53e0a181d701da 0x1b1435f88270f95 0xa9621a84310d82 0x50c09a879d029e) (w 0x7840ed80b5031e 0x2d60eb80471086 0x209c418879d0dc5 0x1bd4389870500ae)) (q (w 0x10c421a8433016a 0x1b2a05ac047109a 0x10d40ef86f11092 0x61405a871b0e5e) (w 0x10cc38340b583ae 0x1c840a7c51f026b 0xc7c27240b5816a 0x6bc23d83fd0e06))) (q (q (w 0x13cc341846706ba 0x1c14069805708a6 0xb6e0d186fb0dd2 0x160c081850b0e7d) (w 0x4cc1b485ed0aaa 0x13cc2778467070a 0x209c371438788a6 0x1e414183870e26)) (q (w 0x91412481ff03de 0x150c03087cf048e 0x15bc2df82db0dee 0x16942b2864b0b46) (w 0x50c2d485690c3a 0x10d4218818d02e2 0x63c390814f0866 0x8342d385670b2e)))) (q (q (q (w 0x1b7a0a7c047016a 0x15c413868b0f3a 0x11c38086f10e1e 0xb6e21984350862) (w 0x53c080879d0549 0x165c0c782db029a 0x2d410685a70ace 0x2d63908435008e)) (q (w 0x205a080c6650c95 0x2c066814f86ee 0x1e8402c805f0e16 0x1e8c35983110872) (w 0x3341bb881a854b 0x1ac4356805f0016 0x19435d42db8f9a 0x1e9c16dc2db070f))) (q (q (w 0x12b61528431086a 0x45c25640b5816a 0x148439440b5816a 0x10cc2abc707095b) (w 0x13ba05ac0b50e42 0x148a2acc56f0c92 0x199430c456789d2 0x148438345778c96)) (q (w 0x176e10e86e48b4f 0x1bdc10e88270dc9 0x10d421987070e2a 0x2d605a87210862) (w 0x1cec2f6c51f0e0d 0x62c3b082848c47 0x15542a980028c6f 0x155616382ba8aa7))))))) (q (q (q (q (q (q (w 0x19260028009014d 0x119c119878f0c31 0x4a2341c45303be 0x192407846b38276) (w 0x7423b81288d97 0x1c0600d832a8de3 0x162e066858b01e1 0xca2381c0d10d95)) (q (w 0x20ea2aac32d0aaa 0x168e10885a30ade 0x1652387c17902d9 0x1e762d887618cca) (w 0x1e860d0870f033d 0x10ba3d1c1350e41 0x1de414147a7871e 0x1b440ef82510472))) (q (q (w 0xe7c2a186230e7e 0x1f363bc82368473 0x206e2a182510506 0x1e8c372821d0471) (w 0x1c3c0bd828f0473 0x1c3e419814302da 0x1dc07f81c30ff1 0xfc41de870f033a)) (q (w 0x2c159832d0656 0x34406980cd0186 0x2d441680eb016e 0xb44013470f8f46) (w 0xa3a00fc127003e 0x41408381cd04f2 0x2941a6801e804f 0x2c159832b004e)))) (q (q (q (w 0x20cc06880d3019a 0x3d438787a30a42 0x2d44164127816a 0x3e441c42798f46) (w 0x2c05282b3065a 0x9e406880cd024e 0x1aea093c7a3016a 0x1afa13cc6d1029a)) (q (w 0x9e439842d1843a 0x2dc069823904f3 0x2d441681270e1e 0x10d437b40b58f46) (w 0x10d439141278e42 0x34c1fb42398df2 0x1fe601f83fc8e1f 0x1baa05ac0b5024d))) (q (q (w 0x209e4258431086a 0x203a419c4310e29 0x20cc390480f8566 0xa6a05ac0b51073) (w 0xc94266883b868e 0xfe41da836b061e 0x77c11d484387fa 0x212e08b818e9093)) (q (w 0x14ba2b6c56d0b71 0x104c12a84a10952 0xad4384869908ba 0x10cc2a1832d0566) (w 0x334061800b024e 0x10c438a84e9016a 0x213617481268b73 0x2d401d85b91066))))) (q (q (q (q (w 0x16e62d7856f0cc2 0x2156174845d0941 0x12a42ab84610dee 0x150c20982550a5e) (w 0x215e2748433086a 0x216634b882d0d31 0x1c1c416821d0da9 0x20b4384485b81ea)) (q (w 0x216c42c88570df2 0x1c542198435016a 0x16e4078809b041e 0x15bc33081df0862) (w 0x16c42b285a50b5e 0x1ac4425870c8b5f 0xba437b45b9808e 0xba403087948d63))) (q (q (w 0x2d442bc6f70f2b 0x16bc29085b9006e 0x50c2d885650b2a 0x1ab242cc431086a) (w 0x334005805f00c2 0x14842dc803710b2 0x16c42b285950b5e 0x1ab621884350286)) (q (w 0x59c377817d10a9 0x1ab40c2818f022e 0x10c405a85210b72 0x8ac2748143086a) (w 0x11c2d885650b2a 0x16be09a85af006e 0x94434b80f50da9 0xdc3ca823904aa)))) (q (q (q (w 0x2a11cc435016a 0x1ab61dc85b98ff2 0x8e407880a50146 0x1a6c07a86d88473) (w 0x8e43d7825504a2 0x3d43d242398862 0x1c2412a82510d32 0x212411980b70472)) (q (w 0x50c21981df0b5e 0xc94239845c8473 0x10bc187830b0942 0xdf4048824301d2) (w 0x34c1fe83f9071e 0x1bec37486c305d2 0x16be2198435016a 0x24051885701e1))) (q (q (w 0x8e42d78435016a 0xdc42b46c389d2 0x16bc21a80b501e2 0x1ab23d2c4e90472) (w 0x16bc36187a5014a 0x208a356c4e90472 0x1b0400582e900c2 0x1ab4069803b019a)) (q (w 0x8e42d78435016a 0x26c078423989d2 0x10c411c87148b5f 0x1c4a11cc4330c46) (w 0x129a356c6fb0a3e 0x1b0e37a82e908ba 0x1abc37dc11708d5 0x742b781a10c2e)))))) (q (q (q (q (q (w 0x14bc1968661053a 0x1a64005825500c2 0x30c06883ff0f96 0xff41f980d3019a) (w 0x129422885010952 0x1c2437482e9094e 0x118435686c30a3e 0x10c405a85430dfe)) (q (w 0x140611c8433086a 0x148422e86b1094d 0x8e421a80b5026a 0x10c438a850109d2) (w 0x4d62b485a8816b 0x8e601d803d094d 0x14060a184a90945 0xcb205ac0b50e41))) (q (q (w 0x5f4421461785d2 0x117417484a70942 0xd5a357c5210a3e 0x1ac627084e3059e) (w 0x1b0e01b8039094d 0x20e237fc4b90945 0x93c41e4713909a 0x5840ce47a58a86)) (q (w 0x1f2e3ec820c8f5f 0x1e923ecc4b90a71 0x16c3ca47a583be 0x3b44124795905a) (w 0x11743ca8239019a 0x147c39084350dee 0x20e43d187130a42 0x1e5620d87bc8e27)))) (q (q (q (w 0x1eb41fe47bd87e6 0x3c23fcc3b5055e 0xff241ec3ed0772 0x213606a884386ee) (w 0x215608485190eed 0x215e14187b3041d 0x7ba325c7610c95 0x2166422824504ce)) (q (w 0x1fb242dc0d507ed 0xcb41da82a90f2a 0xaa43ca47ed85d6 0x18c242ec32d07e6) (w 0x21862da885f8c8a 0x218e0a68849092e 0x219629f82070a71 0x219e0be81810339))) (q (q (w 0x21a60bd817f0339 0x672435c8670a7e 0x64094486d826e 0x21be0ce81a1026e) (w 0x68242ec3b510b9 0x1872438c7a10076 0x217441c4135826a 0x1fe414d461d816a)) (q (w 0x209c1f9841b083a 0xed61da80b50c3a 0x14fc29c82070a31 0xa643fcc3090c3b) (w 0x2d441382f307de 0x21ce01e851f0e26 0xbd414c83070ff1 0x1fe628f8713016a))))) (q (q (q (q (w 0x33443982b30015 0x3c41da803d0ff2 0x77c11a43b58776 0x15a435485b510eb) (w 0x5b426d8631033a 0x12a40c184c90922 0xe5c29e85390492 0x1c4c05283bd0eca)) (q (w 0xb8c05a80d3016e 0xfbc1f888730656 0xed416b803d0ff2 0xf43fc80cd0016) (w 0x1aa443186d08d53 0xf43fc80d3016e 0x1aa6389873105ae 0x1ad4318814d0929))) (q (q (w 0x136c2da819d0ad2 0x60c264823502da 0x14f429c82490952 0x77c1de8765072e) (w 0x1c4c22986c91056 0x2d406980b70a42 0xfc4439832b05c6 0xb5c01e87f907de)) (q (w 0x1c4c39886a9076a 0x125443082368ad3 0x67435c8631829a 0x60c264816d09b6) (w 0x14f429c82490952 0x20ac1de8765072e 0x147c389872f0d9e 0xb8c05a80d3016e)))) (q (q (q (w 0xfbc1f888730656 0xed416b803d0ff2 0x20b409345698ad2 0x15a639085691066) (w 0x1694354c6650c59 0x3c41dc83fc8d73 0x15a419681268d9f 0x114c31143b5876a)) (q (w 0x7ae0ff81ea8ad3 0xcaa397c39106f9 0x8040f74765868e 0x20b626d84c88ff3) (w 0x155a1dac3b50f45 0x196c31745698ad2 0x13b4248864d8c9a 0x20ce2b682328f47))) (q (q (w 0x11e2430c48309bd 0x1d843164863821a 0x15a424b818b0ec3 0x15c07f4873835e) (w 0x216628f885890ef 0x216436084350d8d 0x2d4005803500b6 0x91a43cc3b50e26)) (q (w 0x10c43cc487b81a6 0x209c18880610f3e 0x10d403086c08f33 0x1e7e1da86c710f2) (w 0x1e643cf80d310b1 0x1e661da8713016a 0xfdc183887705e5 0x241da871307fa)))))))) (q (q (q (q (q (q (q (w 0x244132826b1072 0x1c4c05a8845048a 0x1c1c0c28799076a 0x10c4363479f8da2) (w 0x1e7c06680cb0d8a 0x1c1c0a687990d8b 0x1c4c3988143030a 0x1e6638987308d8f)) (q (w 0x20c426f88730e69 0x125c24a84530952 0xf642b282d30c5a 0x147c023884b0b2a) (w 0x2d420d82d70d8e 0xc8c1de831f00ae 0x1c4c1fb830705e6 0x28c1fe83b50012))) (q (q (w 0x137a1ecc70706ee 0x111c24a875b0952 0x15bc2b2860b0c5a 0x111e2a185930b2a) (w 0x68c0d784e50e49 0x1e5416984470316 0xed402380b50d12 0x14841ec83bf07fe)) (q (w 0xc7c02b82d70d8e 0xc1c1798323077a 0xed4004871307ee 0x1c1c1bb80a307fa) (w 0x1c321ecc7990e42 0x20e2223c7190862 0x10c435643d987b2 0x15942d888490e3e)))) (q (q (q (w 0x334223884b0b2a 0xed402383d9016e 0x1b1c383851f0a42 0xe6c29f43d98d8a) (w 0x1ddc0be8855088f 0x241ec816b02f6 0x1c1c28f8713016a 0x18409340b5830a)) (q (w 0x49a1ecc3b50016 0x2d41ec83b500b6 0x10c421a82da816b 0x1c4c38380b5054a) (w 0x119205ac805076a 0x19742ef412788f6 0xb6e07e80b4854b 0x113a1dac4150f25))) (q (q (w 0x18400543d98692 0x15be17483fc8acb 0x1d322c9c4370e29 0x99429e45df8a86) (w 0x1ab60d184d48c5b 0x1aac35b81ab0d19 0x1b16255852e8d57 0x1b92363c143048d)) (q (w 0x1d3605a871381fa 0x14e429f82070215 0x1e6600c80f08f27 0xfc4078479f80c2) (w 0x209e1ba83fc900b 0x186a418c4ab09a9 0xac4196461b8cb6 0x105e20b829a9073))))) (q (q (q (q (w 0xca2422c01d0779 0x74196484b80ca 0x216618383f690ab 0x752439c0cd01e1) (w 0x4fc24448778212 0xa6a43cc4df09c6 0x62243ec3cf07a2 0xe3c14d47498e92)) (q (w 0x220620a841690ff 0x842441c32101e1 0xff209ac469026a 0x3bc195488585de) (w 0x222642f8494910f 0x222e29e81830991 0xd143d5488d8a72 0x223e032832c8f57))) (q (q (w 0x1732448c64109a9 0x17361498003109e 0x25c04a80230042 0x2142011c0b10166) (w 0x146a04ac1d903ba 0x1c5204bc535040e 0xa6a058c6f70872 0x1e4408140b386a6)) (q (w 0x146e1cb853883bb 0x29a29ac7490425 0xba419247498116 0x213e20c853c8f23) (w 0x1ece10787b3050d 0xff20f1c1e30205 0x1d4c220485990b2 0x22562ff866e9127)))) (q (q (q (w 0x101444bc54507c2 0x117244cc4310a92 0xbca44dc51f0a42 0x22761fb83f3007a) (w 0x227e2a5825d0505 0x13fe10084ff0a31 0x90a450c30f0995 0x73427048a381a6)) (q (w 0x229e2558490914b 0x22a61d487bf0889 0xd7e1b2835f0b99 0x2ca1b2c47b09c9) (w 0x60445040b3869e 0x902455c4e509be 0xf92456c201040e 0x21b40d048af880a))) (q (q (w 0xf401a832890db 0xf8c3c584409163 0x13b430886509167 0x16f42f048b58c0a) (w 0x178600182df0ac2 0x17e225fc4bf0941 0x22de107856b8ad6 0x224a337c66f0a89)) (q (w 0x101444948b98826 0x175e2eb82929177 0x17e245ec05b01e1 0x15b433b45f98c22) (w 0x16b245fc5450476 0x83c33b85ad8b96 0x5c19248c18a8a 0x95411a48c38652)))))) (q (q (q (q (q (w 0x19ce3398544918b 0xd2446146458c8a 0x1844333852e918f 0x1994337460f8c1e) (w 0xc9446182ba8ccf 0xc3c186844e9193 0x1da63b485449197 0x183630685f5074d)) (q (w 0x12922d8c6670b61 0x2322333c14305ae 0x233614d87ab05ca 0x12022eac5d50525) (w 0x4be232846b025e 0xff2302c6110c09 0x106c29c48cf81ae 0x128401f82f091a3))) (q (q (w 0x16c411a48d38946 0x235621085388b63 0x1d4c22148d78a1e 0x17a632285e891b3) (w 0x19162a2889507c5 0xc4a20ac4150ec5 0x19c07848958542 0x237610e828691b7)) (q (w 0x1592355c27d0d55 0xe6c04b48df80b6 0xb5615582d4812f 0x1dba457c431115d) (w 0x16c381476f8a9a 0x22a621988a88e07 0x22ca45dc4311175 0x152c3a548b38862)))) (q (q (q (w 0x157e2af80028e97 0xa2b0c5610005 0x160c08140038ab6 0x160e2c281028ab7) (w 0x40a2c2c5870205 0x173c14941038b12 0xa4e2e982928b0f 0x15f22a2c6770a89)) (q (w 0x196c2bc457d8cca 0x15fe308857e8af3 0x16022bac5cb0ae9 0x197430945818b96) (w 0x172e32e85d88b13 0x16322b8c65d0ae1 0x197c2c1458d8cba 0x161e32f85868b07))) (q (q (w 0x1612001c6590005 0x18fc08145858cb2 0xa4e31f82928207 0x17522afc6090abd) (w 0x16f42b045cf8c12 0x11c609d84708ac3 0x20b227fc39109fd 0x152445d45bd861a)) (q (w 0x175614e83248ba7 0x22522ecc01d0015 0x2f4462460985ba 0x184e12782828c23) (w 0x225a31fc5ff0cdd 0xc3c271465985ba 0x197601d816a8cb7 0x197e004808f108d))))) (q (q (q (q (w 0x1352332c7510b7d 0x130c43c46778ed2 0xc9401c82f48ed3 0x604265482d8656) (w 0x2352265c4df09ca 0x96c2b1488b9116 0x2256332828684b7 0xc5a30ac5610c29)) (q (w 0x87444a45e98bd2 0x225e00380d8912b 0x14fa45dc6a90921 0x12ac33b48c584ca) (w 0x235618283f28cef 0x238602582a30631 0x7ba2f2c8bb0bc9 0x22ee12282410196))) (q (q (w 0xa22471c4a909c5 0xcaa334c6690b92 0xbd401c80050576 0x1ab625486ac91cb) (w 0x1332473c3910a79 0x23ae25388e982fa 0x85414748ed8942 0x2841d348ef8346)) (q (w 0x23ce00a800a91e3 0x13b2313c5cf0c4d 0x12e446948f58202 0x12cc2e7863a91ef) (w 0x217c2fb417782ee 0xa8422983a50922 0xfe2259c36305ba 0x230c00545cf81a6)))) (q (q (q (w 0x77231dc3f11162 0x23b20eec4af0962 0x94433544af85d2 0x81e103853e8963) (w 0x128245ac8b507c1 0x10a414d48c3860e 0x23b629f8429884e 0x187428dc3950a35)) (q (w 0x23ee290887891f3 0x23f616582c709bd 0x23fe27182cf09c1 0x1282480c1cf09c9) (w 0x130c44e490388b2 0xc2417949058972 0x242619b8754920f 0x242e25d82e70941))) (q (q (w 0xc64189802f05c1 0xb862b18628805f 0x35c177c2ef07f1 0x243e1008518921b) (w 0x1102488c2650489 0x324121460d8c1a 0x245619784de9227 0x91448bc1ff03dd)) (q (w 0x1dea48dc2471233 0x83a48ec2cd05a6 0x91248fc5ad03ae 0x16fc14340c7818e) (w 0xfe4047837c9243 0x249615083a49247 0x133232fc0910cbd 0x57625384a102ba))))))) (q (q (q (q (q (q (w 0x249e14a84830995 0xfe2494c4c30c39 0x24047892b85e6 0x1172496c89d06fa) (w 0x12e43bd88d30906 0x129c18788e8925f 0x163c0aa48e98942 0xa942ae41558b0a)) (q (w 0x183c221402f805e 0x12822c2c41304aa 0xc2c3a1458f8976 0x12ec26f460f872a) (w 0x248e49183f28e87 0x1ff626087fd0a7d 0xa12498c2510505 0xb9c25f493384a2))) (q (q (w 0x1304134853e897f 0x24de0bc81d0926b 0x1dea49cc04701e1 0xd8c492493b8166) (w 0x1d0e0598742924b 0xfca49ec1cb09cd 0xa6a49fc30f0612 0x131429d49418616)) (q (w 0x2516131828e9287 0x1d8a2eac2d70ba9 0xb8c4914947871a 0x177414882a69293) (w 0xcc03d85610bc2 0xe941f083e30022 0x5f40b3407b874e 0x157415282de8523)))) (q (q (q (w 0x13cc0fb850c854b 0x6cc2b142df89da 0xe6c1c887628bbb 0x23c61e388f08bc3) (w 0x13ba4a4c2991291 0xa9a4a5c50b03b6 0xa9e1d383a50022 0xca203dc36300f5)) (q (w 0xe544a3494d806e 0x253e27f8540928f 0x18ea2c7c2e50b1d 0xba43b183f9011e) (w 0x254614b842a8c77 0xff24a9c2ed0651 0x20ea4aac37901aa 0x146c14d483b8686))) (q (q (w 0x22924abc4b9123a 0x7a41234959890a 0x21fe183887e92b7 0x182c2f885fd00f5) (w 0xdcc1fb407b8882 0x257602b832a86e7 0x492494c2991251 0x1da414d495f826e)) (q (w 0x258614c84c88ed3 0xe924b1c363074d 0x1dc4121496586c6 0xf843f083aa92cf) (w 0x1e363c6823692d3 0xa54164891d1059 0x25b6288853c92d7 0x18ca4b7c5110a75))))) (q (q (q (q (w 0x23d42f949718bd6 0x25ce0c0853a91eb 0x7e24bac0bd07c5 0x4c40ba83010716) (w 0x62a071c0e301c2 0x58412341758286 0xc0612a852e83f3 0x156a1c5c165048d)) (q (w 0x24ca4bbc1a5034e 0xff23e6c2510f9a 0x7fc123497981a6 0x108429f497b848a) (w 0x25fe064824492fb 0x65600a819512bd 0x66a0d8c1b10bb9 0x101c45945dd8386))) (q (q (w 0x257e135853e9167 0x9124c0c1c50339 0x13740cf498382c2 0x174196446f88de) (w 0x21b409481a0930b 0x26260ff853c930f 0xfca20bc395082d 0x67a4c5c3f9011e)) (q (w 0xe341fb498d838a 0x194195498f872a 0x116c28285229323 0x203640689909327) (w 0x26561f487e10749 0xbc24cbc1e70481 0x266625384a30612 0xf4e1e9829707ad)))) (q (q (q (w 0x14fa0f4c1e90485 0x29a1ebc17f0302 0x23aa4cdc01b0776 0x66a22cc90308b2) (w 0x23412048eb823e 0x5fc2714903848a 0x13dc1c88518933b 0x26863ca83f6933f)) (q (w 0x124a4d1c3470649 0x15dc27649a58952 0x4140dd87f28aef 0x26a62ce818a934f) (w 0xd5a4d5c8a70e45 0x28c43949ad860a 0x150c10e885690e7 0x8743d94857849e))) (q (q (w 0x1ed63da82868f67 0x25024d7c0890015 0x25061fe83f9071e 0x25024d8c1c301fd) (w 0x4140b649b3858e 0xec3d089870252 0x8742d149b5930e 0x26de0af891a8b47)) (q (w 0x168a3d9c5430f65 0xfc4c345a38a86 0xac619583290562 0x115a4dcc21d0f69) (w 0x3403e81df0c2a 0x834235814d0296 0x1d1c0c4818d0422 0xa1c2df874f0f62)))))) (q (q (q (q (q (w 0x8740d581170a86 0x115e3e582348297 0x914123826103dd 0x1e763ce82328c2b) (w 0x12823e5c1170319 0x11aa148c4a70522 0x26cc19449bb853a 0x44442849b3865a)) (q (w 0xc3c21541118232 0x13b208cc53d0a76 0x202c27849bd88a6 0x27060ef84f0937f) (w 0x622278c10109e1 0x77c10649c38b3a 0x271e0d688dc938b 0x133230cc6a90c31))) (q (q (w 0x1e740c749c98306 0x272e0d589328f3b 0x2736066808b01e1 0x75c3a78175048d) (w 0x150c4e387b30b7e 0xe3c1fc4175835a 0xdf23d9c8cf06fa 0x45c38c48cf871e)) (q (w 0x1d961568764938f 0x273e14d83711341 0xd1c26582cb0655 0x106c47389a08997) (w 0xcbc1b248e7852e 0x2746030880286cb 0x214242bc1df10ad 0x13ba020c0410086)))) (q (q (q (w 0xc24253404388a6 0xa8418c49d38946 0x16662cc818e93ab 0x1b623dbc1170f6d) (w 0x97434e49d78ba6 0x276e209844093b3 0x9124eec0d30489 0x27264e984a31392)) (q (w 0x1642419c8330a89 0x23ca0a9c1530abe 0xd60ce819b006a 0xd22afc0cf0489) (w 0xdfa2c8c2451206 0x1b12479c3ed071e 0x19a612e840b0cd2 0x14fc29d839b0a31))) (q (q (w 0x16402f800a93bf 0x278e067800a93c3 0x1b5a4f2c09107f9 0x9024f3c6dd0542) (w 0x4e40cd49e98406 0x9a445d49eb827a 0xdee1c7837a93db 0x1e82223c4470a31)) (q (w 0x269a0acc1a102b2 0x21a412249a7898a 0x7f44f449ef82ae 0x111e223851693d3) (w 0x1bce19c833f0de5 0x27c620284070d4d 0x13824f9c5e3062d 0x27c01149f58972))))) (q (q (q (q (w 0x29402f80f08047 0xddc40c887293ef 0x57c06989f70016 0x27c2a9481982c2) (w 0x5c07845538ab6 0x27ee0f7824293f3 0x27e24fec9af01e1 0x20dc4fd49f9814a)) (q (w 0x1a6c209871693f7 0xc3c26449f193e2 0x14f429d816113ff 0x280e0b089989403) (w 0x264a502c161094d 0x117c23c4a078a3a 0xa5c2164a098a3a 0x27c43fd442d852a))) (q (q (w 0x14ec4ff853c8ff7 0xdea505c20513ff 0xdee282851f07da 0x67a1f6c123033d) (w 0x10aa506c0130032 0x10a418587970f2a 0xa641ab4a0f8736 0x284e19b84429423)) (q (w 0x28560cf803702d9 0x4f409c810513d6 0x25fe135897e93d7 0x249a50bc265051d) (w 0x1f62493c2970166 0x14fa103c4b9040e 0x17a2507c53b141e 0x6722f4c43905ba)))) (q (q (q (w 0x2cc2274a19808e 0x287625c853a9437 0xa6a50fc2dd07c9 0x15dc2324a2186aa) (w 0x288e0a684928aef 0x1cfa512c2e90651 0x154444a47e78fce 0x114c3af8672912b)) (q (w 0x122e167848a8ebf 0xd62513c3c70e41 0x1c1a514c2970532 0xf1c3744a27944e) (w 0x28ae01b819a8dd3 0x67a158c05d0561 0x4ec0cf4a2b9456 0xa542654a2d827e))) (q (q (w 0x28be05180f08997 0x28c614a82f50e89 0x116c519c11f0215 0x2c06580f0946b) (w 0x28dc06780f0946f 0x9140af89ae946f 0xfdc3fd4a398486 0x144c14d4a3b87fe)) (q (w 0x1e061278780947b 0x23ca2dec1810b79 0x143c46848f3811e 0x24ce2a5893291a3) (w 0x1b12418c5471061 0x10dc4b146c58a8e 0x182621c860892c7 0x25aa492c4391249))))))))) (q (q (q (q (q (q (q (q (w 0x1534509496b859a 0x28fe2a882829427 0x1e22158c0050561 0x10dc4ca47898a96) (w 0x25a621b8968932b 0x1ea334c54f0cd1 0x10cc478407b8862 0x10de21b896491e3)) (q (w 0x1f3221ac4351425 0x152c4e547cd8a96 0x26de00489b692cb 0x161232cc4390cb1) (w 0xa5449745858a92 0x272e032880c925f 0x19a2258c54b0961 0x10ec2594669836a))) (q (q (w 0x284e127866a8967 0xa3a520c17d0991 0x140c22e4a43840a 0x8a44a24a4588ea) (w 0x243e27c890e928b 0x291e01e83ef05e9 0xfda524c0470b5d 0x114c2334a4b87fe)) (q (w 0x225e0028896949b 0xa3a527c2e91365 0x1fb43814a518452 0x1be419c86928e07) (w 0x19e419c86968fdb 0x29560be816c94a7 0x295252bc49d007e 0x11a2515c19b1456)))) (q (q (q (w 0x20d42444a558542 0x296651882ba906b 0x113a52dc03f0aa9 0xa5c14c838f06b2) (w 0x128401f816694bb 0x12c0374a5f8946 0x1d96030876480df 0x2986343833b0dd9)) (q (w 0x1332531c0630e01 0x14f2266c4a313a6 0xbac4d94a6584ee 0x1c2c4b186fc94cf) (w 0xb741f446fd8e3e 0x29a616e84968e3f 0xcaa535c1610b21 0x42a238c19f08e2))) (q (q (w 0x1282536c26304c2 0x90a537c4e3063e 0x19741214087810e 0x131422389428cbb) (w 0x29c6481800a9287 0x29ce352840b0e29 0x8222ddc1030b75 0x90a104c3930722)) (q (w 0xfe21c9c0d513ca 0x190c41849e58192 0x282e0848a0a94eb 0x13fe27f88f30a79) (w 0x27fc4ef89610a31 0x13340c084a292c3 0x20d641a881294ef 0x292a53cc2d707f9))))) (q (q (q (q (w 0xd242724a4b86ba 0x5840de88ea94f7 0x29fe0ef820e94fb 0x1ed2540c2670485) (w 0x112c05a47b58a86 0x11c603284709507 0x2dc1ae89bf0475 0x240a4dfc3f907e6)) (q (w 0x45c3774a8582ae 0x288c32684ee8ddf 0x622326c1df08a6 0xcb2325c4ef0c96) (w 0xb74385499b9336 0x1ae41064a878dda 0x77c22981171446 0x2a2613282408d73))) (q (q (w 0x120417e83850c4d 0x13cc27782c10266 0x624233846b092e 0x1e6c229814d0d72) (w 0x4042d4885f0eba 0x45c0ef820d0b4a 0x189e132853a8b4b 0x2a2e08681430335)) (q (w 0xf1c4b187bf087d 0x45c09a47bf8142 0x540b6819c826b 0x2a3e0948a8d800a) (w 0x2a460c58785062d 0x1ca24e1c9c30a89 0x17c0d04a93822e 0x2a5e2fc86fc952b)))) (q (q (q (w 0x1dea4e0c3631381 0x1cda28ac5151076 0x1544c04a998a9e 0x1e363c683e49303) (w 0x96a54dc11d033d 0x10342eb425b84b2 0x3c08d440d881e 0x46e18184b4801f)) (q (w 0x124a181c1230015 0x101422144b590be 0x2a7e02e819c953b 0x42a550c2e9118d) (w 0x2042551c1bf0376 0xda4279481188f6 0x1400e89ca86d3 0x2a72552c1a1130e))) (q (q (w 0x1f5a54ec547067e 0x27d2553c1ff03fa 0x23fc3ca4aa9890a 0x2ab600a86b29557) (w 0x1432557c40712e9 0x16342ad4ab1870a 0x2ace07b80b48b1b 0x2a2e4e28a8b0465)) (q (w 0x16c255ac17b04ed 0x1540ce45b183be 0x27d44f54ab78286 0x101c46c4ab98282) (w 0x12c60d684b09577 0xa4406886c31365 0xb0424046c385d2 0xa6a4d9c46708d6)))))) (q (q (q (q (q (w 0xc3e27187f7061e 0x13ca419c14d1065 0x1154558c4ef1562 0x156c2b185890cae) (w 0x5160a2818888ab 0x138a2c4c50f0a79 0xe541874abd8972 0x1414047837a861f)) (q (w 0x5e40c084a486f7 0xd461a88a20957f 0x2ae2510c14d0465 0x23fc5074ab9837e) (w 0xd544304ac189c6 0xbf617e84b69587 0x12de241835509c9 0xa6a476cac311d9))) (q (q (w 0xe4444e4ac3890e 0x29d653a85c4958b 0x1b9a563c04d0315 0x57c06349d793ae) (w 0x2b2601982a4818f 0x90c123817b04f5 0x238e471873684f7 0x1aea565c063033d)) (q (w 0x18c1f64acd833e 0x86c0d9828687db 0x97e2dd825e8367 0x1bea2ddc25d0d2d) (w 0x18c0d04acf8542 0x1a0419b868c95a3 0x151c38e46818de6 0x2b4e19c86ea8de7)))) (q (q (q (w 0x240a56ac1ad0cd5 0x2b5e0f7800902d6 0x1a4232ec65d0481 0xa161428ad98356) (w 0x241e01f849d120d 0x2b6e34984050d09 0x63a12bc2570ac5 0xbfc0bb4add8286)) (q (w 0x42a0bbc52b0a5a 0x93c33c452b8402 0x210642082128a5b 0x2fa56ac54f15a9) (w 0x2952001c0030af6 0x79c12140bf822e 0x284e2a88a128af7 0x295627081831025))) (q (q (w 0x42a56fc4070d29 0x2b8e09f8ae182f2 0x250a572c1171499 0x9b40854ae784de) (w 0x9b44ff4ae984de 0x152439c4aeb8212 0x4240e94aed8a9a 0x5343ce4aef820e)) (q (w 0x2bc60e4828e8f3b 0x14fa579c4b912b1 0xce43484af581ce 0x2be622186f715ef) (w 0x1be257dc4130d49 0x1a8a57ec6970826 0x1cfa39cc7390826 0x1c2257fcaf9080a))))) (q (q (q (q (w 0x2bec39f4b01878e 0x1bdc19b873695f7 0x1a123a9c7530886 0x912375c6eb009a) (w 0x4245734b038182 0x2c1625c8a5e95cf 0x27ca57fcaff0e29 0x2bc24f9c60b0672)) (q (w 0x25cc4ff4af184de 0x14642638ac492e7 0x204a263c53d0a7e 0x2b1608281cd090a) (w 0xff20e9c18103a5 0x248a3d3c3f90f4e 0xb9e14c82e711d2 0x1fb63f6841314a5))) (q (q (w 0x1bda491c3c70d31 0x291a583c691009a 0x10ec4ea4a47860e 0x80e1018a0a93ab) (w 0x21a505c431155d 0x153c3b540878112 0x10c62188a9c8ed7 0x250a445c4211115)) (q (w 0xe3452e49438212 0x1c0e02d870294bb 0x1efa2a8c5510f01 0x10e450f44338866) (w 0x1e06287888a8873 0xb9a2a3c5470ced 0xce418b42e79216 0x1efe14b8a108cef)))) (q (q (q (w 0xdf41c782991255 0x101c33c488b902e 0x2f4459492b8d0a 0x14f44948a3c9167) (w 0x12ac38d4a118f2a 0x28f620c844e943f 0x2a7634f80bd0e19 0x1c7241ac8350fe5)) (q (w 0x6bc34447418e82 0x28540cd4aaf8e4a 0x2c262038714942b 0x101c21a878b0871) (w 0x55c0854435817a 0xbac06883f88f17 0xca40c087fe9617 0xbb402e819d094a))) (q (q (w 0x92431b4b0d82c6 0x18de12382430286 0xfe41ae83ff0c19 0x2b7c36c460d87fa) (w 0x2c3e20f83f695bf 0x1b7c36c871f0da9 0xfd61db83f48e3f 0x2532332c665100d)) (q (w 0x5ec4a1494d807e 0x21e2588cb050dfe 0x20b419282950612 0xa641a187689627) (w 0x1bfc0bd8b04962b 0x2aae29b8aaa962f 0x262258cc4a90fe5 0x279c36a49898402))))))) (q (q (q (q (q (q (w 0x2c6e41d832493cf 0x26ea58ec759046d 0x2b4c34249bb8e8e 0x2b4e18f82f08d0b) (w 0x29a258fcb0f0dcd 0x1e42590c6d508a6 0xdf2591c2e91282 0xad422e437d94ba)) (q (w 0x1417486170522 0x68409e878a8523 0x1fbc510413d833e 0x1cfc36889650ef2) (w 0x34445e47798d22 0x2d43cb844e8f17 0x177c296867c8fdf 0x35c3d9452d8506))) (q (q (w 0x60c26340d78012 0xdac30e84c90212 0x131e05a8419113a 0x1bda1b9c0cd06e5) (w 0x2d2264c7070876 0x150c296437d86fa 0xf3c1e887688a5b 0x5840e847b38692)) (q (w 0xd243d987ee92cb 0x22c41fc4a5d816a 0x16c4a948b185d6 0x2c961bb885a92a7) (w 0x2c9e43e830d11f1 0x131a46ac8d51139 0x131e05a861d1196 0x131a405c80b10e9)))) (q (q (q (w 0x8f429f44c78166 0xb8c43e48cb8946 0x2cae172887c9653 0x1aec12e8a930fbd) (w 0x1f7e2a1873f0d4a 0x1b42596c1c90215 0x176c39d86a50f4a 0x1b9407b80b701a6)) (q (w 0x2cc605a80fd165f 0x1cd435187a50d99 0x2d407e86e501ee 0x1a7c3d286c88d9b) (w 0x3f437280f70e4e 0x40114727816a 0xfdc28f8b308003 0x2d422480b1075e))) (q (q (w 0x8c22780b48047 0x2d2011c0b51102 0x8c05843af947a 0xa641b8889c8047) (w 0x8e01184c88893 0x23ea51ec21d113d 0x1cdc331852f0952 0x97451e86690b82)) (q (w 0x29cc34886e50bb6 0x3dc07d80fd0d4a 0x1cfc38a80b50a86 0x26ec19346698e62) (w 0x208440380470b7e 0x150c42586b7022e 0x23ec18488f891f7 0x1cb4346872508a6))))) (q (q (q (q (w 0x3f437280fb0e6a 0x32c4da48fb816a 0xacc1d9800b0f82 0xac603289910562) (w 0x2740ed847f10a5 0x26e40c4820d08ce 0x1ca4549800108a6 0x1cc439d86a50d22)) (q (w 0x1d3c3d887470af2 0xa1c2df85c30d76 0x87447d82b10d56 0x148417b86e514ba) (w 0x21f407b80fb01fa 0x150c3cb87ef077e 0x19a428f8023016a 0xacc05283bc8003))) (q (q (w 0x32c3e686d08563 0xef419180f1016e 0x50c158800b0146 0x6d447484a310fe) (w 0x14bc25488790e6e 0x28f412e85c10cc6 0x1fbc39f86910d4a 0xb6c37289530a86)) (q (w 0x3ec07b844f07fe 0x8c290845d016a 0xc921d9c0010a3e 0x2d40118b2b0762) (w 0x113a000c0010766 0xec600080b51102 0xfe41d680ed064d 0x2d4594841707e6)))) (q (q (q (w 0x61d880010046 0xc9e00085930e0d 0xeb605a844f1102 0x21c435d87790e61) (w 0x264c15d801d03ae 0x34c076832b0a3a 0x1b9407d80f707ee 0x8c193894701fa)) (q (w 0x2d41ea8397071a 0x1b4215dc3ad0002 0x1a9405088570e1e 0xe3415d87070e76) (w 0x3dc07e83d50dca 0xeb400080b51102 0xad44c942bb864e 0x9dc19581ff0016))) (q (q (w 0x14f426280d301da 0xe5c1b9888d1342 0xa644a3851b071a 0x2c2c07b80fd07aa) (w 0x8c05a82bb0832 0x619383ad0002 0x2a04011c2690215 0x1dec58884870486)) (q (w 0x18dc54e86c88577 0x150c38686b507ce 0xeb641086b6864f 0x1aea1d8c7cb0cf5) (w 0x17f419383b11042 0x1aac14385bf0e9e 0xd741bf80910576 0x10b41de851f1136)))))) (q (q (q (q (q (w 0x11c07780ed043a 0x3dc07d852105ae 0xc9419586e507fe 0xb6c2278991105a) (w 0xa542a183d10552 0x405a80b1052e 0x1ed215dc5930e0e 0x772193c6bb1526)) (q (w 0x198c233852f0226 0x1704284850b0e8e 0x97451e87890b7e 0x1cc439d86a50ad2) (w 0x11ec28f84ad0e7e 0x3dc1cf82bd0a86 0x44e1ff80b5043a 0x3ac07785b910dd))) (q (q (w 0x77605180a50772 0xef406882af0015 0xf44439883d01e2 0x53c4f042af816a) (w 0x77415780ed00b2 0x1aec58387de829f 0x44c455814f0d56 0x1b9407d80f7075e)) (q (w 0xf44227852105b6 0x44e00082bb016a 0xee407588850015 0x1cda0a7c0a3014a) (w 0x23f402383150676 0xfbc1de80f1053a 0x12a425082d707d6 0x17042f186630a5e)))) (q (q (q (w 0x1a9412e8a3d0b7e 0x53c37b873f0d22 0x113c1ff81131136 0x1b9415d83af0a86) (w 0x3dc00083d105b6 0xbba089c0b501f6 0x44c264414f81a2 0x1a6421d86968227)) (q (w 0x2440fc806683bb 0x1c1421d86f4855f 0xef41f5844e85df 0xaec192832b01de) (w 0x44c15480b507a2 0x2243e043158002 0xfac1f7800b1326 0x264442582ad05d6))) (q (q (w 0xc5408982bb0002 0x141c35d8065144a 0x9742d18789022e 0x1cfc35287290142) (w 0x44c1ff84190e0e 0x1b9410e80f7062a 0x147415d80b501fa 0xfdc1bc88de875f)) (q (w 0x113c164876701da 0xaec0008297075e 0x1b4a1d7c0b50226 0x1af4050885702ea) (w 0x3dc38486a70e7a 0x5d605a80fd0dca 0x1a94398825d0d89 0x1704331873702ea))))) (q (q (q (q (w 0xfbc02386ab050e 0x2644192832b124e 0x42a182ab0f22 0x3ec07b83150226) (w 0xffc07e86e5043a 0x148c05a82bb0832 0x1ed20bac315075e 0x1fdc35587070142)) (q (w 0x3ec23c810d032a 0x2d407e86e5043a 0xb243b3845f05a6 0x1e444c88523052e) (w 0xebc0ba844f0592 0xc5408982bb0002 0x215c3604001816a 0x44e383843b0142))) (q (q (w 0x137c09f817912c9 0x1bc20bac4e30946 0xaee3d0816d020a 0x177a18aca830001) (w 0x419781b514ea 0x17bc3368368864b 0x2ec14185610b7e 0x93c04e809f017a)) (q (w 0x150c0ef88570f4a 0xdbc1de43698b26 0xec61a48736875f 0xece00080b50162) (w 0xf9e39f83250e61 0xd2c10e83b30d22 0xece00080b50162 0x1eaa1f3c21d07cd)))) (q (q (q (w 0x41a483410f02 0x114c1b44417816a 0x1b2405e872686d3 0x2d407b870d0d3e) (w 0x1a941b486d0885b 0x2d407b873b0e62 0x1b1c24b4369885a 0x26f402183dd03ae)) (q (w 0x10e229862b0cda 0x1aec1248a390f81 0x10c2df88070506 0xe441b482b10f9e) (w 0x11342a187ab0706 0xecc4468507043a 0x147c39a83410896 0x1c441a5868d0e5a))) (q (q (w 0x2c41a485210e4a 0x16fa1eec001016a 0x1cec3e785df0086 0x1cc438a86910e52) (w 0x148428f834b06d2 0xe0c1ee8507043a 0x22343d583910562 0xd041a4844b0766)) (q (w 0x2c405a8001089a 0x164c38380b50e26 0x172410e85de8087 0x419788310c8e) (w 0x57c4c34369836a 0xdac05987368767 0x405a844b11aa 0xda434843dd8086)))))))) (q (q (q (q (q (q (q (w 0xda605a80fb0e62 0x2774216c917048d 0x1c4c1b483dc8877 0x131a1b4c73f016a) (w 0x23541ba836b164e 0x405a83690832 0xed405a43698086 0xdcc00543758002)) (q (w 0x21f41b582b11616 0x2d41a283410536 0x10c1b483750002 0x2d41d882b18992) (w 0x176c19243698002 0x1cc41b482db0dca 0x2d4158834b0d22 0xf9c1b443258002))) (q (q (w 0x405a834b0d26 0xc963a683250562 0xe4416d8b2f1341 0xc9444687ab082e) (w 0xac41a08349068a 0x10c00080b5062a 0xac628f84c88087 0x77c26a85010465)) (q (w 0x1a4439d8737036a 0x3ec0218001065e 0x190c2df8757016a 0x150c12882830b8a) (w 0xac4264889b043a 0x1c9c0a5868e864b 0x740d086bb10ea 0xef40a1829d0572)))) (q (q (q (w 0x2dc07680eb1036 0xd4c059836b07ee 0x16fc3ab8521064a 0x2c42a182510506) (w 0x87415884c9062a 0x2d4000844d01f6 0x2d4389873f0da2 0x91c0b2800a8297)) (q (w 0x1f7a192c043122e 0x1f240b080470d56 0x148444d83b91392 0x2d406980010166) (w 0x3f4372836b0086 0xfdc05a80f701f6 0x2c418a84c901a6 0xdc420a414b8296))) (q (q (w 0x164c1748459119a 0xd04021851f0e0e 0x2d40a583450692 0x135436643698002) (w 0x12a414385c50c86 0x20e44c384a50d56 0x364076803b05da 0x10c1978543016e)) (q (w 0x1c1c000834b0692 0x3f437280f70b26 0x26c193403b816a 0x16c58680f10d56) (w 0x52c1a583490086 0x3f4372821d0002 0x52c01d800b016a 0x3f4372821d06d2))))) (q (q (q (q (w 0x4243ff403b816a 0xe7418e85170942 0x3ac041808f077a 0x1c1c1a4804301b2) (w 0x113407b844b0b26 0x3c2041c0b50002 0xc9e052808f80c2 0x28c1b788830779)) (q (w 0x52c193803b06eb 0x422685930e0e 0x8e4041403b816a 0xda4021814b0076) (w 0xd04290889b0536 0x405a814b068a 0x185a01dc5930e0e 0x262c0058061056a))) (q (q (w 0x12bc22e88811616 0x10c1b4803b05d2 0x52c1a283490682 0x17b201dc001016a) (w 0x28c1d740838b26 0x58453b87ae86d3 0xec62908a92875f 0x57418f83af0d76)) (q (w 0x10c01d889b0682 0x2d4000814b0692 0x41400f800a87bb 0x272426680cb01d6) (w 0x1d3c1ee81890286 0x1aec35582870b7e 0x87418f82ed075e 0x150c44d852102ba)))) (q (q (q (w 0x1b941a4834b0682 0x52c00080b501fa 0x164c383803b0086 0x34c174894082bb) (w 0x52c1a2803b02ba 0xee0218001016a 0x106407583b907ed 0x9da0a5c03b016a)) (q (w 0x12e45888447134e 0x10c01d87d9040e 0x1cec424867c82bb 0x129c26a8143036a) (w 0x17141f887570c86 0x2dc366852d0b7e 0x10c000832f0a86 0x3f40ae86e501f6))) (q (q (w 0xec05a841901ee 0x1a341d68724863f 0xa1c2e2864309aa 0x3c402389e10d56) (w 0x12a41de831f06ee 0x28a41ac861d058e 0x2c9c197854302ba 0x148407d80f70002)) (q (w 0x1b9410e889b097e 0x10c20c814b01fa 0x2c415880b50076 0x187424e843a8297) (w 0xfe41fb836b06ee 0x1064021814b01a6 0xac401d80b50162 0x1cbc3ec837c8297)))))) (q (q (q (q (q (w 0x2d405884190086 0xabc2c5415d8076 0x24341fb815d000e 0x774372811301a6) (w 0x10c07b80fb01fa 0xec05a80b10832 0x2c6158814b05de 0x1d5c36888490e75)) (q (w 0xd24366852d0b7e 0x3dc00080b10696 0xc742538143016a 0x2dc11c80d906d2) (w 0x87407b87ab1136 0x20c59382db0dca 0xc5405880430002 0x2ad206cc0b50076))) (q (q (w 0x14e429f84a30a26 0x2a089c0430076 0x1eac18e82ed06d2 0x10c0418b270162) (w 0xc5405a803b0002 0x2c407787a88297 0x1f0402d816682bb 0x52c253815d01e2)) (q (w 0x36419381130982 0x3dc16d87ab1136 0xec02183150002 0xea06cc0b50162) (w 0x1cda089c0431196 0x42c43686ab09aa 0x99c14185c50c86 0xef41c8853d0492)))) (q (q (q (w 0xcbc2a184a7063a 0x8743d5834b0692 0x24d459382db0dca 0x12a400080eb01da) (w 0x2c401d889b0226 0x20920a5c043016a 0x32c089814b093a 0x10c44d823901da)) (q (w 0xc741b441138162 0x412284a7064a 0x2c419380431136 0x5941ba800a8297) (w 0x36408983270296 0x2c40008b270f56 0xec02183150106 0x20e2c98707016a))) (q (q (w 0x740ea819f0521 0x9dc30b81070016 0xdc416d884f01da 0x2c2c06987ab0bc2) (w 0x262c1fc83f30ffa 0x20c17484191566 0xec05883490696 0x605a80010086)) (q (w 0x18fc21c403b8ea2 0x20e000863e8087 0xce402689f30885 0x45c2cc40b18002) (w 0xc2c32d40b58002 0x1bb4021871a81b3 0x2243ba40438002 0x52e00088d88227))))) (q (q (q (q (w 0x229a0aeca1f0e39 0x2a64370416785ba 0x12e447f41dd8fca 0xabe14a89508523) (w 0x139a158c1cd1659 0xf443cb42db8392 0xbbe000889285db 0x1cfa16dc4c505b5)) (q (w 0x16ec37c43158fc6 0xc7e08b8688863b 0x211a192c0c712cd 0x31400543458ee2) (w 0x1c8a062c0c7064a 0x3044fb40c782ba 0xc960af800a82bb 0xa0c0d182490b21))) (q (q (w 0xda608b872486b3 0xdd657686f30e45 0xa1a1bec0010ce1 0x43a9428786b2) (w 0x27fc4b9894486b3 0x432243ad84ca 0x12e4507887887a3 0xe9600083a487bb)) (q (w 0x11021f3c0010889 0x43b744158002 0xf9600083e4882f 0xf821f1c00107c5) (w 0x422143e18002 0x10fe000843e8877 0xeaa1d4c0010751 0x41d343ab8002)))) (q (q (q (w 0xfa600083e8874f 0xc6218bc001062d 0x418943198002 0xc6e000831a8627) (w 0x2302220c0010e95 0x42a244438002 0x1166000866e888b 0x19ca23fc0010ce9)) (q (w 0x445a44c78002 0x140600088be8993 0x1612284c00111c1 0x401745178002) (w 0xa9e00082a6805f 0x25d2296c0010ea9 0x43af45438002 0x158600088948a8b))) (q (q (w 0x2a422a8c0010aa1 0x43c645798002 0x162e00088328b0b 0x12c22a3c0010a8d) (w 0x433544b18002 0x16660008aba8b27 0x1eda2d1c0011385 0x457c45b98002)) (q (w 0x17060008a128b77 0x16c22e1c00115a9 0x433b45b18002 0x178e00089da8bbf) (w 0x22e22f7c00115fd 0x433245fd8002 0x18de000871e8c57 0x183231fc0011211))))))) (q (q (q (q (q (q (w 0x12c1af40018002 0x182418d83330092 0x1aea025c2a105ba 0x11c0268333833a) (w 0x18362fc83a886bf 0x1a52322c8b7074d 0x45c420464781ee 0x45c3dc83a88cb7)) (q (w 0x2f42c246638142 0x19a605086448ccb 0x19ae0cd8aad0339 0x19b61e583cd0bad) (w 0x19be19884030875 0x62a338c4c51339 0xe2a339c3170cce 0xc34252438b819e))) (q (q (w 0x19de2e484448ceb 0x21b233dc03b1121 0x68c2c9467d82c2 0x1a360a685008d13) (w 0x2b4a347c5210571 0x22c40b4699860a 0x102c32346a781aa 0x42a205c4050db6)) (q (w 0x191e0af89ef10da 0x1ad62f985ff07c1 0x28da35bc0ed0ba1 0x3b419546bd8246) (w 0x128c25e89c88d83 0x1b161b183d0897b 0xd3c3a184850ed1 0x24ea1a7c2950532)))) (q (q (q (w 0xd8c1f446c79586 0x1b3640589c08d93 0xbc2369c193126d 0x4440a946f3860e) (w 0x54e2ff8a0a8223 0x1b1c14886d30945 0xaa41958b130972 0x106421084230f2e)) (q (w 0x7741a487b307b2 0xc5444d85210fd6 0x117427a853a8553 0x24dc0e886ff0ce2) (w 0x121c47f8991062a 0x106447e8b1309be 0xd241ec879710c2 0x1b4e18a81dd0fd6))) (q (q (w 0xd741b185050e75 0x38405483aa8deb 0x17242c085f50502 0x2f42a186070c02) (w 0xffc37286a5049e 0x68c14e8715084a 0x106441682cb14f6 0xc541ec87970846)) (q (w 0x1c1c0ee87eb0692 0x160610e828081c3 0x2f411a87570b7e 0x75c37286a5049e) (w 0x109438380e10dea 0x68c155845b0e2a 0x106441682cb14f6 0xc541ec87970846))))) (q (q (q (q (w 0x3860ee87eb0692 0x38436887cf0489 0xab429b85310552 0x106436984b9105a) (w 0xc541ec87970846 0x3860ee87eb0692 0x25340b581931461 0x20b41658a7b01c2)) (q (w 0x1e5c36984c50972 0xd241ec84190846 0x38618a87eb03ba 0x5b4002805d14b5) (w 0x27a445d42ad82d2 0x1b4e08381d487b3 0x2c4cf865f14c9 0x1941fb81d1020e))) (q (q (w 0x1d9c3fb876501da 0xb4c26f84c5052e 0xb34164879103ba 0x3dc07083150832) (w 0x2c6c4b587eb05d6 0xc5414b82c903ba 0xd2436042cd81c2 0xa6c1c689a10fd6)) (q (w 0xc5416680e105c6 0x1aec00e87a08d83 0x1c3c36886310016 0x12a41c6873106e6) (w 0xe5c29e82490a36 0x1aea28dc0b7062a 0xc8c28d46318342 0xa6c1c689a10d82)))) (q (q (q (w 0xc5416680e10f2a 0xba417582e305ae 0x262c00542e383ba 0xd2420c88c71162) (w 0xc5417181dd0fd6 0x146e1b1866885c7 0x14740eb873b043a 0xe6407680ef0126)) (q (w 0x19a638383bf071a 0x75c37185db0a35 0x3b407780930a3a 0xe341cc86690dae) (w 0xefc02d800b07aa 0x231c171871501c2 0xb3419482a91192 0x24e0ee87eb0692))) (q (q (w 0x77458a834911c9 0x255c0ee40ef8fd6 0x24c070831505ca 0xaa418a80ef0733) (w 0x3be04982e3059a 0x2f428dc0f70d49 0xc54216853c8cd3 0xd8c3348994885b)) (q (w 0x13a421687070da2 0x1b8e28e873a8d83 0xd24195829d0d82 0x2401f8039007a) (w 0xe6417a81dd0e2a 0xaa414c8397072a 0xb5c17180e1077e 0xf63f580ef0126)))))) (q (q (q (q (q (w 0xb3407082a907a9 0xf63f580fb007a 0x24e0b5803f01ad 0x35e08b81df0c95) (w 0x63a070c03d0ded 0x11343f540ef8f0a 0x1b9410e820e8553 0xea42fd85ad059b)) (q (w 0x147439482a10142 0xe5c1df8a0703ae 0xa644ab80e1071a 0x1fac1e78707062a) (w 0x11e400382b685c7 0x12142728137085a 0x125408587290286 0x12a426282670966))) (q (q (w 0x19a436888f90a7a 0x217c2ff83e9016e 0xa5c1df85f70be6 0x38416e82a9072e) (w 0x1cec1b1845f0e62 0x1c541e7870705c6 0xa641c68957113a 0x1fac18a803d072a)) (q (w 0x384050896281c3 0x1cec1df83cf0e0e 0x255c44e871505c6 0xc5401e8395071a) (w 0x24b2070c2990fd6 0xffc1f041378832 0x17cc25485ff11f2 0xb7449284b306c6)))) (q (q (q (w 0x1ca438381370e2a 0x1fac1df831510fa 0xb8e398803d0dee 0x8421c6c4231251) (w 0x2844b185fb0b5a 0x11e438a810d0bb6 0xb4c1648707026e 0xb8c14d887d08be)) (q (w 0xf418a838d12ae 0x1fac39d80e1077e 0xb260ef8644826f 0xf52171c0fb15b1) (w 0xb4c09b80e10a3e 0x198a1cbc2a909be 0x147439443998542 0x1bdc1df8399079f))) (q (q (w 0x4dc43e8707007a 0x3ec58343998fd6 0xb8c1cc43d5807a 0x130c3f583d50dca) (w 0xe6635d8315072e 0x1b921eac6490fa1 0x17ec216c5c90502 0x1ca415085db074a)) (q (w 0x281c124835d0a3a 0x42c28889890a7a 0xe643fb81a3037e 0x130c43e829b0e0e) (w 0x3841df8397098a 0x4dc01e86f7062a 0x5fc08543978fd6 0x81c242853f0733))))) (q (q (q (q (w 0x1da425c877b157a 0x3841548397123a 0x147409b40e1862a 0x17ec48f86f4826f) (w 0x176c05083a912d2 0x137a1cbc7070e2a 0x1ca415083970a62 0x1c1c16e813708b6)) (q (w 0x247416987150e62 0xffc3cb841905da 0xc5415486f701c2 0x7743f583bf007a) (w 0x4de47a83a481c3 0x84a154c7bb0755 0x10242e642d383be 0x12ce1ff843885db))) (q (q (w 0xc5c14f80490b99 0x113c19785090626 0x181421c83ff0812 0x842024c2dd0bd6) (w 0x77c0ed80290222 0x294166800b0bb6 0xa8c1de809b0146 0xa61ae80e1053a)) (q (w 0xd4c085879710c9 0x138426f89a7037e 0x1194549847b0d76 0x12a40b9802908d6) (w 0x16ac30f84970922 0x1a9434880490c66 0x23dc39882dd0ad2 0xe3439480f701f6)))) (q (q (q (w 0xc54290889b0fd6 0xf6c0ee80e1007a 0xd9c1b0836309d2 0x23dc18281748053) (w 0xf418a84b90942 0xd8c01487068093 0x125c0a1891a8053 0x45c10885a910be)) (q (w 0x29400589b70d76 0x1792088c09b0146 0x11c47e831b0952 0x3c414e89f90572) (w 0x1cc42298111077a 0x226c2ed87290092 0x3ec33486d10a42 0x38401e87eb0e0e))) (q (q (w 0x2dc27483db03ba 0xd8c01483df0093 0x10b4310402986ba 0x7fc37a845108ca) (w 0x42c288853b0492 0x68c09a86bb134e 0x176c050847b090e 0x1ca415084df09c6)) (q (w 0x1e5c28f88610e0e 0x1cec46b80b31436 0xa43f5831501c2 0x262404c411183ba) (w 0x143c1ce8a07010a 0x1e0c02540858842 0x176c10785a90d22 0x118422d83970746)))))))))) (q (w 0xffc39882dd07b6 0x1fac0ee80e11436 0xd741cf8a0703ae 0x286c29880fb079e) (w 0xe7c042829b057a 0x1fac39d80f70972 0xc5408884c301c2 0x12e0ee835d0052)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,542278793643060787966204633110),(1,2139948428184489377798),(7,10847144907794660253719),(15,38219666114402621207803238471070498951),(17,1139514622124392616),(19,76171218835662161023672476),(20,7084130751884424798287),(23,6774587278111916776881606179225670),(26,792729753094414482),(29,3383424),(30,13893107841),(32,15717511525130361974661126),(33,579423645832091459789945266202),(36,4259781424734037218638078507827227),(37,58033199011348617867419718),(55,82209907568657337390530567),(61,21269980672137193424543189720009203790),(65,2842752),(67,103366643605651),(71,113809789468807),(73,599233709255209286278952878251),(74,2176945508470663233542),(75,16443482301),(88,38689205310393034637434897),(89,132506252378321),(90,576517380306714638),(95,13208337187767973437487),(98,8965964399368870273158),(99,9298240005718076661856),(107,287236849531992808751834193962),(108,132505983885488),(112,14564196481),(113,47189460052425859839010432891090083866),(119,1508731716511252494),(128,3416435),(129,220455571390504),(137,102266997989527),(140,76473561110659443088392348),(141,37480722275694266527842348),(147,1612416766616289350),(151,108816532138533191454097478),(155,35063091961362347096424518),(158,6899915548466227757198),(162,11142099159290017587238),(165,70375254491216),(167,129207382007947),(169,15385021456670903459869),(170,32038452888361113923944458),(172,6862977020473640075402),(174,968376735967191175),(179,109412398870107956041179215),(187,63140926257732844179407098236942032968),(202,11879637135),(216,1842007985212497937),(217,1441222253865148433),(233,8855504605810728960144),(238,16107700353),(241,34456525915544702910005266),(244,1094478076094660755),(245,103916332540050),(252,1058448728716075162),(257,1139542662825058485),(259,1139543212648267957),(260,7859263338288086687922),(274,1573049),(276,1515693),(284,129207784136843),(299,15089729419808250069021),(301,1842040971433844776),(303,37478951172067865624117276),(316,128655344123947),(317,76169411027718040785748122),(322,11806564795893561131055),(323,96720965439677303217463352),(328,1139543212648112304),(329,220457719136328),(338,32039633624114613744893962),(339,846849518089030855946956030024),(340,1508753709428424726),(342,70730646913613845308473515),(343,1008927827197239452),(344,132504104632497),(349,70729503089362892556976266),(356,34759864332735813171740694),(360,105565598990393),(361,1396179110363185174),(362,8892371093803075444872),(365,9335137996364538454189),(367,112443752373284640605765714),(368,198465338834984),(369,123699420602415),(371,76171255918323485374070989),(374,230284353468854243445463662598),(375,70375254491224),(382,13429788193594314154028),(384,114852675792881974466011165),(385,1040427732398391434),(391,1085489020795486384),(393,1504246261309063238),(394,16913006721),(395,1504246261309063182),(396,1504246261309030414),(397,1504245711217672206),(398,9298086840439994327101),(399,1035907082286850064),(402,842269349062525062),(403,118211392782471),(409,96768432914478),(418,73450877460084016599351430),(423,9335137998014946844841),(424,132505379938449),(428,1080977168857309276),(431,792726998207307791),(434,132502963167313),(436,1080990361922691111),(441,120960977641619),(442,138554573062273),(445,9003105606939358675099),(446,3440768),(451,13892706350),(453,129205167079563),(454,1139543762806776013),(457,986399381686542483),(460,103915929870504),(466,1540279456911474758),(467,1540279456911474710),(468,1540279456911376406),(469,1540278906820018198),(470,9335151511563211907259),(471,76171182131347188388061326),(472,14428790823),(473,8486344543253510054022),(474,1013431426891784399),(487,1990758),(488,576511335945879578),(489,15034163414),(490,117659489484939),(491,139102986313901),(492,1089974476467544234),(494,9335137998015282348220),(496,1558296054712647754),(497,1558296054712647706),(498,1558296054712582170),(499,1585337444088873040),(500,1558295504352788506),(502,1040445325188653191),(506,66499000721093873307435159),(517,864759854173741120),(518,1837537373954220104),(522,1585337444088905816),(523,1585329197751664657),(532,139103053611165),(536,12987070839973862924305),(537,4243188036700694306896),(538,34156102444244244965580829),(539,12618090910408166268998),(540,12765628834750780792858),(541,1585337444088905808),(543,1585320401323098192),(544,68723839205405),(545,70372502683670),(546,3539072),(547,1103514965451964596),(548,8966171583096624423118),(554,7504798597241389314228625806295080),(555,2213875032012842385434),(556,3408000),(567,8892380109248801398926),(568,1049453076279591087),(575,3506304),(581,131957033410728),(598,1761382),(599,76171182131347190535807180),(600,563012080190840879),(601,12766142253354638237722),(602,1914089222441812010),(603,1085494517279621265),(606,76170997623352613229904026),(607,1139539913509396685),(611,3473536),(612,35063091961364546388115530),(613,9298244509316563935374),(614,9298240006267967209642),(632,1878064824006098994),(637,74055672631994579234283722),(639,9335142488417951441051),(640,576493191252230170),(650,74055635761024430757281999),(651,4612172460518827057181),(653,1843228),(661,134702188298408),(662,70375254458448),(666,1844890605994411081750),(673,12765561280206010277917),(674,4722884455657577693222),(675,563012083009585200),(680,29319845686888028321480733),(681,1918659564041173876746),(682,8486466158039661658246),(683,835670),(684,1860050425496748082),(685,213308745809960),(686,213310893555784),(687,103366643761291),(688,6510092336),(689,224853617901608),(690,113809252540554),(691,15436791923),(692,7181459542),(693,2810167),(694,3547451),(695,1058466323049865370),(696,3186959),(697,3514641),(698,3547409),(699,35063091988392191936053318),(700,24181431311148993462222862),(701,1094478076094881946),(702,3416349),(703,3514653),(704,175926223011888),(705,216057524879400),(706,27808651491857247890653210),(707,216059672625224),(708,1139544311153205436),(709,4722848401019082522671),(710,162181455118376),(711,1085496717980852429),(712,846779546095444138),(713,70373106745392),(716,576514084724932637),(718,3547439),(720,106114953126063),(721,576487143736950822),(722,34760749866534888649719855),(723,1892438),(726,3547447),(727,10335928343),(728,576523978249035802),(732,576517380373864462),(733,12987435648588190589020),(734,130307833077937),(736,436884901942657053),(737,62126769537071),(740,3547457),(741,3187015),(742,3099395317538511470598),(743,120960977551547),(744,1058448728514674830),(745,68725987041368),(746,114363101438023),(747,224306009833544),(748,109412615340170),(749,1572921),(750,1085473624813813926),(751,12322861933837510909966),(752,1103511116020621519),(753,12987084357369814777885),(756,4722848418062922276878),(757,3514703),(758,1990742),(759,106394770266998495117312097),(760,3383639),(762,3449175),(764,3514711),(766,576529478290440221),(767,3416411),(770,3514715),(772,100949254004974105169363023),(774,1932092624492609558),(775,14832836817),(776,11585118278274758623261),(777,11806492703664504242205),(778,8929093429219252453522),(779,1058466322848465038),(780,2974055),(781,3449191),(782,1139543762471190740),(785,933974),(787,1139544861982597307),(789,576496490189807633),(790,1139544860908855483),(792,93469629595694),(795,856725237389638869256136818714),(796,1360143715536330794),(797,1058466873409667279),(799,576522881220673615),(801,3481969),(802,3247018815224197562390),(803,6899893027717902352523),(804,14362534027),(806,35063092006408789804146735),(812,4722848418613416312911),(813,3800254485006878162958),(814,8633923006042299809964),(815,1053958323832209555),(818,27808651491857247890653213),(819,129758143275051),(820,123701165514779),(821,1049465168827113642),(822,224306882355276),(823,12987084341976249262157),(824,1139543210836074669),(825,6775072594738679978593589918031886),(826,1058460825156141226),(827,2629760),(829,576522881958805552),(830,1058448728514699406),(832,1080977169931051089),(833,284758551638698825639736459302),(834,8043708236831950323793),(836,97315369525308),(838,4722848400468722704410),(839,968387183005720710),(844,981899631356141706),(848,9298212941231439749181),(851,70730241049204429214081162),(852,3416427),(853,1080959577744744497),(854,13577871088677286715472),(855,9298217479472999424154),(856,72846488503903778604712080),(857,128108541042822),(858,1544785255830536266),(859,1058448728514674843),(860,34760602292582298973306927),(862,8523238031402606968974),(865,8670987648569691291822),(866,4722884447410435317786),(867,76473450479738445022986409),(868,12765664862997775466522),(869,117658080100491),(870,35063091929836598136889370),(871,986406529451376782),(873,8855301946026721902736),(881,1892466),(884,963883576465236046),(885,8043708236831480209423),(887,1035941169227751463),(888,13356040359),(889,995415378242396298),(893,1612345298024710191),(894,846824135148410040490903928854),(895,1139543212648317098),(896,936862532081139847),(897,139102919450763),(903,120960977617083),(921,8634085096041432768608),(924,9298239962829606887517),(928,8855446057364291846193),(930,113813011112078),(931,3383655),(932,117661905379462),(940,2892091),(941,8855473062466563088465),(942,3481959),(944,2973999),(945,1058466873409683663),(946,132505044328583),(949,1441214007528063023),(950,8855419025868775497821),(952,1094477525801844870),(953,72846340956976084891861126),(954,102266997989522),(955,139104596893867),(957,1139543212648366288),(958,1139543212648317130),(959,3514721),(961,3481935),(963,3449143),(965,120410416005259),(967,3416379),(968,1058466322915647686),(969,1139540462862172328),(970,139103053766856),(971,139103322218696),(972,91819556847751),(973,3481903),(974,32340979549720044529565710),(975,113810661916807),(976,8633913992245169733770),(977,35063092006408789468790858),(979,76170591763467142023053466),(980,968387732895359118),(981,123709286916303),(982,14698111110),(983,1058448728581857422),(990,1139531116342493384),(991,1008923428546789520),(992,113811198787734),(993,869297544769192109),(994,113811266068650),(995,1139516821147631770),(996,120409073827982),(997,1360143715536330766),(999,12550627462),(1001,102816082477195),(1002,1062978718233223343),(1003,1085473625686343855),(1004,1139544862318485724),(1005,2213875028713502097430),(1006,1094504467595583658),(1008,2842967),(1011,16913268865),(1012,15033442417),(1013,15033958529),(1014,76169927396920719559073873),(1016,8929206021953145167936),(1017,1085497268004847784),(1018,16107962497),(1020,134706416214162),(1021,1135030266030686301),(1024,1080987070167130256),(1025,1040445877024571527),(1026,986404330495197326),(1027,11806492703664302841873),(1028,3449203),(1030,70730204160225930346872970),(1031,70730204196259672953536647),(1032,132502963200105),(1033,9298244509318241452204),(1034,76171219020309195453202601),(1035,8634062630277010899082),(1036,986406528444915883),(1038,7895976663756162818182),(1039,1035947767102824487),(1041,968387732895285383),(1043,1094495120404332698),(1044,118207634555014),(1045,14429642890),(1047,131949046661206),(1050,76171219020333934464827560),(1051,102816753819802),(1053,132505379938511),(1055,2066260542078180442126),(1057,986406529451376787),(1058,7969961829222340280455),(1059,8633918497494601515146),(1061,114363102478511),(1062,986406529451647123),(1063,1139544861244612796),(1064,1918659564040838266886),(1065,32340684347767820887670790),(1066,932356184748441735),(1068,120410617782426),(1069,990912328639144083),(1070,76472638732917312979525774),(1071,3481963),(1072,1085497268072218825),(1073,1044962122311188519),(1074,139104060407989),(1075,130303873360014),(1076,103915594293390),(1077,1139531663749259406),(1078,96218677321870),(1079,1035924132972388494),(1081,120410952851598),(1082,1414193508939948058),(1083,8855301946026721869968),(1084,1085497268005109960),(1085,120409074057386),(1086,123709622509772),(1088,123709890977992),(1091,114363102445719),(1092,1914089222441615402),(1093,599233709255209296722970951818),(1094,9335151511563212128460),(1095,113813011087535),(1099,981886983818403975),(1100,563003285842837578),(1101,1859799),(1102,8634067138824709456076),(1103,1441220604597829661),(1104,1135037413930541228),(1105,120409141239986),(1106,1085497268139204777),(1108,38689205292383034577305622),(1110,134702725243050),(1111,12765709902292852490266),(1113,38689205305894383349358621),(1117,1089974476467503274),(1118,113809789468811),(1121,1062978719844114637),(1122,1139540462862344379),(1124,8486466158589753508040),(1127,1089992620221554834),(1128,1139544312226996437),(1129,8707921672962785788108),(1131,1139544312227045589),(1133,62266099870727869073277062),(1134,175930450911280),(1137,114361021366381),(1138,4746653365566915466453483746058440),(1139,1139531116543705242),(1141,1040428282691272873),(1142,76473450484245341574242449),(1143,106115489013809),(1144,188022998622290),(1145,133055739748507),(1147,76473450479738995181469900),(1150,132506990485703),(1151,132506990485680),(1152,1085495067505336465),(1153,103366643761299),(1154,76473450488742895968469198),(1155,130305953980587),(1157,1085496717980950733),(1159,16443408563),(1160,1139516821147566234),(1161,986391685037965469),(1162,132506990739537),(1163,133053592002706),(1164,8929066403223441719442),(1165,1089973925570625682),(1168,1855553419583356976),(1169,963856088674541596),(1172,1139543762806735053),(1173,8043483056850581823504),(1175,626470808782878213465190285513),(1176,11806492736650255753272),(1177,1441220604597854256),(1178,1139539913106481325),(1179,7084346957107501006992),(1180,10335993871),(1181,9335137998015416770772),(1182,8892393620597372199057),(1183,130306826453197),(1185,1139543762806472877),(1188,8929215044004330725581),(1189,1666400589322141749),(1191,9335115471769533120691),(1194,1094495119531794579),(1196,1085497268072095913),(1197,1094477525197996179),(1198,114363102445713),(1199,1139540462862295197),(1200,76473487395749536770457772),(1201,12618090910408166268950),(1204,27808651550416138681237526),(1206,1139544311153000629),(1207,1139544312226742453),(1208,2974031),(1211,1747432393037717551),(1212,120410617757883),(1213,102816485294234),(1214,1139540463198052540),(1215,1139531114798727325),(1216,132502896590993),(1217,1058449279075868826),(1218,932356186829086859),(1219,1035924132972314758),(1220,139102986346675),(1222,1085463728604979342),(1223,120411087610010),(1224,114363102445743),(1225,9003065076741266096306),(1227,1094478076094881962),(1228,8670987648019868237962),(1229,932356183674732686),(1232,1139531116342476954),(1233,1085481323207401670),(1234,1630433364417462314),(1235,1139543212312354989),(1236,1950085030084952078),(1237,896344759033901351275193958474),(1238,8265082710607321956496),(1239,98416425255046),(1240,8892339547163059257488),(1241,108816532138533191453835302),(1243,1089973925906169995),(1244,576496489652862998),(1247,544759813427198308464242081834),(1250,1396179110363332646),(1251,1035951066040360999),(1252,76171182131347188388020378),(1253,8634058125027579388042),(1254,120410684416142),(1255,9335146996416699236506),(1256,127007553347719),(1257,129207784546474),(1258,12322888959833724805134),(1259,9298140903428007329856),(1260,8264843975289668640829),(1262,120409141239978),(1263,1139543762470928564),(1265,102814740267142),(1266,990912328102273181),(1267,8486466157489234174016),(1269,1053944579802652841),(1270,9335142475223274987690),(1271,842269349196808334),(1272,1135026963334570077),(1274,1139543212648366256),(1275,118209245298823),(1277,8929070911222122234002),(1278,806229005225246854),(1279,9335151511563211866284),(1280,626471413208682846405227020459),(1281,71032730812578761746538634),(1282,1058470170803527855),(1283,9003105611336935686322),(1284,1053969871657287846),(1286,96768768532615),(1287,1139540462124204220),(1288,76473487400244890865991861),(1290,8633913992795529773222),(1291,1139516821147680944),(1292,96768768688143),(1293,1085491220020134100),(1294,1139544862318485692),(1296,11585037196439035723823),(1297,13355929156955920621615),(1298,1058466322915647630),(1299,15034138713),(1301,8744810635517526139046),(1302,128104850071694),(1303,118207835955342),(1304,8634058125027780444298),(1305,1040430481714544807),(1306,8634098642579275219111),(1308,6936818041062713122950),(1309,9298167934925336166493),(1311,1441205211435073592),(1312,1080994218401956011),(1313,1103488024195801264),(1314,15235178663),(1315,128657693171867),(1316,10334953487),(1317,120406858768467),(1318,13208386729564038815782),(1319,1058466322848104590),(1320,106115489988781),(1321,7600761199081552486428),(1322,9298244509318241558704),(1323,130305752514731),(1324,4746653365566915461945481910894726),(1327,8707921672960638042284),(1328,8265069165717538734161),(1329,936862533691826311),(1331,986402128183541899),(1332,13355924648408021327914),(1333,1058449279075877039),(1334,106115557187752),(1335,72846488553454369823391887),(1336,846779545692487814),(1337,119857237434461),(1340,120410617364555),(1342,8671010152272834715817),(1343,1396179110363332630),(1344,1139513522210095258),(1346,846779546028318867),(1347,8265123242997524987979),(1348,1139516821147631786),(1349,6369444191570174390306302847287346),(1350,70729023428980979902242951),(1351,579425458483167335003517681831),(1353,15435423783),(1354,96218677297287),(1355,1062225701984066208323351543830),(1357,792729753027199111),(1359,932341891634380939),(1360,8892389113150192607367),(1361,132503232192687),(1362,70730646931628243079741582),(1363,1085473625216540847),(1364,9335137998015349260457),(1365,9335137990317962666160),(1367,8855473062466562695215),(1368,112443752373284640605503538),(1371,96768768483371),(1372,9335137971074227364009),(1374,1139543212648169648),(1375,129206173704365),(1376,1139543212715114672),(1378,9298244509318174482601),(1379,11142189231282564972561),(1380,32039633624114613744893979),(1381,932341891634348167),(1382,96768164479022),(1383,13208332681419566997551),(1384,932341341542989959),(1387,599233708111389552671066538156),(1388,79169199677487),(1389,9298140877039728304144),(1390,1360181098864492558),(1391,8043645193034236928064),(1392,98967926169768),(1393,128105185681579),(1394,13208386729564038815791),(1395,1139543762806513837),(1396,139101174472872),(1397,9335151511563211907253),(1399,1080963428250927248),(1400,1139543209829400749),(1401,9335137998015349399721),(1402,1139540460714565787),(1403,79171347423311),(1405,138548934877277),(1406,9298086840441269624910),(1408,1135024762163830873),(1409,103366643761309),(1410,76473450479738993033724076),(1411,113259361722383),(1412,119853277749277),(1415,1139531116342124698),(1416,76473487400253688703828142),(1417,72846414743955678869184710),(1419,76473450479738993235148974),(1420,1085493965846020205),(1421,1085484072322023622),(1422,1589803657770385434),(1423,66196437121189355780538432),(1424,7342742365850772844723108072390698),(1425,8670956116774760267930),(1426,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545478,get4 s2545478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec02582a1079d 0xa439d85ed0052 0x27d423687f28053 0x5ec08283d70dfe) (w 0x12e4103897d04ee 0x286c2278305113a 0x3dc20c83f30e1e 0xf418a87eb0e2a)) (q (w 0xd74014804b81c2 0xb74264402983ba 0x99c0ef86d0810b 0x137c33884870216) (w 0x124427984a90a76 0x217c18a81dd08a6 0xf8430088090c06 0x218a04cc02905ba))) (q (q (w 0xeac1088111853a 0x1c1c09ac5db0142 0x26439484830a42 0x181c30085ad0bea) (w 0x1cc422f82dd07c2 0xffc3cb844b125e 0xc540ee8029007a 0x26638a84e90fd6)) (q (w 0x4d63c385f50269 0xc5c0a1835f0d21 0x4d431785e7092a 0x5ce3f580fb0052) (w 0xa0bac2dd0b4e 0xa7c015866905da 0xfa41f080810546 0x18142798313062e)))) (q (q (q (w 0x18bc31988090bd6 0x5d439484530922 0x1cc422f84a905ba 0xcbc26c84db0706) (w 0x113c50d87d90a72 0x7743f580290132 0x1c54274831501c2 0x182402483e88007)) (q (w 0x1e0c3028391065e 0x193c328861d089e 0x21427684a907fe 0x1cc416e84530f46) (w 0xf4230845d11ee 0x13a41c6802901c2 0x1c5418a81dd0fd6 0xc5a015c0030a0e))) (q (q (w 0x179c34886bb009a 0x12142708135037e 0x19a436882690216 0x77407d80290092) (w 0x13a422f87eb062a 0x1c1a024c73105ba 0x42c2908485026a 0x1804368831504d2)) (q (w 0x92402483e90d9a 0x1ca42838029141e 0xb74274845f0056 0xd4c19787150e62) (w 0x77405985130722 0x12618a80030fd6 0x12a426c84db02e5 0x117c01587290092))))) (q (q (q (q (w 0x1c5439882dd09d2 0x1ca42d381dd065e 0x21843cb40498056 0x1a42040c44f0a62) (w 0x68c0a186bb158e 0xbc455484a50faa 0x75c49a838b0216 0x28453f820f0da2)) (q (w 0x16742d685210e0e 0x23dc22884ed0ca6 0x2cc02485130972 0x1ca42ed80810896) (w 0x3ec014803d0056 0x1fac274838d01c2 0xc283831503ba 0x1d74312812e8007))) (q (q (w 0xb1416c864f0b0e 0x15dc09b87a309da 0x18c2015c4530542 0x11c0868143030e) (w 0x217c4ea846b0926 0x12615087830eba 0x2b432b81b10501 0x7dc372869105be)) (q (w 0x193c1d583a509e6 0xac02485c50bee 0x133c29282a108a6 0xc540ee80fb0052) (w 0x21d4368402b8fd6 0x16cc1fc85cf016e 0x1ca40b9813505ae 0x12a426c84db0056)))) (q (q (q (w 0x1c1c124873108be 0xdac42787d90a72 0x286c19783830722 0xf6c20c804b089e) (w 0x77401484e90006 0xe3f5831501c2 0xa84154402b8dc6 0x1c5438386090142)) (q (w 0x286c19784490a3e 0x774014803d089e 0xc39d87eb01c2 0x12601587310e52) (w 0x1c1c15080a112d1 0x106438a851f05ba 0xa4398804907fe 0xc39d87eb062a))) (q (q (w 0xeaa024c02b0e52 0x119430f85f90142 0x147c22887070542 0x1064211847b11ee) (w 0x12e446b8a1b1276 0x1cec01587290092 0x774014803d0006 0xe3f5831501c2)) (q (w 0x5a2014c0e50a7d 0x234078402b8126 0x16944f586ba8093 0x1bda025c2150456) (w 0x2482001c03d0006 0xd8c1f1403d8076 0xa6c3ca83728103 0x24e33b8282810b)))))) (q (q (q (q (q (w 0x283a04cc6491179 0xc1446940e18972 0xec320412f8942 0x6b401e413589ae) (w 0x5a62788458826f 0x138a0b9c0030b25 0x22242634175869a 0x6c62028414830f)) (q (w 0x16420eec48509c9 0x7de0ab82630372 0x131a00bc017056d 0x604535426390be) (w 0x3f400142818306 0xaa604881ee853f 0x277a09bc54f026d 0x78a15bc3d902fa))) (q (q (w 0x101c1f2407d80fa 0xae60918ad083c7 0xaf64ff820112c1 0xc8423c42c582ae) (w 0x14ea166c19f09ca 0x5a16cc267115a 0x7740cf8479058e 0x26ca00bc485023e)) (q (w 0x654195420b8416 0x8a4578419588f2 0x61e16e818685bf 0x18da176c4050295) (w 0xc1c47242f18fe2 0x126446443159192 0xd4e44d845b10f2 0xdae1e083c50bad)))) (q (q (q (w 0x21ba1b9c49d0d61 0xe0e0af89b70a3a 0x11e426e8a2d0915 0x1524209814a871b) (w 0x261c23b81a0872f 0xfc15d439d80ca 0x1941958329073a 0x78e05e81e28577)) (q (w 0x5ce13e824f02e5 0xe8e150860d08fd 0x205a1d5ca450335 0xce429643d786f2) (w 0x80e101896087d3 0x1ad21f9c2510b09 0x125a204c43706c6 0x59448c426384c6))) (q (q (w 0x25c1fb438b8716 0x25e27c84f70486 0x10b60c185371141 0x1fd426281c90fe5) (w 0x147408280030fce 0x41426287f28893 0x113e0ef85008897 0x29fa232c1bf11d5)) (q (w 0x2a2223bc3a90ad6 0x140c22d86270936 0xf2243c51d09ea 0x17843ec4497843a) (w 0x12661a3883b0f2a 0x2406a865f102d 0x2af409f877a81ab 0x13260a185788937))))) (q (q (q (q (w 0x1a6226bc26b1605 0x68c55440398072 0x13b60b2855e89b3 0x1c62187c60f061d) (w 0x292c1d344f18e66 0x13de1be85f505de 0x1b6a280c3050ce9 0x298438e450393b2)) (q (w 0x97433c45098d02 0x157e0b084a28a9f 0x15ae39b83370dd1 0x15de09c88370215) (w 0x6de2c1859f036d 0x160e1e380a10751 0xd4a2c2c0f5112d 0xb941a18b1b08e6))) (q (q (w 0xa6614a82990b1e 0x283a172c4db03a9 0x1d1419483538b7a 0x23141848a408b0f) (w 0x8041218587148e 0x5844ff819f0b42 0xcaa2cfc26503ee 0x2522182c32d060a)) (q (w 0x4244f645c5883a 0xef4159889c8bc3 0x179e04380f08bcb 0x244a2f6c83b09c9) (w 0x15242f145f784d6 0x107620e89288bc7 0x6c22a5c54b1261 0x2435341b18a92)))) (q (q (q (w 0xf5e00483d68c03 0xb9a140c2810abd 0x15242fe42e7897e 0x17f6261853e897f) (w 0x5a301c0cf0c8d 0x241c54017837e 0xade13482b68717 0x18fa162c1610589)) (q (w 0x164301454d8a9a 0x12f60b084bc8c07 0x141215bc109056d 0x18c54d4097812e) (w 0xc2618482f48c0f 0x182602f811d0331 0x90c316848706f5 0x99c085437b84ca))) (q (q (w 0x1972243c26904cf 0x1f0a306c53f098a 0x63a114c65d0452 0x1a42307c4950ec2) (w 0xb742ef861d81f2 0x18be136896c8c4b 0x248a28bc4ab0a2d 0x18de2968b01072e)) (q (w 0x18fe29687ed05dd 0x42a323c21d0125 0x2b8c26f464b9312 0x274c25d812f09c6) (w 0x31613580c4825f 0x1bb438d80c7030d 0xa3a1bac3750e16 0x23da25dc53f0d5a))))))) (q (q (q (q (q (q (w 0xb1c1ab4651825e 0x138427284c306a2 0x15362a687368cc7 0x14f2334c971062d) (w 0x1cfa33ac73f15d2 0xa841d246778a22 0xfe446783fc874b 0xbac1fa89848d03)) (q (w 0x1b5c19388730016 0xffc20586d9078e 0x194001852d0296 0xfd635d832f0f82) (w 0xe5c546886b0dcd 0xcac1f7832f00ee 0x1a5407f801d111e 0x34c06187ad0f42))) (q (q (w 0x201234cc6db00ca 0x1a9e032832914c6 0x16f41f5895f01fd 0x1e84373888f00ee) (w 0x1e7c1fa801b141a 0x1a9c36d81850f82 0x1ab603289cd0016 0x34c1f888550f41)) (q (w 0x1944e6800b0d5a 0x3fc1fa8b1e8d5b 0x1dc38783b50db6 0x1e7c5318a0d0f42) (w 0x1940c287c10ade 0x2842ed821087eb 0x1a6422685e50dae 0xc14195810d01d6)))) (q (q (q (w 0x1e1c00e888f07de 0x34c03287a106fa 0x10ea226c00307ea 0x1b6c12a8143163a) (w 0xffc1da86e70342 0x1d143de832f003a 0xba451286170ec6 0x2dc0328003089a)) (q (w 0x30c34a80d30d7e 0xed407f425587ea 0xf1c27b43f580ee 0x26c001844d8db6) (w 0x1943e088730dae 0x179612a87ad0016 0x220413d88fd0da5 0x26442f2841901f6))) (q (q (w 0x55c074842d07ea 0x1e840cf85e710b6 0x2242b780650342 0x9543d687c10016) (w 0x264408386f087eb 0x3a420c83b504f6 0x1942f3885b0bca 0x1eb43e0800b0112)) (q (w 0xaea074c3f504aa 0x1eb42b783f7076a 0x26c36b80e9089a 0x1eb400587c110e6) (w 0x3a6032800304aa 0x1b8444685470dcd 0x1ab43d583490722 0x185c0d183eb0dbe))))) (q (q (q (q (w 0x6c506888f060a 0x2c353832f0f82 0x9560748065139a 0x117413b884f095d) (w 0x7541b88391020e 0x3fc55087ab0682 0x67c3d0815900ee 0x1a9c19682b5003a)) (q (w 0x1eb406880e907e2 0x30e03280d30186 0x1940618a6704a9 0xb5c14e84088187) (w 0x1762074c3290656 0x13820acc5d10196 0x1943d787c514ae 0x127c0c8838c83ab))) (q (q (w 0x68423a84a284ab 0x223c0ea84db04aa 0x756032899108de 0x103212ac2fb005d) (w 0x9de20a83e7066a 0x8cc018817102a9 0xb0c0714155846a 0x10a42fe829a81c7)) (q (w 0xaee04481f0846b 0xbee001803d0dc9 0xd06001803d0db1 0xbc21c6c2dd062d) (w 0x772041c0030106 0x235c36342f1839a 0x4e414743b58972 0x1bdc2a6872087cf)))) (q (q (q (w 0x258c3f0854287d7 0x101c34243f186c6 0xfd6177852d14a6 0x1a94204c0f30d21) (w 0x25dc0a2855a881b 0x12420a2c2170436 0x28fa17fc2f905fe 0x162220cc6e50bb6)) (q (w 0x242c0974427884e 0x11360328aa4825f 0x129a237c14d0c71 0x1dc40fc44a79136) (w 0x12e446188f683f3 0xc415185cc8a87 0xafc1b3836114d2 0x114c21c831b05fe))) (q (q (w 0x1e0c16e838d0cb2 0x11fc30284c710be 0xbfe130857a8063 0x1dea1b0c261132d) (w 0x195c286454781c2 0x1c6c27889aa8a9b 0x97434f455b8e3a 0x110434d456f8e56)) (q (w 0x2a5a220c6c90e2e 0xf22bdc47f0a5a 0x4c38045898d56 0x1402e83b28027) (w 0x173630283e48767 0x13322ecc10710ed 0xd8c16442818502 0x1a2c0da86de8593)))))) (q (q (q (q (q (w 0x2942c280f0899b 0x86010806e8b0b 0xfa2037c54905d9 0x1b9407e8721015a) (w 0x4341068213043a 0x68c3e286f70336 0x1c1a056c4450b5a 0x210c176c35d11e2)) (q (w 0x177c38a82d7102e 0x17e407e87210c4a 0x1cc42d485ab0f06 0xfa602c86f7016e) (w 0x84c10c821f0aa5 0x5240a883e9041a 0x1bdc1af82310e62 0x1e408686d10f8a))) (q (q (w 0x67400a80590016 0x5613c81430336 0x1cfc32183ff0975 0xcfc28b84c70296) (w 0xa3414587370fea 0x1c8435280150386 0x1cc436880fd01ea 0x2ada00ac61d04f2)) (q (w 0x1b4411786910d12 0x54372800304f2 0x1e4056859280f3 0x50c00a80030dca) (w 0x1b44117823104f2 0x17602e800a802b 0xa0203cc0030c8d 0x48c54a40ad82c2)))) (q (q (q (w 0x8c620f89e4845f 0x14b420083350bad 0x1dfc337866d05de 0x88c01e428188fe) (w 0xb5c4574223834e 0x24c2bf80e2851b 0x104c23f84bf072e 0x67c4c689b081c7)) (q (w 0x47c0df82cc866b 0xcdc1cb42cd890a 0xe5e55587d886bf 0x3821f4c0e515e9) (w 0x283c27144bb8522 0x41409d8a148a2f 0x15260ab85e08277 0x13922a9c3ff05dd))) (q (q (w 0x12ec55e447188e2 0x125e00184968977 0x3f42ed457f84fa 0x177e28f873a8baf) (w 0x70c52a8a511025 0x50c16b84a68bc3 0x17f62ed80928bcb 0x2a2a0b3c45302cd)) (q (w 0x18960ef85ad0ada 0x15721f9c40507e5 0x5a200c4010806 0x89c4b082cd0a42) (w 0x1f1a00bc45f056e 0xb36076805f0ee2 0x8fc085851106f5 0x67a201c5770272))))) (q (q (q (q (w 0x16440af8403059a 0xb36132828f03ee 0x42c1b085111401 0xb340e181bd0372) (w 0x56419541b984ca 0x1bcc07681191002 0x8e407e8a0507de 0x18b4132898301ce)) (q (w 0x994067898282b3 0x2c09186b686c3 0x240c0ac845d06c2 0x9944ff898302c2) (w 0xd860e181c10372 0x34c51380a10af5 0x14243fa87070372 0x99410082430382))) (q (q (w 0x6f408583610386 0x64c0c8859f01fa 0x6f40858361115a 0xc0c0cf43618386) (w 0x5c41b80ed0196 0xa3c1ec816102be 0x148c13281b906c2 0x6e60dc85490372)) (q (w 0x99446281d314a1 0xbbc39041d3820a 0x74c1ff8a270fea 0x6e450b8af1038e) (w 0x424082822701fa 0xf645778a16838f 0xdea0e9c2651176 0x148a181c51103ce)))) (q (q (q (w 0xabc462436189f2 0xcb4182835b093a 0x197412080ed0656 0x3e413280f50486) (w 0x154c1b0862c86b7 0x1fd451381c706b6 0xd6e07e81b90e42 0xd8607c833f0d21)) (q (w 0x182c1b0876d0829 0xa7445483a90be2 0x1c843fa8a2706b6 0xd6e07a870701fa) (w 0x417482eb02d5 0x9941ad80d313ba 0x1c843fa8a27038e 0x28438380fd0372))) (q (q (w 0x142429640018e0e 0x289c39080f90002 0x1c1a000c0fd0fea 0x3f4390435b8142) (w 0x42c181852286c3 0x71c10a8a17039a 0x18b41ff843e86f7 0x197427284f9065e)) (q (w 0x73414784bb0282 0x99429183030216 0x16ac3bf81c70372 0x1aec08b837b0422) (w 0x6e407e8a270002 0x6394836106b6 0x1a0215ec2bd0cb9 0x28221bdc0d30726)))))))) (q (q (q (q (q (q (q (w 0x16ac2fc83a9053a 0x2aa432e81d7041e 0x16c0f2800a8727 0x274405b80e90f8e) (w 0xce42ff86f707c6 0x258c21985f3065e 0x1a4438a840706c6 0x1c1c39080f50d4a)) (q (w 0x1cec51380f90002 0x127431340e98606 0x27741bd82010056 0x99418180e91146) (w 0xe4a074c1c70372 0x121414782150272 0x1c1c074810b039a 0x40e381b904ca))) (q (q (w 0x3f438380a1144e 0x105c495841481d3 0xe4e05086fc8607 0xe4c20a83030ed9) (w 0x3d423f85f90efe 0x1fd451380f90e0e 0x14ea1f1c0e901fa 0xdec473849d121e)) (q (w 0x74c1f180d31146 0x71c0dc8265057a 0x428e80e901f2 0x23427c87f88003) (w 0x71e05082c881d3 0x1fd20e9c18504f1 0x1baa15ec00301fa 0x1674302818d0872)))) (q (q (q (w 0xa7423586210c3e 0x1bdc08b8453077a 0x4642c38729072a 0x291c39d84ff0a42) (w 0x192c28f820107fe 0x68c0e681c90216 0x3e426b8731057a 0x413289dd1512)) (q (w 0x244407580ed016e 0xc0e981430fce 0x147c1ec437b853e 0x994000837b142e) (w 0xa7c0e981430fce 0x292410941d38006 0x16bc05b80de86f7 0x1ac0388047087a))) (q (q (w 0x2ac054821f0082 0x1a44352809d013e 0x15cc10680f50e42 0x165c2cd857d0f0e) (w 0x73c0d181890b2a 0xec4020c00303e6 0x42c1ad81d303ae 0x1ae00181cd0392)) (q (w 0x14740f882bb0091 0x2e44284049808e 0x288411d82530176 0x1240c585950f1e) (w 0x75c08781151526 0x1cc407a86a50da2 0x75c001853503e6 0x42c0d1800103a6))))) (q (q (q (q (w 0xc0e681c90fce 0x45c394852100d6 0x75c0e9806b0a6a 0x12615e829f0346) (w 0x1ae14a84c30a2d 0x7f40f682b715ad 0x1ca449c865a80e3 0xea4228829d08f2)) (q (w 0x12a442f85f90926 0x83c27085a90b56 0x289c05081410272 0x2343838215044e) (w 0x147c00081130eea 0x75c0e9818500e2 0x124001828f03fa 0xc07e87f50e62))) (q (q (w 0x1c614f87e68093 0x186424a40498092 0xdec3ce409d88d2 0x1e1c28e8729022e) (w 0x1b4404682330b66 0x75c13281eb03da 0x1f9c00181ff0492 0x74c024829f0e62)) (q (w 0x9b4289853c8093 0x1314261810b0536 0x21941cc409f8006 0x652054c53f09c6) (w 0xaac31784e508be 0x131404f810b0906 0x2ae00182f10152 0x124c05cc4530e75)))) (q (q (q (w 0x2a408584a90c5e 0x2a600181cd0392 0x12a423485d50c1d 0x2a427284e308f6) (w 0x16542cb86a90c36 0x2ac3948117031e 0x1bdc038873103a6 0xc4ac87928153)) (q (w 0xa7404e40bb813e 0x11c194832b05ae 0x12a439481170152 0x139427182f108f6) (w 0x73437b873103a6 0x484005409d8006 0xa7404287031412 0x155c16484770e2a))) (q (q (w 0x26fc38a408588c2 0xe9c4b184eb05ae 0x217c2fc8493092a 0x92411985b50b6e) (w 0x77c0428215051e 0x451380a10da2 0x12a439d85210aae 0x118424289590a3a)) (q (w 0x21600181cd0e62 0x16d4270885f1349 0x924341823308f6 0x114c0ef804b051e) (w 0x12e00181cd099e 0x1c5435281530be5 0xdc40508271074e 0x1c1c513853d06ba)))))) (q (q (q (q (q (w 0x1cec28f850f140e 0xc39087310096 0x2a6132865c8097 0x1ca4549804b0da2) (w 0xd0c1a3829b010a 0x74c0c28105013a 0x1c414f86f70092 0x19dc39d404b8006)) (q (w 0x12a4262864d0216 0x149433a853f0a0e 0x1cc4394800315d2 0x12c574860d0da2) (w 0xc03881850092 0x14fc1a3809e810b 0x1c457480850156 0x12e02586f70006))) (q (q (w 0x14d2042cae90005 0xa3c08581a30082 0x45c2d2821515e2 0x133c0e985210e52) (w 0xa7c0ef80850e62 0x159c020c00300e2 0xfc407a86a4813b 0xc38380a1144e)) (q (w 0xaac09284788157 0x20ec14d89d10906 0x2ac38a841b0b8a 0x13a422f8041013a) (w 0x12c1ff86f7030a 0x842020c071053e 0x16742d6863911de 0x264c1ae83a70bf6)))) (q (q (q (w 0x45c050810b0a22 0x1ca43838a270892 0x1240e9851d0a3e 0xa7c0388003010a) (w 0x10411486d0813b 0x1240c2809d0e76 0x1060388003010a 0x120c155819509c9)) (q (w 0x27620d87951076 0x2055cae70cb9 0x17b206fc0030a3e 0xa3c4c98141071e) (w 0xc0e6842d0a62 0xe6c1c78992821f 0x147408784e31076 0x43e00181cd0a3e))) (q (q (w 0x45c12486830da1 0x5043948a0f142e 0x256427188ff08f6 0x44e00181cd114a) (w 0x1c1c51381c70e29 0x1ae43948521013a 0xa3c32e82150da2 0x1cc408984a9085a)) (q (w 0x1cec00181cd020a 0x12c020810f08be 0x124038829f0dee 0x277a020c18503a6) (w 0x276083804b89d2 0x166c38385eb13a9 0x1a44026818f0a3e 0x504273832f06a2))))) (q (q (q (q (w 0x14fc29d839b051e 0x45c0e6809d0e76 0x27600189590e52 0x1c1c16b88270e29) (w 0x275418b838d016e 0x166c3c785eb046e 0x1a44026818f0b2a 0x43e08b832f06a2)) (q (w 0x1e74089c04d0c39 0x456001811703be 0x43c090c0f90f7d 0xc4408a873b09c6) (w 0x9244ac8729039a 0x1cc404e82650da2 0xc03881d30082 0x43e0898002813b))) (q (q (w 0x4561ae8a270749 0x1c1c05f836513a9 0x166c30d85eb0a3e 0x74c087818f0b2e) (w 0xc08b81cd0082 0x19a424a4125879e 0x1e74088831882a7 0x12140ee832f0226)) (q (w 0x217c24984530e52 0x77c11985b50f06 0x73412482650da2 0xf9c50441118006) (w 0x48433141138006 0x48600181cd0622 0x114c0c787610925 0x4840894189822e)))) (q (q (q (w 0x624394848503ba 0x1cec22f8111021e 0x73404e84a9024a 0x1c4398804103a6) (w 0x1e5404f409d8006 0x20fa088c085141e 0xa3c368821503be 0x2824290810d0002)) (q (w 0xb1c04281890e52 0x54c16e87150222 0x1cc402081d3065e 0x44e038809d0006) (w 0x1ca408b80ef13a9 0x1cec28f87070a3a 0x74c19785bd0226 0xb4c36840ef8082))) (q (q (w 0x1c1c000810d0142 0x624394852108f2 0x14443c3873b08be 0x7240c5810b0b2e) (w 0x3bc29d8ac10346 0x1c5408882c7010a 0x74c197815305ba 0x27400187310082)) (q (w 0x1c5408882cf00e2 0x74c197815305ba 0x1c404e87310082 0x144408a850481df) (w 0x2fc23d82db0216 0x17d430d851f0e0e 0x6240c7873b0b2e 0x74c22d8729022e))))))) (q (q (q (q (q (q (w 0x27439880410092 0x44607780710006 0x1c004808b11b5 0x8ec05b83fd0d02) (w 0x1474368873b03be 0xb7429087150002 0x1e3c354849505ae 0x24040d1818b0b2a)) (q (w 0x74c0c2848309ca 0xc39880410622 0x44e08880ef00e2 0xffc08ac36307c1) (w 0x138c290809f0e0e 0x1674302818b0346 0xb7424a86350c66 0x1e5457380ba813f))) (q (q (w 0x74c274809f0e2a 0xc03887310082 0x3bc0888113013a 0x169a04fc1110dc6) (w 0x14fc1ff83e106c6 0x284438a82dd0e76 0x42c398886112de 0x2ee00180850392)) (q (w 0x141c32e80d70da1 0x2ec39484530a76 0x17fc3988049030a 0x74c0d1818b0b2a) (w 0x724085896f0e76 0x104087809f0952 0x1c4001809d010a 0x77c32e86d08177)))) (q (q (q (w 0x123c29d850709de 0x1cec05d832f0af2 0x42c2ca810112de 0x6140d181c90316) (w 0x12a4398804903a6 0x274042810f013e 0x12600180710082 0x2b9c29d8a430215)) (q (w 0x2ee2748003010a 0x1cec4b782df0215 0x27c25480490176 0x1c404e8085021e) (w 0xaf414f80410006 0x12640484548083 0x132204ec1fd051d 0x27e25084a305ae))) (q (q (w 0xc05dc5210001 0xc1c236877c81af 0x28741cd85470536 0x2bcc04284b90a7e) (w 0x1f9c00180410fea 0x1e0c33940ef853e 0x68c329864f0b3a 0x1bdc0878861065e)) (q (w 0xe6c07784830a2a 0x724085896f0a7e 0x21450e84b90976 0x1f9c001804115e6) (w 0x1b42080c29f0fea 0x141c27781df01ae 0x42c4b7873b143a 0x2bcc04284bb0392))))) (q (q (q (q (w 0x1043f384b90006 0x35e080829f0fea 0x43c06b8451013d 0x218428a832f0dee) (w 0x42c4b780ef0906 0x28740d181c90736 0x2bcc042853f0976 0x1043f384b90006)) (q (w 0x1c5204fc29f0fea 0x17fc05b83ef07ca 0x14ac52f85950f8e 0x68c0e481cd0c72) (w 0x14fc25d8a1d07fe 0x1ca425c8003030a 0xb5c37f8143013e 0xa7c3f387f50efa))) (q (q (w 0x99458b40d78082 0x1040c2800301ae 0x35e14f87e70fea 0x2f411b866707c9) (w 0x1b441ff8aab0e2a 0x734124845d01be 0x187c30286210ada 0x2ba4452847b08ce)) (q (w 0x45c3fa80410972 0x27c39480d708a2 0xa7c3f382710d4a 0x2b7425240ef8006) (w 0x1a4437b89ad009a 0x1f6428783511076 0x119c310859d01de 0x126c452829108f6)))) (q (q (q (w 0x1f9c25c8ae9039a 0x1ca408b87f50082 0x11742288003053e 0xac2077c09f01ae) (w 0x117407784bb12de 0x1f9c25c809f01ae 0xc020829f0fea 0x1fd40e18ac08083)) (q (w 0x27e00180410d76 0x28436882c90e75 0x1c1c0008a27140e 0xe3c38a85210006) (w 0x85425d829b0f2a 0x81455384c30386 0xc262810b0fae 0x27c3fa80410d76))) (q (q (w 0xc07a82ae81af 0xd741ea881681df 0x77c54687ad0c8a 0x1cec3688a2b0142) (w 0x14744518707144e 0x13941a380ef0a42 0x70c25d80d70906 0x42c55387d7042a)) (q (w 0x1aec001809f098a 0x81429e87f50082 0x27c262810b0fae 0x1fd402086bb0006) (w 0x1aec5478a2a81af 0x283442240ef8082 0x1aec00181c30252 0x3b419a41018082)))))) (q (q (q (q (q (w 0x23cc073830f0202 0x6e406f87c70c5a 0x2a9c10280d701de 0x70c25d87d70216) (w 0x131402086bb0006 0x1efa04fc7f5013e 0xaa41de87730642 0x27ec3e38007010e)) (q (w 0x6e43eb830f01da 0x70c272807501be 0x35e00180410d76 0x14f428c80650f7d) (w 0x4f400b807501ae 0x50409c80df09ca 0x12ec04f81071572 0x1aec3fa81c30fae))) (q (q (w 0x5e14f80030082 0x27e21180d90fe9 0x1aec3fa80650d61 0xc04f80fd0082) (w 0x27d204fc0170a6e 0x9bc08587f5145a 0x1aec001801704da 0x27c07e80d78082)) (q (w 0x27e00180f90006 0x128406cc4f50e75 0x1c5401c80bd0d9a 0x5c13286d10492) (w 0x141c3fa84b90006 0x26b427d841c8073 0x1f6401c849906ae 0xe603a87f50972)))) (q (q (q (w 0x24a422e8a6f06ad 0x37e14884b9157a 0x147c38380390d49 0xa44579807501be) (w 0x9c406b87f5157a 0x9b4137809f0216 0xc07e8003002e 0xe600180170516)) (q (w 0x27e001828b002d 0x52403f81fb10a1 0x13cc277801102a2 0x217c404846b0926) (w 0x1f6c2da85b30eba 0x4ac124887508ae 0x114c0ef810d0952 0x28ac08f87290e62))) (q (q (w 0x9943fa813b09c2 0x1aec04f80390006 0xa7c00b80850082 0x217c00a84928023) (w 0xe4001801704ca 0x158c2a6407f88a6 0x13bc0a4838503f6 0x16d4327823309e6)) (q (w 0x5c124852500fe 0xfec38a407f88a6 0x13cc16b83df06ba 0x189431a86530922) (w 0x114c00880b700fe 0x4ac398824903be 0x47c394842d0952 0x1fd409d84e11456))))) (q (q (q (q (w 0x27c01c800304ca 0x5c04280410d76 0x1640ce4011853e 0xfe41a3890705e6) (w 0x2dc05e8715139e 0x1cec272830d085a 0x21409d84e10022 0x10435d809f0fea)) (q (w 0xa7c35282650072 0x1fe001801704e2 0x6dc04a80210ded 0x50c0a881490f8a) (w 0x17ec2ba856d046e 0x764282835d074e 0x1a4405087db03ae 0x92413e80f9144e))) (q (q (w 0xcbc09587e90e62 0x28d4086853309ca 0x21409d84e11456 0x9bc04f826d04ca) (w 0x147c3838039002e 0xa7c3fa80110e76 0x1fc00180410d76 0xc00b82650da2)) (q (w 0x2e4131400380e2 0x50c0b087310a3e 0x18c19682d70e52 0x2032008c0030566) (w 0x18c159800501a6 0x136c33d8736802f 0x226c00b855f0952 0x1c00880350346)))) (q (q (q (w 0xacc031832b065e 0x60417240118006 0x161444d80770946 0xcac30b87c510da) (w 0x1cfa00bc2b300c6 0x12a429485070a82 0x202442f849109de 0xc124837d098e)) (q (w 0x1cec0ef84530b62 0x1ca43988a470a3e 0x18c19682d7016e 0x8600186d10566) (w 0x14fc39083f30e7d 0x39407b80e70dca 0x225c0a18a570b0a 0x8430b80170e2a))) (q (q (w 0xcb416b80b70da2 0x4600882b300c6 0x1b9403286890339 0x5e001824914da) (w 0xc2224021848a 0x84c020c5ad0073 0x43400b824103ae 0x2b4402e81a0802f)) (q (w 0x5e01080cb002e 0x1f02010c06510d9 0x240658247135e 0x18c005405d800e) (w 0x42c0bf8869153e 0x174010897b048a 0x1c1c050801680bb 0x1743e782b90022))))))))) (q (q (q (q (q (q (q (q (w 0x25ec30140118042 0x1cc42f48714802f 0x68c0cd40218006 0x16843048a6c80bb) (w 0x47402e859280e3 0x66202ec0030dca 0x1fe02f817f0f32 0x1c403f805d0215)) (q (w 0x91412480170ee2 0x245c02ec24712f6 0x29c4038c245000e 0xc45518a1880ff) (w 0x13bc0b385270e6e 0x12440eb837d1012 0x131c42f845305ba 0x17f437240318006))) (q (q (w 0x1bdc018873f1222 0x924038800b03ca 0x17439d872900fe 0x1c52018c0030022) (w 0x2443988031102e 0xc600880710016 0xffc29b852f0e7d 0xc6c1508707164a)) (q (w 0x60c085867d008e 0x280c2af82d70952 0x17ac3308031140a 0x1ca437b847f0076) (w 0x79402e845d0022 0x1fc12480710016 0x5e12380170006 0x8e4bd80230489)))) (q (q (q (w 0x118438a83630aad 0x1a243724031802e 0x92400b8a7d11d6 0xc0b0805d848a) (w 0x42c0bf83aa80e3 0x5844bd8247048a 0x8c08584bd00e2 0x58402e816112f6)) (q (w 0x17c3e7405d8006 0x238a02ec05d00e3 0x840c3832f0676 0x1cc4451807f8e2a) (w 0x1fc39840858006 0x21404888170006 0x17f203fc1430dee 0x11c0c9807f0492))) (q (q (w 0x2c02e806500e2 0x154348805900be 0x21ea03fc0030dca 0x29ca042c8170122) (w 0x1194011873f01ee 0xcec19c87370e42 0x1c5401880210cb2 0x5c4ad873b010a)) (q (w 0x1c4398804700fe 0x2c02e80650dee 0x154348805900be 0xce41b040238006) (w 0x1c8400086368063 0x205c07a80fd06ee 0x1a4401180310042 0x15403886f70016))))) (q (q (q (q (w 0x11c032805f00b2 0x1cea010c00300ba 0xc23f402392b6 0x17600181348063) (w 0x4c40ef821702a9 0xc04d844280e3 0xc7c02686ee80ff 0x2563ee873a8123)) (q (w 0x1cea04fc0f9160d 0x144439d40b983ce 0x37e274851881af 0x117a072c7710e75) (w 0x13f439d40e789d2 0x406001828881df 0xdfa087c4e903dd 0xc20a411189d2))) (q (q (w 0x486287873a8227 0xe02092c36d0e75 0xde439d412b89d2 0x4d600184d48263) (w 0xa0a09cc0030875 0x13a422e413b8006 0x52600182ee827b 0xea0a8c0030885)) (q (w 0xc1be403b8006 0x556001845882a7 0x1cea0b3c003098d 0x255439d418191a2) (w 0x1ee001807a8307 0x26e20c4c0030a59 0x13a430a41958006 0x66e27489b68333)))) (q (q (q (w 0x23ca0dbc4e9088d 0xc2a241b989d2 0x7360f4873a838f 0x52a0e7c4e913f5) (w 0x13a44a1414b8006 0x766274896083a7 0x164a0eec0030b15 0xc2cc41e78006)) (q (w 0x7ae00185a283d3 0x16e20f6c003100d 0xc0bb41ef8006 0x6ce00181b282ef) (w 0x22ea0f8c0030b75 0xc2d841f389d2 0x7f62748a1083f7 0x2b9a0ffc0031165))) (q (q (w 0xc2f7421589d2 0x8a60018300843f 0x18aa129c4e905cd 0x13a4588426f8006) (w 0xa0e274841c84e3 0x2d2058c0030161 0xc46e40b58006 0xa1e00182868513)) (q (w 0xf4214fc4e9122d 0xd1439d42a98006 0xade00186c48557 0x222a015c4e90055) (w 0xc01e42bb89d2 0xaf627487f8807b 0x184a163c003089d 0xc14242c98006)))))) (q (q (q (q (q (w 0xb3e1eb873a850b 0x98a169c0030745 0xc0c342638006 0xb1627482c4830f) (w 0x13da16dc4e90715 0xc31b42e78006 0xbce27485c485df 0x18fa180c4e91235)) (q (w 0xc0b443178006 0x25e04b873a82d3 0xfd218cc4e90d01 0x13a4041431b8006) (w 0xc8600183588107 0x1cea062c0c50e75 0xc049433b876a 0xd16001868c8127))) (q (q (w 0x1cea13bc00304ed 0xc1114359884e 0xbfe17f873a8447 0x1622021c0030085) (w 0xc14043618006 0x7e60fc873a8503 0x80a071c00301c5 0xb3439d420389d2)) (q (w 0xe0018302859b 0x2aa181c4e90725 0x52c02140ab89d2 0x2c2439043658e2a) (w 0x1415989ca86db 0x1b7459086d886e3 0x217c398828906ef 0xdc401d81670b7e)))) (q (q (q (w 0x67c2e881430346 0x177c290805f0342 0x29a21bcc9f701a6 0xdee38a86f70ad2) (w 0x4421bec16710be 0x1ac43e83bd0412 0x1334350810b0e5a 0x55c0c8823d06fa)) (q (w 0xa1c01e80930286 0x177c01d85bf073e 0x176c10686e503ae 0x57400380fb044a) (w 0x47400e810d014a 0xdc40a9878706f2 0x10e2035c9f701a6 0x1b6c36a811195be))) (q (q (w 0x6740d182870682 0x6740a1837a833b 0xec2df80b7073e 0x59c42f80310c0a) (w 0x17c1b8806b0bb6 0x1cc44fb80d302ba 0x219c03b82e480d7 0x1ebc501855f1322)) (q (w 0xde400e811d00d6 0x27dc06980051136 0xc3c1de406b80be 0x285c102862d0372) (w 0x70c41a82cd0216 0x7dc08e812313ee 0x1de03580a5003a 0x80c08ec7fb06c9))))) (q (q (q (q (w 0x177c06980b7051e 0x7dc0ae8035047a 0x3e403b8509000e 0x3f44fb80d306e2) (w 0xeb408e419d80d6 0xa2c0c8824101d2 0x2dc03b8509033a 0x27dc069837101f2)) (q (w 0x1de0ae806b01fa 0xd9208ec5090239 0xec32041918a12 0x12a4390876d026a) (w 0x4740c883ff0a7e 0xcd411e81a30a12 0xdc403b81a1033e 0x27dc06980b702ba))) (q (q (w 0x17c03580f901fa 0xebc074815880ef 0xa2c0e182411136 0x3e403b81610f5e) (w 0x1ae4fb805f00d6 0x180c53e813d03f1 0x1f3c4bd81f70216 0x1efc217407782c2)) (q (w 0x1acc50184e5164a 0x1f1429080fd0016 0x70c4c085dd0c06 0x25ec03b89d3015a) (w 0x58407a87cf1222 0xec305407780d6 0x19440c8721043e 0x29545628a2d0cd6)))) (q (q (q (w 0x3e407e81c314da 0x41440a40e980ee 0x576032835682b3 0x1f5c0ac8837044d) (w 0x3a60e1807701d2 0x13943df80df0231 0x28c07e81410f82 0x73c07c88190216)) (q (w 0x99450b844b106e 0x177c29080f51222 0x39206fc1c301d2 0x9943e3815f058a) (w 0x3a606f806b1222 0x4660e683250489 0xc8438d8a870ab5 0x20a20a0c16710be))) (q (q (w 0x64603587c10766 0x20640cc819b0109 0x1fec0a0408580ee 0x37c03b8191010a) (w 0x14842ef80f501d2 0x1ac4f1407781fa 0x1de03b80858196 0x3c2035c06b0015)) (q (w 0x21403580a30042 0x1f4c02c838280d7 0x261a035c08500d6 0x166002805902c6) (w 0x12d2020c0410421 0x4e2042c16708a6 0x93c20382370eb2 0x77c1a240df817a))))))) (q (q (q (q (q (q (w 0x5062fa815281d3 0x54119416392c6 0x16040d982568323 0x1a94372869106d6) (w 0x67601d81490b7e 0x1b420d0c14b0e41 0x1a94372817313ba 0x68c0e48ae102fe)) (q (w 0x23fc20f81050212 0x112a0b9c795098a 0x5cc29f817f0dc6 0xd5449e4173898a) (w 0x1afc16880928373 0x77c13c82328393 0x9c401c856d0392 0x92410a813d134e))) (q (q (w 0x7360b981d304d2 0xe40fd856d0321 0x74c134824903ef 0x8540e4817303be) (w 0x5cc0e982690492 0x5ec23684a28393 0x7240e684c509c2 0x5ce0b981d302fe)) (q (w 0x12a0e4c27503a5 0x1ca20e6c10904d2 0x1c1a101c6d108de 0x1bdc2ef847b017e) (w 0x2fe0e581750372 0x6cc10b846f04bd 0xa1434881ed0356 0x17242ce861b017e)))) (q (q (q (w 0x1ca411a803902a6 0x269c35d86e50e62 0xd6406d816f0a4a 0x5d613a84c50392) (w 0x8d4430832f0341 0x14fc21283ff06b2 0x7240ba8275098a 0x6ce3ae816682eb)) (q (w 0x20ec26f847b08ce 0x1a4454980b10dee 0x25422887290e42 0x2b8416b86bb0dfe) (w 0x12ec55f81cb0376 0xd64082810902ea 0x72429f842507fe 0x25616f84c504ea))) (q (q (w 0x2c60a5836d0d49 0x1954314820b1561 0x85c10d81030ac6 0x10841ff81a08207) (w 0x1404283829b0a72 0x202422880e709de 0x52082c32f02a6 0x8cc47f81050dfe)) (q (w 0x5fc0bd867110ea 0x8ac0ef81d30492 0x1b4401c856d098a 0x1c1a00ac4c5039a) (w 0x1b92082c5df033a 0x5ee16f817580f2 0x2fc0bfc26f0d21 0x54c30d86e50e52))))) (q (q (q (q (w 0x1e5c43089a70d76 0x14fc29d839b0166 0x54262817b0492 0x2ce16f85db05be) (w 0xbdc1ff816f0209 0xb7c0e587210346 0xe6c215830b09c6 0x14fc0b980b30a76)) (q (w 0x13140bd8249012a 0x9240494015802a 0x86c0d38100812b 0x78412088530492) (w 0x2ce0a181d703b6 0x85c10d836710a5 0x1b44059820d09e6 0x29a4235814d0546))) (q (q (w 0x16b42e48453022e 0x54c404861b0072 0x12ea059c16710be 0x1dc00040bf8386) (w 0x83c007820c80ef 0x4061b182a6801f 0xc0a082ca2d0215 0x1c1c0a9831b0bea)) (q (w 0x5ce1b181fe82df 0x5ee0a5856b0291 0x58e05081630e29 0x11520cdc0cf0335) (w 0x1ba4376419d849a 0x1fec0bd83748343 0x1dfc089830282f7 0x2840a841b98bf2)))) (q (q (q (w 0x240c0cb85e68377 0x2c13381978196 0x47e08f81230336 0x67c0d1857f0dc9) (w 0x47e000811f0042 0x34c3e782b51395 0x137409f848a8393 0x4fe4e882b508f2)) (q (w 0x4fa08fc11f0d75 0x2b209fc3ed0246 0x8bc1ce847503aa 0x2b603281610ba2) (w 0x28e403cc24900f1 0x66c0e480f10dca 0x2b4073813f00ca 0x39e32487d2815b))) (q (q (w 0x70c0b0848b1411 0xae415a8123037a 0x67a09fc3ed13a2 0x179c130828b1466) (w 0x4fc00580cb00ca 0x2a056c0ad01ce 0x174409fc197045e 0x34c08e419b82c2)) (q (w 0xaec0bd411d816e 0x1c073819b023a 0x29a0bdc22f0286 0x5ec08e80f10bce) (w 0xa2c07e80f50336 0x47c05681c10386 0x18040b7411d81ce 0x3d407c8a27014e)))))) (q (q (q (q (q (w 0x1ebc09186bd01fa 0x47c056811d033e 0x9240ba411d8042 0x1744276813e82df) (w 0x65c005413f82c2 0x90a073c0e70246 0x176c0a881d701d6 0xc7416e87148247)) (q (w 0x30404187310882 0x17fc07880b701a6 0x26c091408382aa 0x68c09f87070106) (w 0x5bc0ba80e7033e 0x47c08e8021015a 0x2b603586ba8107 0x39e19f81b50269))) (q (q (w 0x4e208ec141074d 0x9ea08fc68715b6 0x16f42ec8539021e 0x293c00c8acb0f42) (w 0x3dc07580a70c92 0xe441a4834b01fa 0x4ac03287ab071e 0xbea075c08b0772)) (q (w 0x6456581a30bae 0x3ac09280fd014e 0x1b9200cc7ab0116 0x6407e85d706c2) (w 0x221a00cc3490696 0x640098749076e 0x26c513811c8033 0xee4383801906ba)))) (q (q (q (w 0x22e2c7812e8033 0x7ac01c80911351 0x152c03889328123 0x436d40eb84a2) (w 0xd44271411d8e46 0x29402980f08247 0xba442e832c80a7 0x4ae4c4810e824b)) (q (w 0x19f44f7897b0215 0x7d42b1412f82c2 0x5440498223034a 0x4fe10e85610502) (w 0x1cdc13e85db026d 0x5462a182068283 0xbba0b2c1650dfd 0x544328416f95ee))) (q (q (w 0x5d6128809282a3 0x44a0bdc7c10d75 0x8740f641978eda 0x67e10e82c88337) (w 0x2852020c3690081 0x99405541c1951a 0x1ae03580828157 0xff2041c39f0371)) (q (w 0xbac068878b0032 0x9e0ac802681a3 0x23220acc1b31499 0x38c0f341b39346) (w 0x45c55740e384ba 0xdbc34783bc8373 0x2dc16341c98146 0x73610e82108397))))) (q (q (q (q (w 0x1aea0abc1570d75 0x114409341d593de 0x76e33e86ba824f 0x1002097c12f0d75) (w 0x10dc15f81010b96 0xc40a481890bf2 0x7863fd81488203 0x1602038c27f00e1)) (q (w 0xf1412a419d833a 0x16fc07541eb8782 0x3ae0aa878f0076 0x35e06b82731439) (w 0x3a091c1c50245 0x41c0e8400f8b1a 0x12ec50e88ed036e 0x42a0dbc4b903a6))) (q (q (w 0x9cc13a858109b2 0x8d20e2c1b70492 0x103c09c41d186b2 0x19b413b41d38662) (w 0x74c110856303db 0xe5c1c889a083eb 0xa0c25d82910536 0x12643ca863a83ff)) (q (w 0x1cfc1288418840b 0x10e021870a8413 0x82e203824f0cc9 0x8b424982fd04c5) (w 0x158c31e86571562 0x54c404824b049a 0x4cc09681588443 0x114c049803d0442)))) (q (q (q (w 0x44c161817682b3 0xd3c19d41778272 0x88e41d832a8443 0x21e2112c3090a7d) (w 0x89e25c877b0596 0x49e0a881270ef5 0x18ea091c1230d75 0x4843ec422d865e)) (q (w 0x126c148883b0852 0x35e06b810b037e 0x81424c88fd0365 0x48617485df0972) (w 0x1bfc58281790975 0x24fc29c4179962e 0x13cc283835d111a 0xffc0a541b389de))) (q (q (w 0x11bc03480b48467 0x10c43954069829a 0x8d608b831f06d2 0x81425c88fd0f21) (w 0x50c0e542058932 0x2460d180908397 0x241444e829510f1 0x1b0c0328124846f)) (q (w 0x1a42092c13d0ace 0x14845138255882e 0xec3058737024a 0x72c253412581f2) (w 0x1cfa0e5c2e90d5e 0x212a12bca27097e 0x1b0c25084af061a 0x95c352425d85d2)))))))) (q (q (q (q (q (q (w 0x97409e82578a42 0xb1a092c0f5024a 0x1c5405e81e30bca 0xc43028a270d4a) (w 0xe001819684bb 0x1dfc001825d0da1 0xe07a80f90062 0x65e39f86110e29)) (q (w 0xa03dc07b0d35 0x8a2001c721024a 0x1ddc0b641258826 0x97e2d087c484bb) (w 0x288c57284d108dd 0x2bac12e825f0d76 0x167422984ef0a0e 0x54c404861b0072))) (q (q (w 0x77c06881550d52 0x1b4439884ad0e6e 0x200c005425d8006 0xfdc3ad80cd01da) (w 0x5a4277835d08a6 0xcbc1ff888d0a0e 0xbcc51381890292 0x1cc436881df04ba)) (q (w 0xc0a9880901f2 0x212c35d425d81a2 0xcbc07482d704bf 0x1a940f480bd03c6) (w 0xc430286d10e2a 0xc398825d017b 0x12ac092425d81ea 0x1a9436887370e7e)))) (q (q (q (w 0x1cc412e803b0cc2 0xe39080f50006 0x143423182191389 0xef41ae816909e6) (w 0xbc149829d0caa 0x1ca40a7882b079a 0x7a420885210e2a 0x1b443528a2703be)) (q (w 0x17ac292848d0dee 0x202401c85ad0062 0x52c1c483ff02a6 0xbe2848189077e) (w 0x1a7c02681af0f95 0x49634b86a30cf2 0xc07c80f5005d 0x1a941af873e805f))) (q (q (w 0x52c0a7cafd0e72 0x3e428480f5005e 0x12b2017c7210006 0x10d438a81b308a6) (w 0x289c37b873703be 0x1cc407a86d10d4a 0xffc0c481531012 0x3e4284802f0296)) (q (w 0x3d40a5814f0006 0x1c8400180f90a12 0xbe2ef8a268007 0x3e4018877f04aa) (w 0xe39087370006 0x27d4082808b02b9 0x70c1368abd0522 0x2c2045c179017e))))) (q (q (q (q (w 0xa2c55e8397065e 0x22c09e80d9143a 0x3d407c8003002a 0x1a940e58196817f) (w 0x41601c856d03be 0x6241ff822d0ff5 0x53e018877f0226 0x4160a78105144d)) (q (w 0x4140aecafb03e1 0x41636880310efe 0x177c513814f062d 0x2fc07a80f9020a) (w 0xc5c0b781a0817f 0x14fc157854682d3 0x22c574846d040a 0x5be00a84b915e6))) (q (q (w 0x3b430b82b50015 0x34414c87a7019a 0x5cc38a40cd85d2 0x14843838a2700f6) (w 0x1b8c230848d0da2 0x5bc06689f10622 0xc07c80f5017e 0x182c0ef855880f7)) (q (w 0xffc28381f10da2 0x2ba42288207143a 0x54579808b0216 0xc05f86e301f2) (w 0x3e4082407b80f6 0x2fc371807b01ea 0x22e0e187c480f7 0x13cc1ae8a7904c5)))) (q (q (q (w 0x2dc2b481531012 0x22c35d814d01d2 0x3442b3816d073e 0x11c205fc1df002a) (w 0x2fc05e40cd8386 0xc07a87310da2 0x1a434840bd80f6 0x1ca401c859d0312)) (q (w 0x289c04586bb0da2 0x5405e85df055a 0x3e4001807b0e62 0x9c265848880d3) (w 0x1960e180650bc2 0x2b9404281a31021 0x8a2045c14d08de 0x1a9401384131632))) (q (q (w 0x167423781a30e7e 0x1b4401d86610072 0x1cc403286bb0e52 0x1ec03480f50006) (w 0x9240c881fa804f 0x7040948ab90fae 0x15b400a81c3142a 0xc36881df0072)) (q (w 0x37434f406580f6 0x1aec07481dd0116 0x167407a873100ca 0x7c40a9861b0072) (w 0x1b440ef80310efe 0x9c03d80f90006 0x23c41ae823680cb 0xc6c19785df0e0e)))))) (q (q (q (q (w 0xffc032802f0312 0xc42fc877f03e2 0x3d407c807b004e 0x1dfc0ae402f8006) (w 0x3d4017803100cb 0x289a013c02701f2 0x7f434d402f895a 0x37408082d50216)) (q (w 0x77438383d30492 0x9435d852101d2 0xcbc4e882f1019a 0xc4401781490312) (w 0x3e400a84610e62 0x3d436881df00f6 0x9600180270dc6 0xbb2034c521144d))) (q (q (w 0xc6c141889d0a42 0x940f883ff00d2 0x1ec01885f90efe 0x9c37180f501f2) (w 0x3d401382570006 0x58435d40038e42 0x9e03186ba804b 0x19a02fc05f0d75)) (q (w 0x6fc35d4063830a 0x1a60c2816a80cf 0x1aea03dc15f0d75 0x15435d408b837a) (w 0x2f60c986ba80ab 0x1aea00fc185003d 0x61432f40bf90da 0x3764e586ba819b)))) (q (q (q (w 0x1aea01ac0350d75 0x174435d40e99406 0x40650686ba81db 0x1aea082c9910d75) (w 0x6145774129950a 0x57e0c28270829b 0x1aea0b0c18502f1 0x614423416b8fa6)) (q (w 0x5be0c282aa82db 0xaa0b9c185126d 0x203435d402b830a 0x6463e286ba82f3) (w 0x3520c9c1850cb9 0x181c35d40d5830a 0x30e06186ba832f 0x1aea0d0c44d0d75))) (q (w 0xecc35d41af83f2 0x6f656586ba8367 0x1aea055c1850155 0x8435d4017802e) (w 0x4600886ba8043 0x62c0c50d75 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102583791803),(1,15033966778),(7,767553654031605494408383135784),(8,113812004225070),(9,114363102060679),(10,16980517037),(11,1035930730042179630),(12,14161666199),(15,38219666114402620986361241494594052143),(16,12550529070),(17,842266599142613106),(18,129205167022126),(19,113809051148334),(20,1139540462862049435),(21,70730241085224981237751855),(23,15033221209),(24,428),(26,792727003308638254),(28,432),(29,413),(30,4362534960),(32,8855473044871289626646),(33,70730425570698803507068954),(36,8539201487027624505849935621881896),(37,1139540460714754163),(41,118207835938951),(42,9731956782),(44,129208052736139),(46,62129386946608),(47,9597673518),(49,7600707155339020124207),(50,15828441435609060474977),(51,132503030800430),(52,1053936882281431087),(53,8523238031402942226478),(55,68725987041360),(56,777461105199535243267045466158),(59,139101174456495),(60,12886450241),(61,102815813951534),(62,34456525915544702910005271),(63,10133897266),(64,12765664863547799822362),(65,129665559276861947726463063),(66,517973337956999210),(67,103366643605651),(69,106114751733806),(71,113809789468807),(72,8486430112746075185194),(73,4362567736),(74,12684107832),(75,68312389427989571186147442),(76,117661636968587),(78,869298094323687600),(79,113262650056719),(84,76473192036149335736828076),(85,626470506292979724547169083439),(86,14429937710),(88,1008926173768196176),(89,34760565381073157317206063),(90,56628003291150),(92,102816485367922),(93,139103724642491),(94,97318255845422),(95,93469830922286),(97,986402130733039662),(98,9334894760748007702574),(99,9298240005718076661856),(102,1053958323831988271),(104,14698537099),(106,8634062628076712517679),(107,626470506329936256491899297906),(108,16443531378),(110,8634058125027579084846),(111,29319808793399880902328349),(112,9335137998013873062076),(113,563003284097572890),(114,842271545871089778),(115,13577312604388260847633),(116,71032730812578761746235438),(117,4612203990663014342702),(118,1058448727910498350),(119,134705409581170),(128,96767157788718),(129,61484056214734356912435675570672967724),(130,114363102445614),(135,98968060182643),(136,57493532858407334707833202927762669594),(137,193520556802136),(138,12765664863547799822410),(140,6936818041062712983666),(141,37480722275694266527842348),(142,8265105218154795892800),(143,106394770294026689950908432),(144,76473450479741194271842418),(145,1085497266796634158),(146,747788327763976664990756495388),(147,7261729108613627997587347983884358),(148,846779545893888046),(149,1139531664017473651),(151,1058448727105191982),(152,120410684416114),(154,1657386792527724592),(155,62126769504303),(156,193520556802128),(157,175926223011896),(158,15436898419),(159,3579078221300815486998),(160,16106659887),(162,117276946628805965713367078),(164,6510313560),(165,6510313552),(166,1080963428250681391),(167,76170997614356407949992024),(168,9335137998015014060238),(169,420),(170,416),(171,102815948431406),(172,7342539320412397334311969000742968),(174,12987642848257789526113),(175,76473450479738993033240623),(176,9335137998015013797935),(177,119854485667927),(178,9335137998015013806219),(179,424),(180,76170591740950240310722657),(181,102814404665390),(182,8633918497493259206703),(183,70729060223369592003510319),(185,7084346955458032042031),(186,68723839295544),(187,7708187196958503680857185689763924),(188,70730204160225928132247598),(189,113809789468718),(191,79169199734831),(192,1139540462795399282),(193,986399381619105906),(195,486447589735653418),(196,6510280784),(200,113811266027566),(201,8633923006042299793455),(202,35737349439510),(203,932341891231440942),(204,7121285479051029528691),(205,175926222905361),(206,4126073443763190756662075307288484783644344360),(207,175926223003677),(208,8634112174271025725486),(215,71031291678273249297186862),(216,1585335794821455960),(217,1035941726299185198),(219,5132046387855723333467168006447219),(220,8855473062463005909031),(221,5838929970),(222,932341891030114350),(226,53174251877784490639485741881497641025),(227,517972787932479526),(228,65289927318521654291882118),(230,170428664692758),(231,6936818046560271220851),(232,9335137978771009937522),(233,1585335794821357645),(234,842268248410013742),(236,76473413581726354863652979),(237,1058448728111824942),(240,9298167939323382210648),(241,12765583798203610259485),(243,4362567728),(244,53332421509149),(245,454634856444941952928018416457835736555590),(246,15054128499941815476300),(247,56628070440974),(248,1585380328196546652),(249,846779546363838579),(250,871547570167794841098861772840),(251,8633913959252706680882),(255,76473450479735144071774323),(257,11142869350696626815023),(258,1139543212648259791),(260,11807051219839836758075),(261,29319808766378283138105373),(266,1139543209829310579),(271,12987642854858214735969),(272,9335137998014946549874),(273,1085484072321990798),(274,76473192157763569783898250),(275,9335137998015282413767),(279,127005338452103),(280,1139531115805499549),(281,14831853648),(282,7140032174809223148611317249990695),(284,129207784136843),(297,8670987648570161209459),(301,1842040971433844776),(303,114363102478382),(311,35737886384145),(322,1441231049958326319),(324,21475369008),(326,12766061198457352970266),(335,103915862507635),(338,32039633624114613744893962),(340,50583642456090),(342,70730646913613845308473515),(344,132504104632497),(347,517964540790104090),(350,134702188085363),(355,63225878364186),(356,1441187618846343197),(359,8634062628074497925234),(361,463919145969901590),(364,1139540460647653546),(365,1058448727105167475),(368,198465338834984),(369,123699420602415),(371,8080367511959618904086),(383,869297544567668850),(384,842266599142604915),(386,113813212414094),(393,1504246261309063238),(394,579425459774628592790428836040),(396,8080637785666051260531),(399,1035907082286850064),(402,842269349062525062),(403,118211392782471),(409,96768432914478),(425,9335106458522226229425),(429,1753111),(438,123159932805149),(441,4888642614005963576724028493488272),(443,7342801794834034060705374474338346),(451,13892706350),(468,1540279456911376406),(494,9335137998015282348220),(496,1558296054712647754),(498,1558296054712582170),(500,139104059891867),(501,131956429406296),(516,1286160),(517,864759854173741120),(518,229392),(524,175934746140732),(540,12765628834750780792858),(549,1139543212312363181),(554,7504798597241389314228625806295080),(579,139100906021032),(587,12885434416),(598,1761382),(600,563012080190840879),(601,12766142253354638237722),(603,1085494517279621265),(605,1139543212648005808),(632,8634112177563386011744),(641,8265006121920630620221),(644,1080987069696835665),(653,1843228),(677,1441220604597854264),(679,5756032738067560767504),(680,29319845686888028321480733),(682,8486466158039661658246),(685,7342856270845887814182767992504394),(688,6510092336),(689,224853617901608),(690,113809252540554),(691,15436791923),(694,3547451),(695,9298194926832661831741),(696,3186959),(697,3514641),(705,188022998622278),(718,3547439),(726,3547447),(734,130307833077937),(736,436884901942657053),(737,62126769537071),(740,3547457),(742,1932094823784333338),(743,120960977551547),(745,68725987041368),(747,1843257),(749,1572921),(751,1761394),(753,1585335794821431325),(755,846779544618819726),(757,3514703),(763,1139531114798792861),(764,3514711),(770,3514715),(781,3449191),(785,933974),(787,1139544861982597307),(792,93469629595694),(796,1360143715536330794),(822,224306882355276),(852,3416427),(869,117658080100491),(871,986406529451376782),(881,1892466),(887,1035941169227751463),(888,13356040359),(889,995415378242396298),(893,1612345298024710191),(895,1139543212648317098),(903,120960977617083),(928,8855446057364291846193),(931,3383655),(942,3481959),(946,132505044328583),(949,1441214007528063023),(957,1139543212648366288),(958,1139543212648317130),(959,3514721),(973,3481903),(979,76170591763467142023053466),(980,968387732895359118),(995,1139516821147631770),(996,120409073827982),(999,12550627462),(1004,1139544862318485724),(1017,1085497268004847784),(1021,1135030266030686301),(1025,1040445877024571527),(1028,3449203),(1031,70730204196259672953536647),(1038,7895976663756162818182),(1039,1035947767102824487),(1041,968387732895285383),(1045,14429642890),(1047,131949046661206),(1053,132505379938511),(1062,986406529451647123),(1068,120410617782426),(1100,563003285842837578),(1103,1441220604597829661),(1118,113809789468811),(1144,188022998622290),(1150,132506990485703),(1153,103366643761299),(1155,130305953980587),(1157,1085496717980950733),(1160,1139516821147566234),(1162,132506990739537),(1189,1666400589322141749),(1191,9335115471769533120691),(1198,114363102445713),(1212,120410617757883),(1213,102816485294234),(1215,1139531114798727325),(1223,120411087610010),(1228,8670987648019868237962),(1229,932356183674732686),(1239,98416425255046),(1250,1396179110363332646),(1251,1035951066040360999),(1252,76171182131347188388020378),(1254,120410684416142),(1259,9298140903428007329856),(1262,120409141239978),(1267,8486466157489234174016),(1274,1139543212648366256),(1278,806229005225246854),(1287,1139540462124204220),(1294,1139544862318485692),(1299,15034138713),(1303,118207835955342),(1304,8634058125027780444298),(1309,9298167934925336166493),(1315,128657693171867),(1319,1058466322848104590),(1324,4746653365566915461945481910894726),(1344,1139513522210095258),(1348,1139516821147631786),(1353,15435423783),(1367,8855473062466562695215),(1374,1139543212648169648),(1375,129206173704365),(1380,32039633624114613744893979),(1382,96768164479022),(1383,13208332681419566997551),(1388,79169199677487),(1391,8043645193034236928064),(1394,13208386729564038815791),(1397,9335151511563211907253),(1412,119853277749277),(1415,1139531116342124698),(1417,72846414743955678869184710),(1425,8670956116774760267930),(1426,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545478 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1aea054c1850151 0x46435d41bf864a 0x16602c86ba8233 0x1aea0e0c22f0d75) (w 0x1dc35d406b80d6 0x70e0c2874080ef 0x6da0e2c1850389 0x35c35d4185830a)) (q (w 0xe07e800281af 0xf408681a31599 0x6de01c85ad138a 0x39a0e5c387043a) (w 0x15c4251804f0952 0x514006802d0286 0x45c0f786390426 0xc440e581ad0ed6))) (q (q (w 0xec32085bf03be 0x1ca401c85ad0b3a 0x1b4437287210e6e 0x1a42006c13d0006) (w 0xf40db81b500aa 0x93423e811a805b 0x1c40f3805d026a 0xfac0a58389005a)) (q (w 0xcdc394848d0282 0x190439b87210dee 0x1b9401c856d0076 0x1494001800d0da2) (w 0x1a541ff8028801b 0x16dc30281e307ca 0x77c0bd80b70476 0x1afc36d882b0db2)))) (q (q (q (w 0xa610284b90006 0x5ec10583e90d49 0x1b44390882b0e2a 0x16425c82050052) (w 0x1bfc0a1877d05ae 0x3409e815f0ace 0x7fc05e80f08053 0x1b4441582c7016e)) (q (w 0x50c2b3802902a2 0x340af86ff00b2 0xc372400d827a 0xb240da840c8053) (w 0x87401d85bf007a 0xb639b80290da2 0x412027c1410dc9 0x68c0c84055844e))) (q (q (w 0x37c1b685510286 0x15438a86a5065e 0x1b94368812101ae 0xc4a02ac7210006) (w 0xce40c4814b03d6 0xf6c0c081230d22 0x17601885eb0542 0x36419782330fb1)) (q (w 0x186c02e8151024e 0xa8425c848d02a6 0x1c8439480550dee 0x5400685df0e0e) (w 0x2b3c3764055805a 0x79c12483dc80bb 0x27d43bd81a3068e 0x54c30d846708f6))))) (q (q (q (q (w 0x2b3c31140bd8e52 0x2f437b81530c36 0x3401487291526 0xb402a816108a2) (w 0x15c113832a801b 0x5d439f4055869a 0x34368821d0dca 0x146a006c0030dca)) (q (w 0x2f601d85bf0592 0x1b94368800d043a 0x175c2a5400d8006 0x92c096800e81af) (w 0x24c01e89c5049a 0x3e0ef80390b5a 0x86c10b80710339 0x15b440480eb001e))) (q (q (w 0xec01c81530b7e 0x34246846103be 0x122038c0290da2 0x54c10d8217049a) (w 0x1cdc09b84b10b86 0x123436881df0052 0x126038800d08c2 0x115206fc2e90631)) (q (w 0x170410d8217034a 0x14940e286a50592 0xec2df8461091a 0x8240ef81531012) (w 0x1b4401d85bf0e42 0x1240388003001a 0x3ec14240e78052 0x1cfc0e286a5049e)))) (q (q (q (w 0x1b4401d85bf01ae 0x1c4001800d01ce 0x2572024c0290092 0x1243714071869a) (w 0x874007400d801a 0x77c00681f6801f 0x3e230800e8093 0x35e352824f0831)) (q (w 0x1b4400185db0179 0x40c0ac40bd8052 0x934398872908a6 0xa429284cf0092) (w 0x20240aa86a90c36 0xb400686d102a6 0x3e3688029001e 0x41411185bd0301))) (q (q (w 0x2fc31881a10de2 0x341c382ad0666 0xb42ef86e3002a 0x1bdc150858281cf) (w 0xc42fc87210e52 0x39c2ef87070dc6 0x67c352400f801e 0x3e05e800e81cf)) (q (w 0x80c06b81ab0811 0x1cc436880290006 0xec2df800f0e42 0x35e00680390b3a) (w 0xa410e826f0819 0x74206dc0db001e 0x1a4412481a3096e 0x3ae1378093007a)))))) (q (q (q (q (q (w 0x1a9412780490dc5 0xa436880d701b6 0xa4171820281af 0x3c39880390b3a) (w 0x146a006c00d01ae 0x35c0148049049e 0x87407540498da2 0x16fc006804901ce)) (q (w 0x3c01486d10076 0xb84240400d805a 0x9640d3807c801f 0x4ec01e820d0422) (w 0xe42d6803b0b7e 0x36006873e805b 0x3412884190e41 0x1b4401d85bf0006))) (q (q (w 0x5e2001c0bd0052 0x2b7c15b400d94b2 0x1260e981ec8053 0x253a03ec22b0005) (w 0x17dc20f8b0f120e 0xc064826b0462 0x1c640638084817b 0x79400140858e36)) (q (w 0x2e605c8002818f 0xa012c0250005 0x34c00140c981ca 0x33e067800281a7) (w 0xa06bc23f0005 0x32c00140c18182 0x36e12080028197 0xa072c2450005)))) (q (q (q (w 0x9ac00140e78486 0x40e123800281d7 0xa082c1570005 0x994001407b80f6) (w 0x4860ad80028237 0xa091c2690005 0x1f3c0014127847a 0x3360668002825b)) (q (w 0xa09ac1830005 0x8c00141418f92 0x51648180028047 0xa0abc9c90005) (w 0x244400141598332 0x57e4ee800282b7 0xa0b0c1cf0005 0x3b400140e981d2))) (q (q (w 0x5d60ea800281db 0xa0c0c97f0005 0x2a0400141838c4e 0x4a609480028313) (w 0xa0c8ca890005 0x5b4001416b82d6 0x5be0b7800282db 0xa0ccc1f30005)) (q (w 0x173c001419d8e1e 0x6b616c8002833f 0xa0c9c1930005 0x35400141b583b6) (w 0x21e043800281ab 0xa0dbc2db0005 0x25e400141c5964a 0x73e24380028397))))) (q (q (q (q (w 0xa0e8c5e70005 0x25c00141d38602 0x75617f8002812f 0xa0edc7c70005) (w 0x6cc00141af835e 0x600080028367 0xa055c0ab0005 0x25ec0014017802e)) (q (w 0x86010800283bb 0xa008c0110005 0x2a400140c5818a 0x6fe0df80028153) (w 0xa08cc1190005 0x1ac00140ad815a 0x1de03b800280d7 0xa05dc0bb0005))) (q (q (w 0x2134001411d823a 0x4be097800283bf 0xb2001c1650005 0x2fc085402d80fa) (w 0x4c404b407d82ea 0x22c0cb81bf0192 0x1ec08281d50216 0x6f400e81788117)) (q (w 0x9c03e401d804e 0x8e01181dd0016 0x4a2013c23901d1 0x87a05fc10b0246) (w 0x2b42b340e981f2 0x6bc02f812e8247 0x68c24b412980b2 0x30c04b80c90202)))) (q (q (q (w 0x8c0bd808b0032 0x34c094845b01a2 0x2b451340238246 0x5ac02f800a8117) (w 0x22c173809b0282 0x1c1c01180d3059e 0x48c0698129015a 0x9400840238e42)) (q (w 0x2afc37985408023 0x2e4077810b0982 0x1ca2045c1cf01b6 0x59c1d0875d08d6) (w 0x1c5439f85d30552 0x43404587fb0e42 0x2c02f80ed036a 0xd4008802708a2))) (q (q (w 0x4a405b80c10196 0x2b4383802500b2 0x892008c0230246 0x28c4056825f062a) (w 0x745188353070e 0x760568387001a 0x1c5439f828d04bd 0x2c4018832f0c0a)) (q (w 0x49c00e80c1016e 0xe1c006801b02f6 0x6cc0d080dd015a 0x3639080230022) (w 0x75c4f3809501cd 0x176c04d807f0752 0x1c1c02f80f1144e 0x7605680310bf2))))))) (q (q (q (q (q (q (w 0x12a439b806709c5 0x1bdc1978187066e 0x2fc05887310e2a 0x3240df80c50312) (w 0x340118123003a 0x1ec0a180770022 0x101c21c4017802e 0x1c5439886f70d4a)) (q (w 0x181400b80b70182 0x4400680230062 0x92420c40118e42 0x16fc091801d0232) (w 0x4401d860b01d2 0x522006c023001a 0x3406087fb144e 0x1c8405680230022))) (q (q (w 0x460ee807c801b 0x43a00bc3770dbd 0x1b9200ec29f013a 0x75c07382490276) (w 0x16b42ed835b041e 0x3f405680390b92 0xa243724023801a 0x8440868acd0346)) (q (w 0x16b42e487070142 0x2c02f85db0072 0x33c056800d01fa 0x42006c0230196) (w 0x6b408540118042 0x1fec04040218972 0x1ac37140238e2a 0x440068105004b)))) (q (q (q (w 0x4140e0800a8023 0x9406580cf001a 0x1a92006c00d0022 0x271a008c14b1612) (w 0x762012c81f046a 0x1a2013c04b02fa 0xac408784bb0012 0x56c0ed811b042a)) (q (w 0x4cc0a3800e806b 0x2baa007c1ef016a 0x16608480a90402 0x17e0b3879b0315) (w 0x23f41958067808e 0xe6c0d1829b1076 0x12ec1f783070de6 0x50c093853f0a76))) (q (q (w 0x1bfc25c80030efa 0x642001c13d001a 0x63c0d18143003a 0x50c0a2406b831a) (w 0x46c08b80b500d6 0x20244a5800e80ef 0x45c0e382c102a6 0x133c0b3875d15ca)) (q (w 0x16f4194809e801f 0x4ac00e81ad148e 0x2ac04680d7021e 0x2f40c0407b808e) (w 0x7d412d813a80fb 0x12602481a5034e 0x1c8438a81b10e7d 0xae090802a80ff))))) (q (q (q (q (w 0x1b2a045c0eb0309 0x18c4fe405180a2 0x50c033408d801a 0x924033c0e503a2) (w 0x43c0848068812b 0x1c04bc16d03a6 0x18c517800a813b 0x79a054c1b7001a)) (q (w 0xa436c4095812a 0x13c00640298db6 0xdc3678318809f 0x2b60e9800b007e) (w 0x73205cc13f0e19 0x45c0e640bd8dde 0xe42d680bd0172 0x2f60db800a8173))) (q (q (w 0x1cfc352889f0dc9 0x1dfc2ed821f01e6 0x2fe01c85c90062 0x5c078809b0171) (w 0x74c0058143006e 0x55435480bd001a 0x5e3908521015a 0x5c0e9881d0015)) (q (w 0xa5c1ca81c8802f 0x2fc0e2890b085e 0x9240a24037957a 0x1b94225809300d2) (w 0x176c01b80d5017e 0x1d40398521027a 0xde004806301e6 0x1b6c39185030125)))) (q (q (q (w 0x1c6c059870a8137 0x1c6404d8abd01aa 0x148401b86ed0db6 0x18c079807500e6) (w 0x176c00480a301e2 0x1c1c05082e6806f 0x13c01b8073944e 0x1c1c0b1800d002e)) (q (w 0x5c0278037144e 0xd740ce4017801a 0x1c8201bc3ff11e2 0x2d436e4017802e) (w 0x63c290831f0356 0x11c01c805f0b3a 0x34052805301e2 0x1cc00381d30286))) (q (q (w 0x6ac18f4073802e 0x1484372805f031e 0x29402980f1008e 0x167400381d30286) (w 0x245405840758072 0x54425c808b08da 0x58a045c04f001a 0x1d404dc707144e)) (q (w 0x1c8400b800d00e6 0x1ce03c8086802f 0xf141e0833d1591 0x1bc1b182b71132) (w 0x1b9c4eb867f0816 0x1a42037c6db0db2 0x25407881ab00ae 0x3405e86e500e6)))))) (q (q (q (q (q (w 0x3ac0704073802e 0x47c0cd806e80eb 0xe43bf85c900ea 0x1c419780ff0062) (w 0x293c00d80130e0e 0x1d94030808f064e 0xc44006848d00e6 0x3c2037c04f002e)) (q (w 0x1c602b80710776 0x1b92039c03f0f51 0x1c403ac5db02fe 0x1c600b804f001a) (w 0x3406889af02d9 0x24044816c80f3 0x1bc038800d014e 0x1b9456c809480e3))) (q (q (w 0x22f400580f100ae 0x5e00b800d00e2 0x1bc00b80050139 0x2fc3904017801a) (w 0x5c06985210006 0x22c3904057809e 0x2dc011801701a6 0x1c1c01886050182)) (q (w 0x8e00b80d300ae 0x1c2c38b80e30d35 0xc037c7fb056e 0x15c38380290046) (w 0x34c06080b7009e 0x148404d4023802e 0x1b7a02bc01701a6 0x1b6c36a86d90222)))) (q (q (q (w 0x75c549820c80e3 0x176c04982490326 0x1c400a80390b5a 0x34c06080310c0a) (w 0x2fc0214071816e 0x34c06080710ff6 0x340118057016e 0x5a011c017009e)) (q (w 0x4e43904057825a 0xcbc3bf80030ff6 0xcb4195803105ea 0x18429082b3060a) (w 0x34c06080cf00ae 0x15e0278023002e 0x283c1a682490509 0x3400184b91006))) (q (q (w 0xcb2001c0610eca 0x200c15a834305ea 0x172406780030ace 0x1bc03080d30072) (w 0x13c3838029025a 0x5c06980c1016e 0x2a2001c0570046 0x289c1f5401781f2)) (q (w 0xa600180170047 0xa2c42c83730395 0x18c0738103139a 0x26c01480f9011a) (w 0x5c00680bd036e 0x43c0ed40178006 0x3e4001402980b2 0x50c0ae808480af))))) (q (q (q (q (w 0xc43bf815901ea 0x15c00680030052 0x242014c521002e 0x56c00e814301f2) (w 0x1c8200ec00d0156 0xc43bf80f502ba 0xa400e80f90006 0x7600180170a42)) (q (w 0x28c07880f900c5 0xc006801d0012 0x564015800a8013 0x24001809b001a) (w 0x35404d401d802e 0x3400b8009003a 0xa3c0a6810e8013 0x5e08d81db02c2))) (q (q (w 0x17c01880650385 0x50c07a8053002e 0x294078804703a6 0xc004800d000e) (w 0x76c15e8182802f 0xdcc3d3401d8972 0x271c0c740299216 0xe43bf859d02ba)) (q (w 0x148400b801d0062 0x25c0788143008e 0x29402980f503a6 0x1c0028003001a) (w 0x27c02f40178012 0xc6424f80290346 0x8c0a180010136 0x8e026818e803b)))) (q (q (q (w 0x1c07a801d03a5 0x3400480f9002e 0x1400380970006 0x1c52002c00d0012) (w 0x134035400983d2 0x243768687138e 0x3040a88509024a 0xe42ce813d0196)) (q (w 0x1429080d3001a 0x8a004c00301f2 0x7c43768687138e 0x243fd89990286) (w 0x1dfc09e80c1019e 0x3401c859d0062 0x3e4002852101a6 0x9c0cc40098006))) (q (q (w 0x1bba00bc11b00b2 0x1ac095881f0966 0x2dc00b807b0156 0xe42ce80310c0a) (w 0x1fec0f88042802f 0x3e40048731002e 0x3429080310efe 0x32c06080b70006)) (q (w 0x34c04d800501a6 0x1dc5574005800a 0xd401c805f0b3a 0x56c0ed8143018e) (w 0x3c402380f90176 0x5e17481de8013 0x50c02f80b5155d 0x142c2b1401d82ae)))))))) (q (q (q (q (q (q (w 0x5c40d4866d02ee 0x2d40f7833d0796 0x44256873f0d22 0x1dfc3fd848d029e) (w 0x1c8401d86610062 0x4f400b801d099e 0x3e402380090a42 0x2f407a80a301e2)) (q (w 0x141938003001a 0x16c01f899a8013 0x460ad800b117a 0x11c01a81b9031d) (w 0x440e88067018e 0x56c0ed814301f2 0xe42ce80050236 0xef2008c003001a))) (q (q (w 0x21642178323131e 0x3c406681c503be 0x34403c80f50016 0x1ca00bc327001a) (w 0x2c0e988bd00b6 0x2b9200ec005064e 0x70c557814b09a6 0x1dfc39b8025031a)) (q (w 0x186c01c859d0062 0x1bea011c7fb02a6 0x12b45898453053a 0x54c30d814b065e) (w 0x13c400740258e62 0x8c01287230e32 0x28c3fd80f1008e 0x5c07c801d01ea)))) (q (q (q (w 0x2439885210022 0x14001800d064e 0x64424e804a8013 0x173438a40118236) (w 0x43c00887fb0062 0xcac16b801f020e 0x29415980f91046 0x3409680610a42)) (q (w 0x30405b80050006 0x4600480d30196 0x440968061101d 0x1400480cf01a6) (w 0x2c8c239813c8013 0xba43d3829504a6 0x20c01840118002 0x118401780178ff6))) (q (q (w 0x3d400280110e0e 0x7600180090002 0x11417c804700d9 0xb5c15280af0aaa) (w 0xf0c1f080330422 0xd8c04080a10792 0xf1c34e89c70e16 0x15cc30285ad0d22)) (q (w 0xc440188039002e 0x743fd848d0e0e 0x24000800d0022 0xc07a800501f2) (w 0x181408a870a8023 0xcbc16b80310296 0x6c00987fb065a 0x1c030808f01be))))) (q (q (q (q (w 0x400280f50022 0x1e00180090e0e 0x2a008c3c70291 0x2e00280090132) (w 0x118401781490e41 0x4600887068027 0x1c64278800f0ab5 0xb5c0098011023a)) (q (w 0x3c40e58a3b008e 0x9f403c80f5019a 0x1cc40aa86a90002 0x140048007001a) (w 0x26a005c0030016 0x26404e800b0012 0x24002800d000e 0x1a6c1e385e2800b))) (q (q (w 0xadc305870b0e2e 0x34c06087fb0076 0x43838005016e 0x32001c0030012) (w 0x1600180fb00ea 0x9bc049854f0d25 0x1407e8002800f 0x1caa002c5df0007)) (q (w 0x69401640098092 0xc371400b807a 0x1c8c10e800a801f 0x46001800d138e) (w 0xb4c2df860b0011 0xf1c050803b0ac2 0x1743944009801a 0x171c3a3877f0226)))) (q (q (q (w 0x9241ff813b0b7e 0x114406c8a1d0fb2 0x1b94001800d02a2 0xdc0894013944e) (w 0x182c51387070e42 0x1401885f90076 0xec305807e802f 0x1c1c2ed80130037)) (q (w 0x13c002800f144e 0x1440344013802e 0x24c124815f01fe 0x34c006807d002a) (w 0x13c2ed80050026 0x2437b40178dca 0x1b9400780170022 0x6ea004c0050e0e))) (q (q (w 0x24c124819303ae 0x6c008c00d002a 0x1c1c51380130012 0x1b9402785db000a) (w 0x4dc05080408013 0x5ca00bc00d0027 0x5401087f301f6 0xc00684b90442)) (q (w 0x3dc08b856e802b 0xe404985ad0422 0x5c00a800d0142 0xc37180050e0e) (w 0x562ed80090dca 0x1c1a003c0fb000d 0x1b9400280118022 0x5602785db002a)))))) (q (q (q (w 0x1b9400a80f7000d 0x1e00485db001a 0x2a4c34881ab0329 0x177c02a87070142) (w 0x1b94001800f001a 0x4c4174007800e 0x176c0068007026e 0x1e3728003001e)) (q (w 0x176c02785df0021 0x1e00386e50006 0xba452781350ac9 0x1cfa004c00301a6) (w 0xc0068a930016 0x3c00386e50bb6 0x2604c8008800f 0x407a80f902d1))) (q (q (w 0x34c004800b800e 0x4513872103c2 0x2600380f5000a 0x64175808f02dd) (w 0x6740cf80d30016 0x1c840a483ff0ff6 0x240028001144e 0x1c00180f5001a)) (w 0x701fa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h55 h59 h60 h61 h76 h79 h80 h91 h95 h97 h111 h123 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3938 u60 60) u76 76) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u27 := (R (R (R Z4048 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2545478 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1323 82),Z2330,Z3737⟩,⟨(R u1 Z423 1),(R (R Z1627 u16 16) u31 31),(R (R Z2673 u50 50) u60 60),Z3906⟩,⟨(R u18 Z890 18),(R u34 Z1918 34),(R u123 Z2952 123),Z4119⟩,⟨(R u82 Z1115 82),(R Z2116 u97 97),Z3458,(R u82 Z1115 82)⟩⟩,⟨⟨(R u12 Z146 12),(R u12 Z1406 12),Z2367,Z3792⟩,⟨(R u27 (R u12 Z522 12) 27),Z1763,(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨Z953,Z1991,(R u127 (R u123 Z3061 123) 127),(R (R Z4139 u60 60) u124 124)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2172,Z3559,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z249,(R (R Z1495 u95 95) u125 125),(R Z2458 u16 16),Z3826⟩,⟨(R u79 Z647 79),(R u34 Z1802 34),Z2788,Z4053⟩,⟨(R u82 Z1011 82),Z2039,(R Z3228 u125 125),(R u82 Z1011 82)⟩,⟨Z1216,Z2224,Z3615,Z1216⟩⟩,⟨⟨(R u79 Z344 79),Z1527,Z2594,Z3873⟩,⟨(R Z694 u16 16),(R Z1877 u33 33),(R (R Z2907 u119 119) u128 128),Z4075⟩,⟨Z1064,Z2070,Z3327,Z1064⟩,⟨(R u27 Z1251 27),(R Z2297 u61 61),Z3670,(R u27 Z1251 27)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1337,Z2338,Z3756⟩,⟨(R u65 Z446 65),(R Z1632 u16 16),(R (R Z2697 u114 114) u124 124),Z3912⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z2971,Z4123⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3493,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z194,(R (R (R Z1445 u76 76) u91 91) u124 124),Z2375,Z3800⟩,⟨(R u12 Z568 12),Z1777,Z2753,Z4018⟩,⟨(R (R Z967 u81 81) u91 91),(R (R Z2008 u111 111) u119 119),Z3195,(R (R Z4156 u60 60) u124 124)⟩,⟨Z1188,(R Z2195 u59 59),Z3577,Z1188⟩⟩,⟨⟨Z304,Z1500,(R u80 Z2474 80),Z3833⟩,⟨Z654,(R u98 Z1827 98),(R Z2802 u114 114),Z4059⟩,⟨Z1032,Z2045,(R u63 Z3267 63),Z1032⟩,⟨Z1223,(R u12 Z2232 12),Z3619,Z1223⟩⟩,⟨⟨Z363,Z1535,(R (R Z2619 u55 55) u59 59),Z3879⟩,⟨(R u80 Z713 80),Z1892,Z2912,Z4103⟩,⟨(R Z1071 u81 81),(R Z2086 u33 33),Z3335,(R Z1071 u81 81)⟩,⟨Z1280,(R Z2302 u61 61),Z3684,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2344,Z3763⟩,⟨(R u65 Z452 65),(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),(R (R Z3916 u60 60) u124 124)⟩,⟨Z924,Z1958,Z2998,Z4129⟩,⟨Z1156,(R u98 Z2151 98),Z3524,Z1156⟩⟩,⟨⟨(R u1 Z211 1),Z1464,(R u63 Z2385 63),Z3806⟩,⟨(R (R u12 Z588 12) u16 16),Z1789,Z2762,Z4024⟩,⟨(R u18 Z981 18),Z2013,Z3220,(R (R Z4160 u60 60) u124 124)⟩,⟨Z1196,(R u123 Z2204 123),Z3591,Z1196⟩⟩,⟨⟨(R u79 Z328 79),Z1504,Z2488,Z3840⟩,⟨(R u79 Z659 79),(R u98 Z1838 98),Z2872,(R (R Z4063 u60 60) u124 124)⟩,⟨Z1043,Z2053,(R u63 Z3274 63),Z1043⟩,⟨Z1229,Z2254,Z3635,Z1229⟩⟩,⟨⟨(R Z379 u16 16),Z1542,Z2630,Z3883⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1900 u97 97),(R (R Z2935 u59 59) u61 61),Z4109⟩,⟨(R u18 Z1077 18),Z2096,Z3382,(R u18 Z1077 18)⟩,⟨(R (R Z1287 u81 81) u91 91),Z2320,Z3716,(R (R Z1287 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u27 (R u12 Z1397 12) 27),Z2358,Z3786⟩,⟨(R (R Z506 u66 66) u76 76),(R u98 Z1739 98),Z2732,Z3950⟩,⟨Z936,(R Z1983 u55 55),(R (R Z3015 u114 114) u124 124),Z4135⟩,⟨(R Z1176 u95 95),(R u98 Z2158 98),Z3540,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1472 u61 61),(R u63 Z2396 63),Z3813⟩,⟨Z624,(R Z1795 u97 97),Z2781,Z4031⟩,⟨(R u82 Z998 82),Z2020,(R (R Z3224 u125 125) u128 128),Z4164⟩,⟨Z1210,(R u123 Z2212 123),Z3596,Z1210⟩⟩,⟨⟨(R u79 Z340 79),Z1513,Z2525,Z3854⟩,⟨Z669,Z1855,Z2897,Z4069⟩,⟨Z1053,Z2060,Z3320,Z1053⟩,⟨(R u27 Z1236 27),(R (R Z2275 u76 76) u124 124),Z3642,(R u27 Z1236 27)⟩⟩,⟨⟨Z406,Z1551,(R Z2643 u119 119),Z3896⟩,⟨(R u80 (R u79 Z811 79) 80),(R u34 Z1906 34),(R u123 Z2942 123),Z4113⟩,⟨(R u82 Z1103 82),Z2109,Z3434,(R u82 Z1103 82)⟩,⟨(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3722,(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1325 82),Z2331,Z3738⟩,⟨(R u65 Z437 65),(R (R Z1629 u16 16) u31 31),Z2679,Z3907⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),(R u123 Z2953 123),Z4120⟩,⟨(R u82 Z1120 82),Z2117,Z3488,(R u82 Z1120 82)⟩⟩,⟨⟨(R u12 Z159 12),(R u12 Z1411 12),Z2369,Z3793⟩,⟨(R u79 Z551 79),Z1765,(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨Z962,Z1997,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4140⟩,⟨Z1182,Z2174,Z3572,Z1182⟩⟩,⟨⟨Z261,(R (R Z1496 u95 95) u125 125),(R Z2459 u16 16),Z3829⟩,⟨(R u79 Z648 79),(R u34 Z1810 34),Z2793,Z4054⟩,⟨Z1023,Z2040,(R u63 Z3235 63),Z1023⟩,⟨Z1217,(R u12 Z2227 12),Z3616,Z1217⟩⟩,⟨⟨Z345,Z1528,Z2610,Z3874⟩,⟨(R Z695 u16 16),Z1880,(R (R Z2909 u119 119) u128 128),Z4076⟩,⟨Z1065,Z2076,Z3328,Z1065⟩,⟨(R Z1260 u17 17),(R Z2299 u61 61),Z3680,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u27 Z1343 27),Z2339,Z3758⟩,⟨(R u65 Z447 65),(R u80 Z1646 80),(R (R Z2699 u114 114) u124 124),Z3913⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),Z2972,Z4124⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3496,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1447,Z2377,Z3801⟩,⟨(R u12 Z573 12),Z1778,Z2755,Z4019⟩,⟨Z970,(R (R Z2009 u111 111) u119 119),(R Z3198 u61 61),Z4157⟩,⟨Z1190,(R Z2196 u59 59),Z3578,Z1190⟩⟩,⟨⟨Z307,Z1501,(R u80 Z2476 80),Z3835⟩,⟨(R u79 Z656 79),(R u98 Z1828 98),(R Z2804 u114 114),Z4060⟩,⟨Z1037,Z2046,(R u63 Z3268 63),Z1037⟩,⟨Z1224,(R u12 Z2236 12),Z3620,Z1224⟩⟩,⟨⟨(R Z374 u16 16),Z1536,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨(R u80 (R u79 Z751 79) 80),Z1893,Z2920,Z4104⟩,⟨(R Z1072 u81 81),Z2091,Z3337,(R Z1072 u81 81)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2307,Z3686,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2345,Z3765⟩,⟨Z455,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨(R u27 Z926 27),(R Z1979 u55 55),Z3010,Z4130⟩,⟨Z1158,(R u98 Z2152 98),Z3536,Z1158⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1469 u31 31) u61 61),(R u63 Z2388 63),Z3808⟩,⟨(R (R u12 Z590 12) u16 16),Z1790,(R Z2776 u50 50),Z4025⟩,⟨(R u18 Z983 18),Z2015,Z3221,Z4161⟩,⟨Z1199,Z2205,Z3593,Z1199⟩⟩,⟨⟨(R u79 Z331 79),Z1508,Z2499,Z3841⟩,⟨(R u79 Z660 79),(R u98 Z1839 98),Z2878,Z4064⟩,⟨(R Z1044 u17 17),Z2054,Z3317,(R Z1044 u17 17)⟩,⟨Z1231,(R (R Z2272 u76 76) u124 124),Z3637,Z1231⟩⟩,⟨⟨(R u80 Z387 80),Z1545,(R u123 Z2634 123),Z3884⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1901 u97 97),(R (R Z2938 u59 59) u61 61),Z4110⟩,⟨(R u18 Z1083 18),Z2097,Z3397,(R u18 Z1083 18)⟩,⟨Z1288,(R (R Z2323 u111 111) u125 125),Z3718,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u27 Z1399 27),Z2361,Z3787⟩,⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2733,Z3951⟩,⟨(R Z940 u17 17),(R Z1984 u55 55),(R (R Z3017 u114 114) u124 124),Z4136⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3542,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3816⟩,⟨Z626,(R Z1796 u97 97),Z2782,(R (R Z4032 u60 60) u124 124)⟩,⟨(R u82 Z1000 82),Z2021,(R (R Z3225 u125 125) u128 128),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1212,(R u123 Z2216 123),Z3602,Z1212⟩⟩,⟨⟨(R u79 Z341 79),Z1515,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3861⟩,⟨Z671,Z1862,Z2901,Z4070⟩,⟨Z1057,Z2063,Z3321,Z1057⟩,⟨(R u27 Z1239 27),Z2276,Z3644,(R u27 Z1239 27)⟩⟩,⟨⟨(R u1 Z417 1),Z1552,Z2647,Z3900⟩,⟨(R u80 (R u79 Z812 79) 80),(R u34 Z1910 34),Z2946,Z4114⟩,⟨(R u82 Z1107 82),(R Z2112 u97 97),Z3445,(R u82 Z1107 82)⟩,⟨(R u18 Z1303 18),(R Z2327 u125 125),Z3724,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),Z2332,Z3739⟩,⟨(R u65 Z440 65),(R (R Z1630 u16 16) u31 31),Z2680,Z3908⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R Z2963 u125 125),Z4121⟩,⟨Z1129,(R u34 Z2125 34),Z3489,Z1129⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2371,Z3794⟩,⟨(R u79 Z556 79),(R Z1768 u33 33),(R (R Z2750 u119 119) u125 125),(R (R Z3959 u60 60) u124 124)⟩,⟨(R (R Z964 u81 81) u91 91),(R (R Z2005 u111 111) u119 119),Z3177,Z4154⟩,⟨Z1184,(R Z2191 u59 59),Z3574,Z1184⟩⟩,⟨⟨Z262,(R (R Z1497 u95 95) u125 125),(R Z2460 u16 16),Z3830⟩,⟨Z650,(R u34 Z1813 34),Z2794,Z4055⟩,⟨Z1025,Z2042,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1025⟩,⟨Z1218,Z2228,Z3617,Z1218⟩⟩,⟨⟨(R u79 Z346 79),Z1530,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u80 Z700 80),Z1881,(R (R Z2910 u119 119) u128 128),(R (R Z4077 u60 60) u124 124)⟩,⟨Z1069,Z2077,Z3331,Z1069⟩,⟨Z1267,(R Z2300 u61 61),Z3682,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2341,Z3760⟩,⟨(R u65 Z449 65),(R u80 Z1649 80),Z2700,Z3914⟩,⟨Z917,(R u98 Z1943 98),(R (R Z2991 u50 50) u60 60),Z4127⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3498,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1452,Z2380,Z3803⟩,⟨(R u12 Z575 12),Z1779,Z2757,Z4022⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),(R Z3200 u61 61),Z4158⟩,⟨Z1191,Z2198,Z3579,Z1191⟩⟩,⟨⟨Z310,Z1502,(R u80 Z2479 80),Z3837⟩,⟨(R u79 Z657 79),(R u98 Z1836 98),(R Z2805 u114 114),Z4061⟩,⟨Z1038,Z2047,(R u63 Z3272 63),Z1038⟩,⟨Z1226,(R u12 Z2241 12),Z3632,Z1226⟩⟩,⟨⟨(R Z375 u16 16),Z1539,(R u123 Z2622 123),Z3881⟩,⟨(R u80 (R u79 Z752 79) 80),Z1894,(R (R Z2933 u59 59) u61 61),Z4105⟩,⟨(R Z1074 u81 81),Z2093,Z3339,(R Z1074 u81 81)⟩,⟨(R (R Z1283 u81 81) u91 91),Z2309,Z3697,(R (R Z1283 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,Z2356,Z3774⟩,⟨(R u12 Z460 12),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3946⟩,⟨(R u27 Z934 27),(R Z1981 u55 55),(R (R Z3012 u114 114) u124 124),(R (R Z4131 u60 60) u124 124)⟩,⟨Z1161,(R u98 Z2154 98),Z3538,Z1161⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1470 u31 31) u61 61),(R u63 Z2390 63),Z3809⟩,⟨(R (R u12 Z591 12) u16 16),Z1791,(R Z2778 u50 50),Z4028⟩,⟨(R u18 Z986 18),Z2016,Z3222,Z4162⟩,⟨Z1202,(R u123 Z2210 123),Z3594,Z1202⟩⟩,⟨⟨(R u79 Z334 79),Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3847⟩,⟨Z663,Z1850,(R Z2883 u55 55),Z4067⟩,⟨(R Z1046 u17 17),Z2056,Z3318,(R Z1046 u17 17)⟩,⟨Z1234,(R (R Z2273 u76 76) u124 124),Z3639,Z1234⟩⟩,⟨⟨(R u80 Z388 80),Z1546,(R u123 Z2635 123),Z3885⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z1903 u97 97),(R u123 Z2940 123),Z4111⟩,⟨(R u18 Z1088 18),Z2102,Z3399,(R u18 Z1088 18)⟩,⟨(R u18 Z1293 18),(R Z2324 u111 111),Z3719,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u27 (R u12 Z1400 12) 27),Z2363,Z3789⟩,⟨(R u27 (R u12 Z515 12) 27),Z1746,Z2736,Z3952⟩,⟨Z949,Z1985,(R u127 (R u123 Z3055 123) 127),Z4137⟩,⟨(R (R Z1179 u95 95) u119 119),Z2166,Z3543,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1481,Z2449,Z3817⟩,⟨Z628,Z1799,Z2783,Z4033⟩,⟨(R u82 Z1007 82),Z2026,(R (R Z3226 u125 125) u128 128),Z4166⟩,⟨Z1213,(R Z2218 u111 111),Z3613,Z1213⟩⟩,⟨⟨Z342,Z1516,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3866⟩,⟨Z681,Z1866,Z2904,Z4073⟩,⟨Z1058,Z2064,Z3324,Z1058⟩,⟨(R u27 Z1247 27),Z2287,Z3651,(R u27 Z1247 27)⟩⟩,⟨⟨(R u1 Z420 1),Z1606,Z2653,Z3902⟩,⟨(R u80 (R u79 Z813 79) 80),(R u34 Z1911 34),Z2947,Z4115⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),Z3452,(R u82 Z1109 82)⟩,⟨(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3733,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1332 82),Z2333,Z3741⟩,⟨(R u65 Z443 65),(R (R Z1631 u16 16) u31 31),Z2692,Z3909⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z2965,(R (R Z4122 u60 60) u124 124)⟩,⟨Z1141,(R u34 Z2126 34),Z3491,Z1141⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2374,Z3799⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1769 u33 33),(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨(R (R Z965 u81 81) u91 91),(R Z2006 u111 111),Z3194,Z4155⟩,⟨Z1187,(R Z2193 u59 59),Z3575,Z1187⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),(R Z2461 u16 16),Z3832⟩,⟨Z652,(R u98 Z1826 98),Z2799,Z4056⟩,⟨Z1027,Z2043,(R u63 Z3266 63),Z1027⟩,⟨Z1222,(R u12 Z2230 12),Z3618,Z1222⟩⟩,⟨⟨Z349,Z1533,(R (R Z2616 u55 55) u59 59),Z3878⟩,⟨(R u80 Z701 80),Z1886,(R Z2911 u128 128),Z4078⟩,⟨(R Z1070 u81 81),Z2083,Z3333,(R Z1070 u81 81)⟩,⟨Z1268,(R Z2301 u61 61),Z3683,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2343,Z3762⟩,⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),Z2706,Z3915⟩,⟨(R u27 Z922 27),(R u98 Z1948 98),Z2997,Z4128⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3521,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1455,Z2381,Z3805⟩,⟨(R u12 Z585 12),Z1781,Z2761,Z4023⟩,⟨(R u18 Z974 18),Z2011,(R Z3201 u61 61),Z4159⟩,⟨Z1192,(R u123 Z2199 123),Z3589,Z1192⟩⟩,⟨⟨(R Z322 u15 15),Z1503,(R (R Z2482 u111 111) u128 128),Z3839⟩,⟨(R u79 Z658 79),(R u98 Z1837 98),Z2859,Z4062⟩,⟨Z1039,Z2051,(R u63 Z3273 63),Z1039⟩,⟨Z1228,Z2250,Z3633,Z1228⟩⟩,⟨⟨(R Z378 u16 16),Z1541,(R u123 Z2629 123),Z3882⟩,⟨(R u80 (R u79 Z755 79) 80),Z1898,(R (R Z2934 u59 59) u61 61),Z4108⟩,⟨Z1076,Z2094,Z3341,Z1076⟩,⟨(R (R Z1285 u81 81) u91 91),Z2311,Z3706,(R (R Z1285 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u27 Z1395 27),Z2357,Z3784⟩,⟨(R u12 Z472 12),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨(R u27 Z935 27),(R Z1982 u55 55),(R (R Z3013 u114 114) u124 124),Z4132⟩,⟨Z1167,(R u98 Z2157 98),Z3539,Z1167⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3810⟩,⟨Z618,(R Z1794 u97 97),(R Z2779 u50 50),Z4030⟩,⟨(R u82 Z997 82),Z2019,Z3223,(R (R Z4163 u60 60) u124 124)⟩,⟨Z1204,Z2211,Z3595,Z1204⟩⟩,⟨⟨(R u79 Z335 79),Z1512,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3849⟩,⟨Z664,Z1852,(R Z2884 u55 55),Z4068⟩,⟨Z1051,Z2059,Z3319,Z1051⟩,⟨Z1235,(R (R Z2274 u76 76) u124 124),Z3641,Z1235⟩⟩,⟨⟨(R u80 Z399 80),Z1547,(R u123 Z2640 123),Z3886⟩,⟨(R u80 (R u79 Z807 79) 80),Z1905,(R u123 Z2941 123),(R (R Z4112 u60 60) u124 124)⟩,⟨(R u18 Z1094 18),Z2103,Z3432,(R u18 Z1094 18)⟩,⟨(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3721,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨Z139,(R u27 (R u12 Z1402 12) 27),Z2365,Z3791⟩,⟨(R u27 (R u12 Z520 12) 27),Z1752,Z2745,Z3955⟩,⟨Z950,Z1988,(R u127 (R u123 Z3056 123) 127),Z4138⟩,⟨(R (R Z1180 u95 95) u119 119),Z2170,Z3546,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1490,(R Z2457 u16 16),Z3823⟩,⟨(R Z639 u15 15),(R u34 Z1800 34),Z2787,Z4050⟩,⟨(R u82 Z1009 82),Z2031,(R (R Z3227 u125 125) u128 128),(R (R Z4167 u60 60) u124 124)⟩,⟨Z1215,Z2223,Z3614,Z1215⟩⟩,⟨⟨(R u79 Z343 79),Z1525,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3868⟩,⟨(R Z693 u16 16),(R Z1875 u33 33),(R (R Z2906 u119 119) u128 128),Z4074⟩,⟨Z1063,Z2065,Z3325,Z1063⟩,⟨(R u27 Z1248 27),Z2294,Z3661,(R u27 Z1248 27)⟩⟩,⟨⟨(R u1 Z421 1),Z1617,Z2654,Z3903⟩,⟨(R u80 (R Z829 u76 76) 80),(R u34 Z1917 34),Z2948,Z4118⟩,⟨(R u82 Z1113 82),(R Z2115 u97 97),Z3456,(R u82 Z1113 82)⟩,⟨(R u82 Z1319 82),Z2329,Z3735,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
