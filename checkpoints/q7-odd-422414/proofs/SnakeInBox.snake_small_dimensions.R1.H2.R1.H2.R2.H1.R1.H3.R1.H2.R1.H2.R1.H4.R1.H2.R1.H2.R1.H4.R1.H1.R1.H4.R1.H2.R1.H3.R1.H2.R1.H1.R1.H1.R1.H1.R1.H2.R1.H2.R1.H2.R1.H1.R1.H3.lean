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
private def s1637384 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14027432139) (lf 1572918) (lf 9518817198302440800262)) (node (lf 12550627475) (lf 1558296054712647754) (lf 12550627475) (lf 12550627475)) (node (lf 6862972516324592599178) (lf 139104127639725) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103366643826858) (lf 3522863) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 22541666230281) (lf 114363102445710) (lf 1835075) (lf 22541666230281)) (node (lf 1843357) (lf 139103322218709) (lf 1843357) (lf 1843357)) (node (lf 1360112928808026126) (lf 1666395090623021106) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 7084401006900703232156) (lf 3408207) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 13892706439) (lf 50033618214931) (lf 13892706439) (lf 13892706439)) (node (lf 1482921) (lf 893029) (lf 1482921) (lf 1482921)) (node (lf 132504104607889) (lf 1892567) (lf 132504104607889) (lf 132504104607889)) (node (lf 56630151028807) (lf 3424615) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 15944596496403) (lf 16443482325) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879653543) (lf 132506789404841) (lf 11879653543) (lf 11879653543)) (node (lf 16443187381) (lf 3326211) (lf 16443187381) (lf 16443187381)) (node (lf 15638143177) (lf 3252619) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1204363) (lf 15906513101) (lf 1572931) (lf 1204363)) (node (lf 14698373275) (lf 121510733439131) (lf 14698373275) (lf 14698373275)) (node (lf 7315234859) (lf 9298226494919463764140) (lf 7315234859) (lf 7315234859)) (node (lf 1548349) (lf 3506487) (lf 1548349) (lf 1548349))) (node (node (lf 10403045515) (lf 132505178595533) (lf 15034138710) (lf 10403045515)) (node (lf 123158188490896) (lf 139103053652125) (lf 123158188490896) (lf 123158188490896)) (node (lf 96768768688270) (lf 134706483585203) (lf 96768768688270) (lf 96768768688270)) (node (lf 614467) (lf 3408215) (lf 614467) (lf 614467))) (node (node (lf 14026940559) (lf 120410819158163) (lf 14026940559) (lf 14026940559)) (node (lf 1876149) (lf 1941733) (lf 1876149) (lf 1876149)) (node (lf 63225878470707) (lf 860249) (lf 63225878470707) (lf 63225878470707)) (node (lf 127007486189767) (lf 3391851) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 1237015) (lf 1540279456911474710) (lf 1237015) (lf 1237015)) (node (lf 15637815465) (lf 1630362445917470794) (lf 15637815465) (lf 15637815465)) (node (lf 1396146674501730326) (lf 3514795) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 58829174300683) (lf 12886081552) (lf 58829174300683) (lf 58829174300683)))) (node (node (node (lf 4764803079) (lf 1504246261309063182) (lf 1835200) (lf 4764803079)) (node (lf 10478164998020038606860) (lf 120960977551514) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685025453) (lf 132506990739632) (lf 12685025453) (lf 12685025453)) (node (lf 139101174472891) (lf 3473723) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13624369291) (lf 132505178579089) (lf 15436873830) (lf 13624369291)) (node (lf 1368227) (lf 123709823844560) (lf 1368227) (lf 1368227)) (node (lf 106114751783085) (lf 139104664576213) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679561) (lf 3539287) (lf 1679561) (lf 1679561))) (node (node (lf 12013707411) (lf 1089990970819895442) (lf 12013707411) (lf 12013707411)) (node (lf 56628540203047) (lf 1612345848116297766) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089973376486105250) (lf 139104127525053) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1035941177416278150) (lf 3539307) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 14429642887) (lf 972895731106496662) (lf 14429642887) (lf 14429642887)) (node (lf 58827831877675) (lf 130307900334251) (lf 58827831877675) (lf 58827831877675)) (node (lf 3825541145) (lf 3244315) (lf 3825541145) (lf 3825541145)) (node (lf 129207314800843) (lf 1835032) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 13355835527) (lf 114912858267791) (lf 15705047146) (lf 13355835527)) (node (lf 1269903) (lf 51133398229021) (lf 1269903) (lf 1269903)) (node (lf 25841409253391) (lf 1990771) (lf 25841409253391) (lf 25841409253391)) (node (lf 139101174472885) (lf 3547567) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 43433863553039) (lf 1728595) (lf 2064608) (lf 43433863553039)) (node (lf 10773348927599370633250) (lf 1053968771944571042) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 132504104607919) (lf 1135041812513980596) (lf 132504104607919) (lf 132504104607919)) (node (lf 1876173) (lf 3490139) (lf 1876173) (lf 1876173))) (node (node (lf 12013756563) (lf 16443416787) (lf 12013756563) (lf 12013756563)) (node (lf 127005338427527) (lf 1044962122311188646) (lf 127005338427527) (lf 127005338427527)) (node (lf 12416622771) (lf 139104060407996) (lf 12416622771) (lf 12416622771)) (node (lf 14564270279) (lf 3424627) (lf 14564270279) (lf 14564270279))) (node (node (lf 1269787) (lf 123709622509769) (lf 1269787) (lf 1269787)) (node (lf 102816082665643) (lf 129758144315562) (lf 102816082665643) (lf 102816082665643)) (node (lf 1414163272303001626) (lf 3408175) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1053962173263995018) (lf 1573027) (lf 1053962173263995018) (lf 1053962173263995018))))) (node (node (node (node (lf 1138823) (lf 14832738507) (lf 1835062) (lf 1138823)) (node (lf 14698111123) (lf 1558296054712647706) (lf 14698111123) (lf 14698111123)) (node (lf 8633913991695816810658) (lf 139104396091597) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103366643826842) (lf 3408183) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 40133852274697) (lf 113813011087502) (lf 15704342595) (lf 40133852274697)) (node (lf 1581201) (lf 139103322218701) (lf 1581201) (lf 1581201)) (node (lf 97318524510351) (lf 16443662563) (lf 97318524510351) (lf 97318524510351)) (node (lf 12953559217) (lf 3440975) (lf 12953559217) (lf 12953559217))) (node (node (lf 13892968591) (lf 63228026183699) (lf 13892968591) (lf 13892968591)) (node (lf 1876137) (lf 958565) (lf 1876137) (lf 1876137)) (node (lf 7084346957107568115856) (lf 16242229462) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 56630687948871) (lf 3457383) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 29139004497941) (lf 9003002018649834406036) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524455) (lf 132506789159081) (lf 12416524455) (lf 12416524455)) (node (lf 16443220149) (lf 3350935) (lf 16443220149) (lf 16443220149)) (node (lf 1663051) (lf 3449251) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1335435) (lf 15906611405) (lf 13825998926) (lf 1335435)) (node (lf 120409073868947) (lf 121510733373595) (lf 120409073868947) (lf 120409073868947)) (node (lf 11879686315) (lf 132507057856721) (lf 11879686315) (lf 11879686315)) (node (lf 1423171021246464044) (lf 3522871) (lf 1423171021246464044) (lf 1423171021246464044))) (node (node (lf 11476787339) (lf 132505178595529) (lf 15034171482) (lf 11476787339)) (node (lf 352291) (lf 8265136760400524181660) (lf 352291) (lf 352291)) (node (lf 96768768655502) (lf 16309313715) (lf 96768768655502) (lf 96768768655502)) (node (lf 680003) (lf 3424599) (lf 680003) (lf 680003))) (node (node (lf 5570207763) (lf 133605361377491) (lf 5570207763) (lf 5570207763)) (node (lf 1026919682631073954) (lf 2007269) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 133603213615283) (lf 860217) (lf 133603213615283) (lf 133603213615283)) (node (lf 113812943986823) (lf 3441003) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 47832447000599) (lf 1540279456911376406) (lf 47832447000599) (lf 47832447000599)) (node (lf 15637881001) (lf 1630362445917470762) (lf 15637881001) (lf 15637881001)) (node (lf 1396146124410372118) (lf 3547567) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 58829979607051) (lf 119856431841296) (lf 58829979607051) (lf 58829979607051)))) (node (node (node (lf 4764917767) (lf 1504246261309030414) (lf 1572965) (lf 4764917767)) (node (lf 12684861595) (lf 990912328639266970) (lf 12684861595) (lf 12684861595)) (node (lf 15906250925) (lf 132506990543024) (lf 15906250925) (lf 15906250925)) (node (lf 139100906021045) (lf 3522875) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 13624500363) (lf 132506252353737) (lf 15705309290) (lf 13624500363)) (node (lf 1400995) (lf 1859683) (lf 1400995) (lf 1400995)) (node (lf 132503030849709) (lf 139104664576181) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745097) (lf 3391835) (lf 1745097) (lf 1745097))) (node (node (lf 10403111059) (lf 1744981) (lf 10403111059) (lf 10403111059)) (node (lf 56628540137479) (lf 1612345848116068390) (lf 56628540137479) (lf 56628540137479)) (node (lf 1089970077883973778) (lf 139104597410012) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1035945575462789254) (lf 3342701) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 117657878806662) (lf 1777753) (lf 117657878806662) (lf 117657878806662)) (node (lf 58827831894059) (lf 130307900137643) (lf 58827831894059) (lf 58827831894059)) (node (lf 12416614568) (lf 3522845) (lf 12416614568) (lf 12416614568)) (node (lf 120410416439435) (lf 12886179868) (lf 120410416439435) (lf 120410416439435)))) (node (node (node (lf 11208417415) (lf 113813078204559) (lf 1966272) (lf 11208417415)) (node (lf 1237135) (lf 139103322218715) (lf 1237135) (lf 1237135)) (node (lf 1360113478899417126) (lf 1666395641519816786) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 139101174472877) (lf 3178821) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 11745222795) (lf 50033618231379) (lf 11745222795) (lf 11745222795)) (node (lf 1384611) (lf 1089997568963535010) (lf 1384611) (lf 1384611)) (node (lf 132503030849681) (lf 1103514964915290292) (lf 132503030849681) (lf 132503030849681)) (node (lf 1876181) (lf 3539291) (lf 1876181) (lf 1876181))) (node (node (lf 14161240211) (lf 14832836821) (lf 14161240211) (lf 14161240211)) (node (lf 783718705347707014) (lf 1908841) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12685058227) (lf 3162371) (lf 12685058227) (lf 12685058227)) (node (lf 15638012103) (lf 3473779) (lf 15638012103) (lf 15638012103))) (node (node (lf 50031738724379) (lf 119311374647496) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816082649227) (lf 1941613) (lf 102816082649227) (lf 102816082649227)) (node (lf 1414163272302936090) (lf 3440943) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6241755211) (lf 1835171) (lf 6241755211) (lf 6241755211))))) (node (node (node (node (lf 1204359) (lf 15906480331) (lf 12886425658) (lf 1204359)) (node (lf 12550627467) (lf 1558296054712582170) (lf 12550627467) (lf 12550627467)) (node (lf 8633859947400709554314) (lf 139104396091565) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103366643761306) (lf 3424567) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1138699) (lf 1712209) (lf 119860592590926) (lf 1138699)) (node (lf 1843345) (lf 139103322218653) (lf 1843345) (lf 1843345)) (node (lf 97318524477583) (lf 16443662547) (lf 97318524477583) (lf 97318524477583)) (node (lf 106115490054320) (lf 3457359) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 7600842263877932630150) (lf 120410953392339) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482925) (lf 1876195) (lf 1482925) (lf 1482925)) (node (lf 1466419) (lf 958553) (lf 1466419) (lf 1466419)) (node (lf 56630151012359) (lf 3506535) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 46731190542357) (lf 1761367) (lf 46731190542357) (lf 46731190542357)) (node (lf 15637749927) (lf 1049465172316979368) (lf 15637749927) (lf 15637749927)) (node (lf 1396146674501828646) (lf 3449251) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 58829979623499) (lf 3187075) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 1335443) (lf 1695823) (lf 14362869846) (lf 1335443)) (node (lf 120409073868939) (lf 120960977617098) (lf 120409073868939) (lf 120409073868939)) (node (lf 12684992683) (lf 132507057660081) (lf 12684992683) (lf 12684992683)) (node (lf 106115557187765) (lf 3391803) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13624270987) (lf 132506252353743) (lf 1835109) (lf 13624270987)) (node (lf 417827) (lf 15101305041) (lf 417827) (lf 417827)) (node (lf 96218677297294) (lf 1099011914909499570) (lf 96218677297294) (lf 96218677297294)) (node (lf 811075) (lf 3473751) (lf 811075) (lf 811075))) (node (node (lf 5570224147) (lf 981902380739747986) (lf 5570224147) (lf 5570224147)) (node (lf 1368103) (lf 1892455) (lf 1368103) (lf 1368103)) (node (lf 133603213598867) (lf 139104664527069) (lf 133603213598867) (lf 133603213598867)) (node (lf 127007486173319) (lf 3457387) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 47832446984199) (lf 1540278906820018198) (lf 47832446984199) (lf 47832446984199)) (node (lf 1400875) (lf 1630362445917274154) (lf 1400875) (lf 1400875)) (node (lf 1515577) (lf 3490073) (lf 1515577) (lf 1515577)) (node (lf 120410416455883) (lf 15033565200) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 10134610055) (lf 1504245711217672206) (lf 1876160) (lf 10134610055)) (node (lf 14832345243) (lf 120410617757850) (lf 14832345243) (lf 14832345243)) (node (lf 15906349229) (lf 132506722107568) (lf 15906349229) (lf 15906349229)) (node (lf 139100906021037) (lf 3178813) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 42333143965709) (lf 132505178546321) (lf 1966304) (lf 42333143965709)) (node (lf 1466531) (lf 63229100089443) (lf 1466531) (lf 1466531)) (node (lf 106114751783081) (lf 139104664330421) (lf 106114751783081) (lf 106114751783081)) (node (lf 1876169) (lf 3440987) (lf 1876169) (lf 1876169))) (node (node (lf 12013723795) (lf 14564368595) (lf 12013723795) (lf 12013723795)) (node (lf 127005338443943) (lf 1612345298024710182) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094074931) (lf 139104597409980) (lf 4094074931) (lf 4094074931)) (node (lf 1646665) (lf 3482023) (lf 1646665) (lf 1646665))) (node (node (lf 10330573028832560988180) (lf 5973401625) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 58827026554891) (lf 129758144512202) (lf 58827026554891) (lf 58827026554891)) (node (lf 1531963) (lf 3178789) (lf 1531963) (lf 1531963)) (node (lf 981897982156300426) (lf 15033663516) (lf 981897982156300426) (lf 981897982156300426)))) (node (node (node (lf 13356032135) (lf 114363102478534) (lf 16241918066) (lf 13356032135)) (node (lf 10335993998) (lf 139103053766869) (lf 10335993998) (lf 10335993998)) (node (lf 1360113478899417102) (lf 1666395641519816754) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 139101174472861) (lf 3342661) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 13892706443) (lf 63228026200147) (lf 13892706443) (lf 13892706443)) (node (lf 1482915) (lf 1089999767986790562) (lf 1482915) (lf 1482915)) (node (lf 132504104607917) (lf 1990887) (lf 132504104607917) (lf 132504104607917)) (node (lf 125358554317000) (lf 3514795) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 14161436819) (lf 16443449557) (lf 14161436819) (lf 14161436819)) (node (lf 1035920284480454790) (lf 7047274537) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16443154611) (lf 3187075) (lf 16443154611) (lf 16443154611)) (node (lf 14564335817) (lf 3506547) (lf 14564335817) (lf 14564335817))) (node (node (lf 10404224881745549475850) (lf 1794139) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 129205167055019) (lf 1639370194458083372) (lf 129205167055019) (lf 129205167055019)) (node (lf 1414162721943142426) (lf 3457327) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7315628109) (lf 12886327342) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 1335431) (lf 14832771277) (lf 15033909306) (lf 1335431)) (node (lf 14698111115) (lf 1558295504352788506) (lf 14698111115) (lf 14698111115)) (node (lf 8633913990596238000266) (lf 8855504637150434525356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102816283967642) (lf 3473719) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1812062219) (lf 44535523155985) (lf 15034073166) (lf 1812062219)) (node (lf 1843393) (lf 139103053717661) (lf 1843393) (lf 1843393)) (node (lf 96768768688294) (lf 134706483716307) (lf 96768768688294) (lf 96768768688294)) (node (lf 581699) (lf 3490127) (lf 581699) (lf 581699))) (node (node (lf 26939175854089) (lf 133605361361107) (lf 26939175854089) (lf 26939175854089)) (node (lf 1876141) (lf 1908965) (lf 1876141) (lf 1876141)) (node (lf 63225610018867) (lf 958521) (lf 63225610018867) (lf 63225610018867)) (node (lf 118211393167559) (lf 3539303) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 98966516703378) (lf 1540279456911474758) (lf 98966516703378) (lf 98966516703378)) (node (lf 12416589993) (lf 59930565173323) (lf 12416589993) (lf 12416589993)) (node (lf 1396146674501828630) (lf 3482023) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 58829979639883) (lf 3416479) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 89070240874630) (lf 1504246261309063238) (lf 14631305306) (lf 89070240874630)) (node (lf 33537051025429) (lf 120960977617050) (lf 33537051025429) (lf 33537051025429)) (node (lf 15906218155) (lf 132506990739664) (lf 15906218155) (lf 15906218155)) (node (lf 106115557187757) (lf 3440955) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 11476885643) (lf 132506252353741) (lf 1876192) (lf 11476885643)) (node (lf 811043) (lf 15101272273) (lf 811043) (lf 811043)) (node (lf 1450033) (lf 2007157) (lf 1450033) (lf 1450033)) (node (lf 11953940565911115726914) (lf 3490135) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 3422773267) (lf 1089988771796639890) (lf 3422773267) (lf 3422773267)) (node (lf 56628540153895) (lf 1612345848116297798) (lf 56628540153895) (lf 56628540153895)) (node (lf 837768498751226002) (lf 139104664527037) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 963883583378350214) (lf 3506539) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 14429642899) (lf 14430134471) (lf 14429642899) (lf 14429642899)) (node (lf 58827026571307) (lf 1630361895557480490) (lf 58827026571307) (lf 58827026571307)) (node (lf 3825655833) (lf 3522841) (lf 3825655833) (lf 3825655833)) (node (lf 129206509478091) (lf 1572888) (lf 129206509478091) (lf 129206509478091)))) (node (node (node (lf 11208351879) (lf 114912858300559) (lf 15436611686) (lf 11208351879)) (node (lf 1269911) (lf 1810525) (lf 1269911) (lf 1269911)) (node (lf 1433647) (lf 1085497268139327664) (lf 1433647) (lf 1433647)) (node (lf 139100906021021) (lf 3350935) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1171471) (lf 8265082710607389065360) (lf 16242180210) (lf 1171471)) (node (lf 1859747) (lf 133606435250403) (lf 1859747) (lf 1859747)) (node (lf 132503030849705) (lf 1135041812513980628) (lf 132503030849705) (lf 132503030849705)) (node (lf 1745101) (lf 3473755) (lf 1745101) (lf 1745101))) (node (node (lf 14161207443) (lf 14832804051) (lf 14161207443) (lf 14161207443)) (node (lf 127004935774343) (lf 15638257891) (lf 127004935774343) (lf 127004935774343)) (node (lf 7852204085) (lf 139104597278908) (lf 7852204085) (lf 7852204085)) (node (lf 14027399367) (lf 3391859) (lf 14027399367) (lf 14027399367))) (node (node (lf 10330573028832560988168) (lf 123709622509781) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 58827831861259) (lf 129758144512170) (lf 58827831861259) (lf 58827831861259)) (node (lf 1414163272303001642) (lf 3326245) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1053955576194228362) (lf 1572899) (lf 1053955576194228362) (lf 1053955576194228362)))) (node (node (node (lf 13745036271623) (lf 114363102478478) (lf 2064576) (lf 13745036271623)) (node (lf 1581213) (lf 139103053766861) (lf 1581213) (lf 1581213)) (node (lf 1360113478899384334) (lf 1666395641519685682) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 139100905971869) (lf 3457357) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 11745222791) (lf 63228026216531) (lf 11745222791) (lf 11745222791)) (node (lf 1417385) (lf 860261) (lf 1417385) (lf 1417385)) (node (lf 132504104607913) (lf 1990871) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630279) (lf 3408231) (lf 1630279) (lf 1630279))) (node (node (lf 7748434236364146507923) (lf 14564368533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1384489) (lf 132506789404873) (lf 1384489) (lf 1384489)) (node (lf 12685090997) (lf 3227907) (lf 12685090997) (lf 12685090997)) (node (lf 15638077641) (lf 3539315) (lf 15638077641) (lf 15638077641))) (node (node (lf 12550643867) (lf 50033349713947) (lf 12550643867) (lf 12550643867)) (node (lf 129205167022219) (lf 139104396091627) (lf 129205167022219) (lf 129205167022219)) (node (lf 102816351084699) (lf 3506479) (lf 102816351084699) (lf 102816351084699)) (node (lf 100344827939109294114947084) (lf 15033810990) (lf 100344827939109294114947084) (lf 100344827939109294114947084))))))
set_option maxRecDepth 65536 in
private def p1637384 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87a21dc1dd0379 0xdea21ec22303ae 0xd9c1e1443f87c6 0x110e0f8828c8883) (w 0x111611082010875 0xbd2223c0d10235 0xfc2193c28d064e 0x1114111444984ea)) (q (w 0x2d40a6800e888b 0x74411481bc829b 0x5640a7444b83ae 0x113e17f830e889b) (w 0xe92228c2ff05e9 0xef41d343a587aa 0xe12229c37f074f 0xf9c1c6436586ca))) (q (q (w 0xfe61fc800e88ab 0x6f21fdc3fb001d 0xdf222bc2a30542 0xda41c4437d86ce) (w 0xb24165835286d3 0xeae1f183aa88b3 0x47c1c0c36b0701 0xeac1d1445b8762)) (q (w 0x117e109826b08bb 0xd52230c29f0379 0xdda231c2c90596 0x6021b1c0b906c6) (w 0xdde0c781a50216 0x272232c1910305 0x3f417c44678076 0x11ae09c81a488d3)))) (q (q (q (w 0x5e4236c4550705 0xadc17b446f82d6 0xece1f383b2856f 0x10fc1c244718752) (w 0x10fe0f9828c870b 0x117e206845f0815 0xb92225c44b0629 0x11ce189831103be)) (q (w 0x11d60ee81e10629 0x5ca0e6c1cd0441 0xa5223bc0bf018a 0xf6223cc1e30472) (w 0x11f61c7847b87c6 0x7da23fc2fb0621 0x120614782950406 0x120e0ac815f0305))) (q (q (w 0x1216090838502c9 0x412243c3850241 0x12260c18187021a 0xdd41f2c3e506b5) (w 0x3d405cc0b90002 0xf9c1eb40ef81de 0xdd618c834281eb 0xefa245c16f07e1)) (q (w 0x482246c3d707ce 0xd6c000448f86f2 0x24039435b86ba 0x11541df40738006) (w 0xad40a482d102ee 0x12460b7816886bb 0x124e04380730139 0xde224ac10b020d))))) (q (q (q (q (w 0xe361c6849787ce 0x125609684950255 0x126605880b30259 0x2241474495892a) (w 0x127611581bc8937 0x2721b5c36b0725 0xb1415d439380d2 0xd9c1c3449f816e)) (q (w 0xc4c0ef823686cf 0xbfc17b44a18622 0x11b623681648947 0x1182252c2ff06a5) (w 0x125c1eb4461853a 0x71c230843e87af 0x88e0f9822304de 0xe44137c3d50799))) (q (q (w 0xd640b18352879b 0x129e0708128887f 0x4b4070801b01b9 0xbc09644a98252) (w 0xd9c1e144ab892a 0xf0e0a4817886cf 0x3cc17683cd02f5 0xf9e1f383c8879b)) (q (w 0x8ac11044ad8706 0x12c61868306895f 0xf661ec83e30795 0xc3a259c31b05d2) (w 0x33416c44b585be 0xf2624b83c8896f 0xfc224bc26106b1 0x8b415844b980d6)))) (q (q (q (w 0x61c05984888977 0x12f60c883568913 0xf02125c24b0529 0x7413843c187c6) (w 0x12fe0e3821c87c7 0xc3c18980e905c9 0x9dc13c81bc8983 0x13161c2811a8987)) (q (w 0xd9e169836702d1 0x6bc00083e50735 0x184011801f0737 0x7e03a807700ca) (w 0x6f2011c0bb001d 0x9741a940618466 0x2ee262816a80cb 0x87215cc2c50571))) (q (q (w 0xa6c1ab43e583e2 0x840b88076898b 0xcfc1a082ba8043 0xa3401881f682e3) (w 0xca419d42bb851e 0x82c184432982ba 0x131e04481828613 0xe6a264c13f0621)) (q (w 0xc5211dc2410476 0x8bc030424185b6 0x8be253812c80c3 0x129e0188029043d) (w 0xee418d83bd07b9 0xda61b483ae8997 0xe740d744cd82ce 0xe7611282b0835f)))))) (q (q (q (q (q (w 0xe2a1d7c3bd075d 0x29c1fe438b8732 0x87c00c821c87fb 0x74a268c22d099f) (w 0xbe2267c21d099e 0xee2269c0ed03c6 0x23414a43b9877a 0xbd401981f489ab)) (q (w 0xa841a944d785ee 0x70c10744d98662 0x116022809c89b7 0x36a15cc0b70571) (w 0xb2c19b40db8162 0xcee165833a866f 0x54a15ec0b70579 0x2cc0804153816a))) (q (q (w 0x40e05981028203 0x412083c0b3020d 0x2c406e41058166 0xce6165833881bb) (w 0x53a0a8c0b502a1 0xb24183414f816a 0xb9616382e4860f 0xca2226c0b50899)) (q (w 0x2dc0b843298596 0xbf616082fc82e3 0x12a2258c2c90961 0xf424944998932) (w 0x3be05580ee8927 0x211dc1ab0475 0xd7c000436186c2 0xf541cf81fe8003)))) (q (q (q (w 0xd7e1de836c83ff 0xdca1b6c39906dd 0xf84000436f8732 0xd861cb83608003) (w 0x3a058c0b1001d 0x2dc00740bd817a 0x2ce059800e816f 0x32a007c0b5001d)) (q (w 0x2c0654007800e 0x3600680ca8017 0xca205ac2c50579 0x82425840cb84b2) (w 0xca60df821c857b 0x3a1b9c1e709b5 0xc4a007c00b000e 0xbc08243978416))) (q (q (w 0x2402d8488805f 0xe7e18184c08733 0x88410e802d03f1 0xf561f382e8877b) (w 0xe821f0c19106b1 0x2040a943d587aa 0x882244c1850302 0x7e4016800303a6)) (q (w 0x4bc0b681a483a7 0x12c600b80b08953 0x135a26dc0f50635 0x9bc1d644dd85fe) (w 0x70c15a826705d2 0xa4226fc23f03ce 0x58c1ac44e18112 0x58e0b1833a89c7))))) (q (q (q (q (w 0xc3a265c4cb0501 0x58c1ac44e585b6 0xaa40de416386a6 0xd8c1e942a7854e) (w 0x19612d80648553 0x75c187436382c6 0x77c18843d383b6 0x50418a44e78626)) (q (w 0x13a610281f68283 0x7ee0fe81fb05d1 0xb3a0fec1910309 0x56c0a944e589ca) (w 0x13b60c3818509d7 0x13be0ee81e1089d 0x13c61c5814502cd 0x13ce148805b049d))) (q (q (w 0xe6227ac1c304cd 0xc0c0b1439980ba 0x16c0fb829089ef 0x13e615d824f0012) (w 0x113c26b82df093d 0x4bc23f44d785fe 0x96c103843a88ff 0x13ce279828c8877)) (q (w 0xc06180819506b1 0x27227dc10b0285 0x18422744fd806e 0x140611f84f489ff) (w 0xca2281c30506a9 0x7b4279432983c6 0x98412c844289e7 0x13ce0db84f28887)))) (q (q (q (w 0xaaa282c02b043d 0x33c16845078366 0x8a424e40cf85ba 0x127611584be85bb) (w 0xbfc27780650379 0x53e0ad814e897f 0xa3a284c2e10991 0x6dc27b42498492)) (q (w 0x142e07080da89ef 0xc1a1cfc39f0379 0x8fc134450d836e 0xa04238826c8a1f) (w 0x76427783bc8a23 0xccc1ab45138362 0x145e19983548a2b 0xf3a1fec3fd07fd))) (q (q (w 0x136c1d443ff874e 0x14661c5816889b7 0x61a28dc07b0505 0xa841ac40ff81fe) (w 0x5c092850a8a3b 0x8bc06e812c824b 0x142e0ad8356845f 0x147e148805b0519)) (q (w 0x882290c13b0255 0xcb41a145238086 0x11c413345258572 0x52c0c04471850e) (w 0x44408983588a4f 0x61402c81808a53 0x14b608883128a57 0xc9619282590675))))))) (q (q (q (q (q (q (w 0xa3a272c44109c9 0x123418d452f88c2 0x2fc0998472891b 0x14c610082368267) (w 0x13b2054c1390151 0x2c4096453381f6 0x11b40bc45358166 0xe361c6817682f3)) (q (w 0xd5c1aa820b0555 0xc7e0a4831e88db 0xefa29bc14902c9 0x11e419043bf87ce) (w 0x11e61f380f505de 0xa421c6c38d0241 0x135626a824f04ae 0x10c2127c257049d))) (q (q (w 0x72c257453981a2 0x6f4123852e895f 0x90611282408a77 0x84a0e6c0410399) (w 0x14e4201453d8386 0x14fe04481848a73 0x1c05980b1024d 0xa425845418016)) (q (w 0xa62958129024e 0x612258c00d0a81 0x95c12840298052 0x98419d42518512) (w 0xfe22a0c35906aa 0x1054003800b001a 0x20404283f88a87 0x151e02e82948a8b)))) (q (q (q (w 0x49a0afc15f0301 0x9322a4c0e701c6 0x125c19d424d84ae 0x4ce1828132892f) (w 0xce20afc15902bd 0x18418a4339892e 0x152e17f8310892f 0x60a2a6c0190139)) (q (w 0x1c42a6454f82a6 0x153e241854e8a9b 0x3f4183c20b060d 0x14922a8c35706aa) (w 0x2d416c4553867a 0xc1c1ab4555867a 0xa24126430786aa 0x4aa126c32d067e))) (q (q (w 0xaaa00ac0150036 0xa9c103845708c2 0x6dc11b401b84c2 0x4ac01581068513) (w 0x38c05f8549054f 0x6440d242ab81ce 0xbfc27184a48a93 0xd5400d835889c7)) (q (w 0x155e03082b08037 0xa122acc2ff06a9 0x8d40de455b83ce 0x123624682ce846b) (w 0x100a2aec0f305d5 0x21c058455f814e 0x112421440878106 0x4ac01581268163))))) (q (q (q (q (w 0x3a4072812a8057 0x6c40fc843c8893 0xae406a84b08ac3 0xcd40de4563858a) (w 0x5c616281708acb 0x942089c1130579 0xb24184425180b6 0x3e006800e857b)) (q (w 0x144a099c0c70265 0x24299430983ba 0x135e0d884d68a27 0x7e2299c1610349) (w 0x125a2b3c0310516 0xdc1c9413b8276 0x125e15a82d08727 0x41a111c2230925))) (q (q (w 0xae093802b021e 0xc42249c1c305a5 0xfa22b4c2c70592 0xcc080456b814a) (w 0x12ba080c2f705ea 0x6841ab40418082 0x10ac2878428895f 0x79c177456d886e)) (q (w 0x15c605384348adf 0x15ce189821705e9 0x60a029c0530305 0xbfc1f0402f805e) (w 0xc1419c850287c3 0x2c00680b68673 0x60a05bc2c5000e 0xd5a045c08b0a8e)))) (q (q (q (w 0xcea065c0cb04a2 0xc1e18385410a1a 0x59a281c22d0629 0x1c059450d8292) (w 0xf6418e40b3801a 0xf660a482b50aba 0xf5e18e83d70235 0x3442ae84ad02c9)) (q (w 0x602256c149056a 0x6441aa45478322 0x33407681268abb 0xd9e06883668aeb) (w 0x2c006800707f5 0x5c0838128800f 0x3606e80038006 0x14da003c42f000d))) (q (q (w 0x3cc068811b070a 0x100c20384330862 0x114c1084017886e 0x8fc18f4107823a) (w 0xcdc16e844e863f 0x56c0ac846a866f 0xfee170854a870b 0x5da2bbc4e708c1)) (q (w 0xaaa29bc5370aea 0x6f2155c0eb0a96 0x82e18984750416 0x82a2bac2ff0625) (w 0x16c126420b84b6 0x29c214405b865a 0x8c411a424d881a 0x8d607981768463)))))) (q (q (q (q (q (w 0xbf2155c1370555 0xb8c0de42a98552 0x10a601c811c85fb 0x2ca2bcc16f07dd) (w 0x414295400b8016 0x602059c1530012 0xbcc274402f805e 0xe41f441818066)) (q (w 0x3b409044e98816 0x15ee0ae800e8a57 0x1f2243c48702d5 0x124a000c00106e2) (w 0x66c19c407d81a2 0x66c0cc80b68673 0xe36079838c86e3 0x1422249c13d0349))) (q (q (w 0x2c2a3457d85fe 0x109401c83ea8aff 0x1fe03f818487d7 0x40219cc0c50671) (w 0x66c249442585fe 0x159e10185668927 0x11ca029c05500a5 0xf411144738ad2)) (q (w 0xaa616082a88447 0xcda160c5690895 0x15a410543378596 0xa260d982888417) (w 0x1592225c00f0afd 0x324230835709ee 0x49e15381268acb 0x1412153c0f90015)))) (q (q (q (w 0x81426045058066 0xef410e81b10372 0x6dc114839e8373 0x128c0868424840b) (w 0x13061a88576884b 0x872285c15d0a15 0x85c0fa421d85ba 0x102c15a856e842f)) (q (w 0x15be20e840f0832 0x4ac09680e7054d 0x2404684d481cf 0x20e0418248811b) (w 0x8b413b8279073d 0xa9e07e81428493 0xb1e16382c9061d 0xb260f984a70521))) (q (q (w 0xaea23ec47d0785 0xa9a123c1b7048e 0xbdc18780e90216 0x13ac0c3410b8626) (w 0xa9e2bc8400830f 0x1132103c207072d 0xbfc273405580aa 0x6c60d88506872f)) (q (w 0x129e09f813d000d 0x13561fe80f30865 0x115a275c13d062d 0xc14275427984f2) (w 0x126624c809c89d7 0xdc01c812907f9 0x133626682688a0f 0x9aa243c0d1090d))))) (q (q (q (q (w 0x116e03580d108b6 0x133228cc5190761 0xc14296457780d6 0x844269811c8a5b) (w 0x21604280fe8af3 0xfba07fc201042d 0x89c2b5421784ea 0xe761ce820e84eb)) (q (w 0x8822b5c06b0801 0xbf427f457f8132 0xc7e23e831e85fb 0x150a23ec12309f5) (w 0x31e06480c3018e 0xbf41cb847d05ed 0x71c11081b905fe 0xa6c15082a308ae))) (q (q (w 0x8b416382490976 0x5c41a084110836 0xc8c1aa40c9883e 0x50c251852d093e) (w 0x139c291841f09f6 0xf4c0dc830f05c6 0x12ec22b84b50536 0x106c208822d058e)) (q (w 0xcb420e4249883e 0x99a17ec239047e 0xed41d5847d842e 0xa9414b83f30a36) (w 0xa6c1de81bf081e 0x8b420f84bb0546 0x13ee126841b0822 0x3cc1fe8043045d)))) (q (q (q (w 0x1ec20c836b02fa 0xd2416940f3881e 0x8ec03680d304d6 0xf1c14281eb03ca) (w 0x100407983b10776 0x106420b83f300f6 0x5140ea841307ee 0x103c15c824d05fa)) (q (w 0x6fc152829709f6 0xa6c1de81c90396 0x107c25d84570546 0x106c208822d058e) (w 0x10142a2818480db 0xd441a680c900da 0x92417f83bd0396 0x12ec22b82a30536))) (q (q (w 0x104411682c7083e 0x48c2b0406d8836 0x140c0368505020a 0xc1417f83bd03b6) (w 0xa6c15184570492 0x106c11684bb058e 0x1222036c41f0822 0xe6425740d382be)) (q (w 0x50c0608023064a 0x10404c8043051e 0x6d40d9844508ea 0x106c0f0830f060a) (w 0xa6c0ee81d907ca 0x7cc050806d083e 0x106c10e83090822 0x107c0d981b503b2)))))))) (q (q (q (q (q (q (q (w 0x8b42bf404180da 0x6f412a852f0822 0x104063806d03da 0x7424a40f3883e) (w 0x6841e680bd07fa 0x24c041849b080a 0x19417d82550832 0x107c12e83570312)) (q (w 0x4b41fe401d80f2 0x3cc10d801c8127 0x19412a83050a5e 0x1b40638461037a) (w 0x7b40f1841f0082 0x7620d81f103e6 0x1344164851f07f1 0x106c208822d0536))) (q (q (w 0x15da00ec41f003a 0x107420082a7047e 0x26c02f833d028a 0x97c20683ef0132) (w 0xf41fc827b04aa 0x74207806d04e6 0x87c06484cf09a2 0xf6208822d0082)) (q (w 0x17e035851904d1 0x74a01ec03d0835 0x104420d8205045a 0x7bc25f841a80cb) (w 0x26e01e806d083e 0x32420f841500ca 0x19601e801d0082 0x2f603d80a107e5)))) (q (q (q (w 0x3ce20f818706ad 0x101411f80bd08e1 0x48e18c80f3049a 0x48c096c33d0839) (w 0xc41168221037e 0x103c0048033005a 0x96c04d81f90836 0x3240dd81b704ba)) (q (w 0x78c00e806d04e6 0x762088065007a 0x10403680c904f5 0x7620880a5003a) (w 0xc608280330119 0xce068814907ad 0x48201ec01d0815 0xabc208404188a6))) (q (q (w 0x1b62b583ee80cb 0xe2c20082a702cd 0x70c036826b0762 0x154c0a2833d082e) (w 0xf412a825d04e6 0x107c0dd81b7097e 0x2362088277081a 0x3cc16c8005039d)) (q (w 0x3b4170831501c2 0x137c1768543082e 0xd5c17d83050326 0x1e405e840506c6) (w 0xea413783b3050e 0x9740d98273075a 0x106401e81e700ca 0x23420e823f016a))))) (q (q (q (q (w 0xaec2078277081a 0x6dc12a81bb097e 0x104420f801d04b6 0xf4036850e807b) (w 0x10741398277081a 0x12fc15d840f011a 0x107c00e825b04aa 0xf60db81bb0822)) (q (w 0xa02046c29b09f1 0xbec1d98363052e 0x140426f823f0752 0x1034046840f03ce) (w 0x9cc20f84c3082e 0x106400e840b0822 0x32615184f68137 0xec41c581690801))) (q (q (w 0x334153806d0a1e 0x103404682d9081e 0x130c05a81e103b2 0x32425f809b037a) (w 0x9cc00e841f018e 0x236208841d007a 0x9ea04dc1490999 0x784046803d067e)) (q (w 0x116a070c065061e 0xcf420b40f38386 0x102c13980f3020b 0x130c2068401003a) (w 0xfbc208808d018e 0x107c070830307fa 0x48e05284e881e7 0x48c079812f08e9)))) (q (q (q (w 0xf40de801d07fa 0x31c20f80e10606 0x7a400f40f38822 0x7422f8215044e) (w 0x119a00fc4090826 0x1254255807380e6 0xfcc066801f006e 0xe2c1d2816907de)) (q (w 0xec41d680ad06da 0x1b41f48267099a 0x105c0e18401054e 0x64c0cf8239067a) (w 0xccc28583570aa6 0x4ec23a81370a86 0x6f420681e101e6 0x38418283030986))) (q (q (w 0x107c01e82730832 0x234063801d0816 0x444005401f8822 0xadc27182e106b2) (w 0xe7c17f844f0aea 0xf4032801f09de 0x7e04680c7083e 0xbf201ec33d0119)) (q (w 0x9ac28883b109e2 0x103c20082a700da 0xd34187408d881a 0xae420b81c3011a) (w 0x106420681e7007a 0x9e427781e1081e 0x7c14b84570536 0x107c032840b018e)))))) (q (q (q (q (q (w 0x106c2088273003a 0xf626d8266803f 0x5aa032c45d04d9 0xa641cd40e18292) (w 0x48e14b855a81e7 0x33c08481470551 0x15bc0fd82e9063a 0xf9c07a83c10ab6)) (q (w 0xcbc1d083a30766 0x7420f8353073a 0xfdc18c827d003e 0x33e20c82b503ce) (w 0x156c11984e5076d 0x107c067829708ae 0x33e20c82b50836 0x15bc08481550315))) (q (q (w 0x7fc04881670a1a 0xedc1b7838b04de 0xd414c855b0776 0xd6c0d7839504ea) (w 0xfe4153802506c2 0x9c4034806f00e2 0x740df81c50382 0xc6413e81ab0472)) (q (w 0x104c2008243047a 0xfa405083f307ee 0x79c00f8411014a 0x48c1ce40258832) (w 0xba41e783a70772 0xad401280cf05f6 0x105c200841903ce 0x137400f80c70682)))) (q (q (q (w 0x5c418c84110192 0x107c00e841b04fa 0x1374100810a804b 0x7420f82ff05ea) (w 0x8fc012840c806b 0xbbc07684ec804b 0x3440b4838704de 0x1c41fc851307fa)) (q (w 0x1a6200806900de 0xf4c10a82fb07a9 0x6fc2a681d1006e 0xad40348271013a) (w 0xa9c20b80350832 0x2f4202834102e2 0x74208840d014a 0xc6413e841b003e))) (q (q (w 0x9413f803580f2 0xd9a012c239047e 0x1a620082a700da 0xf141d7821704d5) (w 0x56c17e82b3059e 0x4cc2a1833306aa 0xb6c171836707fa 0xc3c20082a700da)) (q (w 0x12d420684170386 0x1842ab8457067e 0x7c063841d09b2 0x106c0128411083e) (w 0x3b403c849880df 0x854176855b006e 0xe241d2826f0772 0x154c0a28167070e))))) (q (q (q (q (w 0x79c17d8297069a 0x144285806680e3 0x14619882630aa6 0x1b40e180710aae) (w 0xcf420b8401054e 0x104400f80c70142 0x107c20d82ff0832 0xa84028406784ca)) (q (w 0x2341a4806880a3 0x79c13e82cd0572 0x7c2ab82970832 0x99406384110836) (w 0xd3403383fd020a 0xbfc13280510aae 0x7c208841d0142 0x94063841f00de))) (q (q (w 0x412028c41b0472 0x9420e80510386 0x14419f840c80a3 0x11ca012c025083a) (w 0x14a4251854b05ae 0x14740d0810d017e 0x80415d82ff09c6 0xa3424d85570562)) (q (w 0x31c20780a10536 0x7c00e841f0822 0x106c11c802500a3 0x19e0f384ca804b) (w 0x64c20281490801 0xc3c29682e30a86 0xba419082fb06aa 0x9bc20f841b056a)))) (q (q (q (w 0xa041da847b076e 0x12da034c02503ce 0x9b40b4806f837e 0x1c620082a700da) (w 0x105c16f8341081a 0xed41c583ab00d2 0x2d40f382810776 0x115c15684d70832)) (q (w 0x31c012801d052e 0xc64208841f0836 0xeac0384069881e 0x141c1f4407186ca) (w 0xe8c176821101da 0x29401280710796 0xd04206408d8822 0x2760f3808d0123))) (q (q (w 0x9c05e80f30001 0x13c0d381c50382 0x8441438281015a 0xe9c1dc8321041e) (w 0xf2c1e782c308f6 0x105c15a82e90966 0x2d417d81e7013a 0xc2c18682530832)) (q (w 0x155c2528353044a 0x31c01280690562 0x107c00f841b0822 0xa1a000c40f0632) (w 0x9641128373006a 0x58c15883a50772 0xbec14b83db07ba 0xad425980670636))))))) (q (q (q (q (q (q (w 0x127c26e841903ce 0x9400f801d059a 0x106c20883190192 0x4197840f083e) (w 0xff401c8210804f 0x1c409b83a307d2 0x6542a182e10622 0x9401a80bd080a)) (q (w 0x104420f841b014a 0x10640f38319016a 0xb84038840c806b 0x107c0ca85430682) (w 0xa1c18f83b5080a 0x9400d8189006a 0x9c20b8401065e 0x10640f38319016a))) (q (q (w 0x9641198225081e 0x31c20d8061066a 0xd620f80010822 0xbec185830d0119) (w 0x2d40138417006a 0x103c20c81e70632 0x105c048841b044a 0x12d422b4035804e)) (q (w 0xfa2027c2b1069a 0x4bc07683fd0852 0x7d41fd82f908d2 0x5141808085016e) (w 0x1b42868167080a 0xe041c58341081a 0x1374159831b07be 0x18401a833505fe)))) (q (q (q (w 0x1004153804f055a 0x9400e8027082e 0x32400f80c7014a 0x107c20d84110632) (w 0xf2000c001065e 0xad40e1848d0692 0x3b408c8092804f 0xb541758037019a)) (q (w 0xe94220826f0a7a 0xd1413340358386 0xad40138035075a 0x1012013c0250386) (w 0xa4427080790786 0x100403881e3071e 0xc340138417011a 0x106405a82fb0616))) (q (q (w 0x12941a9840d0312 0x89412c8245098a 0xa6c02882b10aae 0x9418c800104fa) (w 0x107c00f841b018e 0x9e09680018822 0xdcc03681c300c9 0x91c19f840f081a)) (q (w 0x741588557044a 0x7c20d80c7004a 0x105c000841d0822 0x144201ac0270832) (w 0x79c20681c300da 0xa5c14d840f067e 0x107c0128419006a 0x105c000841d0822))))) (q (q (q (q (w 0xebc23e4035804e 0x10340e182cf078a 0xb6c26e833f0566 0x155c27f829b0546) (w 0x105c01a82ff09b2 0x74000841d004e 0x7c20d80c7004a 0x40a000c411083e)) (q (w 0x4205401f8062 0x11840414001803a 0xbfc00d401d837a 0x9e14b8282804b) (w 0xa2018c2e10629 0xd607c818f0262 0x200cc019039d 0x1740a9403d814e))) (q (q (w 0x34c0878540809f 0xc5410c82d880a3 0x75c00c405d8256 0x354018812b05b2) (w 0x494110401985c2 0x11dc249406185b2 0x19e2af800080cb 0x1a608a83510579)) (q (w 0x10d4182813d08e5 0xcf405f80010872 0x10e419c843480db 0x1432038c06d0002) (w 0x151a041c26b06d2 0xcac15c855d05e2 0x108a042c33d0646 0x2360d481ad05d2)))) (q (q (q (w 0xb7423084430949 0x3a422740918456 0x3b408340938aea 0x1fe0cb807e813b) (w 0x82a016c02d01fd 0x135420340a18876 0x38c241800a814b 0x87c089801a8017)) (q (w 0xa7c27940ad887a 0x2f616e8314816f 0x282063c29f09ed 0x118c00d40a18ad2) (w 0x6609b80188037 0x146062819500a1 0x16a056c4630159 0x6440c184bd010a))) (q (q (w 0xd64182802e80b7 0xbc23b8376810b 0xbb41e481208193 0x3a60cc8514819f) (w 0x3ce0c884630895 0x8da007c50b001d 0xc54181823103ae 0xffc10840f98622)) (q (w 0xa44127829481ff 0x4160f382108207 0x692084c13f0061 0x634293410b81c6) (w 0x43e012844e821b 0x26a08ac2dd0371 0x2bc175409b847e 0x148405440ab8156)))))) (q (q (q (q (q (w 0x4dc02e40a98256 0x9202ec2e101aa 0x6c1894025872e 0x39409340af89ce) (w 0x942ba40e5817e 0x46601e8436804b 0xdac29b4123867a 0x62092c1490716)) (q (w 0x5cc183805d0682 0x119200cc0b500a2 0xfe04c803f029a 0x5fc079833300b5) (w 0x644231800b01c6 0x2c01f812a8017 0x69401a802901f6 0xccc2a8400b8322))) (q (q (w 0x4d409880f3021a 0x2e0c8800b0272 0xa605381390869 0x20409580d90a69) (w 0x3ec00c84830132 0xa40d280d301fa 0x2c1a181910016 0x29c24984348017)) (q (w 0xa606280bf02e6 0xd6199814b00b5 0x93401fc4b90805 0x121a02ec0a700b7) (w 0x5140778447008e 0x4fc012802f0866 0x841a1803501e6 0x28c1fa83ed00c6)))) (q (q (q (w 0x2c0c88463013e 0x108421684310052 0x100c0b7807700ea 0x9ac134804b0022) (w 0xd7c1d7807500ee 0x5a41c3838906fa 0x14e420183f102de 0x29c058857107fa)) (q (w 0x4602e800b049a 0x86044808b0205 0xebc13581bf0aa9 0xbc0a281670712) (w 0x9c1f0404787f6 0x5140c1802f00f2 0x8fc1c583b302ce 0x15b421583b10752))) (q (q (w 0x2c0c8824d0916 0x464058855f0052 0xbcc2ae4027806a 0x14fc010815d003e) (w 0x64401a8027098e 0x11a00fc0290016 0xb840d2816d01c6 0x93400f80f3027e)) (q (w 0x157c014800b0322 0x93425c80b10022 0x462b880a70abe 0x26a00fc03d0865) (w 0x45c052402180d6 0xa62b88000804f 0xee408f855b07d5 0xb541e383c50702))))) (q (q (q (q (w 0x34415a8271037e 0x2b4218825b084e 0x464065834108da 0xcfc0ae82970ace) (w 0x4fc09e80f3001e 0x7c0148067025e 0x118c2a380a300fe 0x1e400881910a7e)) (q (w 0x10e40fe80970132 0xf4000802701da 0x152419f80d2801f 0x10e40c88011001e) (w 0x401e802701da 0x7e1c9816a801f 0xdec1b2848b02c9 0x9e201812f0236))) (q (q (w 0x9c06883410861 0x16c0078403028a 0x8d4047817c804f 0xe0c1af845500ea) (w 0xfc405881670712 0x101c04f848b07ea 0x10e420181450022 0x9c000800f0866)) (q (w 0x2ec06884310682 0x5140078403004e 0xb2c2bd4027825e 0x9e01e8026806b) (w 0x5640a880510165 0x10c427e8486808f 0x9ac15981bf05b2 0xbec13783af05d6)))) (q (q (q (w 0x59c18883870712 0x2c403580eb01c6 0x5b420183f102e6 0x1542268059049a) (w 0x45c023833f0022 0x6940ac8145001e 0x10d421980270002 0x10e2013c001014e)) (q (w 0x9e0138047807a 0x12e16983bf05d9 0x10c4068801f0719 0x5dc1c78365067a) (w 0x544201840700b2 0x6240a28191029e 0x10cc21c800102b6 0x7e0078027007a))) (q (q (w 0x6f40cc833506ad 0x41828303000e 0x444003402788b2 0x1461ac8313087e) (w 0x3a418a80b500c1 0x9c00382df0392 0x40848051060a 0xbac15a811880ab)) (q (w 0x14400382fb01d2 0x146000813f027a 0xbec1698329019d 0x14418a831305b6) (w 0xde41bd83e70782 0x15421880d10242 0x11c2018433001e 0x1a028c03d084e))))))))) (q (q (q (q (q (q (q (w 0x9c0008509087e 0x78c0df804a80b3 0x14401b821f0442 0xb6c17d843101a2) (w 0x3c18a83130212 0xf421384030866 0xd4a025c001027e 0x6241ae81190662)) (q (w 0x6942188539080e 0x3ac170830b0a92 0x409f840305b6 0x2c411c805e80a3) (w 0x46419f8553049a 0x6441a78407095a 0x11c2018433003e 0xbec01e83f10002))) (q (q (w 0xcc4256811880b7 0x16c0178357080e 0x7c08b84310a72 0x100c1f8816f017e) (w 0x6f4028831105f6 0x12c115822908b2 0x109c00780470866 0x16e000813f007a)) (q (w 0x88c2aa80d70045 0x20c21581bf003a 0x2c403584070136 0xd0408c824d0022) (w 0x5bc028805b067a 0xfc42018433001e 0x11c22c8001037a 0x109c025822b0452)))) (q (q (q (w 0x154218401d807a 0x464197822b07b2 0x3a41ab82fb004e 0x1c40038199087e) (w 0x402384030866 0x8e00e803d084e 0xb940d981db0229 0x1ac0b7809a8097)) (q (w 0x93420183f10162 0x66c0cc800680a3 0x8c20340558002 0x45c00e8055010a) (w 0x76023803d003e 0x5c256804b08fd 0x100c219816f085e 0xc640ba83f1084e))) (q (q (w 0x5e1a0803d0862 0x88423c8037091d 0x71c06882b50ace 0xb740de8431093a) (w 0xa7406384630682 0x74219800f002e 0x52418c842700aa 0x5e023803d0806)) (q (w 0x36c16c402386ea 0x6f40e682df0392 0xa7405b846305ba 0x5c01180510856) (w 0x109c08b8319016a 0x11c01e8055003a 0x111c2548168802f 0x9a41d883810716))))) (q (q (q (q (w 0x1c19985250472 0x2c403680d100d6 0xcf419f8431049a 0x154201801f001e) (w 0xf402383f10002 0x5c06484068047 0x7c08b80230232 0x11c000803d00aa)) (q (w 0x7240308314802f 0xa7423082dd05be 0x419f80108047 0x3ac12b80bc806f) (w 0x1a41a681a50a4a 0x12e000813f0186 0xb7413082570a49 0xcfc19e804b0626))) (q (q (w 0x12e000813f0186 0x3440c4835d080d 0x3ac218801b0a92 0x142418984e705b6) (w 0x409f84030992 0x2c4010842a80a3 0x10c41a08023049a 0x5b420384ad07e2)) (q (w 0xbec03481a5005e 0x2fc201843300a2 0x464000813f0186 0x7400b804b016a) (w 0x7c023803d084e 0x150200bc117001e 0x14f200ec0c10632 0xcfc1bf824d074e)))) (q (q (q (w 0x8c41f680390242 0x6940758317044a 0x4641ac835504c2 0x34409f80c3003a) (w 0x420185090862 0x78c125842a803b 0x8440828079049a 0x11541d3817b0a7a)) (q (w 0xe4090837906fe 0x344112823107da 0x28c1f640218806 0x5241c680238072) (w 0x12e000840301a2 0x84028c0a30511 0x83402581190626 0x1424218813f0186))) (q (q (w 0x740c884070312 0x11c00780170866 0x8c000401d8002 0x8e405884f48043) (w 0x1f4120853c8097 0xf041d3833f049a 0x84090837b06fe 0x34409f8017001e)) (q (w 0x10c202dc0010806 0xbb202dc05b067a 0x1bc109405d81fe 0xc41128023071a) (w 0xbac15a843105c2 0x5dc1c883a504de 0x6240c884070292 0x8e000813f0806)))))) (q (q (q (q (q (w 0x17e000810b0aa9 0x30c106805101f1 0xbaa028c001027e 0x34415a81210792) (w 0xc4028805e80c3 0x84030843105c2 0x16c08c80b50046 0x3c09f801d05f6)) (q (w 0x11c2018433002e 0x1184013401d8002 0x6e02a84630036 0x101c0b681490909) (w 0xd040668011034a 0x100c03084310aaa 0x10ac00d81d700aa 0x3c112805d03ce))) (q (q (w 0x740008433002e 0x10429e4023808e 0x93419e843101a2 0x44c0118119067e) (w 0x5c00782250806 0xfc07084068047 0xb641268011019a 0x2d403084310682)) (q (w 0xdec19983650232 0x4bc09e811d000e 0x100c0118355015e 0x10ac00d81d700aa) (w 0x3c112805d03ce 0x740008433002e 0x10ac00d81df008e 0x3c112805d03ce)))) (q (q (q (w 0x11c00e8433002e 0xccc025832c8037 0x1f416d84eb000e 0xeac1e0833f049a) (w 0x184090811906f6 0x3c15c843101a2 0x100c2198017003e 0x6c0238001003a)) (q (w 0x2402b80448047 0x1e414a8103000a 0x101c08c814902fa 0xd042158011067a) (w 0xf9c17681e303ce 0x4bc08e837908aa 0x45c16f83150282 0x10cc00b820d001e))) (q (q (w 0x6c02380010806 0x8fc14040098046 0xd04013824d052e 0xee408e812f0626) (w 0xbb41e883cf0702 0xce402c402783ce 0xc64013842b08c2 0x11c2198017001e)) (q (w 0xb1c004801d0002 0x8c091801b0046 0x8fc1a0824c8013 0x4641ac82970502) (w 0x145c2b2842b03ce 0x4f40038433096a 0x101a00dc00100aa 0xd54197802f0066))))) (q (q (q (q (w 0x45c00d8431056a 0xecc2018433003e 0x3c097811d06f2 0x4f400385170232) (w 0x5c010800905f6 0x11c000801d00aa 0x52401784068037 0xb9c1aa832f063a)) (q (w 0x46400d8225020e 0x1c1bc80f50a2e 0x45c097813d023a 0x100c219801f001e) (w 0x154010800905f6 0x40238017003a 0xd542998006801f 0xc6400080550672))) (q (q (w 0x145c03280068037 0xbec007801b0232 0x7402a80210012 0xf400b8001008e) (w 0x78c04e40098052 0x42007c2f505ee 0x114200bc0010682 0x43c0de820305ae)) (q (w 0x118c1ac855904c2 0x10d42be805505fe 0xf421c80010012 0xe041d285788037) (w 0x89409783df07b6 0xcdc2138021096a 0xd64130801b05be 0x9409e80070a2e)))) (q (q (q (w 0x1542ac82ff08c6 0x10e400080090afa 0x101a00ec03d086a 0x100c18e8149002e) (w 0x145c08c8559065e 0x118c012813d000e 0xbfc000857d00aa 0xf421a80090872)) (q (w 0xacc0074017803a 0x8942138021002e 0x6c16f84b5066e 0x4f413080070a2e) (w 0xd640128559025e 0x42be805508c6 0x10d4004843905fe 0xa14215400f807a))) (q (q (w 0x11941d980790516 0x111c01a810106f2 0xa5c097813d027e 0x118c1ac80250ab2) (w 0xbfc0008403022e 0x128c076800f0862 0x10e421a845103c6 0x109200bc009007a)) (q (w 0x45c00080170322 0xf421c84350012 0x6e01e83f4802f 0x1ec0bd84d30509) (w 0xb1414b84c10856 0x62424f8037080e 0xee41e3836b027e 0x132416d82d1078a))))))) (q (q (q (q (q (w 0x10d400482ff06e2 0x5c159840301a2 0x67400d800f0862 0x6e000803d0872) (w 0x14c401c852b05f1 0x8c416e83ed084e 0xe0400d84a50662 0xe5c16d82d1078e)) (q (w 0xdc409f80930992 0x10d4004843905fe 0xf4201843101a2 0x127c16282b30002) (w 0x129a00dc00f002e 0x127c00d80250a2e 0xbfc0078017058a 0x2401e84350872))) (q (q (w 0x4e405740098002 0x400483fd086a 0x101c04d8118801f 0x44058855300d6) (w 0xfc40008403049a 0x118412b842b0682 0x5b42b48025037a 0x5841c283030272)) (q (w 0x4182800708d6 0x3c21a800907fa 0x404f81b08023 0x8e40398480802f) (w 0x5240018087099a 0x464203802b00d6 0xcf4263824d0162 0xc5411580170682)))) (q (q (q (w 0x94201801105be 0x11ac0b681390ad2 0xc1400383f1070a 0x241fe8001001e) (w 0x11ac0b08357086a 0x40078305000e 0xe21a800907fa 0x241fe800d0055)) (q (w 0x37400a83e2801b 0x241fe80010272 0x4404c80a88023 0x12f412880950142) (w 0x34005803708ca 0x1c1c281610006 0x4e42b4802508d6 0xc1400483fd0002))) (q (q (w 0xa22001c435001e 0x13c13882c10432 0x153c232800500a6 0x2c23580a10132) (w 0x4e418a8049006e 0x16000800907fa 0xd5c19d80430511 0x39c00c8049000a)) (q (w 0x3ac0718037062a 0x9400180c10556 0x10d409c846b0ad2 0xf4000800907fa) (w 0xa8c10384348007 0x10d402184a0800b 0x14053800907fa 0x1600183510002))))) (q (q (q (q (w 0x1c21a84490a95 0x400181990336 0x29c003c00907fa 0x40518001000a) (w 0xbd41918118800b 0x10ac016807b063e 0xc0c884070312 0x10d417f80010806)) (q (w 0xc9c063400b865e 0x2c04882370a62 0x10d417f84a508b2 0x15cc11b400b8092) (w 0xbfc2ba84f7093e 0x2c1fa400d872e 0x124006833f049a 0x10d42ba83970afa))) (q (q (w 0x1164258819d000e 0x241fe819b000a 0x29c00080030332 0x400181a30002) (w 0x40d18002800b 0x1340ab80b8800f 0xafc00980f701e2 0x2ac0468321063a)) (q (w 0x11ec24b82d505d6 0xe441c7844104de 0x6241e1817908de 0x52406682fb01be) (w 0x3542188433056a 0x10d407283110056 0x1c00280010322 0xc02a800907fa)))) (q (q (q (w 0xd2c24b400b807a 0xd1c18e400d8882 0x3615a800d07b6 0x9fc11c82930855) (w 0xf7c174832103c6 0x1e4006812507a2 0x6240a482b50016 0x33403482fb0866)) (q (w 0xc4401580d50862 0x40c8843501ca 0x241fe8007000a 0x2e01e800300aa) (w 0x6040fb803b0251 0x10ac29d82910456 0x1a42b4807900f6 0x2c08c83150412))) (q (q (w 0x10d402a80e50622 0x1400483fd000e 0x67401e83f50322 0x1242006c0010006) (w 0x8e413483b10716 0x1ac2378145065a 0xd3c0c483f10162 0xc440158563019a)) (q (w 0x6640c8805501ca 0x14001819b000e 0x2c08c833f049a 0x241fe803d086a) (w 0x42af800d0002 0x140538406800b 0x11c00080030322 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1637384 : (runProg 5 (evenMask 217) (s1637384,get4 s1637384 0) p1637384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h31 h55 h59 h60 h61 h64 h76 h79 h80 h91 h95 h97 h111 h123 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1637384 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1932 98),(R (R Z4035 u32 32) u91 91),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z656 79),(R (R Z2297 u47 47) u61 61),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1070,Z2788,Z1070,Z1070⟩,⟨(R (R Z1495 u95 95) u125 125),Z3543,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z158,(R (R Z2009 u111 111) u119 119),(R Z4085 u48 48),Z158⟩,⟨(R u80 (R u79 Z807 79) 80),Z2367,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2938 u59 59) u61 61),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1547,Z3682,Z1547,Z1547⟩⟩,⟨⟨(R u79 Z344 79),Z2077,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u82 Z907 82),(R u34 (R u18 Z2560 18) 34),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1228,(R u127 (R u123 Z3061 123) 127),Z1228,Z1228⟩,⟨Z1752,Z3787,Z1752,Z1752⟩⟩,⟨⟨Z460,(R u98 Z2160 98),Z460,Z460⟩,⟨(R u82 Z997 82),Z2680,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),Z3327,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1839 98),Z3854,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1943 98),(R Z4065 u32 32),(R u65 Z28 65)⟩,⟨(R u79 Z660 79),Z2309,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u18 Z1083 18),Z2804,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1500,Z3578,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z231 65),Z2040,(R Z4115 u48 48),(R u65 Z231 65)⟩,⟨(R u80 (R Z829 u76 76) 80),Z2375,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2948,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3718,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u80 Z388 80),Z2097,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u82 Z914 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1248,(R u64 (R u60 Z3088 60) 64),Z1248,Z1248⟩,⟨Z1778,Z3803,Z1778,Z1778⟩⟩,⟨⟨Z512,(R (R Z2193 u47 47) u59 59),Z512,Z512⟩,⟨(R u82 Z1009 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3337,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1868,(R Z3903 u32 32),Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1982 u47 47) u55 55),(R (R Z4070 u32 32) u48 48),(R u1 Z92 1)⟩,⟨(R Z695 u16 16),(R (R Z2326 u111 111) u125 125),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u82 Z1113 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1530,Z3594,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z238 65),Z2053,(R Z4135 u48 48),(R u65 Z238 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2482 u111 111) u128 128),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1210,Z2997,Z1210,Z1210⟩,⟨(R u98 Z1735 98),Z3724,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2115 u97 97),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z935,(R (R Z2616 u55 55) u59 59),Z935,Z935⟩,⟨(R Z1283 u91 91),Z3223,(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨(R Z1795 u97 97),Z3809,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u79 Z556 79),(R Z2218 u111 111),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1032,Z2733,Z1032,Z1032⟩,⟨(R u60 Z1414 60),Z3445,(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨Z1892,(R (R Z3931 u48 48) u76 76),Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1991,(R Z4074 u32 32),(R u65 Z127 65)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2338,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1141,Z2912,Z1141,Z1141⟩,⟨Z1539,Z3620,Z1539,Z1539⟩⟩,⟨⟨Z310,Z2064,(R (R Z4140 u48 48) u62 62),Z310⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2537 u97 97),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1217,(R Z3013 u124 124),Z1217,Z1217⟩,⟨(R u98 Z1740 98),Z3739,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z962,(R Z2643 u119 119),Z962,Z962⟩,⟨(R u82 Z1316 82),(R (R Z3227 u125 125) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1827 98),Z3837,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z618,Z2254,Z618,Z618⟩,⟨Z1051,(R (R Z2750 u119 119) u125 125),Z1051,Z1051⟩,⟨(R (R Z1470 u31 31) u61 61),Z3538,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z1903 u97 97),(R Z3988 u32 32),(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1936 98),(R (R Z4041 u48 48) u91 91),(R u65 Z24 65)⟩,⟨(R u79 Z657 79),(R (R Z2299 u47 47) u61 61),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1071,Z2793,Z1071,Z1071⟩,⟨(R (R Z1496 u95 95) u125 125),Z3574,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z159,(R (R Z2010 u111 111) u119 119),Z4093,Z159⟩,⟨(R u80 (R u79 Z811 79) 80),Z2369,(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1158,(R u123 Z2940 123),Z1158,Z1158⟩,⟨(R u80 Z1646 80),Z3683,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨(R u79 Z346 79),Z2083,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z909 82),(R u34 (R u18 Z2561 18) 34),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1229,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z1229,Z1229⟩,⟨Z1763,Z3789,Z1763,Z1763⟩⟩,⟨⟨Z471,Z2166,Z471,Z471⟩,⟨(R u82 Z998 82),Z2692,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),Z3328,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1852,Z3861,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1948 98),(R Z4067 u32 32),(R u65 Z29 65)⟩,⟨Z663,Z2311,Z663,Z663⟩,⟨(R u82 Z1103 82),Z2897,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1522 u32 32) u62 62),Z3579,(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z2043,(R Z4124 u48 48),(R u65 Z232 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2377,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 Z2953 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3719,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u1 Z415 1),Z2102,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2587 82) 98),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1268,(R u64 (R u60 Z3089 60) 64),Z1268,Z1268⟩,⟨Z1779,Z3805,Z1779,Z1779⟩⟩,⟨⟨Z522,(R (R Z2195 u47 47) u59 59),Z522,Z522⟩,⟨(R u82 Z1011 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3339,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1872,Z3908,Z1872,Z1872⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1983 u47 47) u55 55),(R Z4071 u32 32),(R u1 Z103 1)⟩,⟨(R u80 Z700 80),(R Z2327 u125 125),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u82 Z1115 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1533,Z3596,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z239 65),Z2054,(R Z4136 u48 48),(R u65 Z239 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2488,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,Z2998,Z1212,Z1212⟩,⟨(R u98 Z1736 98),Z3735,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2117,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z937,(R (R Z2619 u55 55) u59 59),Z937,Z937⟩,⟨(R Z1285 u91 91),(R (R Z3224 u125 125) u128 128),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨(R Z1796 u97 97),Z3817,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z2223,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1038,Z2736,Z1038,Z1038⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),Z3458,(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩,⟨Z1893,(R Z3946 u32 32),Z1893,Z1893⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1997,(R (R Z4075 u32 32) u56 56),(R u65 Z128 65)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2358,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2933 u59 59) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1541,Z3632,Z1541,Z1541⟩⟩,⟨⟨(R u79 Z340 79),Z2065,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 Z901 82),(R Z2538 u97 97),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1218,(R Z3015 u124 124),Z1218,Z1218⟩,⟨(R u98 Z1742 98),Z3741,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2154 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z964 u91 91),Z2647,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u82 Z1319 82),Z3317,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1828 98),Z3839,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z628,(R (R Z2273 u76 76) u124 124),Z628,Z628⟩,⟨Z1063,Z2753,Z1063,Z1063⟩,⟨(R (R Z1471 u31 31) u61 61),Z3539,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u34 Z1910 34),(R Z4000 u48 48),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1937 98),(R Z4050 u32 32),(R u65 Z25 65)⟩,⟨(R u79 Z658 79),(R (R Z2300 u47 47) u61 61),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1072,Z2794,Z1072,Z1072⟩,⟨(R (R Z1497 u95 95) u125 125),Z3575,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z194,Z2011,Z4104,Z194⟩,⟨(R u80 (R u79 Z812 79) 80),Z2371,(R u80 (R u79 Z812 79) 80),(R u80 (R u79 Z812 79) 80)⟩,⟨Z1161,(R u123 Z2941 123),Z1161,Z1161⟩,⟨(R (R Z1654 u95 95) u128 128),Z3684,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z349,Z2091,Z349,Z349⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2577 82) 98),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1235,(R u64 (R u60 Z3083 60) 64),Z1235,Z1235⟩,⟨Z1765,Z3791,Z1765,Z1765⟩⟩,⟨⟨Z472,Z2170,Z472,Z472⟩,⟨(R u82 Z1000 82),(R Z2697 u124 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3333,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1860,Z3866,Z1860,Z1860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1958,(R Z4068 u32 32),(R u65 Z31 65)⟩,⟨Z664,(R (R Z2323 u111 111) u125 125),Z664,Z664⟩,⟨(R u82 Z1107 82),Z2901,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1527,Z3591,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z233 65),Z2045,(R Z4133 u48 48),(R u65 Z233 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u80 Z2476 80),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2963 u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3721,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2112 u97 97),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z917,Z2594,Z917,Z917⟩,⟨Z1280,Z3220,Z1280,Z1280⟩,⟨Z1791,Z3806,Z1791,Z1791⟩⟩,⟨⟨Z532,(R (R Z2196 u47 47) u59 59),Z532,Z532⟩,⟨Z1023,(R (R Z2724 u55 55) u61 61),Z1023,Z1023⟩,⟨Z1394,Z3437,Z1394,Z1394⟩,⟨Z1880,(R Z3909 u48 48),Z1880,Z1880⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1984 u47 47) u55 55),(R Z4072 u32 32),(R u65 Z125 65)⟩,⟨(R u80 Z701 80),(R (R Z2328 u111 111) u125 125),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u82 Z1120 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1535,Z3598,Z1535,Z1535⟩⟩,⟨⟨Z262,Z2056,(R (R Z4137 u48 48) u56 56),Z262⟩,⟨(R u82 (R u65 Z864 65) 82),Z2499,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1213,Z3010,Z1213,Z1213⟩,⟨(R u98 Z1737 98),Z3737,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2145 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z950,(R (R Z2620 u55 55) u59 59),Z950,Z950⟩,⟨(R u18 Z1293 18),(R (R Z3225 u125 125) u128 128),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1799,Z3830,Z1799,Z1799⟩⟩,⟨⟨(R Z588 u16 16),(R u60 Z2233 60),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1039,(R (R Z2747 u119 119) u125 125),Z1039,Z1039⟩,⟨Z1447,Z3488,Z1447,Z1447⟩,⟨(R Z1900 u97 97),(R Z3952 u48 48),(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2005 u111 111) u119 119),(R Z4076 u32 32),(R u65 Z130 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2361,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2934 u59 59) u61 61),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1542,Z3641,Z1542,Z1542⟩⟩,⟨⟨(R u79 Z341 79),Z2070,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u82 Z903 82),(R Z2539 u97 97),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1223,(R u127 (R u123 Z3055 123) 127),Z1223,Z1223⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3763,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2157 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z967 u91 91),(R u60 Z2656 60),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u82 Z1323 82),Z3318,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1836 98),Z3840,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R Z639 u15 15),Z2276,(R Z639 u15 15),(R Z639 u15 15)⟩,⟨Z1064,(R (R Z2779 u56 56) u62 62),Z1064,Z1064⟩,⟨(R (R Z1473 u31 31) u61 61),Z3540,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u34 Z1922 34),(R Z4019 u32 32),(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1942 98),(R Z4056 u48 48),(R u65 Z26 65)⟩,⟨(R u79 Z659 79),(R (R Z2302 u47 47) u61 61),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1074,Z2802,Z1074,Z1074⟩,⟨(R (R Z1499 u95 95) u125 125),Z3577,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z205 1),Z2015,(R Z4105 u48 48),(R u1 Z205 1)⟩,⟨(R u80 (R u79 Z813 79) 80),Z2374,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2946,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3686,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z359,Z2096,Z359,Z359⟩,⟨(R u82 Z912 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1239,(R u64 (R u60 Z3084 60) 64),Z1239,Z1239⟩,⟨Z1777,Z3792,Z1777,Z1777⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R (R Z2191 u47 47) u59 59),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u82 Z1007 82),Z2706,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3335,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1866,Z3875,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1979 u47 47) u55 55),(R Z4069 u32 32),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z677,(R (R Z2325 u111 111) u125 125),Z677,Z677⟩,⟨(R u82 Z1109 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1528,Z3593,Z1528,Z1528⟩⟩,⟨⟨(R u65 Z237 65),Z2051,(R Z4134 u48 48),(R u65 Z237 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u80 Z2479 80),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2965,Z1182,Z1182⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3722,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u1 Z423 1),(R Z2114 u97 97),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z926,(R (R Z2615 u55 55) u59 59),Z926,Z926⟩,⟨(R Z1282 u91 91),Z3221,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z1794 u97 97),Z3808,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u79 Z551 79),(R u123 Z2210 123),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1027,(R (R Z2726 u55 55) u61 61),Z1027,Z1027⟩,⟨(R u60 Z1404 60),Z3439,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z1881,(R (R Z3925 u32 32) u76 76),Z1881,Z1881⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1988,(R Z4073 u32 32),(R u65 Z126 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2329,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1129,(R Z2911 u128 128),Z1129,Z1129⟩,⟨Z1536,Z3613,Z1536,Z1536⟩⟩,⟨⟨Z300,Z2059,(R Z4138 u48 48),Z300⟩,⟨(R u82 (R u65 Z866 65) 82),Z2525,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,(R Z3012 u124 124),Z1215,Z1215⟩,⟨(R u98 Z1739 98),Z3738,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2148 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z953,(R u123 Z2622 123),Z953,Z953⟩,⟨(R u18 Z1303 18),(R (R Z3226 u125 125) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1826 98),Z3835,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z590 u16 16),Z2250,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1043,(R (R Z2748 u119 119) u125 125),Z1043,Z1043⟩,⟨(R (R Z1469 u31 31) u61 61),Z3496,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z1901 u97 97),(R Z3987 u32 32),(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩⟩,⟨⟨⟨Z146,(R (R Z2008 u111 111) u119 119),(R (R Z4078 u32 32) u62 62),Z146⟩,⟨(R u80 (R u79 Z806 79) 80),Z2363,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2935 u59 59) u61 61),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1545,Z3675,Z1545,Z1545⟩⟩,⟨⟨(R u79 Z343 79),Z2076,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z906 82),(R u34 (R u18 Z2557 18) 34),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1226,(R u127 (R u123 Z3056 123) 127),Z1226,Z1226⟩,⟨Z1746,Z3786,Z1746,Z1746⟩⟩,⟨⟨Z455,(R u98 Z2158 98),Z455,Z455⟩,⟨Z970,Z2679,Z970,Z970⟩,⟨(R u82 Z1325 82),Z3321,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1837 98),Z3841,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u79 Z647 79),Z2294,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1069,Z2781,Z1069,Z1069⟩,⟨Z1490,Z3542,Z1490,Z1490⟩,⟨Z1929,(R Z4025 u48 48),Z1929,Z1929⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1637384 ok1637384)
