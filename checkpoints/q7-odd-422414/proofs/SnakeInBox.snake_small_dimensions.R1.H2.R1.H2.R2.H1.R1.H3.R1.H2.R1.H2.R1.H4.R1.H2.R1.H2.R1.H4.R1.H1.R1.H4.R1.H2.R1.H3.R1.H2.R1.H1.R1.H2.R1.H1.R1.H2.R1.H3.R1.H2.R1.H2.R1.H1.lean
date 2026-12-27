import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2518852 : Store4 := (node (node (node (node (node (lf 548871) (lf 4094124077) (lf 1630362445917470762) (lf 133051511095326)) (node (lf 50029859659787) (lf 129206509478091) (lf 3227907) (lf 133055537627226)) (node (lf 1368103) (lf 1744981) (lf 3211591) (lf 1368103)) (node (lf 96768768655502) (lf 121510733389981) (lf 3416479) (lf 96768768655502))) (node (node (lf 1171471) (lf 614467) (lf 7315726417) (lf 102266795671606)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 3408159) (lf 8117414155484147122316)) (node (lf 3288670247) (lf 12617996333166656897094) (lf 3391835) (lf 3288670247)) (node (lf 102816619602099) (lf 12986944728738600517712) (lf 113259361976336) (lf 102816619602099))) (node (node (lf 95668115996815) (lf 56630151012359) (lf 134706483716307) (lf 12483076154)) (node (lf 1318945) (lf 1712209) (lf 3326247) (lf 1318945)) (node (lf 90067113590792198824411146) (lf 53332287348761) (lf 3424615) (lf 90067113590792198824411146)) (node (lf 16443187381) (lf 860261) (lf 14362001432) (lf 16443187381))) (node (node (lf 30238650343447) (lf 14564270279) (lf 206715971502168) (lf 15369617486)) (node (lf 6509830161) (lf 63227757764691) (lf 3473723) (lf 6509830161)) (node (lf 12684992683) (lf 120960977617098) (lf 3539313) (lf 12684992683)) (node (lf 33539064487963) (lf 127558852821158) (lf 10469810204) (lf 33539064487963)))) (node (node (node (lf 2617368583) (lf 11658617006051033448476) (lf 129207851638955) (lf 13825064995)) (node (lf 10671595675) (lf 128656686547147) (lf 3350935) (lf 15704342624)) (node (lf 30239724199943) (lf 7852466261) (lf 3342667) (lf 30239724199943)) (node (lf 3288719401) (lf 6510338127) (lf 3441023) (lf 3288719401))) (node (node (lf 43432789794827) (lf 630851) (lf 202317388120144) (lf 119858981978166)) (node (lf 10551960966121102983190) (lf 43435743043599) (lf 3522847) (lf 10551960966121102983190)) (node (lf 11342766217) (lf 12617996332616565440534) (lf 3244381) (lf 11342766217)) (node (lf 16308936883) (lf 12986944727638820388896) (lf 9664503824) (lf 16308936883))) (node (node (lf 7674638256168252850312) (lf 98531217821732469624815622) (lf 134156727894226) (lf 13825065027)) (node (lf 2214846489) (lf 5436465225) (lf 3408175) (lf 2214846489)) (node (lf 129204361732267) (lf 6510288969) (lf 3359083) (lf 129204361732267)) (node (lf 30239992635415) (lf 1908965) (lf 1875992) (lf 30239992635415))) (node (node (lf 47830836371463) (lf 15638143177) (lf 206715971502168) (lf 119861129461846)) (node (lf 319523) (lf 12470512451469814947906) (lf 3375425) (lf 319523)) (node (lf 1433647) (lf 120410617757850) (lf 3539315) (lf 1433647)) (node (lf 1414163272303001626) (lf 1908841) (lf 95668115193886) (lf 1414163272303001626)))) (node (node (node (lf 4765048839) (lf 12685107373) (lf 129207784521898) (lf 15435874339)) (node (lf 14698127515) (lf 7315497035) (lf 3547567) (lf 15704342629)) (node (lf 88858040197222780681601030) (lf 16443416787) (lf 3539279) (lf 88858040197222780681601030)) (node (lf 401453) (lf 6376087583) (lf 9663873040) (lf 401453))) (node (node (lf 43433863536647) (lf 1745101) (lf 1990771) (lf 126456051843126)) (node (lf 88521357615255) (lf 12322848423038629232654) (lf 3195173) (lf 88521357615255)) (node (lf 15637881001) (lf 118761685926038) (lf 3490145) (lf 15637881001)) (node (lf 16308986035) (lf 106994141352965631956762658) (lf 10469212184) (lf 16308986035))) (node (node (lf 1466519) (lf 127008023109831) (lf 2007157) (lf 827459)) (node (lf 6509830175) (lf 6510223437) (lf 3359031) (lf 6509830175)) (node (lf 128655344107691) (lf 51133398278219) (lf 3539307) (lf 128655344107691)) (node (lf 1396146124410372118) (lf 57731273482279) (lf 86871887822876) (lf 1396146124410372118))) (node (node (lf 14429708439) (lf 58829174317131) (lf 1941725) (lf 126458199326806)) (node (lf 10773348927599370633250) (lf 14430150867) (lf 3522881) (lf 10773348927599370633250)) (node (lf 1360113478899417102) (lf 53332555816989) (lf 3375481) (lf 1360113478899417102)) (node (lf 103916399583387) (lf 7047274537) (lf 113260301500446) (lf 103916399583387)))) (node (node (node (lf 5033287691) (lf 21475328032) (lf 13429720636300764741676) (lf 117659421818926)) (node (lf 120409073901723) (lf 14027432139) (lf 3244303) (lf 120409073901723)) (node (lf 127005875364007) (lf 1761367) (lf 3359063) (lf 127005875364007)) (node (lf 1466419) (lf 53332555800657) (lf 95667175669776) (lf 1466419))) (node (node (lf 96217938927759) (lf 47834058006599) (lf 1666395641519816786) (lf 113262180548666)) (node (lf 87971601793174) (lf 114363102478534) (lf 3326245) (lf 87971601793174)) (node (lf 32438747488267) (lf 53332287348821) (lf 3309923) (lf 32438747488267)) (node (lf 12416622771) (lf 133056343867619) (lf 12214255640) (lf 12416622771))) (node (node (lf 1728691) (lf 1646665) (lf 16443662549) (lf 117661569302606)) (node (lf 53328528777233) (lf 114912858284177) (lf 3506487) (lf 53328528777233)) (node (lf 4094042157) (lf 12765570287955624935450) (lf 3375473) (lf 4094042157)) (node (lf 100617260679318) (lf 1612345848116068390) (lf 113260167282716) (lf 100617260679318))) (node (node (lf 32437673631771) (lf 58829979607051) (lf 3129438) (lf 14630559834)) (node (lf 1482925) (lf 133605361377491) (lf 3227973) (lf 1482925)) (node (lf 792729753094504590) (lf 12839366271999003951132) (lf 3506553) (lf 792729753094504590)) (node (lf 103366643761306) (lf 1925227) (lf 10604027934) (lf 103366643761306))))) (node (node (node (node (lf 548875) (lf 4094124061) (lf 1630362445917274154) (lf 12214255651)) (node (lf 50031738740763) (lf 129207314784459) (lf 3260675) (lf 827488)) (node (lf 30239724216359) (lf 5973385299) (lf 3293511) (lf 30239724216359)) (node (lf 96218677297294) (lf 14832853149) (lf 3359103) (lf 96218677297294))) (node (node (lf 25840603766799) (lf 680003) (lf 7315726385) (lf 12214362166)) (node (lf 1302559) (lf 8707854109071898132620) (lf 3440927) (lf 1302559)) (node (lf 7046832169) (lf 12617996333166656897046) (lf 3473755) (lf 7046832169)) (node (lf 133602945179827) (lf 12986944728738600517664) (lf 117657408552976) (lf 133602945179827))) (node (node (lf 1187857) (lf 56630687883271) (lf 134706483716275) (lf 15369453626)) (node (lf 18144022470681) (lf 53331750412365) (lf 3244331) (lf 18144022470681)) (node (lf 90068884478223274941366282) (lf 5973401673) (lf 3457383) (lf 90068884478223274941366282)) (node (lf 12685058197) (lf 893029) (lf 14630469656) (lf 12685058197))) (node (node (lf 47830836387863) (lf 15638012103) (lf 25233883240) (lf 126457662455886)) (node (lf 87046200935750735069642768) (lf 63228026200147) (lf 3522875) (lf 87046200935750735069642768)) (node (lf 11611234445) (lf 990912328639266970) (lf 3391859) (lf 11611234445)) (node (lf 33539064422427) (lf 1044962122311188646) (lf 15369207836) (lf 33539064422427)))) (node (node (node (lf 4764852231) (lf 103916399665309) (lf 129758144512202) (lf 14362001443)) (node (lf 102815008792731) (lf 128657491853515) (lf 3449251) (lf 16241279072)) (node (lf 56628540203047) (lf 7852499029) (lf 3359055) (lf 56628540203047)) (node (lf 3288719377) (lf 6510338079) (lf 3473791) (lf 3288719377))) (node (node (lf 43433863536651) (lf 11953940565911115726914) (lf 202317388120112) (lf 12214599734)) (node (lf 10551960966121102983182) (lf 12322848423588720623686) (lf 3178785) (lf 10551960966121102983182)) (node (lf 15637749927) (lf 119311441748167) (lf 3318163) (lf 15637749927)) (node (lf 12550856883) (lf 1859683) (lf 15369109520) (lf 12550856883))) (node (node (lf 1466517) (lf 118211393167559) (lf 134156727894194) (lf 14362001475)) (node (lf 53328528793625) (lf 6510223439) (lf 3457327) (lf 53328528793625)) (node (lf 129205167055019) (lf 6510288921) (lf 3391851) (lf 129205167055019)) (node (lf 170427993702438) (lf 1941733) (lf 15435874328) (lf 170427993702438))) (node (node (lf 47832447049751) (lf 8560262142083443769480) (lf 2007277) (lf 14362083414)) (node (lf 352291) (lf 12470512453668838203458) (lf 3440961) (lf 352291)) (node (lf 26941189316623) (lf 1810525) (lf 3277173) (lf 26941189316623)) (node (lf 1414163272302936090) (lf 860263) (lf 100066161770526) (lf 1414163272302936090)))) (node (node (node (lf 1122313) (lf 12685107357) (lf 1941613) (lf 15704342563)) (node (lf 120409073885339) (lf 6241787981) (lf 3383707) (lf 15705350250)) (node (lf 88859811084653856798556166) (lf 14832836821) (lf 3162451) (lf 88859811084653856798556166)) (node (lf 401449) (lf 6376054863) (lf 85771570872336) (lf 401449))) (node (node (lf 43433863667727) (lf 1876181) (lf 64329148555315) (lf 128655075131446)) (node (lf 88521357615247) (lf 114912858300615) (lf 3227941) (lf 88521357615247)) (node (lf 1400875) (lf 118761685827734) (lf 3514795) (lf 1400875)) (node (lf 4094074931) (lf 106994141370980030466244642) (lf 10603446296) (lf 4094074931))) (node (node (lf 1728663) (lf 117661570236615) (lf 7852679253) (lf 1876035)) (node (lf 2214830105) (lf 6510223433) (lf 3408183) (lf 2214830105)) (node (lf 3288703019) (lf 51133398212635) (lf 3178861) (lf 3288703019)) (node (lf 101167352135846) (lf 57731273252903) (lf 100066027552796) (lf 101167352135846))) (node (node (lf 14429905047) (lf 58829979639883) (lf 1941693) (lf 128657222615126)) (node (lf 1417385) (lf 133605361361107) (lf 3547567) (lf 1417385)) (node (lf 1360113478899384334) (lf 53332555767837) (lf 3424633) (lf 1360113478899384334)) (node (lf 102816351084699) (lf 860233) (lf 117658348077086) (lf 102816351084699)))) (node (node (node (lf 5033517067) (lf 175925887369248) (lf 15906726093) (lf 119858445107246)) (node (lf 14698373275) (lf 14832738507) (lf 3490065) (lf 14698373275)) (node (lf 100067236446375) (lf 48934106587207) (lf 3424599) (lf 100067236446375)) (node (lf 32439284441139) (lf 53332555800609) (lf 100065222246416) (lf 32439284441139))) (node (node (lf 113810124972175) (lf 56630151028807) (lf 1666395641519816754) (lf 117660227125306)) (node (lf 87971601793166) (lf 114363102478478) (lf 3162407) (lf 87971601793166)) (node (lf 58827831894059) (lf 5973401685) (lf 3342691) (lf 58827831894059)) (node (lf 12685058227) (lf 133056612303075) (lf 12482723864) (lf 12685058227))) (node (node (lf 945853788618670228) (lf 5436416071) (lf 16443662517) (lf 119860592590926)) (node (lf 6509830173) (lf 114912656949392) (lf 3522871) (lf 6509830173)) (node (lf 7315267629) (lf 12765570287405265141786) (lf 3441009) (lf 7315267629)) (node (lf 12416614568) (lf 1612345298024710182) (lf 117658213859356) (lf 12416614568))) (node (node (lf 50029859676187) (lf 99739700883462732043010058) (lf 3162371) (lf 15369715802)) (node (lf 1876141) (lf 14698602707) (lf 3293509) (lf 1876141)) (node (lf 96768768688294) (lf 14832853205) (lf 3539321) (lf 96768768688294)) (node (lf 102816283967642) (lf 59930565173323) (lf 15369224222) (lf 102816283967642))))) (node (node (node (node (lf 1161964990027087878) (lf 4094074909) (lf 1630361895557480490) (lf 12482723875)) (node (lf 50031738707979) (lf 129207314800843) (lf 3293443) (lf 1876064)) (node (lf 56628003282983) (lf 7852433491) (lf 3342663) (lf 56628003282983)) (node (lf 1450033) (lf 6510338139) (lf 3383707) (lf 1450033))) (node (node (lf 43433863553039) (lf 811075) (lf 7315529777) (lf 113261912113206)) (node (lf 18144022421519) (lf 1695823) (lf 3473695) (lf 18144022421519)) (node (lf 11879653543) (lf 12617969311018801217558) (lf 3490139) (lf 11879653543)) (node (lf 12550840499) (lf 12986944728738600452128) (lf 119856431841296) (lf 12550840499))) (node (node (lf 82209907429036952849072140) (lf 98530627489893313900199942) (lf 134706483585203) (lf 126456320278586)) (node (lf 2214846493) (lf 5436465229) (lf 3309867) (lf 2214846493)) (node (lf 90068884532266470469812234) (lf 5973401625) (lf 3506535) (lf 90068884532266470469812234)) (node (lf 16443220149) (lf 958565) (lf 786456) (lf 16443220149))) (node (node (lf 47832447000599) (lf 14564335817) (lf 25233883224) (lf 128656685744206)) (node (lf 88521357631633) (lf 63228026216531) (lf 3277117) (lf 88521357631633)) (node (lf 15906218155) (lf 120960977617050) (lf 3424627) (lf 15906218155)) (node (lf 32439015923739) (lf 127558852591782) (lf 126454307012636) (lf 32439015923739)))) (node (node (node (lf 2617434119) (lf 12685107381) (lf 129758144512170) (lf 786467)) (node (lf 120407194837147) (lf 5436448843) (lf 3482023) (lf 15435874405)) (node (lf 56628003266567) (lf 14564368595) (lf 3457359) (lf 56628003266567)) (node (lf 401455) (lf 6376087639) (lf 3506559) (lf 401455))) (node (node (lf 25840603750407) (lf 1679561) (lf 202317387923504) (lf 12214640694)) (node (lf 10551960966121102950414) (lf 12322848423588720623630) (lf 3244321) (lf 10551960966121102950414)) (node (lf 12416589993) (lf 118761685926086) (lf 3375457) (lf 12416589993)) (node (lf 133603213631667) (lf 63229100089443) (lf 126453501706256) (lf 133603213631667))) (node (node (lf 1728661) (lf 127007486189767) (lf 134156727763122) (lf 14630469699)) (node (lf 2214846481) (lf 53331750412305) (lf 3506479) (lf 2214846481)) (node (lf 102266259734699) (lf 14564360392) (lf 3441003) (lf 102266259734699)) (node (lf 170427993702422) (lf 2007269) (lf 15704342552) (lf 170427993702422))) (node (node (lf 47832446984199) (lf 1663051) (lf 2007261) (lf 14362124374)) (node (lf 417827) (lf 120410953392339) (lf 3473729) (lf 417827)) (node (lf 25841409253391) (lf 53332555817045) (lf 3342709) (lf 25841409253391)) (node (lf 1414162721943142426) (lf 7047274537) (lf 102265185058846) (lf 1414162721943142426)))) (node (node (node (lf 1812062219) (lf 4094042145) (lf 7315742797) (lf 100067235512366)) (node (lf 12550660251) (lf 7315529805) (lf 3162383) (lf 16241279077)) (node (lf 127005338443943) (lf 16443449557) (lf 3293523) (lf 127005338443943)) (node (lf 401425) (lf 6376054815) (lf 86871082516496) (lf 401425))) (node (node (lf 81605370651179753903570950) (lf 125358554317000) (lf 64329148424243) (lf 133053121708086)) (node (lf 88521357582479) (lf 114912858300559) (lf 3260709) (lf 88521357582479)) (node (lf 32438747504683) (lf 118211594469526) (lf 3539297) (lf 32438747504683)) (node (lf 7852171315) (lf 133606435250403) (lf 286744) (lf 7852171315))) (node (node (lf 1466523) (lf 126457663258823) (lf 7852679221) (lf 15435874371)) (node (lf 53328528777241) (lf 6510223377) (lf 3424567) (lf 53328528777241)) (node (lf 4094009387) (lf 12765570287955625001034) (lf 3244397) (lf 4094009387)) (node (lf 101167352135830) (lf 1612345848116297798) (lf 102265050841116) (lf 101167352135830))) (node (node (lf 118209782210711) (lf 50033081278475) (lf 1810621) (lf 133055269191766)) (node (lf 1482921) (lf 14698586323) (lf 3178821) (lf 1482921)) (node (lf 1360112928808026126) (lf 53332555702301) (lf 3449251) (lf 1360112928808026126)) (node (lf 103366643826858) (lf 860201) (lf 119857371365406) (lf 103366643826858)))) (node (node (node (lf 1155085) (lf 21475229728) (lf 15906726061) (lf 11677728814)) (node (lf 1286173) (lf 15906480331) (lf 3277083) (lf 1286173)) (node (lf 126455515512999) (lf 48934106587159) (lf 3490135) (lf 126455515512999)) (node (lf 63225610018867) (lf 53332555735073) (lf 102264245534736) (lf 63225610018867))) (node (node (lf 113811198713999) (lf 56630687948871) (lf 1666395641519685682) (lf 119859250413626)) (node (lf 87971601760398) (lf 114363102445710) (lf 3211559) (lf 87971601760398)) (node (lf 58827026554891) (lf 53332287348809) (lf 3359079) (lf 58827026554891)) (node (lf 16443154611) (lf 1876069) (lf 548888) (lf 16443154611))) (node (node (lf 116560313417877) (lf 5973286983) (lf 1103514964915290292) (lf 13825212494)) (node (lf 2214797329) (lf 1728595) (lf 3359035) (lf 2214797329)) (node (lf 7315365933) (lf 121510733373595) (lf 3457393) (lf 7315365933)) (node (lf 1531963) (lf 127008828350631) (lf 119857237147676) (lf 1531963))) (node (node (lf 50031738724379) (lf 99740291179273090748661770) (lf 3187075) (lf 126458467762266)) (node (lf 1876149) (lf 16309215443) (lf 3342661) (lf 1876149)) (node (lf 792729753094504590) (lf 121510733455517) (lf 3187075) (lf 792729753094504590)) (node (lf 1548349) (lf 59930564976683) (lf 126454441230366) (lf 1548349))))) (node (node (node (node (lf 1543626759) (lf 4094009373) (lf 130307900137643) (lf 548899)) (node (lf 10404368998033204142090) (lf 119860593524939) (lf 3326211) (lf 15435874400)) (node (lf 56628540153895) (lf 6241853525) (lf 3244363) (lf 56628540153895)) (node (lf 3288719405) (lf 6510338135) (lf 3408255) (lf 3288719405))) (node (node (lf 25840603750411) (lf 598083) (lf 7047094321) (lf 117659958689846)) (node (lf 17044242358287) (lf 44535523106831) (lf 3490079) (lf 17044242358287)) (node (lf 12416524455) (lf 12617996333166656798742) (lf 3178845) (lf 12416524455)) (node (lf 133603213615283) (lf 12986944728738332016672) (lf 9664462864) (lf 133603213615283))) (node (node (lf 82209907429036952849072136) (lf 98531217785703672605851654) (lf 133605898215603) (lf 128655343566906)) (node (lf 53328528793629) (lf 53331750412361) (lf 3359023) (lf 53328528793629)) (node (lf 102816082665643) (lf 6510288981) (lf 3539303) (lf 102816082665643)) (node (lf 1499191) (lf 1876195) (lf 827416) (lf 1499191))) (node (node (lf 30238650327047) (lf 15638077641) (lf 25233784920) (lf 133054732320846)) (node (lf 10805805200) (lf 12470404365078758056002) (lf 3350935) (lf 10805805200)) (node (lf 12685025453) (lf 120960977551514) (lf 3473779) (lf 12685025453)) (node (lf 1414163272303001642) (lf 127008761233574) (lf 10603487262) (lf 1414163272303001642)))) (node (node (node (lf 4764917767) (lf 103916399599773) (lf 129758144315562) (lf 1876003)) (node (lf 12550643867) (lf 6241755211) (lf 3514795) (lf 15436914790)) (node (lf 56628540137479) (lf 14832804051) (lf 3490127) (lf 56628540137479)) (node (lf 3288719377) (lf 6376087631) (lf 3539327) (lf 3288719377))) (node (node (lf 43432789794823) (lf 1745097) (lf 202317119488048) (lf 15369420854)) (node (lf 10551960965571011592206) (lf 12322848423588720590862) (lf 3178789) (lf 10551960965571011592206)) (node (lf 15637815465) (lf 972895731106496662) (lf 3440993) (lf 15637815465)) (node (lf 16308953267) (lf 106993846205060452603936802) (lf 128652524994576) (lf 16308953267))) (node (node (lf 1269911) (lf 127008023060679) (lf 133605831098546) (lf 786499)) (node (lf 53328528793617) (lf 5436465169) (lf 3522863) (lf 53328528793617)) (node (lf 128654538801323) (lf 1794139) (lf 3457387) (lf 128654538801323)) (node (lf 170427993604118) (lf 1892455) (lf 16241279000) (lf 170427993604118))) (node (node (lf 12282224791) (lf 50033081294923) (lf 2007229) (lf 15369683030)) (node (lf 811043) (lf 133605092925651) (lf 3506497) (lf 811043)) (node (lf 1360113478899417126) (lf 53332555817037) (lf 3252619) (lf 1360113478899417126)) (node (lf 103916399648939) (lf 7047274569) (lf 10603749406) (lf 103916399648939)))) (node (node (node (lf 2885804043) (lf 21475328048) (lf 7315742765) (lf 11677491246)) (node (lf 14698143899) (lf 7315628109) (lf 3211535) (lf 128658296356966)) (node (lf 127005875314855) (lf 14564368533) (lf 3342675) (lf 127005875314855)) (node (lf 97318524493969) (lf 6375989279) (lf 9663963152) (lf 97318524493969))) (node (node (lf 81605370723237347941498886) (lf 1630279) (lf 63228563054643) (lf 12482797626)) (node (lf 87421577519247) (lf 113813078204559) (lf 3309861) (lf 87421577519247)) (node (lf 58827026571307) (lf 1777753) (lf 3162467) (lf 58827026571307)) (node (lf 7852236853) (lf 128658297356515) (lf 11677319192) (lf 7852236853))) (node (node (lf 1728667) (lf 126458200129735) (lf 13724904574675183108148) (lf 15704342595)) (node (lf 2214830097) (lf 114912858316945) (lf 3473719) (lf 2214830097)) (node (lf 7315234859) (lf 12765570287955625000986) (lf 3285391) (lf 7315234859)) (node (lf 101167352037526) (lf 1612345848116297766) (lf 10469531676) (lf 101167352037526))) (node (node (lf 1269787) (lf 58829174300683) (lf 134156258083004) (lf 14630518874)) (node (lf 1876137) (lf 16309199059) (lf 3195205) (lf 1876137)) (node (lf 96218744414351) (lf 12839352759550854397980) (lf 3473785) (lf 96218744414351)) (node (lf 103366643826842) (lf 128108407095464) (lf 10603986974) (lf 103366643826842)))) (node (node (node (lf 112711552868493) (lf 581699) (lf 1067481769849749676) (lf 126455514972206)) (node (lf 103914654638229) (lf 14832771277) (lf 3359007) (lf 103914654638229)) (node (lf 126456052383911) (lf 47834326425623) (lf 3539287) (lf 126456052383911)) (node (lf 63225878470707) (lf 53332287299617) (lf 9664225296) (lf 63225878470707))) (node (node (lf 113811198828687) (lf 47834057990151) (lf 1666395090623021106) (lf 12483035194)) (node (lf 87421510402190) (lf 113813011087502) (lf 3309863) (lf 87421510402190)) (node (lf 58827831861259) (lf 6510288983) (lf 3408231) (lf 58827831861259)) (node (lf 12685090997) (lf 827491) (lf 13825064984) (lf 12685090997))) (node (node (lf 1237015) (lf 14027399367) (lf 7852597337) (lf 13825253454)) (node (lf 6509830169) (lf 50033618231379) (lf 3391803) (lf 6509830169)) (node (lf 11879686315) (lf 120410684874907) (lf 3482023) (lf 11879686315)) (node (lf 33539064487979) (lf 127558852821190) (lf 10469769244) (lf 33539064487979))) (node (node (lf 32437673615371) (lf 120410416455883) (lf 3195139) (lf 128657491050586)) (node (lf 125356406571176) (lf 16309248211) (lf 3162439) (lf 125356406571176)) (node (lf 96768768688270) (lf 14832853197) (lf 3219847) (lf 96768768688270)) (node (lf 4094124085) (lf 1630362445917470794) (lf 128653464518686) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106234cc2f90659 0x6342cc469b8786 0xe241554599832a 0x3bc1eb469d8596) (w 0x99411a469f81d2 0xafc15e82810d43 0xafc12f82ba8d47 0x16b401181708d4b)) (q (w 0x14f41ea85fd0c3e 0x10bc2ac8493098e 0x161429e40238b32 0x187e2c2849e8a7b) (w 0x20c10e80a909d2 0x17f4322838501a2 0xfac34383eb0cfa 0x58c15182d70b32))) (q (q (w 0x1c402781f7029a 0xfac343416380be 0x1aa61a585ca8d4f 0x103a355c58509d1) (w 0x2a20b1c28102c6 0xb0401146ad8106 0x8e09980410576 0x534020c04f03ed)) (q (w 0x8c16b82a3003e 0x1c420583ab02c6 0xaea00fc281081e 0x15da011c03d05ae) (w 0xf542a18463091a 0x124427841638d0e 0x151c278c21d0547 0x16441ea80d1032a)))) (q (q (q (w 0x58c1a585cb0b66 0x1aa6354868682c7 0x8c35483eb02c5 0xcc41b08071003e) (w 0x102c1d584410886 0x94412582350502 0x11ac22883cd046e 0xcdc22c846f08da)) (q (w 0x58e2ba8572803f 0xbf419646af89d6 0x87200fc337003e 0x20c31f46b1832a) (w 0xe4406480a90d67 0x1c402785f703ee 0x1ad602f82850cee 0xcb435bc2650699))) (q (q (w 0x11ac20582b90882 0x12442bd46b988b2 0x1ad425484650d77 0xf7a35ac45100a2) (w 0xbf419a46bd876a 0x171423786b50d7f 0x131a35ac6b9003e 0x15d429746c18b0a)) (q (w 0x1b161d386c38ae6 0x1b1e068838b074d 0x16541f58195085d 0x14bc2ad86c70bfa) (w 0x1b261f584688ab7 0x20c32246cb8bfa 0x1dc0fb86c90cfa 0x14b4249849f0152))))) (q (q (q (q (w 0x1b2c068838b0d8e 0x127e2ad848b0ae6 0xcd42adc051089d 0x187c296457385fa) (w 0x1b3e2c684788d9b 0x1b4e25386d1891e 0x3441c586d5815a 0x1b662c184788daf)) (q (w 0x1b762b886db8926 0x1b5c2fa86cb070a 0x1b5e2c285708d97 0x17c01080710d95) (w 0x110419683350d46 0x1ad41428573076a 0x116422883cd0d72 0xb5c24f4573803e))) (q (q (w 0x1b2c01082bb0582 0xd34198805f00e2 0x1614296449f86c2 0x14b42c285828d47) (w 0x1ae61d386b588f2 0xf54365c53d0ae1 0x137236fc3eb0d92 0xb542d644dd8b0a)) (q (w 0x11bc228849e8dc3 0x8d4140846d04a2 0x150a24fc3cd0496 0x1b961ed86e3891a) (w 0x1a1a373c12703a9 0x1104221849f0dbe 0x8d4140840b0756 0x15cc11b82510496)))) (q (q (q (w 0x11ac22883cd003e 0x1b74364401f88b2 0x5240d7811a8887 0xf9c1ef812b01fe) (w 0x1aec234449f849a 0x8430c8175099e 0x99c07f82bd0292 0xf7c080812b07d2)) (q (w 0x11441e6824d07ce 0x110c33844698266 0x103422d845108d2 0xf3422c8281046a) (w 0x102c1428669070a 0x11a6235801f0cd6 0x1342263c6ab098d 0xd2c2e045738dae))) (q (q (w 0x7c33584690d77 0x1b5e142836088d3 0xe1436fc6dd08c5 0x19c41f586d70cd2) (w 0x19ac23483b50882 0x7e2368451003e 0xae2234c12b07ed 0xd2c2e646b78d6e)) (q (w 0xbe41b046e98d92 0x1bb602a83648dd7 0xaf4377c2990d41 0x1bce02883348de3) (w 0x94434b86dd0dd1 0x1bb433f83850de6 0x1a242368451089e 0x156233fc01f0ce6)))))) (q (q (q (q (q (w 0x11e421785830b0a 0xbf433f46e987d6 0xa2a33fc01f0ce6 0x13c1a68365045a) (w 0xcb435b8335065a 0x19fc1db844104a2 0x11b41e6801f0ce6 0xb6411a401f88b2)) (q (w 0x13a410e467f85ae 0x1b6636c84930d6f 0x1bb6228857108c9 0x6bc22783dd03b1) (w 0xcfc36d86ec8de7 0x7c34486ed870e 0x1bde02a844e8deb 0x95a37cc6dd08c9))) (q (q (w 0x12a237dc2bf0d4a 0x15bc2aa44a98922 0x1066115841909f2 0x5ba24dc5330935) (w 0x110420546fd8216 0x11b4235828506c2 0x1bfe1a285c48883 0x63410e47018d92)) (q (w 0x46c0ed81d48e07 0x4ac02980ff0292 0x127c1ef83e7089e 0x102c1408235049a) (w 0x116c22c83cd076a 0x1bb4343449f88d6 0x1144221449f893e 0x110e1c3849f067e)))) (q (q (q (w 0x1c1605e804f0175 0x160c24985710e01 0x19dc1c6845108f2 0x110e24f84410886) (w 0x1a9c33b838d0dbd 0x10341da84510dda 0x1104235801f0886 0xe1c334401f8dea)) (q (w 0x25c1b24441870a 0x19ac1c686768887 0x20c05544418882 0xafa24fc0d10927) (w 0xe2c2fa46ed8de2 0xe442fb46f1870a 0x5c237ac6f10cee 0x3342d347018276))) (q (q (w 0xcfc35c470781a2 0x2fa384c63b0c7e 0x994199470b80ea 0x1374274470d84be) (w 0x1bbe18686ee8e1f 0x2ea388c11907c1 0xfc3124713807e 0x14cc29847158c2a)) (q (w 0x143238bc4ef0a63 0x14cc287450d8abe 0x135238cc4cd0a1f 0x1b341d2448b8916) (w 0x1b362c084de89ab 0x12e4115848909f9 0x1c7612882b88e37 0xd9a2c4c58908f1))))) (q (q (q (q (w 0x196a38fc37f04fe 0x132a390c61b007e 0x13b40b98723891a 0xe241c9866a8e4b) (w 0x197401f861c8e4f 0x196401f86188e53 0x1872394c729070e 0x1962395c619070e)) (q (w 0x17ca396c5f1072a 0x1cb639683970726 0x1cbe34283850cf5 0x73a268c58509a1) (w 0x1abc23247318ae6 0x1cd626884e88e67 0x123c26c4737839e 0x146a26cc4a7039e))) (q (q (w 0x161428c451b8aea 0x128a39cc5710a33 0x157c2c5473b8916 0x132e0b984790996) (w 0x762267c491099d 0xdfc11a473d8232 0x1d0619f86268e7f 0x146429647438c56)) (q (w 0x123e24784a68e8b 0x8aa253c66f01fd 0x122425c474789ea 0xe1c2fb448981e2) (w 0x1c5c10d44b9872a 0x18fc1c3863a8e2f 0x1d2e01f80be8e93 0x142a3a6c0970171)))) (q (q (q (w 0x1d3e296850b8b0a 0x16042904751855e 0x1d561da844e8ea7 0x60a252c50d0949) (w 0x1aac2c147578232 0xf62355c4790436 0xe2c2f9475987d6 0x17f225cc4b90cd6)) (q (w 0x17fa3adc6870716 0x1d7e300875d875a 0x1a2c3b0c3ad0d11 0x1a123afc75f0716) (w 0x16323b1c5fb0716 0x12342ae458d8a66 0x15262c285488abb 0x1c960c587250439))) (q (q (w 0x1d9613682dd06d1 0xa2a2b2c5750ac9 0xa6c14442998532 0x7da3b3c36506d2) (w 0x1c942d247698356 0x196c390803b0216 0x1c860108389070a 0x134a3b5c10b0e49)) (q (w 0x119a269c5630b02 0x6fc0fb476d8ae2 0x1c3c0f4476f8372 0x37c2e047718432) (w 0x1dd60fd863a8ee7 0x1dde32e838f0ced 0x12bc3bcc57d08f5 0x4f43bdc0f1000a))))))) (q (q (q (q (q (q (w 0xec2ce4137826e 0x158a09ec6390bda 0x4ec0ba45638b02 0x5c4263821a8efb) (w 0x11f423d8004898f 0x11f6366853e88f7 0x14fe0e7857308cd 0x7aa2b9c15f02a1)) (q (w 0xe2431246cd8e1e 0xe2432d477f8c56 0xcba3bbc777070a 0x67c0f6432f846e) (w 0x5d608581748f03 0x2e2248c49109c5 0x42c1ed44e380a6 0xee61e383b88f07))) (q (q (w 0xafa246c48d09ad 0xe1c32c44d7850a 0x110414287858cba 0x63c21747878e4e) (w 0xfac233478985aa 0xe241c585f08f17 0x19741cb85f68f1b 0x1bd4142878d8f1a)) (q (w 0x67c10187708f1f 0x16cc1c585c48ee3 0x18ac1c585ea8f23 0xdee1bd873e8f27) (w 0x1c9c3c2473f86c2 0x1e5618a845c8f0b 0x1e5e10c87350399 0x17a630e838b0bd1)))) (q (q (q (w 0x17fa3ccc09b06c9 0x153a3cdc6890716 0x1014270854f8abe 0x1a2c31f813b0f02) (w 0x496092817e89c3 0xf6c0e5848d0a85 0xf6c23e8780891b 0x150e0cf81e888fb)) (q (w 0x152a2afc13b0805 0xe1431f454b8b02 0x1e7604b80950c7a 0x1e7e34383850cf9) (w 0x144e27a857d0a25 0x9523d0c28506d1 0x95619a833104c2 0x15023d1c2f906d1))) (q (q (w 0x1b9c08e45418aea 0x15d612882be823b 0xcc4373c3130469 0xae23d2c29f0e1a) (w 0xa6c1b247a78496 0x1eae04b80be8f53 0x1192377c6ef0665 0x6640fd47ad868a)) (q (w 0x1ec622884628f5f 0xf823d9c54f0805 0xfc15f47b58236 0x47608e81d88f6f) (w 0x1bc3dcc0b900aa 0x143bc84f48f77 0x66c3bd44f58456 0x1ef61d5844a8ef3))))) (q (q (q (q (w 0x3c23dfc1ad03f5 0xf1c1db471b8e36 0x1c5e38b83a2876f 0xcc23e0c2d5074d) (w 0xa1415c47c385f2 0x73439a821c8f8b 0x1ea63d483688e6b 0x12823e3c1ad089d)) (q (w 0x1ad41d144a18b02 0x1f2e3a985868f93 0x1f36137827509e9 0x11160de844508b9) (w 0x10fa399c7330431 0xe9a3e7c40503ca 0x14823a2c3270e8a 0xb7c27a44a18942))) (q (q (w 0x9cc03d83588a43 0x1f4e03c80a88fa3 0xfac1a586c508cd 0x1f5607287048d8b) (w 0x11323ebc2510669 0x4940c147d9803e 0x121c2738508824b 0x119a13ec00504fa)) (q (w 0x106c2054509867e 0x2ea3eec2810fb7 0x1d3c15547df811a 0x1cec0e647e1874e) (w 0x1f9616584288fc7 0xe8a3f3c2c7074d 0xb2c1d347e98696 0x11e42c185850a5a)))) (q (q (q (w 0x11e42c6851c8b0b 0x1fae36986ac8b1b 0x16da2c3c58708f1 0x13f411547ed8696) (w 0x1fbe06f85b689fb 0x119a368c6d10a49 0x1fc61f583d50d96 0x2e22c5c58b08f1)) (q (w 0x1a8c1d047f38182 0x14cc28e45838b06 0x7b4248858e8a3b 0x14419841ed88f2) (w 0x136e27984da8d47 0x13ce23c81cd0b1e 0xb2c21647f580ca 0x1fe603580a88fef))) (q (q (w 0x1db236ec6dd08cd 0xfac1ea476d8a32 0x13e627c822a8ff7 0x11a61ef846907cd) (w 0x137e26f85810b0d 0x20c1ac458183d6 0x13ee27d822a8ffb 0x11e20adc15b0831)) (q (w 0x144c11545838b06 0x1d463a883a68a27 0x732292c5330a49 0x1bc05c453380d6) (w 0x2006143840a8fff 0xd5a26fc4df03d1 0xcb21abc4790f96 0xf3422e47cb84a2)))))) (q (q (q (q (q (w 0x107e1e5841e88bb 0x1e521fbc3c907ed 0xf342224795879a 0x50e0758142888b) (w 0x92222bc3c508ad 0x88413d4249843e 0x516075814484f7 0xbaa088c0e90221)) (q (w 0x88c17342eb8446 0xba611182e885cf 0x44a0a0c0eb0281 0x87c123411381d2) (w 0x91610f8244848f 0xeba1d8c0ef0761 0x3bc1d943af81de 0x1ca639484b88767))) (q (q (w 0x127a356c3910d59 0x88413e449f8716 0x1bc639086f084fb 0x1d1209bc0eb026d) (w 0x8843e64721870e 0x1f361c487e08e8b 0x12290c2230a41 0x121c0024485890a)) (q (w 0x11fe23f8004890f 0x12240c4810009 0x12bc07840058906 0x12be25880f08907) (w 0x3c2258c4b301e1 0x12dc07844b3896a 0x8ae27b822a81e3 0x14da23cc58f08f1)))) (q (q (q (w 0x15f427f44b58afa 0x12562be8494896f 0x11fa25dc57d0975 0x15fc257447f8afe) (w 0x8ae2bf822a895f 0x12c2240c56f0901 0x15bc27c44b18ade 0x162ab800489ef)) (q (w 0x140a259c5570965 0x14ac28a44f98a56 0x1216295848489ff 0x130227dc52b09f5) (w 0x139c24344c189ce 0xec611283b0890f 0xeca1d7c225075d 0xefc1d843b3844a))) (q (q (w 0xebe1df83ae8763 0xeea1d9c3bf0765 0xc4422243bb878e 0x139e3938728888b) (w 0x1c22281c3950ff1 0xcec27d45158e92 0x80c10c452b8686 0x155e0b0814e8a6f)) (q (w 0x13a22b7c1fb03ee 0x1ce4191457d8db6 0xc44227457f88ca 0x1294055458f8896) (w 0xa2c15c44a58562 0x1ca6243853a8e13 0x1ce610e86af08cd 0x1ef2369c6d30151))))) (q (q (q (q (w 0xb741b247bd8332 0xa8c10c47e180ee 0x15fe032857e8ff3 0x8622a2c5250a89) (w 0xbd41b2457d8afa 0x201602783649007 0x201e2438505048d 0x1c5a404c2dd0661)) (q (w 0x144c174471781b6 0x144e165858285d3 0x862118c2310699 0x14c196434d81be) (w 0x1c15845838666 0x102a405c23f064e 0xbbc224480d876a 0x116c22542ef88b2))) (q (q (w 0x20460fe8218901f 0x204e149828f0555 0xdda40ac29d0511 0x10e21bbc4f70a52) (w 0xa5c0ad452985ce 0x56e1f58429085e 0xffa40bc2370665 0x117240cc297051e)) (q (w 0x98c1f041bd837a 0x8440a7481b87ce 0x11d40fb481d83f6 0x208604981f6903f) (w 0x8c238bc2030e2d 0x13540544231845a 0x208e0d881fa89ab 0xd9a412c46d0899)))) (q (q (q (w 0x8f4190482780ae 0x202602f88089053 0x8d2415c26d06cd 0x50a1c0c38106fa) (w 0xe920a1c4b10986 0x20b616584c38d6a 0x1a82417c2cb0749 0xd82350c313053e)) (q (w 0x106c11a4827904e 0x24604883649063 0x7e23edc2830fb5 0x10e2419c1f500aa) (w 0xf7a41ac5890aca 0xb94414483787d2 0xbfc227458d8b1a 0x20e614f82349053))) (q (q (w 0x112a41dc1ad03ed 0x2ea41ec44900b2 0xf7a41fc03b01ca 0xc3436b484184a2) (w 0x21160b2814c9087 0xc8c190800f048d 0x210e1898842801f 0xd82423c44508ed)) (q (w 0x15c43c548498566 0x1402425c6db0f17 0x64c244422b8456 0x41c1eb484d8322) (w 0x1ac056410787e2 0xa6e14d86e687e3 0x1b9e17e80730661 0x1ab2427c2fd0661)))))))) (q (q (q (q (q (q (q (w 0xadc1b1485180d6 0x4fc2024853866a 0x24617f809090ab 0xccc42bc0530f95) (w 0x9a4234485984a2 0x15c02787d690b7 0x216e42d83de90bb 0xe9c23384270439)) (q (w 0x1b6c298816309d2 0x187442fc6cf0b12 0xc8a3f6c61d0fda 0x1fbc3f6486185ca) (w 0xb9419047ed8c3a 0x218e0d881f68fdf 0xa041dd4865811e 0x219e11684690572))) (q (q (w 0x1002434c24b0d31 0x37c2dc486b8266 0x9d4290832290db 0x9b41b4862904de) (w 0xabc1568239047e 0xe9c296850b0a32 0xd04165862d0c06 0x14c03886270b72)) (q (w 0x2dc01d86250efe 0x21be436805f0042 0x16e2438c1f90c41 0x3742dc48738696) (w 0xe1c0c586d890eb 0x1aaa43bc62b10da 0xa8c10b48798406 0x634101839308f2)))) (q (q (q (w 0x22404a85d30c42 0x80c099887090f7 0x133c10d817103fa 0xd041d385350546) (w 0x2e407285b90ba6 0xe4c436886f0596 0xec312887b031a 0x18ac43b859b0042)) (q (w 0x65443a86d890df 0xe42cd87150726 0x174a437c86f0c2a 0x30406c80b90112) (w 0xcd415b836881b3 0x13c429a487185f6 0x1dfc16583a710eb 0x1f023bfc18d0c4a))) (q (q (w 0xdea43ac18d10ea 0x214c198833504c2 0xe14314809705f6 0x1dfc01d859b10ea) (w 0x189c038862f10da 0x1dfe315887310de 0xcd419b82370ea1 0x7ea3a8c3890662)) (q (w 0xe2435a48538296 0xe9a35ac77f0e2a 0x3642dc86b50696 0x166c38a8389059a) (w 0x1dfc30a80710072 0x366315886f0c4e 0x5fa35ac3710c55 0x63430a81eb0266))))) (q (q (q (q (w 0x80c0c280770922 0x2f407285d30c42 0x1c562cd80d9009e 0x25438a85350fd1) (w 0x25c31483850d6a 0x174c2dc862b0182 0x36402780bd01ca 0xcc431347158b36)) (q (w 0x1ad438b83370682 0x15c3148621070a 0x16e43158097012a 0x13c05e80e50ba6) (w 0x1ad638a859b01b2 0x1ad4021808901cd 0x189a35ac0d90e0a 0x18a238ac38700e2))) (q (q (w 0x174c1b583710886 0x166c29680e50746 0x1c8419382d50a32 0x16e431383870682) (w 0x2fc02f805300e2 0x18ac35a80bb0182 0x110e06c82bd046e 0x2fa38bc0710e81)) (q (w 0x18ac06c86b50e2a 0xb9414286288e2b 0x11341ef86350776 0xfa42288631057e) (w 0x119c23286c5046e 0x14640b187210646 0x14b429785b90c4e 0xe9c029805100e2)))) (q (q (q (w 0x17c22182c110e6 0x1ad405d80c1017e 0x110e38a862b01b2 0x1c5405d80c10b09) (w 0x18ac38b84430c4a 0x110e06c86b5017e 0x3c2297c07f090d 0x7ea0c3c1870312)) (q (w 0x7e20c4c1f90376 0xc3422441bb8126 0x18c2dc4635862a 0x1c560a581f88d6b) (w 0x60a38bc3b50c69 0x9f2390c125023e 0x15cc0c1427d8032 0x4541f045738302))) (q (q (w 0x103414e82868e83 0xf40c0477f8822 0x6341f587388fd3 0x119c36583d88e73) (w 0x9aa365c3eb07b3 0xda414482b7056a 0x9ae1b2837b06fe 0xa2603d83910155)) (q (w 0xad638f824d0469 0x40408585730bd1 0xcd411b82b7091a 0xd7c3c684b9009e) (w 0x1e3c3cd83ad0dea 0x17b21bfc19f03ba 0xd7c1ae837f0f32 0x18021bfc38b0dea)))))) (q (q (q (q (q (w 0xf3c1db837f0dee 0xe2c37a835f0f1e 0xd7c42e85fc86bf 0xd7e1c5878d0972) (w 0x21221bfc1fd0435 0xda2246c3350f4a 0x8d4176848d009e 0x1d8c25c878d0dea)) (q (w 0xcb435088048def 0x1e3424686f70566 0x12e43b1823505da 0x1e3416b82d90dea) (w 0xd8e027836285af 0x1e9c37a87630e7d 0xbec16b878d0972 0xd9216bc4b90dea))) (q (q (w 0xc4c1b2448d86f6 0x5ca3d3c2350def 0x17f436083e50202 0x63410e873909d2) (w 0x212603984b8900b 0xf42f480df1009 0x9a43c886ed0042 0x17dc3b1832d066e)) (q (w 0x12e43c6824b045e 0x21b64248792900b 0x1bd425c82fb1009 0xcd41af886c900b) (w 0x1d7c3f8486d8972 0xcdc1e783b705de 0x1bd425c82ed0662 0x21bc12885fc90df)))) (q (q (q (w 0xd944368237009e 0x201411a837b05da 0x1e3c2fb84b90ec6 0x1e3437a82d704fe) (w 0x1a841b186f485af 0x12e417d86f486c7 0x1f14350832c900b 0x12c4283486d8dae)) (q (w 0x21be02783308a0f 0x1bd41b0835f06c9 0x158415186b086bf 0x3842b0c195085e) (w 0x16542fb82d507d6 0x14441242d785ae 0xdec13488410776 0x21b4424879306be))) (q (q (w 0x17dc3b187d70f96 0x1e3416b85fd04a2 0x12e417d86f50972 0x40429f42d78dea) (w 0xd7e1ef83e707d2 0xd7c1dd80510899 0xcdc02f886d062a 0x9443e588490f26)) (q (w 0x12e43eb87630dea 0x404398453f8f1a 0x8d413483e508ca 0x1e8c226827f08a2) (w 0x21243c9833700be 0x1f2c29f805110ba 0x1f5c3b186f504a2 0x1c72358c78d0972))))) (q (q (q (q (w 0x9a411a827f06c6 0x14fc35883bb07be 0x9443eb87cb10da 0x1bd43c684b90ec6) (w 0x14fe268878a86c7 0x67c31f881f0f31 0x13c028853f039a 0xcdc1b1875b0d16)) (q (w 0xcd4424879300be 0xe2c25c832d0dea 0xcd41db855b05ae 0x1e3425c876310da) (w 0x1cfa196c3630dea 0x92c3b1853f84fe 0x1bd425c878d065a 0x210c43787a28ab7))) (q (q (w 0x156c11a86f50f1e 0x12e43c6832d0496 0x1a8c2c746b18ec6 0x8d435883b70c6a) (w 0x92c1b187630ab6 0x156e25c878d065a 0x14402a86f70661 0x138439085e88b1f)) (q (w 0x1d7c3cd863f00f2 0x1e4c16b838b0eb6 0x6141bf44e183f6 0x1e021bfc18103ee) (w 0x17a41bf863f00f2 0x15041ed81010216 0x15442a682a30922 0xadc2708133080a)))) (q (q (q (w 0x30c1b4879304da 0xcc42ef804f1092 0x1a2c11b831306fa 0x1d7c3cd82d70716) (w 0x1e441b1875b0ab6 0x1bd43c6832d0b1e 0xcdc3f840c38972 0x30c1b2804f0662)) (q (w 0x156c3af82370dea 0x12e419683630eb6 0x210c43783688187 0x12e437a80c30f1e) (w 0x14fc11a40c38f1a 0x12e4196824b0186 0x30e3c686f50ec6 0x30a16bc4cf02e1))) (q (q (w 0x1ea43d340c3900a 0xcd419882610627 0x1c417d8097065b 0x5a401f84e70eee) (w 0x1eaa1b1c6850186 0x1ddc3c2837d80e2 0x80c366821a86ff 0x6040c181850266)) (q (w 0xd8c1bf44b98182 0x6643cb437f8186 0x13860fc81fb03fa 0x14c29fc47506c9) (w 0x3043cb819903ee 0x18fc04c80bf00be 0x110a2a6c0c306c6 0x26405f854d00de))))))) (q (q (q (q (q (q (w 0x1536061863f06c6 0x2fa2a8c0710185 0x11042adc5510f3a 0x153606183630a9a) (w 0x156e06183630ab5 0x2fc2c7c05103ed 0x156c22080990bd3 0xd8c061854d03fa)) (q (w 0x1e7405d454d8c7e 0x15361b1854d0186 0xda41b3830f1071 0x8bc246425f84be) (w 0xc3e02780530d0a 0x47c0a8c0f302a1 0xd922adc5730e42 0xf7c1dd8635904a))) (q (q (w 0xaf4187823504ce 0x13c02980510d0a 0x1c43c3855b04fe 0xdfc2a681dd00de) (w 0x1232133c0c306c6 0x1e1c2ad8267049a 0x1bc02980710d0a 0xdfc2a681dd009e)) (q (w 0x14c1b483630186 0xd8c06187ab009e 0xa6614c82bc84cf 0x1bbc15e430f8f6e) (w 0x8dc08086ca8d63 0xcc442e879f066e 0x2fc365c057066a 0x11041bf83630186)))) (q (q (q (w 0x12e42ef437f84ce 0x2f403b837f0112 0x15341b180c3017e 0xdfe227868a86c7) (w 0xd8a2a6c7370431 0x30c133844100e2 0xd8e1be80c284cf 0x1c43a646cd8eee)) (q (w 0x1bbe3c287770186 0x113a37ac2fb04a9 0xd8c32c46f785f2 0x1ddc13383870712) (w 0x39c1c0836486c7 0x9841c486610eee 0x2d417d83350662 0x30c1b180390166))) (q (q (w 0x99c1c383890cb2 0x30a1b1c6ef0eee 0x75a1c0c777012e 0x1bc05f47318232) (w 0x30c1b1803f0e6f 0xd2c126835e8eb7 0xa140fb83bb0ab6 0x12341b4836508ea)) (q (w 0x19bc3ad862700be 0x2fc2e0805300a2 0xe1c0618363007e 0x11b41b2435f84ce) (w 0x14c31a835e88db 0xd8c01f80bf00a2 0xd8c01f837d0186 0xd7e06180970186))))) (q (q (q (q (w 0x18f405e86cb0971 0x19a404485dd012a 0x99c1c2835f070e 0xd8c01f80bf00ee) (w 0x113c34043638186 0x19a4038836286fb 0x99c1c3838506be 0x217405c42678186)) (q (w 0x11043bb80c300e2 0xf9c095811a86bf 0x1ca41d9411b87be 0x4ec09c8007033e) (w 0x5cc0e781cb07b6 0x1b04268853d02de 0xd8e085821d09d2 0x2f223ac0df0b85))) (q (q (w 0x30c23a86f100e2 0xd7c3cf86770882 0x30c03a87b888eb 0x12e61af844104ce) (w 0x11d625c84750c51 0x18aa25cc13b0d11 0x5cc080810b03b2 0x80c10d84e90d82)) (q (w 0x169c2ef818b01ae 0xec3ce808900aa 0x1c405e80b90042 0x1ddc061835f0f3e) (w 0x11d41c2861d0882 0x35c10d435f84ce 0x3741b144758406 0x12e431f43638316)))) (q (q (q (w 0x4cc1b481fb050a 0x87427486c102e2 0x14402985c501ba 0x62c010835f0172) (w 0x1874061803b0b4e 0x25c06180bb04ce 0x2e225cc35f0186 0x1e141c0855b80e2)) (q (w 0x1a1a1c0c0c30972 0x211420544b98236 0x1b2e1d586358822 0x1dd2378c0710b81) (w 0x1b040b881330276 0xa1410e867309d2 0x139c2d183690316 0xe1c06f807100a6))) (q (q (w 0x14401d80210702 0x30c377835f016e 0x30c1c083870de2 0x80c1c185da816f) (w 0xa14339813b098e 0xe060c5836906ca 0x2dc061874d06bd 0xafc12f82ba816f)) (q (w 0x139e127823484bf 0x30c05b80970175 0xeb423e40b786be 0x5ba1afc10b0276) (w 0x63430e447d831a 0x4143bd46ef84ce 0xedc1bf46f1821a 0x18743cf83f906be)))))) (q (q (q (q (q (w 0x1dc4345437f84ce 0x177c315837f0fb2 0x99c08e80770182 0x30c0588335046e) (w 0x1dc4340437f816e 0x2dc03b80c10fb2 0xedc1be4681870a 0x18a434083f906be)) (q (w 0xdfc1c2861b0bba 0x1e7c08e8335046e 0x1e74044805500ae 0x1dc133809710ba) (w 0x2c605b80c30162 0x1eba1afc413081d 0x8ac122437d8266 0x274073422b843e))) (q (q (w 0x1a062b1843c86ff 0x1692394c4cf02dd 0x186a3a6c5a7070a 0x72a1c2c61d070a) (w 0x154405f461b833e 0x1a3a058c0b10186 0x15461e383c91082 0xe12270c0c109c1)) (q (w 0x1ac43eb438584ce 0x1bb230ec2510aea 0x1dea195c30d0656 0x1a12358c225077e) (w 0xcca376c6610712 0x1b323adc26904c6 0x1d9421f40b18162 0x13242a58563080a)))) (q (q (q (w 0x1bd20bac3ad02ea 0x2c405b80c3016a 0xcdc40b44c98eee 0x1bd609d81748d9b) (w 0xcd4198824f0625 0xcca3afc2fb0627 0x1bb43af4763849e 0x2d426487770166)) (q (w 0x132605b80c30162 0x1bb609981fd098d 0x1e5414f840f08ee 0xe1443382810836) (w 0xfdc17d823501ea 0xf9418683b50eb6 0x1f5c2a8833307ce 0x8406083cf04a2))) (q (q (w 0x99c01d8599016a 0x30c05b80b10992 0xb6c3e2872e8eb7 0xc34264803b046a) (w 0x2c405a8333066a 0xee216dc0b70186 0xc3626487dd05fa 0x1f141c287390f3d)) (q (w 0xcdc18682db0e1a 0x2d406083350666 0x30c05b80b10992 0xcc419b873885b7) (w 0x2d406082f1061b 0x2c41c280c3016e 0x4cc16b854685e3 0x106c1d5840f07aa))))) (q (q (q (q (w 0xfac17882350fba 0x8439783850f3e 0x8dc133803b0b32 0x1d6c16d82b70496) (w 0x21c405884c90186 0x132405b80b50166 0xeea16bc0c30162 0x9443eb846905fa)) (q (w 0x84060876a85b7 0xec3a68385016e 0xbc606180b10992 0x36408e80590619) (w 0xe1416d879f05e2 0x30413388710e5e 0x132405b80b50166 0x36616b80c30162))) (q (q (w 0x1c3412588710e11 0x2cc16b80d9045a 0x2dc06180b1016a 0x67c37a40d98992) (w 0x7ec37681f685af 0x84060872485b7 0xe1405b80d90202 0x2c4264803b0e9a)) (q (w 0x2d426488710186 0x2dc06180b10166 0x2c4133872a8163 0xbc61af842c81b3) (w 0x282186c1b30e35 0xe0c00e8381009a 0x126c2ed8045011a 0x131c26681fd0406)))) (q (q (q (w 0xa14339813b02e2 0xe0c1b3401d8182 0xbc43394045811a 0x13b4099813b0aba) (w 0x176c1018475098e 0x30c3a4801d008a 0x11043c280b70182 0x3640c783870162)) (q (w 0xdf40e6404d85aa 0x13a436084d102e2 0x1bc31382f1843a 0x3640c780b70182) (w 0x30c04c80bf00be 0xe1c02680b10882 0x7640808724809b 0xdf6060836900b2))) (q (q (w 0x4ec0ec81ab0c75 0xe160b981710202 0x86c31d81fd0ed1 0xe1436084e9003a) (w 0x3041be82850ce6 0x7605a80b3031e 0x9ac1b583370751 0xfa42b7805906ca)) (q (w 0x156402387890026 0x1334360849b0a62 0xe1c16a818f0cde 0xda415b83e68027) (w 0x7ec41180590776 0x40408581330ce2 0xe1c009817302e2 0x16416d4013831e))))))))) (q (q (q (q (q (q (q (q (w 0x304009878706d2 0x63c00e86270166 0x110406c82d5009a 0x30c13380b70f0a) (w 0xd7a009c0b1070e 0x15740b8842d0266 0x10fc2b48567099e 0xb7417f8675033e)) (q (w 0x1e1c31a83690756 0x1d2406c844104ce 0xad408d40478162 0x19d41dd82d70ce2) (w 0x189c33782f505fe 0x1d2402383810ce6 0x2cc00e86270026 0x30c0c782d5009a))) (q (q (w 0x1e1405b80c104ce 0xe1c06c80b10882 0x104c160842c8027 0x19cc3c3840f0576) (w 0x13b4099813b0aba 0x304101821b098e 0x6340588785016e 0x1e1c12f401d81b2)) (q (w 0x26433780478f0a 0x13605884410186 0x131a0c7c18d05e1 0x1bc313426b8266) (w 0x2fc02f818f05af 0x176c00e863b0132 0x4c2d1803b01ca 0x1e1405b80c10186)))) (q (q (q (w 0xe1c06c80b10882 0x7604c87368027 0x63e0fb81990e69 0x30400e86270aae) (w 0x7604c80bf00be 0x26405f805f0e69 0x740fd819905ae 0x99c04c80bf0182)) (q (w 0x841c3804d016e 0x2c422080c30026 0x30c04b8440803b 0x11c220404d8162) (w 0xf8c33840478162 0x4041d583d107d2 0x15740b78405085e 0x13a427686c10a92))) (q (q (w 0x30416082b3043a 0x13402386730276 0x1d2433780130042 0x3641c3818d003a) (w 0x2c43c2826d016e 0x19c417a82b48567 0x17042d1836506c6 0x80c2ed80e50706)) (q (w 0x8dc325860b0cde 0x1ac215ac7370c4e 0x40c00a819b082e 0x79c20184050012) (w 0x13742a4816f03d6 0xad410d84e90d82 0xacc15e87370c4e 0x1e14060825f04da))))) (q (q (q (q (w 0x19cc09d860b0882 0x4c010804d008e 0x63400e87490cde 0x30c05b80d9070e) (w 0x10c1bf40138162 0x125c24e8035010e 0x2400a847f000a 0x872002c16f03d6)) (q (w 0x4c37780b70182 0x11dc22887ac8013 0x15240b184030826 0x4ec00484e909d6) (w 0x171413682850d12 0x80c2ef8383008a 0x36422087850186 0x7f405880130cd6))) (q (q (w 0x113416e83248013 0xfa434583e5046e 0x6640cf868708a2 0x1ce439984670202) (w 0x1941a2854d0e6a 0x1464058866b01b2 0x86c275816309d2 0x2dc00480c10dde)) (q (w 0x18ac00985c50026 0x140b8401d8026 0x11041a787270146 0x183432780d90162) (w 0x13a426e86c10186 0x30400986ef0436 0x169a002c009016e 0x2cc05a803b06fa)))) (q (q (q (w 0x10b416082bb0042 0x1a243c3840f0826 0x157400281330276 0x2dc060821b09da) (w 0x36405884410f0a 0x7400480130dde 0x1440e940058186 0x84023814e8013)) (q (w 0x7f40998161098e 0x99c0d581f703f6 0x1a1406c80b70182 0x30c04c80130dde) (w 0x2c422080050e92 0xeec0ba84b8803b 0xda414282b70d12 0x6c402c81330d16))) (q (q (w 0x99c0fb81f90332 0x143a4809901b2 0x8400e862b0882 0x4c05880c30f0a) (w 0x26402c853e806b 0x30c22080050e92 0x7ea01dc0350162 0xd40fe803b04d6)) (q (w 0x36405b80c10042 0x30c04c80130dde 0x2c422080050e92 0xee04c881c806b) (w 0x99c01d81ef09c1 0x11c00e862b016e 0x2fc02f80130d0a 0x143a48099006a)))))) (q (q (q (q (q (w 0x63c05884410186 0x18ac01a80bf00be 0x143a48099003a 0x30406180130dde) (w 0x160588441016e 0x1132009c10b0d0d 0x13c05e401d80a6 0xee1a285c2806b)) (q (w 0x10e206829d0821 0x1682022c23d055d 0xb3c21740478596 0x4e009862a809b) (w 0x1312043c2cb0559 0x3fa058c141090a 0x206c12940b38bf6 0x2de1da83e0816b))) (q (q (w 0x5ea061c1bf03e9 0x20ca06cc12d024e 0x107420641418422 0x6e4061414f8292) (w 0x5d61a585b08187 0x17520c7c34b0b85 0xec20dfc63f06e2 0x9cc15541e78a76)) (q (w 0x86e044855a83d7 0x156a133c2fd04a9 0x2640fc426b812a 0xad61d686308567) (w 0x9be13a826f0a41 0x1d9a15bc14b0efd 0x1640fb42d789c6 0x16ca16dc09b06d2)))) (q (q (q (w 0xfac21542f18696 0x6ea192c18d05eb 0x12dc24141bb8426 0xd8e06f85b286bf) (w 0x10021bec27306b1 0x3542d9437f8276 0x98435e43818ba2 0x106c406426984d2)) (q (w 0xfdc3da42818502 0x11221c2c0f30292 0xa0411a82f708b2 0x9361da85fb049a) (w 0x9342f8838f0dbd 0xa061da844908a2 0x94c14083130be9 0x4541f0881b07d2))) (q (q (w 0xed42fd80b3029a 0x98c1c24281849a 0xa0407981490f6a 0x6a40d7805500a2) (w 0x98e0d883b500b2 0x94c11682ff1001 0x101c131844f05fa 0xa1a131c24d076a)) (q (w 0x11ac224428185fe 0x10c206824d0502 0xbba021c3b504c6 0x20342fd8831076a) (w 0x98e12682530086 0xb742d983450afd 0x17ac31a81b1089e 0x116c0598117022a))))) (q (q (q (q (w 0xed4208880d02ca 0x17cc396883d08a2 0x10c131824f1036 0x20f2021c24d076a) (w 0x594059824d88b6 0x1af41da83e70256 0xed412642638086 0x46e0d7811a849b)) (q (w 0xfdc116801f1001 0xbfc225826307f2 0x2cc0a4811b089e 0xed41f3812b049a) (w 0x115a08dc0430d7a 0x107405941498ada 0xf9c09581a9049b 0x46c20680430d7a))) (q (q (w 0x116c12641a9876a 0x46c20681a90896 0x10c35e83e70256 0xa1415d4043876a) (w 0x6a606f86d88237 0x9361d686e50b15 0x1bfa131c3450b75 0x1aec3354281867e)) (q (w 0xedc22742878502 0x4cc010817885ef 0x10e021860082f3 0x602189c0650b65) (w 0x1a92095c12f0256 0x17da097c22d0516 0x8b6383859501c2 0x189a145c0330c49)))) (q (q (q (w 0xe443fe43858d6a 0xea61c68860870f 0x124a1f1c38f0fa1 0xe541f8440f8722) (w 0xfc61c586ce872b 0x1632174c22305d1 0x3ac058441b871e 0xb5e04b82d68163)) (q (w 0x1bc220ec3931015 0xe343f7444181d2 0x21e1c4808688b3 0x144a234c389105d) (w 0xfc18744758712 0x5960b2841e861f 0x12062408499006d 0xf5a249c36b06c9))) (q (q (w 0xa1412f4497875a 0x1266008811084bf 0x126e01081010301 0x76224ec0890ffd) (w 0x95a25cc06f035e 0x95e187812f825e 0xc3e1f0881b07ed 0x10321fbc03d0579)) (q (w 0xb3c32e414d829a 0x2d41f344c78b4e 0x13261398404816b 0x10e2188c3110661) (w 0xd142d9443985ca 0x13761e380fe899b 0x13920d0c1a101fd 0xfac23144e18966))))))) (q (q (q (q (q (q (w 0x1396049836689c7 0xda2289c84d09f9 0x4640e9451984da 0x124e16e849283a7) (w 0x7540eb81170341 0x75e0cf81cc8343 0x30e06180d909b9 0xf8409880090341)) (q (w 0x143c15840d9822e 0x1e42ee41178d9e 0x197413986768343 0x68604181a089bb) (w 0x14fe03580610b81 0x1f603e80830ba1 0x172a1c2c53f0709 0x1a1407f453f80c2))) (q (q (w 0x152634780fe8a8f 0x15360b887190559 0x11e22abc26d0805 0xbe4196455b8e52) (w 0xe5e1cb84a4865b 0x1ef2252c06b039d 0x118c0e583d708a2 0x159e0b1848b0a82)) (q (w 0x7522b4c0c90b89 0x722bfc1af003a 0x9cc34b401d80a2 0x163615782ad047a) (w 0x16562e580c90bf9 0x1a8a2ccc1ad0899 0x1436d45d180b2 0xfec20586728d47)))) (q (q (q (w 0xfee13683ab0826 0x85a1a6c34d0b81 0xfac14384670d5e 0xd5417183b28d4b) (w 0x19a425a84f706da 0x1a6c14285530aaa 0xfec0ae86590816 0xb4c16882cb0826)) (q (w 0x1574292842f0856 0x19b4325858b0d9e 0x19ac00286730756 0x10ae1f586a507f7) (w 0x85c27bc6a309d1 0x22c2c780b88aa7 0x11e43b987f88aab 0xe9234dc0050cd6))) (q (q (w 0xd2427e82d102b6 0x6dc24446a5868e 0x58c23384630d4a 0x1b3c2c4855d0a62) (w 0x854002866b0b16 0x182c336864b0d36 0x10ac0c9819107d6 0x103423988328857)) (q (w 0xd2427d46a58296 0x1a9430c46af868e 0xaec09985568d4b 0x119a2abc03d02fe) (w 0x1ac6217821d073e 0x162c2ae866b07d6 0x16240b184790546 0x21342b646b5800a))))) (q (q (q (q (w 0x118c1a381b708ae 0x1aba35dc21908ce 0x157421486b9082a 0x1dcc35d46af8b16) (w 0x162415181630d6a 0xeb4305866d08f2 0x19ac00283eb0856 0x196416085568857)) (q (w 0x1ad61a487e68aaf 0x5ea35ec1030395 0x3620a8c30f02a2 0x36608c830f01e6) (w 0x155e23485570749 0xc3c09880090e61 0xeac004c7110232 0x872098c42b0ce2))) (q (q (w 0x19ac3b984f789ee 0x1b7e00681128d83 0x1344372c1cb039a 0x7fc0cd821909d2) (w 0x13043608193109a 0x182c33683af0a76 0x19ac3b981690856 0x79a260c1310c4e)) (q (w 0x7fc080884d0c36 0x13a40c2821902a2 0x162436d86d90916 0x4c431384c107f2) (w 0xeac305866d0ee6 0x19ac002842b0ce2 0xfd41fd41318c76 0x1a6c10081ff0912)))) (q (q (q (w 0x182c33683af0a76 0x18640c6863b0856 0xfa435841518262 0x133c0b7810107c2) (w 0x11e427485590ae2 0x6340a8813b0db6 0xeac31d81310c32 0x19ac002842b0ce2)) (q (w 0x1b040c686a48263 0x54609883ab0ce6 0x72c0e684bb0dbd 0x6dc219816f8906) (w 0x6340c886bb08c6 0xc340e541e78326 0x1ae4080828f068e 0x109c1f085570806))) (q (q (w 0x79c1f483f30846 0x11e42c584db0a9e 0x14305866d0c96 0x64c0c881510ee6) (w 0x4cc2b8852d0c4e 0x13a41a681fd1066 0x10ac33880d90d46 0x6542d1866f0756)) (q (w 0x186409881850cd6 0xc3a06cc6c1031a 0x17ca095c3e10256 0xd1c27d4131870a) (w 0x1d5c20482ba82a3 0xb0416a85a3007a 0xc3619b86c683cf 0x1962187c03d0235)))))) (q (q (q (q (q (w 0x1e620f3c2cb03ce 0xe405d43fb85fe 0x1fec24c83d68857 0x1fa432c443387d6) (w 0x1fec1eb823b0202 0x44a24cc3eb01b2 0x34260c4830976 0x136c10c861b03fe)) (q (w 0x67c23c84f30546 0x112c00f865889a3 0x72c27e81991026 0x130c11b8101068e) (w 0x21341ef83e10d72 0x7fc1f4842707e6 0x14340b182190d76 0x162c2c482a309b6))) (q (q (w 0x134433a864b08f2 0x1dcc1e780090c4e 0x64c00286190cd6 0x182c3608191031a) (w 0xa5c20c401f8cda 0x1ae434dc3470833 0x196416587e508d2 0x12640808181007a)) (q (w 0x14b42ac86e307ae 0x19b432586db0b16 0x168c0c8818501b2 0x19ac3b98005032a) (w 0xfac360818d0c32 0x10a434d83a48d4b 0x1574298849908ce 0x13b4277853d02c6)))) (q (q (q (w 0x19b432584e909d6 0x1a9433844ed87d6 0x21a00fc01f09df 0xd2432c84fd051e) (w 0x130c010803d068e 0x79c42681810d72 0x86431381ff0232 0x182c336864b09a2)) (q (w 0x168c0c98191030a 0x63430c8773032a 0x11e415183cf0d82 0xed433a858b0a1a) (w 0x1436165824483cf 0x19ac00f81e709dd 0xd3200fc673000a 0x454165867109da))) (q (q (w 0x83401e84a70cb2 0x5ec0bf81fd0422 0x7c31d814b1066 0x614002866b0ee6) (w 0x168c0c686190322 0x7e33986c1032a 0x206c1f3803d04a5 0x1434357417f8302)) (q (w 0xf5c00884bf09f2 0x1b8c3fd84990866 0x14335858b0ee6 0x61406c866d0c96) (w 0x7c0ca85a30326 0x2433883eb038e 0x79e360818d0c32 0x1aec0ef84230801))))) (q (q (q (q (w 0x58c26882190396 0x1dcc15184db0a9e 0x19ac23c858b0b12 0x19c40bf8101000a) (w 0x61406c860b0cda 0x63430c81930322 0x189c36081950b46 0x1aba129c01f03ce)) (q (w 0x213407884fd05a2 0x118c0ff843388a6 0x58c10c84990d76 0x16243b982a30dc6) (w 0x1433584790b16 0x19b4325825307d6 0x64c0c881850c16 0x6542d1818d0c32))) (q (q (w 0x130a129c01f0d82 0x176c334842506e2 0x4cc047809b0802 0x7f40cc883303ee) (w 0x136c2a7834d0396 0x36423c858b0546 0x18ec0f38627003e 0x168c0bf810104a6)) (q (w 0x1dcc0028185032a 0x1b040c686190cd6 0x118c22a843282ff 0x1b8c0b184990d76) (w 0x11e42c585890546 0x614305866d0c96 0x6542d181930322 0x5fc33883eb003e)))) (q (q (q (w 0x18643358773000a 0x5420bfc6c1031a 0x3c42ab86b91032 0x7fc211842707e6) (w 0x19b432582190d76 0x6440c280d90c16 0x10c40ca85a30326 0x1dcc1fc817f0776)) (q (w 0x1b040c686190cd6 0x162c2a784790546 0x1b3c298858902c6 0x20ca0a8c01f000a) (w 0x1aec0fe842310d6 0x364305866d069a 0xfe40bf83bb0862 0x19ac3b981510c76))) (q (q (w 0x153c23c82a30d82 0x7c2c481630b16 0x153c200401f800a 0x1fe03f847a81b3) (w 0x5461c580d10af9 0x1320bfc0770e95 0x840c0404d832a 0x94e033847a83cf)) (q (w 0x144a0bec13302f9 0x13fc173434d85a2 0x100620b837e85cf 0x3c41d784550875) (w 0x9c24244178a72 0xc240a4402d805a 0xeb421f41498912 0x119c1848456884b)))))))) (q (q (q (q (q (q (q (w 0x152c202443388c6 0x103a24cc3ad0b0e 0xb40c344d18066 0x61e0d78828805b) (w 0xca2276c2730abd 0x1fb2277c21f0446 0x84080816b0302 0x1f8c28144f9830a)) (q (w 0x1384104450d80d6 0x11a270c1b30413 0xa2c2f5404785aa 0xc641c283128517) (w 0x144e0c686aa8627 0x836108820d0a8d 0x2052108c10b0995 0x6343fb4407880e))) (q (q (w 0x14e633c83768997 0xdce1ba837309f9 0xdd6018802b08f5 0x155e1e283c108c1) (w 0x157e334806b0c51 0xd62144c48f0511 0x161c2618753051a 0x20c31045a386de)) (q (w 0x182e0c686d88bb7 0x164a30cc19f09bd 0x21e2313c0db01c2 0x20dc3f2467181b6) (w 0xdc41f14675846e 0x20413c835a87c7 0x57e0af80fe8d37 0xf8e32383e30ba9)))) (q (q (q (w 0x1912352c10b092d 0xcc2f646af89c6 0x31c3e946b18c72 0xd8e06883628d77) (w 0xe0406580c70b61 0xe061a585be818f 0x3fa360c34b0b21 0xd2c2dd45ab8b56)) (q (w 0xe9416583808d8f 0x3542ec46d98746 0x22c0fc40d58b7e 0x18d614286348dbf) (w 0xcca1eec3dd0669 0x1bb6128855110b6 0x9442a8885b10ad 0xf3c37646ef879e))) (q (q (w 0x1bc61e483de8ddb 0x11720dfc1bf0c79 0x16fa188c7950622 0xb542c9445d8596) (w 0xc4e0e383128deb 0x7aa022c3930089 0xe2c35d41eb871e 0xe461c8869a8727)) (q (w 0x1ad2020c0510081 0xf0c20c43898712 0x14e632685388833 0x16321c5c38b09a9) (w 0x3b43bc438d871a 0x45e1c7811689ab 0xdf22c6c3b50891 0xdc42c9437d871e))))) (q (q (q (q (w 0x98c31d438f8b4a 0x18ee11e867c84c7 0x8aa277c4ef0c95 0x177a1ebc3d70022) (w 0x1bbc376469b82ea 0xbd617a867c8d6b 0x1aee253833f0a8d 0x1bb611b81010eb1)) (q (w 0x3fa067c0cf0f81 0x37c2dd46ef828e 0x1c1e07287fe8dff 0x127405e80390c4d) (w 0x1c2602c81d88c4f 0x34437487bb0bf9 0x1ba60c680c1073e 0x8d2386c03901cd))) (q (q (w 0x1552388c24b0e3e 0x1fac33e45558426 0xd8a38dc6450bfa 0x1fb2392c0c10ffe) (w 0x1ca639287278c16 0xcdc19f8331003d 0x1ba637487ec8e57 0x36c42580890bc9)) (q (w 0x1cb442585fc8e5b 0x1ca439380d10dd2 0xdb424a87468dd3 0x1f243e0803705a6) (w 0x1b6c29685850d72 0xdc003871a806f 0x19142fe867d081e 0x155c168884b0caa)))) (q (q (q (w 0x123c36d85710d72 0x20443b440378d9e 0x1c2224ac6db09d2 0x1cc39583330dda) (w 0x212c19b833f003e 0x172a36dc5890a82 0x17c3a585fd00c6 0xf415e8237064e)) (q (w 0x147416086e10cc6 0x7c36786b90b0a 0x7b421a86f88ddb 0x127c1ad801705d2) (w 0xdc33e808506da 0x123c3e486450d1a 0xb4c16886cf0a4a 0x123201bc5fd0d72))) (q (q (w 0x9b4125803705f6 0xf43a582bb057a 0x161416086e10cc6 0xc6434781690d72) (w 0x1b6c35486ed00e6 0x7ea01bc6e9092a 0x217a125c14b0356 0xdc02780570e56)) (q (w 0xb4606885f0806f 0xda17dc38306c9 0x13c31344958e4a 0x1ba401b84950182) (w 0x1bea24ac03706c6 0x3bc21f449f850a 0xb9421240ed81da 0x2e438680be884b)))))) (q (q (q (q (q (w 0x1aa602b872a8c4f 0x1b6e02a8057089d 0x1b8607080df0b21 0x17ea374c3ad0991) (w 0x25c40145fb81a2 0x1bc6378885a8ddb 0x4c235fc0730d7d 0x35c2c841318626)) (q (w 0x34c06e85928627 0x1bee038884e8b27 0x1a62189c3130b61 0x164c18944e789ce) (w 0xb46168865c8627 0x1b422c9c0d10be9 0x17321bec37d000a 0x3742d346d181be))) (q (q (w 0x19da06ec6e10b8a 0x3442b445938b26 0x16be0ca85ae8dc3 0x196a261c0050985) (w 0x13442fb470d8596 0x1b4434444d18cee 0x1b6600286d88e37 0x31c2ef80c50bed)) (q (w 0xd8c2b485f6818f 0x1426c80a88ad3 0x1c9606d85dc89b3 0x15f2393c18d042d) (w 0x69c377457d800a 0x15ba0d3c1f903ee 0xb74197456f8362 0x1bbe37f863e865f)))) (q (q (q (w 0x1ca600282cb055d 0x20ca24ac0050929 0x182a395c21903fa 0x14416460b800a) (w 0x1cbe10988648e5b 0x2a21abc00506ad 0x1405640a9800a 0xc860028320815b)) (q (w 0xe8a1d3c005074d 0x1405543a3800a 0x2be00280ae8157 0xd521acc00506b1) (w 0x141d24355800a 0xe8600283a0874b 0xca2193c005064d 0x141914329800a))) (q (q (w 0xd6e002835a8647 0xaba156c0050559 0x1415542af800a 0xac600282b08557) (w 0x1f2236ac0050da9 0x143e04733800a 0x1b1600286c48e6b 0x1fd2279c00509e5)) (q (w 0x1437c4737800a 0x11e600284788df3 0x161a2c4c0050b11 0x143674587800a) (w 0x162e002858a8d9f 0x1b4a0f6c00503d9 0x1440946d3800a 0x1d2600287ec8e73))))) (q (q (q (q (w 0x1ae2007c005001d 0x1412646b9800a 0x1d360028834849b 0x15320d4c0050351) (w 0x1426f454d800a 0x1aae00286aa89bf 0x156a24cc0050931 0x14108455b800a)) (q (w 0x13e600284f88423 0x16022d1c0050b45 0x143384581800a 0x144e00285128ce3) (w 0x212a30cc0050c31 0x1436e4753800a 0x13be00284ee8dbb 0x161201bc005006d))) (q (q (w 0x1442f4585800a 0x1d6e00287ea8eaf 0x1b3a002c005019d 0x147419340cf8512) (w 0xe1409885ea8513 0xe160c087488263 0xe36139838d0ce5 0xe923b2c34b0b9d)) (q (w 0x173a3b4c2c306de 0x1d3c1d245cf81be 0x3c40ff82168ed7 0x42409a8139090a) (w 0x133c0b981710206 0x12a423c41358546 0x1a2a10bc0af02e7 0x6f423b45cf8b9e)))) (q (q (q (w 0x4960a58124837b 0xaba3b8c13b03d9 0x1d3e16583a70e9e 0x99613282610f89) (w 0x1c8215fc299057d 0xb941ab47738296 0x1dd603c850c86af 0xd6a3bbc2e506b5)) (q (w 0x12a405544a18942 0x103a3bcc2ad0a22 0xca2250c0830942 0xdec376477b85ca) (w 0x14dc2ef46ed846a 0x15942c4477f8c7e 0x1e161b583a48f03 0x1e1e21786a30ab1))) (q (q (w 0x10b23c4c14b0e55 0x65427b442d832a 0x1e3628e86ce8f17 0x161a1c6c38d0559) (w 0xcc05746818d02 0x1e463d9858a8f1f 0xe923c9c54f0b15 0xb2c1d3479585aa)) (q (w 0x1e6e28786ce8f2f 0x3fa3c8c2730f21 0xd6a105c20f0416 0x1e76172820f84e6) (w 0x1e7e31486250c66 0x17d42ff879d0c01 0x2b42f545ff8be2 0xce419e84fc8c03))))))) (q (q (q (q (q (q (w 0xb2416284fc8f3b 0xb260288852858b 0x35e06b82030d55 0xa2611e82890d9d) (w 0xa6a3d3c5210641 0xa6e15d82bd04c2 0x4361d9810d07b5 0x10123d4c0c50a6d)) (q (w 0x157c2fa47938f26 0x7b22fac459064e 0xc0c17547ab833e 0x120a175c3270652) (w 0x29c12981e903fe 0x11e424884d509e6 0x72c0ef8218814f 0xe0c27241df8242))) (q (q (w 0xc0e363879683d3 0xe12272c2130dbd 0x11da36fc185031a 0x19623cbc3cd0796) (w 0x199c3328663084a 0x1d8434346598cb6 0x1ccc24983228ccf 0x1dea249c5890a36)) (q (w 0x37c22e4761847a 0x17ee2fd868488bb 0x10ba023c047098d 0x52c20644c78582) (w 0x103e0b9840e8ef7 0x1dbe093876f01fd 0x1c4a193c065064d 0x1afa01ac03f006a)))) (q (q (q (w 0x1dbc0ec46bf84a2 0x5840d6801d0afe 0x166402b883b0f7e 0x15fe0fe857c82c3) (w 0x16660d6846f0895 0xf1c0b081c103b5 0x6b40ec81d5024e 0x166436d883a824f)) (q (w 0x1f1a093c127035b 0x11bc0b041c180a6 0x49c02081c1078e 0x5940a0841e8083) (w 0x50619f83a2824f 0x12320b0c33f074d 0xeda0b2c22f05da 0x70637b82f907ba))) (q (q (w 0x1c1a0eac2131041 0x8cc0b241db8112 0x50e075814282cb 0x17d2117c03f04ad) (w 0xf4c12342338632 0xbb627c84a484af 0x19a20f3c18503cd 0xc661c682af0c76)) (q (w 0x1b641c6c6a30a59 0x196c0418638874f 0x20c10743dd8be2 0x107e0b980aa841f) (w 0x118a237c0610da5 0x8f419045998d4e 0x16242a083da8beb 0x10fc0cc873c87b7))))) (q (q (q (q (w 0x18ee21883ab0772 0x19a6318806b0bf9 0x6bc17e86bf05ed 0x1ec03e85d485ef) (w 0x176203dc1a10c7a 0x4ec2c0407d8406 0x17562ed86288343 0x10b2175c23f05d5)) (q (w 0xf5c1ea442d859e 0xa3414a83fe87af 0xa561da86da851b 0x16c62d880db0b89) (w 0x16c406f80d30bbd 0x191c1d686448bb7 0xad615a86328db3 0x1c82383c33f0d71))) (q (q (w 0x99411a4721807e 0x1e34194476f9086 0x1ebe0d888528f5b 0x9a638b82690469) (w 0xb9438bc08306b5 0x1e063c0843e8f67 0xa440ae850704f5 0x62c278415d8786)) (q (w 0x1a5421c866c84f7 0xa461e283bf0cf2 0x1d2213dc27b08f1 0x147419144398c16) (w 0x35e0ca80d689e3 0x141e029804f0f41 0x19b62ef80df0b61 0x1b6c17f846d0891)))) (q (q (q (w 0x4a424a811e88db 0x87417683948253 0xbb615184a909b6 0x1a561f5833f0db9) (w 0x5d433687570bbd 0x1bcc19a41758bbe 0x184356466d85fa 0xb2c36285ba8d5b)) (q (w 0x3bc26486128d8b 0xdf432e40ef81d6 0x1dac156437d8d12 0xda41b2826d06d6) (w 0x14b43c283608de7 0x2ac3bc861f04da 0xc9a1b0c6f300ee 0xd441554327868a))) (q (q (w 0x6e60dc873c86a3 0x1d5a379c7310929 0x12522e7c5cf0eca 0x173c34547658232) (w 0x30e0b380c28b9f 0x1b4c2be81e109e5 0x1a2e01f80b482cf 0x5ec0e980c303e9)) (q (w 0x9b43e740c38232 0xbec1c182dd06ce 0x125c211855a83a7 0x1b723bcc58b0dc6) (w 0x1e6c0f54785866e 0x336066878a8f6b 0xcf41cf826f0555 0x143c11e82890652)))))) (q (q (q (q (q (w 0xaba144c6cf0a3a 0xd543a28031047e 0xcf41cf83390736 0xdb41b78746855f) (w 0xe6e15785f48673 0xc7402280310511 0x1474292839b073e 0xe82018c6cf0a1e)) (q (w 0x434137404586a2 0x12d41ba82b104e6 0x11416382c30e8e 0x1b3c2c585310dc6) (w 0x11611e82df05ca 0x16c4086c0890855 0x30406e85c506c6 0x1b3c287804484df))) (q (q (w 0x16f42da826f0b6e 0x1702022c5c50b8e 0x16c402282898436 0x1162e280c106c6) (w 0x9bc2db80310511 0x16c42e385b5008a 0xc606085c506c6 0x17141b1821b0b61)) (q (w 0x8542c040458182 0xac09c8085026a 0xdbc16183a0810b 0x15bc0d887548273) (w 0x5a404286ff0116 0xd8c2e385bd0b6a 0x21408685b6810b 0x8fc18d81390a42)))) (q (q (q (w 0x3042e385b50472 0xb942e782dd06c6 0xe7400a8358810b 0x22e13a82ab0562) (w 0xb0c1cf841d0f4d 0x1632086c2ab058e 0x9cc2e6880d08d6 0x214045810d04da)) (q (w 0x14b4287851d0a4a 0x16e423c86a30d9e 0x17142d885c70b6a 0xc42e582dd01ba) (w 0x1142e082e50b9e 0x149415783228063 0x17c367850f0a3a 0x16d410d80b90b82))) (q (q (w 0x30421585b70b8e 0xc41b1808906c6 0x17141b185b1093a 0x20fa018c0c101ba) (w 0x16c401885bf0112 0xc606e85c506c6 0xc42e1808d107d 0x3742e283630b62)) (q (w 0x4d40fd86fe808b 0x21c2a685110266 0xda4136845d031a 0x2e4010805100a6) (w 0x171c2de85b50fbe 0x23421585b70b72 0x30424e80310b86 0x3742e283630b62))))) (q (q (q (w 0x173a022c0450b7e 0x1f8434040858dee 0xe8a043c19f0f56 0x173a045c735071e) (w 0x208c2e7410d889e 0x8e613385ce8273 0x112019c033083d 0x1fec322423f80ca)) (q (w 0x9be02f84f284cf 0x173a13ac2f90b9d 0x116c2e741a38346 0xabe22585ce8513) (w 0x173a158c4490b9d 0xed42e742df889a 0x6c60d885ce85f3 0x173a18dc4310775))) (q (q (w 0xbcc2e74351888e 0xbfe17f85ce85e7 0x173a17ec2fd0b9d 0x1e8c2e741af835e) (w 0xd8e21883b886b3 0x173a1b4c7d90b9d 0x1a642e742ef85de 0xe7641e85ce8737)) (w 0x173a1cfc6e70b9d 0x2442e743a190d2 0xed643185ce8123 0x1dcc80f0b9d))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1585320401054195729),(4,127008761110703),(7,846849518089030855946956030024),(9,1035927976296177703),(14,16376553623),(15,1753174),(17,932357836364963985),(22,247607957051781782249547227151),(24,6107176984),(25,355810211233259546),(26,113811198836895),(27,126456118911008),(29,119852807954519),(32,16308986039),(33,1058472916629209118),(34,270360),(35,13825605713),(38,202317119479825),(61,8043618172539943247899),(62,927827290380279867),(63,117570471193471488694116358),(66,1017933926738837618),(67,66499000275189672045895722),(69,106393515609144217955926048),(72,120960977182834),(83,136123914096138964260731154650329780404230),(84,1288047087694594070),(85,1288047087694594062),(86,1288047087694561294),(87,1288046537603203086),(88,19949416053143706691256326),(89,810742502202261534),(90,1040455773099507878),(91,1094503917638443174),(97,69823841746828046554751146),(99,10604478497),(102,253969),(103,409845160357371918),(106,927827291655487521),(107,3959660561),(108,1914089222441812010),(110,1179681),(118,203417369329699),(119,1630431714076123171),(120,14905419600110310195234),(131,1612345298024587305),(134,124258908258418),(136,10846928735012546469894),(137,10847144907794660253702),(139,409871001766641678),(141,1058466322915647630),(142,1035928531555958934),(146,1058448728514699406),(147,130307833036987),(148,126455045496929),(149,1040455770481934478),(151,70730646931632093518160014),(152,117659959279639),(154,8782530966338483356790589680271374),(155,264949393987766175309473579014),(156,102815746965618),(158,6862832853051513225232),(160,1585320401323089952),(161,262473513392659557448776220682),(162,10994736881380184383498),(164,289712427268387664956875931682),(166,8707921672960638042284),(167,129207784300717),(168,6510051359),(173,7464189208565672839403260449718338),(174,2211005499581924213504224828604426),(175,1026919682966642856),(176,1585320400987488288),(177,3449209),(178,120410953392282),(179,265742616732360726),(183,51509653890049695051188111275354030114),(185,287),(186,1277980),(188,792729752825061391),(190,792729752825872427),(191,932341340804661275),(195,133605831172279),(196,102816485294234),(199,119853277724761),(208,481918149437284378),(209,100617462112370),(211,73450656103665879947215002),(212,6509953049),(214,133605830910135),(215,12282388594),(216,12550824050),(220,8523229028602338467990),(221,120409073991837),(222,8929287102147990094003),(223,981886983817895994),(224,73450877604221746274427030),(233,61484137579594074254026127533993844763),(234,120409074057373),(235,1396179110363324438),(237,100615985537169),(239,792375319070627035314632597536),(243,96218407903247),(244,120410080764061),(245,12322906976431257542726),(246,32438948806682),(260,247606446115881701997610811420),(261,1026924631440031901),(262,103916399558752),(263,104576031409769848825667615),(264,463901001410535438),(267,17044175241230),(269,118208238706845),(277,247614002861602096447494873094),(278,10604380193),(279,70730646931632093517963423),(280,1777869),(281,846816880043695580120248672326),(284,1035946125620854898),(287,47832447066135),(290,12027664488512367419398),(291,12027736546106405347334),(292,12027736550504451858438),(293,1058448729051619482),(294,517972787932479526),(297,117570471175457090184601610),(298,1035946125889749142),(299,98531328466168114862940166),(303,8670996655768945770638),(305,117660227149882),(306,1058466323519627465),(307,13208904686951492796474),(308,8966176092744169758924),(309,118210050654367),(311,10133889074),(314,120410953375858),(317,3154378769),(318,32039412254177977467789318),(320,729175),(323,1753177),(324,16443154546),(325,7600878300365559554063),(326,1630361895557537869),(328,1666464917665529957),(330,133606435250331),(332,8634058125027915120782),(333,8412710712440176369806),(337,3547457),(341,1504246261309063238),(342,1504246261309063182),(343,134155586650226),(344,134155586912370),(345,986391685037899935),(346,8634112154473641828406),(347,8670987648019868377263),(351,1053962173465280654),(354,15052993570294656000066),(356,1058448728514576535),(360,113260301500449),(363,1053962723153674399),(365,120410080772283),(367,134154512908402),(371,1824007332880351315),(372,34458075595187426402336840),(373,846853145309220564802562342919),(374,1950106471098482719),(375,124259244089458),(376,86867928883230),(377,120410819158130),(378,13577839586018541125680),(379,1094503366741582007),(380,129208120270962),(381,120410617389210),(382,14430134386),(383,14698569842),(385,12987345550753831272480),(390,1585386372356243487),(391,8670956117324985655441),(392,1103514964042612886),(393,10470162465),(396,827014676889565655717609332750),(397,15705333875),(400,1540279456911474758),(401,1540279456911474710),(402,202317388111919),(403,1540278906014588953),(404,1540278906820018198),(405,8412692696942356586638),(406,8966144560948835467414),(407,972895727079022663),(412,117269494288334069109948482),(422,2028481146123219314910669719347234),(424,124808731189362),(426,1558296054712647754),(427,517964540790104090),(428,986406529451376754),(429,1558295504352788506),(431,12064621012759039246370),(432,542281209391555010140188172302),(433,15436898419),(436,945869733147590762),(441,123314123386407213708361757),(442,14351922710003631538191),(443,247616118703174372530829410332),(445,125359158419656),(446,8634004020802041372698),(447,13355929156955920621615),(448,113256207949902),(450,96768164479022),(451,12765561280205473407007),(452,1585320400450560032),(453,29319845686869884500394006),(454,353),(455,8043483056850581823504),(456,12765628834200420605963),(457,10551974491763392094230),(458,10551929453568162258958),(459,23879015370781403396653070),(461,986407080079966322),(462,16376414322),(463,118761685704818),(464,8080646800015688802418),(465,1585320401323098144),(466,1585320401323032608),(467,113256207974432),(468,12618090910408166268950),(471,194620672491619),(472,194621209362531),(473,194621209395299),(474,103366643630194),(475,15705358563),(476,124256962101362),(491,59485062437019639940397353020015870024),(492,468430992001515558),(493,56631426072614),(494,8043708259925788049435),(497,7018293135022669957784852675117087),(504,28723388447),(507,936862535235526801),(509,133605428519099),(512,13355924648405873582125),(515,130305953980587),(519,409860003831472142),(523,67133518563449852033142546417290903586),(524,32947139713123221101887532),(525,4243215057748501389391),(530,111829881547431942942285874),(533,788217906391629969),(534,202317387915281),(537,1693557976705335348),(540,1425440),(544,255045873673483133110347685898),(545,12215115830),(546,16443400371),(555,1675403390463148084),(556,12618090910408166268998),(564,1585320401323024416),(566,16309305563),(567,247715573772009497),(570,53332488683599),(572,432),(573,1751936541212622854),(574,166029410254886),(575,1769950939722104838),(576,193138595101796550231355113478),(577,14315123789751604543522),(578,1823994135250550790),(579,1842008533760032774),(580,15089887040847405711394),(581,3449143),(582,1026941125658214554),(583,3514655),(584,3547451),(585,66194370657973198062354454),(586,15436537953),(587,13208386729564038815782),(588,517972787932512298),(589,96768767614991),(590,100616052662429),(591,8671005662968670707854),(592,27506087995559712257204238),(594,1396163716931960863),(595,963869287847886934),(596,3547423),(599,14499591230488700059682),(600,14647165183078376472610),(601,14794739135668052885538),(602,3187043),(603,3187015),(604,133602945056927),(605,3186983),(608,2069053383298060412922936460328966),(609,53332488618016),(611,202324166115376),(612,13355924648408021327914),(613,1657384043010449455),(614,86867391995934),(615,3547439),(616,708167594758010030823435526176),(617,3039543),(618,2028404386284037923462673126735878),(619,1058466322848465038),(620,2029313002488157388822),(621,3547447),(622,981897975645864011),(623,32989308665882),(624,247606446115877198397983440924),(625,25233883239),(626,102815747006621),(627,601708682971479263127449272524),(630,109411771653779054783848495),(631,188030850195478),(632,1932092624492707862),(633,3691397142),(634,247613398103517356855681695750),(635,393248),(636,3288653839),(637,14942313105852063088706),(638,15052993570294320398402),(639,3318099),(641,10551929453568162258970),(643,129207314800791),(644,206715166138455),(645,3383631),(646,3209981194294905790490),(647,3514703),(649,4026916896),(650,963872580207853600),(652,120410617364555),(653,3449175),(654,3514711),(658,3514715),(660,916177787583101432530488442964),(661,14942313108601580388418),(663,123615100291544634567647238),(664,3514721),(665,1396163716932059167),(667,175925820129309),(668,65889888668765151050661916),(670,3383655),(671,1035883993079472151),(672,3449191),(673,11585073225236054728730),(674,2941275),(675,98967590600800),(676,1035926881885814886),(677,3416427),(679,3481963),(680,125908511481958),(681,491568),(682,102815075917981),(683,25233760344),(685,26391433527334),(686,3481969),(687,8043744286519219970071),(688,57179973615633),(689,3416435),(690,3449203),(691,15533252941954410799142),(692,1294369),(697,1053944579131490446),(698,1040449725315760270),(702,491552),(703,1548320),(704,32989308600346),(705,14497276102),(706,53332220174368),(707,416),(708,420),(709,424),(710,1099011915513651410),(711,103366643630231),(713,119857371365409),(714,126454441230369),(716,206723622010976),(721,436899196801646618),(725,810742502202146832),(727,128652524994609),(743,1982578),(744,14497276083),(746,8043618185727237677083),(749,1277985),(756,846779544954421390),(762,12618036865563303231567),(765,15369224225),(767,7018312956572696246439134701535258),(768,86444911428887246354432014),(773,385056),(780,517946946456313882),(781,1396179110363324454),(782,8523422700980246069390),(783,3383583),(787,788217356434489494),(794,8670987648569691291822),(797,111834013960417611940257874),(812,7505090787060779112545627602010162),(819,1053968764360220768),(820,8486322015906839584791),(822,1094501717473943702),(824,53330273763357),(826,111229698818180833809653831),(831,1026937277300465809),(837,69823804974932690222702735),(842,6913007703),(845,10469711900),(846,1504255607157899334),(847,196819561537571),(848,125359158403281),(849,413),(850,108203104088588605979025455),(851,15435898976),(852,85222218276953),(853,4026925088),(854,86441553675610017862246425),(855,1693479916211699770),(856,7600896314764337471503),(857,837722313356206107),(858,127008761372879),(859,27649245216),(860,53332220182560),(861,963869287847886937),(862,1396146124410445865),(863,1094501717474140343),(864,79171347488784),(865,3088737),(866,6862652719513188384800),(867,102261091672122),(868,206715971493976),(869,1058456975590146147),(870,118207567044679),(871,428),(872,128649974784033),(873,17594266632214),(874,17594266599438),(875,1058466873409683663),(876,8634112156672665083962),(877,16309305499),(878,852056),(879,11141234737),(880,270367),(881,3481959),(882,93702598165046504173453352),(884,109412029908202684592807978),(885,1094495670428688586),(886,1026941125255561375),(887,12482723873),(888,127008761389254),(889,828762948495392865),(890,702640713217220636),(892,950360),(893,133605160050847),(894,11142297321521979711530),(896,11142315338119512449038),(897,21475221536),(898,10738720910),(899,53332153073696),(900,116010759012502),(901,968374535870169230),(902,981897974974726225),(903,2629947),(904,68916852360328629752225946),(905,932341340871843994),(906,1058449279075868826),(907,12765556771658043711519),(908,2744623),(909,15704342561),(910,1040449725382910154),(911,120410416455834),(912,8486434619096563007647),(913,3481903),(914,981870487184031777),(915,21475328047),(916,1504255607157866510),(917,175934411194400),(918,53332488609824),(919,16308986013),(920,1040432681274695830),(921,53332488683552),(922,1585320401054203921),(923,47832447205401),(924,1504253408134668358),(925,2547999),(926,1040432131183337622),(927,1026941125658230984),(928,1044962122311000233),(929,117659958714422),(930,247615514018881117783834509318),(931,14315123807345938333762),(932,1425454),(933,932341340804694166),(934,63779392733266),(935,3579064710502268796942),(936,532377691032703401500782886926),(937,843864),(939,6510280736),(940,196819494158374),(941,409860003831472150),(942,8633787858466026315806),(943,8523422703179806228630),(944,103367400792108542871592982),(945,1040450275608436886),(946,100617059360865),(947,1053962723422486682),(948,12986944727088460570656),(949,1508759207657734176),(950,23019192408),(951,8670996655769617293516),(952,481917599077490714),(953,8671005645374336917646),(954,26296313540144351720759325),(955,12765664862997775466522),(956,34760639186070445586989094),(957,1062978719843836079),(958,11142315338119445266446),(959,1441254145809711136),(960,63228495937586),(961,13208332681418425950255),(962,1777768),(963,6979977264),(964,1441281085925613600),(965,262161),(966,343),(967,10551893420373029634070),(968,486447589735653418),(969,58830449360938),(970,1585320401322639377),(971,15369732284),(972,120960977617083),(973,335),(974,123314123386405015691821122),(975,7018293144695921571928420030791706),(976,1058466323049865370),(978,8412710711340798976150),(979,465522895143708307142464802077541291606022),(980,175925820121117),(981,517946396431958042),(982,47834259308566),(983,1094503914618085530),(984,25234940008),(985,104576326557677776622018591),(986,481935193277063238),(993,1094495120471548054),(997,1040450275608510671),(998,29319698112943136233275424),(1002,87421711687822),(1003,1040449725517127830),(1005,129207784661197),(1010,1657384043480358991),(1017,87421510402081),(1021,196819494387782),(1027,252563344724350999822212349958),(1028,118761684885527),(1032,21476384800),(1036,1630361895557636173),(1037,127008761258150),(1039,121508585685146),(1043,14765744330),(1045,120960977158219),(1049,12617998506),(1056,1044962122311327951),(1059,1062970472500002995),(1062,1842027226665984034),(1064,86441553801713007995387935),(1065,1058448728716075162),(1066,13355924648406880313355),(1068,127008090284239),(1070,127008023109787),(1074,133603280773277),(1081,100062068416566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518852,get4 s2518852 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518852 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173a1ddc7c30b9d 0x742e7432d865a 0xfee1fd85ce803b 0x173a188c4310621) (w 0x61c2e7441d8b1a 0x107e36d85ce830f 0x173a223c8650b9d 0x69c2e744498dd6)) (q (w 0x112e27385ce834f 0x173a226c5670b9d 0x10c40de444f8df6 0x2de05b85ce837b) (w 0x173a22dc4310bfd 0x10c432c40418082 0x7060e085ce88bb 0x173a235c6bf0b9d))) (q (q (w 0xbdc2e744e78e5e 0xa5614a85ce85ef 0x173a288c66d0b9d 0x10c4148426984d2) (w 0x10c63d785ce8523 0x173a0d6c1ad0b9d 0x12e42e7446d88da 0x148617286768973)) (q (w 0x1872026c6a70099 0x3042be454d807e 0x159e41981fd04d6 0xcd411b87290d11) (w 0x1b3c28786650042 0x25403880bf0e96 0x1aaa2b7c5670296 0x1640fb81fd0b5e)))) (q (q (q (w 0x3042b3814b0ade 0x1c405f803904d6 0x70c02e4567812a 0xcc402d8317013e) (w 0x1642bf81f680b7 0x16e02d81f680bb 0x39c35c86850415 0x20cc19b80c1008e)) (q (w 0xc6c1f0874102ee 0x954198805b0362 0x9ac060874b00ba 0x2fc2b383f90072) (w 0x17202dc09500e2 0x17604a826b0182 0x1741f487850661 0x1d7a02dc07100b6))) (q (q (w 0x30410d405d812e 0x2fe0cf84f2813f 0x3662c583ad01b1 0x39e02f873d0abd) (w 0x70e323824d0c89 0x1882135c3eb092d 0xc5e32386450d4a 0xc21a6c2d30699)) (q (w 0x18e2018c54701be 0x1dc224bc63f0b0a 0xbc0574547833e 0xea63c683a88acf) (w 0x6022b7c0190eed 0x65e08a81970072 0x16e422180c90bd5 0x16be0cc82de8b1b))))) (q (q (q (q (w 0x112158c2dd0561 0x103c2f545b181be 0x17922dac6210c52 0xcb22dbc68701b6) (w 0x16e6042841f00a2 0x15cc30a45c18c5e 0x7041cb80210516 0x8d413f82830c4a)) (q (w 0xb7c11b8261062a 0x1542f583350776 0x1dc1fd8097009e 0x1634224836504da) (w 0x16ba0e0c2750c5e 0x1614315426188a2 0x163419b827f8c4a 0x17c03886008507))) (q (q (w 0x14d4254835d065a 0x1634317862b0746 0x840e0836b066e 0x2ac04b85ea8517) (w 0x84145835900ee 0x14d425486a10536 0x1634317862b0746 0xa0c0e0836b066e)) (q (w 0x1f2c28383b68507 0xa0c1dd85c104ea 0xdac2c6872c8507 0x18ac14186250382) (w 0xb84185874c8383 0xa2e172800e8507 0x4aa13fc58d04fd 0x144313429b8d16)))) (q (q (q (w 0xc6c0a5885309ca 0xb7e3a480950536 0x83435d80db0ead 0x1394419818902ea) (w 0x3043ab4189812a 0x17a405d8287041a 0x45404a818902ee 0x17220bbc74905be)) (q (w 0xf1c1ce418981be 0xdac23b42df879a 0xc5602f87f285c3 0xd6634281890d55) (w 0x10aa1aec33f0ead 0x17ec2f185ab011a 0x3dc06080db01c2 0xe5e34280fb01fa))) (q (q (w 0x80c23b83830bc5 0xf341cb857d03fa 0x130a1cbc6430796 0xdac27b839d869a) (w 0xd1c0fe81ff08ee 0xef41e687570afa 0x1a14329860f0796 0x3f407b8030877b)) (q (w 0x19ec32183bd01f6 0x7841ab4031872e 0xe0c2a4867b084a 0x40423b83e106d6) (w 0x156c2f181fd0aca 0xf1c33883590b12 0x1a141e583c9079a 0x3ec07e80f7031a)))))) (q (q (q (q (q (w 0x18ba1cbc7490276 0xf3c2ad810b092a 0x1d2409d818d0d0a 0x11f438c81ea877b) (w 0x198408082370596 0x1a3c2a883e107be 0xf241e3867b077a 0x19bc3a4813b0d0a)) (q (w 0xe0c23b4397872e 0x19c41ac85e303fa 0x5340c68693072e 0xf341e380310e92) (w 0x190c34280fb0796 0x624342403185be 0xb7e36f84f6829b 0x210401e8037023e))) (q (q (w 0x11a43ca86610b56 0x2cc1f885310792 0x3ec07e80f700b6 0x5343428031078e) (w 0xdac2bf8796806f 0x182a01bc14d006e 0xde01b8749029a 0x84c2f180db06b9)) (q (w 0x1a141e583cd08ee 0x3ec01b84a70062 0xc61b580f701fa 0xdc34286bb0e65) (w 0xc407b80fd01f6 0xafa018c6850312 0xc411a40378042 0x3de01887a48167)))) (q (q (q (w 0x3fa07dc03106f5 0xc435040fd8062 0x47e018861c81ff 0x12320a6c0310e7d) (w 0xc419541898062 0xcae018832c846b 0x69a196c0310e21 0xc422541a78062)) (q (w 0xdee01886ec86b3 0x57a105c0310415 0xc433f415f8062 0x97e018825e872f) (w 0x1dba134c03104d1 0xc42a643bd8062 0x176018805c878f 0x73a018c0310b71))) (q (q (w 0xf942fe43c980ca 0x40411b83d307d2 0x16cc1e483270dba 0x1b3c28e847909b6) (w 0x13ba1e4c5f3099a 0x16f21e5c64b00d6 0x6a42de43418682 0x1942de41a98c9e)) (q (w 0x1c5a1e6c64b09de 0x16f21e9c2230442 0x17c1c54345868a 0x5fc2f740f781ee) (w 0x88c11083d306b6 0xe2e1f487b082ff 0x6a21efc0c90b79 0xf8630b81a9831a))))) (q (q (q (q (w 0xf96327879b0d39 0xf921f8c69d0c9d 0xe821fdc221043e 0x9d4142814d04ca) (w 0x16242a087fa84cb 0x112632a8225043e 0x1a7416580db0ed5 0xdac1c1864f0bae)) (q (w 0x1e82225c221043e 0x7214ac29505fe 0x1f5c19b846508a2 0x193c34e864910b2) (w 0x9d42248221043e 0x143c28e8163079a 0x19321e6c6cf0b12 0x1d2c03b809706b6))) (q (q (w 0xf2c27785ef00be 0x14741f082230442 0x1ab21e5c6cf0a4a 0x193c31b85ef0196) (w 0xb2403885bd0c9a 0x123c1f0811f09ae 0xf2c42e82510d9e 0x1432740cb8892)) (q (w 0xfc01e85ef0b3e 0x1b3c29883e10196 0x11241e58859066e 0x32c18d86f08197) (w 0x11241e5885904a2 0xb241f286488593 0x1922164c221043e 0x88410f80cb07e2)))) (q (q (q (w 0x5fa065c6cf0a1e 0x139c31b81e504de 0x1a741b886490bae 0x19341ad83550c9e) (w 0x32c32b8793079a 0x1b3c28785250592 0x88c1128221043e 0xbe401840cb87c2)) (q (w 0x7961a0832082ff 0x88c10f85890a36 0xb26325864f04df 0x25c2f7830d073d) (w 0x14b4165844b06ca 0x884327869d0a16 0x9d40658623043e 0xb0407b430d8592))) (q (q (w 0x14b41d140f786d6 0x2ac1cf861f066e 0x34407b811b0042 0xdac03b80970bde) (w 0x32c31186d70f42 0x192416482750c9e 0xc3432482f7061a 0x25e06586230592)) (q (w 0x3de06580410c45 0x8a410f878d0f4d 0xc00086070ca2 0xd1404b864d044e) (w 0xf7c25040018c96 0x25c32682230442 0x472001c0f70c6e 0x1d401f81af08d6))))))) (q (q (q (q (q (q (w 0x188c01080030bde 0xe00086490196 0x19541ad85450ff5 0x1d4385811f00ee) (w 0x88c1128221043e 0x25c32680cb0c46 0x47600180010c92 0x1fec32a8073023d)) (q (w 0x17bc1e985230dc6 0x19240008003023a 0x32c3118225043e 0x3dc31b80970c9a) (w 0xd2c3e6400187f6 0x16f4110821f059a 0x2e4072859f0182 0x32c31180750112))) (q (q (w 0xfc13d86168007 0x30438580030c92 0x22405c80e50b3e 0xe065862300ea) (w 0x193c001826f0c95 0x88c11287808007 0xf6a000c1990002 0x185a04bc225043e)) (q (w 0x25c32a873d0c16 0x1d400081d90202 0x175c06d826f0c96 0x193c06586230006) (w 0x87c0f2864a8007 0x3fc38e40978446 0x79c05640db90b2 0x2b615184a9043a)))) (q (q (q (w 0x2b428f8073012d 0x344000873d00be 0x46432780030bde 0x6a430b80cb0c46) (w 0x20405540018892 0x11bc2fb40038052 0xcbc21f40818b8a 0xb0c1d2409787aa)) (q (w 0x410a839c8197 0x64c104837101ef 0x34c29b40ff8322 0x4761c582ae81a7) (w 0x2ce05982690ec5 0x8c40d4c2fd0661 0x2ce17c82ef0166 0x1ccc35c83710e19))) (q (q (w 0x79e000837483cb 0x201a10fc05f023d 0x1eb419e80150016 0xb941d486d50da6) (w 0x97423042218002 0x2f2111c3ef07aa 0xa2420e422580de 0x66422882ae844f)) (q (w 0x5439c84f48453 0x1d1408b835506b6 0x417283430676 0xc12983388463) (w 0x1ae4399848f058e 0x2a2137c0010d9e 0x15d213dc1cd0e76 0xa7c08d42898532))))) (q (q (q (q (w 0x8e41db83bd0dae 0x15402780850776 0x10240bd408580ae 0x9340e4832882f7) (w 0x1df4016855a849b 0xb6000858b0e46 0x2ca14cc1190971 0x409b429f80e2)) (q (w 0xabe000852a826f 0x121a163c0010909 0x40ad42c98002 0xb36000837682b7) (w 0x1d1a17bc00109f5 0x427e42fd8002 0xca6000847a861b 0x14ba197c00108fd))) (q (q (w 0x4058433d8002 0xd0600084408163 0x1352129c00104a5 0x403f43438002) (w 0xd16000841880ff 0x4d21aac00106e5 0x405341358002 0xdc6000879c814f)) (q (w 0x1202162c0010589 0x41a643738002 0x60008338869b 0x98637c826109e5) (w 0x144203dc0a300f5 0x16c0bb433980e6 0xdde03c858086eb 0xd921c5c06b0da5)))) (q (q (q (w 0x1b343ac439d84ea 0x55c058439f8ea6 0x2c613984c907fe 0x5c20abc5730e91) (w 0x13c20c5c18b004a 0x1be427986cf086a 0x10d40e6427380ca 0x114415843a588ca)) (q (w 0x2152158c6c90bea 0xcbc25e427784ee 0xca424141118222 0xef61428826865f) (w 0x3621e5c0d10bd9 0x1c402e40d98ef2 0x186030827a80bb 0x16fa0dcc1b90e61))) (q (q (w 0x186312819f00c2 0xf362a1870f0431 0xb0c156828f0985 0x2161c6cf0a1e) (w 0xab4005825d0652 0xaae00183530556 0x94c137834705f9 0xd4e367848f0006)) (q (w 0x18fa009c0130ab5 0x4b40af43cb8796 0x176a096c1810306 0x64c241409f813e) (w 0x60601e874882bf 0x15a20c1c4890619 0x39410d409f813e 0xccc11a83348437)))))) (q (q (q (q (q (w 0x1d6c3b48352846b 0x1b4a1e9c6a30a5a 0x143c1b782ab06a6 0x1b3c1a484c3091e) (w 0x184c33285850596 0x91a1edc6d10d22 0xcf2123c2fd096e 0xd14214433d805e)) (q (w 0xd24351855908be 0xeba1ccc399068e 0x824294861b07a2 0xbdc29d835506de) (w 0x826078848909fe 0x6740e688090879 0xe6423181230412 0x1a8c2b886910c26))) (q (q (w 0x11e426d85870ac6 0x19cc1a38349066e 0x118a091c159067e 0x115407b4159884e) (w 0x15f409184c302b2 0x1a443098347043a 0x48e351857109d2 0x1d220a3c1470e91)) (q (w 0xe941914125824a 0x5660b1848b0a36 0x2191c7890e91 0x116412d828b096e) (w 0x1b3c39986b90a3a 0xa2e0c284f68003 0x2aa1ccc6b30ced 0x123c2d1877704fa)))) (q (q (q (w 0xb221d2c6cf0a4a 0x8842d1837100d2 0xb4c35c43718002 0xdc42b7840e85a7) (w 0x149431586210baa 0x161c2b180ed0d9e 0x8841cc437185ca 0x3b41b8806b0a06)) (q (w 0x161c24785630522 0x88600f82e50d9e 0x1e7a1b8c74304fd 0x4b439843d18a06) (w 0xf863a9863087bf 0xece1d982c90a75 0x6e608c81b907bd 0x1b4c055805f0042))) (q (q (w 0xd4a1efc6cf091e 0x1da432086210712 0xd4e31f86cf0a62 0xc316832905f9) (w 0x7a1f2c6cf091e 0xfbe02f806b0166 0x29a10fc021043d 0x19c1008121027e)) (q (w 0xf3427b87ab0c36 0x1994312875b081e 0x197c304863907ba 0xfc623c84db0146) (w 0x87e3ad821f081d 0x1cf21c7c38f0b4d 0x464056805f035e 0x1d2415583de815b))))) (q (q (q (q (w 0x182c261848f0a1e 0x18fc16585850d9e 0x18f432086050c72 0xaae04183de835f) (w 0x6e21fdc05f0e79 0x1c243a843ff80e6 0x4641ff802100e6 0xaae155843880e7)) (q (w 0xffe01983df0e91 0x196c33b818f0b09 0x6be0d782ab0813 0x15f4279819d01fd) (w 0x18fc1a384f706a6 0x181424b86390c42 0xd2413744198c82 0xf043a2426f87a6))) (q (q (w 0x1a7407683450fca 0xcc411b82dd0f6a 0x17c00f81910666 0x143c2ac8563005e) (w 0xcdc1a4834709ee 0x103c3ad84c30e0e 0x161436786a30b0e 0x106404180610596)) (q (w 0x64c0534061835e 0x19c20784f70052 0x67c1e6827b0402 0x1974315860d0d06) (w 0x6bc20c808300c2 0x65435b40618812 0xcdc42c826284f7 0x1841e6c63f0eae)))) (q (q (q (w 0xcfc42c801e87a7 0x10663ab8409866e 0xb7a155c2ab07a5 0x169421c8119007a) (w 0xaac03086a304f6 0xb7e3ab863e8557 0x88442c8337043e 0xaac03082a5079e)) (q (w 0x87c20c8676843f 0xa0c1bc406180c2 0xb24293853b075e 0x64194421f8652) (w 0x1eb405785270016 0x18ec141805f06f2 0x11e425480090756 0x14941ad828f01da))) (q (q (w 0x20c1ab82e50d9e 0x2c19d82468443 0x1eb41d480af04ba 0xa3c23c84a90f1e) (w 0xb94367852506b6 0x6c10f40af86ae 0x29403481710e02 0x8843a4818d015e)) (q (w 0xd6c14880ed051e 0xd5c26785250ac6 0x34423c86cf0b0e 0x16ec04182e5018a) (w 0x18404f801f0192 0x18406485c3079e 0x32405f85ba8037 0x163404f801f00d6)))))))) (q (q (q (q (q (q (q (w 0x1d6a00dc0610036 0x6e43a4406184de 0x2be17c8008814b 0x13cc1a381b301fd) (w 0x16141a984f70afa 0x18fc31086050c82 0xf9410783da818b 0x2cc19880ef05ba)) (q (w 0xc1c1c48707003e 0x16142d18469066e 0x103c01780830596 0x1a8c296875b00be) (w 0x57a059c6cf0a4a 0x13dc129820103fe 0x1834341862b0afa 0x161c014854b0166))) (q (q (w 0x6bc062840f0eb6 0xe441b940b38036 0xfbc17485250cca 0x168c36780cd000e) (w 0x182432f840f0eb6 0x1d5c1a483470c72 0x1974312860b06ba 0x6bc05180b307ba)) (q (w 0x8dc39c40b38036 0x17c10183330a72 0xcdc1a48347003e 0x130c0b3857d0a1e) (w 0x18f4367858506ba 0x196c33b86290e1a 0x10e2059c1af0166 0x2b423c40af815e)))) (q (q (q (w 0xa22056c01b0872 0xf3405940c5807a 0x18ac3a187568193 0x2dc0b1811c81df) (w 0x143408084a30332 0x3bc1f784d910a2 0x1ad400f808305f2 0x2cc00d82f90192)) (q (w 0x3342d3401b815a 0x1d5c3a480c5023b 0x216412883370c16 0x3bc035875a818b) (w 0x2b405980c5003e 0x7a00dc0c90036 0xf408f40c586ba 0x1d2402f855f0b4a))) (q (q (w 0x18a43058167019a 0x2cc056801b0c7a 0x2b608c85728037 0x6a059c18502f9) (w 0xb1c262401b8dc2 0x105c26986e48193 0x1cc3a4411f897e 0xb2c2c2860b04c6)) (q (w 0x47a039c6390c7e 0x8240d9843d05ce 0x64c1a287e508be 0x156426d85630322) (w 0x13dc2be8349068e 0x11e42c384c30e0e 0x190430582df0d46 0x188431f82cb0c0a))))) (q (q (q (q (w 0x6c1a783cf00e6 0xd9a039c63907f2 0x614004811902f6 0x13dc3a4836b00ee) (w 0xb2c30584c307fe 0x180c257411f8036 0x9240a18501010e 0xb0c39c8029005e)) (q (w 0x15f43d481ff059a 0xd143f283c108be 0x156428781910326 0xd1c27b836b09d2) (w 0x1a8c36787070692 0xb2c2c2860b0986 0xfe41a783cf023e 0x1d5a043c0730036))) (q (q (w 0x21e043811f8702 0x182c0afc0090e91 0xb7421f83ab02c7 0x1dc0f085df05f6) (w 0x13a410c83ff0406 0x64c0b7417b8d46 0x13dc0d7c20103fe 0x6ce0cf860b0432)) (q (w 0x158c0bd81b98c56 0x11e42c384e909b6 0x1834341865d0d46 0x6c1e78073010e) (w 0x5fc13186b880e7 0x1cc00d863f0596 0x5ee1778358810f 0x5fe00f833f0b09)))) (q (q (q (w 0xbe43ed826902f6 0x29a0bdc0730036 0x6440c98029005e 0xfbc053c4f70daa) (w 0x183434180af0c56 0x21e039808702f6 0x21c32e80310189 0x1ce00d807305f2)) (q (w 0x1cf438480550f41 0x1cc21c85070232 0x1ac0ac40558036 0x7c1c68140810f) (w 0xef4142836b01b6 0x1dd41c185de815f 0x67c41380db003e 0x154057863f0c56))) (q (q (w 0xa5400d8073050a 0x31a02ac01b00e6 0x15a402a40738706 0x1cb431f40558146) (w 0x11a42ef40af8c72 0x54206dc3ff00f2 0x14b406d865d00fa 0x36e1b580af0d46)) (q (w 0x13a429681410efd 0x174a0acc01f0d46 0xccc02f8393017e 0x3ea0bdc6cf091e) (w 0xe8c19b817b049e 0x564274852d0efe 0x6c06d80af0d46 0x1cc00d838306d6)))))) (q (q (q (q (q (w 0x58a06dc01b0146 0x213207dc0550636 0x18fa0acc355040a 0x1a8c29686390606) (w 0x1a74136882682c7 0x1b3c287817b046e 0x1ce20bdc585066e 0x1f92104c2970cea)) (q (w 0xb3210fc3c10786 0xc1c1a7817b013a 0x87c2c2852d08d2 0x7c10486a30ab2) (w 0xe242348585067e 0x1564296831b0036 0x154367850f0d46 0x8740cf81ae82f7))) (q (q (w 0x1824312860b02a2 0x1a8c274817b0cbe 0x5461e785890916 0x54430686830371) (w 0x1624274848b02c6 0x36c1e780fb0d46 0x3ba06dc0a30ad2 0x21e2c4833f010e)) (q (w 0x21c315819f0a65 0x162424580fb079a 0x15418d86b5003e 0x21e051856901b6) (w 0x36e35184e90f51 0x8435880ad0e91 0x18e4051827506c2 0x18e431f82cb0a2a)))) (q (q (q (w 0x2b600d808700aa 0xd94249835107f5 0x1ccc1ef836b00ee 0x2419c801f067e) (w 0x3be043801b0872 0x78c1c1882b0f25 0x1dc03c82190bbe 0xeac35183df09d2)) (q (w 0x182c3a486890012 0x6c05680ef0013 0x2b6051856900aa 0xb7a07dc06b02cd) (w 0xcdc3ab41518d8e 0x7040b3805f0776 0x7c07d837082f7 0x21c00d815102f6))) (q (q (w 0xeac13b417b815a 0x7fc0788031058e 0x64c033801f0a96 0x3ec2c3857d0322) (w 0x197431584f7014e 0x1a2431f860d0d06 0x21c02a801b02f6 0xfd42194031815a)) (q (w 0xa416483430ada 0x8040f082170ace 0x1b3c24786a30ae2 0x44a0bdc4f30336) (w 0x145c25d82eb0e4e 0x6440c9884d0906 0x147435184e90aa6 0x66c252817b0d9e))))) (q (q (q (q (w 0x1a0c2c484f30916 0x3442c6806b0c1a 0x27c00f83cb05a2 0xf3c05180ad0062) (w 0xc6043801b069e 0x2b636980770925 0x18fa068c0e908f9 0x6c02a80ef0012)) (q (w 0x982004c0a30ad2 0x9d419b87d700be 0x2b2077c8590382 0x3bc00f833f0262) (w 0xc400d80870146 0x3ec00f40ad8012 0x2b431f862b01de 0x6c04380090062))) (q (q (w 0x31c03980908013 0x28c00d80870012 0x1b5419e86d28013 0x18e41f1863e8037) (w 0xdf433b40318c7a 0x21e101837680e7 0x3ac2ee85e100c1 0x150c3d580db00fa)) (q (w 0x13a403d80310efe 0x124436785250d46 0x54c270403188f2 0x864374810709e6) (w 0x191436c835309ee 0x190430286390c8e 0x1a8c27481c70c7a 0x161c2a585890a82)))) (q (q (q (w 0xc6018809d0012 0x32a030c3f10cb5 0x3c424482f706aa 0x5f43a4407b840a) (w 0x1e40e985de80fb 0x115407f409180ee 0x13dc10c86af068e 0x13a42b8809d85be)) (q (w 0x181431f863d0d46 0x32e00480ad8c82 0xe241a382cb02b5 0x1894316827f08d2) (w 0x156429684950c62 0x120a06dc0090d46 0x28c1ee807f043e 0x2ac0bc87aa81df))) (q (q (w 0x3a4006812101de 0x59c0ff82010202 0x13dc10c81cb030a 0x36c0cf860b0e92) (w 0x123c351855909d2 0x36e2c4848b0d9e 0x9543848101073d 0x17d411e823081df)) (q (w 0x77c0a140fb85ca 0x1eac27b845502a6 0x7c077862b0b32 0xc017805f01f6) (w 0x1974268840f0eb6 0xe6430686830d0e 0x13a405180db0cee 0x143c24786a30ae2))))))) (q (q (q (q (q (q (w 0x122c36785250a3a 0x36e00485890a82 0x10dc21a822307ad 0xe1c1ad81ed06da) (w 0x1a8c2b88019002e 0x16242a086cf0a4a 0x3ec305837281f7 0x168c13d8007074a)) (q (w 0x17541f5840f0eb6 0x18c431686030c52 0x120a07dc0090d46 0x1fe041807f0cf2) (w 0x1eac010816b00f9 0x34090807f0156 0x7fc100810101d2 0x8640e5818502ce))) (q (q (w 0x125407d819f09ee 0x1b3c24786a309d2 0xa9400485890916 0x1d6427c84f6801b) (w 0x16242a08235046e 0xa3c13e407d8042 0x3ee00383570f66 0x17c07d807d003d)) (q (w 0x1834343840f0eb6 0xa9400686770732 0x24367852501b6 0x56a006c0cb07f2) (w 0x32e2ac83470692 0x2432286c50c71 0x1674160830e81f7 0x1a8c2ac827b0852)))) (q (q (q (w 0x18d4142840b0826 0xd8c32283eb01f6 0x130207dc009001a 0x6440c9806703fe) (w 0x13dc05382190396 0x1a343088631033e 0x122c35184e90cc6 0xd1c0ad40a78b12)) (q (w 0xb2c2c284690712 0xd340ad4113843e 0x7fc1a3834901ee 0x197c27b82190eae) (w 0x29c1f5869f0226 0x13a41fc860b092a 0x150435185590a5a 0x50e00480fb0b12))) (q (q (w 0x1eac01e807704bd 0x1bd20a9c6310b5a 0x46c1de803d0706 0x54c1f584290582) (w 0x4cc043827b092a 0xa1420584110826 0x1a8c2ac81430c6a 0x24006836301f6)) (q (w 0x104c162842881f7 0x114c0fe8477109a 0x8641c1845108aa 0x19743bf859909ee) (w 0x1a1c1f586830c1a 0x15c42ac84e9001a 0x46e00480fb0d46 0x21c2ef83830779))))) (q (q (q (q (w 0x46c14284110266 0x241b180fb0c7e 0x2424a400d801a 0x340188620810f) (w 0x444129801a8063 0x206412082fd061a 0x3a40c9827707aa 0x13dc1a383eb075a)) (q (w 0x161423480a704d6 0xe2401880db043e 0x14b4043860b00c2 0x16242a086a30ab2) (w 0x2400685870a96 0x181404e863c8037 0x1a8c2b884e90c82 0x1fec11b80368063))) (q (q (w 0x28c31882b50b6a 0x6c04385890a82 0xdca01bc009001a 0x1fc3d580ab027e) (w 0x7fc07480670246 0x7340c881930eae 0x13dc30582190396 0xc413d8037033e)) (q (w 0x1a8c274801b054a 0x162424586cf091e 0xbf200dc009001a 0x8ec40c832905c6) (w 0x19740398277041e 0x1a2433b86cf0a4a 0x8415f86830c1a 0x103c13582370022)))) (q (q (q (w 0x1a2431f86870ff6 0x6c33386770732 0x161c2a585890a82 0xb3200dc009001a) (w 0x41c1a3819100f6 0xe2440c84f70432 0x18e40578621092e 0x181432386450db2)) (q (w 0x1a8c29684e90c82 0x442018c5890a82 0x1fec13b81930022 0xad413582cb0f0e) (w 0x1a7c2a586330c4a 0xde2c4854107d6 0xcdc09183ad012d 0x1863ab801f00be))) (q (q (w 0xdc0cf835d039a 0x182c01880a707d6 0x15942a0848b010e 0x342c3854b0b12) (w 0xc600d834f0012 0x6440db835f0489 0xd7435783490022 0x9ac08384f70432)) (q (w 0x1b6431082df04ce 0x190430286470c8a 0x1504351857109d2 0x6cc31840378b12) (w 0x1a8c274868d0c22 0x8aa039c5890916 0x130c18083491032 0xb041cb86b90e0e)))))) (q (q (q (q (q (w 0x9c0ae407b854a 0x1fe082879303fe 0x4403d83f70871 0xad413587fb046e) (w 0x152c319862d0b36 0x1cc351827b0b0e 0x4600485890a82 0x67c1ae806102cd)) (q (w 0xdc03983eb0022 0x150401882a5010e 0x2400685890aca 0x10bc05984048023) (w 0x182c15382a90e92 0x8435185590cba 0x4ec03f85128063 0x55c3518559064a))) (q (q (w 0x4040108031054a 0x1fec13586a70156 0x18fc30686870122 0xd3c00886670d12) (w 0x15042b2854b0036 0x1b3c2c48587091e 0xb2006c009001a 0x105421440118682)) (q (w 0x6dc07f401b851a 0xd1c27b82190d5e 0x191430286410ea6 0x1a8c2b884e90c7a) (w 0x1d4a016c63f0012 0xe64041867d031e 0x18e2016c009005a 0x5941b5832d08d2)))) (q (q (q (w 0xcdc131839d0736 0x1a8c296863f0ea6 0xc600680090c8a 0x176201bc2fb0bbd) (w 0x1ccc23483370742 0xe7417d818906d6 0x186351852d04ea 0x96c166830b0df1)) (q (w 0xa4c1b282dd0642 0x1c1c0a0855706d6 0xd3c030801f067e 0x1a8c2b8852d00f2) (w 0x1dc01886cf0a3a 0xbfa030c00d005a 0x1dc03c8037001a 0xb403b803100c2))) (q (q (w 0x6440db8148805b 0x15f43a986af0326 0x34351857109ee 0x2432286050c82) (w 0x18616a85608063 0x1e6244856d0865 0x9c0ff82010021 0x1824055813b0342)) (q (w 0x123c33186650cbe 0x8e2008c6cf0066 0x9e0b980a900be 0xce37987650259) (w 0x340168009004d 0xcc0d181d880f7 0xecc3fd40338eca 0x1974306823d0052))))) (q (q (q (q (w 0x182c3a480330d0e 0x17c2c4854107f2 0x2ac01086d300d2 0xac2014c6cf091e) (w 0x197433b820f063a 0xcc1db86890d0e 0x8401480110e92 0x1474292805f0156)) (q (w 0x1b3c3698571091e 0x2403d801f0d46 0x460168031001a 0x9c00f850306e1) (w 0x2400886cf091e 0x1a1a008c02d001a 0x1712013c05f00fa 0x2ac013801f00c6))) (q (q (w 0x21c36986cf091e 0x9e008802d0012 0x6a2019c53f0c61 0x17c0198753066e) (w 0x2401386d3001a 0xcfc1f04063805a 0xb4031801f0a06 0x2401386cf091e)) (q (w 0xce01986d280c7 0x7241b9801703d9 0x8dc3ac862b019a 0x17c1528169046a) (w 0xfac34f80070042 0x1b4c367848f0156 0xcc21c85890a82 0x9c36980630262)))) (q (q (q (w 0xb400480a30022 0x21419540118062 0x84369805f004f 0xc6367848f0156) (w 0xa4019c3b7030d 0x127a014c031003e 0xc401480330042 0x24367848f0156)) (q (w 0xa6008802d001a 0x4405180270261 0x2ac010805f001a 0xa436986cf091e) (w 0xef2006c02d0012 0x130a008c14106d6 0x9e35185850196 0x8f43b080690461))) (q (q (w 0x149428e850f0836 0x1b8400640298d9e 0x1fec01e86ca801b 0xb615c82bb046e) (w 0x18e2018c1930439 0x14408640338596 0x9cc2dd403d80a6 0x1b54005875880a7)) (q (w 0x16242a08067021e 0x18e1a482d28017 0xe5c16c82f30299 0x44296853d005a) (w 0x126c0e84011850a 0xb62c4848b0daa 0x67406c8243026d 0xc5c0e881c307da))))))))) (q (q (q (q (q (q (q (q (w 0x188432286410216 0x16242a0848b0c8e 0x1a63b6832680cf 0xf5a03dc2f10b09) (w 0xfac1b7836d00c6 0x198c32f865b075a 0x1712031c5890a82 0x21cc13f407d864e)) (q (w 0xb7428c879280ff 0x20e2c48565087e 0x25a042c25d0305 0x1d740cf81d700be) (w 0x15942a0847909b6 0x1942dd40878b12 0x7c131805280cb 0x2460a5874880a7))) (q (q (w 0x1d2204bc1190e91 0xfc3a440398072 0x27608a8748807f 0x1d22011c0230e91) (w 0x1d2c3a440a3856e 0x2a61178748814f 0x1d22057c24b0e91 0x10ac3a440b3834e)) (q (w 0x33638a87488197 0x1d2206cc14f0e91 0x1dec3a440db8e26 0x3fe3a0874881f7) (w 0x1d22082c63b0e91 0x10c43a441078e42 0x30e0618748821b 0x1d22088c29b0e91)))) (q (q (q (w 0x4ac3a440e781ce 0x4661e38748822b 0x1d2208dc1970e91 0xdd43a4405b80b6) (w 0x4ae3b987488247 0x1d22096c2990e91 0xd43a4402d805a 0x4c604f801e806b)) (q (w 0x1d4a029c09f00a5 0x342fb85fd05e2 0x1a540988026827f 0x102c23888268287) (w 0xe120a4c363050a 0x72c080810b007e 0x13dc03984db030a 0x2b40cf81c708f2))) (q (q (w 0x1a5432240ad827e 0x1ddc17a414b8c7e 0x1034208841304da 0x1eac2a18133042a) (w 0x124402f87f300ee 0x11e427985590a4a 0x4c41b186a30d9e 0x4c40a5814d833e)) (q (w 0x2b609f8149015a 0x13dc08081850709 0x52623c84db0c36 0x50c31c414b807e) (w 0x190431f86450066 0x169c0ad80f68067 0x65412c8309078a 0x11c1bd875309c6))))) (q (q (q (q (w 0x7fc3ed81490072 0x182c27b821900e6 0x13a41b183f9038e 0x3a435185710ab2) (w 0x67c23c84db0396 0x3dc11f813081ef 0x168207bc19f09e6 0x6541e285a7004e)) (q (w 0x52401c804709c6 0x71c30584f700e6 0x534351857107f2 0x4fc1fc803301ee) (w 0x1b1c3a94027815a 0x7a019c6450c7e 0xe8a008c2650022 0x6fc36384670d86))) (q (q (w 0x122056c63f0436 0xb041c280e50252 0xe8c0b08185037e 0x15e41518531043a) (w 0x7c13185090af6 0x1842ce8011015a 0x19141f5863f004e 0x46377813f007e)) (q (w 0xfac381844d09d5 0x131c15e40498216 0xf642bb82370aba 0x3841318509027a) (w 0x634024809f0262 0x19141f580110216 0xa94013800d0c7e 0xcdc227801e8023)))) (q (q (q (w 0x4fc013875706ba 0x6440ff80788093 0x13dc2be85710326 0x1a0c35380618d46) (w 0x9c02480798c1a 0x1d4c34340118022 0x11414380df015b 0x3a008c011013e)) (q (w 0x15ac2808457060a 0x7fc007c4b3095e 0xfd439386110402 0xf0419f869507e6) (w 0x386101817481bf 0x19ac2e2828700d1 0x1e431f4069847a 0x1a2013c0270092))) (q (q (w 0x16c4343865d0d4e 0x44013809f0262 0x9e11481ca8023 0x73a024c0390291) (w 0x6141c2810100ca 0x19623c84db09ee 0x1a61e283bf0875 0x3ac0aa80c90289)) (q (w 0x186c0e78017000e 0x1c9c08582110dfa 0xe42ce4017831a 0x19627b8065032a) (w 0x17da064c35d0bed 0x1c408c40e58eae 0x1c642c833701ca 0xf3400f814b0191)))))) (q (q (q (q (q (w 0x154038801100aa 0xbc407240718022 0x3de00880550bee 0x1ae427b81950d81) (w 0x1e2c2d341198436 0x86c02381190253 0xe3c06b81748233 0x1dfc02480470986)) (q (w 0x17435184e90232 0x44038816301ee 0x11c383812880bb 0x7c064804900e2) (w 0x4402a807102c6 0x3a40b7404980ba 0x186c10081ff0242 0x11e426d857d09ee))) (q (q (w 0x67c2c4856500d2 0x4c439b804480bb 0x124022c6ef033e 0xb1c00a87aa8093) (w 0x1af409a80f102da 0x1b410081ff0c36 0x13cc098855309b6 0x182c0c6819f08f2)) (q (w 0x562f685e70bf2 0x4d2038c60b0091 0x137c3d5821502da 0x1a407487f300ee) (w 0x136c2b2805f0c36 0x67c23c858909e6 0x35c029807081af 0x4402a8049002a)))) (q (q (q (w 0xa7c021401580e2 0x1260088055002a 0x3f411380590771 0xbe406c8111013a) (w 0x4402a80430092 0x9a021c60b002a 0x9e23c86f909b6 0x1b7408083e9016d)) (q (w 0x27c14382f9004e 0x4600a80110086 0x7c19b83eb010d 0x17f42f680c901ca) (w 0x562b48011001a 0x1dc04680e10c31 0x29c02f81d6804f 0x41c09987ab00ee))) (q (q (w 0x10e23c84db038e 0x1a2433281130d2d 0x12635185590a5a 0x10fc16e802706c9) (w 0x9e0cf85890aca 0xdac1c183a70efd 0x12403983ad004e 0x10c35184e9038e)) (q (w 0x9e00880150066 0x43c0c881ff065d 0x186c27b857d01d2 0x67c034847909b6) (w 0x13a401885890aca 0x18c029c2770d46 0x1cc1d685870a96 0x1561d3835d038e))))) (q (q (q (q (w 0xeb402a80530cb9 0x152c0e3804900e6 0x4402180270b0e 0xb5a013c033002a) (w 0x17c05f40338182 0xc62021c0c1017a 0x10c0108039008e 0x1594367850f08ba)) (q (w 0xcc0cf809f0b12 0x9c06086ef006a 0x182c00ac011002a 0xce085861a804f) (w 0x4dc21f81b50e99 0xfb4036847d063e 0x191c033810b0f06 0x190432286d9062e))) (q (q (w 0x150423c84cf038e 0x5400885890aca 0x13a400b8696806b 0x11e426d84cf0d46) (w 0x19a200bc0150022 0xcc05f8077062a 0x4c401a80170a8e 0x11e426d81c7004e)) (q (w 0x1ad40b14015802a 0x242f68065003e 0x2600a80110636 0x5400483cf00b9) (w 0x37200ac5690013 0x5402180178072 0x342004c0090dde 0x182c004401581d6)))) (q (q (q (w 0x54431f4009808a 0xff415640278dde 0x62c2168025059e 0xce1f58060804b) (w 0xd62fe85e70bf2 0x16b42d485970065 0x1d4a019c4f7032a 0xcc10d85e50d36)) (q (w 0x7c35184e90a6e 0x24013800d006a 0xcc1ae80788067 0x17f2019c009004e) (w 0xd609885f70d2a 0x304021c0170e09 0xd6019800d006a 0x132c23a841305c1))) (q (q (w 0x1c9c22880df03fa 0x4c284833f0df2 0x13a400481c7031a 0x147435185710ab2) (w 0xd409d81310d9e 0x44019871b004e 0xce03d85f08027 0x342fb80e50812)) (q (w 0xd2c3ab40358026 0x11610d85a70b22 0xd742d380390fa9 0x6540ba8045003e) (w 0x1a8c27484f70a6e 0xd63058035004e 0xd406080430ad1 0x12c41d884008087))))))) (q (q (q (q (q (q (w 0x11625584ad096a 0x13b420182710599 0x79c38040478276 0x11c20a842305fa) (w 0x1b7437c83f30616 0x161c2a58479099e 0x1be41f9800e808f 0x15c419f85090aae)) (q (w 0x3e367851d0d46 0x6415787a702b9 0x10141f98257082a 0x15b41d8843306fe) (w 0x1224078853b0a0a 0x14742b8800f0d06 0x1c042c3854b0d9e 0x11f40848103031a))) (q (q (w 0x7fc23c84cf0276 0x1a8c27487270402 0x87c0238474801f 0x663518559067e) (w 0x1141a1873701c5 0x9401580190d06 0x80c0ff8201001e 0x1c9c38081030212)) (q (w 0xf3c00a818d08fa 0x1a8c2ac84e90262 0x1b3c2878479099e 0x1c6c09d85870a96) (w 0x4c00680270086 0x2600880350012 0x18fc04480e10af9 0x110c03780a7092a)))) (q (q (q (w 0x110a007c009027e 0x10642fb40118012 0x292009c00f001a 0x4c01f801100de) (w 0x5c112400f801e 0x3c2c680c10ad2 0x4bc15f400f8012 0x3e305800e8027)) (q (w 0x12742ed40158ad2 0x3c004858d0182 0x17dc019800f802a 0x2403f400d801a) (w 0x1d3c08f4015801e 0xcc419a8337046e 0x25c05287090042 0x5e007849500ea))) (q (q (w 0x5c0bf800f023d 0x3200ac00d002a 0x3bc34340118022 0x5e004862b001e) (w 0x5c05280390251 0x18ac03a85890a82 0xa0423340178012 0xdc29040198d4e)) (q (w 0x1bc0448709020a 0x25c10c82030bbe 0x24315801902be 0x1a8c2b884e90c7e) (w 0x5c00f85890aca 0x5e3058015001a 0x46008812d0019 0x171200ac60b0029))))) (q (q (q (q (w 0x169c0ed85df01a6 0x11e42ae82a3009a 0x18fc004862b0b16 0x3400a800f0cba) (w 0x3400b8010801b 0x3e2b4800d8c16 0x176a008c0dd0019 0x342c6800f03b6)) (q (w 0x774004c0110012 0x6ec0638322801b 0x2435184e90122 0x460868008801f) (w 0x1c7c222812708ed 0x84c0ea838305f6 0x160a00ac0090126 0x6f41b58733066e))) (q (q (w 0xcb42be81fd03ee 0x50200bc00902ca 0x2402c879906d6 0x15fc00481f7003e) (w 0x14b438f8127002e 0x3c04d80090d46 0x97411540178012 0xbb400d87fb08a6)) (q (w 0x199c2cc800b0ea6 0x1a1c34186890d4e 0xa9400b862b0bee 0x1b8c35185710ab2) (w 0x3c23c858b0a9e 0xe240ac84688017 0x5e33184f70432 0xe0c17d8407108d)))) (q (q (q (w 0x24c10981e903aa 0x207c1b340258012 0x1e4c041826d0332 0xeb400b40278012) (w 0xb740768027077e 0x1a8c29684e90ece 0x4cc04d85890aca 0x5e004802502ea)) (q (w 0x115422982070109 0x8643a9801b07aa 0x1a9c33385990062 0x5c34386830c1a) (w 0x2c024802502ea 0x1a8c2b8855909d2 0x3c2c5854f0dc6 0x31c00a80248017))) (q (q (w 0x1caa005c00f0016 0x2406386a309d2 0x6ec063872a802b 0x2435184e90016) (w 0x5e0d280088017 0x2200dc0910011 0x26c00440258362 0xae04c8008804f)) (q (w 0x22018c1f30011 0x23c0044033812a 0xde0fa8008806b 0x2201cc1f90011) (w 0x84c004404383ee 0x11e0fd8008808b 0x22024c1470011 0x7bc004404d8356)))))) (q (q (q (q (q (w 0x1560f8800880a7 0x2202ec1390011 0x28c004405f8566 0x18e2c7800880c3) (w 0x22032c20d0011 0x111c0044067815e 0x1b6395800880d3 0x22037c0b30011)) (q (w 0x82c0044071819a 0x1d607d800880e7 0x2203cc1250011 0x104004407b824e) (w 0x1fe0d680088083 0x22041c0c30011 0x1554004408585b6 0x2262738008810f))) (q (q (w 0x22046c3b50011 0x48c004405b80b6 0x2460bb8008811f 0x2c2004c12b0011) (w 0xedc236400d801a 0x10a005c00b001e 0x134013800f8afe 0xb2005c5690016)) (q (w 0x11cc03a402d80d6 0x1d61b1807180e2 0xa8401180a10115 0xdac23b807b053a) (w 0x2b4351852d0e66 0x12c2e88311066e 0x3c029801700a2 0x166a011c00b00ea)))) (q (q (q (w 0xe5431587430e6a 0x4c06480210302 0x1a8c2968023003e 0x2c03a84790952) (w 0x8b40c080128047 0x2c03a8023013e 0xe402280148027 0x322009c013002b)) (q (w 0x95400f8371005a 0x10c0cc806300b2 0x8e14580130afe 0xb442ca86e90b25) (w 0x153c09980230e36 0xd8c00980610b16 0x232009c0150016 0x22406340158afe))) (q (q (w 0x1aa2009c013002a 0x15a40098757009e 0x18ac03b8080802b 0x4e2b480150026) (w 0x1e200ac36300c1 0x177c03280cf0042 0x13401a8037018e 0x17dc00d801300ce)) (q (w 0x4c24a800b0cee 0xafc0c0811c8047 0x162c37187fb046e 0x125434386670bee) (w 0xb6009800b0046 0x45a01bc4950025 0xc006802f0482 0x137432e80290262))))) (q (q (q (q (w 0x183433b86890cce 0xdc2fb86870d06 0x11e42c584a90a9e 0x1fc0058023005a) (w 0xe0098023076e 0x312005c02b00e1 0x4e001800d80b6 0x17c13681330931)) (q (w 0x1a242be81fd010a 0xd8c00580130d0e 0x36c16b40238006 0x2c01180298182) (w 0x2e00183630056 0x2600a803f0011 0xc02d800b0152 0x1094172824c802b))) (q (q (w 0x1a24011c65d047a 0x3431586870cee 0x542c4851b0aca 0x16c0058009003e) (w 0x16c054400d8006 0x1c9419f841a802b 0xc04385b701aa 0x3400a801f0182)) (q (w 0xc005805b0012 0x1a1c0118676805b 0x162428d8565005a 0x3438d858d002a) (w 0x16c00f800b0012 0xf405340098006 0x240158011076e 0x146c03e400b8006)))) (q (q (q (w 0xc02d801f0b12 0x1a1c32e823d0c56 0x7c005800d8026 0x44014800300b6) (w 0x2e00480030056 0x2400180330021 0x26001800b002a 0xc02d800d003d)) (q (w 0x21c2ed40098012 0x2600180090182 0x16c33585710031 0x2400184950d46) (w 0x2601a80c68007 0x1b4a005c57f0071 0x1b3c24780ab000e 0xb9403587ac800f))) (q (q (w 0x7c119803b0e86 0x3a006c6cf0a3a 0x624006400f8ad2 0xf9c40d80c9046e) (w 0x6c18d86b5003e 0x5c07e809d00b2 0x360018049001e 0x3fc2e883e90f09)) (q (w 0x5c07e809d016a 0x6c18d80490006 0x36007800d0023 0x8b404e81810229) (w 0xc008801701fa 0x6c18d800f0092 0x360078025001a 0xa8c00688110071)))))))) (q (q (q (q (w 0x2006c56908f2 0x18b4314862b0e86 0xa941e7801f0716 0x17aa000c31b0d6a) (w 0x1ad403b80010792 0x3400d831b004e 0x9c00640018006 0x7ac2108790801f)) (q (w 0x1a2432e867708ce 0x1a8c2b886cf0a1e 0xcc411b833703ca 0x4602b833502ea) (w 0x34099804f006a 0x4e007801b0002 0x4c00f83d108b5 0x1b3c2478525001e))) (q (q (w 0x6c00680770002 0xdca000c00d0012 0x180c3a1862b000a 0x1ac07382790156) (w 0x1b4c3c9848f0a62 0xda406486cf000e 0x15c1d5801f054a 0x1dc013885d083e)) (q (w 0x400680310266 0x13c00840058006 0x3402a813300d2 0x3c00080050036) (w 0xdc41c580c8800f 0x3403b8007003e 0x1540344005800a 0x400280c7001a)))) (q (q (q (w 0x623c82a300da 0x600080090019 0xc6c00d804d0105 0x104001800102be) (w 0x3742be40018002 0x3f408d808d03fa 0x40018049011e 0x3cc0398038800b)) (q (w 0x26002800a800f 0x2406080cb0625 0x1402d8091000e 0x1402e80010006) (w 0x30400e80b8800b 0x71435184e90432 0x3e4047806f03fa 0x4001800501ea))) (q (q (w 0x182c000c0010066 0x162c39181708007 0x1e2b48002800b 0x11c099818d0009) (w 0x2ec02880210002 0x1c00180c10172 0x70066 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h73 h76 h95 h96 h97 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u126 Z3177 126)
  have good : Claims4 f s2518852 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1502 32),(R (R Z2722 u55 55) u61 61),Z3978⟩,⟨Z633,Z1881,Z3321,Z4130⟩,⟨Z917,Z2117,Z3644,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),Z2364,Z3875,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),(R u56 Z2871 56),Z4034⟩,⟨Z722,(R u98 Z1950 98),Z3462,Z722⟩,⟨(R u18 Z971 18),(R Z2191 u59 59),Z3735,(R u18 Z971 18)⟩,⟨Z1262,(R Z2456 u64 64),Z3906,Z1262⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1765,Z2946,Z4057⟩,⟨Z777,Z2011,Z3506,Z777⟩,⟨Z1044,Z2230,Z3787,Z1044⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),(R Z3929 u76 76),(R u82 Z1329 82)⟩⟩,⟨⟨Z518,(R u98 Z1827 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4107⟩,⟨(R u32 Z797 32),Z2067,Z3594,(R u32 Z797 32)⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z3832,(R u82 Z1107 82)⟩,⟨Z1453,(R (R Z2642 u119 119) u123 123),Z3953,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1525 u62 62),Z2745,Z3993⟩,⟨(R u73 Z645 73),(R (R Z1901 u69 69) u97 97),Z3328,(R Z4136 u112 112)⟩,⟨Z934,(R u34 Z2131 34),Z3670,Z934⟩,⟨(R u32 Z1187 32),(R u63 Z2390 63),Z3883,(R u32 Z1187 32)⟩⟩,⟨⟨Z315,(R u34 Z1715 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4040⟩,⟨(R Z747 u31 31),Z1971,Z3467,(R Z747 u31 31)⟩,⟨(R u82 Z999 82),(R Z2196 u59 59),Z3745,(R u82 Z999 82)⟩,⟨(R u73 Z1271 73),(R Z2461 u64 64),Z3910,(R u73 Z1271 73)⟩⟩,⟨⟨Z404,Z1770,(R (R Z2959 u123 123) u125 125),Z4079⟩,⟨(R u32 Z783 32),(R u56 Z2017 56),Z3538,(R u32 Z783 32)⟩,⟨Z1053,(R u60 Z2240 60),Z3801,Z1053⟩,⟨Z1355,(R u98 (R u82 Z2583 82) 98),(R Z3933 u76 76),Z1355⟩⟩,⟨⟨Z530,(R u98 Z1839 98),(R (R u60 (R Z3097 u28 28) 60) u64 64),Z4114⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2088 u9 9),Z3614,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,(R (R Z2328 u111 111) u125 125),Z3841,Z1129⟩,⟨(R (R Z1470 u31 31) u61 61),Z2647,Z3963,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 Z1535 126),(R (R Z2752 u119 119) u125 125),Z4005⟩,⟨(R u73 Z651 73),(R u34 Z1911 34),Z3339,Z4143⟩,⟨Z938,(R u98 Z2151 98),Z3688,Z938⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u63 Z2398 63),(R Z3895 u76 76),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z319,(R u98 Z1739 98),Z2912,Z4044⟩,⟨Z751,(R Z1984 u55 55),Z3489,Z751⟩,⟨(R u82 Z1011 82),(R (R Z2219 u111 111) u123 123),Z3762,(R u82 Z1011 82)⟩,⟨(R u73 Z1280 73),Z2512,(R Z3918 u76 76),(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1789,Z2965,Z4087⟩,⟨(R u32 Z787 32),(R u56 Z2025 56),Z3572,(R u32 Z787 32)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2281,Z3809,(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2598,Z3940,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z551 73),Z1855,(R u128 (R u126 Z3217 126) 128),Z4118⟩,⟨(R u18 (R Z900 u2 2) 18),(R u73 Z2094 73),Z3619,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2333,Z3858,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1481,(R u60 Z2656 60),Z3969,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z2778 u62 62),Z4023⟩,⟨Z660,(R u98 Z1932 98),Z3385,Z660⟩,⟨Z961,Z2170,Z3716,Z961⟩,⟨Z1235,Z2446,Z3900,Z1235⟩⟩,⟨⟨Z334,Z1751,(R (R Z2933 u59 59) u61 61),Z4053⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2005 u111 111) u119 119),Z3496,(R (R Z773 u95 95) u111 111)⟩,⟨Z1037,Z2224,Z3773,Z1037⟩,⟨(R u82 Z1316 82),(R (R Z2538 u81 81) u97 97),(R Z3923 u76 76),(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1799,(R u126 Z2997 126),Z4103⟩,⟨Z792,Z2044,Z3578,Z792⟩,⟨(R u18 Z1087 18),(R Z2300 u61 61),Z3826,(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3949,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z621,Z1872,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4125⟩,⟨(R u82 Z910 82),Z2102,Z3635,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R Z2355 u62 62),Z3863,(R Z1176 u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2700,Z3973,(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u32 Z1503 32),(R (R Z2724 u55 55) u61 61),Z3983⟩,⟨Z634,Z1886,Z3323,(R Z4133 u112 112)⟩,⟨Z922,(R u34 Z2119 34),Z3649,Z922⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2365 126),Z3880,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1668 1) 34),(R u56 Z2872 56),Z4036⟩,⟨Z724,Z1955,Z3463,Z724⟩,⟨(R u18 Z983 18),(R Z2193 u59 59),Z3738,(R u18 Z983 18)⟩,⟨Z1265,(R Z2458 u64 64),Z3907,Z1265⟩⟩,⟨⟨Z353,Z1766,Z2947,Z4058⟩,⟨Z778,Z2013,Z3521,Z778⟩,⟨Z1046,(R u60 Z2231 60),Z3789,Z1046⟩,⟨(R u82 Z1331 82),(R u34 (R u18 Z2560 18) 34),(R Z3930 u76 76),(R u82 Z1331 82)⟩⟩,⟨⟨Z519,(R u98 Z1828 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4108⟩,⟨Z799,Z2070,Z3596,Z799⟩,⟨(R u82 Z1108 82),(R Z2324 u111 111),Z3835,(R u82 Z1108 82)⟩,⟨Z1455,(R Z2644 u123 123),Z3954,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1532,(R (R Z2747 u119 119) u125 125),Z3995⟩,⟨Z647,(R (R Z1903 u69 69) u97 97),Z3333,(R Z4138 u112 112)⟩,⟨Z935,(R u34 Z2134 34),Z3680,Z935⟩,⟨(R u32 Z1190 32),(R u63 Z2392 63),Z3884,(R u32 Z1190 32)⟩⟩,⟨⟨Z316,(R u34 (R Z1729 u2 2) 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z4041 u112 112)⟩,⟨(R Z748 u31 31),(R Z1979 u55 55),Z3469,(R Z748 u31 31)⟩,⟨(R u82 Z1000 82),Z2198,Z3756,(R u82 Z1000 82)⟩,⟨(R u73 Z1273 73),Z2488,Z3911,(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1777,(R (R Z2960 u123 123) u125 125),Z4081⟩,⟨Z784,(R u56 Z2019 56),Z3540,Z784⟩,⟨Z1064,(R u60 Z2242 60),Z3803,Z1064⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),(R Z3934 u76 76),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z531,Z1850,(R u128 (R u126 Z3214 126) 128),(R Z4115 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2089 u9 9),Z3616,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1135,Z2329,Z3847,Z1135⟩,⟨(R (R Z1471 u31 31) u61 61),(R u60 (R u56 Z2652 56) 60),Z3964,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z141,(R u126 Z1536 126),Z2753,Z4007⟩,⟨Z654,(R u34 Z1916 34),Z3341,Z4144⟩,⟨Z940,(R u98 Z2154 98),Z3697,Z940⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u63 Z2399 63),Z3896,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z320,(R u98 Z1742 98),Z2921,Z4045⟩,⟨Z752,Z1985,Z3491,Z752⟩,⟨Z1023,(R (R Z2221 u111 111) u123 123),Z3763,Z1023⟩,⟨(R u18 Z1293 18),Z2513,(R Z3919 u76 76),(R u18 Z1293 18)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1794 u67 67) u97 97),(R u60 Z2968 60),Z4088⟩,⟨(R u32 Z789 32),(R u56 Z2028 56),Z3574,(R u32 Z789 32)⟩,⟨(R u18 Z1077 18),Z2285,Z3810,(R u18 Z1077 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2604,Z3944,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z554 73),Z1866,(R u128 (R u126 Z3218 126) 128),Z4119⟩,⟨(R u82 Z906 82),Z2096,Z3620,(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2342,Z3860,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1490,(R u60 (R u56 Z2664 56) 60),Z3970,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u126 Z2787 126),Z4024⟩,⟨(R u73 Z663 73),(R u98 Z1936 98),Z3397,(R u73 Z663 73)⟩,⟨(R (R Z964 u67 67) u81 81),Z2172,Z3719,(R (R Z964 u67 67) u81 81)⟩,⟨Z1236,Z2448,Z3901,Z1236⟩⟩,⟨⟨Z335,Z1752,(R (R Z2934 u59 59) u61 61),Z4054⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2008 u111 111) u119 119),Z3498,(R (R Z774 u95 95) u111 111)⟩,⟨Z1038,(R u60 Z2226 60),Z3774,Z1038⟩,⟨(R u82 Z1319 82),(R (R Z2539 u81 81) u97 97),(R Z3924 u76 76),(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 Z455 73),(R u34 Z1800 34),(R u126 Z2998 126),Z4104⟩,⟨(R u32 Z793 32),(R (R Z2063 u112 112) u120 120),Z3579,(R u32 Z793 32)⟩,⟨(R u18 Z1089 18),(R Z2302 u61 61),Z3828,(R u18 Z1089 18)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z2620 u55 55) u59 59),Z3950,(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩,⟨⟨Z622,Z1874,Z3317,Z4126⟩,⟨(R u82 Z912 82),(R u73 Z2103 73),Z3639,(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u126 Z2361 126),Z3864,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2706,Z3974,(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u32 Z1512 32),(R (R Z2726 u55 55) u61 61),Z3985⟩,⟨Z638,Z1892,Z3325,(R Z4134 u112 112)⟩,⟨Z924,(R u34 Z2125 34),Z3651,Z924⟩,⟨Z1182,(R u63 Z2385 63),Z3881,Z1182⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1669 1) 34),(R u56 Z2875 56),Z4038⟩,⟨Z729,Z1958,Z3464,Z729⟩,⟨(R u82 Z997 82),(R Z2194 u59 59),Z3739,(R u82 Z997 82)⟩,⟨(R u73 Z1267 73),(R Z2459 u64 64),Z3908,(R u73 Z1267 73)⟩⟩,⟨⟨Z377,Z1768,Z2948,Z4059⟩,⟨(R u32 Z780 32),(R u56 Z2014 56),Z3524,(R u32 Z780 32)⟩,⟨Z1048,(R u60 Z2233 60),Z3791,Z1048⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),(R (R Z3931 u76 76) u112 112),(R u82 Z1332 82)⟩⟩,⟨⟨Z522,(R u98 Z1836 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4109⟩,⟨Z805,Z2076,Z3602,Z805⟩,⟨(R u82 Z1109 82),(R (R Z2325 u111 111) u125 125),Z3837,(R u82 Z1109 82)⟩,⟨Z1464,(R (R Z2645 u119 119) u123 123),Z3955,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z1533 126),(R (R Z2748 u119 119) u125 125),(R Z3999 u112 112)⟩,⟨Z648,(R u34 Z1906 34),Z3335,Z4141⟩,⟨Z936,(R u98 Z2145 98),Z3684,Z936⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u63 Z2394 63),Z3885,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z317,(R u98 Z1735 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4042⟩,⟨(R Z749 u31 31),(R Z1982 u55 55),Z3471,(R Z749 u31 31)⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z3758,(R u82 Z1007 82)⟩,⟨Z1274,Z2499,Z3912,Z1274⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1778,(R (R Z2961 u123 123) u125 125),Z4083⟩,⟨(R u32 Z785 32),Z2020,Z3542,(R u32 Z785 32)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3805,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),(R Z3935 u76 76),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z532,Z1852,(R u128 (R u126 Z3215 126) 128),Z4116⟩,⟨(R u18 (R u1 Z838 1) 18),Z2091,Z3617,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1141,Z2330,Z3849,Z1141⟩,⟨(R (R Z1473 u31 31) u61 61),(R u56 Z2654 56),Z3965,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u32 Z1620 32),(R u56 Z2756 56),Z4017⟩,⟨(R u73 Z656 73),(R u34 Z1917 34),Z3382,Z4147⟩,⟨Z950,(R u98 Z2157 98),Z3704,Z950⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u63 Z2401 63),Z3897,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z322,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z4047⟩,⟨Z755,Z1988,Z3493,Z755⟩,⟨Z1025,(R (R Z2222 u111 111) u123 123),Z3764,Z1025⟩,⟨(R u18 Z1297 18),Z2525,(R Z3920 u76 76),(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1795 u67 67) u97 97),(R u60 Z2969 60),Z4091⟩,⟨Z790,(R u56 Z2031 56),Z3575,Z790⟩,⟨(R u18 Z1081 18),(R Z2297 u61 61),Z3813,(R u18 Z1081 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3945,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z557,Z1867,(R u128 (R u126 Z3219 126) 128),Z4121⟩,⟨(R u82 Z907 82),(R u73 Z2097 73),Z3632,(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2344,Z3861,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u60 (R u56 Z2665 56) 60),Z3971,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z247,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u126 Z2788 126),(R Z4025 u112 112)⟩,⟨Z671,(R u98 Z1937 98),Z3446,Z671⟩,⟨(R (R Z966 u67 67) u81 81),Z2174,Z3722,(R (R Z966 u67 67) u81 81)⟩,⟨Z1239,Z2450,Z3902,Z1239⟩⟩,⟨⟨Z336,Z1763,(R (R Z2935 u59 59) u61 61),Z4055⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3500,(R (R Z775 u95 95) u111 111)⟩,⟨Z1039,Z2228,Z3784,Z1039⟩,⟨(R u82 Z1323 82),Z2541,(R Z3926 u76 76),(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R u34 Z1801 34),(R Z3015 u124 124),(R Z4105 u112 112)⟩,⟨(R u32 Z794 32),Z2064,Z3589,(R u32 Z794 32)⟩,⟨(R u18 Z1094 18),Z2311,Z3829,(R u18 Z1094 18)⟩,⟨Z1447,Z2636,Z3951,Z1447⟩⟩,⟨⟨Z628,Z1875,Z3318,Z4127⟩,⟨(R u82 Z914 82),(R u73 Z2106 73),Z3641,(R u82 Z914 82)⟩,⟨(R Z1178 u119 119),Z2362,Z3866,(R Z1178 u119 119)⟩,⟨Z1500,Z2710,Z3975,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u32 Z1514 32),Z2736,Z3989⟩,⟨(R Z640 u9 9),(R (R Z1900 u69 69) u97 97),Z3327,(R Z4135 u112 112)⟩,⟨Z926,(R u34 Z2128 34),Z3665,Z926⟩,⟨(R u32 Z1184 32),(R u63 Z2388 63),Z3882,(R u32 Z1184 32)⟩⟩,⟨⟨Z314,(R u34 Z1714 34),(R u56 Z2878 56),Z4039⟩,⟨Z735,Z1965,Z3465,Z735⟩,⟨(R u82 Z998 82),(R Z2195 u59 59),Z3742,(R u82 Z998 82)⟩,⟨Z1268,(R Z2460 u64 64),(R Z3909 u112 112),Z1268⟩⟩,⟨⟨Z378,Z1769,Z2958,Z4060⟩,⟨Z781,Z2016,Z3536,Z781⟩,⟨Z1051,(R u60 Z2235 60),Z3792,Z1051⟩,⟨Z1341,(R u98 (R u82 Z2577 82) 98),(R Z3932 u76 76),Z1341⟩⟩,⟨⟨Z529,(R u98 Z1837 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4111⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R Z2086 u9 9),Z3613,(R (R (R Z829 u76 76) u96 96) u112 112)⟩,⟨(R u82 Z1113 82),(R (R Z2326 u111 111) u125 125),Z3839,(R u82 Z1113 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3961,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1534,(R (R Z2750 u119 119) u125 125),Z4002⟩,⟨(R u73 Z650 73),(R u34 Z1910 34),Z3337,Z4142⟩,⟨Z937,(R u98 Z2148 98),Z3686,Z937⟩,⟨(R u56 Z1192 56),(R u63 Z2396 63),Z3886,(R u56 Z1192 56)⟩⟩,⟨⟨Z318,(R u98 Z1736 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4043⟩,⟨(R Z750 u31 31),(R Z1983 u55 55),Z3488,(R Z750 u31 31)⟩,⟨(R u82 Z1009 82),(R Z2218 u111 111),Z3760,(R u82 Z1009 82)⟩,⟨(R u73 Z1277 73),Z2511,Z3913,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1780,(R (R Z2964 u123 123) u125 125),(R Z4085 u112 112)⟩,⟨Z786,(R u56 Z2021 56),Z3543,Z786⟩,⟨(R (R Z1072 u69 69) u81 81),Z2276,Z3806,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z2594,(R Z3937 u76 76),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z550 73),Z1854,(R u128 (R u126 Z3216 126) 128),Z4117⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,Z3618,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2331,Z3854,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1478,(R u60 Z2655 60),Z3967,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u56 Z2757 56),Z4020⟩,⟨(R u73 Z657 73),(R u34 Z1922 34),Z3384,Z4153⟩,⟨Z952,(R u98 Z2158 98),Z3706,Z952⟩,⟨Z1214,(R u63 Z2402 63),Z3898,Z1214⟩⟩,⟨⟨Z323,Z1746,Z2932,Z4051⟩,⟨Z761,Z1997,Z3495,Z761⟩,⟨Z1027,Z2223,Z3765,Z1027⟩,⟨(R u18 Z1306 18),(R (R Z2537 u81 81) u97 97),(R Z3922 u76 76),(R u18 Z1306 18)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1796 u67 67) u97 97),(R Z2990 u62 62),Z4093⟩,⟨(R u32 Z791 32),Z2041,Z3577,(R u32 Z791 32)⟩,⟨(R u18 Z1083 18),(R Z2299 u61 61),Z3823,(R u18 Z1083 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3947,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z618,Z1868,(R u126 (R Z3228 u125 125) 126),(R Z4124 u112 112)⟩,⟨(R u82 Z909 82),(R u73 Z2100 73),Z3633,(R u82 Z909 82)⟩,⟨Z1167,(R Z2354 u62 62),Z3862,Z1167⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2699 u120 120) u124 124),(R Z3972 u112 112),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z289,(R u34 (R u1 Z1663 1) 34),(R Z2802 u120 120),Z4028⟩,⟨Z709,(R u98 Z1942 98),Z3460,Z709⟩,⟨(R (R Z967 u67 67) u81 81),Z2185,Z3724,(R (R Z967 u67 67) u81 81)⟩,⟨Z1248,Z2453,Z3904,Z1248⟩⟩,⟨⟨Z346,Z1764,(R (R Z2938 u59 59) u61 61),(R Z4056 u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3505,(R (R Z776 u95 95) u111 111)⟩,⟨Z1043,(R u60 Z2229 60),Z3786,Z1043⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),(R Z3928 u76 76),(R u82 Z1325 82)⟩⟩,⟨⟨Z512,(R u98 Z1826 98),(R u60 Z3085 60),Z4106⟩,⟨(R u32 Z796 32),Z2065,Z3591,(R u32 Z796 32)⟩,⟨(R u82 Z1103 82),Z2320,Z3830,(R u82 Z1103 82)⟩,⟨Z1452,(R (R Z2641 u119 119) u123 123),(R Z3952 u112 112),Z1452⟩⟩,⟨⟨Z632,Z1880,Z3319,Z4128⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u73 Z2109 73),Z3642,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 Z2363 126),Z3868,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1501 32),(R (R Z2721 u55 55) u61 61),Z3976,(R u32 Z1501 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
