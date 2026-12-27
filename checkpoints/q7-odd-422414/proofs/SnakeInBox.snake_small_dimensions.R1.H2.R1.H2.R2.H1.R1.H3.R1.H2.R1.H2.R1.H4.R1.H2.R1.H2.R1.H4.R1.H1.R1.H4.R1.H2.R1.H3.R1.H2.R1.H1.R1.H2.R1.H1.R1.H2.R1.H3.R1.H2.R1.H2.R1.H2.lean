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
private def s2539081 : Store4 := (node (node (node (node (node (lf 548871) (lf 16308986035) (lf 1810525) (lf 3441003)) (node (lf 1237015) (lf 811075) (lf 860263) (lf 15435874328)) (node (lf 2214846493) (lf 14027432139) (lf 25233883224) (lf 126456051843126)) (node (lf 129204361732267) (lf 6241853525) (lf 3359035) (lf 129204361732267))) (node (node (lf 5033517067) (lf 1396146124410372118) (lf 6376087583) (lf 3375481)) (node (lf 32437673631771) (lf 56630687948871) (lf 129758144512202) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 12322785372643846045710) (lf 3285391) (lf 14630469699)) (node (lf 12684992653) (lf 52232775721031) (lf 3260741) (lf 12684992653))) (node (node (lf 43432789794823) (lf 1414162721943142426) (lf 63229100089443) (lf 3408255)) (node (lf 1286173) (lf 7047094345) (lf 7315529777) (lf 10604216350)) (node (lf 88858040197222780681601030) (lf 5436448785) (lf 3522847) (lf 14362124374)) (node (lf 96768768688270) (lf 118761685926038) (lf 3195219) (lf 96768768688270))) (node (node (lf 7674638256168252850316) (lf 8389107765) (lf 2007269) (lf 126453501706256)) (node (lf 52229017165839) (lf 99740291179273090748661770) (lf 1099011914909499570) (lf 113261375242286)) (node (lf 12416589993) (lf 12470404365078758056002) (lf 3408175) (lf 16241279077)) (node (lf 1466419) (lf 51133398278219) (lf 3244381) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 7852236853) (lf 68725718556701) (lf 3375473)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 860233) (lf 86871887822876)) (node (lf 18143888220177) (lf 14832771277) (lf 68727329366077) (lf 12482797626)) (node (lf 128654538801323) (lf 14832804051) (lf 3522875) (lf 128654538801323))) (node (node (lf 1171471) (lf 101167352135830) (lf 12913148743045081579550) (lf 3473785)) (node (lf 50031738740763) (lf 98531217821732469624815622) (lf 1941613) (lf 95668115193886)) (node (lf 1482925) (lf 114912858300615) (lf 3416479) (lf 15704342595)) (node (lf 26941189349415) (lf 52232641470487) (lf 3211591) (lf 26941189349415))) (node (node (lf 113810124972175) (lf 103366643826842) (lf 133606435250403) (lf 3539327)) (node (lf 121508719730829) (lf 13490512009) (lf 202317387923504) (lf 548899)) (node (lf 127005875314855) (lf 114912858316945) (lf 3260709) (lf 133055269191766)) (node (lf 3288719405) (lf 5973401685) (lf 3408215) (lf 3288719405))) (node (node (lf 1269909) (lf 103916399599773) (lf 57731273252903) (lf 10469212184)) (node (lf 10551960966121102950414) (lf 129207314784459) (lf 8389566579) (lf 15369355310)) (node (lf 15637749897) (lf 133605092925651) (lf 3522863) (lf 128658296356966)) (node (lf 63225878470707) (lf 50033349713947) (lf 3514795) (lf 63225878470707)))) (node (node (node (lf 4765048839) (lf 16443154611) (lf 14832853205) (lf 3482023)) (node (lf 47832446984199) (lf 1745101) (lf 58830516477995) (lf 102265050841116)) (node (lf 88521357631633) (lf 15906480269) (lf 1711436585662906428) (lf 12483076154)) (node (lf 4094009387) (lf 16443449557) (lf 3440961) (lf 4094009387))) (node (node (lf 25839664226311) (lf 12416630952) (lf 14832771233) (lf 3375485)) (node (lf 120407194837147) (lf 127008023109831) (lf 68726792478797) (lf 113260301500446)) (node (lf 1368103) (lf 114363102478534) (lf 3547567) (lf 119860592590926)) (node (lf 1360113478899417126) (lf 12617969311018801217558) (lf 3244363) (lf 1360113478899417126))) (node (node (lf 113260302041231) (lf 1548349) (lf 1876069) (lf 95667175669776)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 1666395641519816786) (lf 1876003)) (node (lf 126456052383911) (lf 14027432081) (lf 3211559) (lf 126458467762266)) (node (lf 401455) (lf 5973286937) (lf 3539287) (lf 401455))) (node (node (lf 1466519) (lf 21475328048) (lf 1612345298024710182) (lf 12214255640)) (node (lf 720663361889681550) (lf 128657491853515) (lf 8389566549) (lf 11677958190)) (node (lf 58827831877675) (lf 16309199059) (lf 3391797) (lf 15704490090)) (node (lf 102816619602099) (lf 12765570287405265141786) (lf 3359079) (lf 102816619602099)))) (node (node (node (lf 2885804043) (lf 1499191) (lf 14832738461) (lf 3424627)) (node (lf 118209782210711) (lf 1630279) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 319523) (lf 52232238784587) (lf 3187075) (lf 133053390143546)) (node (lf 12684992683) (lf 1761367) (lf 3547567) (lf 12684992683))) (node (node (lf 43433863553039) (lf 33539064422427) (lf 1777825) (lf 3473789)) (node (lf 12550660251) (lf 1646665) (lf 130307833233580) (lf 15369224222)) (node (lf 30239724199943) (lf 1712209) (lf 3359007) (lf 128656685744206)) (node (lf 97318524510351) (lf 119311441649815) (lf 3457359) (lf 97318524510351))) (node (node (lf 44532435656719) (lf 8389107771) (lf 958565) (lf 113259361976336)) (node (lf 18144022454287) (lf 58829979639883) (lf 133605898215603) (lf 1015843)) (node (lf 11879653543) (lf 50033618231379) (lf 3244331) (lf 15435874405)) (node (lf 401425) (lf 119311374647496) (lf 3473755) (lf 401425))) (node (node (lf 1728691) (lf 175925887369248) (lf 1044962122311188646) (lf 14362001432)) (node (lf 87421510402190) (lf 6241755211) (lf 134705476960436) (lf 117659958689846)) (node (lf 90067113590792198824411146) (lf 16309248211) (lf 3424567) (lf 90067113590792198824411146)) (node (lf 16308936883) (lf 120960977617098) (lf 3506535) (lf 16308936883))))) (node (node (node (node (lf 548875) (lf 1482805) (lf 68725718605909) (lf 3457387)) (node (lf 30238650343447) (lf 598083) (lf 7047274537) (lf 15704342552)) (node (lf 18144022437905) (lf 14832738507) (lf 25233784920) (lf 128655075131446)) (node (lf 129205167038635) (lf 7852466261) (lf 3391803) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 101717107859607) (lf 6376054863) (lf 3408249)) (node (lf 50029859676187) (lf 47834057990151) (lf 129758144512170) (lf 133051376877596)) (node (lf 1417385) (lf 12322848423588720623630) (lf 3293443) (lf 827459)) (node (lf 15906349229) (lf 52232775720983) (lf 3293509) (lf 15906349229))) (node (node (lf 43433863667727) (lf 103916399583387) (lf 106993846205060452603936802) (lf 3441023)) (node (lf 51129505521691) (lf 14027399367) (lf 7047094321) (lf 11677319203)) (node (lf 88859811084653856798556166) (lf 5436416017) (lf 3178789) (lf 15369683030)) (node (lf 96768768655502) (lf 118761685827734) (lf 3277139) (lf 96768768655502))) (node (node (lf 7674638256168252850312) (lf 8389107757) (lf 1892455) (lf 128652524994576)) (node (lf 17044242358287) (lf 99740291233316286277107722) (lf 1099011914909499570) (lf 117659421818926)) (node (lf 11879653513) (lf 12470512451469814947906) (lf 3440943) (lf 16242221170)) (node (lf 32439284441139) (lf 51133398278171) (lf 3162463) (lf 32439284441139)))) (node (node (node (lf 4764852231) (lf 11363716799950764785684) (lf 68725718491165) (lf 3408241)) (node (lf 30238650327047) (lf 1679561) (lf 860201) (lf 10469269532)) (node (lf 2214830105) (lf 15906513101) (lf 68727329235005) (lf 113262180548666)) (node (lf 128655344107691) (lf 16443416787) (lf 3350935) (lf 128655344107691))) (node (node (lf 17043571204107) (lf 101167352037526) (lf 14832836817) (lf 3539321)) (node (lf 10404369013426366930954) (lf 118211393167559) (lf 8389501035) (lf 100066161770526)) (node (lf 1876141) (lf 114912858300559) (lf 3449251) (lf 16241279043)) (node (lf 26941189349391) (lf 47834326425623) (lf 3293511) (lf 26941189349391))) (node (node (lf 113811198713999) (lf 103366643761306) (lf 128658297356515) (lf 9663873040)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 202317119488048) (lf 13825064995)) (node (lf 127005875364007) (lf 14027448521) (lf 3309861) (lf 14362312790)) (node (lf 3288719401) (lf 5973401673) (lf 3424599) (lf 3288719401))) (node (node (lf 1466517) (lf 103916332548268) (lf 1612345848116297798) (lf 10603446296)) (node (lf 10551960965571011592206) (lf 129207314800843) (lf 7852679253) (lf 126455514972206)) (node (lf 1400875) (lf 14430150867) (lf 3162419) (lf 133056342933606)) (node (lf 11289668611578937106466) (lf 12765570287955625001034) (lf 3162467) (lf 11289668611578937106466)))) (node (node (node (lf 22541666230281) (lf 12685090997) (lf 14832853197) (lf 3539313)) (node (lf 12282224791) (lf 1876173) (lf 1630362445917470794) (lf 10469531676)) (node (lf 10805829789) (lf 8707854109071898132620) (lf 1711436585126035516) (lf 15369453626)) (node (lf 7315234859) (lf 16443482325) (lf 3473729) (lf 7315234859))) (node (node (lf 43431850270727) (lf 12416614568) (lf 1810593) (lf 3391869)) (node (lf 12550643867) (lf 117661570236615) (lf 8389501005) (lf 117658348077086)) (node (lf 30239724216359) (lf 114363102478478) (lf 3383707) (lf 13825253454)) (node (lf 1360113478899417102) (lf 12617996333166656798742) (lf 3260747) (lf 1360113478899417102))) (node (node (lf 113261375783055) (lf 4094124085) (lf 827491) (lf 100065222246416)) (node (lf 8117414157133615890572) (lf 1663051) (lf 1666395641519816754) (lf 15435874339)) (node (lf 1384489) (lf 14027399313) (lf 3309863) (lf 128657491050586)) (node (lf 3288719377) (lf 12691760790363645214744) (lf 3342681) (lf 3288719377))) (node (node (lf 1728663) (lf 21475328032) (lf 127008828350631) (lf 12482723864)) (node (lf 87971601793174) (lf 128657491869899) (lf 8389566517) (lf 102266795671606)) (node (lf 32438747488267) (lf 133605361377491) (lf 3522869) (lf 16241361010)) (node (lf 133602945179827) (lf 121510733439179) (lf 3408231) (lf 133602945179827)))) (node (node (node (lf 5033287691) (lf 170427993702438) (lf 995415378645057692) (lf 3539315)) (node (lf 48930482233367) (lf 47834058006599) (lf 130307900334283) (lf 10469810204)) (node (lf 352291) (lf 52232238784583) (lf 3195139) (lf 12483264570)) (node (lf 15906218155) (lf 52232775721043) (lf 3178821) (lf 15906218155))) (node (node (lf 25840603750411) (lf 1414163272303001642) (lf 1712289) (lf 3539325)) (node (lf 14698143899) (lf 5436416071) (lf 130307430383788) (lf 126454441230366)) (node (lf 56628540203047) (lf 5436465229) (lf 3408159) (lf 133054732320846)) (node (lf 96218744414351) (lf 118211661586583) (lf 3490127) (lf 96218744414351))) (node (node (lf 114908697059469) (lf 68723570860085) (lf 1876195) (lf 117657408552976)) (node (lf 52229017165851) (lf 50033081278475) (lf 134156727894226) (lf 100067235512366)) (node (lf 12416524455) (lf 63227757764691) (lf 3309867) (lf 15436914790)) (node (lf 97318524526737) (lf 1794139) (lf 3490139) (lf 97318524526737))) (node (node (lf 945853788618670228) (lf 581699) (lf 127558852591782) (lf 14630469656)) (node (lf 1318945) (lf 6241787981) (lf 7852597337) (lf 119858981978166)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 3473719) (lf 90068884478223274941366282)) (node (lf 12550856883) (lf 120960977617050) (lf 3539303) (lf 12550856883))))) (node (node (node (node (lf 1161964990027087878) (lf 4094074931) (lf 68725718605901) (lf 3539307)) (node (lf 47830836387863) (lf 630851) (lf 7047274569) (lf 16241279000)) (node (lf 2214846489) (lf 15906480331) (lf 206715971502168) (lf 133053121708086)) (node (lf 129205167055019) (lf 7852499029) (lf 3440955) (lf 129205167055019))) (node (node (lf 112161729937549) (lf 100617327796375) (lf 6376054815) (lf 3424633)) (node (lf 50031738724379) (lf 98530627489893313900199942) (lf 129758144315562) (lf 10469998620)) (node (lf 1482921) (lf 12322848423588720590862) (lf 3326211) (lf 1876035)) (node (lf 15906218125) (lf 48934106488855) (lf 3342661) (lf 15906218125))) (node (node (lf 81605370723237347941498886) (lf 102816351084699) (lf 106994141352965631956762658) (lf 3473791)) (node (lf 51131384602653) (lf 14564270279) (lf 202317388120144) (lf 12214255651)) (node (lf 100617059377319) (lf 12396576851988690042896) (lf 3195173) (lf 126458199326806)) (node (lf 96218677297294) (lf 118211594469526) (lf 3342675) (lf 96218677297294))) (node (node (lf 7674638256168252833928) (lf 8389107741) (lf 57731273482311) (lf 133050571571216)) (node (lf 10551960966121102983190) (lf 120410416455883) (lf 133605831098546) (lf 119858445107246)) (node (lf 15637815465) (lf 12470512453668838203458) (lf 3457327) (lf 1015909)) (node (lf 63225610018867) (lf 51133398212635) (lf 3211615) (lf 63225610018867)))) (node (node (node (lf 2617434119) (lf 12416622771) (lf 12839352759550854397980) (lf 3441009)) (node (lf 47830836371463) (lf 1745097) (lf 128108407095464) (lf 95667980976156)) (node (lf 2214830097) (lf 14027432077) (lf 1711436585663037532) (lf 117660227125306)) (node (lf 1417261) (lf 14295916693) (lf 3375425) (lf 1417261))) (node (node (lf 25839664226315) (lf 100617260679318) (lf 1810649) (lf 3187075)) (node (lf 10671595675) (lf 127007486189767) (lf 7315742797) (lf 102265185058846)) (node (lf 1876149) (lf 114912858267791) (lf 3482023) (lf 1015875)) (node (lf 26941189316623) (lf 12617996333166656897094) (lf 3342663) (lf 26941189316623))) (node (node (lf 113811198828687) (lf 846779546229620890) (lf 133056343867619) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 1990771) (lf 14362001443)) (node (lf 100067236446375) (lf 114912858284177) (lf 3326245) (lf 14630559834)) (node (lf 3288719401) (lf 5973401625) (lf 3473751) (lf 3288719401))) (node (node (lf 1728661) (lf 103915929829532) (lf 1612345848116297766) (lf 286744)) (node (lf 88521357615255) (lf 119860593524939) (lf 7852679221) (lf 128654538260526)) (node (lf 32438747504683) (lf 133605361361107) (lf 3277107) (lf 15436054630)) (node (lf 11289920813158069854242) (lf 12765570287955625000986) (lf 3309923) (lf 11289920813158069854242)))) (node (node (node (lf 13423149193) (lf 16443187381) (lf 14832853149) (lf 3359091)) (node (lf 14429708439) (lf 1876181) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 10805829777) (lf 1695823) (lf 3129438) (lf 126456320278586)) (node (lf 7315365933) (lf 16443416725) (lf 3506497) (lf 7315365933))) (node (node (lf 25840603766799) (lf 1531963) (lf 1777873) (lf 3416479)) (node (lf 14698127515) (lf 126457663258823) (lf 8389500973) (lf 119857371365406)) (node (lf 56628003282983) (lf 114363102445710) (lf 3244303) (lf 15369617486)) (node (lf 1360113478899384334) (lf 12617996332616565440534) (lf 3293515) (lf 1360113478899384334))) (node (node (lf 113261375897743) (lf 4094124077) (lf 860261) (lf 102264245534736)) (node (lf 1302559) (lf 50033081294923) (lf 1666395641519685682) (lf 15704342563)) (node (lf 3288670247) (lf 941365585509941392) (lf 3424553) (lf 133055537627226)) (node (lf 401453) (lf 14564384981) (lf 3359067) (lf 401453))) (node (node (lf 1466523) (lf 175925887369248) (lf 127558852821190) (lf 548888)) (node (lf 87971601793166) (lf 1679437) (lf 112434676543674628493180980) (lf 12214362166)) (node (lf 58827831894059) (lf 14698602707) (lf 3359031) (lf 58827831894059)) (node (lf 12550840499) (lf 121510733439131) (lf 3424615) (lf 12550840499)))) (node (node (node (lf 2885902347) (lf 170427993702422) (lf 6376087639) (lf 3342709)) (node (lf 48930482233365) (lf 56630151028807) (lf 130307900137643) (lf 15369207836)) (node (lf 417827) (lf 43435743043599) (lf 3227907) (lf 13825065027)) (node (lf 12685025453) (lf 48934106587207) (lf 3195205) (lf 12685025453))) (node (node (lf 43432789794827) (lf 1414163272303001626) (lf 120960776274080) (lf 3359103)) (node (lf 120409073901723) (lf 5973286983) (lf 7315726417) (lf 128653464518686)) (node (lf 56628003266567) (lf 5436465225) (lf 3473695) (lf 13825441870)) (node (lf 96768768688294) (lf 118761685926086) (lf 3244369) (lf 96768768688294))) (node (node (lf 114909770817679) (lf 68723570860077) (lf 1908965) (lf 119856431841296)) (node (lf 18144022421519) (lf 58829979607051) (lf 134156727894194) (lf 102266258800686)) (node (lf 11342766217) (lf 63228026200147) (lf 3326251) (lf 15704342629)) (node (lf 97318524493969) (lf 52233044189267) (lf 3539291) (lf 97318524493969))) (node (node (lf 29139004497941) (lf 614467) (lf 127008761233574) (lf 827416)) (node (lf 18144022470681) (lf 7315529805) (lf 206715971502168) (lf 12214640694)) (node (lf 90068884532266470469812234) (lf 5973385299) (lf 3506487) (lf 90068884532266470469812234)) (node (lf 133603213631667) (lf 120960977551514) (lf 3359083) (lf 133603213631667))))) (node (node (node (node (lf 1543626759) (lf 7852171315) (lf 68725718605853) (lf 3285391)) (node (lf 30238247673863) (lf 630857) (lf 7047274537) (lf 1015832)) (node (lf 2214846481) (lf 13758980237) (lf 68727329366109) (lf 12214829110)) (node (lf 102266259734699) (lf 14564368595) (lf 3473723) (lf 102266259734699))) (node (node (lf 112161730035853) (lf 101167352135846) (lf 6375989279) (lf 3449251)) (node (lf 50029859659787) (lf 98531217785703672605851654) (lf 129207784521898) (lf 10603487262)) (node (lf 1876137) (lf 12322848423038629232654) (lf 3350935) (lf 15435874371)) (node (lf 1433647) (lf 52232641470535) (lf 3162439) (lf 1433647))) (node (node (lf 96217938927759) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3506559)) (node (lf 121508719730843) (lf 15638012103) (lf 202317388120112) (lf 12482723875)) (node (lf 127005338443943) (lf 14027448525) (lf 3227941) (lf 128657222615126)) (node (lf 1450033) (lf 1777753) (lf 3359063) (lf 1450033))) (node (node (lf 1237141) (lf 103916399665309) (lf 57731273482279) (lf 9664692240)) (node (lf 10551960966121102983182) (lf 129206509478091) (lf 2007157) (lf 11677769774)) (node (lf 15637881001) (lf 120410953392339) (lf 3506479) (lf 1876092)) (node (lf 63225878454323) (lf 52232909905995) (lf 3318163) (lf 63225878454323)))) (node (node (node (lf 4764917767) (lf 12685058227) (lf 12839492372788570325020) (lf 3457393)) (node (lf 47832447049751) (lf 1876169) (lf 1925227) (lf 100066027552796)) (node (lf 2214797329) (lf 15906611405) (lf 1711436585663037500) (lf 119859250413626)) (node (lf 3288703019) (lf 14832836821) (lf 3408193) (lf 3288703019))) (node (node (lf 17043571204103) (lf 12416630964) (lf 1810641) (lf 3219847)) (node (lf 102815008792731) (lf 127008023060679) (lf 7315742765) (lf 10603749406)) (node (lf 125356406571176) (lf 113813078204559) (lf 3514795) (lf 117661569302606)) (node (lf 25841409253391) (lf 12617996333166656897046) (lf 3162443) (lf 25841409253391))) (node (node (lf 95668115996815) (lf 102816283967642) (lf 133056612303075) (lf 86871082516496)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 64329148424243) (lf 14630469667)) (node (lf 126455515512999) (lf 14027448465) (lf 3162407) (lf 15369715802)) (node (lf 3288719377) (lf 5973385241) (lf 3490135) (lf 3288719377))) (node (node (lf 1269911) (lf 4094042145) (lf 1612345848116068390) (lf 11677319192)) (node (lf 88521357615247) (lf 128656686547147) (lf 68727329415253) (lf 133052584837166)) (node (lf 58827026571307) (lf 14698586323) (lf 3309875) (lf 133056611369066)) (node (lf 11289920815357093109794) (lf 12765570287955624935450) (lf 3342691) (lf 11289920815357093109794)))) (node (node (node (lf 1812062219) (lf 16443220149) (lf 14832803997) (lf 3391859)) (node (lf 14429905047) (lf 125358554317000) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 10805813393) (lf 44535523139655) (lf 3162371) (lf 128655343566906)) (node (lf 11879686315) (lf 9003002018649834406036) (lf 3522881) (lf 11879686315))) (node (node (lf 43432789811215) (lf 33539064487963) (lf 14564335777) (lf 3441021)) (node (lf 120409073885339) (lf 126458200129735) (lf 130307900154029) (lf 10604027934)) (node (lf 56628540153895) (lf 113813011087502) (lf 3244315) (lf 126457662455886)) (node (lf 1360112928808026126) (lf 119311441748167) (lf 3359055) (lf 1360112928808026126))) (node (node (lf 1187857) (lf 4094124061) (lf 893029) (lf 9664225296)) (node (lf 18144022454295) (lf 58829979623499) (lf 1666395090623021106) (lf 16241279011)) (node (lf 10920940892388331929608) (lf 1728595) (lf 3162411) (lf 14630748250)) (node (lf 401449) (lf 14564384969) (lf 3391835) (lf 401449))) (node (node (lf 1728667) (lf 21475229728) (lf 127558852821158) (lf 13825064984)) (node (lf 87971601760398) (lf 5436448843) (lf 134706483601589) (lf 113261912113206)) (node (lf 58827026554891) (lf 16309215443) (lf 3408183) (lf 58827026554891)) (node (lf 133603213615283) (lf 121510733373595) (lf 3457383) (lf 133603213615283)))) (node (node (node (lf 5033385995) (lf 170427993604118) (lf 6376087631) (lf 3252619)) (node (lf 1269787) (lf 56630687899719) (lf 129207851638955) (lf 126454307012636)) (node (lf 811043) (lf 12322848423588720623686) (lf 3260675) (lf 14362001475)) (node (lf 15906250925) (lf 48934106587159) (lf 3227973) (lf 15906250925))) (node (node (lf 25840603750407) (lf 1414163272302936090) (lf 1859683) (lf 3383707)) (node (lf 14698373275) (lf 5973352521) (lf 7315726385) (lf 133051511095326)) (node (lf 56628540137479) (lf 5436465169) (lf 3490079) (lf 119861129461846)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 3162451) (lf 792729753094504590))) (node (node (lf 7674566190327676371080) (lf 68723570860061) (lf 1941733) (lf 15369109520)) (node (lf 52229017165847) (lf 99739700883462732043010058) (lf 134156727763122) (lf 11677491246)) (node (lf 15637749927) (lf 63228026216531) (lf 3359023) (lf 15705350250)) (node (lf 97318457409704) (lf 52233044189259) (lf 3178845) (lf 97318457409704))) (node (node (lf 14295474325) (lf 680003) (lf 1908841) (lf 1875992)) (node (lf 18144022470673) (lf 7315628109) (lf 25233883240) (lf 15369420854)) (node (lf 102816082665643) (lf 6241820755) (lf 3522871) (lf 102816082665643)) (node (lf 16308953267) (lf 120410617757850) (lf 3391851) (lf 16308953267))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19423bac3730779 0x11aa3bbc1d903a2 0x11b23bcc27b0502 0xa5a3bdc119023e) (w 0xb0c199477d8596 0xa64235477f866e 0x1e0e3bb84ca8f03 0x17c201ac0350365)) (q (w 0x18fc29c47858c7e 0x158a3c3c58d0a73 0x18fc2c647898c4e 0x1e3605480e48f17) (w 0xcca3c7c06f0491 0x18a23c8c04b0692 0x1e4e2fb84ff0a5a 0x14c42cb479588d6))) (q (q (w 0x16523cbc2770b2f 0x165629f82770a5e 0x18923ccc09f0491 0x1e762c8879b8c4e) (w 0x189631286270c19 0x9da3cfc3770779 0x112423a47a183b2 0x1e961bb83c48f47)) (q (w 0x14123d3c63f0abd 0x191c28a45058902 0x14fc3d5c52f0f53 0x14523d7c0e90f5b) (w 0x1ece29987b18c7a 0x18fc31047b58c42 0x1ee63c286208f6f 0x1eee240850508d6)))) (q (q (q (w 0x17da2c0c63f0b01 0x56c11447bd8a5a 0x1f063da85048f7f 0x13fa3e1c1ff0299) (w 0x1e2c2af47c58c42 0x1ede3db85748abf 0x13fa3e3c2eb07f1 0x1e4c23647c98f6a)) (q (w 0x1f2e0af848c8f27 0xfea3e6c37307f1 0xc043be47cf80ea 0x18223e9c3350fa3) (w 0x132c31e87d58c7e 0xa5a3ebc4810a2a 0x9da1a6c349069a 0x1ec429987d98b1a))) (q (q (w 0x1394239822c8f63 0x1d427247db83fe 0x1f7e3da85008fbb 0x1f8619b877f056d) (w 0x7122a0c5310a81 0x4ec0d847e3830a 0x1f9e0fe82288fcb 0x91a3f4c7a70c11)) (q (w 0x74413b47eb83fa 0x1fbe14c83ac8fdb 0x3dc3f8c06f01e9 0x1aa40c286ac8fe7) (w 0x1fde29987c48feb 0x1fe623881310459 0xfea3fdc04d0385 0x2a407347fd8176))))) (q (q (q (q (w 0x1f4e3e983368fff 0x11ec400c167044d 0x12043c148038292 0x20160ba81b28f07) (w 0x3da403c34f0669 0x18b42b54809822a 0x4840f685430ad7 0x202e04c80f883db)) (q (w 0xda41e0839109b5 0x203e12c8270901b 0x203a408c21509f1 0x204e0e881b10abe) (w 0x2056279825b0a1d 0x7360e6848b098d 0x205e16182cb0785 0x131a40cc7d50be1))) (q (q (w 0x2076281881b8c4a 0x1e6240fc4ab0902 0x16042c6479984a2 0x1f461c387d09043) (w 0x1784411c61f0b3d 0x11da206c40d0512 0x13407a45e18296 0x1b6c02686f6904b)) (q (w 0x20a62998630904f 0x16ea2dcc6110b71 0x14ac2bc45bb8bd2 0x18cc31a858e9057) (w 0x1ad2417c275105b 0x18fc2ea4831883a 0x20d631a85829067 0x20de05980b50e1d)))) (q (q (q (w 0x1d2a41cc8330c61 0x169241dc757083a 0x20f62a682890a4e 0xcc241fc34b052d) (w 0x104c41f48418562 0x210e3218514907f 0x2116372804d0e61 0x211e20f84230e7d)) (q (w 0x6d4424c52d0ac9 0xd1c14b484b8b26 0x1b04212874a909b 0x1ac4212872e909f) (w 0x109c21186b290a3 0x107437d485190a2 0x18fc2ba48538df2 0x21563ce85008aeb))) (q (q (w 0x87c42bc5750b19 0x216e0f0823c90b3 0x172a2bec52f0af9 0x18fc2e345cb8c4e) (w 0x191242fc62110bb 0x14542b288618c22 0x15a2431c1b50acb 0x52c11645698a62)) (q (w 0x219e31a863290cb 0x171a297c52f0a7d 0x14842b6453f8f16 0x4ba290c54903de) (w 0x166c14448698e86 0x21b63b3812e90d7 0x149e09085270a99 0x116c2a6c46109b9)))))) (q (q (q (q (q (w 0x21c61ba83c090df 0x1292439c1850379 0x13407c4875830a 0x21e60f0824890ef) (w 0x9d243dc4490945 0x2ec079487d9096 0x16da440c09310ff 0x18d42eb48838c7e)) (q (w 0x13922e4c5c9110b 0x17d423748878892 0x14f62dc853c9113 0x15e2444c52b1111) (w 0x109437147898f12 0x13c19a488b8d52 0x1ae42128742911b 0x1b8421386a8911f))) (q (q (w 0x20c641886b29123 0x20c421284210e7d 0x224e0a5847a9063 0x1a9244ac14b0389) (w 0x18f244bc25904ae 0x1e2e28a82750f16 0x226638a82570d3d 0x226e34682650de1)) (q (w 0x227635082650ee1 0x3a244fc48108dd 0x206426545958b2a 0x228622086bc9033) (w 0x118426d48a38d7e 0xdac1e048a588b6 0x191e2f48646914f 0x17f2454c52d0c1d)))) (q (q (q (w 0x22b631088ab8c7e 0x8be1188125045d 0x8c60e7884b04ed 0x18623f4c7e9098d) (w 0xc0417846198c4e 0x22be3ea85fc9097 0x1852458c8ad09fd 0x22d62c688b38c7e)) (q (w 0xfec1ff830305dd 0x22e60fd8248916f 0x144445dc82d04e5 0x1d4245fc265117b) (w 0x18c2460c6fb0276 0x231624988c39156 0x15da463c8b30c11 0x91a464c6170c6a))) (q (q (w 0x20a430a48cb83c2 0x233631085029053 0x233e10682130491 0x1434468c8670c45) (w 0x208411e48d389fe 0x6da46bc27311ab 0x18b428b47898f12 0x484002854311b3)) (q (w 0x5be0b7817711b7 0x9220bbc4eb0a01 0x18d430b44eb84a2 0x134c464821c91bb) (w 0x14041d1821c9193 0x14cc29486210aee 0x14021d1c6150c2e 0xea41cd821d0f6e))))) (q (q (q (q (w 0x17ca1d1c3a309aa 0x1b021d4c6170c6a 0x157c13a452989d2 0x145c00246158366) (w 0x17f424a45178a32 0x219c30545198a66 0x185e27484d48bfb 0xefa46fc1970315)) (q (w 0x14c42c443bf8532 0x238603980f28a63 0x1132471c13b08e1 0x14b42bd444d88b6) (w 0xe8e27483a291cb 0x120428148e783d2 0x1f563ea85b691d3 0x235a296c52d0b25))) (q (q (w 0x6140e048eb84ae 0x14b6296860e91db 0x135a477c4c904ee 0x1fa40d948f183d2) (w 0x2fc1ba83fe8fd3 0x9cc42b821c91e7 0x23d605f83fa90af 0x161c301c6110c05)) (q (w 0x6640ce81c08b0f 0x23e60ac81c091ef 0x8f2472c8e50bed 0x161c11f48fb83d2) (w 0x18d42ff48fd892e 0x12522bbc5770bff 0x8ea2c3c23f0b0e 0x15e410d48ff8a62)))) (q (q (q (w 0x16fa295c1e10a56 0xd842cd85798c5a 0x18b42d745bf8512 0xa2416f859b0b5f) (w 0x240e274873c9203 0x20fa482c0bb1075 0xbac1ff483f8822 0x24262558512920f)) (q (w 0xf0415583d5052d 0xb1415a490b878a 0xf0a486c3c50782 0xffa487c3d70556) (w 0x12ac264491186e6 0x245631385f49227 0x53a48bc43901e5 0xac419b47bf8f7e))) (q (q (w 0x246e20983fc9233 0xfe248ec413052d 0xe3c14b491f8826 0xc2440b83c11243) (w 0x249602683329247 0xf0a493c30307f5 0xf5c14b47d18fa2 0x48c119492987aa)) (q (w 0x24b649483c29257 0x1dda497c389052d 0x104448e49318092 0x24d621980f29267) (w 0x13a449bc3cd0a01 0x24ee19680f69273 0xef249ec43301e9 0x239410f493f8652))))))) (q (q (q (q (q (q (w 0x231428948e588de 0x25063018496918b 0x21324a1c14d08ed 0x13419b484d8696) (w 0x1efe3df822c928b 0x251e04980f300ea 0x252639a841f0e9d 0x14ce29986310a25)) (q (w 0xa2400288d90b35 0x236e0f188da91b3 0x120409d881908d9 0x252e10b84f89033) (w 0x253637d841f0ded 0x253e33b841f0cf5 0x8b24a8c43f09b9 0x1074397495383fa))) (q (q (w 0x1cd24aac8470e62 0x93a4abc7430846 0x20f4090495983fa 0x256e27984f1107b) (w 0x257639c84230e8d 0x257e32d84230cb1 0x258637084230dc5 0x258e386841d0e1d)) (q (w 0x25963a2841d0ea1 0x259e371841d0dc9 0x25a633c841d0cf5 0x112a4b5c11501e9) (w 0xdcc1e0444b88b6 0x25be1c984da92db 0x9d24b8c36d07f6 0xbac19848d591aa)))) (q (q (q (w 0xa84370884d12e7 0xa6437484490dd6 0x1486290812092eb 0x392493c92707fd) (w 0x13924bbc425010a 0x11cc226497983fa 0x25f631a853a92f7 0x19024bfc4e90fbd)) (q (w 0x14541f58981910a 0xb5416d88d89307 0x261e17783f8930b 0x9ca4c4c26504e5) (w 0x2f4124485590aa 0x14ce29985d49317 0x12ac24945d587d6 0x263e1648014931b))) (q (q (w 0x16f22ebc97d0bad 0x208e1a282891046 0xfba4bec35911b1 0x3924c8c2d90146) (w 0x3fc33449938142 0x5403240ff8c96 0x265615883c4802b 0x140a47cc8f90389)) (q (w 0x75c2634997878e 0x152c09084831333 0x98c14485a30bce 0x143428983830412) (w 0x1372241c6090c62 0x984139499b83fa 0x26662458998933b 0x173a4cfc1e109bd))))) (q (q (q (q (w 0x139c4cf457d8afa 0x268e128824a9343 0x191e28a86470b9d 0x1eb43c649a58766) (w 0x26a63208514934f 0x18ce31986350c81 0x26ae28686418a2a 0x19ba2d2c5a50511)) (q (w 0x10fc25349ad879a 0x1eae3d585da935f 0x218628a88610bed 0x26ce24089b188d6) (w 0x12ec3dd819b135d 0x10fc3ca49af8dd2 0x12040cd84a7136b 0xe441de82990976))) (q (q (w 0x1bac14886e909ce 0x11ac3dc8502936f 0x144a4dcc6eb0902 0x191428a482d905a) (w 0x26ce4d986ea9377 0x137c4dec0711215 0x26de14886e9136e 0x183e30786111375)) (q (w 0xce424089bf898a 0x26dc4b382b70662 0xef24dbc6eb0952 0x270614886e91252) (w 0x173a4e1c0fb01e5 0x23c4d249c58bd2 0x14543198512934b 0xa4427389ae8c67)))) (q (q (q (w 0x136c21f89b8935f 0x270437182a1135e 0x1bac4db86e1056a 0xad44e086e3135a) (w 0x14c432449af936e 0x137a120c5150482 0xfe41c989b780ea 0xf024d7c9af07fe)) (q (w 0x1f0437549c180e2 0x126c26d84e7138f 0x1f3c3718967135a 0x13941c883931382) (w 0x126e4d7849b09b6 0x26be28286250989 0x15fa4e4c5971311 0x87432489cb8b32))) (q (q (w 0x273e04489cd8a2a 0x11da4e8c2470db9 0x1f0e091848d0f86 0x1ba414884bb0892) (w 0x126e24d844909ca 0xef24e9c2b50779 0xadc19849d5878e 0x2766100818693af)) (q (w 0x145421089310d51 0x18443048645098e 0x11ac2f885f70c7e 0x2764253843f0902) (w 0x12043ca45f18dd6 0x137c27284e7087e 0xcc419982990be2 0x84427c45f18dd6)))))) (q (q (q (q (q (w 0x1b8a4edc6e91263 0x11ac1e382a10782 0x189c31085f50a06 0x18f432180810c7e) (w 0x120436d8515139a 0x1aa408880ce8beb 0x101c04f80a90d1a 0x131c289823d0eee)) (q (w 0x166430486310b12 0x145431e86490c7e 0x7f436e826b04b2 0x10fc24085f503e6) (w 0xc440f089db09b6 0x1b8420f86f10dd6 0xc3c18584b70be2 0x126c3748297060a))) (q (q (w 0x139c3e441f38952 0x107c0f984df0902 0xc1425485f10dc2 0xa5c37584b70616) (w 0x1b920f9c6e90936 0xc140f985f187f2 0x1ba424d8297061e 0x13944ec84a683e7)) (q (w 0xc1425b81f30892 0x7ce374849b052e 0x126e128825913a1 0x3922fac371052d) (w 0x1ed42814643811e 0x17ac316859a8f6b 0x13c4223859b8512 0x1314282846b067a)))) (q (q (q (w 0x17a430486210bf2 0xeb42e385cf0c7e 0x25844d682a10902 0xddc37189d70dc2) (w 0xbd4182830b0de2 0x133437386c30dbe 0x7cc1ab84a9091e 0x17d40f945c78dd6)) (q (w 0x23322e3c6e90b8e 0x26b428145cf90ba 0x27664d683ac93a3 0x8a24edc48108d5) (w 0xb4c25349dd80e6 0x12dc0c384a693bf 0xa2225bc297060a 0xacc23a459f8b3e))) (q (q (w 0x11d43e5847c93c3 0x160c31a89a88f97 0x9224f1c23f0b07 0x1e426e84f9042e) (w 0x11240f984b700ee 0x7cc1b885c70dd2 0x213417389d683e7 0xba448f44b7852e)) (q (w 0xfba4f2c6e50b8f 0x168c14449e78152 0xf041e389b88b47 0x14524dcc6a9012a) (w 0x247c37249e98842 0x184432289b913d2 0x10fc14c846b0bee 0xb9c1a384a10662))))) (q (q (q (q (w 0x1392322c6eb0902 0x1ed248fc4db1262 0x27943758481083e 0x191437089d3078e) (w 0x1916374829703e6 0x12dc37082a11361 0x10fc3758481083a 0x191437186e9123e)) (q (w 0x1916374829713ca 0x176a498c10b04e5 0x90436e45db8bd2 0xffc0b5809f048a) (w 0x8722f4c1e1094a 0xf544e949b1811e 0x140a4f2c9611373 0x27a636d821d074a))) (q (q (w 0x44c4f5c09301e5 0x294054868d0d52 0x1b7412c823d013e 0x15fc2c489e903fa) (w 0x192431f85990c42 0x26cc24085150c7a 0x137c37181e10dd6 0x15fe37884db087e)) (q (w 0x14322c4c2ed0941 0x1f2231ec4b3080a 0x15fc27386eb0902 0x160e2c1823c8aff) (w 0x136c31fc43f1365 0x270431f84e493d3 0x19141ea83bd0532 0x27b64ed86ea8c7f)))) (q (q (q (w 0x27a22bfc63f0afd 0x10443e386e10542 0xbac2f4463f8dd6 0x1b9431f86448bd3) (w 0x16da4f4c6e30afe 0x1bac240831f0fee 0xf3444d88548b6f 0x194433780fb022e)) (q (w 0x16dc19c833f087a 0xb4c37086eb0542 0x139c1c983f90f8e 0x15fc372864513d2) (w 0xe4431f45b78dc6 0x1b9432286e30b6e 0x1f1c4e945b78afe 0x274c1c787ce8c7f))) (q (q (w 0x19142bf86e50b6e 0x1b940f985e909be 0x18fa2f4c4df0afe 0x16dc2f483910726) (w 0x15fe322857f0dca 0x259c2dbc4110f8d 0xa4437489bc8bd3 0x26d231fc9e50bd2)) (q (w 0x120414c87cf89ce 0x18fc1de84df09ca 0x15fc4f285e907aa 0xfb22bfc6eb0c8a) (w 0x26041f6463f813e 0x1f0c0c346458a2a 0x112437484e50402 0x15fe0f9857f10f6)))))))) (q (q (q (q (q (q (q (w 0x27623e1c2b10779 0x27b42fb86110b9a 0x17de01b80e68b9b 0x18462bf86e90be9) (w 0x13e23fbc4611021 0x117424644f988c2 0x12ee22f84ba891b 0x252a25cc45f0971)) (q (w 0x46c0bd48118726 0x13d622c84f482f7 0xb8a154c27b0551 0x9f417042e384fa) (w 0xb7e13e82de85c3 0x7ba0bec11b02f9 0x4740f541ef823a 0x50608c814083d7))) (q (q (w 0xd821b2c27f06c9 0x9fc1b1436184fe 0x5e608d817886c7 0xa9a0a1c1190285) (w 0x9ec15242a784f6 0x111608f8444854b 0x111a221c11f0885 0x10843c64447823e)) (q (w 0x2416482884e8f1b 0x5ba0f6c11d03d9 0x9f44c2416f8236 0x25f613f897c9297) (w 0x12291c5230009 0x146c00245258a4a 0x147628e80048a37 0x482002c51f0009)))) (q (q (q (w 0x1514090451f8a86 0x15162a381208a87 0x4822a3c5490241 0x15540ab41218a96) (w 0x15262b8820a82af 0xa22105c5730415 0x1684144454b8b3a 0x15562f284288513)) (q (w 0x1452214c5e30851 0x18d42a445158c92 0x55e31381568a93 0x17aa105c5990415) (w 0x18b42d345718c5a 0x153e316854e8ae7 0x10a22abc62d0aad 0x18bc2e044298c5a))) (q (q (w 0x146e317851a8b33 0x152a2a1c62f0a85 0x187c28e454b8c5e 0x151630f85448a3b) (w 0x16ca2cec61f0b3d 0x181c002459f8c0e 0x151e3038546800b 0x16aa144c6070511)) (q (w 0x179c2da45a18bce 0x148e2f385228b4f 0x15722d1c5e70b45 0x162c292455d8b16) (w 0x111614084448a4b 0x111a221c2810885 0x114c22244478502 0x110e2298442888b))))) (q (q (q (q (w 0x113a223c453088d 0x1184408444f88b6 0x16ae21286428b17 0x53a2d9c4251349) (w 0xf242d145b582b6 0x178e1d685c18796 0x210c22385cb0bda 0x133436f86e71366)) (q (w 0x184417a8357091e 0x12dc37082a10afe 0x1bac37489670dc6 0x1e0a2f2c6110522) (w 0xcc22f3c33906a2 0xddc2bf45eb8532 0x38c19345e58bca 0x172c2dc83f1076a))) (q (q (w 0x26a442189bb110a 0x128421f85cc8c0f 0x12844ba896105d2 0xdcc17486e3096e) (w 0xd5c0f986e90bca 0x12de30882910afe 0x85c0c380770491 0x1e426e84f90252)) (q (w 0x15fc37485f50522 0x12dc0f9844910f6 0x17364e5821c896f 0x26427f86db0c56) (w 0x108440686a90102 0x139c24087c912ce 0x112c27284db03c2 0x1b9437482970dd6)))) (q (q (q (w 0x26b446645e5896e 0x1b8c4b384810f66 0xa5c37585e506d2 0x1f744b845e58dd2) (w 0xa5c2f285f586da 0x179625b844b0dd2 0x260a308c25704e5 0x1cc3df461f85b2)) (q (w 0x9240cc81888c4f 0x18be03b862d849e 0xfb231ac7b30b19 0x18c444285110f32) (w 0x1322321c7b31352 0x8e424b46498c1e 0x15be291856e8fbb 0x149c2d282bf0a05))) (q (q (w 0x131426381d503ae 0x182431084f309e2 0x1b7c37387b30f92 0x259a406c4810d86) (w 0x247c255880d06ee 0x1bac22586e90de2 0xbd414884b70dda 0x217c1d7480d8bca)) (q (w 0x258430748118a02 0x482307c3470bce 0x131c2e081d503ae 0x1f2430488cd09e6) (w 0x1b0c36f86e70f66 0x233617289d690bf 0x183c466896110bd 0x12ac1b984810dc6)))))) (q (q (q (q (q (w 0xbd440686f1123e 0x112c37485e50522 0x179625b86ed0dd6 0x25ba307c0af0199) (w 0xe2c272480d8712 0x14f4073496f89ba 0xbc41984981864e 0x26163e186e09307)) (q (w 0x1bb44c686031375 0xda44c386e4934b 0x26d63708961083e 0x26f61b6836912cd) (w 0x226c21f82d91189 0x104420b880d0dca 0x276637884ab0802 0x1f224f2c9a50de1))) (q (q (w 0x136c4f084e708fe 0x11da4f4c9e5087e 0x1f2436d847f044a 0x139c0f08081139a) (w 0x279421f896f09b6 0x1b9416c89e90782 0xa5c37089d9130e 0x12dc37685e50dd2)) (q (w 0x27be21f89a4844b 0xb644f782b30f95 0x1ba41b683690dca 0x1bb42f286e10de2) (w 0xb644f449f1896e 0x261c11286e507aa 0x1bb437089d913e2 0x1ba414b85e5096e)))) (q (q (q (w 0x27a644d8632844b 0x27c63788401082e 0xce41a787770991 0x3a4046852493e7) (w 0x44c4c4868c93eb 0x12242d289f50d52 0xb74199885f0052 0x1b7c37382d305ae)) (q (w 0x14bc2c6837b0d86 0x1ecc30489f30f52 0xb5e07d86f10956 0x122c42fc2630a4d) (w 0x17bc27387c90a1e 0x10fc22284db133a 0x163426686c30dce 0x17c24fac7b30c62))) (q (q (w 0x27d44f282d305ae 0x18244f9843d01f6 0x118c3e186e30f66 0x1bb437884ab13e2) (w 0x273c0ff86da85af 0x1b8c33784df03c2 0xdc416b83d50722 0x1ba414b85e5044a)) (q (w 0x27644da4225896e 0x259a16bc6ed0dc2 0x17c61c784110f86 0x26d64b387fd1115) (w 0x17c44da83d50f85 0x12dc11289bd05ae 0x89637482970bca 0x294289883907dd))))) (q (q (q (q (w 0x1f2a16bc25f080e 0x16ec21f831f0532 0x17c637487a9134a 0x26f6151829b11b1) (w 0x276624584891079 0x13224f2c4071321 0x10fc3e549f19152 0x22ac18f84930532)) (q (w 0x1ddc26486091106 0x137a4fbc33906a2 0x10fc24949f98c5e 0xd5c318891f1156) (w 0x106444d85d50a26 0x27ee14886e90802 0x226c20385331321 0xcfc47745338d1a))) (q (q (w 0x3ec08b86510eee 0x27f63bb827491df 0x1aa431d81150b2e 0x226c29984070a26) (w 0x10f407d88ef0d1a 0xb6425589f713f6 0x1bb411285e50dd2 0x10644f44533896e)) (q (w 0x272431d48ef8802 0x1a3444d84070a26 0x45c3bb87b09393 0x10f44e4c0fb1392) (w 0x1b841a384ab11de 0x12dc37682250a66 0x23be3d589908a67 0x264607980670195)))) (q (q (q (w 0x143a4f4c5250bdd 0x42c4c445fd8bfa 0x144c31d85970cde 0x137a4fbc40704ca) (w 0x96427386dd0402 0xd5c1f085130a1a 0x1b841988299075a 0x1fba4fdc2d305b2)) (q (w 0x10fc48f87cb06ae 0x27144fd898d0fdf 0x26a43d485ff10ce 0x27ee25586e90dc6) (w 0xb4c16c88410dc1 0x27d41db87ca93ff 0x118c37489a5087e 0x27fc08286ed0956))) (q (q (w 0x25448b49f58dda 0x27d435449ff815a 0x1a344fd866f13fe 0xa442f2843513ee) (w 0x12ac29983c7044a 0x140a299c4b70dda 0x17124fac2770f3a 0xd5c26f49f78a4a)) (q (w 0x11fc098847a93f7 0x1eb40724a018532 0x25460f089508f5b 0x18ca299c5330de1) (w 0x17c2319c6ed0956 0x280e37085f185b2 0x28160ff80930451 0x1bc4324c4ab0c91))))))) (q (q (q (q (q (q (w 0x1bb419c83510eee 0xb7a503c225096e 0x143a504c4950042 0x126c0eb81d512b6) (w 0x125418b816b0992 0x10fc26c829b0926 0xa6419887cb0dc2 0x1ba41fc8357075a)) (q (w 0x12ac36186df0dce 0xb4c3f789a4862f 0x17fc37186e9062e 0x1ecc30489a910ce) (w 0x1bb437887a9138a 0xa442f286e3135a 0x14cc372841305ea 0xc5e25b8a07044a))) (q (q (w 0x1a3412c80b70db9 0x1aa23f7c98904e6 0x42c082868d0162 0x165c33787ef8fde) (w 0x10fc249860512b7 0x249c1fc891f05a6 0x1bc4255831706e6 0xa4425b86ed0dd2)) (q (w 0x89429986e50826 0x12de1c2883c862f 0x1e92299c30107f1 0x1b8435482b1012a) (w 0x1b944b3841f0842 0xb941bc83f8940f 0x2ec4484a0b92c2 0xdcc49383f905ca)))) (q (q (q (w 0xc5c50384131416 0x1442112c5e5044a 0x252c1f7431790ce 0xa6418f45e5883e) (w 0x282e3cd84fe940f 0x100444d85110c6e 0x1bbc27484170de2 0x89437482970de2)) (q (w 0x9ca506c6eb0902 0x20e41f64a0f8b2e 0xfb42e483ae9073 0x17261af83cd010a) (w 0x100444d86410a21 0x1bc411286ef09d2 0x28463748297082e 0x1b944b3841f1309))) (q (q (w 0x20460448810930b 0xe3c50689851421 0x1ba414b84110712 0x12ac16c85d4930b) (w 0x28362ed85f88bab 0x1442508c63504e5 0x20e612f80a51072 0x284e26287d5063d)) (q (w 0x190c46e81e109a9 0x14fc13b46439352 0x1aa41e68085075e 0x45c08987770cde) (w 0x277c509453f81f6 0x162425484bb0336 0x1bac22684810542 0xa642f149df8dc2))))) (q (q (q (q (w 0x10fc22187cb0bda 0x1ea446e89c509a2 0x17222f1c4631352 0x454354866f0146) (w 0x178c318863c8b93 0x1b9c37489df0f66 0xd7c24783db0dbe 0x89437786f109d2)) (q (w 0x12a425045e38672 0x134428682d3087e 0x20cc459886707d6 0x19ba31ec58d0b1e) (w 0x19444efc277021e 0x1ddc31a843d069e 0x261421e85e3069e 0x172431e89fc8bc7))) (q (q (w 0x14fc346889b080e 0x1bc427485e301f6 0x14fe11286ef06be 0x101c132882f0a21) (w 0x281c1de45c989d2 0x143a2f1c35707c2 0x12a425d819b0936 0x13440f0843f0b12)) (q (w 0x126e37883db09aa 0x98c25989d909fd 0x178c288850d04c2 0x18c446e85bb0936) (w 0x1ecc4d487a90c42 0x1b0c36f86e70dc2 0x13a4374829706f6 0xce411286ef0de2)))) (q (q (q (w 0xf0a24dc985087a 0x4342e445e39276 0x24ee0cd84ba8c7b 0x281e25089fd894e) (w 0xef43e18329089a 0x1b7430786a89427 0x9c4407810704a2 0x284c1c6863504ee)) (q (w 0x19443bb863d0d1a 0xa5c21e849b069e 0x14fc37189850dd2 0xe3611286ef0de2) (w 0x9dc34681170eed 0x1bc43d9858d1312 0xe361c6849b81f6 0x12044f98a030dd5))) (q (q (w 0xce43d987c90c12 0x1bbc2748985087a 0x1bb437884ab044a 0x1bc425589c9071a) (w 0x16d21c6c38d0dda 0x1b6c114822d0f96 0x22414c81e1087e 0xeb426a84d10102)) (q (w 0x188442e88b3075e 0xf1c37884e90a02 0xf54371835f0cde 0x1bbc3748297071a) (w 0xa6c4a5438d844a 0x27a4221453f8546 0x183e1b783fa8b6b 0x26324e4c2eb07f9)))))) (q (q (q (q (q (w 0x13a42208505115a 0x27a631a87ee915b 0x26b44bf49f38cde 0x89437786f11407) (w 0xf0403783fa9427 0x1b8a50bc367142b 0x1ba414b8a171426 0x284e1c686e5130a)) (q (w 0x19bc1fd89e90de1 0xe343728a13070e 0xe364c286e9052e 0x1aa44b380950781) (w 0x259c1b586e50842 0x143c4ad863a92cf 0x2c4376889b0956 0x222c37883fb0bd2))) (q (q (w 0x1bc4274836f12c2 0x17a63778967142e 0x17a41ea83871369 0x1ba414b8225071a) (w 0x101c41c438d930a 0x12d4259883c8bd3 0x256e22787ca9073 0x21524b3c25910a9)) (q (w 0xd7c371498584ca 0xb4c04f83fc936b 0x281e1758a0693d3 0x132a509c2590f15) (w 0x286613b8a178a5a 0x189a50bca1704e9 0x1ddc13b462780f2 0x21e250dc11701f6)))) (q (q (q (w 0x1a40674a1d813e 0x2c154406981a6 0x34e0988476819f 0x21ea154c35707d5) (w 0x219c2864a1f82d6 0x288e24584fe9443 0xef2512c4ab0a19 0x134a513c3c300e6)) (q (w 0x98c0904a29887e 0xc8c067831e9457 0x28b6224891e819f 0x9ca517c4490941) (w 0x168c5154a3184a2 0xbec17c831e9457 0x28a60f08a289467 0x22cc51ac36109a1))) (q (q (w 0xc7c00d82e2946f 0xa641e142e3864a 0xbfc17c84929473 0x28f615783bc9477) (w 0x1ba4516828d0afd 0x28962748a248aff 0x7cc0cd828b0975 0x7ce2248a2f094e)) (q (w 0x28fe23e82c708ed 0x1622520c21709f1 0x290e2248a2f0606 0x93a522c1e10439) (w 0x1dc1fe4a478402 0x292e17485c71493 0x1d41144a4d8826 0x1bbc50186e2949f))))) (q (q (q (q (w 0x27c42d4a038de2 0x1baa42dc3fb09be 0x2946150847f08ea 0x28cc262829912ea) (w 0x1b9c283840d0676 0x89415c828d0dbe 0x75c407497587b6 0x295625f84fe94a7)) (q (w 0x203a52bc50f04e2 0x102c2d2852703aa 0x13c441c851312ea 0x9645298a5709e6) (w 0x1e6c43385bb1152 0x26a43d489bb0b2e 0x1b7c37385151086 0x89415c86e30d86))) (q (q (w 0x10fc14c8a5092eb 0xcec51d8a33098a 0x8fc061827494a3 0x1694293817103aa) (w 0x143c1c28a51081a 0x205412c8a530c66 0x219c2dd88a90956 0x26ec2cb85310bfe)) (q (w 0x1bb428a89a90f52 0x1b0c36f86e712ea 0xf6c11282b90dc6 0x30e36e86f11406) (w 0x25d637582a11365 0xaa24d9c357123d 0x7cc2bf82a985a6 0x6340aa85268aff)))) (q (q (q (w 0x12a425d8815098e 0x111c23785ef0b12 0x25d41508481087e 0x1b9c247857f0dd6) (w 0x1b8c37883150d86 0x89414584cd0dba 0x245406186e51406 0x26a443388851086)) (q (w 0xfba528c9bb1152 0x18cc16c84ab0fba 0x1b743788a510dda 0x17fc44280c30dca) (w 0xbb40f946339352 0xc54247844712ea 0x17b414584cd0dc6 0x1b7c37384030b46))) (q (q (w 0x1b943788633080a 0x280c11282b90186 0x125c0b8812083e7 0x1bb416c84ab102a) (w 0x1b743618a5303e6 0x219c2ff85150b2e 0x1b9c20185a31352 0x1bc431984050dbe)) (q (w 0x89415c80c30dca 0x10fc4d940c39406 0x18ce046894a83e7 0x18ba3eec2a10759) (w 0xf1c4bf462f80f2 0x1a3444d89309367 0x1112528c66f1263 0xb6428f89a50ae2))))))))) (q (q (q (q (q (q (q (q (w 0x15fc28986ed04c6 0x13cc27886eb1072 0x140c3ef84810916 0x1b0c36f86e7078e) (w 0x2214421879b0de2 0xae426689a910ce 0x12ac37649a5844a 0x1e8c4f7847494b3)) (q (w 0xff424082d30dd6 0xb3c33787ef0a06 0x1fbe11283c7058a 0x1bac26487a314b1) (w 0xb3416187830eee 0x27be112833906a6 0x168c13881d50241 0x100c285848b09e6))) (q (q (w 0x269428187df080a 0x10f41e387ef0dca 0x1bc436186df0dce 0x210c3cd85150b2e) (w 0x9c2285c2250572 0x13c441c87ef83ae 0x2696289851109e6 0xb6430f81f31319)) (q (w 0x12ea0f9c9a90bfe 0x129c2c48a598306 0x15fc4ba82ed087e 0x105437281f30dda) (w 0x1ba420089a51136 0xc5436186df0dce 0x14542cb86e30de2 0x30c4d48867110a)))) (q (q (q (w 0x89415c828d0516 0x286c52840c39406 0x27bc061850b12eb 0x14542cb86f11406) (w 0x190a061c9bb1152 0x10f2285c4e906be 0x2942321c2cf059a 0x29642504a03882a)) (q (w 0x12cc2624a1b894e 0x27cc1fe4a598676 0x10fc26849f385d2 0xef4375835708ea) (w 0xce41a982c30f06 0xe344948643087a 0x1864454897513e6 0x145442189bb0b2e))) (q (q (w 0x1bbc27480c30dd2 0xb4c06746438de2 0x48405b85a107fa 0x122c24483390dba) (w 0x226c13182610902 0x143c3e4843d04b2 0x16ec4d984ab12ea 0x26a43d4859710ce)) (q (w 0x1b9c32186ed0a2a 0x13a406183990d86 0x29422d0c6f10dde 0x226c288863b0b2e) (w 0x13a42d08401082a 0x17922d0c6f10dde 0xcc1ae83e907c2 0xc9418f848909a2))))) (q (q (q (q (w 0x128414c84cb087e 0xc0451386510eee 0x1b0c37383510616 0xce19c86e50dde) (w 0x1bb22f2c2c3144d 0x179c01986eb0be2 0x10f419c85e5071a 0x22142dd88a912ea)) (q (w 0x26ec4d985970c32 0x145442189a90f52 0x1bc437784e90186 0x289a019c5a10dca) (w 0x11342c445e7855e 0x12a420c838d0bce 0x144428686ed1136 0x26a44d98867144a))) (q (q (w 0x13a42d080330802 0x30c37883150dde 0x1ddc2cb89de8067 0x27bc1a986130ca2) (w 0x126c21e45a1844a 0x8941eb86f10b42 0x280a24dc0c30066 0x10fc4f685fb0b2e)) (q (w 0x1dd448f8299055e 0xf5c14686e906e6 0x142424145a1844a 0x120452c850309fe) (w 0x1bb44d2857f0dd6 0x1e6c44288671152 0x26ec3d981f30b2e 0x1ba428a88431352)))) (q (q (q (w 0xae436186df0dce 0x1684372828d0802 0x30c019849b044a 0x7f411340338de2) (w 0x129c187893a8187 0x15640bd41f38942 0xc243be44838a8a 0x29241fc449b871e)) (q (w 0x168612c82728aff 0x9d22f8c0b507f5 0x1d4125464384b2 0x155c0bc46eb848e) (w 0x1864268477d8a3e 0xdc2ca47839086 0x24ee0fd822c9137 0xa441c64975812e))) (q (q (w 0xd744a549b3851a 0x191c1af87dc86bb 0x1f761bc84e48c8f 0xa5a4efc59b0889) (w 0x7f412449ed8612 0x27ce3de846a93df 0x13722cdc59b088d 0x147a501c4db00f2)) (q (w 0x17aa524c4470ae2 0x44407a45eb85a6 0x17ac1f54a518092 0x296e42e8833075a) (w 0x11d252ec1f30afd 0xb144eb4a5f8562 0xe1c3e34a618662 0x2996172857e94c7)))))) (q (q (q (q (q (w 0x229a533c2e7052d 0x66c0c34a69812a 0x21ac2d782e08337 0xbac52e42e1803e) (w 0x29761558a268b5f 0xcc2531c38f14c5 0x13a42884a6b855a 0x1ecc31088e894db)) (q (w 0x152e2a585a894df 0x16a60ea81d70a4d 0x121e243813708d9 0x296a538c08f01d1) (w 0x11fc23d4a5b86be 0x2826504898c94e7 0x29d61bb80970781 0x29de1bc80bf07fd))) (q (q (w 0xcc253cc3b70661 0xddc1e04a7b85ce 0x29fe178884094fb 0xcda540c08f0f19) (w 0x139c26f4a8385a6 0x24be181892e950b 0x1372543c56d03d5 0x7a442b4a8983c2)) (q (w 0x2a361bc85f09517 0xf0c547c0730f85 0xb3c3e54a918562 0x1dc03789949527) (w 0x2a4e5498474952b 0xeba185c30b052d 0x26d41f84a9786be 0xccc19a82d30562)))) (q (q (q (w 0xf8c1d686e2936b 0xcd44da82990562 0xeb21f1c5db138a 0x289437649b586be) (w 0xe3452d82e70c62 0xccc15882c50dc6 0x1ba44d9884d100e 0x1ac06646ed878e)) (q (w 0x96436e80b30492 0x1ecc2c6827304a2 0x1ea254cc1170de2 0x1bbc27489c707c6) (w 0x213440382c5044a 0x1ba401986e11366 0x13a442a43e3878e 0x13a437689c69537))) (q (q (w 0xf8c16282250dde 0xf1c01986e1100e 0x1aa4082866e87c7 0x213421e83e30092) (w 0x1b8408b86e91366 0x25fc37743e38066 0x2a641f186e5151a 0x26cc426843d078e)) (q (w 0x1bc437480330dc2 0x142c36e43e3822e 0x163431889a504b2 0x1b0c36f86e714b6) (w 0xcc37089b3109a 0x297437189ad0dd2 0x1b9415c80330dc2 0x142e155879e8067))))) (q (q (q (q (w 0x2cc370c2010491 0x94412c86dd0ddb 0x1e7e31889a48dbb 0x1bbc36e87b30b1a) (w 0x1b0c36f86e70066 0xe3415c842d0802 0x1bc41f184150832 0x19bc08787b08067)) (q (w 0xce01986510eee 0xcc33786351261 0xe3615587748067 0x3da1f1c387130d) (w 0x13c441c46c38092 0x11243e546dd89e6 0x13e409484ba8dcf 0x26b612586f29263))) (q (q (w 0x129438149b384a2 0x26ca4e3c4a90956 0x6ca4d9c2750c86 0x15a44d98a5b82d6) (w 0xc5402949b38b2e 0x19c254cc057034e 0x16343214a9d821e 0x214c3d986f3021a)) (q (w 0x2b405d80b90d1e 0x2a861bc83fe953f 0xff41ff843311c1 0x120423a87009547) (w 0x124c263843f08fe 0xbac19787030956 0x14544298aa305a6 0x2a744d986050c26)))) (q (q (q (w 0xe640148707153e 0x214e54c86f7039e 0x14544d9c59704e1 0x1bcc0e882570846) (w 0x2a6605680b90d1e 0x1c124d6c16b1359 0x2a962738a9f89be 0x203c0d982511359)) (q (w 0x14542cb856904e2 0x108c54c81d10e0e 0x214c32980490dee 0x2a743d848538052) (w 0x19c24d6c42303b2 0x26b44134a99879a 0x214c36d80470ca6 0x26b60c2870290a7))) (q (q (w 0xdd4382863d0df5 0xf04329868f06ee 0x3cc48b81150226 0x22f2553c707012a) (w 0x42c2e48aa5954a 0x1bec13284070ce2 0x2ec03a80770d1e 0x1c1c0e88aa7015a)) (q (w 0x93a554c8530df2 0x2a9c37c4aab830a 0x11c32981d910a6 0xc92553caa90db6) (w 0x190c14c858d1106 0x253437983c5021a 0x2ec05c80770d1e 0x76419f8aa7015a))))))) (q (q (q (q (q (q (w 0x13432980950e0e 0x2aa436d8827008e 0x209e01488530df2 0x1c1a429c449094d) (w 0x101c383488384ca 0x2aa612f8512954f 0x194c413806f1011 0x12ac4d689c6955b)) (q (w 0x122c41c49ad8db6 0x23a438049c78912 0x1dc31e8aa4955f 0x1a3c553826500ea) (w 0x2ab40ec8707015a 0x2ab454e80bb0df6 0x139c2748a9e953b 0xf3403980710a02))) (q (q (w 0x16443cd80f90df2 0x194c0ec867104f2 0x1c1c13280fb022a 0x2a7407a81130d1e) (w 0x2a7407c8095104e 0x14b44894279904e 0x209e05385228a5b 0x2a7620c8417052d)) (q (w 0x93a54fc2e70f21 0x4ba552c24b041e 0x13a42684aa78dfe 0xe441c384da955b) (w 0x2ace04286709563 0x2ac255ac1850495 0xa45414ab78892 0x23e40a881c49507)))) (q (q (q (w 0x24761c7891c9573 0x237e0e188df0389 0x3d255dc14708ed 0x2afe0578abd8226) (w 0xbb2560c04d0669 0x2b0e25384a3060a 0x17c0308163131d 0x18602581c280bf)) (q (w 0x11ba0b1c48113e9 0x11244fe47b98f72 0x51c0de498f945e 0x3340d0802493eb) (w 0xab414b40258196 0xa5c1c783fa93fb 0x2b1e09284f8958b 0x134a564c91508d9))) (q (q (w 0x231c2624acb83d2 0xea61d484d0918f 0x137a566c2d30661 0x249c5624acf80e2) (w 0xf141e082c5158b 0x83e107826c95a3 0x922569c25710ad 0x2b5e07c8ad580e2)) (q (w 0x27b256cc85904ed 0xb0c1ff83fd0712 0x62e091818a93db 0x54646f8ab902a2) (w 0x2514425c84b0669 0x1f463e88334928b 0x21fa42cc85904e5 0xdd4486487f812a))))) (q (q (q (q (w 0x2b761b984e495b7 0x190e0ec852d0c85 0x3e256fc14b0455 0x1c32570c04d0126) (w 0x2b8e12882590492 0x532572c39109f1 0x2b9e23a847d02be 0x2ba612b810d04e9)) (q (w 0x3ca575c10f0f41 0x66c2504aed812a 0xb3c23d419b894e 0x2bc604a867895df) (w 0x27b619b89ed0665 0x2b9a579c2af052d 0x7440d84af58562 0x2be622084d095ef))) (q (q (w 0x152e13d854b0549 0x206257dc8dd09a9 0x15a40d8481983a6 0x2bfe0f4821a95fb) (w 0x116c22e8a5f0eb5 0x24643e889949603 0xedc3e947d18562 0x157c0d84b03870e)) (q (w 0x2c1620089088abf 0x28e2583c1a30975 0x13a427f4a39878e 0xf041578ac49613) (w 0x94430a4ac5878a 0xe3c1e04b0b82d6 0x2c2c124438f86d6 0x1c41134b0b849e)))) (q (q (q (w 0x143a587c22b161b 0x1cc26f4b1191a2 0x78c12d823a9627 0x2c560448ad884b7) (w 0x45432e8969039e 0x2c5e20e883101f6 0x107433d810f1629 0x1b0c3f88830962b)) (q (w 0x20c458a865d0092 0x74458b841d12aa 0x2c5603780f68fe3 0x2554418832d0fe5) (w 0x2c661e6867a962f 0x132c306879b0a06 0xce458b847b08fe 0x10741a7865d03a6))) (q (q (w 0x4c409d896512aa 0x43c3f64b178fe2 0xab45774b1b92d2 0x2c6e2cb8b1a95df) (w 0x10fc3a9816f0929 0x271c3aa84770892 0x13a427984f108fe 0x181431585010a06)) (q (w 0x1d341e387571636 0x4cc09c87210d9e 0x1fcc024865d0262 0x25543f8813b12ca) (w 0x1b7258ec41d1062 0x140c26384ff0796 0x9841e489c6963f 0x122436e85110a02)))))) (q (q (q (q (q (w 0x13c41a08a2a9643 0x1434264851309e6 0x73c58f84891642 0x1004309862b0c76) (w 0x2c7421e87571636 0x2c5c3f980490cba 0x1b3c3a689551062 0x1fc4099841d0e42)) (q (w 0x12c42cf82de9457 0x125424c85c3005a 0xec40b783650c2a 0x112414c843f0ea6) (w 0x11fc3aa847b08ee 0x140c54d84f309e2 0x1c843a683cd0a02 0x1634455885d083a))) (q (q (w 0x73c13b85910f36 0x1d5c044884704ca 0x45434c865d12d2 0x259451580fb0226) (w 0x4c409d81390266 0x5be20e88310fe2 0x1a6412b81cf10f9 0x12407d81130cba)) (q (w 0x258c07c80f30052 0x24c11481fb00ea 0x2c3c098883112aa 0x5be20e816f0df6) (w 0x1d5a16fc0931061 0x8c21d8c75509d2 0x1a641168131021a 0x12403a865d015a)))) (q (q (q (w 0xb7c07b80f30052 0x8c620e89551062 0x8c6118822f02dd 0x7fc3aa84e91075) (w 0x12c611782df045a 0x2e428f816d12c5 0xc410180f90a2e 0x6c41198029005a)) (q (w 0x122c098815b036a 0xb7c28185010962 0x1e9c3cd822f079a 0x73c13b858d0b22) (w 0x3ec08a865d12d2 0x1d34418816f0462 0xb620e87210d9e 0xada018c4ab0a1d))) (q (q (w 0x21143f9416f858a 0x10744238831005a 0x21545428754845f 0x1d5c13283cd1536) (w 0x1c40398231883a 0x25a4089869901f6 0xb7e20e8831045e 0x3e403a80770461)) (q (w 0x44c34c80fb05be 0xb4422822f12d2 0xb6423841d1062 0x129a0b1c3cd02c5) (w 0x1fa2117c4a3060a 0x2244019423183a2 0xc16150832485bf 0x1eba258c33f0995))))) (q (q (q (q (w 0x23c1d7459f8086 0x1fc6174891a8fd3 0x92a41dc0af01e5 0x211611784a3160e) (w 0x156a423c8ff0a29 0x4ba0bcc1790a46 0x20bc484455b8d72 0x20be132810d080e)) (q (w 0x1fda43ecb1109fd 0x53a47fc4dd12de 0xaca0a7c0f7009a 0x112423e491b947e) (w 0x2596224847692c7 0x137a515c213048d 0x56c0de4a8580ee 0xa6423e4b0782c2))) (q (q (w 0x2c5e03a822c9623 0x2c6e0bf88f70495 0x14a515c20d1455 0x17bc2224b1d8296) (w 0xc7a590c527163f 0x2b45764b2385b2 0x2c9e1bb890c964b 0xa5a576c0b915d9)) (q (w 0x2f41254b2986d6 0x2cb645984d49657 0x1dba597c9030e75 0x13a43324b3189d2) (w 0x13a43aa4b338cce 0x2cde2208700966b 0x2ce616d82d512f9 0x129a561c1851585)))) (q (q (q (w 0x139c4fd4b3b830a 0xa3c22e89e093f7 0x238445b4b3d88b6 0xa2c146841a967f) (w 0x2a1654286e09683 0xa5a5a1c4ab0d79 0x131a5a2c35106a6 0x2d260e88b478902)) (q (w 0x20f25a5c3c510a1 0x17fc24a4b4d85f6 0xb6435a4b4f9352 0x2d4e16c83ee96a3) (w 0x11aa5aac0b707f5 0x12ac4df43a98752 0x2d5e0ba8494937f 0x2d6616782c50f45))) (q (q (w 0xfb41e483cb05c1 0x217441983ad07d6 0x1a24203850d0c62 0x1dc35a883101a2) (w 0x1acc35b86af06f2 0x139c27c821706ae 0x1b0448f806d1406 0x28bc254830f0622)) (q (w 0x1ae414882f505ce 0xb8618a8449091e 0x1a2217ac1310435 0xb5c0d281a301a2) (w 0x34636084a90976 0x6040d2c48d1285 0x5940e142d78246 0x156c0c3814708ee)))))))) (q (q (q (q (q (q (q (w 0x1ab4068887b05ae 0xcbc10081ff00ea 0x1ad4418898f05a6 0x136c3e384f7072a) (w 0xa5c406896f06e2 0x1ae415882ad05c2 0x1f22068c2990892 0x139c06886b1083e)) (q (w 0x1ad2170c44909b6 0x11fc15982e1158a 0x61c0a38477147e 0x34422486b90ab6) (w 0x250c16382d685c3 0x1c417081230302 0x1e40fc81ff00ea 0x1622163c2010892))) (q (q (w 0xddc159828b06f2 0x112424e82c709ca 0xde417642c781a2 0x34435c828d123e) (w 0xb8622482c7045e 0x1d40388ac50565 0xa5c4b780d106da 0x1ae4163822f05c2)) (q (w 0xb1c11782ed0892 0x263a163c0d10892 0x23fc11442e18522 0xddc170891e86e3) (w 0xacc16384490d72 0xf3440842c781a2 0x1aaa1cac66b05c3 0x19ac1e688110452)))) (q (q (q (w 0x1fdc1ab807900e6 0x214450184e7123e 0xb1c14682af0d66 0x34606884490d72) (w 0xe52163c56b0a3d 0xde41bb86b31062 0xd5c03982290d56 0x13dc1088215123e)) (q (w 0x112435c8a0309ce 0x8441c584f88423 0xe2e224807909ba 0x13921cac1ff15cd) (w 0x156c0c083950716 0x112423e815f0422 0x13d2108c0d10f46 0xa34373438b8c3a))) (q (q (w 0x34435c8079123e 0x25bc49840d18892 0x128c11780d109ba 0xcca068c4490422) (w 0x12c199421185d6 0xf343394395869e 0x2176166848c9023 0x2b160498b1713d5)) (q (w 0xf0258bc2d90ee1 0x20a42874b5b80ee 0x82e0f3820a9053 0x19aa5aec0d10d7d) (w 0x57c0e14b5f8112 0x2e44054b6182ca 0xa2c178877e96c7 0x112c0a3812e96cb))))) (q (q (q (q (w 0x10c37b4b6788b6 0x2ace55986f896d3 0xb248ec3d71239 0x2ec551402d8732) (w 0x279e21089e69547 0x2a5a3f4c4250fd1 0x109c2fb4a97883a 0x279620f89e48bef)) (q (w 0x1ffa2f2c2cb0bc9 0x109453847ff8842 0x1b0e08886c294e3 0x191a48fc8a5123d) (w 0x46c0bc4647883e 0x2b4e0858ad282f3 0x233259fc0bb167d 0x115c41c48cd8516))) (q (q (w 0x271e22a89c69073 0x181a36ec4570db9 0x10744da4607884e 0x2a161008a84936b) (w 0x251230fc41f0c3d 0x7644174945809a 0x147429a8044905f 0x14d61fb82f0808b)) (q (w 0x2dae4b784f909b9 0x2db637980830ce5 0x1c6a5b7c2eb0729 0x11042364b71917e) (w 0x2dd617589ec96e7 0x2dde25784ad1079 0x11ba0a0c0110281 0x4c40e14b798542)))) (q (q (q (w 0x17bc2234b7b8052 0x2dfe22f858896fb 0x2e0639e82a10ed9 0x8b25c1c0ad13d5) (w 0xada5c2c09303fe 0x25164a28b6596ca 0x2e1e23b8a3f0919 0x27aa5c4c4810ed9)) (q (w 0x11ea5c5c093149e 0x11c4044b8d8532 0x128c11784ba9013 0x2e46240876a971f) (w 0x11f25c9c4810ed1 0x24c527491b9236 0x1d2a527c09310ee 0x12625cac74909d2))) (q (q (w 0x139c2704b9785b2 0x2e660c286ea89c3 0x134247fc1fd11fd 0xf343354b9b86be) (w 0x2e7e20c8928973b 0x1d9a5d0c3cf0a95 0x2e963b18ba389d2 0x116c0974ba7825e)) (q (w 0x7c60f8812e9753 0x2eae332833f0e75 0x13fa54cca990df1 0xdcc26d4bad8902) (w 0x2ec605b83fc975f 0x16925d9c06f049d 0x5fc0de4bb58b52 0xf141628920976f)))))) (q (q (q (q (q (w 0x2dc34449218782 0x52c037822c9773 0x2e3c0cf84a29777 0x2ef60e9864e833f) (w 0x89a5dfc0970451 0x5240f842278296 0x29b25e0c2290456 0x27ec2884bc38c82)) (q (w 0x176c31889fb87da 0x1ac25e2c7a90f66 0x34435e4bc78542 0xf2c27e40d18d7e) (w 0x13125e4c839138e 0x1e1445489db0636 0x120428786310c72 0x7a410e4bcb89d2))) (q (q (w 0x20a641484d2979b 0x28ae5158b071751 0x20a612c81e91051 0x11dc0b38b0d1781) (w 0x16ec1934b078292 0x9942894bc18f52 0x1243254bcf8956 0x99413a87f3021a)) (q (w 0x165c0e88bd18866 0x2f4e2008bcf0c76 0xcc449483f30f85 0x19ec1588413107e) (w 0x19fc21284210cf2 0x246441f896897ab 0x5ac24b82d3124a 0x1345e881c70382)))) (q (q (q (w 0x18c433785971156 0x19fc5e78bd30c76 0x12ac5ea866b0802 0x25a44268a7e9233) (w 0x19a420a8419082e 0x246633f86831232 0x126c1c487c312d1 0x126e33f884d107e)) (q (w 0xc0c5e8c9291521 0x2f4e24d867f1082 0x1a1c15689731231 0x25a42088413052e) (w 0x126e33f849b17a6 0x19cc0b582511655 0x219c40281b30a26 0x131c309860b0ad2))) (q (q (w 0x192c24084ab03a6 0xa402680490cde 0x109433586870d02 0xbac49e86830cf2) (w 0x19ac24d840107ee 0x19ac5518679084a 0xcc224dc679084a 0x24a448cc3bd07e6)) (q (w 0x104c20882970556 0x248224dc67f0936 0x19fc181892f15e2 0x19a40e7863c97a7) (w 0xddc14b86850832 0x192c57883c1071e 0xccc33782ab0092 0xb433f89250662))))) (q (q (q (q (w 0x25a433d84210cd6 0x243a1c7c49b085a 0xb41c78bd315e2 0x19ec210866b12d2) (w 0x285a1c7c6870936 0x126e086826503b2 0x24d21c7c42f071d 0xfd4213866b0776)) (q (w 0x19dc2118679129e 0x2bc41e143bb871e 0x253c20989290776 0x109c33586790cfe) (w 0xeee1c786770846 0x24a41dd8af10781 0x109c20986790cd6 0xe3c33b894f0846))) (q (q (w 0x1d7c097438f8cfe 0x18f639a812e8777 0x24d639b813b0ded 0x1d4247ec17511f9) (w 0x5ac0de49698882 0x23c0418678942f 0x239609d88e495e3 0x2f4e20f84210d61)) (q (w 0x19cc35680850e19 0x2ace5788ab297ab 0x4ba5ebc5ff092d 0xb4c24b4bd98eb6) (w 0x2bf657e851497b7 0x1dd2568c37315a1 0x26025eec2c30596 0x23c10f4981884e)))) (q (q (q (w 0x11b4273895097bf 0x20ac48a84ff0436 0x60c3f549518f36 0x2f8e1c887f697c3) (w 0x9d25f2c16b0361 0x12d42874be783a2 0x13742f784e70a4e 0x5ea5f4c43f088e)) (q (w 0x2fae11d823d003a 0x2fb60ff8b130451 0x1da2589c0711625 0xc9419182a105b2) (w 0x2fc6407877097df 0x1aea416c82d101d 0x137a5f9c681020a 0x1e44e04bf583fa))) (q (q (w 0x24ae094892a97ef 0x2e1a5fcc33f0c91 0x61c0d881230262 0x13cc5244bfb82d6) (w 0x98442f4a4989d2 0xafc259859a90bf 0x132c26384e909e2 0x164c3cd88a909fe)) (q (w 0x23322cdc2710b22 0x41c503865b06a2 0x2336359883110a2 0x2ff63a0871f0b35) (w 0x1e76281879d04e1 0x141426384b51491 0x16442c9879b1152 0x2ff43ce4bff8902))))))) (q (q (q (q (q (q (w 0x2e643864bfd8902 0x2ff4600c25104b2 0x2ffa5fec74b0e8e 0x5ac0d881350b36) (w 0x2d24254874b0946 0x16342c987a71152 0x10fc36687410e3e 0x2ff437184810e8e)) (q (w 0x142427f4bff84e2 0x300e3cd88a91692 0x301624085910b26 0x12044dd8c031085) (w 0x301e56a80f29807 0x300c4668c09815e 0x944231827701f6 0x99434b82590e1a))) (q (q (w 0x2ffc3a58c03980a 0x2ff43718747087e 0x166e2cd879c97fb 0x1fca3cec81b09fd) (w 0x233407d881b808e 0x18842cb87b304e6 0x1d0452484ff0c56 0x1d2c3a3843f0d9a)) (q (w 0x20c42d78850919b 0x764466865a97ff 0x7540eb81d10dc6 0x23365fe84630902) (w 0x1d1c4668c010e95 0x23365fe81d10dc6 0x128c5c781a30dd5 0x266c5ca4bfd830a)))) (q (q (q (w 0x30243594c0589ce 0x1be40f0821d01be 0x301407d869709ba 0x944132870d09ce) (w 0x9c440784ff04ee 0x272c3d9879b0e96 0x184c304860d0b2e 0x10f2605c4c71813)) (q (w 0x280a606c401078e 0x96443e8c0f89ce 0x304625584810e1a 0x139c609c20109b9) (w 0xafc2d14c1590fa 0x13c424b850305ee 0x210c3e486030f36 0x1cba60bc4ab1376))) (q (q (w 0x125c1698319072a 0x139c27f86211156 0x4840b58c171826 0x305412882610dd6) (w 0x1b343a0871f1822 0x1aca608c4ab0902 0x5ac06d81c1008e 0x964139823b047a)) (q (w 0x304c100870c9827 0x13fc27384dd03c2 0x18342cb85310f36 0x30444df84c50c26) (w 0x30463a584ab0902 0xb4c0e0816b092d 0x30561ca804b1156 0x26fc26288510c12))))) (q (q (q (q (w 0x304432d4c178956 0x71c0ec81d503ae 0x1d2c25584811816 0x7446048b489823) (w 0x1d2421f8c110dc6 0x1d2c25584810882 0x5ac5ed48cd919a 0x2f6e02581c10666)) (q (w 0x2e3a604c01902f9 0x2fac11d818d02d6 0x52c049822c97d7 0x7a45ff86f91833) (w 0x7844668745087e 0x80c5118be89837 0x1d2426e8b6b09ce 0x2fac0f087b31836))) (q (q (w 0x16442c088670f36 0x69c407858d0b1e 0x1d1c21f86cd0e82 0x233422185ef0aba) (w 0x128a5f4c70d04b2 0xbec2d14bfb97f6 0x131c26484f10912 0x2fec254850f0a26)) (q (w 0x164c3d388671152 0x203c5fdc58d0b1e 0x1c3412c8be90dc6 0x1d1421f87410e3e) (w 0x233422185ed0e8e 0x11dc23f84fe97d3 0x128c0b581b10262 0x1e9c4668745087e)))) (q (q (q (w 0x306e2c8879b0b1a 0x12a40e6885f0a1d 0x17bc36687411836 0x2ff437188cd0886) (w 0x219c21f874717d2 0x306e2c988a90b1e 0x11dc131847f0b35 0x86c09981311492)) (q (w 0x301426e86f903c2 0x1d0438f84e7172a 0x1b8c46687450d9a 0x10fc3a38be917fa) (w 0x16342ba8c1b0b37 0x6c460481b49837 0x20ac2cd84fe9813 0x4c460485630f36))) (q (q (w 0x149c0a9848b170e 0x306c138826104c6 0x2fa411a8bfd0dc6 0x1d1421f86cd0e82) (w 0x110c2f7855d0e8e 0x1cc3f3459b919a 0x86a3f3c8ff12f2 0x1be40f08be98266)) (q (w 0x295440a4c0989ba 0x7540eb85a91492 0x110c2f786cd0e82 0x163c433859b119a) (w 0x1b8a60dc5910f36 0x166c60ecbfd03a2 0x306c386843f0e8e 0x78440086f89837)))))) (q (q (q (q (w 0x51c5f5825b08ee 0x60431588690a62 0x12fc25184ff02d6 0x1d1c3a2843f0952) (w 0x233422185ef0aba 0x1be2400c2030dc6 0x14c42f08beb03c6 0x205443e863b08fe)) (q (w 0x7542d48a491002 0x10fc366874114a6 0x9642ae87470e8a 0x110c2f7859b1836) (w 0x166c0e886e3119a 0x200460e870c9003 0x166e2cd8747087e 0xbec1c284e913bd))) (q (q (w 0x242428784c70582 0x2c7a400c4ab1226 0x205428785a909d2 0x1c7c12c84ab1002) (w 0x219c46686cd0e82 0x166c2c988a90b1e 0x1d0438f880093bf 0x22a42c78867119a)) (q (w 0x2c82400c59b0b26 0x143c524c4e909e6 0x2c7e25581d503ae 0x233436687411002) (w 0x20062cd858f10ce 0xdfc41b887909a9 0x13a417d85a50806 0x149c2f78445144a)))) (q (q (q (w 0x244c26384890916 0x12242d244d58956 0x140427f82f90702 0x5ac51284e9092e) (w 0x16a42f786eb088a 0x98c34b84ab09aa 0x2004128826104ca 0x1e6c45489df0e1a)) (q (w 0x164c45588b310ce 0x1c7c2c6858f0b22 0x166c46686cd0e82 0x6f24efc80f1003) (w 0x17ba0c5cb870316 0x86c22281e30b52 0x4c40a586f915fe 0x2c7c31d89cb0316))) (q (q (w 0x277c0e381d10dc6 0x1d1421f86cd0e82 0x9642cd848f119a 0x2004138418b8e1a) (w 0x2e1c0918b0693bf 0x20243594b218296 0x4c410f808101be 0x9cc43e847f08ee)) (q (w 0x272c3d98b210df2 0x196c524863b0c62 0x75c0ea8b1f0dc6 0x12ac4ef81d103b2) (w 0x10fc36687430e82 0x20040c588cd0e8a 0x9df8b36 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741068806),(10,62871522110316105037914252),(18,66498447071048940483936400),(22,14630510679),(24,1711436585663029308),(25,11677712430),(26,11142049619144025038865),(34,193138595101796550231355113478),(47,7674741838959682371724),(48,932341891634348177),(52,990895282853224588),(97,1094477526137757862),(103,6775131975356348764950071230414920),(104,1040418382992457758),(105,127558852821031),(127,702640708921843736),(144,14905419600110310195234),(160,10847005300604660940839),(161,10847144907794660253702),(167,69520872336584250657857686),(168,8634112156677162000526),(171,15532626910815719833608),(177,463918593596456985),(183,126458401571015),(187,206715904262229),(188,19949416053143706691256326),(189,10994736874783114616842),(190,10994736881380184383498),(197,963872583228088406),(205,1058470170803519662),(207,129207784317098),(210,8523413685532976595112),(230,202317387653161),(245,1378133375436881971),(246,34458075451054643992690728),(247,1378164162030895155),(248,8412557571359201657000),(249,129207784677578),(261,130870500135855655234215956),(263,103915862720668),(264,1058466322915647630),(274,133604085973038),(275,1040432681274720431),(279,129207784546474),(280,486445937515118606),(288,423370803921633306),(301,11585118260682304167978),(316,12215115830),(324,14794739153262386675778),(338,12027664488512367419398),(339,12027736546106405347334),(340,12766097270135124099163),(355,11326751249810657181730),(363,71032915316044996990574763),(367,113261375897646),(368,4280068011299847987225),(369,6775141880085588885621298107613254),(378,170435509936178),(386,100949106390486919353589774),(389,1067478470241165512),(395,1878069771875614780),(422,1026937277300465809),(430,2332724719933924086383570313297926),(432,1522266157846528083),(433,1522279351986061395),(434,1522279352254496851),(440,1094498966547349654),(453,15053101674829869383732),(454,8966104026902922125513),(455,14831837208),(458,113813010899089),(465,4612203984617176752178),(468,35063091988392191936053318),(472,133055537651802),(477,1053941280395296874),(479,972895731106103367),(497,70730278001255868624650444),(518,247616118703174372530829410332),(532,14351994780794426605598),(545,194620672491619),(546,194621209362531),(547,194621209395299),(549,15705358563),(550,16242229475),(551,16242262243),(577,2150183021712667094620374800023562),(579,1612345298024587305),(582,15638003880),(589,563007133394903057),(600,1657381842778980369),(603,19441987909594579362542394847122489378),(604,15906717868),(605,15906472108),(618,156341515422625450119025514136398894906894148452508728549783732258),(624,1094498968359288949),(629,102816283836477),(634,13724936101522781667380),(636,16443408564),(642,206715971493976),(645,1094493471136932041),(650,3539038),(651,1751936541212622854),(652,1860046026913366058),(653,1769950939722104838),(654,1787965338231586822),(655,14315123789751604543522),(656,282280554242613596177798856738),(657,1823994135250550790),(658,1842008533760032774),(659,15089887040847405711394),(660,86869271273502),(661,231459210584102),(662,1445724207043969072),(663,3514655),(664,3547451),(665,990912328639324365),(666,1053963822531436699),(668,3383583),(670,2744607),(671,247615514129584102423453556770),(672,3547423),(673,14499591230488700059682),(674,14647165183078376472610),(675,14794739135668052885538),(676,15385107008019447037972),(677,247614002861602096447494873094),(678,133606032556210),(679,3186983),(682,14462675245236683915294),(683,3186987),(685,810742502202261534),(686,3350827),(687,1445681871819456550),(690,2482270),(692,3547439),(693,3186995),(695,1382641371768242182),(696,3187043),(697,3187015),(698,3383607),(699,2974007),(700,3187027),(702,2810167),(703,14765744330),(704,3383611),(705,423371354281492506),(707,32644945174212514352021530),(708,8707921672962785788108),(709,16443482301),(714,3468204076233776087054),(715,3547457),(716,3219795),(717,963839046848372822),(718,14647165200672710262850),(719,3468343696068628963350),(720,175930249535520),(721,14942313105852063088706),(722,15052993570294320398402),(723,3318091),(724,1842027226665984034),(725,10551929453568162258970),(727,129207784661199),(729,396364600662482975),(730,32040297801471359153422342),(731,1058466323251216591),(732,3481935),(733,3514703),(735,247615211861235712817831149634),(736,14942313108601580388418),(739,129207314825421),(740,4612203982415536062493),(741,3449175),(742,238047958810646),(743,23019192408),(746,309517352055422027111600873532),(747,2842911),(749,3514715),(752,1044962122311065775),(753,65289927300507802853957782),(754,14430118089),(755,127008090284233),(756,37783211930970660580843549),(757,114363101438023),(760,120960977617053),(762,133605831172309),(763,10551893412126692425745),(766,1661896989761962044),(767,3416427),(769,3481963),(771,27506272499040244306853919),(775,120960977641626),(776,175925820129309),(778,2213825487468602064910),(779,1666400589322010674),(780,3449203),(783,481935743771099215),(786,3088753),(787,126457998663854),(790,1053945129088696474),(791,128657021952174),(793,16617195862012337906097615701350277143),(794,2629726),(798,927840490828922958),(799,12765845008632473411666),(800,3121246),(801,4612167947571941343249),(802,423388948615282714),(803,4243215057748501389391),(804,563008783602286640),(865,932332544577421457),(878,37783248892002355976142882),(880,133603280773274),(883,8966176092744169619654),(885,12617998506),(886,133603280773277),(954,1094495120471548102),(955,11678122033),(956,196819561537603),(957,196819561537571),(958,2028384577127457100133599765872650),(959,113813011112078),(960,1612398074985767010),(961,522480785271013458),(962,3383655),(963,2629919),(964,1400645325454360590),(965,51681073430560),(966,10551947470165694996502),(967,103366643826839),(968,932357836364963985),(969,522474738292637734),(970,522474738292637766),(971,29058531360),(972,102816283074587),(973,3449209),(974,63778923020336),(975,8357145076112252484184859155595298),(976,21475098641),(977,1094503917638443206),(978,133605092802710),(979,3383599),(980,3506270),(981,2842718),(982,423355959239458838),(983,423355959239426062),(984,6308626464),(985,3383390),(986,6980091992),(987,3088695),(988,1697914241036107814),(989,522474188201197638),(990,3481959),(991,1035928531555958934),(992,63778587394136),(993,1040450275608510671),(994,27649802344),(995,1058466873409683663),(996,7785480286),(997,1040456873416392902),(998,1094495670428688586),(999,1103506710255689798),(1000,8523422700980246069390),(1001,8412692695292820635790),(1002,3023183),(1003,56631157719088),(1004,27649245216),(1005,8966158066798841749654),(1006,133605831172274),(1007,7785398360),(1008,1035945575932575886),(1009,1058448728514674830),(1010,11142297321521979711530),(1011,133605830910135),(1012,12617969311018801094687),(1013,1094478076094898346),(1014,21475221536),(1015,21475328041),(1016,129207314784410),(1017,10738720910),(1018,8670739917045080899614),(1019,16443408569),(1020,108205613165563492789141574),(1021,932341891634348191),(1022,120960977617055),(1023,10551947470165694996494),(1024,1445773136519520342),(1025,1040440377856114857),(1026,11142315338119512449038),(1027,113812742217870),(1028,96217938968721),(1029,968374535870169230),(1030,133605831188693),(1031,175930249535536),(1032,102260554784826),(1033,562982392168792102),(1034,1711436585125765173),(1035,118211527385238),(1036,3800470675931806425105),(1037,96218006151313),(1038,59380607942704),(1039,563008784206331952),(1040,2629947),(1041,247613398288011824690650169360),(1042,932341340871843994),(1043,122407096840658888262115334),(1044,37783212025555599678201911),(1045,3449143),(1046,4612172457768705810480),(1047,563008783400542225),(1048,119861130018911),(1049,3383643),(1050,3416379),(1051,86322065391674),(1052,309517956149306867213540851746),(1053,842261101920100502),(1054,2028448957264014187371642338213922),(1055,1026942225773895887),(1056,1040449725382910154),(1057,3440734),(1058,1058470169796755610),(1059,423371354281492522),(1060,3481903),(1061,8634058125027915120782),(1062,125358554357967),(1063,117658348388447),(1064,117661569892447),(1065,1094503917571096746),(1066,63777580482592),(1067,270246217567698966),(1068,270246216762392598),(1069,777500098112323837167787278395),(1070,15638077608),(1071,15089999657227509891106),(1072,2941022),(1073,423364756406321166),(1074,1040432131183337622),(1075,3416445),(1076,963869287847886934),(1077,14315123807345938333762),(1078,98967590600828),(1079,16309330098),(1080,120411020517526),(1081,1058448728581857446),(1082,1062978718233223343),(1083,932341340804694166),(1084,103366643630131),(1085,1094504467595583658),(1086,563013732344332348),(1087,120410952958111),(1088,120408805474463),(1089,100059652210717),(1090,3416411),(1091,1094503917571162290),(1092,1896072624640409638),(1093,963865988372881454),(1094,7674777888649368551568),(1095,125908443971679),(1096,927837191353917486),(1097,1044962120432017583),(1098,1040432130981970062),(1099,10469482555),(1100,1035930179346415677),(1101,28412671562697808095133713),(1102,128653330300989),(1103,196819494158374),(1104,8633787858466026315806),(1105,8929278060856559296542),(1106,16309330130),(1107,118761685950614),(1108,3481969),(1109,3383659),(1110,4612203991215320531018),(1111,3023211),(1112,24361468008),(1113,3383667),(1114,3039553),(1115,1053962723422486682),(1116,103366643867802),(1117,25568968736),(1118,563013731270230048),(1119,563013731270000669),(1120,8486484158686758821927),(1121,3121515),(1122,37782916841616125345742908),(1123,203966655561808),(1124,4280162592937524740118),(1125,103366643761203),(1126,117654657196118),(1127,102816753819802),(1128,3121529),(1129,563013732344332380),(1130,2213875028714173235226),(1131,270248416590954522),(1132,247613398103517356855681695750),(1133,16616688732438838669006218255830958086),(1134,3416435),(1135,1053944579131490446),(1136,116009215451290),(1137,13208332681418425950255),(1138,3837386676579804241942),(1139,4612203984617176784951),(1140,25233776728),(1141,265739867953274906),(1142,1058448728581857422),(1143,32342234076958386618097693),(1144,13651108582383788974135),(1145,120410953302203),(1146,120960977617083),(1147,103915594293390),(1148,96218677321870),(1149,11585073225236054728730),(1150,32644945066126123295170586),(1151,1094498966815842487),(1152,2028463814962558657141726528421898),(1153,113257550340174),(1154,117658147061855),(1155,1058466323049865370),(1156,1711436585058926652),(1157,8412683686994054316182),(1158,1035946125889749142),(1159,118211393167510),(1160,1094495120404332698),(1161,1657393389530382384),(1162,3449191),(1163,119307683184790),(1164,66801232180508277658476742),(1165,1040455773099507878),(1166,1026942225773961431),(1167,133605831114962),(1168,8412710711340798935190),(1169,8412710711340798976150),(1170,936862535503962271),(1171,120410617782426),(1172,125358889951436),(1173,1515693),(1174,1026938926232289430),(1175,1026942225236975816),(1176,134706080940236),(1177,125359158419656),(1178,8486430115490425069607),(1179,206715971362841),(1180,1693422187086274585),(1181,102816619479190),(1182,121506706440334),(1183,7969961829225159319755),(1184,1914089222441615402),(1185,8560329705972183711912),(1186,579425459663930110099156361358),(1187,1035928531287408799),(1188,125908712800351),(1189,247615514018881117783834509318),(1190,981897980679020598),(1191,119860592631832),(1192,15533252941954410799142),(1193,1094477526070509718),(1194,119861130412127),(1195,125908444364895),(1196,1094477526070542490),(1197,8929278100997123145926),(1198,1053959974374162527),(1199,963883579619401744),(1200,963883581632667694),(1201,1094503917571063974),(1202,1094503917638443174),(1203,563013731001786400),(1204,8486484121854260568154),(1205,87421510361230),(1206,1094495120471548054),(1207,133605831123122),(1208,1094498968963555482),(1209,1058466322915647686),(1210,118210050842790),(1211,10551929440923711389721),(1212,1094498968359362743),(1213,133056142303399),(1214,2028466291749516060052333485178886),(1215,68727195025496),(1216,23879015370781403396653070),(1217,8634058125577939419334),(1218,563013731001565213),(1219,8634067138824709456076),(1220,175930249314333),(1221,986391685037965471),(1222,1630371791766306890),(1223,1094503917571113162),(1224,8117288055794293751948),(1225,86441664356061815668711446),(1226,1040449725517127830),(1227,25234710632),(1228,24696946729),(1229,1099011914909311159),(1230,175930249486368),(1231,134156727762995),(1232,133604756594739),(1233,102815746965565),(1234,7708107968795399030618547114442786),(1235,3468397745861227175958),(1236,3407966),(1237,563013732344250460),(1238,61057653792546199668441134),(1239,4280131071041889566800),(1240,1396163716932059167),(1241,29058629680),(1242,12618090910408166268998),(1243,134156727763099),(1244,8486470664938361307336),(1245,3473502),(1246,2028456387322359838346025126608906),(1247,563008784273490000),(1248,118761685926067),(1249,87421510402081),(1250,3514711),(1251,37782953726089375183700002),(1252,1058466873409659034),(1253,3547447),(1254,51680737902614),(1255,423386197420032025),(1256,1693449124382957614),(1257,8486475169637500305608),(1258,118211594469465),(1259,8486466158589753508040),(1260,259997634494815537700442308642),(1261,196819494387782),(1262,116010826260658),(1263,963839046378504252),(1264,8560329705974331457736),(1265,423371354281426970),(1266,104576695564619044209549341),(1267,12765561280205473407007),(1268,120960976511003),(1269,100616052662426),(1270,8412701699742960402574),(1271,1094478076094898330),(1272,233653469315120),(1273,1914087023150121030),(1274,1040428282691272873),(1275,1526756559844098054),(1276,9003105611335123484846),(1277,63145348115199028344674593087513133082),(1278,8523422699330979070151),(1279,119311441322141),(1280,127000640020519),(1281,16376553698),(1282,133603012305055),(1283,1058470171944542412),(1284,7343049354730749886066463599083596),(1285,28253782120),(1286,2941275),(1287,29058629664),(1288,6308724768),(1289,563001634427633696),(1290,990912329042026706),(1291,96768768655403),(1292,57179973746720),(1293,1058470170937868475),(1294,103366642786331),(1295,1094504467595583531),(1296,1878069771875745884),(1297,25233883177),(1298,1711436585595920476),(1299,14497276102),(1300,1666456668710273139),(1301,8375664084311025746090),(1302,8966176092744169717970),(1303,1094504467595583690),(1304,21476384800),(1305,12322848430735546228806),(1306,916177787583101432530488442964),(1307,1022640630961644136171813126228),(1308,118207567044679),(1309,1630361895557636173),(1310,1040450275608510665),(1311,127008761258150),(1312,16443408573),(1313,73450951463264434129682638),(1314,170436315242518),(1315,133603213525146),(1316,309520374665155002056405483554),(1317,129207382008013),(1318,15772377293),(1319,932346290217803935),(1320,932332544577454225),(1321,175930249535529),(1322,206715971543089),(1323,14021219025409400537148),(1324,1657393389329047629),(1325,1360181098931675150),(1326,118761685901513),(1327,1044962122311327951),(1328,8486479672687237652682),(1329,1058466323519676623),(1330,120960977592525),(1331,8670996651920655474888),(1332,118761685950623),(1333,1040445877025063113),(1334,1711436585595797564),(1335,6912983128),(1336,10551929453568162258958),(1337,127006881923177),(1338,133605160050871),(1339,133605361270971),(1340,8006855317922267128010),(1341,1058460275534569670),(1342,133605160050838),(1343,70730683825120790760251596),(1344,86441553801713007995387935),(1345,113812741644303),(1346,134156727582907),(1347,1801471740409708595),(1348,134156727894067),(1349,4243021385370123370518),(1350,133605428519069),(1351,1040450275608486039),(1352,127008090284239),(1353,1040456873416532166),(1354,127008023109787),(1355,12618090910408166268950),(1356,117659958714422),(1357,563013181245980704),(1358,125359158263965),(1359,1058459725644292241),(1360,133605361270938),(1361,14698496159),(1362,102816485294234),(1363,819754099772031030),(1364,14020088505352482938909),(1365,1058448728716075162),(1366,1666400589322141778),(1367,1693479915943034934),(1368,133605831155925),(1369,117659958239255),(1370,1058449279075868826),(1371,1094503917571219669),(1372,1035927981598785678),(1373,1044962122311000233),(1374,87421711761550),(1375,102815008792718),(1376,936862535235526815),(1377,8670987648019868377263),(1378,100616455323807),(1379,16443408553),(1380,1896072624640639014),(1381,13651113095330338922551),(1382,114363102445643),(1383,134156727763095),(1384,8966144560948835467414),(1385,2176963526166969524246),(1386,103366643630231),(1387,846779544954421390),(1388,247724370334842902),(1389,1035948325248549014),(1390,1094498968963571890),(1391,1040432681274695830),(1392,932345739924988058),(1393,7896008188952144691261),(1394,16443449524),(1395,1040455772025569454),(1396,1441184319573041169),(1397,21475041297),(1398,118210050654367),(1399,1040450824827379878),(1400,117651435413527),(1401,8523422700980582056135),(1402,8523413693780991590574),(1403,166029410254886),(1404,13651113095330943262802),(1405,1878064824006098994),(1406,423364756406353958),(1407,1396179110363324454),(1408,125908511481958),(1409,8412692696942356586638),(1410,1711489362825142332),(1411,69823878815958778800079017),(1412,206716575572072),(1413,56523849801454888566390798),(1414,101167352037527),(1415,12349530278),(1416,127008760971335),(1417,16376553623),(1418,87971601801358),(1419,1053910488633172043),(1420,119852807954519),(1421,842269349196808334),(1422,8523323604193573470351),(1425,100949253964441708053258310),(1426,118208238706845),(1427,1094501167718318230),(1428,1026938926702100680),(1429,986391685037899935),(1430,1860050425496617010),(1431,133054732345422),(1432,1089999761073676394),(1433,133050571595792),(1434,1089990964980654170),(1435,8486321992267675230262),(1436,2028466291749516073564784185065478),(1437,1058470170803527855),(1438,127008962691278),(1439,1053962723153674399),(1440,121510666248348),(1441,1053929182612791326),(1442,125358554357905),(1443,202317388111920),(1444,202317388111919),(1445,7748560361343505580127),(1446,16617236419402998021066510551551901730),(1447,486447590205538346),(1448,8043492043707663343646),(1449,104576031423286146071388186),(1450,990912328639144093),(1451,13355929156955920621615),(1452,1094503917571219657),(1453,118761685475478),(1454,1058472916629209118),(1455,711616573571579927),(1456,128104850071694),(1457,968376736504078478),(1458,70730646931632093518160014),(1459,8634098642579275219111),(1460,7600878243190485016591),(1461,133605830852786),(1462,837769590141607959),(1463,1058466322848276625),(1464,6862711263558155632669),(1465,13208386729564038815782),(1466,8670996655768945770638),(1467,2211047596192684015254651919466530),(1468,13208337187767973437478),(1469,96768767614991),(1470,224308023345251),(1471,8671001163217602461900),(1472,1035941172315086919),(1473,100616052662429),(1474,133602945056927),(1475,127008760987814),(1476,15436054633),(1477,101167351988383),(1478,127558852329543),(1479,129207784276138),(1480,133056342933609),(1481,128658296356969),(1482,133055269216342),(1483,13355924648408021327914),(1484,129205234262191),(1485,13651113095330339184727),(1486,86867391995934),(1487,1026942225639727261),(1488,2028461339686942996186841982640134),(1489,15368888435),(1490,16242221173),(1491,1089970077414260853),(1492,124806650757288),(1493,1089984369185931345),(1494,25233883239),(1495,1099011914909573335),(1496,990912328102273181),(1497,102816283967639),(1498,247613398103517356856889974818),(1499,842269899086995622),(1500,8080516164286922604572),(1501,1040432131183337627),(1502,711647909250457630),(1503,118209849516210),(1504,423381800648753166),(1505,563013181648896060),(1506,601692660903777071975251804186),(1507,7600770183740147687454),(1508,62476251390326538038186455142729318434),(1509,309519770423619633878881919036),(1510,1396179110363324438),(1511,1711436585058926621),(1512,1040456872678252748),(1513,113260301639771),(1514,963872585442344983),(1515,1878060425422651434),(1516,1035926881885814886),(1517,896331460222980056011221336171),(1518,1094495120404390089),(1519,1396163716931960863),(1520,8966176069101918019757),(1521,16443449529),(1522,1360181098931675174),(1523,175925887361056),(1524,1396146124410445865),(1526,134156727550135),(1527,6774904233074746505169469876854798),(1528,1441280530733031472),(1529,126454441230369),(1530,1099011913835569335),(1531,14497276083),(1532,4612167955269865046033),(1533,36997839784446655230390570625092869337178616234031),(1534,129207784399023),(1535,1058470171608596575),(1536,8670933581179403288637),(1537,4766925870438043040830991404236847),(1538,8338892194453593694294),(1539,846779545021571226),(1540,6288151165321771530778219339178025),(1541,73450582433739739945943088),(1542,114359947468889),(1543,16309305461),(1544,73450582433776573786939478),(1545,435613606198507254152271623444843739963442),(1546,124829228619986729459089515),(1547,4340871462971620356939467505598544),(1548,1040432131183337631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539081,get4 s2539081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e54524848b1815 0x98c21f86cd0e82 0x166c25588cd13be 0x87c04d83d2963f) (w 0x149c09886f90ba6 0x122424584770bc2 0x140427f838108fe 0x1d1421f86cd0e82)) (q (w 0x1434306879b119a 0x1b343a0871f09aa 0x9dc58f84ab046a 0x98413182650d2e) (w 0x166c0c589df04a2 0x22cc2ba8801119a 0xa5c156895487a7 0x10f420b8419082a))) (q (q (w 0xce423f83c708ea 0x1e6c48984c70a02 0xf4c31c86371152 0x3ec58f84ab0f66) (w 0x1d0c21f874504ee 0x166c4ef82650d2e 0x30321e9c801119a 0x140428685d38672)) (q (w 0x182431086311226 0x2c7c13b80fb07a6 0xf4e2cd84ab1002 0x2e546028c091491) (w 0x10fc366874109ce 0x3842144b1f919a 0x27840da8405062a 0x147c16181310b4a)))) (q (q (q (w 0x10f423b84750a4e 0xe0423f84890916 0x3ec28084ff078e 0x10043d987a7087e) (w 0x1b8c2ba8b1f0a1a 0x18343cd84ab07a6 0x99434b823509aa 0x277c128826104c6)) (q (w 0x1d142cd88b30316 0x1c7c3a086cd119a 0x1baa070c80104ee 0x11dc09881b102d6) (w 0x18e445484c708fe 0x1d1421f87a701c2 0x23340c589df04a2 0xf4c371859b0956))) (q (q (w 0x100c41b824a81c3 0xbec0d885a502d6 0x11dc28685690262 0x122452485270c36) (w 0x131c0e684d508fe 0x38430486311226 0x1c7c25583d30dc6 0x1d1421f86cd0e82)) (q (w 0x98c1328697046a 0x62c4ef825104c2 0x2afa070c8cd0b36 0x10545d843d3808e) (w 0x1ecc24b883105a6 0xd3c15944299156 0x100423a843d0586 0x13fc51283c708fe))))) (q (q (q (q (w 0x10a431086310a02 0x45c222816b07a6 0x196c52485ef0dd6 0x7640eb85a90dc6) (w 0x1b343a084ab03a2 0x99434b8745087e 0x62c128826104c6 0x277c07088cd0b36)) (q (w 0x2cc0fa824881c3 0xf4e5868ade8317 0x17840a58b8702ce 0x50a26ac43f0853) (w 0x86c10e800d801a 0x8742a7800c8b37 0x186e28f800d8436 0x2e1a070c0e10e95))) (q (q (w 0x1aca400c47716c2 0x59c58748cd9566 0x1df24efc477170e 0x24c5ff49e18042) (w 0x11b40f08131045a 0x16043c287b30476 0x2afe251816b01c2 0x2afc586c58d04e1)) (q (w 0x300421487450902 0x17f258fcbfd0e1a 0x12a460584c7172a 0x1d142408c01163e) (w 0xfe439f45fd8852 0xd5c1f382d30802 0x219c57c898d144a 0x182c3e488ab1166)))) (q (q (q (w 0x131c3a48b950c12 0x17f43a384ab1822 0x10a43a2848101c2 0x280c5ca43e78e96) (w 0x5ac12d45fd89ce 0x12a41c088390946 0x144428084890916 0x1e6c2fe84ff0a1e)) (q (w 0x163c2c8858110ce 0x300438682710b1a 0x1be4366871f17fa 0x5c427889d884b7) (w 0x28ec2878815098e 0x22ac43388a9092a 0x20b42c6858f0b26 0x5c62558259101e))) (q (q (w 0x13c418c84891201 0x131c01083df05f2 0x1254484850f1226 0x1ecc43388a9131a) (w 0x16342c785931156 0x20c218cc4ab04e2 0x5ac12580af016e 0x160645587b3092a)) (q (w 0x12ac4c689e10929 0x78405982488c17 0x182c30289cb0436 0x122c3a284770262) (w 0x1824263847f0902 0x99413186970b02 0x1c3418c825104c2 0x96c3a384ab02e2)))))) (q (q (q (q (q (w 0x38436687410e3e 0xf9c3a586f9034e 0x140c15e86dc84b7 0x12044ed813509fe) (w 0x16443cd89df0e8a 0x384366871f04e2 0x128c0b581b10262 0xf9e3c287a70952)) (q (w 0x8d440a8bfb0241 0x22a40e6858f10ce 0x1bac386482d8b26 0x2e3c0c681a3105a) (w 0x4c40d8816b0946 0x22a45a4874513be 0x1b343a0871f0b26 0x1e9c1f382710dc6))) (q (q (w 0x21a20c6cb0d0dc6 0xf9e3a18b070316 0x60c1f38c030e89 0x1a5c12886e30946) (w 0x63412c870d04ca 0x2bc0898c0687cf 0x122c5a684c88e87 0x1e0c304837f0912)) (q (w 0x2ffc3d989ab0f92 0x1d241f384a90e86 0x1c3434b8c050fce 0x98412c826504c6) (w 0x1d0438f818d04a2 0x63612d80e10d9a 0x48c0988be5171d 0x1b721f3c94308ee)))) (q (q (q (w 0x13fc28184cb057e 0x4cc3a283e708fe 0x128c0b581b10276 0x1b8c366871f0952) (w 0x22a42c8879b0df2 0x11fc1f3482d8b26 0x20b45a484c70e8a 0x20b637185931152)) (q (w 0x214420a80b71391 0x1d0c3d989019062 0x944132870d0d2e 0x1e9c4168271101e) (w 0x13fc28484c6905b 0x1d142b283e69393 0x24044e4847f0902 0x99438686970e86))) (q (q (w 0x1884138880f04a2 0x634416858d0c12 0x63612d86e30e8e 0x94413285810d2d) (w 0x1fb4082867887cf 0x16043a1858d0d66 0x1c3412882650d2e 0x1d0438f81710632)) (q (w 0x96c37180e10d9a 0x6363a5818d0956 0x96e240813b08d9 0x1bc55545818e8a) (w 0x271a416c1fb1276 0x276628784ff06fe 0x1644433879b14da 0x134c0f382710b1e))))) (q (q (q (q (w 0x11243a48b9509a2 0x96407086cd0e3e 0x25cc41849e18e96 0xce418d872f1582) (w 0x26cc3094b078532 0x12044ed8b070996 0x9643d989e10e8a 0x1d2c459878501c2)) (q (w 0x27860a5882c9367 0x120423681311059 0x1e1407089e10e8a 0x1b8c3a389b30e1a) (w 0x1d245ca8aca905b 0x276c58384ca9367 0x26cc22487450902 0x1ecc40785931152))) (q (q (w 0x22cc3c2818d01c2 0x1a5a4f0c74b0df2 0x27642884acb816e 0x163c2c888670f36) (w 0x794123825104e2 0x2e5426884d303c2 0x384366871f0e92 0x1d0c48049d98e96)) (q (w 0x240612882650d2e 0x132c309859704e2 0x1d1424089db160e 0x3843d989d90892) (w 0x1d2c0c288b30f0a 0x1be40c689e10e1a 0x1d1c0c686e3105a 0x1cbc19e8288905b)))) (q (q (q (w 0x271c3e385c30996 0xf741bf873f06c2 0x143c28884b30802 0x163c2c988671152) (w 0xd5c36687410e3e 0x134c0f3828984e2 0x3843a48b9509a2 0x1d2c12c87b31166)) (q (w 0x13f41c0851086c3 0xaec18d86dd0a96 0x22a45a484cb0966 0x16442c988670f36) (w 0x1b343a0871f0b1e 0x4409a82710902 0x1d1424089db08da 0x9641b082bb8892))) (q (q (w 0x1ecc3a5878501c2 0xf741bf85be8637 0x98416381ea86c3 0x12cc25a836114da) (w 0x132c2648a230912 0x16443cd858f10ce 0xd820f5c5931152 0x122425e850d05f6)) (q (w 0x219c3cd81eb09fe 0x134c138858f0b22 0x1c7c3a48b9509a2 0x86407086cd0e82) (w 0xaec3a5870d1202 0x1ecc18d870d1202 0x1d2c459878501c2 0x9945658ae283d7))))))) (q (q (q (q (q (q (w 0x79448082888577 0x26cc26884d30e1a 0x1d2c0708749172a 0xa2422485808513) (w 0x22cc3c280e10f66 0x20b40c681eb0df2 0xf9c38641eb8e8e 0x1d0438f81710632)) (q (w 0x7ac25580e10d9a 0x7ae1bc88f482e3 0x237a0b8c1710e95 0x203a144c14b0096) (w 0x1d2c0b882c78b1a 0x271c1be87828637 0x9c428082611202 0x132c07086cd0e3e))) (q (q (w 0x1884304858d0992 0xc6c386874b02e2 0x6342248b950e92 0x10f420089aa87cf) (w 0x240407d84bd078e 0x9c413b84ff0a02 0x11245ca83e70672 0x5c4310858d031a)) (q (w 0x1d1c18d870d0e96 0xf9e430846c8637 0x18844e481711619 0x1d140b886090902) (w 0x2d3a18dc74b0636 0x1fac15d816b1062 0x1c3412880e103fa 0xb6439f44bd84b2)))) (q (q (q (w 0xbdc1258345016e 0x38424a898d02d6 0x291415d45818956 0x272c4d4883101be) (w 0x41c2c086050bfe 0x1a5c12c870d04a2 0x1be413b86b304ca 0x15143a185bd097a)) (q (w 0x994131870d0d2e 0x1224128826104b2 0x244c263848b0632 0x1d0438f874b0956) (w 0x18242c680e10d9a 0x634247844f02e2 0x12fc3e241718636 0x1be44d988291166))) (q (q (w 0x2e543a4874b01c2 0x12a455f8620831b 0x12043a5887d09fe 0x2e540c684290e8a) (w 0x9640b881d10dc6 0x17f427f43198e96 0x3d218dc8430f36 0x36c35984bd808e)) (q (w 0x3206dc0fb013e 0x13cc26e851f03c2 0x1e6c41584ff09ce 0x8fc2548a1e801b) (w 0x9cc2fe80db0a1e 0x342c885850c6e 0x1b8c36687410636 0x118c3a5870d04b2))))) (q (q (q (q (w 0x17f428745818df2 0x16163a589a910ce 0x202435980df04e5 0x165c4e5821f0102) (w 0x16142fe850f0c76 0x11fc25f84770262 0x75421486f90b02 0x196c0e886e303ae)) (q (w 0x1d2c12c817103b2 0x11b206fc70d0632 0x50624089db0282 0x5ac13980db047d) (w 0x18ac25185970a62 0x303c43e84ff0952 0x37c3a284810636 0x196c0e886e30632))) (q (q (w 0x9643a3817103b2 0x1cfa06fc74b0e1a 0x100411f857f0152 0x214428a8bc30a62) (w 0x127c02580470d66 0x6f40e1874902d6 0x150a18cc14b0892 0x50427f855109e6)) (q (w 0x26ec42187bd0f36 0x7b4609431b8902 0x5042fd85970a62 0x1b8c0e3851f0a9e) (w 0x75c18d81d90cb6 0x3840b881d503a2 0x8fa0a0c7410d9a 0x11b406d8131142e)))) (q (q (q (w 0x165c298878504e6 0x13cc27f862b0c42 0x1b343a0831b0282 0x75c0ea81c701c2) (w 0x76432d81d10dc6 0x1334240825902e2 0x86418c8745089a 0x196c0e886e3038e)) (q (w 0x9643a3817103b2 0x50606f874b0e1a 0x169418cc2fb0989 0xaf42d486dd134a) (w 0x13fc28184f309e2 0x165c433879b13b6 0x26a442188a90f7a 0x9640eb89bb0a2a))) (q (q (w 0x1b74262431b8902 0x276c4748b07057a 0x164c3c2879b1152 0x1b3438f858d0b22) (w 0x1cba2c0c48101c2 0x11b414e813100c2 0x18624080e113b6 0x6402583210e5d)) (q (w 0x5ec15e81c10042 0x188411f88e902d6 0x17e43c285310b76 0x130436e80610bf6) (w 0x13cc2a28559038e 0x160413980db03aa 0xc6c12c81d70e8e 0x1c7c3a086cd01c2)))))) (q (q (q (q (q (w 0x74437181d90cb6 0x11c428401982e2 0xa940e1831502f7 0x11b40308131027e) (w 0x18624080e113b6 0x144c26285d311d1 0x1e1443386090c42 0x3ec00c80610be6)) (q (w 0x16a42d6858104e6 0x1b8c0eb81c709e6 0x9640ec865b03a2 0x1d1418d84810df2) (w 0x37c3a3818d0892 0x5c43a5870d0282 0x1c7c3a086cd01c2 0x78c2d485ac8033))) (q (q (w 0x14c43c28c1300c2 0x13fc31586210b2e 0x1d14240831b0032 0x50437c818d0892) (w 0x1d0438f870d01be 0x1b8c0e380e10d9a 0x5c40ec865b03a2 0x143a00cc74b0e8e)) (q (w 0x210c433879b14aa 0x1d2c2248b951352 0x1d1424083e680c3 0x12c023885100c2) (w 0x6f40e082510262 0x645fe81850dd6 0x74437181c701c2 0x1d1c0b881d90cb6)))) (q (q (q (w 0x11f402582b28033 0x1cba030c1c3147e 0x143c5e58631182a 0x30443a48b950f92) (w 0x71c07084ab04b2 0x76432d81d10dc6 0x1d2c00c848102e2 0x1b8c214874501bf)) (q (w 0x21f20a0c17103a2 0x22c430542a58956 0x1d0460282a504c2 0x7440ea80e10d9a) (w 0x5043a5870d03ae 0x1b8c21487450902 0x50600c817103a2 0x143c24482f9096d))) (q (q (w 0x344c68513102a 0x26a4421860310ce 0x3612c84ab1376 0x283a0bdc04b02f5) (w 0x12542c3860501b6 0x340bd81c102d6 0x1c7c2558259031a 0x71c07086cd0e82)) (q (w 0x74437181d703aa 0x1be40b881d90cb6 0x37c3a580190282 0x984279850e801b) (w 0x26a430188670c16 0x143a06dc4ab1376 0x202427488310576 0x87c2b6808103de))))) (q (q (q (q (w 0x272c31885470436 0x1814455820303ea 0x5ac0bf849510d2 0x12ac06d817b0382) (w 0x75407086cd0e82 0x50437c801903ae 0x51c098800d0e1a 0x71c0ec865b00c2)) (q (w 0x1d2c0b881d10dc6 0x5ac28c862080c3 0x5ec5ca81c109fe 0x1d0425580db1822) (w 0x7540e380e10d9a 0x196c0e886e303ae 0x3400c817103b2 0x1d2c03087450902))) (q (q (w 0x122419e8c16801b 0x7042d2872f008e 0x5ac2d48385072a 0x144c28782d305f2) (w 0x219c4c68495102a 0x1c7c4dd89a90c06 0x71c07086cd0e82 0x76432d81d10dc6)) (q (w 0x96400c84ab02e2 0x214404f896a80c3 0x11cc0b588070b0e 0x1840bd81c30382) (w 0x71c07084ab04b2 0x76432d81d10dc6 0x123c006844b02e2 0x1fca030c74b0032)))) (q (q (q (w 0x11cc4038851022a 0x1d0406d817b0386 0x7540e380e10d9a 0x196c0e886e303ae) (w 0x34225817103b2 0x1d2c0308019091e 0x663018494801b 0x1860a580931275)) (q (w 0x1a5a06dc37909bd 0x230c28740df8142 0x2144175883081c3 0x5c60ec84b08283) (w 0x5ee433888513f5 0x29920c6c0290385 0x22c28b42a58826 0x6fe0b581be8577))) (q (q (w 0x284a18dc1310379 0x744407432183a2 0x12de0ba884687cf 0xfe01f803b0a45) (w 0xe2e29383830715 0x13d21e9c14b07a5 0x130627f85030706 0x11044d485ff0931)) (q (w 0x14660ff87dc89eb 0x1a922a2c145161d 0x7ba2a3c6a309d2 0x9a455345598ade) (w 0x664136456d84ce 0x2aa2b7c249049e 0xed2055c51d0a6e 0xca28ec27b04fe)))))))) (q (q (q (q (q (q (q (w 0xa409881ad0386 0x4742ac4537838e 0x160613286948ab3 0x2aa2c2c2a111c5) (w 0x7022c3c03d0082 0x2da435545bf83b6 0x174e0988b8c8b87 0x17e61cc8ab316bd)) (q (w 0x2142fec04301d1 0x1b360e8878a8c17 0x218a371ca670941 0x22943b1474b8276) (w 0x1fce3b1812e8f8b 0x18560e780390c29 0x9fc390861f0e51 0x20b60f085829053))) (q (q (w 0x278c29781ab0ffd 0x2a412c87a91426 0x1cfc04786fa8357 0x218605486f2908f) (w 0x1ec2431c0230195 0x1e2411048c383a2 0x1e260f485828443 0xd761f7835d07d9)) (q (w 0x11c2480c13b16f1 0x99c2ad44718542 0x12ac39c49b384d2 0x7a41af84d693b3) (w 0x1b3c390883c93c3 0x684065483d8e9a 0x11242c441a184d6 0x29c16e83f093f7)))) (q (q (q (w 0x65e0cb812e85bb 0x1da2507c13b16e5 0x2eb438a4a17975a 0x1c6c3ff86c0943f) (w 0x1c2c02186ac948b 0x37e06f870c94ab 0x1cf2532c44116ad 0x27642894a6793b2)) (q (w 0x29143ab4aa78e7a 0x2afe23983c4948b 0x2b2e38d80a90ead 0xac45808a930785) (w 0x1c6c0ba877095c7 0x2c045498a8e960f 0x2b8a547c4630562 0x12ac5324ae388c6))) (q (q (w 0x198c33286670caa 0x2c3622e847494cb 0x2d1a587c2b10785 0x12ac5984b1f8956) (w 0x2cc625589aa9643 0x3cc07b8a9500a5 0xc0c29a4b4d8132 0x62e133818a8a6b)) (q (w 0xc122fcc2190bf1 0x107c59143058846 0xb7621082dc9647 0x1df23c7c0710f1d) (w 0x47c524477d8236 0x27e610089f89493 0x182a1b0c27f06c1 0x10745f7460b8846))))) (q (q (q (q (w 0x236e08e88da883b 0x2f022cfc4270b3d 0x107c5a94b4f883e 0x292622c8a4896a7) (w 0x1aea1aec41f06b9 0x20443864b57978e 0x2da605286a496bf 0x2de638784070d21)) (q (w 0x2e363da897f1711 0x1ad432e81030cf5 0x40e081864c9783 0x40a07fc0ff0cd5) (w 0x1d4207ec0ff01fa 0xecc54b81038542 0x147628e871e978f 0x1a0a5c7c1a3171d))) (q (q (w 0x14125e5c747079a 0x21ca312cb470c4a 0x13a45c84873828a 0x145434be59712) (w 0x1ed45c68b90800b 0x1d141e68680950f 0x2fae2748686971b 0x144c28784070a8d)) (q (w 0x168a59ac50f166a 0x442a54bef8686 0x282c306454b88da 0x2f625ffc4b117f7) (w 0x30065d384ff0902 0x2b8a5f7c34117dd 0x28f414b4a8f951e 0x2b8e2038730947b)))) (q (q (q (w 0x3fc34481090c9d 0x1f42a440fd81fa 0x4260fd8bbe81ff 0x2efa601c17f025d) (w 0x25c4384c0583fe 0x302608889ea90e3 0x302e0fd80970f7d 0x303e36a87291071)) (q (w 0x13a413982590e31 0x304e03c822c9823 0xfea3c0c7850f01 0x157c13a4c158c4e) (w 0x305e1b484de8abf 0x4ba60dc58d04e5 0x1cc230893b028a 0x1e4a60ec9791336))) (q (q (w 0x13942738131087e 0x1e4e24084df045a 0x1cea60fc2eb0fc1 0x47c26b4c218542) (w 0x30843b54c23823a 0x1432610ca970766 0x3046318858d1822 0x13924eec07913b9)) (q (w 0x2e5a612c07500ee 0x44c07b4c278882 0x1af421287469853 0x1ad421387309857) (w 0x58c33b4bd397a6 0x30be0b18686985b 0xe6e1cd83a10751 0x1cd21d0c1fd1005)))))) (q (q (q (q (q (w 0x1cda1d4c6b9084e 0x19da618c6bb084e 0x5846014c33820a 0x19da61ac1c3038a) (w 0x2a6a61bc66b084e 0x1b043448c3984ca 0x23ac3524c3b8d7e 0x2e8428148eb8e36)) (q (w 0x16443c2879b08d6 0x1e841a083430b1a 0xd0e24081d91432 0x1aea5d0c02d0019) (w 0x1b0261ec7510842 0x1d3a61fc7570842 0x1cda620c6b90842 0x1972621c751083e))) (q (q (w 0x107c1d84c45883e 0x1c43ee43b1965e 0x2dc434847dd8896 0x112c0ff837096e3) (w 0x1bc55047dd8fba 0x1efa550c7dd05d6 0xde43c94c4783fe 0x3421286bb03fe)) (q (w 0x1f7460f8c47009a 0x10cc1fd47939542 0x21441bc80bb13d6 0x109c39e47938f26) (w 0x225c45e47dd8d82 0x24a453a4aa196e2 0x229428c844b0b8e 0x1aa23c9c79306e6)))) (q (q (q (w 0xcc2354c6e50842 0x2dc61ea83b9109a 0x307e33d84210cd5 0x182431089c904e1) (w 0x311e2fd87850b2e 0x2e82624c4811431 0x1eea625c793012e 0xf1c273843f0532)) (q (w 0x29d426f84e5078a 0x242a626c1ff06ee 0x313e1a3884d06d2 0x2e846258c4d1879) (w 0xf543fb4c4b8f26 0x29d450284df0fef 0x2e84626c1ff06ee 0x1afa3c9cc4b0f26))) (q (q (w 0x1aea625c6bb115a 0x2be2628c745084a 0x1eec31083a71166 0x228c294839b0a0a) (w 0xe9e21284810d7e 0x30ac6288793001a 0x1204458898c98a7 0x16bc62948b18882)) (q (w 0x21444188793089a 0xe9e1d38c2a98a7 0x242e4878b291215 0x13f414c835713a9) (w 0x22cc3cd89db15f2 0x110431886370f0a 0x24fc1fc490f8902 0x1d7c4568766927f))))) (q (q (q (q (w 0xb94485875b0ec6 0x10b42bf49d585a6 0x21c448683c713aa 0x314c3c9809706ea) (w 0x312c210875493ab 0x1992594cc3d115a 0x1aa44ed8bdb0882 0x7440ec87851156)) (q (w 0x207c14c8621038e 0x2ca4169833111d2 0x12ac5e98c3d078e 0x71c5ed8b329897) (w 0x18843d0827709fe 0x17cc3c285970bfe 0x3ec098846f0bf6 0x10f411687bf0532))) (q (q (w 0x12ac6258bf7144e 0x242c1a38c3f0f26 0x2f4c6298c41012e 0x1af22f9cc3d0902) (w 0x3042625c7530842 0x11bc127878501fa 0x1dc3c881310376 0xf0414c87bf045a)) (q (w 0x10b4198833317ee 0x17cc20084190606 0xd1c61e87930902 0x314c62080971216) (w 0x30fc62584ab17a6 0x281c48645f393aa 0x113404b83750b8e 0x1e462f98c530f26)))) (q (q (q (w 0x30ec4eac4210cb9 0x32c40e80fd03b2 0x1d403583c70872 0x6ec609822d0782) (w 0x120411886a9153e 0xa42548311061e 0x8bc19984a102d6 0x25c485834705ce)) (q (w 0x1e4461e8bd31882 0x314c3c9844d0be6 0xc464878a248463 0x1d8c3af8767174a) (w 0x243c28645f38eb6 0x1d9c2558763174a 0x3046213873a8f23 0x314e35e84270e71))) (q (q (w 0xc42608cc110d7d 0xf5c52e431189d2 0x1d5421086be98ab 0x17ae2f587ba98af) (w 0x1d7c5d28441115a 0x12ac4d747bb8ec6 0x12043af8767174a 0x124c45784c4915b)) (q (w 0x12ac4638af8915f 0x74c4ea8bbc918f 0x183e05d860e935f 0x30524eac4230ced) (w 0x2be611880bb15c2 0x8c460ac4331101 0x30b439b4af995f2 0x2e545ff4c2d8846))))))) (q (q (q (q (q (q (w 0x30b43a2872f0902 0x3ec08a895f03b2 0x2be411887931102 0x2ffc04c8ada97ff) (w 0x2e8456dc23115f2 0x245c5fb87be95f3 0x53a5ffc09915c2 0x1efc1168439028a)) (q (w 0x2ffc03b80750782 0x53e57c82310132 0x120414c87b909fd 0x255421c83c30762) (w 0x11bc51c88e88f73 0x1e6c2c687850902 0x4c43dc4af98b22 0x1e403b822d13d6))) (q (q (w 0x25546218099121a 0x1e4c1188adb029e 0x1cf461c8694829f 0x44c00684230e76) (w 0x32118c85101f6 0x344ea8231079a 0x964213870a8463 0x30443ee8a9b1876)) (q (w 0x1c2c20f870e8f27 0x1d5c20f873c8f73 0x1c2c2038aa893ab 0x23f24f5c7310d2a) (w 0x37c386869704be 0x38424b40df884a 0x1a240ba852904be 0x213c06f86ad0d7e)))) (q (q (q (w 0x113c1568a9281bf 0x3861c38379052e 0x8b447e814b1115 0x27c037807504b2) (w 0x53c47a83fb0d5a 0x15fc0a08c2b05a6 0x45c06f48fd9062 0xab4445862f111a)) (q (w 0x113c14b843d0852 0x23f41bc836f01c2 0x5041728c2b0956 0x213c212857f05a6) (w 0x21444478831001a 0x7440da40df829e 0x15a4445813101c3 0x10fc31d8429147e))) (q (q (w 0x1a2413288c50a26 0xa4255800d084a 0xcc419a8c2b05a6 0x213c14b82ad12e6) (w 0x10042098411082a 0x2144447883101be 0x2c3454940df829e 0x1e6c0da89d0911b)) (q (w 0x11fc2c685910f4e 0x8b423a813104ee 0x1e4014832f089e 0x4543bb82eb06f2) (w 0x15fc3fe80f901f6 0x24c05d888115c2 0x30540a780df001a 0x282247ecba101be))))) (q (q (q (q (w 0x16742f685b1088a 0x2a9c489840b17de 0x13c445588671152 0x16342c785930912) (w 0x1e8454d881d10aa 0x257c1e6826503b2 0x44c08a86770d2a 0x1ccc4aa83db01f6)) (q (w 0x1cf44ec895d0e3a 0x22044aa45b18846 0x1cec2248518903b 0x1a541e682651536) (w 0x3ec08985b10cee 0x25540a78463103a 0x37c00684230e7a 0x25c3d240df91fa))) (q (q (w 0x29ec3e5844f0f4b 0xac454883d71252 0x37c0a784631602 0x23f61ba88f4903b) (w 0xdcc4adc3b712b5 0x1c2c21386ac93a3 0x37c21c88709413 0x77c00a80fc9527)) (q (w 0x24ac0a4814b0f26 0x2d2c114822d0fb6 0xc1c04b8075016a 0x274447e83fb07f2) (w 0x10f41e383d71252 0xea406f814f1526 0x292c4944307903a 0x37c1838a93087a)))) (q (q (q (w 0x131a183c81d0752 0x11fc454879383a2 0x10a423a86391122 0x314c22784ab144a) (w 0x271a31ccc11029e 0x994130868b0d26 0x13fc2868511079e 0x22cc31086310a02)) (q (w 0x18e40f9843f09a2 0xd5c1f98c3709d2 0xabc3ba83bd1822 0x10543ee8929052e) (w 0xc1c20084130822 0x207406f814f0752 0x26448b8870860f 0xc1e18380df0176))) (q (q (w 0x18e620f833f0cb9 0x27aa3edcc450cb1 0x2c74116489193b2 0x26403b8bf71016) (w 0x53c08a84390782 0x20741838bd30132 0x5d440949eb81be 0x107c3a9870f0dca)) (q (w 0x25ec0c3822f1122 0x219c1e281310296 0x1dc0568ac515da 0x24a4280892b0c46) (w 0x2e2c21e80f3078e 0x2644a483b113d6 0x275406f814f17a6 0x37c626881d060e)))))) (q (q (q (q (q (w 0x204e40e830717a6 0xf04448c07701e5 0x264409842d0866 0x207406f830717a6) (w 0x1a5420f869881bf 0x37c21a8870860f 0x20765e988511027 0x74c5de84250cb5)) (q (w 0x1c3421286ac93d7 0x118c5808bd08e1b 0x53c40e80df068e 0x1f2c194857e9497) (w 0x20c41a5814f089e 0x2a4e06f881d111e 0x2a4c0a0c1410afd 0x53a549ca4b1062))) (q (q (w 0x2aa606f842b1522 0x2aa4418888f107d 0x2a4e549881d01be 0x182444589eb1225) (w 0x124c23f88ab1126 0x12ac28c843f115e 0x30ac48282d30652 0xdb42db83fb07f2)) (q (w 0x20c4447884d107e 0x20741a78a931496 0x16de06f8339029e 0x2d145a6814b1589) (w 0x16dc06f83d5086e 0x16da21bc949029e 0x10ec06f481d9122 0x204c21b83c1103a)))) (q (q (q (w 0x24b221bc5b70132 0x10dc1a38b010562 0x37c0a784630132 0x10ec440414f8b6e) (w 0x53c5d080df0b6e 0x1aac21386f681bf 0x20c344414f81be 0x282405a8bcd04be)) (q (w 0xf5c4e8892711fa 0x18ac4e583a91252 0x140431188670a1e 0xf1c0a78851186e) (w 0x2d62748c530956 0x11fc213c13108f1 0x16de45d850e886f 0x204e50488fd10a1))) (q (q (w 0x3ec2db881d84b2 0x12ac27480b5087a 0x207443e40b598a6 0x12ac05a8c310902) (w 0x30443ee84e918a6 0x18841ab8b2c816b 0xf1c49485010b8e 0x22cc1ab8616903b)) (q (w 0x9cc040858d0782 0x207421e80fb1516 0x207627481e904b2 0x204a445c8b509a1) (w 0x21443ee80b5103a 0x2d60a78c110752 0x2142299c533130d 0x10d41ba8813942a))))) (q (q (q (q (w 0x24a205ac0b510a2 0x239c355481d85ca 0x1d6a448c0df084a 0x4ec56c4893915a) (w 0x1d6c3dd8766915b 0x113c54783c7103a 0x22d653c83f8915f 0x1f1a457c0b5115e)) (q (w 0x2d44578973076e 0x22bc1ba8a14915f 0x1aac21286f8915f 0x109435f48bb81be) (w 0x109444886be920b 0x23d2448c00d0e1a 0x1c341568297070e 0x1afc35d88e7111a))) (q (q (w 0x113c0068425074e 0x223c05a82a51176 0x22bc0a088af109e 0x9945dc8248870f) (w 0x271c50543a784a2 0x215413983c90b22 0x7840f283a70b6e 0x1a9c35f85290746)) (q (w 0x213c21288910d5e 0xe1c21e800d01f6 0x224a1c3c8af1176 0x24a422d8a07151e) (w 0x120446343a3878e 0x1d8c5d2875f0eb6 0xd5c1b3884d0ece 0xd9c22d884c874f)))) (q (q (q (w 0x224e1a387c7140e 0x113c54783a7127d 0xd1c19c83a31126 0x24121d1c0b5070e) (w 0xe9e4278b9509d2 0x223c426836f11e9 0x224405a83a3070e 0x193a05ac3a3109e)) (q (w 0x1bea1c3c65b084a 0xe8e06f86ab0842 0x13a45e985eb1651 0x17ae62b8c3d0882) (w 0x28ec15e83df1079 0x22ac2358487131a 0x98c27f86210f0a 0x243c1c0850f04c2))) (q (q (w 0x120422085eb0622 0x20c454784ab187a 0x315c27483a317a6 0x17ae22780b51896) (w 0x30f42408bfb0989 0x17ac19c8a8f0956 0x2f4c4188c4b089e 0x17ae05a8c5709d2)) (q (w 0x2a4432dc2e71251 0x1e8432a483d9082 0x71c0de489192ce 0x143c13788909127) (w 0x129c25481850c4a 0x4ec3548a9f0942 0x1e144338929113e 0x188431182990b2e))))))))) (q (q (q (q (q (q (q (q (w 0x196c28283310c56 0xe8c6208831078e 0x108435644a797a6 0x9645cc86258e1e) (w 0x1fb413986a904a2 0x3ec27f862b0b2e 0x113424084a7087a 0x2f4c418883d187a)) (q (w 0x17ac62b84e91882 0x20c2253c0b5187e 0x2f4a448cc411252 0x2d444888311522) (w 0x4c457f8624915f 0xcac25181850386 0x71c4d786a90942 0x22a426284cb0952))) (q (q (w 0x13fc31586291396 0x30f4240844d0746 0xce41a78347115e 0x315c61f84e90bd6) (w 0x2d605a8bd3094e 0xcae32e84210c9d 0x1e6c28084e7136d 0xb4c4c683c70c02)) (q (w 0x2d41b983fb07f2 0xa4448f843f142a 0xdcc62987dd130e 0x207450a4421816a) (w 0xdcc1fc88a50842 0x15dc2494421816a 0x11d4098843f043e 0xb3e16782c515de)))) (q (q (q (w 0x124c0f085cd0c09 0x2ac41c8843f09be 0xde448f44a786da 0xb3c2e6c44b0aef) (w 0xb942fc84a7052e 0x34255857f05a6 0x22ec4478851016a 0xb3e210884f1856)) (q (w 0x26241c381170d11 0x15da253c0fb0f42 0x263421f85778bea 0xb4c253858d1156) (w 0x213c05a843d0afe 0x1a22253c00d084a 0x203c086870d16aa 0x244c30985970f42))) (q (q (w 0x21341c3836d03b2 0x10942538339069e 0x30ac42782cf001a 0x2d42108851111e) (w 0xe1e2fc88cc859f 0x1f1c2e389291025 0xb3c05a8373114a 0x26520a0c2cf0282)) (q (w 0x4c410f83770102 0x1e6c281847f08f6 0xac430286011396 0x2234169843f131a) (w 0xb3e1e388410562 0x112c210c377123d 0xf5461f82cf094f 0x312c05a83a317a6))))) (q (q (q (q (w 0x1392167c1411062 0x2a44225837717ee 0x2d44188bd3059e 0x78427042cf8282) (w 0x272c3cd821d09fe 0x120426286130c1a 0x30fc61e844b0956 0x24a41b480810f86)) (q (w 0xce41a3884d189e 0x31045e98c4b059e 0x2d40a088310746 0x276c21f891e859f) (w 0xedc47486210f0a 0x21041988c3d0532 0x2d41e383d50cb6 0x20c45e98c41059e))) (q (q (w 0x1f3c27244e18282 0x12041e080711626 0x2d42708a91187a 0x2f4c19882991062) (w 0x20c405a83770282 0x2ae435445c78282 0xa64197849f11ca 0x2fdc04083bd09ca)) (q (w 0x171c173890b06ee 0x13845488c3d0902 0x20c41d18c4101be 0x5045e982cf016a) (w 0xb3c1a7832a859f 0x2862195c14117a6 0xcac0ec8c1f021e 0xda43e18c3d0902)))) (q (q (q (w 0xce41a3884d1122 0x20c45e98c41059e 0x13fa05ac0b50282 0x272c3cd821f086e) (w 0x2894040863b0c6e 0x2d420082af0786 0x1f742748c53029e 0x5041888c308283)) (q (w 0x3044200844f18a6 0x104c14b89290fba 0x5061d480b50822 0x18c450484eb14d9) (w 0x232445981e103d2 0x2040f9843f09a2 0xf0c1ab83f307ea 0x24a40a78401077a))) (q (q (w 0x1f7427484130752 0x2aac16f42cf816a 0x2045e688e51412 0x18ac49080711396) (w 0x7cc27f83f307ee 0xabc618844d0902 0x50427482cf0532 0x30440a787dd052e)) (q (w 0x2d420884130752 0xa5c50385f28283 0x246454882ab089a 0x10442098401085a) (w 0x30044688a24859f 0x4ac3b387630ebe 0x50216fc12d024e 0x13fa0a0c0b5059e)))))) (q (q (q (q (q (w 0x272c310821d1342 0x10fc23585fb0f0a 0xabc618891f0902 0x24a414b87750532) (w 0x24840408411029e 0xdcc45280b50826 0xe3414b414f8282 0x53c1b988a51252)) (q (w 0x2d420884130282 0x50421780b48283 0x1a5c21286888283 0x53e0a080b5082a) (w 0x30ac31184ab1441 0x113424085af09fe 0x213c428840118a2 0xb3e0a080b5074e))) (q (q (w 0x11d4255847f11a5 0xab44b9844f1856 0x213c20083a7059e 0x223c14b8851107e) (w 0x50405a84110826 0xcae21680b4859f 0x247c21f82651189 0xab419882d307e6)) (q (w 0xa5c428883f0802 0x53c2088413111e 0x50442784ab059e 0x104461585cd016a) (w 0x53e0a082cf016a 0x139c1bc89b707fd 0x12043c2862109fe 0x10fc14c8c5113b6)))) (q (q (q (w 0xbac5038973131e 0x223c41f8413029e 0x5041678851016a 0x2a3c1888c3c8283) (w 0x315c2008c4b089e 0x2d44188bd3187e 0xc3c371414f8282 0x2f4c05a8c410522)) (q (w 0x2f3431242cf8282 0x18ac35489cb1556 0x1c403784ff11ca 0x24841de80810532) (w 0xb3c14b89290712 0x20f461e844d0902 0x310461f84e90746 0x2f4c62a814f016a))) (q (q (w 0xb3e0a08c571062 0x189427f87b71799 0x30f42268a1b0902 0xef43e180810652) (w 0x10ac42683891246 0x13a40a782cf068e 0x2f4c41880b5187e 0x50462b83a31882)) (q (w 0x112c4068420829f 0x2f4c05a832b1522 0xb3e0a08831029e 0x203448f892f03e5) (w 0xa6427387948653 0xddc5fb83bd09be 0x112461e84810656 0x310405a8329087e))))) (q (q (q (q (w 0x504167814f1062 0x2d41eb850a816b 0x5045e98831029e 0x1a7c61c876c816b) (w 0xec44c241418ed6 0x18e4571414f93aa 0x303a167c4c90a26 0x13c427982cf0956)) (q (w 0xcae3ed81d904ca 0x1c6c1c6c0bd180d 0x2d4128889704ca 0xcfc0ec89f08747) (w 0x9cc5978b330b26 0x43432543a790aa 0xfd659f80b48753 0x26421fbc10b029d))) (q (q (w 0xc1c1ffc023015a 0x2bac3ed83f70843 0xec4280862b0b2e 0x24a44a783c7016a) (w 0x27fc18344259292 0x140424584890656 0x219c3cd88a90a06 0x2bac2c785910b26)) (q (w 0x253c1e380b50fb6 0x26dc48b432b93aa 0x2154273809506ee 0xf1c05a82650216) (w 0x10e421289d5129e 0x2524494832b0842 0xcae05a843907ea 0xfd605a843910fd)))) (q (q (q (w 0x53c51683b70f45 0x310c4a483d5078e 0x1e6c28188e908fe 0xf1c08589890b22) (w 0x28b2210c9d5129e 0xf1c4748c4306ee 0x1f6a215c94907aa 0x18ac2cb8aeb07fe)) (q (w 0x109421083070856 0x25244a789290872 0xcae05a832b07ea 0x12ac1fac41f0ea5) (w 0xfd439c43ff93b2 0xcae216832a87eb 0x99442a8b21074d 0xe9e05a811501f6))) (q (q (w 0x5dc26484ed16ed 0x22a424584890a02 0x16442c98a190f36 0x1cf40ec8aeb067e) (w 0x1b6439687650cce 0x3ec1d387730ee2 0x1dba0bbc0b5022a 0x15e42558443146a)) (q (w 0x120443585b70ae2 0x13121d3c45509f6 0x13fc59084e91756 0x12cc39483a68843) (w 0x108427d85b70956 0x164c459879b1152 0x2624132858d0b22 0x86a1d3c3db0732))))))) (q (q (q (q (q (q (w 0x4c42d1812103ca 0x132423b84ad095e 0x22a423f8b890916 0x16342c98a190aea) (w 0x1cf40ec8aeb067e 0x1b6439687650cce 0xf441d387730ee2 0x45407d8177079e)) (q (w 0x16da0bbc44f016a 0x12ac13283a789d2 0x1a0c34386850843 0x14b20bbc0fb02ee) (w 0x1a840ec8aeb067e 0x1a9434a864d0cd2 0x3b607683fa884b 0x10940bb837312da))) (q (q (w 0x10f413c8113022a 0x5de19580b501be 0x22f4215c10b0cfd 0x2ebc21bc265174a) (w 0x116c23087670d3a 0x104c2088415052e 0xf020bbc1770802 0x3b61ba80b501da)) (q (w 0x12be19584ad887a 0xa5c3b384370d39 0x229451689d2886f 0x104420a843706e6) (w 0x5dc25784010826 0x79407f41778656 0x1c8436787551072 0xf3c1e884070916)))) (q (q (q (w 0xec40a7851109fe 0x1e6c2c7886704ca 0x37c4a689890b22 0x112454440ff93aa) (w 0x310c27c8549029f 0x271c240820300fa 0x141c39086cf09fe 0x1f64ea84070812)) (q (w 0x121c09889651885 0x4c223848d02ae 0x2fbc41c85ed02a6 0x271c281849b07a2) (w 0x37c4a6871d0d96 0x12ac22b879b03b2 0x13cc27884cd07fe 0x1c8436789c68407))) (q (q (w 0x13cc101841f02e2 0x27ec621417189e2 0x13fc03e84810522 0xffc07f81710a22) (w 0x1e6c45482cf0952 0x16442c9878510ce 0x26240ec858d0b1e 0xc1c4a787db04ca)) (q (w 0x10f407d8113022a 0x5dc19589d5016a 0x3fe085894e80fb 0x242431d85971312) (w 0x3fc45e417184ca 0x5c41fa40ff8762 0x1f454e83070802 0x5c60bb894913aa))))) (q (q (q (q (w 0x1124101c37713a5 0x252403e832b0652 0x99407f817102ee 0x1f42008a9d060e) (w 0x1f60bb894913aa 0x3fe148836d130d 0x257c0b1c1d902c5 0x3ec08a85b10cee)) (q (w 0x10f20b8c423016a 0x255c499817107b2 0x5de03e800d12aa 0x215c61684e7029d) (w 0x2241e681d910aa 0x1a5433b895f04ca 0x2d407d8113022a 0x108c39e414f8846))) (q (q (w 0xa441f1432b801a 0x340b88177087a 0x1f44ab89551266 0xf661e6867682ef) (w 0x29341f1c60f052d 0x255c4aa893302ee 0x198203ec0b500fa 0x43c3264177905e)) (q (w 0x20457c44098216 0x3ec4c44437915a 0x1dbc4178754890f 0x12be2a384e91666) (w 0x1a7c255848111a5 0x12bc45e82650d42 0x21dc05c815089c3 0x37c0268ac10772)))) (q (q (q (w 0x21c56c44eb816a 0x197c0ec8343027e 0x2d407d81150cfe 0x21e06f86ff08a2) (w 0x1d443b681770d3d 0x74421b87ec82ef 0x37c05a82790276 0x10de04a8a7c8687)) (q (w 0x152621c84fb816a 0x1932270c40709c1 0x18ac13285970f42 0x12ac25784ff10fa) (w 0x2b043c0858c895f 0x199c378844115d6 0xd0c25787730d0e 0x5de05a81770902))) (q (q (w 0x1a843b884e10ea5 0x2a442a4817782ee 0x3ec08981150872 0x245a1a1c0b500fa) (w 0x12be05a8095152a 0x1f427d83d5094e 0x13862048176894f 0x2d407a85350665)) (q (w 0x14d402484e08a6b 0x2d421e8a9d071e 0x113c03e8a8f0686 0xea43344549894e) (w 0x5de27081770753 0x13862808be50a05 0x1a0c343881f0d01 0x198453286508ae3)))))) (q (q (q (q (q (w 0x9443a1857115d6 0x2d43bb817704e2 0x3dc1dc87d282ef 0x5da2b8c3d5016a) (w 0x18ac31085971156 0x1242278a8f09c2 0x15241e384eb0ae2 0x1f4253844f151e)) (q (w 0x22920bbc343016a 0x1eea253c4fb076e 0x260c25385f3181a 0xa4c3b38b0114fe) (w 0x5de03e834302ee 0x2ccc33388bf0c99 0x17c36180268687 0x45402483350772))) (q (q (w 0x2544854027816a 0x2d449282e70773 0x1bbc1d386f0894f 0x3ec1248b0b04a2) (w 0x10f45fb80b90eee 0x7cc01480490952 0xb9c19984a10336 0xe9e548844d016a)) (q (w 0x129c1d383b90169 0x1ddc2e443a789f6 0x1a743a787630ece 0x44c1d38877022a) (w 0xf0403b80f301f6 0xee605a84fb012a 0x9c40da813b1131 0x1402253c5970ad2)))) (q (q (q (w 0x137c27384a70c56 0x89457680ad00ea 0x66a253c777016a 0xedc253844d15da) (w 0xcc40148049122e 0x196c2b8892516e2 0xee42578439078e 0x2d413c807d02ee)) (q (w 0x165c57544a781be 0x9c474865f0c56 0x4ac149867f1602 0x5dc1dc83c7094e) (w 0x24cc256402780fa 0x110451b4177804e 0x1d8c5d286210702 0x297c60087910f76))) (q (q (w 0x1d9c5038baf0776 0x4ac149845d1602 0x4b422d812708c2 0xc541ed85550b32) (w 0xee605a80d50732 0x24cc0bb881d1169 0x9e03e80270772 0x4e009813702ad)) (q (w 0x2d41fe80ef0665 0x55e1bc87fc81df 0x2d449982a507c5 0x9c006802d00fa) (w 0x24f403983fa82ef 0x250c05d804d10ee 0xb403e80b501be 0x49c22d8027001a))))) (q (q (q (q (w 0xb7a1dcc17708ba 0xb7e20083f3114a 0xe6a1ddc1570169 0x1d8c5d287bb0882) (w 0x275c24082df0776 0x281c3af83b90eb6 0x5dc22d82930ece 0x1f4013800d005a)) (q (w 0x1cec20f8754804f 0x25541eb85e680fb 0x4c36e4177804e 0x1c7436584ff059e) (w 0x18e4433879b1152 0x7642c785910b26 0x1f6c4c482650936 0x44c08a8307129e))) (q (q (w 0x37c4a680b501f6 0xf5c27d40138902 0x234c0f983fe859f 0xbb416783b1089a) (w 0x1204009843d0802 0xa2c4ea81771886 0x9c4aa83d70572 0xaac1d389828027)) (q (w 0xa3c145800d07ae 0x4e009802d004e 0x3b20bbc1d91891 0x9c1eb80130866) (w 0x3b600980b510fe 0x9e20b8c1710019 0x2d406f800d029e 0x1a5c2118694829f)))) (q (q (q (w 0xcac0a78170859f 0x53e076823101da 0x140a0b8c10b071d 0x219c3cd8513138e) (w 0x13c4279858f0b22 0xf3408588551312 0x108c38e86cb071e 0x105416783a3001a)) (q (w 0x3b4195814f0802 0x4c05a81570026 0x1d24211873a8463 0x9940b888bc85bf) (w 0x4c2008415059e 0xfea0b8c0ed09d2 0x1c2c05e839b91c2 0x3413c842311ce))) (q (q (w 0x37c11882df02e2 0xcac0a78013016a 0x30b43a2414f81da 0x1a5c0b1869e82e3) (w 0x2d408980fb04ca 0x45408982650c9a 0x7646174231816a 0x45407d86670eda)) (q (w 0x10cc0ab43a7816a 0x2b9a0abc0b50026 0x2d406f82ad1582 0x2cca1dcc14f004e) (w 0x8c442a814102c6 0x45408980fb079a 0x9942db4141816a 0x1a14210866882c7)))))))) (q (q (q (q (q (w 0x44c07d81410d06 0x113c1dc83a7016a 0x10cc07782eb02ae 0x3b40a78013001a) (w 0x24dc2738b1281df 0x16443cd800d01e6 0x3b41c7840904ee 0xfec3bb841501de)) (q (w 0x4c56080bb06f2 0x9c15683350092 0x17320a0c14f016a 0x5040098027051a) (w 0x5041758aa28283 0x5060a78013016a 0xab41dc8973089d 0x5040a78013004e))) (q (q (w 0x1024575834282af 0x18ac29a85970092 0x55c22684e1140e 0xa2c05a800d079a) (w 0x3bc076814f004e 0x4c20a84010282 0x2ec1cd4027871e 0x3bc00980b5004e)) (q (w 0x9e57987748027 0x37c37c84230ded 0x19dc21186788093 0x1c5c5e7871a81db) (w 0xce40bb40ef8d22 0x10bc00941418026 0x7642968aea829f 0x58a0abc0130672)))) (q (q (q (w 0x29a45a241638216 0x4c05a81570fb6 0x4c21a894912aa 0x5de1fa89d5129e) (w 0x8c64aa80950169 0x2e240ab81410ed1 0x4c19c81d91432 0xe6e49484fa8687)) (q (w 0x5dc1d3c013068e 0x1d9c0ab865e8773 0x5dc1a783b90ebe 0x19fc1d343b98026) (w 0xd0a1d3c1770772 0xf7c4584343821e 0x199459986610622 0xd0c331865d0cce))) (q (q (w 0xe9c2278a8f069e 0x231a1dcc01302ee 0x1204274831107ba 0x1a0433d86830d0a) (w 0x113c54783390d0e 0x5dc1d383b90026 0x20620bbc02d001a 0x14ca188c0130672)) (q (w 0x4c5ee83731266 0xc0417743a782ee 0x55c34242ef87fa 0x22fa1dcc6650ede) (w 0x102421283b909d2 0x104420a8b45071e 0xe9c0bb80130802 0x5dc17780128773))))) (q (q (q (w 0xeee086864285df 0x4c1dc83750a65 0x109c1a143b982ee 0xe8c040838f10b2) (w 0xb0c40b8667021a 0x24cc5a286a5059a 0x4c2188411082a 0xd0e06f870702ee)) (q (w 0x23ac0868b450ccd 0xd9c04f80b10d4a 0x1c6c0f4853305de 0x1dcc0bb8013016a) (w 0x113c1a180df0e0e 0xbba1c7c3a70772 0x2d41a1838f017a 0xee41d3844f02ee))) (q (w 0x2d408a887e8687 0xd0c147829306aa 0x4a147c1770026 0xd9c49f4343907e) (w 0xd2c1a382971252 0xa3c0bb83430026 0x687 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425616602537183590800769030),(6,1753174),(9,1704031),(10,62871522110316105037914252),(12,1914089222441812010),(18,66498447071048940483936400),(19,601708682971479263127449272524),(22,14630510679),(24,1711436585663029308),(25,11677712430),(26,11142049619144025038865),(31,14942159963120948469775),(34,193138595101796550231355113478),(36,117661569376310),(47,7674741838959682371724),(48,1040434330542137503),(52,990895282853224588),(62,1089990970416447583),(67,69216943488453898792517710),(85,222849156487367541195838406662),(90,1294431),(97,1094477526137757862),(103,6775131975356348764950071230414920),(104,1040418382992457758),(105,127558852821031),(109,134156727836850),(111,1499231),(112,166029410222094),(118,117661569376280),(119,14020579440597115043898),(126,86871888756769),(127,8966171583096624423118),(129,8486484108109022879815),(132,118210050850999),(144,14905419600110310195234),(160,56631224434705),(161,10847144907794660253702),(167,1810527),(168,8634112156677162000526),(171,563008783668944913),(177,563013732343717913),(183,126458401571015),(184,69521130762102329940770848),(187,15705260127),(188,19949416053143706691256326),(189,8458366497383650343857979038072858),(190,10994736881380184383498),(197,12550840477),(198,96768768655375),(203,1026919682966642856),(205,1058470170803519662),(207,129207784317098),(208,544750745893543643508466991252),(210,8523413685532976595112),(213,37782400260703023943385119),(223,792729752825872427),(230,202317387653161),(245,133605428519099),(246,34458075451054643992690728),(247,1378164162030895155),(248,8412557571359201657000),(249,129207784677578),(257,8966153566498823192776),(261,130870500135855655234215956),(263,103915862720668),(264,1058466322915647630),(272,16624574905800796888285198),(274,133604085973038),(275,1040432681274720431),(279,129207784546474),(280,119860593090655),(288,423370803921633306),(301,1612345298024587311),(316,12215115830),(324,70730683775565250262589585),(327,128657290543199),(338,14698537165),(339,12027736546106405347334),(340,12766097270135124099163),(349,117570471175457090184601610),(355,226507784413232),(359,963883580424708124),(363,71032915316044996990574763),(366,12765628834200420605963),(367,1089988771393192031),(368,4280068011299847987225),(369,6775141880085588885621298107613254),(375,1053963272909439071),(378,170435509936178),(386,12322888959833724805134),(387,981897978934190108),(389,1067478470241165512),(392,3800470684178143633425),(395,1878069771875614780),(396,1657384043480326221),(397,96768768688167),(400,563001634427625504),(404,8966176091094768132296),(405,117661569613919),(417,128658163032159),(422,1026937277300465809),(430,57491443542417847953778846112267059206),(432,30226650790621784098570312),(433,1522279351986061395),(434,1522279352254496851),(440,1094498966547349654),(451,963870386419064855),(453,2515308503280075520234416035397666),(454,986391685037818015),(458,113813010899089),(461,1094500068206674015),(464,8966158060200966676649),(468,85771570913304),(472,1089990970416472159),(477,4612167947571941318673),(479,972895731106103367),(489,127005942538415),(492,113255671062606),(499,175930249535535),(507,73148055794894958380687385),(516,85771570913305),(518,247616118703174372530829410332),(526,827014676888993628745944915982),(532,127008761110703),(533,15368200221),(539,133605160050847),(545,194620672491619),(546,194621209362531),(547,194621209395299),(549,15705358563),(550,16242229475),(551,16242262243),(568,13208332681419566997542),(577,2150183021712667094620374800023562),(579,175932665995293),(582,15638003880),(600,1657381842778980369),(603,3948026603128125538351),(604,15906717868),(605,15906472108),(606,788217906391629969),(608,13873626950668336824372),(618,127005875363939),(634,4243233078744483184682),(636,16443408564),(637,133605160050783),(642,206715971493976),(645,1094493471136932041),(650,3539038),(651,1751936541212622854),(652,133605831172279),(653,1769950939722104838),(654,1540348726613663766),(655,14315123789751604543522),(656,282280554242613596177798856738),(657,1823994135250550790),(658,1842008533760032774),(659,15089887040847405711394),(660,86869271273502),(661,231459210584102),(663,3514655),(664,3547451),(667,51680335159311),(668,3383583),(670,2744607),(671,247615514129584102423453556770),(672,3547423),(673,14499591230488700059682),(674,101167352111273),(675,133051376902172),(677,487301631484064890391735115939970007236679),(678,133606032556210),(679,3186983),(683,3186987),(684,34456821090472030252384262),(685,810742502202261534),(686,3350827),(687,2213825487468602114080),(690,2482270),(692,3547439),(693,3186995),(694,6973711533059362496566),(695,842272098311438490),(697,3187015),(698,3383607),(699,16309305563),(702,2810167),(703,14765744330),(704,927827293534535741),(705,423371354281492506),(706,108202661326189092844003375),(707,1825612478804273427332050008104975),(708,8707921672962785788108),(709,16443482301),(714,3468204076233776087054),(715,3547457),(717,93702598165046504173453352),(718,14647165200672710262850),(719,355810211233259542),(720,175930249535520),(721,14942313105852063088706),(722,15052993570294320398402),(723,3318091),(724,1842027226665984034),(725,10551929453568162258970),(727,129207784661199),(729,396364600662482975),(730,32040297801471359153422342),(732,3481935),(733,3514703),(735,788225053955334286),(736,14942313108601580388418),(737,7600878300365559554063),(741,3449175),(743,23019192408),(745,127558851551271),(746,309517352055422027111600873532),(747,2842911),(749,3514715),(752,1044962122311065775),(753,65289927300507802853957782),(754,14430118089),(755,127008090284233),(756,37783211930970660580843549),(760,120960977617053),(763,10551893412126692425745),(764,86867257516055),(766,86441664446142054620454934),(767,3416427),(769,3481963),(771,27506272499040244306853919),(773,86441406191725022686732313),(775,120960977641631),(776,175925820129309),(778,2914855805465093472273),(779,1666400589322010674),(780,3449203),(781,51509653890049695051188111275354030114),(783,481935743771099215),(787,126457998663854),(790,1053945129088696474),(791,128657021952174),(793,16617195862012337906097615701350277143),(794,2629726),(798,927840490828922958),(799,12765845008632473411666),(800,3121246),(802,423388948615282714),(803,4243215057748501389391),(804,563008783602286640),(870,51681073422368),(878,37783248892002355976142882),(880,133603280773274),(883,8966176092744169619654),(885,12617998506),(886,133603280773277),(929,103366643671197),(933,3800452647788931833870),(954,1094495120471548102),(956,196819561537603),(957,196819561537571),(958,247605539200129040543652315146),(959,113813011112078),(961,522480785271013458),(963,2629919),(964,4243174508307478405146),(965,51681073430560),(966,10551947470165694996502),(967,12617998487),(969,202317388120111),(971,29058531360),(972,102816283074587),(973,3449209),(974,63778923020336),(975,8357145076112252484184859155595298),(977,1094503917638443206),(978,133605092802743),(979,3383599),(980,3506270),(981,2842718),(982,423355959239458838),(983,423355959239426062),(984,6308626464),(985,3383390),(986,6980091992),(988,981897980947456058),(990,3481959),(991,1035928531555958934),(992,63778587394136),(993,1040450275608510671),(994,15369650290),(995,1058466873409683663),(996,7785480286),(997,1040456873416392902),(998,1094495670428688586),(1000,8523422700980246069390),(1001,8412692695292820635790),(1002,3023183),(1003,56631157719088),(1004,27649245216),(1005,981897978128883728),(1007,7785398360),(1008,1035945575932575886),(1009,1058448728514674830),(1010,11142297321521979711530),(1011,133605830910135),(1012,12617969311018801094687),(1013,1094478076094898346),(1014,21475221536),(1015,21475328041),(1016,129207314784410),(1017,1089970077414260850),(1018,8670739917045080899614),(1019,134704738787513),(1020,108205613165563492789141574),(1021,932341891634348191),(1023,10551947470165694996494),(1024,1040455770481934478),(1025,1040440377856114857),(1026,11142315338119512449038),(1027,113812742217870),(1028,96217938968721),(1029,968374535870169230),(1030,133605831188693),(1031,175930249535536),(1032,102260554784826),(1034,1711436585125765173),(1037,96218006151313),(1038,8412701705241391390923),(1040,2629947),(1041,247613398288011824690650169360),(1042,932341340871843994),(1043,122407096840658888262115334),(1044,1053962165746786371),(1045,3449143),(1046,806196014372839450),(1049,3383643),(1050,3416379),(1051,86322065391674),(1052,309517956149306867213540851746),(1053,842261101920100502),(1055,1026942225773895887),(1056,1040449725382910154),(1057,3440734),(1058,1058470169796755610),(1059,8043744286519219970071),(1060,3481903),(1061,8634058125027915120782),(1062,125358554357967),(1065,1094503917571096746),(1066,63777580482592),(1069,777500098112323837167787278395),(1070,15638077608),(1071,15089999657227509891106),(1072,6863008500583537827867),(1073,66498483964537087903039633),(1074,1040432131183337622),(1075,3416445),(1076,963869287847886934),(1077,14315123807345938333762),(1078,98967590600828),(1079,16309330098),(1080,120411020517559),(1081,8670811988390934077609),(1082,1062978718233223343),(1083,932341340804694166),(1084,103366643630131),(1085,1094504467595583658),(1087,120410952958111),(1088,120408805474463),(1089,100059652210717),(1090,3416411),(1091,1094503917571162290),(1092,1896072624640409638),(1093,1445719259778662482),(1094,127008761389254),(1097,96218677297201),(1098,1040432130981970062),(1099,10469482555),(1101,28412671562697808095133713),(1102,128653330300989),(1103,196819494158374),(1104,8633787858466026315806),(1105,8929278060856559296542),(1106,16309330130),(1107,118761685950614),(1108,3481969),(1109,3383659),(1113,3383667),(1115,1053962723422486682),(1116,103366643867802),(1118,563013731270230048),(1119,563013731270000669),(1120,8486484158686758821927),(1121,6308618272),(1125,103366643761203),(1127,102816753819802),(1130,2213875028714173235226),(1131,270248416590954522),(1132,247613398103517356855681695750),(1133,2028404386284037923462673126735878),(1134,3416435),(1135,1053944579131490446),(1136,116009215451290),(1137,13208332681418425950255),(1138,3837386676579804241942),(1139,4612203984617176784951),(1140,25233776728),(1142,1058448728581857422),(1143,32342234076958386618097693),(1144,13651108582383788974135),(1145,120410953302203),(1147,103915594293390),(1148,96218677321870),(1149,11585073225236054728730),(1150,120960977658043),(1151,1094498966815842487),(1152,108202698242195238399959087),(1153,113257550340174),(1155,1058466323049865370),(1156,1711436585058926652),(1158,1035946125889749142),(1160,1094495120404332698),(1161,1657393389530382384),(1162,3449191),(1163,119307683184790),(1165,1040455773099507878),(1166,1026942225773961431),(1167,133605831114962),(1168,8412710711340798935190),(1172,125358889951436),(1173,1515693),(1176,134706080940236),(1177,125359158419656),(1178,8486430115490425069607),(1179,206715971362841),(1180,1693422187086274585),(1181,102816619479190),(1184,1914089222441615402),(1185,8560329705972183711912),(1186,579425459663930110099156361358),(1187,1035928531287408799),(1188,125908712800351),(1189,247615514018881117783834509318),(1190,981897980679020598),(1191,119860592631832),(1192,15533252941954410799142),(1193,1094477526070509718),(1194,119861130412127),(1195,125908444364895),(1196,1094477526070542490),(1197,599233709697994210938191503560),(1198,1053959974374162527),(1199,963883579619401744),(1200,963883581632667694),(1201,1094503917571063974),(1202,1094503917638443174),(1203,563013731001786400),(1204,8486484121854260568154),(1205,87421510361230),(1206,1094495120471548054),(1207,133605831123122),(1208,1094498968963555482),(1209,1058466322915647686),(1210,118210050842790),(1211,10551929440923711389721),(1212,1094498968359362743),(1213,133056142303399),(1214,2028466291749516060052333485178886),(1215,68727195025496),(1216,23879015370781403396653070),(1217,8634058125577939419334),(1219,8634067138824709456076),(1220,175930249314333),(1221,986391685037965471),(1222,1630371791766306890),(1223,1094503917571113162),(1224,8117288055794293751948),(1225,86441664356061815668711446),(1227,25234710632),(1228,24696946729),(1229,1099011914909311159),(1230,175930249486368),(1231,134156727762995),(1233,102815746965565),(1234,7708107968795399030618547114442786),(1235,3468397745861227175958),(1236,3407966),(1237,563013732344250460),(1238,61057653792546199668441134),(1240,1396163716932059167),(1241,6973711525362110013470),(1242,12618090910408166268998),(1244,8486470664938361307336),(1245,3473502),(1246,2028456387322359838346025126608906),(1247,563008784273490000),(1248,118761685926067),(1249,87421510402081),(1250,3514711),(1251,37782953726089375183700002),(1252,13873608936818911715376),(1253,3547447),(1254,51680737902614),(1255,423386197420032025),(1258,119860592869471),(1259,8486466158589753508040),(1260,1053955570891857998),(1261,196819494387782),(1262,14161477815),(1263,127008761110694),(1264,111829881506892948957519927),(1265,423371354281426970),(1266,104576695564619044209549341),(1267,12765561280205473407007),(1268,120960976511003),(1270,8412701699742960402574),(1271,1094478076094898330),(1273,1914087023150121030),(1274,1040428282691272873),(1275,1526756559844098054),(1276,1099011915446182062),(1278,8523422699330979070151),(1280,127000640020519),(1281,16376553698),(1282,133603012305055),(1283,1058470171944542412),(1286,2941275),(1287,108203104088588605979025455),(1288,6308724768),(1289,563001634427633696),(1291,1693482118187745386),(1294,103366642786331),(1295,1693479916211699770),(1297,25233883177),(1298,1711436585595920476),(1299,14497276102),(1300,1666456668710273139),(1301,8375664084311025746090),(1302,8966176092744169717970),(1303,1094504467595583690),(1304,21476384800),(1305,12322848430735546228806),(1306,916177787583101432530488442964),(1308,118207567044679),(1309,1630361895557636173),(1310,69823878770938177635631308),(1311,127008761258150),(1312,16443408573),(1313,73450951463264434129682638),(1314,86446239720618523787264014),(1315,133603213525146),(1316,4612212995665527406632),(1319,932346290217803935),(1320,932332544577454225),(1321,175930249535529),(1322,7600896314764337471503),(1323,14021219025409400537148),(1324,1657393389329047629),(1325,1360181098931675150),(1326,118761685901513),(1327,1044962122311327951),(1328,8486479672687237652682),(1329,1058466323519676623),(1331,128656685768782),(1333,1040445877025063113),(1334,1711436585595797564),(1335,6912983128),(1336,10551929453568162258958),(1337,127006881923177),(1338,133605160050871),(1339,133605361270971),(1341,1058460275534569670),(1342,133605160050838),(1344,86441553801713007995387935),(1345,113812741644303),(1346,134156727582907),(1347,133056342769752),(1350,133605428519069),(1351,127008761372879),(1352,127008090284239),(1354,127008023109787),(1355,12618090910408166268950),(1356,117659958714422),(1357,563013181245980704),(1358,125359158263965),(1360,6862891425689085116448),(1362,102816485294234),(1363,14020579451587936239676),(1365,1058448728716075162),(1366,1666400589322141778),(1367,1693479915943034934),(1369,117659958239255),(1370,1058449279075868826),(1371,1094503917571219669),(1372,1035927981598785678),(1373,1044962122311000233),(1374,87421711761550),(1375,8523418197380820164758),(1377,8670987648019868377263),(1379,16443408553),(1380,1896072624640639014),(1381,981886981669904411),(1382,114363102445643),(1383,134156727763095),(1384,8966144560948835467414),(1385,2176963526166969524246),(1386,103366643630231),(1387,846779544954421390),(1388,247724370334842902),(1390,1094498968963571890),(1391,1040432681274695830),(1394,16443449524),(1395,1040455772025569454),(1396,1441184319573041169),(1398,118210050654367),(1399,1040450824827379878),(1400,117651435413527),(1402,8523413693780991590574),(1403,166029410254886),(1405,1878064824006098994),(1406,423364756406353958),(1407,1396179110363324454),(1408,125908511481958),(1409,8412692696942356586638),(1410,1711489362825142332),(1411,1053944575707963435),(1412,206716575572072),(1415,1040450275608486038),(1416,127008760971335),(1417,16376553623),(1418,87971601801358),(1419,1053910488633172043),(1420,119852807954519),(1421,842269349196808334),(1423,1657393389530570800),(1425,12322906976431257542726),(1426,118208238706845),(1427,1094501167718318230),(1429,986391685037899935),(1432,563013732277141596),(1433,133050571595792),(1434,114856882069391936083296316),(1435,8486321992267675230262),(1436,2028466291749516073564784185065478),(1437,1058470170803527855),(1438,127008962691278),(1440,121510666248348),(1441,1053929182612791326),(1442,125358554357905),(1443,202317388111920),(1444,202317388111919),(1447,409871001766641678),(1448,8043492043707663343646),(1449,12765628834750780792858),(1450,990912328639144093),(1451,8486430102296889712670),(1452,1094503917571219657),(1453,118761685475478),(1454,1058472916629209118),(1455,117660227149882),(1456,128104850071694),(1457,968376736504078478),(1458,70730646931632093518160014),(1459,8634098642579275219111),(1460,702629717698109467),(1461,133605830852786),(1462,837769590141607959),(1463,1058466322848276625),(1465,13208386729564038815782),(1466,8670996655768945770638),(1468,8043618171438351753274),(1469,96768767614991),(1470,224308023345251),(1471,8671001163217602461900),(1472,1035941172315086919),(1473,100616052662429),(1474,133602945056927),(1475,127008760987814),(1476,15436054633),(1478,126458199326809),(1479,1067482319471222954),(1480,133056342933609),(1481,128658296356969),(1483,13355924648408021327914),(1484,129205234262191),(1485,13651113095330339184727),(1486,86867391995934),(1487,1026942225639727261),(1489,15368888435),(1491,1089970077414260853),(1492,124806650757288),(1493,1089984369185931345),(1494,25233883239),(1495,1099011914909573335),(1496,990912328102273181),(1497,102816283967639),(1498,247613398103517356856889974818),(1499,842269899086995622),(1501,1040432131183337627),(1503,118209849516210),(1504,981871589849776161),(1505,563013181648896060),(1506,601692660903777071975251804186),(1507,6937153602757642903437406078885910),(1508,62476251390326538038186455142729318434),(1509,128657222615129),(1510,1396179110363324438),(1511,1711436585058926621),(1514,963872585442344983),(1515,1878060425422651434),(1516,1035926881885814886),(1517,896331460222980056011221336171),(1519,1396163716931960863),(1520,8966176069101918019757),(1521,16443449529),(1523,175925887361056),(1524,1396146124410445865),(1525,7852679192),(1526,134156727550135),(1528,1441280530733031472),(1529,126454441230369),(1530,1099011913835569335),(1531,14497276083),(1532,4612167955269865046033),(1534,129207784399023),(1537,8412557569709665771688),(1538,133605092688055),(1539,846779545021571226),(1540,824246153520562321),(1541,1035946124346056878),(1545,116010759012502),(1547,1099011914171326642),(1548,1040432131183337631),(1549,27649343520),(1550,73450582312183786793984172),(1552,6937183316948720518830955654995990),(1553,203417369329699),(1554,16309305499),(1555,109412029908202684592807978),(1556,87421711728782),(1561,113254932422687),(1562,68915671633582329186009230),(1571,197370726645808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13407a80bd02a1 0x110404383110dd2 0x2ebc3f98a5f0eb6 0x117437f875f0cbe) (w 0x116c09384610256 0xc541a78343025a 0x4c05a80df051e 0x1c2a043c39902ee)) (q (w 0xeec4af415191ce 0x239c16f80ff168a 0x1240bb80130672 0x1c2c043895712ba) (w 0x2c400682cf0846 0x5dc05a82ef017a 0x21c1958087029e 0x3fe30780b4810f))) (q (q (w 0xa5c32f81570cfd 0xd2c1a7834701fe 0x183c42640ff8026 0x4c07f875f02af) (w 0x53c0bb80b5010e 0x4c3b3815681ff 0x2d4043814f02ee 0x108c0a8408781fe)) (q (w 0x124195800d05be 0x10d427d895481ff 0xd8430b41518026 0xf4422b840b1166) (w 0xfdc0b18aa10b1a 0xb4183810b1312 0x1f40f483b113aa 0x55e3dc80df129a)))) (q (q (q (w 0x2a6c5a2810f0fb5 0x255400983c707aa 0x27c4c841639292 0x43c0ec830d11aa) (w 0x253c00987db06aa 0x1ea0bbc0b50226 0xdac0568bf700fe 0x17940bb8b450462)) (q (w 0x2d412c815702c6 0x25244aa89d50026 0x253c0a8807d03d2 0x1ee406f894d029e) (w 0xba4452839a80f7 0x1f604387cd06e6 0x137422488e90e6d 0x16440f084e70f36))) (q (q (w 0x42c4c48ad312ce 0x1240448423010e 0xcac54682cf079a 0x1f400684230e16) (w 0x1f4076814f00f6 0x21fa024c07b029e 0x37e00980b50876 0x126024807b01fe)) (q (w 0x7643d1814102e1 0x257c16682c3021e 0x3b41b68b45052e 0x53c03e83fb12ae) (w 0x2d40a880bd0fe2 0x1ee04380490026 0x4c4aa843b15d9 0x14a03ec049016a))))) (q (q (q (q (w 0x255c1278b45030a 0x3cc07a809500e2 0x2f400984310822 0x258207fc087016a) (w 0x93c0b581850c2a 0x22cc397861703c2 0x121c42a858d079a 0x454167895f04ca)) (q (w 0x21c05a80fb0226 0xcac16f88e109d2 0xfec1ab80df01da 0x1ec03e80bd01fe) (w 0x178a024c049016a 0x2d421a843b012a 0x124016800d0026 0x116c499857e805b))) (q (q (w 0x21c01682eb140e 0x4c024834b068e 0xb614085b48027 0x1a42024c4090751) (w 0x1eca03dc6730216 0x2d4c3ab407d8026 0x1d5a043c7710e7a 0x24243a940b596d2)) (q (w 0x1bfc041867e81bf 0x4c05483ec81db 0x764041889a81ff 0x3ec08b86730caa) (w 0xd5c30f41418026 0x54604f8b52829f 0x1eaa0abc6350b41 0x5c65a981638026)))) (q (q (q (w 0x5de33d810b0d31 0x19fa118c1050cd1 0x8e4484428f820a 0x176c318849716a6) (w 0x26ec3d487b30c06 0xb0e16c80130956 0x2f12166c25901bd 0x106a167c013105a)) (q (w 0x290c224830f101a 0xbbe22d8b7e85bf 0x55a183c0131425 0x96416741578026) (w 0x15940db430d8152 0x21a0dbc0130276 0x96455343118f56 0xd0e0ec86628657))) (q (q (w 0xcac21b82c30d79 0x4c20089a910ce 0xd2e4528a3c8657 0x192a1aac0130ba9) (w 0xe3e0838361820a 0xc36200830d0655 0xcae54e82b91349 0x100418686410599)) (q (w 0x294167430d8026 0xcac34a42cf84be 0x26a4167859710ce 0x1c7439984010a2a) (w 0x4c12c87350d96 0x2d0416f8202859f 0x20e2195c30d0407 0x1c9c3698a9d0572)))))) (q (q (q (q (q (w 0x111c4ed439b8eb6 0x2694293829d0bde 0xe6c240877b0ef2 0x12d422b840114a6) (w 0x12a427984f11486 0x133420085130a22 0x219c28a8597091e 0x4c42189151352)) (q (w 0x28b4154898e8737 0x9641cd42a98026 0xb3e195830d059e 0xcae14c843f13b5) (w 0x1d442d3829d05c5 0x12d42798a430242 0x1444143833d0952 0x16ec52989a50a26))) (q (q (w 0x26a43d4859710ce 0x1c8424784010a2a 0x96439886cf0e9a 0xa1e167830d0026) (w 0x100416f80b50621 0x1dc205ac013050e 0x26a430f88850552 0xd5c14ec0130ece)) (q (w 0x2d420b84190696 0xa1c3ab873d0802 0x7cc19583bc816b 0x279c043835705a6) (w 0x10dc36080a901fe 0x26a44218885122a 0x4c3b687570802 0x8c2043c287016a)))) (q (q (q (w 0x10b404340b58202 0x3fe16c898c810f 0x1dc4225814f123d 0x1ac408386588463) (w 0x49c22e8942850f 0x74413842cf88b6 0x11241578ae685c7 0xc464ed86ba861b)) (q (w 0x1cd4452814f0ebd 0xcae21f80fe829f 0xd5c1cdc8ab123e 0x99407783550c62) (w 0x1c2c38b871b0d22 0xe8e0098a1081df 0x2d4335810b0d11 0xea62c0873c874f))) (q (q (w 0x9943b888ef0d81 0x2f5c4d443b18026 0x1a9435082d90956 0x1bac0b583a90762) (w 0x4c20083a304a2 0x100404380ef15da 0x2bb41d343b18866 0x21c07784330762)) (q (w 0x190455340ef8802 0x11cc15a43b18026 0xe4c5678920856b 0x3bc14a82910712) (w 0xee61c489b881df 0x3be216820301dd 0x37a101c10b0cf5 0x99420080df8c82))))) (q (q (q (q (w 0x4c07787570d32 0x89410186cc8777 0x106c187830310ea 0x9941dd82df0772) (w 0x3bc3ab870f0d32 0x3be0098b41010e 0x92c12481f71805 0x80e04b822c83ef)) (q (w 0xefa112c2010c59 0x2cc4f742df86ae 0x14344cc8a48861f 0x22a4301863101fe) (w 0xfac13185d91066 0x4c25582d906aa 0x10645cf834a8773 0xee41ab834b882e))) (q (q (w 0x1c4c38587170e36 0x18fa1ddc4630802 0x9444d48249110a 0x26921dfc0130762) (w 0x219c2c683ed0f32 0x1d744d487b3110a 0xa7430f87290daa 0x136454e82b9077e)) (q (w 0x106420b840108b6 0xbd21eec01306ae 0x210c0f08a3f1056 0x1cd437b83bf153a) (w 0x2a7217ac0130802 0x1d7a1dfc42d0bce 0xbd414e83bf0772 0x116c1ee834a853b)))) (q (q (q (w 0x118c200829c85eb 0xbd448f83570832 0x162c187429d882e 0xeec17a829d1336) (w 0x125214ec08701de 0xbd639e873913b2 0xa743a783770695 0x187c38b429d81de)) (q (w 0x1bb4187c4010e16 0x112c406891f06ae 0xd2e04380ef053a 0x144c28886d50db9) (w 0x219c30f82b902a6 0x8c44148a9d025e 0x9a40a789a90762 0xd5c200825104ce))) (q (q (w 0x4c225880d123e 0x247c1ab830f0696 0x21c14e844b101a 0x94406f414f81de) (w 0x1d5c37680130802 0x3bc043814f0e1e 0x16a452c85a481bf 0x13c42848481168e)) (q (w 0x269450f87150412 0x163430486210552 0x26a43d9888510ce 0x1c2438886c70e26) (w 0x2a7415c80130e36 0x3bc20084170832 0x21c38580df0e26 0x9cc12886ea829f))))))) (q (q (q (q (q (q (w 0x1bb40638a468463 0x31e06f818501de 0xc34194429d829e 0x2722154c449059e) (w 0x96c5f9430f8902 0x230c17681f3087e 0x4c421891501be 0x1c0418789a483e7)) (q (w 0x1c1c37a86c50dfa 0x106420081d103e6 0x219c0198a9d0572 0x1884304858d1352) (w 0x37c14e82a90f66 0x2e7c21b801301de 0x106406f82ef01de 0x2e7c53a41f381de))) (q (q (w 0x7cc0fe886f04b7 0x2fd20a7c14f01de 0x210a0f9c3890726 0x1d4409d848112a2) (w 0x2a74063830d0dca 0x1c3c3a780df01de 0x4c0a786fb010e 0x3bc3a7825a810f)) (q (w 0x230a043c14f010e 0x10ac34e40c78026 0x3be07d8aec81bf 0x1af20a7c0130c89) (w 0x78446b425b96a2 0x39214ec14b045a 0x4c07440e58026 0xaa600983ac81d3)))) (q (q (q (w 0x3aa073c01301cd 0x4c1f740eb8026 0xc3600983ea85df 0xed2187c0130765) (w 0x4c1d743298026 0xe2600983f08697 0xc92191c0130645 0x4c18f43258026)) (q (w 0xc9e0098326863f 0x16521c9c0130f5d 0x4c4bf43ad8026 0xec60098992875f) (w 0x273a1d9c0131399 0x4c2f443b58026 0xeee00987de8773 0x14521eec0130f91))) (q (q (w 0x4c42143df8026 0xfae00989a887c7 0x26ea1f6c0130f51 0x4c06743ef8026) (w 0xb8600982e0819f 0x1eb2120c0130481 0x4c51943f18026 0xce009803287e7)) (q (w 0x1e0a1fac013137d 0x4c3e043f78026 0x102e00989aa87ff 0x160a20bc0131785) (w 0x4c5e2441b8026 0x108600987b0883f 0x12da211c01317f1 0x4c32444258026))))) (q (q (q (q (w 0xc860098320884f 0x5ea215c0130f15 0x4c27a417b8026 0x10ce0098afc8863) (w 0x14da21dc0130e95 0x4c4f144878026 0x6ae00981aa8937 0x1e22253c0130d99)) (q (w 0x4c53744ad8026 0x12d60098a86895f 0x2f1a25bc0131661 0x4c3da44e18026) (w 0x13d6009851c89d7 0x1f5a27dc0131841 0x4c4d345158026 0x4e00985fc8a3b))) (q (q (w 0xca296c09f0711 0x271418745338382 0x2acc1c386aa8a6b 0x14de0e18032870f) (w 0x107616c841d0e8d 0x229a2a4c03701d1 0x10c1924555812e 0x15160b085448acb)) (q (w 0x148c090825304e1 0x4cc09c816d02e6 0x165c2b481b50366 0x196064806482db) (w 0x3ac0b9c54107bd 0x1f42cb879e8ae3 0xfaa2bcc25907be 0x165c1ef458190ce)))) (q (q (q (w 0x1c6412887428b07 0x160c3b9880f04e2 0x74440d80328b27 0x42c35180fb0b26) (w 0x41435f810f0cca 0x61447c45938d0a 0x16660ba82408b2b 0xb2e16582c512e5)) (q (w 0x20ea01ac1d30069 0x7ec5d941d38226 0x16c644283888b4f 0x22da2dac84b066d) (w 0x2c122dbc0bf00e6 0xd7c0a745c784a2 0x173619c831e8b93 0xe222eac35f0711))) (q (q (w 0x21434345d78bae 0x179618182ec8bc7 0x6560ca8193047d 0xca211fc1050c15) (w 0x175c3ff45e781c6 0xd7c19445d78152 0x17ae30c83e28bd3 0x17ce041810515b1)) (q (w 0x8c22fac1e11361 0xa7c23545fd830a 0x181613089c68c03 0x182e1e680850695) (w 0x1082307c1d90991 0x101c0bd461383b2 0x6060c085be82f7 0xfb22dfc10512ed)))))) (q (q (q (q (q (w 0x16042874615938a 0x3ac1d583268c47 0x107419143ab8b76 0x189657d83ea883b) (w 0x101420182dd11b1 0x187c151829b110a 0xa6e16c860707d6 0xb7622c845307ed)) (q (w 0x18a608d811f0931 0x181c16e827b0535 0xfac2ff862906be 0x10c075429b85b2) (w 0x181e4a083ee85bb 0xfba314c41910c5 0x12ac311462b8c06 0xcd417289fc8c47))) (q (q (w 0x148231ac34d0666 0x272c139821b04c2 0xf7c0eb81d50b2e 0x81429046378842) (w 0x272c139821b0c73 0xf7c0eb81d50b2e 0x16ec1f6463b8842 0x181e16c86068c7f)) (q (w 0x19061348267025d 0xd7c321c2d90711 0x1bec37b87030c8b 0x1af432286be8c93) (w 0x144a322c6b10d6a 0xc0c19845818b02 0xcf419d85a48607 0x19460388aaa8663)))) (q (q (q (w 0x43608682570855 0xfb21dcc4e90771 0x196e15085358a6a 0x102a2c0c2590b01) (w 0x25f4154467989d2 0x1b0e08086108d53 0x52c039844b12f1 0x1262365c1850186)) (q (w 0x164c53846cd8c56 0x902367c7050d7e 0x15f45e6424183d2 0x15f61e68089061e) (w 0xc3c194837d06c9 0x1a1604486848dc7 0x1b9605f862f116d 0x2392374c0830a39))) (q (q (w 0x10c19346f18902 0x71c0e885368df3 0x1cce56483e28e1b 0x131a3a2c1d11225) (w 0x17a23a3c6c11686 0x94425345e98542 0x4c29e86f8894f 0x129e253824a8027)) (q (w 0x128a29ec0430d75 0x5cc3ff474b830a 0xd3c39a82968eab 0xcfc192477786a6) (w 0x56c467812e8ef3 0x244c44980328f03 0x52c48d47838e8a 0x1e26044830e8f0b))))) (q (q (q (q (w 0x1e2e0268b151049 0x18c436080310d79 0xcd2018c07d0726 0xaa2180c3370602) (w 0xac43d2433786ae 0x2fb43c0822c8f23 0x25640cc81fd1626 0x1e565fa807713de)) (q (w 0xfba3ccc58304e1 0x10fc399479f8f7a 0x4c439b848111fe 0x2fd4224862e8e67) (w 0x88c0fe88651336 0x1ac408084208f43 0x89405980b90d2a 0x7f4432803303a2))) (q (q (w 0x2f840d1887a844b 0x85409782250306 0x88c0ad87330f42 0x6643c742258e6a) (w 0x30cc35847338b4e 0x7442af80930f43 0x169c0b586cb0066 0x894114813104a2)) (q (w 0x894114878f03fa 0xf3442a422583fa 0x1ac4273872f020a 0x1cd40498795012e) (w 0x254c33b878f04a2 0x9441d14225844a 0x1e045d4854c8abf 0x56c0fe89590332)))) (q (q (q (w 0x5ec36041998426 0x14e407386b50d12 0x84e139858d0b1e 0x116c3ca82150465) (w 0x7f4116822902b6 0x8ce0fe822911fe 0x32a2a6c07312f1 0x1741a6805b03e6)) (q (w 0x275c14684f880b7 0x127c3f0804f00b6 0x30c36581490312 0x169c0338093012e) (w 0x7f42b787331752 0x116c3ca821700de 0x16e119878f0a9a 0x1f844eb834f009d))) (q (q (w 0x13e0c48449093e 0xa401280fb0061 0x13c61a81850096 0x162c27c828d0522) (w 0x85c2b7805b0446 0x24c033873309ce 0x25c3ca85a700de 0x1e3c128854d08b6)) (q (w 0x7f411282330102 0x8b40cc89ee8063 0xcda027c1fd0452 0xd9c4c3405b8542) (w 0x1a0a02ecb45069e 0x2afc22540cb820a 0xc920cccadd06e6 0x42c34341f38672)))))))) (q (q (q (q (q (q (q (w 0x8ce1a88776844b 0x18a219bc0ad1811 0x5fc60e434d822e 0x120e08d848289f3) (w 0x21122a6c04d1289 0x121c5ef456f830a 0x6360e3818c8b17 0xc2e3bf830b0665)) (q (w 0xeea2e6c2d30b99 0x40c39f462989ce 0x40e31f841d064a 0x107607d80cd074d) (w 0x1cce34380830e0d 0x1c2a066c1a10199 0x68635887310152 0x1392321c0a90c85))) (q (q (w 0x19da3bbc3770402 0x5cc07346e98dd2 0x1e5658b87568eff 0x1c2a3d2cbad0d75) (w 0x1ac439886f70dd2 0x1ea60ec864e8dd3 0x1c6a3d5c1d90855 0x1eb644b869104ca)) (q (w 0xaa206dc20101b5 0x179425042a98542 0x78443245e5887a 0x133421f844d09ae) (w 0x1c0404786ba8f5f 0x1ece1ab834a8f63 0x120a3dac029064d 0x8f411d801d031e)))) (q (q (q (w 0x6260c487ea831f 0x120e0ed81dd0ab5 0x1ac33c84010839 0x2cc37682490d7e) (w 0xf8a20ecb43074e 0x2cc0988aab0a56 0x1fd443981bd0d56 0x1252295c235034e)) (q (w 0x5ac3bb88a31686 0x1af436080b3049e 0xfac2ff826916ce 0x99c4d981470d76) (w 0x86c10f81e1070e 0x51435583e31056 0x99c241852b0262 0x292424a47b79366))) (q (q (w 0x9c45a1862303aa 0x1af40a986c108c6 0xfac2ff81bd02d6 0x10323dcc07d0b1a) (w 0x2e5c1e883cf05fe 0x228c1d78a6d092a 0x1af435b86af0d7e 0xe1c1e6865a85ff)) (q (w 0xbfc3bb84f90d66 0x1aec225816b0cd6 0xfac2ff88670f72 0x6f40e1804b0d62) (w 0x26cc241852b0f6e 0x1b041d3810b04ce 0x107417fc66b04a2 0x2cc55a440d8d82))))) (q (q (q (q (w 0xbfe1d382ff081a 0x103621f89f307dd 0xc8a20eca99155d 0x11044ed448385b2) (w 0x5d439c44f98542 0xeae29783aa8a57 0x19ea3dbc8610df5 0x124a39fc73f126e)) (q (w 0x1b8a3dcc3ef0c06 0x2d5c18842a38546 0xfb41d585b08623 0xeae02182d907d6) (w 0x13222d8c33f0c1d 0x2874312460f83a2 0x11aa371c35f0b92 0x95c24d454b8a96))) (q (q (w 0xbf424947bb814a 0x7fc5dd42f785ee 0x1f262248c248f83 0x1c0a163c07d058d) (w 0x5d43f247cf966e 0x298c16582968faf 0x124448a85848597 0x18fc19381b707c6)) (q (w 0x185419441b78542 0x1f6e1008aaa8b0b 0x272c27583a5043d 0x2d6414b43a587be) (w 0x2b447047dd956e 0x1fce05483888fbf 0x1e5a3fac4ab0ed9 0x2e6c3a041cf839e)))) (q (q (q (w 0x1164229874d0ec2 0x1d3629487a48e83 0x1dac3b98b1f0edd 0x8b40b381f08ed7) (w 0x66a0f8c45d0456 0x73c1ef419b85ce 0x8ae0638032839f 0x1e323cbc9c50695)) (q (w 0x25da3c3c5a10f0e 0x1e3634386c11596 0x1ff6039806f120d 0x1ffe35c81010d39) (w 0x1a22406ca531791 0x83c55a4813816a 0x744299420f9556 0x1eb41d14533838e))) (q (q (w 0x20665898a7c902f 0xb8634782e10cd1 0x206e07d80f31025 0x1cc1ab837105c1) (w 0x137427383770d2e 0x206c40b42e180f2 0x13941008071184a 0xf3433442e185c2)) (q (w 0x59c5c346978d2e 0x5a4246416788ee 0x162c538416985a2 0x165c2a089cb04ee) (w 0x162e025869485a3 0x1a2404588db02f1 0x1a3c023821b043e 0x764299814b0c9a)))))) (q (q (q (q (q (w 0x109c098868d03aa 0x1a4c34d87830e8a 0xe04286478382d6 0x217c2d284f10776) (w 0x1f4318858d04e2 0x1f430484c70912 0x13cc15f8bb48703 0x130c1ee84eb09e2)) (q (w 0x1a6c3c182f70702 0x1f430486930d16 0x263401083e31056 0x12ac1f78603092a) (w 0x112c03e86091332 0xb8421f848f0956 0x1934198858a857f 0x76438685a90d1a))) (q (q (w 0x1a6c2638b49098a 0x143624086930d16 0x143441c85090fdd 0x2eb41c182bd09e6) (w 0x1634349868b095e 0x4c403e86210c12 0xf8c48a89db08da 0x1a84224869f0902)) (q (w 0x1a94170843f057e 0x94412487ac857f 0xb843c78b5a85c3 0x2fdc40b83a304a2) (w 0x294c41c850e85c3 0x1a4c34586910f5a 0xe0e15f86a50a8e 0xb861e382e10d2d)))) (q (q (q (w 0x1634318820b0705 0x1a8c348807d07be 0xf443d682bf0a8e 0xb8433483cf013a) (w 0x3407783a6813b 0x2741708669079a 0x1a8c1d786a4813b 0x128a04ec09d057e)) (q (w 0x76433340ef971e 0x13bc22183f68417 0xb64291894b0bda 0x44c5c142bf85b6) (w 0xe0e08a84bc85c3 0x1b521e7c7d50961 0xf4608d811f172e 0x11b6040809f1385))) (q (q (w 0x1c1409885a10c6d 0x2e4437785e108ee 0x109c1fa81d108fe 0x123c22787610dae) (w 0x1cea1fac3df0b2e 0xf745ed84f10662 0x130c2d486ef0cca 0x1b5c0e381d103b2)) (q (w 0xce425587610e56 0xfbc30184210663 0xf7c2cb8593133a 0xd6430f44b18ee6) (w 0x440a143598806 0x164c06386ee8023 0x9442c983a289df 0x14360378ad50a13))))) (q (q (q (q (w 0x16343b985930b41 0x162e38c854780fa 0x55c3b946378a1a 0xf343c4464d8e32) (w 0x1a2e0f6818e8ccb 0x2192346c2590935 0x164c2104697841a 0x1a860a5893a8d37)) (q (w 0x1a6a1a3c34714f5 0x25ec0de469b838e 0x1b561e18bfd030a 0x164c21686370c9a) (w 0x18de34d874909de 0x164c1fa833104ed 0x1f42c683ef0c06 0xfac43389090412))) (q (q (w 0x100431b876f096e 0x9941d144b78ee6 0x1dcc2c986a30c6f 0x2eac08b843c8ddf) (w 0x113c54783f50672 0x1dcc3a48593091e 0x1b52377c6ef096e 0x1dbc32684ef0a1a)) (q (w 0x1a6c3a485930dde 0x2cd447e858a8dab 0x13c42798503138e 0x164442a88670f36) (w 0x1a8c4c482650b1e 0x1dcc2c9872b0dae 0x1d2436a83c7096e 0x2d543f8895a896f)))) (q (q (q (w 0xfd2278c3d7016e 0x1dcc2c9876f0962 0x2e644fa86408963 0x1a6c27784b1030a) (w 0x164c32684b70ec6 0x12de0ce8a2a8963 0x13bc2c585091731 0xe8c11b83b28a13)) (q (w 0x2edc0f8423787e2 0x18ea0f8c14b0bc2 0x1b3c01481c30262 0xf7c2a081f10e0a) (w 0x3542a387190a1a 0x13bc2c987610dae 0x7c6284844f0962 0xf7c4e58685043d))) (q (q (w 0x246a286c4b10262 0x13bc28681c3009a 0x142422784b10732 0x1e12286c1f10d7e) (w 0x1434382814b0ff6 0xe6427781f10d7e 0x1a6c284844f0962 0xcc42c983f483e3)) (q (w 0x1c645fe876f0ed6 0x164c277899d0a8e 0x18242c68773089a 0x7c41f7860300fa) (w 0x89c25b824683e3 0x1de2113c14b037a 0x171c1254331879e 0x1254169816b07fa))))))) (q (q (q (q (q (q (w 0xffa1e7c4ab131a 0x103448f43f597d6 0x1a0424083f503e2 0x29ec4208299076e) (w 0x19fc49483c705ce 0x12ba1fac67707aa 0x103634083ff878e 0x223421f898d0d0d)) (q (w 0xac434183ef0c06 0x2134206884105a6 0xfd433f867707aa 0xf5433f8677109a) (w 0xf1c1d781f087eb 0x1b9c1db8a2c8963 0xf541eb867f0962 0x216a1dbc687081a))) (q (q (w 0x16e459144b186e6 0xcfc3e583ef0532 0x12dc301832a896f 0x1ed402f432b87de) (w 0x3fc21f888d0532 0xfbc16c85b90c06 0x7c225bc6870046 0x19e431883570736)) (q (w 0x101c1328bcf06aa 0xcac32543558956 0xf5c1aa8669096e 0xfd41ea867f1252) (w 0x1a0c3438439086a 0xdcc278432b876e 0x13a4311435596aa 0x96454681f10737)))) (q (q (q (w 0x19fc49483550ce6 0xedc3418687085a 0x1ee21aac32b0cf6 0xdcc169891f087e) (w 0x9941cd81f10f9a 0xcac33d8355013a 0xf5421686870956 0x13aa195c3b70d06)) (q (w 0xcac2064355878e 0xede31f8b228657 0xa402683310ced 0x1a843408b630902) (w 0x202414c864b03b2 0xcac33880990786 0x109c1a083808663 0x10fc5fe86830956))) (q (q (w 0x192c23789db026e 0x19b41e188090532 0x311c195867d0cea 0x4de34384810662) (w 0x2e42118aab0d05 0x1a04587867700f2 0x202432581d9026e 0xcac34380950782)) (q (w 0x14c5488c0a826f 0x2a4421d86808663 0xa433781d100a6 0x2e407c83310ce2) (w 0xcac09b809500ae 0x192c08a8aec80af 0x5b41ef405780ae 0x4de33e86750cda))))) (q (q (q (q (w 0x3cc548811500a5 0x4dc33883c10c4e 0x25402b86730656 0x19a2029c1a70052) (w 0x3cc3258113021a 0x19cc02980330706 0x3e4029c09500ae 0x14a02bc09503b2)) (q (w 0x45433780f103a2 0x25402b864b1012 0xcac04a8b5a80a7 0x18c452b405380a6) (w 0x15e03e858d0c42 0x7c4343825909d2 0x139c40c40f18ce6 0x2d12086c4bf09fe))) (q (q (w 0x63c21e81e1182e 0x143c40a840109ce 0x203c0e8810d0b02 0x20d412c80f10cfa) (w 0x1f431083eb10ce 0x19cc1ef859714a6 0x192c343867f01f6 0x14c195866b020e)) (q (w 0xda44cf841a821b 0x10f433d8b450152 0x242427384010962 0x20d4433810d0c46) (w 0x19fc07d80f107d6 0x41c325868704b2 0x19cc029832b0cd6 0x3c40ab868681e3)))) (q (q (q (w 0x2fc3ed40f18ce6 0x24245f386830066 0x14ec29c88670b1a 0x105404083a701ca) (w 0x14c335832b12da 0x2702086c40101e2 0x19ec0a7841f06ae 0x1a1c200832b021a)) (q (w 0x4de2008416821b 0x4340c7c1f10d0e 0x2a742858086821b 0xcc6195867f082a) (w 0xcc4e08aab0b6d 0x20416986770026 0x24cc48882990556 0x19ec3ba837312da))) (q (q (w 0x19fc33483a70146 0x27c07880530cd6 0x4340c783310656 0x9941988668821b) (w 0x3fa0c7c687021a 0x209c1ae40ff8882 0x6d409a813d0242 0x2ff433781d10086)) (q (w 0x15a42ff80ff0d06 0xfb41ef83eb0bb6 0x2974340844d0cee 0xae40c781f1077e) (w 0x19a420a8a9d0cf6 0x434132826304c2 0x19f433a866d0d0e 0x14c335832b0cfe)))))) (q (q (q (q (q (w 0x289a07fc40101e2 0x17433d83b70532 0x19fc1a783510cee 0x176247832b01fe) (w 0x3ec08b86370cd1 0x17409ac43d021b 0x17619580ff0d0e 0x132a086c10d0d0d)) (q (w 0x182413884c90c0a 0x19b41ef807d0b2e 0x4f61bd86870cea 0x6140de82b5144d) (w 0x71c0e8803317fa 0xd3c5a28353027a 0x174341810d087a 0x3fc078832b0cfe))) (q (q (w 0x17419c813480bb 0x17619580ff0d0e 0x192c078c1070c25 0x176029866b00ba) (w 0x10ca07fc96303e1 0x17a086c49b04de 0x4d61a483010046 0x7a457f81a90475)) (q (w 0x63e56e81f0827b 0xde32980370ded 0xc3c194835f1631 0xaae041805c8353) (w 0x13940f842b5870e 0xcae1e1800c8603 0xfda155c2ab15e1 0x180c249861f0a0e)))) (q (q (q (w 0x1dfa198c2d907de 0x291c0f84349813e 0xede59381f086bb 0x13744b78a410dc1) (w 0x10821ebc201184a 0x122427543f58f52 0x16942d48270881b 0x108e021877e883f)) (q (w 0x1ab2216c1070cc1 0x193a21ac6c1101e 0x41c335436186c2 0x8821b0c361021e) (w 0x88608d811d0232 0xd7c21cc4e907ed 0x2a412c823c88df 0x1014259840a8963))) (q (q (w 0x29c16d83888817 0x12de4ed87148967 0x2ea2272c53f0645 0x21ec0f844ef84ce) (w 0xdce1b981f089e3 0x7c20fcc1f903e1 0x13740f844f789ee 0x136e26d81f089bb)) (q (w 0x7c226fc4df03e1 0x11240f844e389c6 0x80610081f08893 0x7c2227c4cd089d) (w 0xda40f844d989b2 0xdb61b681f086d3 0x7c21bcc37903e1 0x7f40f8437786ee))))) (q (q (q (q (w 0x7fe0ff81f083fb 0x1132284c91103e1 0x25c40f8444d899a 0x143648f81f08a17) (w 0x7c229cca2d03e1 0x28140f8453f8f46 0x16064b781f08a8f 0x7c22c5ca2f03e1)) (q (w 0x280c0f8458f8eea 0x171e53a81f08b27 0x7c2302ca7703e1 0x263c0f8461f951a) (w 0x193637081f08c6f 0x2cca327ca8503e1 0x23fc0f84661899a 0x1a165b581f08cdf))) (q (q (w 0x2e9a34dcbaf03e1 0x266c0f846a1899a 0x1afe3f581f08d47 0x7c2061c0c303e1) (w 0x2b440f846cf92da 0x1b5e4fc81f08dab 0x7c2370cb1303e1 0xdc40f846e790a6)) (q (w 0x7ae0f581f086e3 0x13ea25ac4cd0969 0x14640f844fb899a 0x1bbe60281f08a33) (w 0x7c2382cc2503e1 0x1bb40f84087810e 0x1c663e681f08ddb 0x7c20fbc1f703e1)))) (q (q (q (w 0x10dc0f84027804e 0x1cae4ac81f0886f 0x7c239dc88703e1 0x25940f846cb8d96) (w 0x1d864f781f08e93 0x7c2322c4cd0c89 0x5ec0f840318062 0x13e02781f082f7)) (q (w 0x7c20ccc19903e1 0x21bc0f842138426 0x1dae3c881f08ec7 0x7c21d0c3a103e1) (w 0x1ddc0f841898312 0x36e06d81f08edf 0x7c23b9c7c903e1 0x13343a047758fba))) (q (q (w 0x1d0640c81f0899b 0x7c23bbc7db03e1 0x1f9c0f8477f8f82 0x15de2bb81f08f07) (w 0x7c23c4cb8503e1 0x101c0b841f187ae 0xf5e07d83a282e3 0x1e4603c855f0491)) (q (w 0x3ec3c889170781 0x1e4605c809515da 0x2c923d1c10b0139 0x102402947b581f6) (w 0x25407b80470f6a 0x7a41d9405381f6 0x1ed630386f68813 0x661f784410031))))))))) (q (q (q (q (q (q (q (q (w 0x125239cc7370e72 0xfbc301860712d2 0x1ed63da87028f73 0x16623e0c48116e5) (w 0x18a426f459983d2 0x1f261e383ae8c53 0x185454b47cd8e0e 0x77402381c28fab)) (q (w 0x41435547db828e 0x136a3eec67104f2 0x15b455a47e786ae 0x55c383456d8b2a) (w 0x1fae37987dd0b2b 0x1f431084e91759 0x1fc638387010fdf 0x134426b82070009))) (q (q (w 0xfa441385ed0886 0x120c19180a7001e 0x15242fb87790eaa 0x1bd43628653006e) (w 0x16ec29786f70fba 0x81e1f1861907da 0x3c1f480050c2d 0x39c1928323014e)) (q (w 0x1bd436283930eaa 0x16ec29786fb0fba 0x3e1f1861907da 0x21d40b5868d0de5) (w 0x1c0c0c084bb094a 0x60638382d305b2 0xc7c2ea82990655 0xa404080e30302)))) (q (q (q (w 0x1c0c0ea84268303 0x27c413856d0242 0x60428e83f10de6 0xa42e180410db6) (w 0x13a4511899d001e 0xce410383510e0e 0x1f7437a86c50dfa 0x1fc423187cd0d56)) (q (w 0x18842c686fb0dee 0xfb42ed85bb00fa 0x1b8c379400f84f2 0x105c006825104b2) (w 0x1c1c20083bf09d2 0x1f3437f8117087a 0x81a0c0c6fb0fe2 0x81e37b8653067e))) (q (q (w 0x1bec103800f0301 0x1fc423182790d56 0x45c3098652801f 0x10543e687dd087a) (w 0x27a41914117801e 0x1f7432980370bee 0x105437b82790d56 0x2d5201bc5bb0a5e)) (q (w 0xebc3f58a9906ce 0xfb401b8b450e0e 0xce400784150dfe 0x24e4338400f822e) (w 0x34383807d0c42 0x1fc43e6800f1522 0xde1748bb0801f 0x1bb208bc44917f9))))) (q (q (q (q (w 0x3c3f587dd0abe 0x2f7c57f86ac8303 0x4040518422840f 0x4f6137813c863f) (w 0x63c38280710da9 0x1b6a19fc6ff0657 0x260401485c311be 0xb9417486f70332)) (q (w 0xa641628391052e 0x1aac1e286cf09be 0x7ac05d806f00ea 0x1c641fd82d3013e) (w 0x6661b986ff0fba 0x112a0f5c6ff123a 0xcfc1b987c30ffa 0x1b3a162c1eb0d9e))) (q (q (w 0x14ea172c1eb00de 0x1bcc1d8825f062e 0x1c1c00986db0eee 0x1aac27381810d1e) (w 0xb4c038809509be 0xdcc3ee82e50a12 0x163c14c81990802 0x1bdc0f586cf0102)) (q (w 0xabc4994013858a 0x7ac2c7833f0896 0x4e00981990dfe 0x2561ad838507ed) (w 0x4ba0ccc2c10c01 0x2245e641eb96c2 0xabe3f1844e84bf 0x2e437581bb15ad)))) (q (q (q (w 0x113c02688008583 0x9442ba8c1a858b 0x4c413c8ad7043e 0x2043c580fb058a) (w 0x13405c80f90ca2 0xd7c312406180c2 0x1c408980f2858b 0x113c05c8aab041e)) (q (w 0x2a92107c0611236 0x6ec59e812f0172 0x83e030820f028e 0x70412183d701e9) (w 0x71c3cc42e584a2 0x1f8a172c25105ca 0x2c4429a42e98582 0x262c58881a8862f))) (q (q (w 0xc5c54c83b303c2 0x113c00683e30b96 0x3ec21042e985d2 0x204174431781ee) (w 0xb040e181c7062e 0x1e12160c20f05ca 0x83c160814b055e 0x2eb2030c03300c2)) (q (w 0x62107c3e30f36 0x2e8c1fb40198956 0x2f64157c44106be 0x1e442f0875f10d2) (w 0x4ac093812d0e96 0x1a8c3a7845f08ba 0x272172c45b08c2 0xb8c12882650e86)))))) (q (q (q (q (q (w 0x49c436807d0b1a 0xb94019812b025a 0xba612c876685cb 0xc5e230845b0b25) (w 0x100c0f3880d0a1d 0x18943cd88670b1a 0xf8c1f5807d082e 0x1a841af87250da2)) (q (w 0x1d3c434831710da 0x49c172871305d2 0xb8a19fc12b025a 0x7643cc435b8b06) (w 0xd6c01988090cbe 0xd6e389809905d2 0x11ba172c2e5067e 0x1d2c3af886d0882))) (q (q (w 0x117c0958127025a 0xcfe22d84610d46 0x78426b84650a05 0x1f5404089b50f7e) (w 0x116c23086a306be 0x18642e5879b10d2 0x49c0958bd907c6 0x296c2514367825a)) (q (w 0xee22f845b0076 0xd121c8c19302f9 0xe4401a81b30086 0x16742ae85bd0076) (w 0x2d1c28a82fd0b4a 0x8d439284510ebe 0xd9c1e483cb055e 0x212419f803303a2)))) (q (q (q (w 0x116c35183ef1152 0xb942ad874f08c2 0x4b4095886917b2 0x182c33f403b824e) (w 0x14bc2df867e855f 0xec38980a907da 0xb942ad874f10d2 0xee09681270256)) (q (w 0x116c20d81e109b9 0x1d7a17ec0a908c2 0x128c436833f8736 0x2a417e849b02d6) (w 0x117c22d871305d2 0x4ac172855b0e9e 0x302a17ec12d024e 0xbf401d845f0e96))) (q (q (w 0x265c513434588b6 0x1d7c22089db0532 0x1e6c01d8481068a 0xbf435183e3122a) (w 0x4ac5ec845b08c2 0x73a01dc12d024e 0x15920e7c65f020e 0x8cc02181b50ba6)) (q (w 0x74414a8339039e 0x116c22e85e10066 0x10c06981b4839f 0x1752069c45d08b6) (w 0xbc4278835f0bce 0x5ac014833305a6 0x4c414c8433036a 0x297c23b847510d2))))) (q (q (q (q (w 0x16e40e780d30e6a 0xfbc2e588851092 0xcc0e883e307d6 0xb942ad803b0bc2) (w 0x117c22e829308b6 0x1d3c095812d024e 0x20ac076821e8077 0x34e01d86ff07c6)) (q (w 0x2f642348ba309fd 0xd7c194829908f2 0x4ac093845b025a 0x172c3cd813108ba) (w 0x138c1ab82ae81db 0x118422d85cb01da 0x4ac434808f0e9e 0xf8c0f08127025a))) (q (q (w 0xf7c04789cb043a 0x4b4093812b10d2 0x3b6069803b0dfe 0x2eb41e38ba30e81) (w 0x4b423b8bd9095e 0x4ac230812708b6 0xf8c3cd813108ba 0x270a069c0ed01a6)) (q (w 0x11b41d140ed8102 0x1ae417484ad179a 0x1bfc1ef89cb01a6 0x24e433f403b8076) (w 0xc5c1f1879b0ece 0x49c096812b10d2 0x1e4401d8712839f 0xee0e780d30d72)))) (q (q (q (w 0x73e0e980710ec5 0x8ce01980ad0705 0x1c4c174879903a2 0x34c35c803b039e) (w 0x19fc08786128077 0x1d9a01dc03b0cbe 0x1a741ef85971312 0xee01d80df0076)) (q (w 0x34e38982e90745 0x744019874b067d 0x34c436845f0856 0x116c01d84610d36) (w 0x37e0958127025a 0x9241ab81e10c49 0x1a7420a80b716aa 0x1a8406f825104ca))) (q (q (w 0x4b409380d310da 0xec230869b0256 0x21e41d940df88b6 0x2dc3a1855b011e) (w 0xe8c12882650d3a 0x21a401d80d310da 0x49c096812b01be 0x1a7405b83ce81bf)) (q (w 0xfac31882650bfe 0x1d7c220807d0746 0x11742f0874b17b2 0x1a8c01d886d08be) (w 0x37c37f845b08c2 0x8ac0958127025a 0xde43e240d381a6 0x37c350820e81bf))))))) (q (q (q (q (q (q (w 0x49c096812b0076 0x1ae41608712839f 0x37c0988bdf15fe 0x1d6c2f086ff08ee) (w 0x117422d8869039e 0xec095812d024e 0x7ca06fc3e31056 0x105410f843d01ba)) (q (w 0x156c3ff81310532 0x14c39a847708ea 0x3ec22e875b1602 0xebc1e386ff01a6) (w 0x21b422d84610d36 0x4b409581270076 0xf8c415879b175a 0x1a6c35083ef0b72))) (q (q (w 0x4ac096845b08c2 0x14e06f81270076 0x10f20e7c79106b5 0xa3c2ad41f38672) (w 0x37c02981cf041f 0x34c095812d024e 0x10ec06e821e80a7 0x156c1678bd90276)) (q (w 0x9441748713071a 0x1bfc1f187991056 0x74401d80d301f6 0x4b409380530066) (w 0x220410740538256 0x4b409380d301f6 0xee01d80530256 0x16d2029c70d0841)))) (q (q (q (w 0x290426f40d38052 0x49e01d829681bf 0x1f2a095c03b1251 0xec3e9412d8076) (w 0x83e01d8538839f 0x1f42097c03b025d 0xec4f6428f8076 0xa5601d8b028527)) (q (w 0x20fa14bc03b1689 0xec36a42af8076 0xb9601d881c859f 0x9a0fbc03b03ed) (w 0xec49940278076 0xbf601d8b9e85d3 0x190218bc03b1539 0xec0cb433f8076))) (q (q (w 0xd1601d8780832f 0x18d2185c03b0615 0xec5ba435b8076 0xe4601d877486cf) (w 0xefa165c03b0595 0xec19543b18076 0xefe01d891c8657 0x87a01dc03b03d5)) (q (w 0xde445b41eb8112 0xdf44fb836487af 0x104150865b0b0a 0xd961c983f1002e) (w 0xfa612885f50491 0x1aea192c4e50649 0xa64234847f08f6 0x7ac33284eb0262))))) (q (q (q (q (w 0x27141ef89cb0cd6 0x1ea413a43f787da 0x1acc5ce83f68867 0x10ee17f80fc87ef) (w 0x5d438489a317cd 0x39c04f849902d6 0x1e9c2ff852f0b1a 0xa0413e85610ace)) (q (w 0x1c241a484a688a3 0x11440d9816b100a 0x114631f86f88693 0x116e38f808f09e9) (w 0x9f401981750d99 0x117e384845d8502 0x13d4230c0890ce9 0xa0447844658e3e))) (q (q (w 0x9f43f9446984fe 0x9ec228446d84fe 0xf3433a445184fa 0xa0413d88e288eb) (w 0x11e6465821a88ef 0x2cac603852d0e41 0x19d224cc27f04fa 0x126435784a5820a)) (q (w 0x31c07d879904a2 0xfb436685db02d6 0x12660e8828104fa 0x1cb413f82810871) (w 0x9440b584788873 0x15a44e582e30fca 0x4ec4ed85fb0b2e 0x129e0e8828104f6)))) (q (q (q (w 0x147c23f82090f39 0x1c8c09881330e92 0x57403144e38d92 0x195c3a4894302b2) (w 0x131c19c805908fe 0x15ec01488a90992 0x74410c8479036a 0x13c425480fb0892)) (q (w 0x56636f84a70e4e 0x182410d81cd0c71 0x5642b187a71056 0x5f4254855709c6) (w 0x1c8c0b5819109e2 0x74411a80030d92 0x1b7c39484a70e4e 0x26c33a415984a2))) (q (q (w 0x137427385010137 0x112410f821b03c2 0x1cb20aec82b0f36 0x4c43a4847f1392) (w 0x1e9c3cd860902ba 0x26c10e417d8ac6 0x140c27384dd03c2 0x11243cd882b09fe)) (q (w 0x16403186568137 0x26c30684cb0672 0x2e1c23f816902ca 0x6cc09880290e92) (w 0x7440ac817d0362 0x1b7c25387270892 0x26a02cc0fb0e52 0x574098874908fe)))))) (q (q (q (q (q (w 0x74402c82710b22 0x1ca436f84a70e4e 0x11da02cc6df018e 0x162031c7270f3e) (w 0x16636f84990872 0xe404f896b0cad 0x1abc19383890052 0xfb422885b90bb6)) (q (w 0x9f413d872107de 0x1124031403984fe 0x1ca436f80390656 0x11a201cc05908be) (w 0x1c2401c809b8bd6 0x11842c2403980b2 0xe438f827f04f6 0x18c2248af48073))) (q (q (w 0xe438e86df0432 0x16422f87290872 0x11b201cc61508ca 0x276a02cc72102c6) (w 0xa0413d83e3122a 0xde448340638e4e 0x2ec1c4872082b3 0x1abc0408877013e)) (q (w 0x9fc13e845b09ea 0xfb42ed89c50072 0xac41a3812a82bb 0x18c0ae81639522) (w 0x594227888c82cb 0x18c0ae8a910562 0x5a64c6872c82bb 0xfbc30182810e52)))) (q (q (q (w 0x9443cc417d84fa 0x6144768247038e 0x1c2426b81e102fa 0xf8c04d80290c32) (w 0x9ec0ae871d064e 0xe413f828104fa 0x1a4a04dc3ed0b76 0x1abc04f80a5157a)) (q (w 0x9fc13e846d0712 0x1c841958464814b 0xfb42ed89c5014a 0x26c08b87090892) (w 0xc9c014803900c6 0x9f413d81650e3a 0x5a201cc3ed0b76 0xe439483ef0c06))) (q (q (w 0x146201cc28104fa 0x26e01c86f50892 0x1abc1d380430691 0x7f431680bd016e) (w 0x74422e87090062 0x1ca436f80390dea 0x18ac4c6409b8136 0x1cb421484490e52)) (q (w 0x1bd4140827d0136 0x19ba031c0630072 0x14b4027409b9456 0x16141f58081110a) (w 0x1bd413f827d04f6 0x29603187210072 0x263439384490e51 0x17643de860313b6))))) (q (q (q (q (w 0x13c1b8809f0712 0x9fc140827d04f6 0x1cb401c86f503fa 0xe8a08bc0630e42) (w 0x19d43578251020a 0x1c7c08b80990f1e 0x29601c86f5014a 0xa1413d86150d51)) (q (w 0xc00086c90e46 0x11d403187210506 0x12942eb40018e3e 0x18c390827f04fa) (w 0x1efa001c0a50e12 0x26402681ff0ed6 0x1bd401480030d5e 0xe000871d0072))) (q (q (w 0x1c9c1c48a0d13b5 0x264405828f013e 0x9fc140827d04f6 0x18c39080390dea) (w 0x45e00180010e3a 0x276c3938097051d 0x1abc23685d90f7a 0x1c740008003022e)) (q (w 0xe437a828104f6 0x29438480630e42 0x1c2403180588003 0x165c5744003814a) (w 0x1a4c32b85dd03b2 0x27c08981150712 0x9f404c880b01ee 0x1c84052870904fe)))) (q (q (q (w 0x1abc01c86f500c6 0x14b407c40398006 0x16141f58081110a 0x9f413d80390e3e) (w 0x1abc031872104fe 0x18fc19340038006 0x400180290073 0x3a2000c27d04f6)) (q (w 0x165c2a08277031a 0x2a441ea81ce8007 0x10e400040598562 0x128c0dd83348003) (w 0x18dc2c982ed1262 0x123442e828b051a 0x2b9c07f853f02be 0xa2c31b40638892))) (q (q (w 0x7fc09486848133 0x52c2248783030e 0x1602052c0ff00c6 0x24c42c940ff83fe) (w 0x3fc05284f1045e 0xbb2031c44900c6 0x8bc3738127055a 0x692052c0630892)) (q (w 0x12ec0cf81c10246 0x13c40ff82ed065e 0xa34031822f0dce 0x29622480a50b02) (w 0x3fe15682e7024d 0x45e10783770565 0x112407f85890516 0x2aea07fc58b00c6)))))))) (q (q (q (q (q (q (q (w 0xb5c0c3812f0076 0xcbc10081ff03f2 0xa3414885810b12 0x18c224858b01fe) (w 0xa4431b403b814a 0x3fe052803b093a 0x18e07f811700c5 0x29401d849d0131)) (q (w 0x1e0c563814c8133 0x164c09381bb0336 0x264031830b0892 0x3fc052803b093a) (w 0x164c5638b868077 0xee22480ff0076 0x18e01e80a701cd 0x77a04cc4ef03ed))) (q (q (w 0x1cba00ac015033a 0x135a052c6770b7e 0x10f207fc46b05be 0xf1c1e04117882a) (w 0x53614b843c824f 0x2f7a0aec53d1269 0x16cc006415f9396 0x1b020b2c2990562)) (q (w 0x42c3084169820a 0x10840d6815e82fb 0x61e047839307be 0x121423582bd09f9) (w 0x3de04980f6831b 0x23620c8c35709bd 0xc341c4801707e6 0xf2c1e4894b169e)))) (q (q (q (w 0x1b4a0cdc00106be 0x47e08c811f08e2 0x8420cec0011379 0x112c16587c70612) (w 0x1bc0c786cf076e 0xc920c7c07700ea 0x1e220cfc3ed0b76 0x2f8c26f41a58296)) (q (w 0xddc21b854703fe 0x6c609d81ea835b 0x171c37787f709bd 0x167a0dac1ff06ee) (w 0x10bc03241c18102 0x73e00085c080cb 0x14920efc0010a45 0x42d141f98002))) (q (q (w 0x8be000886a8423 0x145a13dc0010b49 0x428d427d8002 0xa0600089a484ff) (w 0x209a141c001138d 0x436e42858002 0x5e600081788523 0xfa158c0011791)) (q (w 0x415d403f8002 0x2ae00080aa8577 0x161a165c0010ab1 0x42bc42d78002) (w 0x5b6000816c85bf 0x112173c0011045 0x41c040458002 0xafe00082be85db))))) (q (q (q (q (w 0x107a002c0010009 0x41b243098002 0xc2e059872a8003 0xb0215ac0d50569) (w 0x8e40d942c18f22 0x15a407382750473 0xfb41ef852f0b2e 0xc961c383f0861b)) (q (w 0x1a1a195c37307f5 0x414343432f82d2 0x12bc51c889e868f 0x124c0c981788693) (w 0xca0bcc2d9172e 0x27c211419391be 0x1c6c01881c1009e 0x6221b2c0330383))) (q (q (w 0x306449581898abe 0xdce337844b03fa 0x2194040800307bd 0x62422581fd0296) (w 0x19bc1b986c11256 0xa410941898e36 0x94405f809f11ee 0x91c555830b0136)) (q (w 0x3540e08033030a 0x26e0c4871b03fa 0x24c0c4c0b9009d 0x26e38d809b0d82) (w 0x169a0e0c23506c9 0x7040fe82290d96 0x1b0204dc2350136 0x1b04049809b0312)))) (q (q (q (w 0x24c027409b8136 0x13e04d83470d82 0x13c05782250d49 0x13e04d83470d82) (w 0xecc1f684cf0f2d 0x87204dc0890776 0x10d2057c501099e 0x41433941898f52)) (q (w 0x1a1c0b9823e8383 0x1fe20b9c73d0d82 0x7f60ff8371087e 0x141415484e70fcd) (w 0x89613f85508427 0x7611d801d0479 0x65612e81950a25 0x1722114c2eb0afd))) (q (q (w 0x12ac303423d8802 0xe61508038847f 0x134a12ec9cb07bd 0x1a5c56f436588ce) (w 0x23ec410827286e3 0xe062d4827a86e7 0xe4c28e80410009 0x161f6852f00c6)) (q (w 0x137a20fc4230065 0x272106c215041a 0x48210ac417080e 0xc741c4403f807e) (w 0x7140b08196863b 0x41402e41618386 0x70e20a85f0832f 0x21fa0e2c375074e)))))) (q (q (q (q (q (w 0x12b20e2c1c501f6 0x2c943d143758f5a 0xe9c21bc05d01f6 0x114612c832e8873) (w 0x11440cbc1970d59 0x2bfc18d803288a3 0x5ac13881c703a2 0x272c29884510476)) (q (w 0x7a403e83df0b1a 0x15520cbc437032e 0x8ee1a882970256 0x1fc03784f70199) (w 0xda41e0807109be 0x3ec04382970256 0x1fe21c8351038a 0x1fc11d81970fb9))) (q (q (w 0x344083866280ff 0x10dc03f8360819b 0x3461a7836080ff 0xca03fc43700fe) (w 0x48c13541978096 0x1a40258015024a 0xa2c20c8023026a 0x10f452e8316802b)) (q (w 0xd841d380150256 0x8ee03f843701f6 0x285c20082c30599 0xebc1e3843d143e) (w 0xfac03e88670c42 0x1432135c0fb09d2 0x21c21e83d506ee 0x1e840e2844b04d6)))) (q (q (q (w 0x3ec03f805d02d2 0x1b82135c4370476 0xedc03482719482 0x10f41ea812b0046) (w 0x1fc11d81c5010e 0x10dc1b083a701f6 0x10042548678810f 0xebc1e3843d0bca)) (q (w 0x5a41358087089a 0x10dc0e280fb00ba 0xe9a043c23b00fe 0x10dc07d843d0762) (w 0x12e211dc08700fe 0xec17983130346 0x8c00a8069075e 0x4ac0b483c705fa))) (q (q (w 0xe9c1b0805d0476 0x71421b807f010e 0x4dc21e401581f6 0xf041bb836b052e) (w 0x1940dc80548047 0x32452e82c900be 0xef4127843d062e 0x924128802300e6)) (q (w 0x5a400a80b317ee 0xe9c1b080fb00ba 0xe5c273805680ab 0x1cc02a842f052e) (w 0x924128802300ce 0x3ec00a80b317ee 0x1741d3836102d2 0x1b43e484de8047))))) (q (q (q (q (w 0xd34035818b15ca 0x5405980230256 0xd841d3805d02d2 0x4445924015886e) (w 0xf0c14a83c48047 0xe9444483e280ab 0x8bc2b982a680af 0x1960bf803280bf)) (q (w 0x7da033cb1b0065 0x662034c09904d2 0x1ae59c81f916fa 0x20ac2e580af0695) (w 0x17f4019407f8f36 0x266098821e810f 0x1082057cb3b0065 0xd7c19840c9838e))) (q (q (w 0x228435a86c10d7a 0x8f421e41118d66 0x26d42c283c701ae 0xd7c1f689c501f6) (w 0x4de0c0868e8257 0x19220b4c35f0771 0x71c13a417f8b56 0x5860b08ade8333)) (q (w 0x111c10981cf0bd9 0x5820d1ca59087e 0xa40b0c14b06e2 0x14bc1f880e70102) (w 0x20414e41b987da 0x84e361868e838b 0x1e1a117c1050cf5 0x7160548259038a)))) (q (q (q (w 0x1c6a11dc60b0ce5 0x714019423d875e 0x81416541ab8356 0xe4c1d9802b005e) (w 0xc0c4c1402b8746 0x2040ff8864805f 0xdc20e2c14b0006 0x2a40dc42058102)) (q (w 0x9d6054841f04d7 0xca135c26b0455 0x134a145c4230372 0x167c002803309aa) (w 0x28a443240058432 0x20406380330852 0x1c6c274899d000a 0xf7c1f5859711ba))) (q (q (w 0x1cf2002c6c70e16 0x1413a81ab8356 0x19e41f283f0800b 0x12fc0e782bb019e) (w 0x147c2d684890986 0x217c20584ff0242 0x1c6c11e84e904c2 0x7540eb862100c6)) (q (w 0x1f41d1852f0b76 0x1c2c37983ed0842 0x84a067c7110d8e 0x14742cb82ab001e) (w 0x118c00280cf07be 0x9cc12c8756800b 0x33e1ef85970e1e 0x7643ec4005800a))))))) (q (q (q (q (w 0x86607886548427 0x113c13ac49f1129 0xa561ca84290096 0x9ac00282190456) (w 0x52c02580528433 0x1f4109865d0456 0x1742029c219000a 0xd7c047832905a2)) (q (w 0xcd402c8299001a 0x3c432a834f0096 0x14c37980c70066 0x3c3474213800a) (w 0x95c02c800d1502 0x1d541d185410052 0x14c002821307be 0xa642be867a8427))) (q (q (w 0x12c02c8807001a 0x31c01980f10cba 0x14c109870f0df6 0x2542074005800a) (w 0x177c2f7844308de 0x9f2029c27d03f2 0x177c005801b8036 0x204207858501d6)) (q (w 0x10fc3d7846f012a 0x308c1ef85410852 0xfb42ed838905f2 0x84e05485c906be) (w 0xaf400583c900bd 0xb742c287d501d6 0xe2417c83df0a82 0x17241af83ed0bb6)))) (q (q (q (w 0x201401080528017 0x2c06e808d0366 0xbe4109803303a2 0x23741c484cd1846) (w 0xfac2e485690bb6 0xd7c08083df07da 0x3408286730152 0x19ec2318005002a)) (q (w 0x19ca029c005020a 0x3404781050812 0x14c02fc7dd002a 0x1640064005800a) (w 0x1d5428e8029011e 0x5860b0803280a7 0x84e01984490851 0x11142f785a90841))) (w 0xb6438d898d133a 0xf4405487110e2e 0xf7c2cb84630516 0x2198076))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312449737668424247267662166745110),(1,15975668589028874379286),(2,1040451373173202975),(5,2332729674414459505956166010355734),(6,1753174),(7,100066095161398),(8,10847144921538958262311),(9,986406528108871734),(10,1761313),(12,563013182521401386),(13,1751941489014988806),(14,1414163272303001611),(17,118208171581585),(18,66498447071048940483936400),(19,69823546729544850863652978),(21,34456525929045055559090193),(22,3911169165216524091398),(23,8634071641874446803142),(24,102816619053134),(25,1425454),(26,1360112928807968785),(27,8670960626971792859293),(28,463918595677175822),(29,129208120197234),(31,247603725626923168463912689679),(34,23575750736071234615853062),(36,10470162465),(39,102816619135090),(41,69823103444651355968634911),(42,968387732626915470),(43,468430991934283814),(44,127008023109774),(45,12618523262569463603279),(46,1761304),(47,837769593966829599),(48,69823362131476081516896302),(49,10551947481160811274251),(50,102815948431406),(51,842268248410013742),(52,68613440133636077340803186),(53,267897818497450872452845131512372643123698294908338182),(61,102265050841121),(62,413),(63,15532676472404940611606),(67,1441281085924556832),(74,517967839459205205),(76,170435509936150),(77,517962341498150937),(78,1277980),(82,10552501493737053216794),(85,27202970916779489044283398),(87,1058470170803527726),(90,10469253151),(97,842274297670320242),(99,385056),(100,1450016),(101,128649974259743),(102,70730683554865774146175009),(103,119859250413600),(104,114912857931809),(105,1053962173465280527),(109,134155116961906),(111,954878582408495218),(112,166029410222094),(114,1288047087694594070),(115,1288047087694594062),(116,1288047087694561294),(117,1288046537603203086),(118,87421509443607),(119,129207784415402),(120,253969),(123,100616052662414),(126,86871888756769),(127,61484056442545548688442607980019204146),(129,70730646931632084994351118),(132,118210050850999),(134,2176927492972508094490),(136,579421832738645061460455710750),(139,986407079609893021),(143,1612415116274950179),(144,14905419600110310195234),(147,118211594076249),(149,62868385780973069826007071),(150,127008761249990),(151,12081004712),(154,7637875372410832822414),(155,12214255644),(158,777520040665255825968759955489),(160,56220991170780567198687263),(161,10847144907794660253702),(166,990910679505698961),(167,50583642456090),(168,12765845015779298992207),(171,8389091360),(172,1058466322848104562),(174,569514684466311547505743290383),(175,1950106471098531871),(176,1040432129304018990),(177,129208120172751),(178,8523328116583991533599),(179,127008761127078),(180,4612203982418153529373),(182,1072086299343593208860675162126),(183,126458401571015),(184,4612167953620597448730),(185,927828392979128367),(187,119857237147681),(188,7342497225312352008643822783381510),(189,1032495794575179479080858001434),(190,175925820104729),(191,470998320466051795553780915749505871372314),(192,12215099446),(195,391843407305375775),(196,1441254145944322078),(197,12550840477),(198,13873563895874768879689),(199,8486488680432690905202),(200,134152364900435),(201,1053944578527313966),(202,114859537981668596111482906),(203,113809185431598),(204,175933739204640),(205,471006293420127573605149673973784644960262),(206,247614305093061503704348508170),(207,247615514129584102973477502990),(208,8043708259925788049435),(209,4193041049794897175314912476793960184888877135),(210,1040432130981879922),(212,12618554794363857715222),(213,571990564581474041834592534559),(214,118209782210674),(216,11437445244293988343833),(218,14429905010),(219,32342566095827116572925966),(220,8523220016995036815386),(223,792729752825872427),(224,102258473967647),(225,14698561693),(226,130874743193300608701693983),(230,202317387653161),(231,1824012830639841356),(233,102815008792726),(239,222653386407942),(245,1396163716931960857),(246,34458075451054643992690728),(247,1378164162030895155),(248,15168135282),(249,120960775880785),(251,6936818041063652671602),(252,224852409663494),(254,13208692997978871095366),(255,12282388594),(256,12550824050),(257,118209782366374),(258,1040432131384664087),(259,93698613920561149874987046),(261,9664692273),(262,115461137539186),(263,1058472920253874290),(264,1824012830304206920),(265,1058472918306930734),(266,702630269064798268),(268,60152252585683965715824872773671714847),(272,247723820377620494),(274,162180246880262),(275,69823841746828046554751146),(276,129207382008015),(277,1425440),(279,119852807495711),(280,175934411194400),(281,87421711687726),(283,265742616732360726),(284,91276150149420264703877134),(285,12618410663782283427871),(286,102262299623482),(287,563008783400951850),(288,517946396431958042),(301,8634058098081557733406),(302,311),(303,11437499287489785290777),(312,116560917356658),(314,71032915320550245952512142),(316,12215115830),(317,1837523629186318408),(319,216056316641286),(320,940931148534594608229803065378),(321,4612176968516769316898),(322,14942272545964605792262),(323,927828394321231905),(324,70730683775565250262589585),(325,8523219964218478682138),(327,1040449725315334286),(328,4612212999512006131746),(329,986402131404865678),(330,8523328107793737719923),(331,14228791441),(333,37783175096029308653264927),(337,846853145309220564802562342919),(338,14698537165),(340,12618036865563303231567),(341,3691241495),(343,121510733422799),(344,7626495531045719975364556572917794),(346,100059249369111),(351,170160293181962034983775773326484263157766),(352,69822365984779753204473971),(354,522480784801194034),(355,8389091376),(357,4206118886174890213382),(359,986406526230118514),(363,222853085496281290389990891535),(366,10551893420373029634070),(367,4612136428972492152866),(368,12282224797),(369,21475328047),(370,986407629835854027),(371,30226244908204568443682832),(372,14832853192),(374,37782916810078830373175330),(375,1558296054712582170),(378,13356496664934795034666),(379,1630361895557537869),(383,6899870500373311791134),(384,124258908258418),(386,12322888959833724805134),(387,68723436552224),(388,792311851387529059206137544738),(389,842273747042017394),(390,2176931999320511864846),(391,1540279456911376406),(392,108207347285611608764243998),(395,14832697501),(396,1657384043480326221),(398,104575441073425443669098511),(399,409870999954382877),(400,68723436544032),(401,1504246261309063182),(402,7896026205543435853850),(403,1504245711217672206),(404,1540278906820018198),(405,990912328974418034),(407,10604216353),(411,100615985537169),(415,103916399558813),(417,128652524994609),(418,842274846687944858),(419,8321769503),(420,1612406874165796902),(421,1540279456911474710),(426,1777768),(428,4612167953621134778447),(429,8523382166934332252302),(430,102815746965618),(432,10604380193),(433,1522279351986061395),(434,111829918476949987696984103),(435,1058466322848104590),(438,120410819158130),(441,4243021385370123370522),(442,6862891420187701469210),(443,14430134386),(444,14698569842),(448,30226244885683270161145890),(449,96217939001489),(451,117659959279639),(452,1558295504352788506),(453,2515308503280075520234416035397666),(454,986391685037818015),(455,9663946783),(456,1058472920589369458),(457,17594266599438),(458,113813010899089),(461,68727195131964),(464,8523287577596651708530),(465,491552),(467,10604478497),(468,113260167282749),(469,32342123373969347006685210),(470,216190376380383246),(471,8389550168),(473,3691397142),(474,47832447205401),(475,1035946125620854898),(477,950360),(479,121510733488343),(487,940943845724080294949532033122),(488,1630431714076123171),(489,127005942538415),(491,1053962723153625202),(492,113255671062606),(494,950376),(495,432),(497,420),(499,175930249535535),(500,93698650796019503876988959),(501,416),(502,428),(503,424),(504,17594266632214),(505,1504253408134668358),(506,86871082532894),(507,117658347823134),(511,1777767),(516,63225878470678),(517,68727262109773),(518,720969),(523,68727195009084),(525,32989308665882),(526,1693479918091288630),(528,393248),(529,355810211233259546),(530,481918149437308975),(531,68726658039856),(532,127008761110703),(533,4026925088),(534,1035907085977788447),(536,517972787932512298),(537,11806627855084101566494),(538,1441254145943535646),(541,6899870500374049988638),(545,194620672491619),(546,194621209362531),(547,194621209395299),(548,129208120270962),(549,15705358563),(550,15436898419),(551,15705333875),(567,563013181917323351),(577,12322906976431257542670),(579,3288653839),(582,15638003880),(589,32989308600346),(599,843864),(600,11585118278274758623263),(601,12765556771658379026443),(602,15435980888),(603,13208904686951492796474),(606,788217906391629969),(608,13873626950668336824372),(614,1666451723256750181),(620,124808731189362),(621,134155586912370),(622,134155586650226),(623,134154512908402),(624,846820508149126327687409426454),(629,852056),(636,13208386729563971575887),(637,846820507706404471567714803734),(645,1017933926604423282),(646,124259042738290),(654,409860003831472150),(655,14315123789751604543522),(656,282280554242613596177798856738),(659,15089887040847405711394),(660,86869271273502),(661,8634004010904221769771),(663,3514655),(664,3547451),(665,11409670193),(667,96768164479022),(672,3547423),(673,14499591230488700059682),(674,100617193644201),(677,59485062437019639940397353020015870024),(678,70730646931632093517963423),(679,3186983),(687,1548320),(692,3547439),(693,3186995),(695,1058470169796796570),(696,17044175241230),(698,3383607),(699,15168397426),(703,14765744330),(706,47834259308566),(714,100059517992992),(715,3547457),(716,4243233054552609906714),(717,93702598165046504173453352),(719,355810211233259542),(720,175930249535520),(724,1842027226665984034),(725,10551929453568162258970),(727,129207784661199),(728,202317387915281),(729,396364600662482975),(730,1053962173465280654),(731,1053962723153895575),(733,3514703),(737,7600878300365559554063),(740,517964540790104090),(742,1504317188130594886),(743,23019192408),(746,12765664862997775466522),(749,3514715),(753,68175559647255),(756,103367400792108542871592982),(761,247724370334834713),(764,86867257516055),(767,3416427),(769,3481963),(770,120410080764018),(771,486447589735653418),(773,1540278906819698713),(775,202317387923503),(777,262161),(779,1666400589322010674),(780,3449203),(781,51509653890049695051188111275354030114),(783,120960977182834),(785,68727262240828),(786,63779392602162),(787,126457998663854),(788,115460667228248),(790,1053945129088696474),(791,128657021952174),(793,16617195862012337906097615701350277143),(796,282280554353321082217820389410),(797,34458075469070690897117216),(798,927840490828922958),(801,104576031409769848825667615),(802,7018293144695921463842028973703194),(803,4243215057748501389391),(806,103366643630194),(807,134153036587122),(813,463919145969901590),(816,79172689879056),(818,1540278906014588953),(823,1017916332539568242),(834,124256894992498),(837,3501372182542923114841585913212142767185428520),(863,846779546565165170),(870,58830449360938),(875,1099006964489633906),(880,16375799922),(882,1053962723153895598),(884,65894058065325255209631776),(885,12617998506),(886,103366643654770),(888,463909248217505814),(892,12322780866295170981919),(898,15167873138),(902,11141234737),(908,990912328974811250),(921,100063879880727),(924,70730646877534465519370282),(925,1058472920119394418),(927,1693473321020981338),(929,103366643671197),(930,1657393389530382383),(931,13577857567431432994846),(934,1693479914332643358),(938,409860003831472142),(944,846779546565034098),(951,124259243876466),(953,129208119681138),(955,1058448728514576498),(957,196819561537571),(958,247605539200129040543652315146),(959,1040432130981847154),(961,124257364795506),(964,100616455315570),(965,113811198836895),(966,86446239720618523787714592),(968,14429937823),(969,202317388120111),(970,1053962167894270027),(972,491568),(976,113260301500449),(978,1693479914332651550),(980,86871082672158),(981,4026794001),(982,12483526717),(984,8486322015906839584791),(985,1540347076943732758),(986,70729761325728686972256298),(987,8043618185727237677083),(988,69521277926230652866912298),(989,50031738830877),(990,3481959),(992,1612351895698726950),(998,119309226369078),(999,8634112154473641828406),(1002,517963990832963606),(1003,91277847448039477437923375),(1005,1040427732532715665),(1006,12214255649),(1007,116009215451293),(1008,1035945575932575886),(1010,11142297321521979711530),(1012,12617969311018801094687),(1013,12483739702),(1014,21475221536),(1015,8389550183),(1018,126451152937062),(1022,129207314800791),(1024,1040455770481934478),(1025,1040440377856114857),(1026,11142315338119512449038),(1027,113812742217870),(1028,96217938968721),(1031,175930249535536),(1032,102260554784826),(1033,86871887847452),(1035,12483526688),(1042,932341340871843994),(1045,3449143),(1050,3416379),(1051,86322065391674),(1058,1058470169796755610),(1059,8043744286519219970071),(1060,3481903),(1074,1040432131183337622),(1075,3416445),(1080,120411020517559),(1083,932341340804694166),(1088,120408805474463),(1089,100059652210717),(1093,1445719259778662482),(1094,127008761389254),(1098,1040432130981970062),(1102,128653330300989),(1103,196819494158374),(1104,8633787858466026315806),(1108,3481969),(1115,1053962723422486682),(1116,103366643867802),(1118,563013731270230048),(1119,563013731270000669),(1120,8486484158686758821927),(1127,102816753819802),(1134,3416435),(1135,1053944579131490446),(1136,116009215451290),(1140,25233776728),(1145,120410953302203),(1148,96218677321870),(1150,120960977658043),(1152,108202698242195238399959087),(1153,113257550340174),(1155,1058466323049865370),(1156,1711436585058926652),(1158,1035946125889749142),(1162,3449191),(1165,1040455773099507878),(1173,1515693),(1178,8486430115490425069607),(1179,206715971362841),(1180,1693422187086274585),(1181,102816619479190),(1187,1035928531287408799),(1210,118210050842790),(1211,10551929440923711389721),(1214,2028466291749516060052333485178886),(1220,175930249314333),(1230,175930249486368),(1238,61057653792546199668441134),(1240,1396163716932059167),(1249,87421510402081),(1250,3514711),(1253,3547447),(1261,196819494387782),(1262,14161477815),(1263,127008761110694),(1264,111829881506892948957519927),(1266,104576695564619044209549341),(1274,1040428282691272873),(1280,127000640020519),(1287,108203104088588605979025455),(1295,1693479916211699770),(1298,1711436585595920476),(1304,21476384800),(1306,916177787583101432530488442964),(1309,1630361895557636173),(1311,127008761258150),(1312,16443408573),(1314,86446239720618523787264014),(1316,4612212995665527406632),(1319,932346290217803935),(1320,932332544577454225),(1321,175930249535529),(1322,7600896314764337471503),(1323,14021219025409400537148),(1324,1657393389329047629),(1326,118761685901513),(1328,8486479672687237652682),(1331,128656685768782),(1333,1040445877025063113),(1334,1711436585595797564),(1336,10551929453568162258958),(1337,127006881923177),(1345,113812741644303),(1351,127008761372879),(1352,127008090284239),(1354,127008023109787),(1362,102816485294234),(1365,1058448728716075162),(1366,1666400589322141778),(1369,117659958239255),(1372,1035927981598785678),(1373,1044962122311000233),(1377,8670987648019868377263),(1381,981886981669904411),(1382,114363102445643),(1394,16443449524),(1395,1040455772025569454),(1399,1040450824827379878),(1403,166029410254886),(1407,1396179110363324454),(1411,1053944575707963435),(1412,206716575572072),(1426,118208238706845),(1441,1053929182612791326),(1443,202317388111920),(1444,202317388111919),(1449,12765628834750780792858),(1454,1058472916629209118),(1455,117660227149882),(1458,70730646931632093518160014),(1462,837769590141607959),(1463,1058466322848276625),(1465,13208386729564038815782),(1468,8043618171438351753274),(1469,96768767614991),(1472,1035941172315086919),(1473,100616052662429),(1476,15436054633),(1478,126458199326809),(1481,128658296356969),(1486,86867391995934),(1492,124806650757288),(1494,25233883239),(1496,990912328102273181),(1503,118209849516210),(1504,981871589849776161),(1509,128657222615129),(1510,1396179110363324438),(1514,963872585442344983),(1519,1396163716931960863),(1524,1396146124410445865),(1528,1441280530733031472),(1529,126454441230369),(1531,14497276083),(1534,129207784399023),(1539,846779545021571226),(1545,116010759012502),(1553,203417369329699),(1555,109412029908202684592807978),(1556,87421711728782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc10c81ab0e15 0x6ae067800507d6 0xecc2cd808b0449 0x31c0ea81d70c72) (w 0x1c44379842104e6 0x150403189cb0b2e 0xfac2ff83d107be 0x89615587028433)) (q (w 0x17141b1808f0fd5 0x190c5a9837f03f2 0x1d5428e8041044a 0x18c1e882190152) (w 0xfb42ed83df0a82 0x33c37483eb0bfe 0x118c06a803b0356 0x7141ef40cf800a))) (q (q (w 0x26c20d5c0050456 0x12c02c800d0c72 0x272c0ea81d70caa 0x10841d180f10066) (w 0x1b1c37980c707be 0x6ac06780050e22 0x164029859480b3 0xa3a029c1ab019e)) (q (w 0x204423865d0096 0x31c11b80f10066 0x6ac029870f0df6 0x1660e08053819e) (w 0x8b2067c14b11bd 0x3ac04081ab83fe 0x15040a580cf0052 0x164054803b07be)))) (q (q (q (w 0xeac3d040cf800a 0xec06780330196 0x5400680590152 0x19ec029800501aa) (w 0x6fa065c053020a 0x964407849b038e 0x2a41ef85970d0e 0xb1c39e40cf8052)) (q (w 0x33c01981d10086 0x2a42b88bdf0262 0x1f74047810500b2 0x541ef89cb001a) (w 0x41433d80530196 0x1401d405980a6 0x4d41788332800b 0x15a434188050052))) (q (q (w 0xd3c01981d107be 0x14339838f0512 0x41406a83a701f6 0xbc2065c05900a6) (w 0xe3c1ca804b026a 0x1406a83a701f6 0x201202cc05300b2 0x4cc12a8765007e)) (q (w 0x203c5f8811d03c6 0x19cc1d98bdf05c6 0x272c02c803303a2 0x4141ef85970ad2) (w 0x5400687dd011e 0x1602980cb000a 0x10c01982750851 0x10a4019403f8052))))) (q (q (q (q (w 0xa2a02cc0c700a7 0x1d448340cb813e 0x1ff40a588651826 0x1eb420b871a80eb) (w 0xff2067c401082a 0x32e38580cf0196 0x4d604e80a10515 0x4d448188bd0e79)) (q (w 0x1420084150f5a 0x32e00280cb0afe 0x27c0a58c1307f5 0xe4c14580330102) (w 0x1c2c01f80cf018e 0x6f209ac0cb000a 0x10a40a5849f0192 0xcc0e8830c8193))) (q (q (w 0x4d4065803f0192 0xeb4102863c8193 0x1440e3854503b6 0x127c44a81bd0052) (w 0x6fe06a84290296 0x6fc01983210e79 0x32606581350192 0x110c51a837b052d)) (q (w 0x5042f785c5087a 0x9843d685a90caa 0x3c427483c70c32 0x8f41f183a30842) (w 0x1c2c37980cf0e36 0x141ed87110d8e 0xe64231848f0192 0x2841b987ea8197)))) (q (q (q (w 0x1022067c09d0f5a 0x32c067800f0556 0x30416b40cb8192 0x23c40b83f10726) (w 0xf6c363870b0de6 0x3c0478408826b 0x32c0068135019e 0x142a064c0050192)) (q (w 0x83a065c4490ee6 0x1406480cb06f2 0xba41578a6a8193 0x1406482eb0afe) (w 0x2540f382b08193 0x1f431084e909a6 0x6ca04ac3e30c32 0xcc01f816b03a2))) (q (q (w 0x10fc21484a10946 0x294c28784a9012a 0xf7c2c686310ad2 0x964274841700fa) (w 0x41400686870cda 0x19cc3d080c9002a 0xfe06480d5020a 0x23c20481c10191)) (q (w 0x54006803f0fba 0xe9c20a82290192 0xfe00280c901aa 0xe9c04ac4150c3d) (w 0x1406a80c90197 0x113c02c403f807e 0xb3c0064059807e 0x108c0c38081013e)))))) (q (q (q (q (q (w 0x32638586f30b3e 0x153c15182e30285 0x75c2d4851f0b8a 0x1f42c6879903aa) (w 0x2bda067c3ed138a 0xefc01341358232 0x9ca013c4110826 0x163420a81418f5a)) (q (w 0x2041c941bf80fa 0x237c26c802910ca 0x6e4214809f07f6 0xfc0df822b0296) (w 0x3820dcc00500b2 0x14ac08641c594aa 0x71407080d90086 0x3861ef856901aa))) (q (q (w 0xcc070813113bd 0x6e401f844f0852 0x73419d82ec81c3 0x1c6c25581d10e8a) (w 0x1824388870b0e2e 0x384065410d80fa 0x32e06a80050372 0x10f41e383af0d0d)) (q (w 0x199a070c41501f6 0xd3c30786630956 0x41c08280e10672 0xcc03e8609016a) (w 0xfc22780590852 0x2d202cc0cb000a 0x1640dc80cb812a 0xb5c3854059800a)))) (q (q (q (w 0x10241c983f10d8e 0x50400782ab0182 0x141ed807d0b1a 0xaac11b400f80b2) (w 0x15ac0f7859a8183 0x98c0eb851f0a9e 0x1c6c2108273133a 0x1c4436386f30192)) (q (w 0x20ac007800508c6 0x16403e858d07c6 0x205c0608180801f 0xd6a007c059001e) (w 0xb9438c404b8096 0x1640c088168183 0x1c5c1cd871a8193 0x34408823c81c3))) (q (q (w 0xfc227800f151e 0x34064808f046e 0xfc007844f151e 0x2a4401380c08283) (w 0x2400b8044804f 0x61c1c983f10056 0xc5438886c70c76 0x340478237011e)) (q (w 0x140a080c9004e 0x16402f400f801e 0x1400780cb001e 0x137c0928ae4800b) (w 0x1fa423d8357091a 0x2f7c0988aef02ca 0xecc4e2882b03c2 0xf1c04783ed07c6))))) (q (q (q (q (w 0x9e3dc8738801f 0x243460981310691 0xaa4150819a8057 0x121c210404586be) (w 0x245402a8299113e 0x3fa02ac02907c6 0x1fbc38a40598882 0x3061558bcc80bf)) (q (w 0x25c52280550055 0xf34383800d10e2 0x14bc06a86870182 0xf8c48a882b07da) (w 0x12d41e3876d0e36 0x55c02f402b800a 0x32015c02b000a 0xfec19583570c16))) (q (q (w 0x202fc4150d0e 0x1a9204bc03901c6 0x2841f689c500be 0x27c0158acb0e36) (w 0x754104838a80bf 0xe8c2578a1f03ae 0xac03e86210842 0x1438a86c70e22)) (q (w 0x149c30e84c08143 0xa45b280d28183 0x32e3c6800c8193 0x24340fe83570639) (w 0xf8c48a83ed0bb6 0x2043ab87550e7a 0x1d5402a876d07e2 0x1db41f880810eae)))) (q (q (q (w 0x14015805f0142 0xfb429780d50196 0x15602f83f10e66 0x32050c18f059d) (w 0x39c01480a10bc6 0xfb41f8852f0102 0x15402f802b000a 0x17e01581b480ab)) (q (w 0x18ec090813f0509 0x1c54387826303ae 0x168413987110d8e 0x16344ce87b70842) (w 0x16845b640cb80fa 0x1f42c680cb07e2 0xac02a800500be 0x12dc24081a280bf))) (q (q (w 0x182438887150542 0xfb44e2807d0c42 0x168400683e3122a 0x1f42c6802b091e) (w 0x32e02a800500be 0x14cc273849f09b9 0x1f840ff8421143e 0x34e014807d0c42)) (q (w 0xa1409081d70841 0x3406980e9011a 0x16344ce83ed0a5e 0x34e03e86c70e22) (w 0x34c0ea82630855 0x32c0d085a10e1e 0x17c03e858d01aa 0x32e02a802b000a))))))) (q (q (q (q (q (q (w 0xf8c48a82a103f9 0x2f52069c3f10102 0x32c0ab83f101aa 0xb2a065c05500be) (w 0x2f7c4d880a7027e 0x1c5438786f30b56 0x32c2d0802b000a 0x1634297882b133a)) (q (w 0x3403e83ed07c6 0x196a065c05500be 0xb6401c80e31022 0x125c169839481c7) (w 0x75c0ec877d0caa 0x2d245a3803303aa 0x29c07181a10956 0x1c3c388860901aa))) (q (q (w 0x38e03e858d133a 0x1c5c07189770ce5 0xfb4297800d0e2a 0x17c1f585ff02ae) (w 0x17e0658055000a 0x2aa065c1bf0655 0x400f808d1312 0x1f42c683db012e)) (q (w 0x14341ab823a8003 0x1c2c0ac844b0a16 0x27c065800d0002 0x1b1c015805f00aa) (w 0x141f689c50e2a 0x2f5401480a08003 0x41f880e70102 0x17c01583ed0a5e)))) (q (q (q (w 0x1540ab800501aa 0x7e106812e8003 0xa842f4808d0335 0x176c4e285bb0c8e) (w 0x3545f9402b87da 0x17e002800100ab 0x47c02f802b0cf5 0x133448a8105001a)) (q (w 0x400a83e30c32 0x406a87a1000a 0x704054867a812f 0x10f2050c001020a) (w 0x3541b0834f14c2 0x1004169801501f6 0x5400685c90baa 0x28433d83ed0bb6))) (q (q (w 0x40828005012e 0x2860548672812f 0xf432d83cb12f9 0xe2401c80dd0082) (w 0x18ca01ec015001a 0xf8415485850796 0x27142028403007a 0x3415083ed0bb6)) (q (w 0x73c2814041802a 0x1f431082ef05aa 0x2a62f683ed0bb6 0xf40e783e10551) (w 0x16ec2f680a907e6 0xa841f685db138a 0xf2054c015001a 0xa845a982d907e6))))) (q (q (q (q (w 0x227a01ec015001a 0xe74075897d0012 0x1032055c39f0796 0x32e00a800d0796) (w 0x282071c4f314ad 0xc12050c001020a 0xb6c06e808d00d6 0x16ec08f803d0cb6)) (q (w 0xf8c48a83ed0bb6 0x111a035c015001a 0x176c2dd803d0152 0xf8c48a877b07da) (w 0x1cf45c089db0eca 0x245400a800d0902 0x2ac035403d87c6 0x540068a5905b6))) (q (q (w 0x1dec297807d0c12 0x53c1f189150902 0x2941f685db05de 0x28401e83ed0a5e) (w 0x400a809700be 0x38c184406b800a 0x12bc38583cb04b2 0x1ac20284030082)) (q (w 0x18c4310858d001a 0x25c050803d00fa 0x245402f84810ef6 0x14000801507c6) (w 0x10622c8bac807b 0x17c03e8621007a 0x1ae1a38000807b 0xa7c1e585b303d9)))) (q (q (q (w 0x12c416f819501c6 0x1634339825914a6 0x14c403e86310c42 0x2454240877b07be) (w 0x141c27f40a987c6 0x12bc1e582e7098a 0x3405484050806 0x18843048105020e)) (q (w 0x120418a801500fa 0x28401e806b0082 0x1f4310805f012e 0x4082867b0002) (w 0xf1c19c8116807b 0x3407d865b060a 0x2eb402f4041802a 0x1ac03e862109d2))) (q (q (w 0xa5c1e3811680d7 0xfec1ab836d0696 0x3407d809f01ae 0xa1a04bc415002a) (w 0x35c06c80970082 0x17341fc404181aa 0xca41e38357022e 0x16a050c415061e)) (q (w 0xb4c08b83f9078e 0x37418280390672 0x3407d82a10142 0xfb44e285bb002a) (w 0x17c02080a5082a 0x27142dd852f00d6 0x3541d3801507da 0x45a01cc03d0002)))))) (q (q (q (q (q (w 0x1541b0834f07fe 0x3ec06a83a70072 0x601e8001000a 0x13aa01cc1d704ed) (w 0x19ca01ec13114e6 0x36411c40418136 0x17e5bd803280b7 0x1ae39b83d911d1)) (q (w 0xfc204dc4af0e29 0xb44f040a18556 0x97c33d402d8122 0x2bfc1b284fe814b) (w 0x26a054c1e909d2 0x120402b409b96be 0x22433940578276 0x345af80408157))) (q (q (w 0x3560a280328083 0xca074c1850065 0x52c01940eb837a 0x11e023803281ff) (w 0xca083c1bb0065 0x51c019404d809a 0x5060ee8032827f 0x18ba0a2c8f90065)) (q (w 0x69c3134147834e 0x53e55c80328297 0xca0acc1a715cd 0x2b0c019416593ea) (w 0x61e43b8032830b 0xca0c7ca4f0065 0x153401941959012 0x6860d386d68337)))) (q (q (q (w 0x251a0d1cb6f0065 0x7dc01941b5834e 0x6ee0d3862c8373 0xca0dec4bd0065) (w 0x15bc01941bf9556 0x71641280328383 0xca0d3c1a70dc9 0xbfc01941db9576)) (q (w 0x78e3bb803283bb 0xca0f3c77f0065 0xe0c01941ed97fa 0x7de113803283df) (w 0xca0fcc3d30065 0x1f6c01941fd9002 0x8261608032840b 0xca106c43b0065))) (q (q (w 0x1a401940038006 0x6960d2803280d3 0xca107c78b0065 0x1d40194219852a) (w 0x12e025803280eb 0x32019c2890065 0x540204225802a 0x199450081ea8083)) (q (w 0x89e33988110a06 0xd2a01ec2990079 0x2240f084e70322 0x345e583b5126e) (w 0xfb44e2807d0c42 0x71c29b41918d06 0x272c57f84210262 0x94c060422987be))))) (q (q (q (q (w 0xe8c31081d703aa 0xc22060c07d0842 0x2c41b3422b89e6 0x55c3604237809a) (w 0x411cc6ad02af 0xa4418c83088477 0x75c16f87a501c6 0x22a4433858d0c42)) (q (w 0x1f43cc83c90796 0x120425783ef07d6 0x96435d86b70d4e 0x89412fc6c104af) (w 0x98e00086ad0476 0x8a2119c2330ca9 0x2e2433380c1008e 0x8cc2d086d90eca))) (q (q (w 0x10841d181d90f5a 0x31c131807d0b1a 0x19941e685ce8183 0x2a434342298542) (w 0x18844e58619171a 0xf7c1f184b5076a 0x5404d81e900fa 0x122054c0c1044a)) (q (w 0x8aa0d1c2370346 0x1164343825914b2 0x12bc5d682290792 0x1884304858d0902) (w 0xf8c48a811f00fa 0x7ac07180ce8453 0x1db434082590112 0x32c08f82290eb2)))) (q (q (q (w 0x18c44e5891500d6 0xf7c1f1858d0c42 0xf6c04d81a300fa 0x98c0608225002a) (w 0x3ec10740cf8152 0x68e13180c1023f 0x26c03580cb0451 0x18840608225002a)) (q (w 0x842035c1a300fa 0xa040908403080a 0x203c07180cb03aa 0x1db43a8825914a6) (w 0x1ac38a86d30eb2 0x1f42c686210c62 0x15c035c0c1019e 0x1db202bc0c1044a))) (q (q (w 0x163402b871507ce 0x2f3202bc06b00fa 0x2ac10f406b8bf2 0x10840e385370262) (w 0x134a04dc3df1396 0x1952055c45908a6 0x108404d81d9008e 0xf7c4e5806a8137)) (q (w 0x764011865480d7 0x26c2108691001a 0x8e03e858d1312 0x205a001c0830005) (w 0xfc11c40838226 0x8cc3d640cf80ae 0x44c59241a383b2 0x33e06788170227)))))))) (q (q (q (q (q (q (q (w 0x15c01f806b0d59 0x32035c0cf001a 0x1ae03580cf0136 0x94c0aa81190c35) (w 0xe8c2108aff04aa 0x186405583df1396 0x1ac04dc1e907c6 0x72035c05708c6)) (q (w 0x154413f854304aa 0x122c27682070286 0xeec41a89cb0122 0xfac1ef83b309d6) (w 0x185c360401d83d2 0xecc00e88dd073e 0x1adc353822507d6 0x118c00ec6ad03d2))) (q (q (w 0x33e0358057007e 0x3b20a1c04100d5 0x5560f483b3015a 0xecc04081950091) (w 0x33c035815503d2 0x2b4079406b8286 0x5c12040cf8102 0x5b409081af03be)) (q (w 0x9541298aff17d2 0x8943cc89cb0122 0x7440f483df0766 0x1ab435386b7018e) (w 0x246063806a802f 0x90413781af02d9 0x4644e1809f0836 0x18640408aff0156)))) (q (q (q (w 0xf7c1f183b31396 0x10404840ab83d2 0xfc03580170156 0xea00bc09100ae) (w 0x15c00b84490aee 0xfe00086ac802f 0xdd2020c0bb030d 0x14a202bc09f0162)) (q (w 0x964219406b8002 0x20c10740918d82 0x2f3402b80ec8107 0x26e231809a80af) (w 0x892002c0050039 0x1244016401d814a 0x90420485d50042 0x308c4f083ed0bb6))) (q (q (w 0xf8c30c822506be 0x27c07683b28043 0xf7c4e5801d0042 0x26c01f401d83d2) (w 0x8638d80230152 0x86010809b0151 0x8405484630009 0x10040f98426800b)) (q (w 0x8f4512826f078e 0x1f431880fb01c2 0x1c6c00b87170042 0x118c02b801c8047) (w 0x141ef89cb0152 0x4d2002c0230042 0x31c002401d8236 0x73417d82ec8043))))) (q (q (q (q (w 0x7443a284ab144a 0x182438887170e36 0x15a400e807d0c62 0x8e002801707be) (w 0x5c03e858d17e1 0x3b4360402d8046 0xb1c204809f00b6 0x840168599084a)) (q (w 0x8c0f483df0ad2 0x84011813d000a 0x141ef89cb0a62 0x10840d18272800b) (w 0x1f42c680010d5a 0x13cc1c04021818e 0x2eb40658b4714b2 0x182438886c70902))) (q (q (w 0x16141be807d0c42 0x19540ca80810cb6 0x83c38582a10b62 0x12ac01f80fb0e2a) (w 0x1f430487170e36 0x8e0108225002e 0xb604080990325 0x272c4e282270045)) (q (w 0x1f41ef83ed0c42 0x1952010c021044a 0x1eb4056834114a2 0x4340e6879905da) (w 0x1f425584270c12 0x840e8803f0e36 0x5c36387110e2e 0x8e30f825a8043)))) (q (q (q (w 0x4201ec03d0cc9 0x147c0f586650a9e 0x44c01c8687001a 0x9543d686d90eca) (w 0x272c4e2825904a6 0xf7c1f683a30b1a 0x55c060846300fa 0x4606380210002)) (q (w 0x28ec0e7840d04f5 0x16a409083851492 0x242423181d50c46 0x10d4529825901c6) (w 0x1a9c35b86c104ae 0x17fc01080010d7a 0x18842c683eb10ce 0x5c008822500fa))) (q (q (w 0x654023802c8073 0x5c1ef89cb0072 0x199c0878686805b 0x15e20082de808f) (w 0x188c27387df09bd 0xecc0f0804704b2 0x6440168049019e 0xe400a80fb000a)) (q (w 0x4600b80110042 0x17bc222801b0d99 0x2409985270a3e 0x2c1c3eb880515ee) (w 0x2fc412982550eca 0x140e882e3101e 0x7403e858d0042 0x4400b83df0ad2)))))) (q (q (q (q (q (w 0x9840e58520800b 0x163413984210436 0x261ef89cb00fa 0x4607d88e10601) (w 0xf7c4e5803d03d5 0x9e200bc3ed138a 0x24c0b0401b800a 0xb604980408043)) (q (w 0x64a01cc1ad0335 0x143f5403d809a 0x16e310874c8083 0x1a2a04cc00100fa) (w 0x18c407181d503ae 0xc1c2cb85310c42 0x1b041ef807d04b2 0x26400086ad0d6e))) (q (q (w 0x195204cc48f000a 0x5f404e409b8c26 0x5f434c40a580ba 0x1f8416985d50cf6) (w 0x165c2ed80a5001a 0x30a401683df07da 0x65404d8187013e 0x10404c804d0126)) (q (w 0x24ac0ad801e8137 0x26c0c7878900ee 0x10404c8093030e 0x26602680f6803f) (w 0x26401f800104bd 0x7c07d82250fba 0x65c1fa401f800a 0x24545b981310326)))) (q (q (q (w 0x1af435d83e30902 0x20e041801f0002 0xe204dcb650b69 0x104041823b005a) (w 0x1ea43a3402d803e 0x15c36040398902 0xadc0b782b9087a 0xe41a78197100e)) (q (w 0x1a9c35b807d0c12 0x47c01f80010d76 0x7c01680fb002a 0x2441af888a803f) (w 0x1ab410c843f0d6a 0x84c029807500d6 0x1040b1800d0002 0x134010402d803e))) (q (q (w 0x86020801f005a 0x8ea016c44f00a5 0x10407f8021007a 0x8641b04021803e) (w 0x1f7407d80990426 0xfe00f80050042 0xf7c2cb80330311 0x1401087dd0002)) (q (w 0xfc01e803f003e 0x7c01087dd01fe 0x86063801f800a 0x1f42c681d10869) (w 0x19a2019c001003e 0xf6343867b02d2 0x1eb438d8b79082d 0xfc085803c807f))))) (q (q (q (q (w 0x16343d682e2807b 0x1f745c1801f00fa 0xcc01080fb000a 0x13e448183dc803f) (w 0x861f787bd0902 0xce39883d909f5 0xcc1508b8d09c1 0x2e7425740338352)) (q (w 0x1060498194807f 0x205a026c1151101 0x6e11d801b05c2 0x894335806b126d) (w 0x2d7403e86210002 0x15e00d800104c6 0x10fc24984010045 0x59c5a182591212))) (q (q (w 0xb41d381f90d82 0x1f7435886ad01fe 0xfbc30186bd000a 0x7c00d83eb10ce) (w 0x163421a401f8002 0x7c0e8800100fa 0x1f72000c26300ae 0x4002801b0082)) (q (w 0x1f7407d81b4803f 0x400f80050036 0x8e1708048803f 0x6c3ee8001003e) (w 0xf404e401f800a 0x13419b82250076 0x6c3ee8001003e 0x5d43dd401f800a)))) (q (q (q (w 0x1ec0bb8bf1013a 0xcdc03e858d03a2 0x1f74026801f0082 0x7e00080050036) (w 0x143ee80230001 0x8d4000c01f0036 0x1f42c68086800b 0xbac302401b8002)) (q (w 0xbac057844d0002 0x78c000401f8002 0x1dc45c98b088047 0xa4a016c07d0c42) (w 0x16ac538809f0052 0x10c400c82d30e0e 0x1e445b403d801a 0xa4a020c001049e))) (q (q (w 0x12ac014849705a6 0xf4380876d14e2 0xfbc30183df0a82 0x64360403d801a) (w 0x15e0fa8000809b 0x2035c2670001 0x3a400040758306 0x20e100800080f7)) (q (w 0x2043c0bf0001 0x2f40004091816e 0x29612280008133 0x2054c0b90001) (w 0x91c00040ab8166 0x2be1258000815b 0x2058c24d0001 0x93c00040b38492))))))) (q (q (q (q (q (q (w 0x1960328000816f 0x205cc1fb0001 0x90c00040bb84d2 0x2fe0028836817b) (w 0x2060c1470001 0x1bac00040cb86ba 0x3864228000819f 0x2074c93b0001)) (q (w 0x61400040ed980e 0x436327800081ef 0x2033c0670001 0x26b4000410f919e) (w 0x45635f80008227 0x2061c0c30001 0x684000411b8cde 0x4860c58000823f))) (q (q (w 0x2084c1090001 0x1bb400041359172 0x50e3a18000827b 0x20a3c2310001) (w 0x6ec00041558372 0x56e5d8800082af 0x20b0c9750001 0x7040004163837e)) (q (w 0x5a62db800082cf 0x20b6c38d0001 0x1d84000416f867e 0x5f60d3800082eb) (w 0x20c1c8fd0001 0xd1400040318062 0x61e0028520830b 0x20c4c1dd0001)))) (q (q (q (w 0x1dbc000418b8742 0x36e06d8000831f 0x20c9c1ed0001 0xf3c00041958f06) (w 0x6860f880008337 0x20d1c1f70001 0x193400041a7954a 0x6b63c880008353)) (q (w 0x20dcc2090001 0xdc000406180c2 0x6ee0e98000806f 0x20dfc3e90001) (w 0x1a400041c1841a 0x72e185800080d3 0x20e6c8f30001 0x140bc4001809e))) (q (q (w 0x160028008809f 0x194a004c145025d 0x19c00441458f56 0x112c2bb4009834e) (w 0x3961c380e480cf 0x1c1a0bcc55f0165 0x4220e7c7cf155a 0x2b2084c161030a)) (q (w 0x86c380416184a2 0x6438341d38f82 0x157c0d441d78e02 0xe4c047814483bb) (w 0x77e5338738828b 0x39a0f1c44d01ed 0x154c0458487050a 0x15042cd821d0436))))) (q (q (q (q (w 0x1104027408b9396 0xfbc301876d0ee2 0x13e1ef854100c6 0x60c1728a5d05d1) (w 0xf402d4063839a 0x5ac031802d00fa 0xaac1c9401f803e 0x100453687070d82)) (q (w 0x1e403e83fb0c62 0x53c05b82510052 0x2ca00fc01f019e 0x1e42c6803d9462) (w 0x7c03d88b700fa 0x16c0b3804080b7 0xfea00fc01f089a 0xfd2020c41106da))) (q (q (w 0x8c033405b828a 0x11340c9401f803e 0x1aec02686bc80c7 0x1d5c00c8752809b) (w 0x29c40e740678ea2 0x3404d835f0052 0xf8c30c83ed0a5e 0xf1c2408058819f)) (q (w 0x108408c84b50116 0x54c01681d703a6 0x78402b8071025e 0x13403380cf02f2) (w 0xf7c4e5806502d6 0xf8c30c83ef0f7a 0x1fd202cc01f00c6 0x71c13b408b984e)))) (q (q (q (w 0xb40458026819f 0x180c0b581df00ce 0x7c02c806307de 0x4c406780ea804f) (w 0x94405881e103a6 0x1f42c6802d04e6 0xfbc3de83df1396 0x1ed2013c063004e)) (q (w 0x65c02d40598226 0x3404d805b8052 0x9c0d48251031e 0x22e00f807b0896) (w 0x17e538805f02bd 0x17c37d80590e0d 0xbcc0b5818f001a 0xfb4297808b00f6))) (q (q (w 0x9c03d844b07be 0x2d0c3034059803e 0x1af436086b10d6a 0x17c067805880bf) (w 0x7c03e858d0116 0x4da00fc07b02d6 0x39c53888470146 0xfb4297800d0726)) (q (w 0x1c1c4f286f680b3 0x1bec0c087030d1e 0x9c00f80ca8117 0x9e0eb8702803f) (w 0x27c01380a10099 0x9e03d816b003e 0x152a067c087003d 0x102c0c6846f0806)))))) (q (q (q (q (q (w 0x1ad44508481144a 0x1aec35e86c10a52 0x14bc3de80e70d6e 0xfb41f786210c62) (w 0x53c014831500fa 0x9c00f809f00c6 0x2840454027819e 0xfb42ed801f013e)) (q (w 0x33c01381e30117 0x9e03e86210e9a 0x63c04f80c901cd 0x3261f6852f0896) (w 0x324355818f07ed 0x7c2258027019e 0x1bc1db40c98036 0x1b044c4868881d7))) (q (q (w 0x33c04540e581ca 0x1e92045c01b0192 0xe241ab84db09ce 0x22c35886b504b6) (w 0xfb42ed844b004e 0x27c067807d0c42 0x6e064801b003e 0x8a00fc091074d)) (q (w 0x2ac1d3402380c6 0x22e011801b004f 0xe6a064c14106c1 0x33e112804d037e) (w 0x2bc27482510c45 0x272c19780cf02d6 0x33e3ee802d07be 0x10b400c80f10ccd)))) (q (q (q (w 0xca414c85b5032e 0xfb4047835f138a 0x894016804d00ce 0x33a078c16b0fba) (w 0xd82067c01b0116 0x2ac07e4113832e 0x7c078814f032e 0x3c600d808b019e)) (q (w 0x466045844b0341 0xa6c3b640f181e2 0x1d343a88737026f 0x1884112802d0042) (w 0x6c067801f00fa 0xe200dc08b01e2 0x462010c6bb0312 0x444358401b8036))) (q (q (w 0x4dc3b440398d76 0x22e03381df0bd2 0x107404486130c95 0x33e03e8621001a) (w 0x107410e81e10079 0x165c4e58621019e 0x7bc0d683df00fa 0xf600d80a90036)) (q (w 0x27140b480330021 0x1c40b1844b07da 0x340e280f30102 0xf407d801b035a) (w 0xc2008c01b0152 0x6e008831500c6 0x1d4201ec0870045 0x1ef40bd831101a6))))) (q (q (q (q (w 0x7fc01883ef07d6 0x454128800d0002 0x2ac1d3809d01d6 0xf407b843f089a) (w 0x27c00d807b0022 0x157c09a40018046 0x1cc074401b8022 0x2d40b781c301aa)) (q (w 0x2dc0b5801b009a 0xc400081350172 0x26a011c011062a 0x8c00d80150226) (w 0x157c057401b8002 0x27740c2822c8047 0x19400880b902d2 0xf600d8001116e))) (q (q (w 0xf4031c0b9016d 0x194084403d8022 0xac15f40738022 0x40c1c4833d0f2a) (w 0xd7c06e80d7011a 0x176c4e282250116 0xfbc30183d107da 0x1864266806703be)) (q (w 0x5ac2af802b87c6 0x44059844b032a 0x1cc22581950072 0x4008801b007a) (w 0x4403180110172 0x39c00383f08037 0x6a003c3ed0a5e 0x49c25a4039810e)))) (q (q (q (w 0x80c5df822300ee 0xf600d80a50022 0x65c05580fd01cd 0x27c000809b0052) (w 0x99410a40738036 0x1c02780ab013a 0xf403981df0056 0xfb4297803900ce)) (q (w 0x6c0b5809f009a 0x422587050002 0x5841d140078036 0x2ac00d4007800e) (w 0x1c0108101013a 0x2e4000807d0c12 0x41c07440018022 0x4008809301f2))) (q (q (w 0x2a400880b9016e 0x66429b40018002 0x1af41cd86c0800f 0x1b402580248023) (w 0x420a81c306de 0x70408088128037 0x3ec152801b0043 0x2f0409580108037)) (q (w 0x11f40cb8299065a 0x484097813f03fa 0x8422780650002 0x58c00d80b304a2) (w 0x4547800d02f2 0x1a00dc163089e 0x1e1ef805b0b2e 0x86020837901bd))))))))) (q (q (q (q (q (q (q (w 0x2a441bb83d501bd 0x1c23985b4804b 0x9440b1800780b6 0x2cc012800d0342) (w 0xae3868798804b 0x12543cc84ab0415 0x180c0158197019a 0xe9c034813f07de)) (q (w 0x68421f8021004a 0x400d80b304a2 0x197200dc16b02c6 0x199c1a18659047e) (w 0x2f7c098891a8043 0x5422780010022 0x272c1288163044a 0x5e43ee80b307be))) (q (q (w 0x66c01040118036 0x61a010c6670cc6 0x4743ae877101c6 0x12542558794804b) (w 0x26c41eb80250d9a 0x7540ec80210312 0x894128816b0f32 0xf7c4e585970fba)) (q (w 0x180c03e86310c42 0x1a1421f816307de 0xe9c035812f02a6 0x10fc17a80650166) (w 0x1ac1f786850c06 0x440598179074e 0x2dc0b1816b0036 0x6e17483fa8023)))) (q (q (q (w 0x65c00d805907e9 0x2a3c0fe8a3f0052 0x4fc03c807b089e 0x440328057025e) (w 0x11fc1aa401b8002 0x4fc48d81db17ee 0x1940008057025e 0x4400d807b089e)) (q (w 0x4fc08981fc8037 0x1940008057025e 0x17a010c07b089e 0x272c03c88b71362) (w 0x8943ee802107be 0x1ec0b581e10036 0x4600880830022 0x2ba00dc407117d))) (q (q (w 0xf7c2cb80111462 0x65c05d80fc8043 0x2bc0d38009025e 0x622012c0110042) (w 0x4bc02880bb016a 0x9405781a70012 0x592004c0210022 0x401080090192)) (q (w 0x28c0b840098022 0x1c1c37b86fb0d1e 0x1722008c6ab0e06 0xc9435a86c1080e) (w 0x340558087013a 0x1ec2278001151e 0x22010c009013e 0x28402f4025810e))))) (q (q (q (q (w 0x1bc03b83c10f9a 0x84004816b013e 0x1912015c02500f6 0x94015800d02fe) (w 0x841f6852f0bb6 0x9c03d8009013e 0x23c44140218012 0x1e03d83f1000e)) (q (w 0x1c35a801b0d81 0x43404e800d09ce 0x4f40438a950e0a 0x8400480bd013e) (w 0xc00840078002 0x11cc02e805f07be 0x1c140378077078a 0x2f40b58087027a))) (q (q (w 0x1c000807b0012 0x24407240038042 0x165c1f6852f013e 0x36004800307be) (w 0xc006832500bd 0x1ec004816b013e 0x2f409e4003800e 0x8400183a70012)) (q (w 0xe1ef8597028e 0xe00180270011 0x113c03d80b90345 0x4001800780a6) (w 0xacc14682708013 0x5d4087812f0316 0xc418a80c30356 0x3fc0ff820300ca)))) (q (q (q (w 0x240ff81a303ce 0xe000800300a6 0x403281b903b9 0x188c02340098006) (w 0x6ec370819109ce 0x1ec13c81ad0012 0x1940dc81a904a2 0x6a413680010006)) (q (w 0x1940dc812f040a 0x2ba004c0030002 0x8a006c12302de 0x6f402440118012) (w 0x184006801101f6 0xc0008009035a 0x3ca004c0090196 0x163413980fb0dc2))) (q (q (w 0x554128821700fa 0x2409281290372 0xc05480030002 0x69400080070013) (w 0x600080030012 0x283a001c44d01c1 0x1c1c3b687711712 0x260638000800f)) (q (w 0x2bdc0d987e502b9 0x2442487dd03a2 0x422685af07de 0x1ec406c800a801b) (w 0x6cc3f288c10d76 0xfbc42481d115ee 0x5426687dd044a 0x4600083eb11ba)))))) (q (q (q (q (q (w 0x5ac000800d018e 0x1c00c8bf2801b 0x31c1f787bd005a 0x360b5800d0002) (w 0x2d1c02a40198046 0x182400084ab03a2 0xc016800700fa 0x18843de80190e9a)) (q (w 0x4006807d07de 0x7840b580b68007 0xfbc42481b2800f 0x115422b8792801b) (w 0x405c81568033 0x67419d819e8037 0x10c2c284b30792 0x1cf436c835f0faa))) (q (q (w 0x861f685db0eae 0x1e62005c00b0e61 0x1f74011c1d1037e 0x24411283df1396) (w 0x240808001013a 0x8940118000804b 0x27c011c3df1396 0x41f6852f05ba)) (q (w 0xbb2013c225011e 0xf240f281330506 0xecc5ef840b09fe 0x9c0e889030e62) (w 0x1fc00e80190042 0x15a44e586090c42 0x941ef807d07c6 0x2411287dd011e)))) (q (q (q (w 0xe9c00440198002 0x134421f812c8043 0x96143890306a6 0xce401280430645) (w 0xd2c14c83c7022e 0x70c1ab80fb0b0a 0x16ec20a815b05a6 0xf8c30c83ed138a)) (q (w 0x127c0314025844a 0xce421e888d089e 0x3ec37c83230532 0x1c312402785a6) (w 0x9c0e88903001a 0xfb42dd802501ba 0x70c20a835702b6 0x64004801f074e))) (q (q (w 0xa6c34140078002 0x9611280150e7e 0x7840b580ef0159 0x94162800d087e) (w 0x19ec27481d108de 0x89403e862102e6 0x240008007020a 0x2a012c0090f42)) (q (w 0x9402180dd01b2 0x1c1f18619099a 0x2411280150002 0x52c0e1400788c6) (w 0x400380190042 0x1a04022867a8017 0x16ec0198085011a 0x13341f685db138a))))) (q (q (q (q (w 0x5411283e30c32 0x2c1ef8569003a 0x1e8400480070002 0xbac06040078012) (w 0x840e1841502b6 0x2c2005c0070002 0xe2200cc0750176 0xfb42ed85711506)) (q (w 0x8e05f8022804b 0x5ac006c1d10019 0x135c0f08027816e 0x5641f18619087e) (w 0xa64012809f01b2 0x4011835f0b0a 0x1c11287dd011e 0x4aa011c0210012))) (q (q (w 0x894003829901a2 0x78440140258012 0xae21f8ba909ae 0xac23e8149025d) (w 0x4d405d806b004a 0x8bc1af83e30c32 0x89400580210046 0x8e01080ab0012)) (q (w 0x27c2b881af17bd 0x1f740018011011e 0x401183df1396 0xe004800b044a) (w 0xa6440380290019 0x46112834f0256 0x144420180e30561 0x10b43338661168e)))) (q (q (q (w 0xd40a9801103a2 0x4d40b5812f04a2 0x2ac09080b70032 0x188430485970172) (w 0x15a400e807d0c62 0x4117822507be 0x66017843c8023 0x1f5406b8acd0ba9)) (q (w 0x4ac14c8019078e 0xfb42ed80fb069e 0x8bc0088361044a 0x8c00380210006) (w 0x19aa001c00b0012 0x1f431086c11272 0xe00482250006 0x2003c935043d))) (q (q (w 0x3d40388029004e 0xc00480fb01e6 0x1a001c0030152 0xeb42ba85c30086) (w 0x1e3f681d10b1a 0xdc28583910299 0xe9c1b08091082a 0xc01d844901f6)) (q (w 0x1bea008c0090017 0x604009868f063e 0x400382b51566 0x7442f940078006) (w 0x1c33b86f7126a 0x12003c0110002 0x1b0409d84210392 0x1a9c35b86ab0d76))))))) (q (q (q (q (q (w 0x440008003000e 0x1e15086f0800b 0x1f743d0838717e6 0x440028015044a) (w 0x46c4ee40058002 0xc0ff84490e76 0xc4021800c8023 0xc0e5816b0002)) (q (w 0x8941d38bf3007e 0x1600280110012 0x17b40ce844505ed 0xa1424180a7064e) (w 0x19ec09c835905b2 0x272c2ff809717be 0x6dc2b885bb138a 0x1a0c1f683df07d6))) (q (q (w 0x884082867d0d0e 0xd843d083870086 0x5411283a70fba 0x400280030012) (w 0x27143d98628801b 0x2e741da83ed03c2 0x2400a8225070e 0xc006866b0d56)) (q (w 0x400a80c6801b 0xc421180008027 0xeac33d40158006 0x894082801f0d06) (w 0xc0188001002a 0x14006801b013e 0xeec273811e801b 0x4c00686b3173a)))) (q (q (q (w 0x160018001000a 0x5b40208a4101b5 0x3607d80030132 0x22434f80070d29) (w 0x9440a182250216 0x403e858d05c6 0x120448a8900800f 0x1c33b868107c6)) (q (w 0xec0008225000a 0x140018009001a 0x5f4003c00504f2 0x544076400d8002) (w 0x31412883a9113a 0x9440a18177013a 0xfb42c685db05c6 0x1400480fb00fa))) (q (q (w 0x1e0068001000e 0x3600080110369 0x3ec00680a90035 0x1600280070012) (w 0xc5a003c0030129 0x3c21e8019055a 0x89407d800b000e 0xd841a787dd074e)) (q (w 0xc00283150062 0x9745ef40078012 0x40038bf30276 0xc400487dd044a) (w 0x1e0018005062a 0x5c5f9825d0361 0x1f74003866b173a 0xc40008009044a))))) (q (w 0xe0018005062a 0x2407d80a901d9 0x94417140038006 0x403e858d0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539081 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u73 Z1280 73),Z2329,Z3805⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),(R u60 (R u56 Z2652 56) 60),(R Z3934 u76 76)⟩,⟨(R u32 Z780 32),(R u98 Z1932 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4044⟩,⟨Z1053,(R u34 Z2128 34),Z3589,Z1053⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1367 u31 31) u59 59),(R u63 Z2398 63),Z3858⟩,⟨Z621,Z1763,(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1981 u55 55),Z3324,Z4083⟩,⟨(R u82 Z1119 82),Z2175,Z3637,(R u82 Z1119 82)⟩⟩,⟨⟨Z318,(R (R Z1473 u31 31) u61 61),Z2499,Z3882⟩,⟨Z671,(R u34 Z1811 34),(R u56 Z2875 56),(R Z3980 u126 126)⟩,⟨Z938,(R u56 Z2027 56),Z3467,Z4116⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3699,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z403,(R u32 Z1513 32),(R u98 (R u82 Z2587 82) 98),Z3912⟩,⟨Z733,Z1875,(R Z2962 u123 123),Z4022⟩,⟨(R u82 Z1007 82),(R Z2086 u9 9),Z3538,Z4147⟩,⟨Z1235,Z2281,Z3745,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1306 18),Z2348,Z3826⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),(R u60 (R u56 Z2664 56) 60),Z3940⟩,⟨Z788,(R u98 Z1942 98),Z3195,Z4051⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2148 98),Z3596,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),(R Z2404 u48 48),Z3862⟩,⟨Z634,Z1770,Z2753,Z3963⟩,⟨(R u82 Z910 82),Z1985,Z3331,Z4093⟩,⟨Z1130,Z2183,Z3644,Z1130⟩⟩,⟨⟨Z335,(R (R Z1496 u95 95) u125 125),Z2525,Z3886⟩,⟨Z717,(R u98 Z1829 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3989⟩,⟨Z952,Z2041,Z3493,Z4121⟩,⟨(R u32 Z1184 32),(R u60 Z2226 60),Z3718,(R u32 Z1184 32)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1534,Z2604,(R Z3918 u76 76)⟩,⟨(R Z749 u31 31),Z1886,(R u60 Z2966 60),Z4027⟩,⟨(R u82 Z1012 82),Z2093,Z3543,Z4153⟩,⟨Z1248,Z2294,Z3763,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1323 82),(R u112 Z2356 112),Z3830⟩,⟨Z532,(R u98 Z1739 98),Z2719,Z3945⟩,⟨Z805,(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64),Z4057⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3616,(R u18 Z1081 18)⟩⟩,⟨⟨Z306,(R (R (R Z1445 u76 76) u96 96) u124 124),(R u112 Z2476 112),Z3873⟩,⟨Z648,Z1789,Z2761,Z3969⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z3339,Z4104⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2194 u59 59),Z3665,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1500,Z2541,Z3900⟩,⟨Z722,(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z4002⟩,⟨(R (R Z967 u67 67) u81 81),(R u112 Z2052 112),Z3500,Z4127⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u60 Z2243 60),Z3724,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),(R Z3923 u76 76)⟩,⟨(R Z772 u111 111),(R (R Z1903 u69 69) u97 97),(R u60 Z2977 60),(R Z4033 u126 126)⟩,⟨Z1032,(R u73 Z2100 73),Z3564,(R Z4161 u126 126)⟩,⟨Z1262,(R Z2302 u61 61),Z3784,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1341,(R u112 Z2370 112),Z3837⟩,⟨Z557,Z1746,(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),Z1960,Z3318,Z4062⟩,⟨(R u82 Z1107 82),Z2170,Z3620,(R u82 Z1107 82)⟩⟩,⟨⟨Z310,Z1455,(R u128 (R u112 Z2480 112) 128),Z3877⟩,⟨(R u73 Z656 73),Z1799,(R (R Z2801 u120 120) u126 126),Z3974⟩,⟨Z934,Z2011,Z3460,Z4109⟩,⟨Z1158,Z2205,Z3684,Z1158⟩⟩,⟨⟨Z362,(R u32 Z1504 32),(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨Z726,Z1866,Z2958,(R Z4015 u126 126)⟩,⟨(R u82 Z997 82),Z2065,Z3521,Z4141⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2273 u76 76) u124 124),Z3738,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2644 u123 123),(R Z3929 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1910 34),(R (R Z3017 u124 124) u126 126),Z4039⟩,⟨Z1044,(R u73 Z2109 73),Z3575,Z1044⟩,⟨(R u73 Z1271 73),(R (R Z2323 u111 111) u125 125),Z3791,(R u73 Z1271 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1288,Z2335,Z3806⟩,⟨Z518,(R u34 Z1714 34),(R u56 Z2654 56),(R Z3935 u76 76)⟩,⟨Z782,(R u98 Z1936 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4045⟩,⟨Z1058,(R u34 Z2131 34),Z3591,Z1058⟩⟩,⟨⟨Z288,Z1375,(R u63 Z2399 63),Z3859⟩,⟨Z622,Z1764,(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨(R u82 Z906 82),(R Z1982 u55 55),Z3325,Z4087⟩,⟨(R u82 Z1120 82),Z2177,Z3639,(R u82 Z1120 82)⟩⟩,⟨⟨Z320,Z1481,Z2511,Z3883⟩,⟨Z675,(R u98 Z1826 98),(R u56 Z2878 56),Z3981⟩,⟨Z940,(R u56 Z2030 56),Z3488,Z4117⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3703,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z404,(R u32 Z1515 32),Z2594,Z3913⟩,⟨Z735,Z1877,(R Z2963 u125 125),Z4023⟩,⟨(R u82 Z1008 82),(R Z2088 u9 9),Z3539,Z4148⟩,⟨Z1236,Z2283,Z3750,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1311 u28 28),Z2349,Z3827⟩,⟨Z529,(R u98 Z1735 98),(R u60 (R u56 Z2665 56) 60),Z3941⟩,⟨(R u32 Z789 32),(R u98 Z1943 98),Z3196,Z4053⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2151 98),Z3613,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z302,(R (R Z1392 u95 95) u123 123),(R u112 Z2472 112),Z3864⟩,⟨(R Z643 u9 9),Z1777,(R u56 Z2755 56),Z3964⟩,⟨(R u82 Z912 82),Z1988,Z3333,Z4097⟩,⟨Z1132,Z2185,Z3649,Z1132⟩⟩,⟨⟨Z336,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),(R Z3895 u76 76)⟩,⟨Z719,(R u98 Z1836 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3993⟩,⟨Z961,(R u112 Z2042 112),Z3495,(R Z4123 u126 126)⟩,⟨(R u32 Z1187 32),(R u60 Z2231 60),Z3719,(R u32 Z1187 32)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1548 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),(R Z3919 u76 76)⟩,⟨(R Z750 u31 31),Z1892,(R u60 Z2968 60),Z4028⟩,⟨Z1023,(R u73 Z2094 73),Z3553,Z4155⟩,⟨(R Z1256 u9 9),(R Z2297 u61 61),Z3765,(R Z1256 u9 9)⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1325 82),(R u112 Z2357 112),Z3832⟩,⟨(R u73 Z550 73),(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3947⟩,⟨(R u112 Z807 112),Z1955,(R (R Z3201 u61 61) u64 64),Z4058⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3617,(R u18 Z1083 18)⟩⟩,⟨⟨Z307,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u128 (R u112 Z2477 112) 128),Z3874⟩,⟨(R u73 Z650 73),(R (R Z1794 u67 67) u97 97),(R u56 Z2767 56),Z3970⟩,⟨Z922,(R (R Z2008 u111 111) u119 119),Z3341,Z4106⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2195 u59 59),Z3666,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u32 Z1501 32),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z723,Z1852,(R (R Z2934 u59 59) u61 61),Z4005⟩,⟨Z970,(R u112 Z2055 112),Z3505,Z4128⟩,⟨(R u56 Z1192 56),(R Z2245 u48 48),Z3732,(R u56 Z1192 56)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2636,(R Z3924 u76 76)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1904 u69 69) u97 97),(R u60 Z2978 60),Z4034⟩,⟨Z1037,Z2102,Z3570,(R Z4166 u126 126)⟩,⟨Z1265,Z2307,Z3786,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2380 u126 126),Z3841⟩,⟨Z572,Z1751,Z2732,Z3953⟩,⟨(R u18 (R u1 Z836 1) 18),Z1963,Z3319,(R Z4064 u126 126)⟩,⟨(R u82 Z1109 82),Z2171,Z3632,(R u82 Z1109 82)⟩⟩,⟨⟨Z314,(R (R Z1469 u31 31) u61 61),(R u128 (R u112 Z2481 112) 128),Z3879⟩,⟨(R u73 Z657 73),(R u34 Z1800 34),(R (R Z2805 u120 120) u126 126),Z3975⟩,⟨Z935,(R u56 Z2014 56),Z3462,Z4111⟩,⟨Z1167,Z2211,Z3686,Z1167⟩⟩,⟨⟨Z383,Z1507,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨Z728,Z1867,(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨(R u82 Z998 82),Z2067,Z3524,Z4142⟩,⟨Z1211,Z2276,Z3739,Z1211⟩⟩,⟨⟨(R u73 Z455 73),(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),(R Z3930 u76 76)⟩,⟨Z777,(R u34 Z1916 34),(R u60 Z3085 60),Z4040⟩,⟨Z1046,Z2117,Z3577,Z1046⟩,⟨(R u73 Z1273 73),(R (R Z2325 u111 111) u125 125),Z3792,(R u73 Z1273 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u18 Z1293 18),Z2337,Z3809⟩,⟨Z519,(R u34 Z1715 34),(R u60 Z2655 60),(R Z3937 u76 76)⟩,⟨(R u32 Z783 32),(R u98 Z1937 98),(R (R u60 (R Z3097 u28 28) 60) u64 64),Z4047⟩,⟨Z1064,(R u34 Z2134 34),Z3593,Z1064⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1381,(R u63 Z2401 63),Z3860⟩,⟨Z628,Z1768,(R (R Z2750 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨(R u82 Z907 82),(R Z1983 u55 55),Z3327,Z4088⟩,⟨(R u82 Z1121 82),Z2179,Z3641,(R u82 Z1121 82)⟩⟩,⟨⟨Z323,Z1490,Z2512,Z3884⟩,⟨Z687,(R u98 Z1827 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3983⟩,⟨Z948,(R Z2033 u48 48),Z3489,Z4118⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3706,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z405,(R u32 Z1516 32),Z2597,Z3915⟩,⟨(R Z747 u31 31),Z1880,(R (R Z2964 u123 123) u125 125),Z4024⟩,⟨(R u82 Z1009 82),(R Z2089 u9 9),Z3540,(R Z4151 u126 126)⟩,⟨Z1239,Z2285,Z3752,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1316 82),(R Z2351 u48 48),Z3828⟩,⟨Z530,(R u98 Z1736 98),(R (R Z2699 u120 120) u124 124),Z3943⟩,⟨(R u32 Z791 32),(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),Z4054⟩,⟨Z1076,(R u98 Z2152 98),Z3614,Z1076⟩⟩,⟨⟨Z303,(R (R Z1393 u95 95) u123 123),(R u128 (R u112 Z2473 112) 128),Z3866⟩,⟨(R u73 Z645 73),Z1778,(R u56 Z2756 56),Z3965⟩,⟨(R u82 Z914 82),Z1991,Z3335,(R Z4101 u126 126)⟩,⟨Z1135,(R Z2191 u59 59),Z3651,Z1135⟩⟩,⟨⟨Z346,(R Z1498 u125 125),(R (R Z2538 u81 81) u97 97),Z3896⟩,⟨Z720,(R u98 Z1837 98),Z2912,Z3995⟩,⟨(R (R Z964 u67 67) u81 81),Z2044,Z3496,Z4125⟩,⟨(R u56 Z1189 56),(R u60 Z2233 60),Z3721,(R u56 Z1189 56)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1552 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),(R Z3920 u76 76)⟩,⟨Z751,(R (R Z1900 u69 69) u97 97),(R u60 Z2969 60),Z4029⟩,⟨Z1025,Z2096,Z3559,(R Z4157 u126 126)⟩,⟨(R Z1259 u9 9),(R Z2299 u61 61),Z3773,(R Z1259 u9 9)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u82 Z1329 82),(R u112 Z2359 112),Z3833⟩,⟨(R u73 Z551 73),(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨(R u112 Z812 112),Z1958,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4059⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),Z3618,(R u18 Z1094 18)⟩⟩,⟨⟨Z308,Z1447,(R u128 (R u112 Z2478 112) 128),Z3875⟩,⟨(R u73 Z651 73),(R (R Z1795 u67 67) u97 97),(R u56 Z2768 56),Z3971⟩,⟨Z924,(R (R Z2009 u111 111) u119 119),Z3385,Z4107⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2196 u59 59),Z3668,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u32 Z1502 32),(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z724,Z1854,(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨(R u18 Z971 18),(R Z2060 u120 120),Z3510,Z4130⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u112 Z2250 112),Z3733,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),(R Z3926 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),Z1905,Z2990,Z4036⟩,⟨Z1038,(R u73 Z2103 73),Z3572,Z1038⟩,⟨(R u73 Z1267 73),Z2309,Z3787,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2394 63),Z3849⟩,⟨Z578,Z1752,Z2736,Z3954⟩,⟨(R u18 (R u1 Z838 1) 18),Z1971,Z3321,Z4079⟩,⟨(R u82 Z1113 82),Z2172,Z3633,(R u82 Z1113 82)⟩⟩,⟨⟨Z315,(R (R Z1470 u31 31) u61 61),(R u112 (R Z2483 u111 111) 112),Z3880⟩,⟨Z660,(R u34 Z1801 34),(R u56 Z2871 56),Z3976⟩,⟨Z936,(R u56 Z2017 56),Z3464,(R Z4113 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3691,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z388,Z1509,(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z729,Z1872,(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R u82 Z999 82),Z2070,Z3525,Z4143⟩,⟨Z1214,Z2277,Z3741,Z1214⟩⟩,⟨⟨Z471,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),(R Z3932 u76 76)⟩,⟨Z778,(R u34 Z1917 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4042⟩,⟨Z1048,(R u34 Z2119 34),Z3578,Z1048⟩,⟨Z1274,(R (R Z2326 u111 111) u125 125),Z3801,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),Z2339,Z3823⟩,⟨Z520,(R u34 Z1719 34),(R u60 Z2656 60),(R (R Z3939 u76 76) u126 126)⟩,⟨(R u32 Z785 32),(R u98 Z1938 98),Z3194,(R Z4049 u126 126)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2145 98),Z3594,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1389 u95 95) u123 123),(R u63 Z2402 63),Z3861⟩,⟨Z633,Z1769,(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨(R u82 Z909 82),(R Z1984 u55 55),Z3328,Z4091⟩,⟨Z1129,Z2181,Z3642,Z1129⟩⟩,⟨⟨Z334,(R (R Z1495 u95 95) u125 125),Z2513,Z3885⟩,⟨Z707,(R u98 Z1828 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3985⟩,⟨Z950,(R u112 Z2039 112),Z3491,Z4119⟩,⟨Z1182,Z2223,Z3716,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1532,Z2598,(R Z3917 u126 126)⟩,⟨(R Z748 u31 31),Z1881,Z2965,Z4026⟩,⟨(R u82 Z1011 82),Z2091,Z3542,(R Z4152 u126 126)⟩,⟨Z1242,Z2287,Z3756,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1319 82),(R Z2355 u48 48),Z3829⟩,⟨Z531,(R u98 Z1737 98),Z2700,Z3944⟩,⟨(R u32 Z794 32),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z4055⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),Z3615,(R u18 Z1077 18)⟩⟩,⟨⟨Z305,(R (R (R Z1443 u76 76) u96 96) u124 124),(R u128 (R u112 Z2475 112) 128),Z3868⟩,⟨Z647,Z1780,(R u56 Z2757 56),Z3967⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1997,Z3337,Z4103⟩,⟨Z1141,(R Z2193 u59 59),Z3661,Z1141⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1499 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3897⟩,⟨Z721,(R u98 Z1839 98),Z2922,Z3997⟩,⟨(R (R Z966 u67 67) u81 81),(R u112 Z2046 112),Z3498,Z4126⟩,⟨(R u32 Z1190 32),(R u60 Z2239 60),Z3722,(R u32 Z1190 32)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u32 Z1620 32),(R (R Z2619 u55 55) u59 59),(R Z3922 u76 76)⟩,⟨Z752,(R (R Z1901 u69 69) u97 97),Z2971,Z4031⟩,⟨Z1027,(R u73 Z2097 73),Z3560,Z4159⟩,⟨(R Z1260 u9 9),(R Z2300 u61 61),Z3774,(R Z1260 u9 9)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1332 82),(R u112 Z2368 112),Z3835⟩,⟨(R u73 Z554 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨(R u112 Z818 112),Z1959,Z3317,Z4060⟩,⟨(R u82 Z1103 82),Z2166,Z3619,(R u82 Z1103 82)⟩⟩,⟨⟨Z309,Z1453,(R u112 Z2479 112),Z3876⟩,⟨Z654,(R (R Z1796 u67 67) u97 97),Z2789,Z3973⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),Z3445,Z4108⟩,⟨(R (R Z1155 u31 31) u55 55),Z2198,Z3680,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z353,(R u32 Z1503 32),(R u34 (R u18 Z2560 18) 34),Z3904⟩,⟨Z725,Z1860,(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨(R Z995 u28 28),Z2064,Z3517,(R Z4132 u126 126)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u112 Z2254 112),Z3735,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),(R Z3928 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1906 34),Z3001,Z4038⟩,⟨Z1039,(R u73 Z2106 73),Z3574,Z1039⟩,⟨Z1268,Z2311,Z3789,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2396 63),Z3854⟩,⟨Z618,Z1754,Z2745,Z3955⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),Z3323,Z4081⟩,⟨(R u82 Z1115 82),Z2174,Z3635,(R u82 Z1115 82)⟩⟩,⟨⟨Z317,(R (R Z1471 u31 31) u61 61),Z2488,Z3881⟩,⟨(R u73 Z663 73),(R u34 Z1810 34),(R u56 Z2872 56),Z3978⟩,⟨Z937,(R u56 Z2021 56),Z3465,Z4114⟩,⟨(R Z1178 u119 119),(R Z2218 u111 111),Z3697,(R Z1178 u119 119)⟩⟩,⟨⟨Z401,Z1510,(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨Z731,Z1874,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨(R u82 Z1000 82),Z2076,Z3536,Z4144⟩,⟨(R (R Z1230 u96 96) u120 120),Z2278,Z3742,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u73 Z492 73),(R u34 (R u1 Z1668 1) 34),Z2647,(R Z3933 u76 76)⟩,⟨Z779,(R u34 Z1922 34),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4043⟩,⟨Z1051,(R u34 Z2122 34),Z3579,Z1051⟩,⟨(R u73 Z1277 73),(R (R Z2328 u111 111) u125 125),Z3803,(R u73 Z1277 73)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
