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
private def s1871702 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 129758144315562) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 1876141) (lf 3473751) (lf 1876141) (lf 1876141)) (node (lf 139100906021045) (lf 1491102) (lf 139100906021045) (lf 139100906021045)) (node (lf 118761685926038) (lf 126458870415456) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 114910844690577) (lf 8389566549) (lf 114910844690577) (lf 114910844690577)) (node (lf 129205167038635) (lf 3359083) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630687948871) (lf 1491118) (lf 56630687948871) (lf 56630687948871)) (lf 120960977617050)) (node (node (lf 50029725442059) (lf 3227907) (lf 50029725442059) (lf 50029725442059)) (node (lf 168228769128482) (lf 3449251) (lf 168228769128482) (lf 168228769128482)) (node (lf 119860593524939) (lf 15033876576) (lf 119860593524939) (lf 119860593524939)) (lf 15101206689)) (node (node (lf 2214830097) (lf 3375425) (lf 2214830097) (lf 2214830097)) (node (lf 101167352135830) (lf 133050571571216) (lf 101167352135830) (lf 101167352135830)) (node (lf 5436465169) (lf 16912957564) (lf 5436465169) (lf 5436465169)) (lf 127558852821190))) (node (node (node (lf 5033287691) (lf 8389500973) (lf 5033287691) (lf 5033287691)) (node (lf 100617059377319) (lf 3539291) (lf 100617059377319) (lf 100617059377319)) (node (lf 1135011022027194524) (lf 14362591318) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510288983) (lf 133056342933606) (lf 6510288983) (lf 6510288983))) (node (node (lf 1466523) (lf 1135041811574325428) (lf 1466523) (lf 1466523)) (node (lf 7315234829) (lf 3375473) (lf 7315234829) (lf 7315234829)) (node (lf 117661570236615) (lf 14362722390) (lf 117661570236615) (lf 117661570236615)) (lf 53332555817045)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 16308953267) (lf 3441021) (lf 16308953267) (lf 16308953267)) (node (lf 15906480331) (lf 15704965226) (lf 15906480331) (lf 15906480331)) (lf 128658297356515)) (node (node (lf 53328528744465) (lf 3522881) (lf 53328528744465) (lf 53328528744465)) (node (lf 12416630952) (lf 1523736) (lf 12416630952) (lf 12416630952)) (node (lf 63228026216531) (lf 15033172035) (lf 63228026216531) (lf 63228026216531)) (lf 1908841))) (node (node (node (lf 96217938927759) (lf 1666395641519816786) (lf 96217938927759) (lf 96217938927759)) (node (lf 7046766601) (lf 3473761) (lf 7046766601) (lf 7046766601)) (node (lf 680003) (lf 15436333158) (lf 680003) (lf 680003)) (lf 5973286937)) (node (node (lf 116560313417877) (lf 2072701) (lf 116560313417877) (lf 116560313417877)) (node (lf 96218744414351) (lf 3506545) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564270279) (lf 15436464230) (lf 14564270279) (lf 14564270279)) (lf 139103322218715)) (node (node (lf 14698373275) (lf 3244303) (lf 14698373275) (lf 14698373275)) (node (lf 12685058227) (lf 9663873040) (lf 12685058227) (lf 12685058227)) (node (lf 1504246261309030414) (lf 13825949774) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 1908965)) (node (node (lf 123705863954589) (lf 3359055) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399583387) (lf 15435874328) (lf 103916399583387) (lf 103916399583387)) (node (lf 16309248211) (lf 123159127523406) (lf 16309248211) (lf 16309248211)) (lf 860233))) (node (node (node (lf 113261375783055) (lf 133605831098546) (lf 113261375783055) (lf 113261375783055)) (node (lf 15637815465) (lf 3359079) (lf 15637815465) (lf 15637815465)) (node (lf 125358554317000) (lf 1425443) (lf 125358554317000) (lf 125358554317000)) (lf 1558296054712647754)) (node (node (lf 14429708439) (lf 2072801) (lf 14429708439) (lf 14429708439)) (node (lf 96218677297294) (lf 3506547) (lf 96218677297294) (lf 96218677297294)) (node (lf 58829979623499) (lf 1491011) (lf 58829979623499) (lf 58829979623499)) (lf 1585320401323098144)) (node (node (lf 87971601793166) (lf 3309861) (lf 87971601793166) (lf 87971601793166)) (node (lf 101717107957927) (lf 12214992912) (lf 101717107957927) (lf 101717107957927)) (node (lf 113813011087502) (lf 1523813) (lf 113813011087502) (lf 113813011087502)) (lf 1612345848116297766)) (node (node (lf 10773348927599370633250) (lf 3490127) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 103366643826842) (lf 12215091228) (lf 103366643826842) (lf 103366643826842)) (node (lf 1540279456911474758) (lf 133055269191766) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 1630362445917470762)))) (node (node (node (node (lf 4764803079) (lf 129207784521898) (lf 4764803079) (lf 4764803079)) (node (lf 1876149) (lf 3490135) (lf 1876149) (lf 1876149)) (node (lf 103916399599773) (lf 1523870) (lf 103916399599773) (lf 103916399599773)) (node (lf 118761685827734) (lf 128657893703776) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 1269911) (lf 8389566517) (lf 1269911) (lf 1269911)) (node (lf 129205167055019) (lf 3391851) (lf 129205167055019) (lf 129205167055019)) (node (lf 47834057990151) (lf 1523886) (lf 47834057990151) (lf 47834057990151)) (lf 120960977551514)) (node (node (lf 155033018785802) (lf 3260675) (lf 155033018785802) (lf 155033018785802)) (node (lf 102816619602099) (lf 3187075) (lf 102816619602099) (lf 102816619602099)) (node (lf 128656686547147) (lf 1491045) (lf 128656686547147) (lf 128656686547147)) (lf 1859683)) (node (node (lf 53328528777233) (lf 3440961) (lf 53328528777233) (lf 53328528777233)) (node (lf 101167352037526) (lf 1294360) (lf 101167352037526) (lf 101167352037526)) (node (lf 6510223433) (lf 13825065027) (lf 6510223433) (lf 6510223433)) (lf 127558852821158))) (node (node (node (lf 1171471) (lf 202317387923504) (lf 1171471) (lf 1171471)) (node (lf 127005875314855) (lf 3318163) (lf 127005875314855) (lf 127005875314855)) (node (lf 175925887369248) (lf 14631026778) (lf 175925887369248) (lf 175925887369248)) (lf 53332287348761)) (node (node (lf 1728667) (lf 25233883240) (lf 1728667) (lf 1728667)) (node (lf 12684992683) (lf 3441009) (lf 12684992683) (lf 12684992683)) (node (lf 126457663258823) (lf 14631157850) (lf 126457663258823) (lf 126457663258823)) (lf 68725987057755)) (node (node (lf 12550660251) (lf 3449251) (lf 12550660251) (lf 12550660251)) (node (lf 16308986035) (lf 3506557) (lf 16308986035) (lf 16308986035)) (node (lf 1695823) (lf 16241836146) (lf 1695823) (lf 1695823)) (lf 133056343867619)) (node (node (lf 6509830169) (lf 3547567) (lf 6509830169) (lf 6509830169)) (node (lf 12416614568) (lf 548888) (lf 12416614568) (lf 12416614568)) (node (lf 133605361377491) (lf 15435874371) (lf 133605361377491) (lf 133605361377491)) (lf 860263))) (node (node (node (lf 113810124972175) (lf 1666395090623021106) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416524455) (lf 3490145) (lf 12416524455) (lf 12416524455)) (node (lf 811075) (lf 15704768618) (lf 811075) (lf 811075)) (lf 123709622509781)) (node (node (lf 1237015) (lf 1711436585662906428) (lf 1237015) (lf 1237015)) (node (lf 96768768688294) (lf 3359091) (lf 96768768688294) (lf 96768768688294)) (node (lf 15638012103) (lf 16241770610) (lf 15638012103) (lf 15638012103)) (lf 123709890977949)) (node (node (lf 1286173) (lf 3522833) (lf 1286173) (lf 1286173)) (node (lf 12685090997) (lf 10604380176) (lf 12685090997) (lf 12685090997)) (node (lf 1504245711217672206) (lf 14362820694) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 1941733)) (node (node (lf 123705863954577) (lf 3408207) (lf 123705863954577) (lf 123705863954577)) (node (lf 102816351084699) (lf 16241279000) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443416787) (lf 133054732320846) (lf 16443416787) (lf 16443416787)) (lf 860201))) (node (node (node (lf 1187857) (lf 2007157) (lf 1187857) (lf 1187857)) (node (lf 15637881001) (lf 3408231) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 1490979) (lf 1630279) (lf 1630279)) (lf 1558296054712647706)) (node (node (lf 14429905047) (lf 2064608) (lf 14429905047) (lf 14429905047)) (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (node (lf 58829979639883) (lf 13825917006) (lf 58829979639883) (lf 58829979639883)) (lf 1585320401323032608)) (node (node (lf 87971601760398) (lf 3326245) (lf 87971601760398) (lf 87971601760398)) (node (lf 101717107859607) (lf 12483428368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712209) (lf 1876154) (lf 1712209) (lf 1712209)) (lf 1612345848116068390)) (node (node (lf 1417385) (lf 3539279) (lf 1417385) (lf 1417385)) (node (lf 102816283967642) (lf 12483526684) (lf 102816283967642) (lf 102816283967642)) (node (lf 1540279456911474710) (lf 123159932829786) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 1630361895557480490)))) (node (node (node (node (lf 1543626759) (lf 8389501035) (lf 1543626759) (lf 1543626759)) (node (lf 125356406571176) (lf 3359067) (lf 125356406571176) (lf 125356406571176)) (node (lf 139100906021037) (lf 1294403) (lf 139100906021037) (lf 139100906021037)) (node (lf 118211594469526) (lf 133055940280416) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 1466519) (lf 7852433461) (lf 1466519) (lf 1466519)) (node (lf 128654538801323) (lf 3441003) (lf 128654538801323) (lf 128654538801323)) (node (lf 56630151012359) (lf 1425475) (lf 56630151012359) (lf 56630151012359)) (lf 120410617757850)) (node (node (lf 10671595675) (lf 3293443) (lf 10671595675) (lf 10671595675)) (node (lf 12550856883) (lf 3375485) (lf 12550856883) (lf 12550856883)) (node (lf 7315496973) (lf 1876150) (lf 7315496973) (lf 7315496973)) (lf 63229100089443)) (node (node (lf 6509830173) (lf 3473729) (lf 6509830173) (lf 6509830173)) (node (lf 100617260679318) (lf 1425432) (lf 100617260679318) (lf 100617260679318)) (node (lf 6510223377) (lf 14362001475) (lf 6510223377) (lf 6510223377)) (lf 127558852591782))) (node (node (node (lf 43431850270727) (lf 202317119488048) (lf 43431850270727) (lf 43431850270727)) (node (lf 127005875364007) (lf 3375457) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 1294437) (lf 581699) (lf 581699)) (lf 5973401625)) (node (node (lf 1728691) (lf 25233883224) (lf 1728691) (lf 1728691)) (node (lf 12685025453) (lf 3457393) (lf 12685025453) (lf 12685025453)) (node (lf 126458200129735) (lf 15033811040) (lf 126458200129735) (lf 126458200129735)) (lf 53332555816989)) (node (node (lf 14698143899) (lf 3482023) (lf 14698143899) (lf 14698143899)) (node (lf 1482805) (lf 3539325) (lf 1482805) (lf 1482805)) (node (lf 1504246261309063238) (lf 16912924796) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 133056612303075)) (node (node (lf 6509830161) (lf 3178821) (lf 6509830161) (lf 6509830161)) (node (lf 103916399648939) (lf 14362001432) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698602707) (lf 15704342595) (lf 14698602707) (lf 14698602707)) (lf 7047274569))) (node (node (node (lf 113811198713999) (lf 134156727894194) (lf 113811198713999) (lf 113811198713999)) (node (lf 15637749927) (lf 3514795) (lf 15637749927) (lf 15637749927)) (node (lf 11953940565911115726914) (lf 16241639538) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 123709622509769)) (node (node (lf 47830433718279) (lf 1711436585126035516) (lf 47830433718279) (lf 47830433718279)) (node (lf 96768768688270) (lf 3391859) (lf 96768768688270) (lf 96768768688270)) (node (lf 1663051) (lf 16912859260) (lf 1663051) (lf 1663051)) (lf 139103053766813)) (node (node (lf 88521357582479) (lf 3244315) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622741) (lf 9663963152) (lf 12416622741) (lf 12416622741)) (node (lf 114363102478478) (lf 14631256154) (lf 114363102478478) (lf 114363102478478)) (lf 2007269)) (node (node (lf 123156108116112) (lf 3440975) (lf 123156108116112) (lf 123156108116112)) (node (lf 846779546229620890) (lf 10604478492) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564368533) (lf 123159664394326) (lf 14564368533) (lf 14564368533)) (lf 128108407095464))) (node (node (node (lf 82209907429036952849072140) (lf 8389566579) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1400875) (lf 3424615) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 1523747) (lf 47834058006599) (lf 47834058006599)) (lf 1558296054712582170)) (node (node (lf 118209782210711) (lf 3162371) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526737) (lf 3375481) (lf 97318524526737) (lf 97318524526737)) (node (lf 50033081278475) (lf 14362787926) (lf 50033081278475) (lf 50033081278475)) (lf 1585320401054597152)) (node (node (lf 87421510402190) (lf 3326259) (lf 87421510402190) (lf 87421510402190)) (node (lf 828762948696850582) (lf 9664225296) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510223439) (lf 15436562534) (lf 6510223439) (lf 6510223439)) (lf 1612345298024710182)) (node (node (lf 1482921) (lf 3359063) (lf 1482921) (lf 1482921)) (node (lf 1548349) (lf 10469531676) (lf 1548349) (lf 1548349)) (node (lf 1540279456911376406) (lf 15369715802) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 129207851638955)))) (node (node (node (node (lf 5033271307) (lf 8389501005) (lf 5033271307) (lf 5033271307)) (node (lf 1368103) (lf 3490139) (lf 1368103) (lf 1368103)) (node (lf 139100906021021) (lf 13825720398) (lf 139100906021021) (lf 139100906021021)) (node (lf 1777753) (lf 16913309820) (lf 1777753) (lf 1777753))) (node (node (lf 1728663) (lf 68727329169461) (lf 1728663) (lf 1728663)) (node (lf 128655344107691) (lf 3285391) (lf 128655344107691) (lf 128655344107691)) (node (lf 127008023109831) (lf 13825851470) (lf 127008023109831) (lf 127008023109831)) (lf 1810525)) (node (node (lf 102815008792731) (lf 3326211) (lf 102815008792731) (lf 102815008792731)) (node (lf 133603213631667) (lf 3416479) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832738507) (lf 15436529766) (lf 14832738507) (lf 14832738507)) (lf 133606435250403)) (node (node (lf 2214797329) (lf 3506497) (lf 2214797329) (lf 2214797329)) (node (lf 12416630964) (lf 1490968) (lf 12416630964) (lf 12416630964)) (node (lf 1728595) (lf 14630469699) (lf 1728595) (lf 1728595)) (lf 127008761233574))) (node (node (node (lf 1215980696489771014) (lf 1990771) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 126455515512999) (lf 3440993) (lf 126455515512999) (lf 126455515512999)) (node (lf 614467) (lf 1876126) (lf 614467) (lf 614467)) (lf 6510288921)) (node (node (lf 945853788618670228) (lf 25233784920) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 15906349229) (lf 3482023) (lf 15906349229) (lf 15906349229)) (node (lf 14027399367) (lf 1876142) (lf 14027399367) (lf 14027399367)) (lf 68725718605853)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622771) (lf 3383707) (lf 12416622771) (lf 12416622771)) (node (lf 1504246261309063182) (lf 1523779) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 1876195)) (node (node (lf 88521357631633) (lf 3342661) (lf 88521357631633) (lf 88521357631633)) (node (lf 103916399648923) (lf 15033171992) (lf 103916399648923) (lf 103916399648923)) (node (lf 16309215443) (lf 16912449603) (lf 16309215443) (lf 16309215443)) (lf 7047274537))) (node (node (node (lf 113811198828687) (lf 134156727763122) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416589993) (lf 3539297) (lf 12416589993) (lf 12416589993)) (node (lf 1876173) (lf 16912728188) (lf 1876173) (lf 1876173)) (lf 1794139)) (node (node (lf 12282224791) (lf 16980353213) (lf 12282224791) (lf 12282224791)) (node (lf 96768768655502) (lf 3473779) (lf 96768768655502) (lf 96768768655502)) (node (lf 50033081294923) (lf 1523894) (lf 50033081294923) (lf 50033081294923)) (lf 1843297)) (node (node (lf 87971601793174) (lf 3277083) (lf 87971601793174) (lf 87971601793174)) (node (lf 16443187381) (lf 11678122000) (lf 16443187381) (lf 16443187381)) (node (lf 114363102445710) (lf 15033909344) (lf 114363102445710) (lf 114363102445710)) (lf 1612345848116297798)) (node (node (lf 417827) (lf 3457359) (lf 417827) (lf 417827)) (node (lf 103366643826858) (lf 11678220316) (lf 103366643826858) (lf 103366643826858)) (node (lf 1761367) (lf 126458199326806) (lf 1761367) (lf 1761367)) (lf 1630362445917470794))) (node (node (node (lf 82209907429036952849072136) (lf 7852679253) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 102816082665643) (lf 3506535) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630151028807) (lf 15435874339) (lf 56630151028807) (lf 56630151028807)) (lf 120960977617098)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 3424633) (lf 1466419) (lf 1466419)) (node (lf 129207314800843) (lf 14631223386) (lf 129207314800843) (lf 129207314800843)) (lf 15101272225)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (node (lf 101167352135846) (lf 113259361976336) (lf 101167352135846) (lf 101167352135846)) (node (lf 53331750412305) (lf 16241868914) (lf 53331750412305) (lf 53331750412305)) (lf 127008828350631)) (node (node (lf 1876137) (lf 3424599) (lf 1876137) (lf 1876137)) (node (lf 8389107741) (lf 1425566) (lf 8389107741) (lf 8389107741)) (node (lf 1540278906820018198) (lf 15369764960) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 129758144512170)))))
set_option maxRecDepth 65536 in
private def p1871702 : Prog := (q (q (q (q (q (q (q (q (w 0x5521c5c15d0299 0xa62097c159025e 0x93c1344299859e 0x9a616082be849f) (w 0xaae15f82c10555 0xafc1c6c2c1051d 0xaf21c8c1bd071f 0x24c07043938532)) (q (w 0xbb60c782ec872b 0x3921cbc2bd0459 0x77e064821903be 0x4b60ac812f0259) (w 0x682097c18d05dd 0x1cc02d42ef809a 0xe6e01e805c8733 0x78a114c0d70451))) (q (q (w 0x5c19d439d811a 0xa54149439f8642 0x9de15782768743 0xa1213cc29504f1) (w 0xabe1468285859e 0x9ba142c2850589 0x92612d81150492 0x9f212dc2c104fd)) (q (w 0x5f415e827d859e 0x96c13a42c5845a 0xe9604680e48747 0xd041d3c1890679) (w 0xeae13e828c8753 0x8521d6c26d0229 0x5c02e43af83aa 0xdc02680568763)))) (q (q (q (w 0x9c616782708767 0xede0a883b5851a 0x2340f243b98376 0xef60f581da8777) (w 0x71618a81c50625 0xab21dfc0c501c1 0x2bc10043c1849a 0xb3c15042018156)) (q (w 0x39a1e1c2bd0543 0x8aa03ec0e900fa 0xb3c15940e78786 0x8ae06280f881d3) (w 0xb22159c2bd045d 0x92e15f82330496 0xafe06780d301f1 0xad2161c2c30479))) (q (q (w 0x87418b42b5858e 0x8fc11e80008593 0x72e0e781ca847b 0x99211fc1eb045d) (w 0x2d2126c2ad049a 0xa8a05ac0ab015a 0x4c03a42a3858e 0xb1e1028234855b)) (q (w 0xbc06a81750061 0x604098812a805f 0xb0414e4031830a 0x4ae0df805681ab) (w 0x552098c395011d 0x70402d4175802e 0x51e0a381a0837f 0x4660c981950231))))) (q (q (q (q (w 0x8b20c9c21d072d 0x9b20cac21d031a 0x70608a80010586 0x3ea136c0c701c9) (w 0x92403c429d818e 0x7260e781c88493 0xac2160c1650379 0x5ac0c042b1852a)) (q (w 0x51e0a381a48587 0x702167c0c70431 0x67a09bc137027a 0x13c07c419f8286) (w 0x6940fe80fa8383 0x8140fb4395809e 0x5f41d581bc83ef 0x63c1c8822e872f))) (q (q (w 0x49c0c2439183d6 0xf0e11c8108824f 0xf160cd82af0371 0x532149c2b10525) (w 0x6e2158c1bd076a 0x45213fc27f071a 0xa54141411584de 0xa0e13e82b284df)) (q (w 0x78a0ebc1eb03ad 0x8e419642b38116 0xede1db81bc871b 0x15a143c295050d) (w 0xf1e0388295806e 0x8a21e4c11b02a1 0x7440fa41d583aa 0x1de03b80c083eb)))) (q (q (q (w 0x2060c10f026d 0x91c0004137848a 0x90612080008453 0x1e2000c2430001) (w 0x9ac129407984b2 0x90615d82408487 0x4da000c2a70001 0x97c12e41378516)) (q (w 0x8a612f8228848b 0x2920e6c1cf0399 0x29607d80f90156 0xe8c0a942478056) (w 0x8540b9821882a7 0x94e142819c82e7 0x542126c24d0215 0x42a006c00d024a))) (q (q (w 0x9761668259849e 0x922125c24b0459 0xbfa124c209040e 0xcbc042425f80e2) (w 0x79c09981e284d7 0xa1601480e08267 0x91a145c12102f1 0x50c0d14247805a)) (q (w 0x37a0a1c19f0056 0x414135419f818e 0xa9e0ae81ba8347 0x1740c1800b0791) (w 0xf2606280e48577 0xf2e0dc82af0339 0x8621e6c1690515 0x31c07c43cf82e2)))))) (q (q (q (q (q (w 0x68e06981a287a3 0x8ca149c2930415 0xe3c0dc43d3843a 0xf5615e823e871f) (w 0xf5e0b880510349 0x4521ecc16902f5 0xa4c1604245848a 0x874125429382ca)) (q (w 0x88c11082488497 0x7ce0f9822e8443 0x58e0b181f10419 0xb9a0f8c18b0651) (w 0x19c1734223831e 0xf6e10b834a8493 0xb9a1d4c2390751 0x47411043dd831a))) (q (q (w 0x5440f9822d0416 0x99413882690782 0x15a08ec26104c6 0x3e417c802500e2) (w 0x47408580fd01fe 0xc6c19c81610176 0xcdc02582490686 0x2c1ee82310476)) (q (w 0xc8400882d9073e 0xeb4112822c823b 0x24409b823d00f2 0x1c05481450006) (w 0x5440a78163041a 0xf04134801d003e 0xa44147824304e2 0xb041498297051a)))) (q (q (q (w 0xea41a081650176 0x92408e834d0472 0xc841cf801105b2 0x2c1a1831b0672) (w 0x11417c400382ee 0x1e02f806300ae 0x6140d6811b0771 0x13401582f9067e)) (q (w 0xe7c0af800b008a 0xc19e8039000e 0x76190801105b2 0x6140c3811b076d) (w 0x28c07d401f8302 0x4ec1a4833700c7 0xcfc1468271029e 0x1c00f802d02da))) (q (q (w 0xe7c00882d902be 0xc8401c801d0016 0x6f200ec003067a 0x1c173801d031e) (w 0x4416c839f02be 0xc19e83210072 0x3fc12c827a800f 0x92403882f90576)) (q (w 0xcf401c80570256 0x2ec11c834d0006 0xb64003834102c2 0xe1cf83210022) (w 0xc003c04b066d 0x86c10e83da8007 0x6340138025045a 0x98c134805d067a))))) (q (q (q (q (w 0xb6405d82e70216 0xd3407f805f00e6 0x16403882f90472 0x17401c8003000e) (w 0xcfa00ec003000e 0xbe40d381ad05de 0xb64146806f0372 0xe5c0be816504fa)) (q (w 0xe4173833d0316 0x17c02e8033004e 0x741a0800700b2 0x7e00181570236) (w 0xcfa048c039074d 0xd2c0e68169027e 0xd1c0ac821703c2 0xe4408d81e90436))) (q (q (w 0xe5c0bd822f045a 0xb9c19e827d04d2 0x9401c828d051e 0x56c11181bd004e) (w 0x17c02e8033003e 0xd04001800700b2 0xe5419b401f803a 0x7341a58169067e)) (q (w 0x7a410d81e1042e 0x9a40bd822f045a 0xa34147811b04fa 0xe440de8397068e) (w 0x16402f803302ba 0x94013801f0676 0xb9c00e83410122 0x1c02e8039067a)))) (q (q (q (w 0xd1404240038006 0x7610e8210800f 0xc0200fc1ad0789 0x5c0ab40918006) (w 0x6e415781988153 0x4840a983cc823b 0x7fc0a481408257 0xe4c0ed41418406)) (q (w 0x38a0a2c1eb045e 0xdc02e4149811a 0x55e01c805682a7 0xa6a0b1c01b00e9) (w 0x5de0ee81fb0546 0x37a0bdc0fd0455 0x6e60718025804a 0x5420edc04b00b9))) (q (q (w 0x57416f41e18242 0x80e0b0820c83e7 0xb1a105c30f0109 0x3fc03081af04ba) (w 0x4ec12982c6841b 0x8540b981d48443 0x86c129823282e7 0x5c04741d5835e)) (q (w 0x4a60998128811f 0x88e04b80930165 0x91a112c02901c9 0xd5a050c0fb0142) (w 0x5141ae423d8096 0x3940438323011a 0x46c0c081870052 0x90e01e802b030a))))))) (q (q (q (q (q (q (w 0x7ce16081f30379 0x66018808d0031 0xf4a047c127011d 0x3fc0d780bb04ba) (w 0xd7c03a823906c2 0xc40b6816f06aa 0xf400b805700be 0x90c1cd801105b6)) (q (w 0x8e41b0412785f6 0x7cc10e8357048f 0x9c4134828d045a 0xd440b0815104ea) (w 0x7ce0c3835f05b6 0x7ca10ec15f076d 0xb40c081850236 0x2c04680e50192))) (q (q (w 0x5c01e805700be 0xf120f9c39b0022 0x40d482570086 0x9c40a7813d0182) (w 0x8741468125023e 0xd5c0c7815f037a 0x5b4029807106aa 0xc41ae812702ce)) (q (w 0xba41a882db03e6 0x2c1a78359063a 0x5c008805700be 0x601e82430736) (w 0xc8a060c1650721 0x1a406040018002 0xb5c198832d00d3 0x6b417d40c185ca)))) (q (q (q (w 0x419b411f86ae 0x49602581568003 0x394093c0b101f5 0xbc0c0414f818a) (w 0x440a782d8805f 0x4025803900ba 0xbc062807c829f 0x1d20abc0010072)) (q (w 0x6c15f80f90786 0x55c016809f029e 0x55e000804b0002 0xa0b2c03900b9) (w 0x59402a80b10792 0x4940008157008e 0x641e440558002 0x5c0a7801b00fa))) (q (q (w 0xe4000804b00ba 0x6c01680fa8037 0x6e00080550096 0x24c047806f0031) (w 0x3141e4802f00ba 0x6601e804b024a 0x31405082bf04d5 0x12c1e480930642)) (q (w 0x6c1908019007a 0x9fc1ec40018002 0x6e05181408033 0x1440d2802d01f1) (w 0xbe09a813b0616 0x14410b81d50615 0xfc01582f5062e 0x3ec07e8103020a))))) (q (q (q (q (w 0xc4201cc0c701ee 0x29c111405583b2 0xe8c0a6407b80f6 0x4fc0aa407d82f2) (w 0x2860c682e8811f 0xdd2092c189025d 0x89414a412f85da 0x494097413f806e)) (q (w 0x4be0e48218824b 0x25604c8095016d 0xe5a04cc037077d 0x2ec10641418242) (w 0x7e0b4801e829b 0x4070802d0061 0xc606880e0805b 0x392068c0450529))) (q (q (w 0x7d20a7c0370192 0x5f2099c1e30266 0x4840f581558506 0x5060ae814082af) (w 0x59601b82850529 0xe620bec1ad0795 0xeec18841898022 0x79a0d4c11b0242)) (q (w 0x407041298252 0x7561c7822e835b 0x2120b9c0c702e5 0x30c04241d9839e) (w 0xb840b083728187 0x38401180fa83e7 0xf2401180f483eb 0x27c05980ad018a)))) (q (q (q (w 0x7ac07381f881eb 0x39e1898205038a 0xeec0c6811b0589 0x86c0e4820b0136) (w 0xc2410b8219057e 0xcc01d80270046 0x28c18080c704da 0xb8c18182ff013e)) (q (w 0xc240c6815483f3 0x46c1e4803b0066 0xc0c0f181e703d2 0x8c15f415585c6) (w 0xc3c10580c301ca 0xbfc1818301013e 0x81613e83d483cf 0x69c11b824b062d))) (q (q (w 0xc2c07c80fd0342 0xc240c6820507b2 0xec01380230066 0xc5417180c50792) (w 0xc040e681550622 0x7e417f83030146 0xbe017830282ab 0x84403b821f0489)) (q (w 0x56418340778426 0x46c09a802f02b3 0xa6415081dd03f6 0x82c069823f057a) (w 0x55404380890162 0x28c189809f013a 0xbe18082ff0606 0xc04017839d0621)))))) (q (q (q (q (q (w 0xc0c051820f039a 0xa6402a402f85fe 0x79c15e8087011a 0xc040f4809b045e) (w 0x35c10a405585fe 0x224046820b0392 0x28c18080c703f2 0x35e18182ff013e)) (q (w 0xc440e28055005d 0xc0c0518301011a 0x1da017c20f05fe 0xc2c14d8139056a) (w 0x59c0b681dd02ee 0x6440c181810236 0x3340e2802f030e 0x23406d820b0622))) (q (q (w 0xc3418280870112 0x28c189809f013a 0x83c17182ff0606 0x562017c1550602) (w 0x7ec08d81a9026a 0xaf414c82a103ba 0x7140c68055047e 0x21c04680b10622)) (q (w 0xc4c04e830102aa 0xb8c17f83030146 0xbe0178309041e 0xc2a02ac1af0441) (w 0xc0c01f805500a2 0x40c17a80fd01f6 0x14407d40558606 0x54169814d0616)))) (q (q (q (w 0xbfc04f8055060e 0x56181810305ea 0x7fc09a80390395 0x2cc04680af0402) (w 0xe6181809f015a 0x36401c80150625 0x27c05680b50166 0xbfc18180d30416)) (q (w 0x3dc06c80f4802b 0x5417f8303013e 0xc5416480e68073 0x8c418881c902e6) (w 0xbfc18180a3013a 0x23401180e480ab 0x3dc07c805500ef 0xf6202ac2ff0606))) (q (q (w 0x30c02a40ad831a 0xc0c18780150072 0x35c0178314802b 0xe618180f7005f) (w 0xbfc18780f50185 0x41410540558606 0x36402a40af81a6 0x5418b80af0072)) (q (w 0xbc05940158606 0x5417f80970126 0x3140fa40158602 0xbe18080150606) (w 0xc0c079802301c1 0xe60178301002a 0x15609a81a50615 0xe4181822b0601))))) (q (q (q (q (w 0x2b402a81fa8073 0xbc04e827d0542 0x28c189818d0326 0xe4078831505fe) (w 0x28c0e2802f0606 0x384019802705c6 0x2241058101062e 0xc0400a80ed01be)) (q (w 0xe401782ff013e 0xec07040558606 0xc4404680de813b 0x3b404e830900aa) (w 0xbfc18080150072 0x4ba01cc303005e 0x67c070808d004e 0xbfc0518039018e))) (q (q (w 0xbc18080150606 0xbe01e8148802b 0xe61b8813b06f5 0x5c407d81fd059d) (w 0x522028c05107ae 0x234099809b004a 0x2540994025873a 0x8c031405583c6)) (q (w 0x16204ac0c50792 0xdc1e440598022 0x27e01b826c813b 0x394056c0b103b5) (w 0x12c07d40af806e 0x5419e8353015e 0xd4c19e80c50652 0x2ce05d8202815f)))) (q (q (q (w 0xf3a05ac09b0565 0x2ac08440c38192 0x5fa066c0f901f6 0x6e206bc10d0222) (w 0x95402140df8116 0x63c17440438482 0xd7403482da81cf 0x3b608f835480d3)) (q (w 0x3c6174818b06a5 0x6b2034c06905d1 0x32c02840f3807a 0xb601e802c80a3) (w 0x4aa018c0d30061 0xe61b8837b0072 0xbea050c0a106a5 0xd9207ac355035e))) (q (q (w 0x7541ab40d781ae 0x3f606280f281ef 0x302080c00102c9 0x1ac17440c1836e) (w 0x4160db823a8207 0x47e06281310791 0x4c095c03703b5 0x3041c8815d064e)) (q (w 0xcc417f82e500d6 0x41c00880748027 0x12c07c805d00ae 0x540db80c5006e) (w 0x3b2009c1050026 0x29c1d8808f008a 0x2dc05c80bd006e 0x2a408d8145010e)))))))) (q (q (q (q (q (q (q (w 0x440ad815d06a2 0xba403480f70722 0x541ae81eb036e 0x39c08180130646) (w 0x31407d40138026 0xed40f040698146 0x29e07e8014811f 0xcda052c0cb0149)) (q (w 0xb82054c3570026 0xed40dd40b98176 0x11c0378056817b 0x106020819c8183) (w 0x15a065c15d076d 0x422073c05d055a 0x2ac13540ed8366 0xf44046808b0062))) (q (q (w 0x6f207bc26d053a 0xa40d2410382ba 0xb940f8832c820b 0x28e05181fe8213) (w 0x212097c16102a1 0xbda098c093057e 0xc8c01f8047003e 0xc8a00fc3290212)) (q (w 0xc8c11581338096 0x6dc01b80e68273 0x7a073c323020e 0x13c077832b01e6) (w 0x41c17b806501ce 0xc9c19181b70272 0x47a00fc38d0666 0x7c191803701ee)))) (q (q (q (w 0x5200fc3230096 0xdc19040e78266 0x4c04583c881df 0x2ac12f8085065a) (w 0x31401880fb019a 0xc8c07780570456 0x7c0738321065e 0xec200fc0150642)) (q (w 0x1341aa40318096 0x21601b83b10062 0x93c045c0bb0215 0xec401f819d0512) (w 0x5d409a80ff006e 0xb6a030c08500c2 0x18600b80610256 0x18400b8037037d))) (q (q (w 0x18600f80150122 0x24403081af0109 0x52030c01f002a 0x39e0488085806e) (w 0x16c03881db05f5 0x5400b806101ce 0xc41234061803e 0x540488061006e)) (q (w 0x1141d84031803e 0x39c00b805b00ea 0xc6018801f002a 0xa40be80f301e1) (w 0x13411e82fb06aa 0x4d401fc03f03b6 0x5c1d8805b00be 0x1bc0c4802102ea))))) (q (q (q (q (w 0x8601b801700b6 0xa409a80f30259 0x8405b808d007e 0x62402d805f00de) (w 0x5c01880370762 0x86048801f002a 0x8400a804b06a1 0x7a018c01500ba)) (q (w 0x3940108351024e 0xd44018804b018a 0xdc04880150042 0xeba00fc0150122) (w 0xa74055813103b2 0xf440698093018e 0x8606380e101ca 0x7a018c1a30645))) (q (q (w 0x50400f403f82ae 0x18611c837e80b7 0x1d617d80ff06c1 0x72c10980bf0749) (w 0xa2a063c20f0386 0x52069c1030756 0x32403b40018002 0xac013802080ef)) (q (w 0x77c0c24027859e 0xafc066402b82de 0x2340a781cc8193 0x2541af40e1802a) (w 0x24404680e1038e 0x71c02580a4812b 0x5404a83230666 0xc8c0138332812b)))) (q (q (q (w 0x7c0a58128804f 0xba070c08d014b 0x234094802f8002 0x24404a802701cf) (w 0x9e00f814b002a 0x25600f814b01cd 0x32606c804b0191 0x5404a8323014a)) (q (w 0x25419180990462 0x25419180fd002a 0x32400a40a5802a 0xaf40ca40c98646) (w 0x2fc10980e781d2 0x26417280c901ca 0x29c19481690386 0x8c400a80a50646))) (q (q (w 0x2fe00a8037004e 0xba40b480e7018d 0xf2400a8037015e 0x2fc046802f006e) (w 0xc0138015014a 0x73404a4027802a 0x11c034809f014b 0x53c0524069811a)) (q (w 0x71c070409f811a 0x48c01a817e817f 0x6640cd813d0086 0x31c15c826f050e) (w 0xd7c04a8169006e 0x2bc04f82e9017e 0xbc034831d069e 0x10a017c053003e)))))) (q (q (q (q (q (w 0x4741e28035027a 0x42400cc1690032 0xccc02f8071065a 0x14c00f802100ae) (w 0x11c1728319064a 0x29c01b83290646 0x9c00a802f0646 0x11c1e3402f8122)) (q (w 0x4fa01ac323065a 0x234034835700e2 0x24401781ab006a 0x52013c015004e) (w 0x54c00a402f808a 0x23c0dd402f805e 0x7c0d5815f00da 0x10e03880d0806b))) (q (q (w 0xb4057803506ae 0xbc005801105b6 0xd7400f814b002a 0xe2017c337004e) (w 0xe0c1ba8385024a 0x62c00c40398016 0xb4416a82dd0033 0x6ac00f803505c2)) (q (w 0x30407e8053015e 0x15c02f805d0016 0x5401780470042 0x72c038801b0072) (w 0x52c010805d00ae 0x65c01380fd003e 0xdc00a802f008e 0x2b407d401b802a)))) (q (q (q (w 0x640108388806b 0xe0404281ab00d6 0xc7c1b58377003e 0x6c1788043004e) (w 0xbc023809101fa 0x66013801500a6 0xafc06e80b100b9 0x5406280fb019a)) (q (w 0x8c400a80190096 0xe00a8003010a 0xd5c039808b05b5 0xb2c12783a1054e) (w 0x17c00a801f059a 0x45411380788037 0x2ca010c1ed03de 0x4dc1148021049a))) (q (q (w 0x102010c0bb003e 0xa1c0068021027a 0x3600f816104f2 0x2ec00682670215) (w 0xc7400a807305b6 0x81c02f834f06b2 0x6c11982350412 0x5741c882e8801b)) (q (w 0xd7400f800d06ae 0x65c07a82fb004e 0x17c00c823100ea 0x21c0a7400d8006) (w 0x284125835f028a 0x6403a819701ea 0x3408080af0242 0x7c013835d066e))))) (q (q (q (q (w 0xe11880150006 0x36191811f0641 0x3400180850641 0x42a001c003004e) (w 0x9ec033824f02f6 0xe241bc81e105e6 0x12c1a580a501fa 0x441b982e103e6)) (q (w 0x4405c800b002e 0x18c1a5803700ba 0x3600a835f0666 0x341af80c50695) (w 0xd7c0258014801b 0x5c094400d801a 0x6606780ea802f 0x3200dc00306c1))) (q (q (w 0x71c006402182d6 0xbe136800c804f 0x3201cc2c30019 0x30c006404180a2) (w 0xae015800c8087 0x32028c0770019 0xc195400d829e 0x6c1aa4053866a)) (q (w 0x18e0ae82b08037 0x7a00bc01700a9 0x6dc03040558296 0x50c076822a80c3) (w 0xe74009837e80cf 0x19a034c1cf03a2 0x52c08b8061009e 0x74c0e780a3003e)))) (q (q (q (w 0x1c135806906b6 0x54040808300fe 0xc11c8386809f 0x9ac034804f06fa) (w 0x204041807f000e 0x4c2027c119000f 0x44c00e4007800e 0x62c175401d8222)) (q (w 0x19e0c682ea80c3 0xe2c034c23906d1 0x57403280bc80d7 0x6d41b482fd0716) (w 0x43c08681a70362 0x7dc11c836e80db 0xce401d803880e3 0x13c02881468073))) (q (q (w 0xc9419c80210072 0x10e01380428073 0x35c1a78033005d 0xdb40fb82a504b6) (w 0x8e41b78025004e 0x43c01c8325011a 0x1c2012c3390226 0x4340eb829b0546)) (q (w 0xdac1b68113021e 0x1041a74025804a 0x1f2012c339004a 0x43c086815d00c2) (w 0x7c017c3650222 0xc1201cc02506d2 0xdbc03681a1009a 0x9cc151836d03ee))))))) (q (q (q (q (q (w 0x43c01283690716 0xe40108113021a 0x3540eb836b0086 0x43c086838b04ea) (w 0x941b483390226 0xc1b74021803e 0xce2001c02106ce 0xbc03440218076)) (q (w 0x7c0018021004b 0x1aa010c3390056 0xdac0eb829f04f2 0x44c087810d0042) (w 0x7c00180250006 0x57c0c782b08007 0x17c175810f021a 0x11402b806f05ba))) (q (q (w 0x8600f8339007a 0x57c16e806f00b1 0xc94023806100fa 0xd9402a8363069e) (w 0x444087810d0042 0x184031402186d2 0x7c1a780fd06ca 0x19419c810f021a)) (q (w 0x541b4802105fa 0x9bc03381788043 0x444086801d0572 0xd3c07e83650006) (w 0x8e41b78339002a 0x8e41ab40038042 0xcdc1d98014803b 0xe94009801c8043)))) (q (q (q (w 0xc8c14a80230052 0x8400d8015066e 0xd5c03982da8027 0x540f580d30166) (w 0xf040b4801300be 0xd7400f83cd0502 0x8bc15580b28037 0xb6c00ec01f03d6)) (q (w 0x4c1ae801500e6 0x1240b1800e8043 0x24120805d04a2 0x18c0058033000a) (w 0x841ab80cb00b6 0x7c090801b06aa 0x4c02f831d002a 0xb2001c00306ba))) (q (q (w 0xcdc00a801f0296 0x2bc0508002800b 0x3400a4003800a 0xef2001c3370006) (w 0xf414c81830236 0x2cc0c380a10552 0xc04381eb003a 0x1cc16d835d003e)) (q (w 0xcdc05480150026 0x6e400c83a48007 0xc0468015006e 0x6e2002c323066e) (w 0xc8c19b808900f6 0x4141aa4009800a 0x2bc0fe8169074a 0x41118027006e))))) (q (q (q (w 0x5400481b9016a 0xcdc19180050112 0x2bc050803e8013 0x540718033007a) (w 0xc8c19b80050112 0x24001400f86ba 0x14044800c8013 0x361918015066e)) (q (w 0x46c15b8277025d 0xd7400b81e5018e 0x3401b82db003a 0x28405b800b0022) (w 0x7c00080970136 0xc8c0028089002a 0x37c0024001866e 0x24000800f066e))) (q (q (w 0x406f80028013 0xcdc002800902ce 0x404c80148003 0x5402580008007) (w 0x404e8014800b 0x2e07d80008013 0x36c06c80350029 0x1400080030012)) (q (w 0x401880f8801b 0x2406c8093000a 0x1a007c00d0006 0x3c02981c10156) (w 0x2406c800d0016 0x400a8003000a 0x122 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871702 : (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) p1871702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h73 h76 h95 h96 h97 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z2750 u119 119) u125 125),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u82 Z912 82),Z3721,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1533,(R (R Z3964 u15 15) u27 27),Z1533,Z1533⟩,⟨(R (R Z2219 u111 111) u123 123),Z4135,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨Z399,(R u60 Z2977 60),Z399,Z399⟩,⟨Z1058,Z3801,Z1058,Z1058⟩,⟨Z1763,(R (R Z4017 u23 23) u27 27),Z1763,Z1763⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z627,Z3321,Z627,Z627⟩,⟨(R (R (R Z1256 u9 9) u27 27) u29 29),Z3861,(R (R (R Z1256 u9 9) u27 27) u29 29),(R (R (R Z1256 u9 9) u27 27) u29 29)⟩,⟨(R (R Z1900 u69 69) u97 97),(R Z4041 u27 27),(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,(R u128 Z2481 128)⟩,⟨⟨(R u32 Z791 32),Z3614,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3915,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u56 Z2021 56),(R Z4064 u29 29),(R u56 Z2021 56),(R u56 Z2021 56)⟩,(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u56 Z2768 56),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z948,Z3741,Z948,Z948⟩,⟨(R Z1552 u96 96),(R Z3970 u15 15),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u60 Z2229 60),Z4155,(R u60 Z2229 60),(R u60 Z2229 60)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z3017 u124 124),(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u18 Z1095 18),Z3826,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R Z1794 u67 67) u97 97),(R Z4023 u23 23),(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,Z2330⟩,⟨⟨Z648,Z3328,Z648,Z648⟩,⟨(R u73 Z1277 73),Z3876,(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨(R u98 Z1937 98),(R Z4045 u27 27),(R u98 Z1937 98),(R u98 Z1937 98)⟩,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z795,Z3619,Z795,Z795⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z3924 u29 29) u76 76),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2076,Z4085,Z2076,Z2076⟩,Z2647⟩⟩,⟨⟨⟨Z334,(R (R Z2933 u59 59) u61 61),Z334,Z334⟩,⟨(R u18 Z986 18),Z3761,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z3975 u15 15),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,(R u60 Z2243 60)⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z3177,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨Z1167,Z3831,Z1167,Z1167⟩,⟨(R u98 Z1827 98),(R Z4028 u23 23),(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2358⟩,⟨⟨(R u73 Z663 73),Z3385,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R u82 Z1319 82),(R Z3895 u76 76),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4053 u29 29),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z807,Z3680,Z807,Z807⟩,⟨Z1481,(R Z3934 u76 76),Z1481,Z1481⟩,⟨(R u73 Z2109 73),Z4105,(R u73 Z2109 73),(R u73 Z2109 73)⟩,(R u60 (R u56 Z2664 56) 60)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z2964 u123 123) u125 125),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u82 Z1009 82),Z3784,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3981 u23 23),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u73 Z551 73),(R u128 (R u127 Z3293 127) 128),(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3840,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1860,(R Z4036 u27 27),Z1860,Z1860⟩,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3495,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1369,(R Z3901 u27 27),Z1369,Z1369⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z4057 u29 29),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z3686,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3944 u27 27),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2191 u47 47) u59 59),Z4121,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩,(R (R Z2722 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z2752 u119 119) u125 125),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z914 82),Z3722,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1534,(R (R Z3965 u15 15) u29 29),Z1534,Z1534⟩,⟨(R (R Z2221 u111 111) u123 123),Z4136,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u60 Z2978 60),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨Z1064,Z3803,Z1064,Z1064⟩,⟨Z1764,(R (R Z4018 u23 23) u29 29),Z1764,Z1764⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R (R (R Z639 u9 9) u15 15) u29 29),Z3323,(R (R (R Z639 u9 9) u15 15) u29 29),(R (R (R Z639 u9 9) u15 15) u29 29)⟩,⟨Z1262,Z3866,Z1262,Z1262⟩,⟨(R (R Z1901 u69 69) u97 97),(R Z4042 u27 27),(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,Z2488⟩,⟨⟨Z792,Z3616,Z792,Z792⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3919 u15 15) u76 76),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u56 Z2028 56),Z4079,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨Z300,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z300,Z300⟩,⟨Z952,Z3756,Z952,Z952⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z3971 u15 15),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,Z2230⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u82 Z1107 82),Z3828,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1795 u67 67) u97 97),(R Z4024 u23 23),(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,Z2332⟩,⟨⟨(R u73 Z656 73),Z3333,(R u73 Z656 73),(R u73 Z656 73)⟩,⟨(R u73 Z1280 73),Z3878,(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨Z1958,(R Z4047 u27 27),Z1958,Z1958⟩,(R (R Z2538 u81 81) u97 97)⟩,⟨⟨(R u32 Z796 32),Z3620,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z3926 u76 76),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2102,Z4091,Z2102,Z2102⟩,(R u60 (R u56 Z2652 56) 60)⟩⟩,⟨⟨⟨Z335,(R (R Z2938 u59 59) u61 61),Z335,Z335⟩,⟨(R u82 Z998 82),Z3762,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3976 u15 15),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,Z2250⟩,⟨⟨Z512,(R (R Z3200 u61 61) u64 64),Z512,Z512⟩,⟨(R (R Z1177 u95 95) u119 119),Z3833,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1828 98),(R Z4031 u23 23),(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2359⟩,⟨⟨Z671,Z3399,Z671,Z671⟩,⟨(R u82 Z1325 82),(R Z3897 u15 15),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4054 u29 29),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z812,Z3682,Z812,Z812⟩,⟨Z1490,(R Z3937 u76 76),Z1490,Z1490⟩,⟨(R u98 Z2151 98),Z4111,(R u98 Z2151 98),(R u98 Z2151 98)⟩,(R u60 (R u56 Z2665 56) 60)⟩⟩,⟨⟨⟨Z353,Z2965,Z353,Z353⟩,⟨(R u82 Z1011 82),Z3786,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1746,(R Z3983 u27 27),Z1746,Z1746⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u73 Z554 73),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3854,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1866,(R Z4038 u27 27),Z1866,Z1866⟩,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3496,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1375,(R Z3902 u29 29),Z1375,Z1375⟩,⟨Z2011,(R Z4058 u29 29),Z2011,Z2011⟩,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u82 Z906 82),Z3688,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3945 u29 29),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2193 u47 47) u59 59),Z4124,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩,(R (R Z2726 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u56 Z2755 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3733,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1535,(R Z3967 u15 15),Z1535,Z1535⟩,⟨(R (R Z2222 u111 111) u123 123),Z4138,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u60 Z2981 60),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3805,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1765,(R Z4020 u23 23),Z1765,Z1765⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u73 Z645 73),Z3325,(R u73 Z645 73),(R u73 Z645 73)⟩,⟨(R u73 Z1273 73),Z3873,(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R u34 Z1924 34),(R Z4043 u27 27),(R u34 Z1924 34),(R u34 Z1924 34)⟩,Z2499⟩,⟨⟨(R u32 Z793 32),Z3617,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3922 u23 23) u76 76),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u56 Z2031 56),Z4081,(R u56 Z2031 56),(R u56 Z2031 56)⟩,(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨Z307,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z307,Z307⟩,⟨Z961,Z3758,Z961,Z961⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z3973 u15 15),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,(R u60 Z2233 60)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u82 Z1113 82),Z3829,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1796 u67 67) u97 97),(R Z4025 u23 23),(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,Z2333⟩,⟨⟨(R u73 Z657 73),Z3335,(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1288,Z3879,Z1288,Z1288⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z4049 u27 27),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,(R (R Z2539 u81 81) u97 97)⟩,⟨⟨(R u32 Z797 32),Z3632,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1478,(R Z3929 u76 76),Z1478,Z1478⟩,⟨(R u73 Z2103 73),Z4093,(R u73 Z2103 73),(R u73 Z2103 73)⟩,(R u56 Z2653 56)⟩⟩,⟨⟨⟨Z336,(R (R Z2960 u123 123) u125 125),Z336,Z336⟩,⟨(R u82 Z1000 82),Z3763,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3978 u15 15),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,Z2254⟩,⟨⟨Z521,(R (R Z3201 u61 61) u64 64),Z521,Z521⟩,⟨(R (R Z1179 u95 95) u119 119),Z3835,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1852,(R Z4033 u23 23),Z1852,Z1852⟩,Z2365⟩,⟨⟨Z755,Z3445,Z755,Z755⟩,⟨(R u82 Z1328 82),Z3898,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4055 u29 29),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R (R Z829 u76 76) u96 96),Z3683,(R (R Z829 u76 76) u96 96),(R (R Z829 u76 76) u96 96)⟩,⟨(R Z1494 u95 95),(R Z3940 u15 15),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u98 Z2158 98),Z4115,(R u98 Z2158 98),(R u98 Z2158 98)⟩,(R (R Z2699 u120 120) u124 124)⟩⟩,⟨⟨⟨Z377,(R u60 Z2966 60),Z377,Z377⟩,⟨Z1023,Z3787,Z1023,Z1023⟩,⟨Z1751,(R Z3985 u29 29),Z1751,Z1751⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z557,Z3317,Z557,Z557⟩,⟨Z1211,Z3858,Z1211,Z1211⟩,⟨Z1867,(R Z4039 u27 27),Z1867,Z1867⟩,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3561,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1388 u95 95),Z3904,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u56 Z2019 56),(R Z4059 u29 29),(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u82 Z907 82),Z3716,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1500,Z3947,Z1500,Z1500⟩,⟨(R (R Z2195 u47 47) u59 59),Z4126,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R u56 Z2767 56),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z917,Z3739,Z917,Z917⟩,⟨Z1536,(R Z3969 u15 15),Z1536,Z1536⟩,⟨Z2223,Z4152,Z2223,Z2223⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z2984,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3823,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1789,(R Z4022 u23 23),Z1789,Z1789⟩,Z2329⟩,⟨⟨Z647,Z3327,Z647,Z647⟩,⟨Z1274,Z3875,Z1274,Z1274⟩,⟨(R u98 Z1936 98),(R Z4044 u27 27),(R u98 Z1936 98),(R u98 Z1936 98)⟩,Z2525⟩,⟨⟨(R u32 Z794 32),Z3618,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z3923 u27 27) u76 76),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2064,Z4083,Z2064,Z2064⟩,(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),Z2912,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨(R (R Z966 u67 67) u81 81),Z3760,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3974 u15 15),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,(R u60 Z2242 60)⟩,⟨⟨(R u73 Z455 73),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),(R u73 Z455 73),(R u73 Z455 73)⟩,⟨(R u82 Z1120 82),Z3830,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1826 98),(R Z4027 u23 23),(R u98 Z1826 98),(R u98 Z1826 98)⟩,Z2339⟩,⟨⟨Z660,Z3339,Z660,Z660⟩,⟨(R u82 Z1316 82),Z3881,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z4051 u29 29),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z805,Z3641,Z805,Z805⟩,⟨Z1479,(R Z3931 u76 76),Z1479,Z1479⟩,⟨(R u73 Z2106 73),Z4101,(R u73 Z2106 73),(R u73 Z2106 73)⟩,(R u56 Z2654 56)⟩⟩,⟨⟨⟨Z346,(R (R Z2961 u123 123) u125 125),Z346,Z346⟩,⟨(R u82 Z1007 82),Z3764,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u98 Z1740 98),(R Z3980 u15 15),(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2276⟩,⟨⟨(R u73 Z550 73),(R u128 Z3219 128),(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3839,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1854,(R (R Z4034 u27 27) u29 29),Z1854,Z1854⟩,Z2435⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3446,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1329 82),(R Z3900 u23 23),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z4056 u29 29),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z3684,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3943 u23 23),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2170,Z4118,Z2170,Z2170⟩,(R (R Z2721 u55 55) u61 61)⟩⟩,⟨⟨⟨Z378,(R u60 Z2968 60),Z378,Z378⟩,⟨Z1051,Z3791,Z1051,Z1051⟩,⟨Z1752,Z4005,Z1752,Z1752⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z618,Z3318,Z618,Z618⟩,⟨Z1235,Z3860,Z1235,Z1235⟩,⟨Z1892,(R Z4040 u27 27),Z1892,Z1892⟩,(R u128 Z2480 128)⟩,⟨⟨Z777,Z3613,Z777,Z777⟩,⟨(R (R Z1389 u95 95) u123 123),Z3906,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2020,(R Z4062 u29 29),Z2020,Z2020⟩,Z2636⟩,⟨⟨(R u82 Z909 82),Z3719,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u32 Z1516 32),(R (R Z3963 u15 15) u23 23),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2196 u47 47) u59 59),Z4134,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩,(R (R Z2748 u119 119) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871702 ok1871702)
