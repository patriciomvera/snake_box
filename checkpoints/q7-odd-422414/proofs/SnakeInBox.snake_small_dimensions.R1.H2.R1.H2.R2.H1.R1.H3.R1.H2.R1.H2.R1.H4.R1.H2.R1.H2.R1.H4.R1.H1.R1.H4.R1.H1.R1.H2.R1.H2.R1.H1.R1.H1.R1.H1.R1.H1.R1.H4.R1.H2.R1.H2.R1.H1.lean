import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1548349) (lf 1974385) (lf 141838208024582)) (node (lf 12013756563) (lf 15906611405) (lf 3350935) (lf 12013756563)) (node (lf 368681) (lf 14564384967) (lf 3342697) (lf 368681)) (node (lf 62125695688721) (lf 15705358563) (lf 136349911810076) (lf 62125695688721))) (node (node (lf 900803498022609030) (lf 56630151028807) (lf 1666395641519816754) (lf 900803498022609030)) (node (lf 1761463) (lf 5436465229) (lf 3522863) (lf 1761463)) (node (lf 819750800968704134) (lf 136903762026649) (lf 3424627) (lf 819750800968704134)) (node (lf 133603213631667) (lf 13282196222757367775272) (lf 126456320278586) (lf 133603213631667))) (node (node (lf 95118293049483) (lf 14027399367) (lf 16712114389) (lf 95118293049483)) (node (lf 102814874558603) (lf 63227623530515) (lf 3293509) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 120960977617050) (lf 3408255) (lf 8560118009301034123400)) (node (lf 16443220149) (lf 1630361895557480490) (lf 136353267253326) (lf 16443220149))) (node (node (lf 7600842263877932630150) (lf 129206509461643) (lf 16443482301) (lf 7600842263877932630150)) (node (lf 6936696433977169445004) (lf 7852433491) (lf 3318163) (lf 6936696433977169445004)) (node (lf 11879686315) (lf 778327) (lf 1245208) (lf 11879686315)) (node (lf 136901614297257) (lf 15906726061) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 9799024774) (lf 12685107381) (lf 13577380161132188991536) (lf 9799024774)) (node (lf 29139004497941) (lf 44535523139599) (lf 3547567) (lf 29139004497941)) (node (lf 1482921) (lf 5973401673) (lf 3457387) (lf 1482921)) (node (lf 132503030800529) (lf 56631493189671) (lf 126455514972206) (lf 132503030800529))) (node (node (lf 5033385995) (lf 118211393167559) (lf 134156727894194) (lf 5033385995)) (node (lf 12416458905) (lf 62127843434513) (lf 3522871) (lf 12416458905)) (node (lf 7046766631) (lf 51133398278219) (lf 3277173) (lf 7046766631)) (node (lf 1089971177462849682) (lf 136904835915945) (lf 1785946) (lf 1089971177462849682))) (node (node (lf 43433863536651) (lf 15638143177) (lf 13872528070710125199448) (lf 43433863536651)) (node (lf 12550627467) (lf 120410953392339) (lf 3440975) (lf 12550627467)) (node (lf 58827026554891) (lf 6241869909) (lf 3539327) (lf 58827026554891)) (node (lf 170428060852274) (lf 130307900334251) (lf 131955757547606) (lf 170428060852274))) (node (node (lf 7674638247921714299016) (lf 1053962173263995018) (lf 16376365244) (lf 7674638247921714299016)) (node (lf 10805797007) (lf 14832804051) (lf 3490145) (lf 10805797007)) (node (lf 12684992653) (lf 6376054863) (lf 126454038577176) (lf 12684992653)) (node (lf 833265998702641304) (lf 1080994218401956012) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 9597689991) (lf 12684992669) (lf 16175177937) (lf 9597689991)) (node (lf 1499289) (lf 12322848423588720590862) (lf 3244321) (lf 1499289)) (node (lf 30239724216359) (lf 8120901717) (lf 3244397) (lf 30239724216359)) (node (lf 63225878454323) (lf 1612345298024710182) (lf 1490998) (lf 63225878454323))) (node (node (lf 11476787339) (lf 1035941177416278150) (lf 66528306159701) (lf 11476787339)) (node (lf 32437539397643) (lf 114912858316945) (lf 3522875) (lf 32437539397643)) (node (lf 11879653543) (lf 12765570287955625000986) (lf 3375481) (lf 11879653543)) (node (lf 7852171315) (lf 1080992019110232232) (lf 1982578) (lf 7852171315))) (node (node (lf 9731956871) (lf 50033081294923) (lf 136905641238745) (lf 9731956871)) (node (lf 120409073868939) (lf 133605092909203) (lf 3424599) (lf 120409073868939)) (node (lf 102816082649227) (lf 12839352759550854397980) (lf 1179664) (lf 102816082649227)) (node (lf 12416639143) (lf 1062978719843958954) (lf 133055537627226) (lf 12416639143))) (node (node (lf 3422773267) (lf 7315529805) (lf 25636634718) (lf 3422773267)) (node (lf 2214830105) (lf 16443449557) (lf 3228003) (lf 2214830105)) (node (lf 1433647) (lf 12987084340327049003088) (lf 102265050841116) (lf 1433647)) (node (lf 1414163272302936090) (lf 1974447) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 84122371432583) (lf 1745097) (lf 1990771) (lf 84122371432583)) (node (lf 1499283) (lf 14027448463) (lf 3408175) (lf 1499283)) (node (lf 56628003266567) (lf 8120901657) (lf 3457393) (lf 56628003266567)) (node (lf 102816619602099) (lf 1908841) (lf 136351656640566) (lf 102816619602099))) (node (node (lf 13624500363) (lf 5973286983) (lf 136905641320661) (lf 13624500363)) (node (lf 10537361547) (lf 941365585509941392) (lf 3178821) (lf 10537361547)) (node (lf 15637815465) (lf 121510733439131) (lf 3219847) (lf 15637815465)) (node (lf 12685058227) (lf 59930564976683) (lf 126457662455886) (lf 12685058227))) (node (node (lf 13892706443) (lf 50033081278475) (lf 136905573990584) (lf 13892706443)) (node (lf 51131384569883) (lf 1089988771796639890) (lf 3359067) (lf 51131384569883)) (node (lf 1417261) (lf 14832803997) (lf 126453501706256) (lf 1417261)) (node (lf 66524279136309) (lf 1639370194860736556) (lf 133056342933606) (lf 66524279136309))) (node (node (lf 14161191059) (lf 15906480331) (lf 3162371) (lf 14161191059)) (node (lf 10805813401) (lf 1540282755513507922) (lf 3457383) (lf 10805813401)) (node (lf 1360112928808026126) (lf 1859683) (lf 126454307012636) (lf 1360112928808026126)) (node (lf 103366643826858) (lf 1892559) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1138823) (lf 33539064504349) (lf 62129722695729) (lf 1138823)) (node (lf 14161240211) (lf 14832738445) (lf 3449251) (lf 14161240211)) (node (lf 434217) (lf 14430134471) (lf 3359083) (lf 434217)) (node (lf 132503030849709) (lf 16242229475) (lf 1425454) (lf 132503030849709))) (node (node (lf 900812294652502150) (lf 56630687948871) (lf 1666395641519685682) (lf 900812294652502150)) (node (lf 14429905031) (lf 5436465225) (lf 3408183) (lf 14429905031)) (node (lf 1035923583082487942) (lf 136903761928345) (lf 3473779) (lf 1035923583082487942)) (node (lf 133602945163411) (lf 13282196226605859799080) (lf 136351925076026) (lf 133602945163411))) (node (node (lf 918828892453707914) (lf 14564270279) (lf 16712114357) (lf 918828892453707914)) (node (lf 120409073885339) (lf 63228026216531) (lf 3342661) (lf 120409073885339)) (node (lf 1400875) (lf 120960977551514) (lf 3441023) (lf 1400875)) (node (lf 1499191) (lf 15906726115) (lf 119861129461846) (lf 1499191))) (node (node (lf 44532435656719) (lf 129207314768011) (lf 15906611389) (lf 44532435656719)) (node (lf 8117414157133615939732) (lf 6241853525) (lf 3375457) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 778319) (lf 113259898847256) (lf 12684992683)) (node (lf 136901614297241) (lf 16175177933) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1105927) (lf 12685107373) (lf 13577380161132188794928) (lf 1105927)) (node (lf 86321931657363) (lf 43435743043599) (lf 3383707) (lf 86321931657363)) (node (lf 1482925) (lf 8120901719) (lf 3506539) (lf 1482925)) (node (lf 1080961229026328744) (lf 1612345848116297798) (lf 128654538260526) (lf 1080961229026328744))) (node (node (lf 11476770955) (lf 127008023060679) (lf 134156727763122) (lf 11476770955)) (node (lf 14563877001) (lf 7583965261) (lf 3359035) (lf 14563877001)) (node (lf 3825606697) (lf 51133398278171) (lf 3309941) (lf 3825606697)) (node (lf 1089973376486105234) (lf 136905372803273) (lf 1884262) (lf 1089973376486105234))) (node (node (lf 43433863536647) (lf 14564270217) (lf 13872528070710125199416) (lf 43433863536647)) (node (lf 14698111115) (lf 133605092925651) (lf 3457359) (lf 14698111115)) (node (lf 102816082665643) (lf 6241869901) (lf 83572547584016) (lf 102816082665643)) (node (lf 170428060852262) (lf 130307900137643) (lf 136353804124246) (lf 170428060852262))) (node (node (lf 7674638256168252850316) (lf 1679437) (lf 15839494332) (lf 7674638256168252850316)) (node (lf 10738679950) (lf 16443416787) (lf 3514795) (lf 10738679950)) (node (lf 15906349229) (lf 6241853521) (lf 128653061865496) (lf 15906349229)) (node (lf 1531963) (lf 1974507) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1171591) (lf 851282596235411612) (lf 16175177905) (lf 1171591)) (node (lf 1761433) (lf 12322848423038629232654) (lf 3178789) (lf 1761433)) (node (lf 56628003282983) (lf 5973385241) (lf 3342701) (lf 56628003282983)) (node (lf 63225475784723) (lf 15638257891) (lf 113261912113206) (lf 63225475784723))) (node (node (lf 13624270987) (lf 1035945575462789254) (lf 1675403390463148084) (lf 13624270987)) (node (lf 50031738724379) (lf 114912858284177) (lf 3309885) (lf 50031738724379)) (node (lf 12416524455) (lf 12765570287955624935450) (lf 3424633) (lf 12416524455)) (node (lf 7852204085) (lf 1117020816129196200) (lf 2031736) (lf 7852204085))) (node (node (lf 11745239183) (lf 58829174317131) (lf 136905641107641) (lf 11745239183)) (node (lf 8043618171440365453450) (lf 133605361344659) (lf 3473751) (lf 8043618171440365453450)) (node (lf 129205167022219) (lf 14832853205) (lf 113259361976336) (lf 129205167022219)) (node (lf 12282388647) (lf 1941613) (lf 136354072559706) (lf 12282388647))) (node (node (lf 5570256915) (lf 7315628109) (lf 8658034801) (lf 5570256915)) (node (lf 2214830097) (lf 16443482325) (lf 3359079) (lf 2214830097)) (node (lf 1360113478899417126) (lf 12987084340327049003040) (lf 1277980) (lf 1360113478899417126)) (node (lf 1414162721943142426) (lf 1925351) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 92918464454791) (lf 1745101) (lf 64329148424243) (lf 92918464454791)) (node (lf 1761427) (lf 13893197967) (lf 3440943) (lf 1761427)) (node (lf 100617059377319) (lf 136903762043093) (lf 3482023) (lf 100617059377319)) (node (lf 133602945179827) (lf 66528037642343) (lf 1523770) (lf 133602945179827))) (node (node (lf 15944059559947) (lf 7047028807) (lf 136905641320629) (lf 15944059559947)) (node (lf 12550643867) (lf 1728595) (lf 3195205) (lf 12550643867)) (node (lf 12416524425) (lf 121510733373595) (lf 3416479) (lf 12416524425)) (node (lf 16443154611) (lf 1630362445917470794) (lf 128656685744206) (lf 16443154611))) (node (node (lf 11745222791) (lf 120410416455883) (lf 136904768684216) (lf 11745222791)) (node (lf 85837127663781805736280084) (lf 1089990970819895442) (lf 3391835) (lf 85837127663781805736280084)) (node (lf 4094042157) (lf 14832738461) (lf 131951059927056) (lf 4094042157)) (node (lf 66524279136297) (lf 1639371844329504812) (lf 136354877866086) (lf 66524279136297))) (node (node (lf 1269907) (lf 13758980237) (lf 3187075) (lf 1269907)) (node (lf 10805813393) (lf 1540282755513507910) (lf 3506535) (lf 10805813393)) (node (lf 792729753094504590) (lf 63229100089443) (lf 128653330300956) (lf 792729753094504590)) (node (lf 103366643826842) (lf 1892527) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1204359) (lf 33539064438813) (lf 62129722499121) (lf 1204359)) (node (lf 14161436819) (lf 15906480269) (lf 3482023) (lf 14161436819)) (node (lf 160532187676712) (lf 118761685926086) (lf 3391851) (lf 160532187676712)) (node (lf 97318524493969) (lf 16242262243) (lf 117659421818926) (lf 97318524493969))) (node (node (lf 1138699) (lf 56630151012359) (lf 1666395090623021106) (lf 1138699)) (node (lf 963870386017157254) (lf 7583965263) (lf 3424567) (lf 963870386017157254)) (node (lf 1384489) (lf 977398781112287384) (lf 3506547) (lf 1384489)) (node (lf 133603213598867) (lf 136905372803303) (lf 1687630) (lf 133603213598867))) (node (node (lf 1171471) (lf 15638012103) (lf 1117027414004367540) (lf 1171471)) (node (lf 12550627475) (lf 50033618214931) (lf 3359055) (lf 12550627475)) (node (lf 58827026571307) (lf 120410617757850) (lf 3473791) (lf 58827026571307)) (node (lf 31339772796967) (lf 15906726091) (lf 126458199326806) (lf 31339772796967))) (node (node (lf 44533509398543) (lf 981897982156300426) (lf 16376496348) (lf 44533509398543)) (node (lf 8117414157133615939724) (lf 7852499029) (lf 3440993) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 6376087639) (lf 117657945423896) (lf 15906218155)) (node (lf 136901614280857) (lf 16175177901) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 2617368583) (lf 12685107357) (lf 13577380161131920359472) (lf 2617368583)) (node (lf 1253523) (lf 12322848423588720623686) (lf 3522845) (lf 1253523)) (node (lf 12081004712) (lf 5973401625) (lf 3539307) (lf 12081004712)) (node (lf 1466419) (lf 1612345848116297766) (lf 133052584837166) (lf 1466419))) (node (node (lf 13624254603) (lf 127008023109831) (lf 133605831098546) (lf 13624254603)) (node (lf 1269787) (lf 7583965257) (lf 3473723) (lf 1269787)) (node (lf 7046832169) (lf 51133398212635) (lf 3342709) (lf 7046832169)) (node (lf 1482805) (lf 136905372803241) (lf 1917034) (lf 1482805))) (node (node (lf 9731956875) (lf 15638012041) (lf 13872528070710125068344) (lf 9731956875)) (node (lf 14698373275) (lf 133605361361107) (lf 3490127) (lf 14698373275)) (node (lf 102815948431499) (lf 6241869853) (lf 85771570872336) (lf 102815948431499)) (node (lf 170427993702438) (lf 15772442795) (lf 126458467762266) (lf 170427993702438))) (node (node (lf 7674638256168252850312) (lf 7315497035) (lf 134156258083004) (lf 7674638256168252850312)) (node (lf 1318945) (lf 14295916693) (lf 3539297) (lf 1318945)) (node (lf 15906218125) (lf 6241787937) (lf 131951596797976) (lf 15906218125)) (node (lf 1414163272303001642) (lf 1974503) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 1368199) (lf 178126521466952) (lf 16175145137) (lf 1368199)) (node (lf 14429659271) (lf 14027448523) (lf 3227941) (lf 14429659271)) (node (lf 30239724199943) (lf 8120901705) (lf 3285391) (lf 30239724199943)) (node (lf 63225878470707) (lf 128108608643271) (lf 117659958689846) (lf 63225878470707))) (node (node (lf 11476885643) (lf 1646665) (lf 1675405039931916340) (lf 11476885643)) (node (lf 50031738707987) (lf 132505178579089) (lf 3350935) (lf 50031738707987)) (node (lf 15637749927) (lf 12765570287405265141786) (lf 3449251) (lf 15637749927)) (node (lf 7852236853) (lf 1925227) (lf 117661569302606) (lf 7852236853))) (node (node (lf 13892722831) (lf 58829979623499) (lf 136905574121688) (lf 13892722831)) (node (lf 1286173) (lf 1089990970954121427) (lf 3490135) (lf 1286173)) (node (lf 1053944579064430763) (lf 14832853197) (lf 117657408552976) (lf 1053944579064430763)) (node (lf 101167352135846) (lf 62129722712141) (lf 128658296356966) (lf 101167352135846))) (node (node (lf 5570453523) (lf 14027432139) (lf 1056889) (lf 5570453523)) (node (lf 2214797329) (lf 1761367) (lf 3408231) (lf 2214797329)) (node (lf 1360113478899417102) (lf 12987084340327048937504) (lf 113260167282716) (lf 1360113478899417102)) (node (lf 103916399648939) (lf 1925327) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 92919001391241) (lf 14228750536) (lf 63228563054643) (lf 92919001391241)) (node (lf 1499271) (lf 936862535504150670) (lf 3457327) (lf 1499271)) (node (lf 100616656707719) (lf 136903762043081) (lf 3506545) (lf 100616656707719)) (node (lf 133603213615283) (lf 66528037642313) (lf 117660227125306) (lf 133603213615283))) (node (node (lf 24740957921293) (lf 7047094345) (lf 16443662549) (lf 24740957921293)) (node (lf 14698127515) (lf 50033618231379) (lf 3227973) (lf 14698127515)) (node (lf 15637881001) (lf 120410684874907) (lf 3359103) (lf 15637881001)) (node (lf 12685090997) (lf 1630362445917470762) (lf 131955220676686) (lf 12685090997))) (node (node (lf 13892706439) (lf 120410282221707) (lf 1121530463204868280) (lf 13892706439)) (node (lf 85837127663781805736280076) (lf 1089990970954113170) (lf 3490139) (lf 85837127663781805736280076)) (node (lf 7315267629) (lf 995415378645057692) (lf 85772107743256) (lf 7315267629)) (node (lf 66524279136281) (lf 16175177963) (lf 136355146301546) (lf 66524279136281))) (node (node (lf 1466515) (lf 14832771277) (lf 3293443) (lf 1466515)) (node (lf 10805780625) (lf 1540282755446358086) (lf 3211625) (lf 10805780625)) (node (lf 1450033) (lf 194621209362531) (lf 131951865233436) (lf 1450033)) (node (lf 103366643761306) (lf 1695919) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1204363) (lf 1423171020843745308) (lf 13577380161132188991568) (lf 1204363)) (node (lf 15944596496403) (lf 1695823) (lf 3514795) (lf 15944596496403)) (node (lf 1417385) (lf 1777753) (lf 3441003) (lf 1417385)) (node (lf 132503030833297) (lf 1892455) (lf 119858445107246) (lf 132503030833297))) (node (node (lf 5033287691) (lf 56630687883271) (lf 134156727894226) (lf 5033287691)) (node (lf 12416393365) (lf 5436465169) (lf 3473719) (lf 12416393365)) (node (lf 3825541159) (lf 1794139) (lf 3539315) (lf 3825541159)) (node (lf 837769598330101906) (lf 136904835915977) (lf 1753174) (lf 837769598330101906))) (node (node (lf 43433863553039) (lf 14564335817) (lf 2039929) (lf 43433863553039)) (node (lf 14698111123) (lf 63227757748243) (lf 3408207) (lf 14698111123)) (node (lf 58827831894059) (lf 1810525) (lf 3506559) (lf 58827831894059)) (node (lf 1396146674501828646) (lf 15906726059) (lf 128657222615126) (lf 1396146674501828646))) (node (node (lf 44533509529617) (lf 1053955576194228362) (lf 16376496316) (lf 44533509529617)) (node (lf 8117414155484147122316) (lf 14564368595) (lf 3473761) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 6376087631) (lf 119856968712216) (lf 12685025453)) (node (lf 136901614182553) (lf 132507057627309) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 4764852231) (lf 12685058205) (lf 16175177961) (lf 4764852231)) (node (lf 1253511) (lf 12322848423588720623630) (lf 3178785) (lf 1253511)) (node (lf 1368103) (lf 66526426882073) (lf 3178861) (lf 1368103)) (node (lf 63225610018867) (lf 1612345848116068390) (lf 102266795671606) (lf 63225610018867))) (node (node (lf 10403045515) (lf 963883583378350214) (lf 2007157) (lf 10403045515)) (node (lf 32437539397651) (lf 7583965201) (lf 3506491) (lf 32437539397651)) (node (lf 7046897705) (lf 12765570287955625001034) (lf 3252619) (lf 7046897705)) (node (lf 4094074931) (lf 136904835670185) (lf 1966192) (lf 4094074931))) (node (node (lf 113809185431691) (lf 1663051) (lf 13872528070709319761976) (lf 113809185431691)) (node (lf 120409073868947) (lf 133605361377491) (lf 3359063) (lf 120409073868947)) (node (lf 129205167038635) (lf 6241820701) (lf 100065222246416) (lf 129205167038635)) (node (lf 12416639155) (lf 15772246187) (lf 128657491050586) (lf 12416639155))) (node (node (lf 7674638256168252833928) (lf 6241787981) (lf 134156258083004) (lf 7674638256168252833928)) (node (lf 18143888220177) (lf 14832836821) (lf 3162467) (lf 18143888220177)) (node (lf 8707709976289488486540) (lf 5973352481) (lf 136349643374616) (lf 8707709976289488486540)) (node (lf 1414163272303001626) (lf 1974479) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 1630343) (lf 1679561) (lf 1085497268139327664) (lf 1630343)) (node (lf 14429905049) (lf 14027448519) (lf 3326245) (lf 14429905049)) (node (lf 56628540203047) (lf 5973286937) (lf 3375473) (lf 56628540203047)) (node (lf 63225610002451) (lf 1044962122311188646) (lf 128655075131446) (lf 63225610002451))) (node (node (lf 13624369291) (lf 5436416071) (lf 16712114419) (lf 13624369291)) (node (lf 50031738707979) (lf 132505178546321) (lf 3547567) (lf 50031738707979)) (node (lf 12416589993) (lf 121510733439179) (lf 3187075) (lf 12416589993)) (node (lf 12416622771) (lf 59930565173323) (lf 119860592590926) (lf 12416622771))) (node (node (lf 11745222795) (lf 58829979639883) (lf 136905574121656) (lf 11745222795)) (node (lf 33537319477275) (lf 981902380739747986) (lf 3539287) (lf 33537319477275)) (node (lf 1053937981860438154) (lf 14832853149) (lf 119856431841296) (lf 1053937981860438154)) (node (lf 1515577) (lf 62129722712109) (lf 131956831289446) (lf 1515577))) (node (node (lf 12013707411) (lf 14832738507) (lf 1056881) (lf 12013707411)) (node (lf 1297054836503805968) (lf 12617996333166656897094) (lf 3424615) (lf 1297054836503805968)) (node (lf 1360113478899384334) (lf 12987084340326780502048) (lf 117658213859356) (lf 1360113478899384334)) (node (lf 103916399648923) (lf 1925295) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 110511187435657) (lf 1630279) (lf 1666395641519816786) (lf 110511187435657)) (node (lf 1761415) (lf 1712209) (lf 3506479) (lf 1761415)) (node (lf 127005875314855) (lf 136903762043033) (lf 3391859) (lf 127005875314855)) (node (lf 102816619585683) (lf 13282160193960348811304) (lf 119859250413626) (lf 102816619585683))) (node (node (lf 95117487743115) (lf 7047159881) (lf 16443662517) (lf 95117487743115)) (node (lf 102814874558611) (lf 63228026200147) (lf 3260741) (lf 102814874558611)) (node (lf 15637749897) (lf 120960977617098) (lf 3383707) (lf 15637749897)) (node (lf 16443187381) (lf 1630362445917274154) (lf 133054732320846) (lf 16443187381))) (node (node (lf 13892968591) (lf 120410416439435) (lf 16443613405) (lf 13892968591)) (node (lf 121508719763613) (lf 1744981) (lf 3244381) (lf 121508719763613)) (node (lf 7315365933) (lf 778331) (lf 100065759117336) (lf 7315365933)) (node (lf 136901614297269) (lf 15906726093) (lf 136355548954736) (lf 136901614297269))) (node (node (lf 1728659) (lf 15906513101) (lf 3326211) (lf 1728659)) (node (lf 88521156264080) (lf 14564384979) (lf 3309929) (lf 88521156264080)) (node (lf 62125695688749) (lf 194621209395299) (lf 133051376877596) (lf 62125695688749)) (node (lf 102816283967642) (lf 1080992568866095278) (lf 102816283967642) (lf 102816283967642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x160a2f0c2cf0609 0xa322f1c5510302 0x179e15285e586c6 0x13ca2f4c2470439) (w 0xc642b444f38a7e 0x177c18c856c8bd7 0x17b603d81fa8adb 0x14ca2f5c5eb0bb5)) (q (w 0x14d427245ef8a6a 0x14ce1bb853309cb 0x11c22f8c39b0891 0x138a245c48b0a7a) (w 0x14fc29e45f38a7e 0x17de23884e30beb 0x14fc25545f986ee 0x17ee24284f88957))) (q (q (w 0x17d429845fd8722 0x17c42ffc4710beb 0x14f429f85168c03 0xac4159821c8c07) (w 0x12f429785108c0b 0x5ca303c21507b2 0x6840fc4609822e 0x18362a384708c17)) (q (w 0x183e23884890a91 0x22308c14702e9 0x6dc0d34613834a 0x58c0b284668c2b) (w 0x185e21b842a82cb 0x115230cc20d0b35 0x17c075461b8756 0x187627584e880bf)))) (q (q (q (w 0x1332265c51b0995 0x127e24f84cd89d6 0x1362241c4830949 0x121c25744a58a7e) (w 0x150c238448789ba 0x136630784a8895f 0x12722a1c25f0b49 0xd842d3460f890a)) (q (w 0x18861fe85828c3f 0x133a311c53509a1 0x146c2a244cf8a7e 0x5dc24ec471093a) (w 0x128624484a08c4b 0x872313c6230991 0xc2c2cc462986aa 0x133c27145958b2a))) (q (q (w 0x32402c80ea899f 0x18b625c82148c57 0x12060828481092d 0x3aa24bc25f0685) (w 0x10dc22c462f80ae 0x18ce02c80088c63 0x18d606480c50011 0x10a2319c6330b49)) (q (w 0x14fc2624637886e 0x136a31cc4e3098b 0x10dc22a44db8a76 0x18f623a85b28c77) (w 0x17662ec82c30b99 0x18fe2d482c30b61 0x14622a3c4eb0a8d 0x14fc2814519890a))))) (q (q (q (q (w 0x14fe29a85208a07 0xd041a2827704cd 0x27c04d80088c83 0x6dc0de81fa8c87) (w 0x191e29b84788c8b 0x192608280010926 0x147a325c1450292 0x51c0bc464d8a76)) (q (w 0x147c29d84f48c9f 0x11ec23c800089eb 0x11ee04c800888f3 0x14ec24c4651813a) (w 0x195606683408ca7 0x12c232bc1170395 0x45c1c844898912 0x121624284a68963))) (q (q (w 0x196615781810819 0x18a232dc42f08c9 0x197619f862986a6 0x196a28fc6530a3d) (w 0x7f2329c41f07a6 0x146c284465b8672 0x12b61e084ad0a13 0x146e23581c108c9)) (q (w 0x1112242c48509f1 0x70623584650382 0x141227cc147077d 0x14ee25185058a76) (w 0x141a32fc2eb05b1 0xeec290c5210a6a 0x12240f64661883e 0x199606681fe8cc7)))) (q (q (q (w 0x11aa333c117038d 0x174004466985e6 0x19b606580088cd7 0xcfc1a1866f8106) (w 0x19ce0ee85b28ce3 0x16a227bc53509ed 0xd4075453586be 0x169402e86328ceb)) (q (w 0xd8c2a185a880bb 0x92c10e454386be 0x51c2cd463385e2 0x19e604f86708cef) (w 0x3ac159835701fd 0xba414e827d043a 0x32c04980590606 0x169432185430cf2))) (q (q (w 0x150c065834506c6 0xdec2d645438c86 0x194c1dd46798b56 0x121624281ca8ca7) (w 0x7a233dc42f08a9 0x4f41d8467d836e 0x14d233fc45508b2 0x14241df45358a86)) (q (w 0x14d629a861e8a87 0x85400086470971 0xfec1fb83808973 0x191e02680ea8c3f) (w 0x11aa340c1a103fd 0xbc423246838402 0x8be121822e8d0b 0x1472343c2af06ed)))))) (q (q (q (q (q (w 0xbcc213451d89d6 0xebc18e84548d13 0x115409e84588d17 0x9f41418068827b) (w 0xd1413b83408d1b 0x1a460d0842c8d1f 0x17d623885f50899 0x1502349c5f706e5)) (q (w 0x11c4197869589b6 0xcfc01b82668d2f 0x133c1bb46998682 0xaf425c44cf85f6) (w 0x14cc22742c5858a 0x8a299c39b0632 0x46037806b0022 0x137420f84eb0a49))) (q (q (w 0x13a628e84e88d37 0x3aa28ec1a10851 0x13640e4469d817a 0x1344272837289b3) (w 0x1396152840689a3 0xdda34fc1530d01 0x151c26a46a18546 0x1504238454788e2)) (q (w 0x130e26182148a83 0x14f629e85f306e1 0x184a26ac4eb09a9 0x12242a445f382a6) (w 0x7ce23881f30d47 0x1362254c4b70951 0x5c18246a583ba 0x1a9c11883048d4f)))) (q (q (q (w 0x75400a81228d4f 0x1aae175867e8d53 0x10a2301c60308e1 0x852356c43b0336) (w 0xe9422a44bd897a 0x1ac621b84268d5f 0xec2359c43708c9 0x130410a4135826a)) (q (w 0x181e0ae86068983 0xe2c1c881290745 0x14f629e84708253 0xd1226ec4eb09b9) (w 0x1a8c23844eb81a2 0x17dc1ba46a383de 0x11c434a83308bef 0x1ad6111828c8d2b))) (q (q (w 0x19aa116c22d0609 0x11cc2f8466b80b2 0x1a1e23b86868be3 0x14ca267c361099d) (w 0x11f4000453388ea 0x623f800088fb 0x41223fc4930209 0x12ec10a4105892a)) (q (w 0x85625f82148927 0x11c224ac54908e1 0x12dc24644718a8a 0x12de29b84ee891b) (w 0x13c2249c5390925 0x14bc08244bb8a5e 0x12f629784bc820b 0x11f210ac5150429))))) (q (q (q (q (w 0x1384260447d89c2 0x625a8000897f 0x185225ac2570d69 0x4c05244c1839e) (w 0x7ec0b1815689c3 0x1c04184ef83fe 0x1456174868889e3 0x14be21482eb0859)) (q (w 0x14de234816b07d1 0xb5a29cc0bb03f5 0x21416b454580fe 0x1a261bc842c8a93) (w 0x1ad60c682bb0855 0x1a260c682bb0d11 0x132235bc13103a9 0x13ea264c41f0a7e))) (q (q (w 0x88c1c5832f09ba 0x12fc27f44fb84ae 0x140600085008d73 0xbdc1dd850909a5) (w 0xb0c12b822306f6 0x1aee066834289a7 0x2235ec07b0011 0x119235fc0cb018e)) (q (w 0x1b0622085378a6e 0xcba361c44108c9 0xfb41c0469b8d36 0x1a5e12b86968d8b) (w 0xe7a29ec2a50a79 0xd6c10e412f825e 0x120428946c786b2 0x1a1617786848a27)))) (q (q (q (w 0xb6a364c2c305f1 0x10ca365c30500fe 0x6ce224844f0366 0x66e0cd843f0851) (w 0x1132366c27904cd 0x22097c449025e 0x137c1a846cf80fe 0x27c35f4351897a)) (q (w 0x1034139860689bf 0xc12139c39b080e 0x98c1a144078456 0x10ac23081fa8c0f) (w 0x7f40dc81a88da3 0x72236ac1ff0da7 0x3040fe41c9831a 0xbda36cc1530daf))) (q (q (w 0x21427846db8446 0x1b2a36ec2d909e3 0x1b2a36fc2190482 0xd0a370c2190456) (w 0x1c04186e384ce 0x432372c69905b2 0x27c00446e78416 0x1bae1f184648dd3)) (q (w 0xd0c15d824f0ca5 0xc6c10e46538682 0xc8410e46ed863a 0x9f42f446ef8646) (w 0x6f408645e985de 0x4cc0e881208de3 0x115a090c397002a 0x116a0e8c44303be))))))) (q (q (q (q (q (q (w 0x11aa090c22b0242 0x11a2115c3e10416 0x6a2379c4430412 0x1bd60fc81fd0102) (w 0x11aa1c1c3f30705 0x43237bc3e10422 0x78422d46f983c2 0x116a37ec3a90df7)) (q (w 0x135417c46ff826e 0x1b6e16186da8e03 0x18a435945478a8e 0x1c160c384168e07) (w 0x5ac23443e787ce 0xa0413c833e8e0f 0x9e41aa86b284f3 0x872384c2cf0dda))) (q (q (w 0x6840fd470b84fa 0x10ec0ce842a8e1b 0x1c3e06681fc833b 0x1acc233820d06b9) (w 0xf942334711886e 0x8741f186b28e27 0x1c5e16686290e2b 0x152621385490851)) (q (w 0xe2a09cc1390761 0x19fa38cc21f06f6 0x87238dc2190882 0x117c22a46c18d82) (w 0x18a4361821c8e3b 0x86411486ca8d87 0x1c8610c835c8e3f 0x1c8e30684dd0665)))) (q (q (q (w 0x69a21cc439084d 0x17fc22747258372 0x17fe25f852a889f 0x1492393c2e705b5) (w 0xf8c0e0452589aa 0x86c1f447298436 0x13a6274840c8e57 0xbda396c2af0d0e)) (q (w 0xe6c206472f8586 0x1cce30981fa8e63 0x1152243c48703e1 0x142a39ac4650bd2) (w 0x12240f84737899a 0x1cee17386988e73 0x157a198c0b30661 0x16642ca83190126))) (q (q (w 0x16660a981fe8b2b 0x1cf60fe81b903fd 0x109a061c0c303f9 0xb5a178c2f105ce) (w 0x10bc237473f85ce 0x83e10784688e83 0x6ca173c2e70a89 0x93400841b38bfe)) (q (w 0xefa008c06f027e 0x2040fc454584a6 0x13d420f45ff83fa 0x1d0e0dd81a889eb) (w 0x1d1603e80130011 0xae23a3c4a102e9 0x74c0ff427584ea 0x1d2e03e80088e93))))) (q (q (q (q (w 0xd141a182e90e15 0x109c0dd81a68e9b 0x78c07f474f885a 0x1d46167842c83c7) (w 0xb3c21381bb0859 0x6ec0d3842c8377 0x54436a41bb859e 0x1d5606580ea8ea7)) (q (w 0x44e08c81130c91 0x11a4233828106b9 0x1d660ca84228eaf 0x5ca3adc64d0845) (w 0x6540e3475d8942 0x12b61bd84ac8ebf 0x2f605e83570685 0xd0a3b0c3f90701))) (q (q (w 0x13ae27582d905d2 0x1d8e00180070149 0x8ca3b2c2e905b1 0xf432442438486) (w 0xdec210403b8076 0x192621b851c807b 0x6e41e881f5034d 0xf7c232846704ee)) (q (w 0xcdc0fa83d08ecf 0x196a3b4c46508ce 0x7dc1a1465b88c6 0xf1c32d846903ef) (w 0x115c30a8769078a 0x87437682490a92 0x10a421380850ece 0x119a1e2c2f1086e)))) (q (q (q (w 0x6dc08683e10416 0xf1422c813d0c2a 0x10dc2148427010a 0xf1e1118290878b) (w 0x115a32dc6670b05 0x11dc2724667826e 0x198e331849489cb 0xb6a3b3c0c903f9)) (q (w 0x11123b4c33905d2 0x1dae235846705e6 0x16e02b805b0011 0x169a3b6c0c90011) (w 0x7e23b7c5ab0446 0x82c37a4771837a 0x1dd617482d68ee7 0xfa2334c6690889))) (q (q (w 0x119c0ab828107e2 0x223bbc16508d2 0x1dee0468779811e 0xe12383c70708c9) (w 0x1dc23bec39707e6 0x4cc0bd4771836e 0xabc2de4133826e 0xd342b8477f854e)) (q (w 0x1316262828e8ae3 0x7ea146c2570519 0x7f2322c6450352 0x1e0606480eb0062) (w 0x7fa362c3eb0d89 0x1d140fd47838352 0x10dc233474581d6 0x134626886c88f0b)))))) (q (q (q (q (q (w 0xb123a2c7810e89 0xfa2128c25904a2 0x8240fc42598502 0x7600e806c83f3) (w 0x1c1f4c07f0c81 0x119c12c84688f03 0x1c2e179870a84b3 0xdd23c3c21b0571)) (q (w 0x8340614789854a 0x119c385846a8187 0x105c1f683b28e17 0x110c10484668767) (w 0x1e3612b83328f17 0xe2a3c7c2b70439 0x1411844f589ea 0xef2118c2db0d96))) (q (q (w 0x127c0bb46cb828e 0x1b1c108846e893f 0xdec2fe847088df 0x1c8e05987228bfb) (w 0x15be185830d0add 0x15bc2e583190ac9 0x158c18685b48acb 0xc1412286a68f23)) (q (w 0x75403e81aa8f27 0x1e5618585b28357 0xb0c36485250849 0xc14122845a8a4b) (w 0x1e6601680428f2f 0x1da2173c2ff05cd 0xad41f347698106 0x1b261b286c887cf)))) (q (q (q (w 0x1b7a25ac3670969 0xd9c36d46df848e 0x1e2623b87888db7 0x151a3cbc31d0f2d) (w 0x31c3c0454786ce 0x180623986008f03 0x13ea29ec4770a79 0xd9439744fb86d2)) (q (w 0x1c7e18e871e8e5f 0x1d4a3c4c3630f11 0xd8c29e4753800e 0x1a5e1b386968a7b) (w 0x122a269c36909a5 0x11cc139479b86d2 0xa9c023829084e7 0xd02148c3610446))) (q (q (w 0xdec1c64361868e 0x153415385748f3b 0x1e86111838e8f3f 0x223d1c43708ad) (w 0x3c42b947a5813a 0x4c404e81228f4f 0x95c19a41238356 0x1ea612b83c08263)) (q (w 0x11aa011c24d0045 0x19a438947ab87ca 0x664086466987ca 0x112e1cd844a8e27) (w 0x36c04380890075 0xb3c213403b81ba 0x2261c183d0810f 0x9643b5872b0889))))) (q (q (q (q (w 0x37615d836081b7 0x7ea1b0c1df0df1 0x7a422c43838412 0x1116278842a87a3) (w 0x164a2ffc14b0bfd 0x10822c9c5b9022e 0x14861bd86cb0a42 0x147c0b9472b832a)) (q (w 0x14ec0e3451f8842 0x6541bd81170d96 0x9b417086b88a77 0x108411d812d0746) (w 0xe341c883c1084a 0xdec0a3853b02e6 0x129c28485fb0c1e 0x6540e384a30c9a))) (q (q (w 0x11d42fb43a3822e 0x3cc078854a8947 0x14ee23a85f8894f 0x17822a5c75d0929) (w 0x1782122c2450492 0x18f2120c241048e 0x14d430646b98886 0x1d6616187588ebb)) (q (w 0x17523d6c5e30b5d 0x5dc3088597022e 0x62e09b818a8b2f 0x175630f83cd02ad) (w 0x122a243c4870665 0x2ec3a247af8a6a 0x1a8618a86a08e8b 0x12060ed81d90901)))) (q (q (q (w 0x191a1dec5090779 0x1ce424a47b18172 0x10b429782d68e73 0x1ece1a683308a5f) (w 0x12523dac5350a81 0x14d426c47b78a6a 0x1eee21b84688f73 0x11fa351c1950d45)) (q (w 0x11cc22547bd840a 0x1efe1a685f68897 0x76e0ed8111038d 0x195a331c1470cc5) (w 0xf5c36547c18952 0x1f0e314846887af 0x11a23e2c085034d 0x8f41d047c7887a))) (q (q (w 0x56c0af840b0812 0x57e15a878e82b7 0x119a11ec14703d9 0x10921d0c1bf037a) (w 0x92409c440986f6 0x1b1a09cc6310f46 0x18c43d187bb0492 0xec412484588f1f)) (q (w 0x9620e8c1d10886 0x1f2608584430372 0x962289c51307b5 0x180c20647cb8886) (w 0x95c27c440d8736 0x180e0a886d689f3 0x12c236bc21f0539 0xa942ad47cd8446)))))))) (q (q (q (q (q (q (q (w 0x15822a9c77f0aa6 0xa9c2db455b861a 0xbbc12483248eff 0x15823e7c45908ae) (w 0x10dc2a446738ce6 0x8741f1846a8fa3 0x45c31247d38d8e 0x61c0c4810c8c4b)) (q (w 0x45c11185fc8fab 0x1f6610587aa8faf 0x1b32341c3470d05 0x15421e5c0390796) (w 0x1e22366c5a5008e 0x11e2274c2a509d2 0xa24199832f00e6 0xf1a039c04b0092))) (q (q (w 0x1eaa144c117093e 0x2cc2ba43338422 0x1c4c1c1449f8b6e 0x12740bc4383821a) (w 0xf841088784893b 0x1f6e0c684d88f57 0x11623eec2570af5 0x1e8221dc1e50876)) (q (w 0xea422b47a1822e 0x21430a47df83ce 0x11f23f0c4270852 0x15ca23ec0b5016e) (w 0x45c3ce47e3869a 0x1f9e1bd86ca8fcb 0x47c1d487a30355 0x158c18c85c08357)))) (q (q (q (w 0x1fae15285f88fd3 0x129c2ae80f50a99 0x1fa4152856c894f 0x15a22a6c37306ea) (w 0xbc42a4455d861a 0xbc41d783248a93 0x6ca178c7a30c62 0xab413785ef05ca)) (q (w 0x1a4c257839b0c02 0xa9c26242ad8a76 0xb9c213432589c6 0x167a262c4370c62) (w 0x1e6c27145718ae2 0x8ba2cfc2a506ee 0x1962300c0170602 0x60439646598736))) (q (q (w 0x194e1bd86528e5b 0x8a3cdc04d0ea9 0x5c43d64023827e 0xf1e1b483c68f5b) (w 0x1eca146c3670519 0x3ec3d847b386be 0x17b603e85ec8f63 0x19621b1c3630d41)) (q (w 0x42c334465988e6 0x11160d284448cd3 0x56a0d5c1e10355 0xd7c26841018202) (w 0xd7e1b487d682b7 0xea039c36700e5 0x11d41b1403b81de 0xd8e1b3878c81df))))) (q (q (q (q (w 0x6aa1b3c47709d1 0xd9429241ab8212 0xda601984ea86cb 0x1b8a268c2190f0d) (w 0x190416c82e90436 0x1496059857a89d3 0x105a350c00706d1 0x1e1e14f86e38732)) (q (w 0x17321b2c37b06c9 0x173617d86c90446 0x223c6c2a9078d 0xc2c2ce47d7833e) (w 0x7bc35a83308b3b 0x8720f7c4ab094a 0x51c0f94407880e 0x1aa635b86a88d6b))) (q (q (w 0x1ade2ef830b0b91 0x18423f4c34d0ba5 0x3d42a847ed808e 0x98c12f83fe8fdf) (w 0x1b5e14f86d68fe3 0x240ad87b10fc5 0x56e05080990b4e 0x25e2d380970ac1)) (q (w 0x147429784610685 0x7ec0ff83810072 0x82c1c1469f8d3e 0x68434f47f383fa) (w 0x1fcc0a683828d3f 0xe0e003869e829b 0x7ea34fc20d0e89 0x56c15647f38fae)))) (q (q (q (w 0x16ac1cd872d0aa2 0xd1c24b415b8b06 0x16a42cf86930b4a 0x159405085a702b6) (w 0x15420adc0910142 0x122c28b86590c8e 0x122e07685830b56 0x191c24bc7ef0ac1)) (q (w 0x56a2cfc0ed0122 0x16b20adc47b0916 0x16941fa829d0e32 0x14ec15687eb053e) (w 0x122e25784f70736 0x25e1858319012d 0xdc01785ab0916 0x3c42b0402f8d7a))) (q (q (w 0x2e4245c5730122 0x56c35e802f0cb3 0xff42d2402f8b5e 0x28404885650fd6) (w 0x2842d3415b805e 0xb2e165842a8e33 0xd02396c7e30b51 0x3b431747e386ae)) (q (w 0x8343f947f58012 0xbc04c87f48fef 0x4c42d247f582b6 0x1af2098c5ad0b52) (w 0x56c3fa86598cb2 0x88c1fe85bc82b7 0x13542e486b705f6 0xbc2eb860d0142)))))) (q (q (q (q (q (w 0x15d2017c5b302b6 0x15fc185854707de 0x56e1a685790aee 0x10222bcc19f09dd) (w 0xfac01744098586 0xb1411385aa8aff 0x169c17d82f9046e 0x1354349853b0696)) (q (w 0x942d3830b0c1a 0x10b2113c47b0142 0x16a2162c1a300fe 0xfac2d64227844e) (w 0xe400384ea88f7 0x13aa29dc70f0fe6 0x16b22dec00704c6 0xd1c29f85050ca6))) (q (q (w 0x1a4c257854107d6 0xbc11385ab0b62 0x1dbc2d245c9812e 0x183418587008baf) (w 0xd0415d82cf0b4e 0x1a4a113c2270b92 0x89e1138347012e 0x284017815b0b51)) (q (w 0x2e4004415b8d26 0x25e04b822702b6 0x25a0adc77f0aad 0x89a04bc22700f6) (w 0x89c06380970cda 0x32c3284097812e 0x166c3f385b0818f 0x1db22abc5ad0b56)))) (q (q (q (w 0x25c11386910106 0x1ad42bd45c98702 0x14bc0c680b90ae2 0xd3405683810012) (w 0xc2c2c185a90d26 0xbc1f8807b0b4e 0x2842e48097044e 0x204041842c812f)) (q (w 0x89c06380968103 0x167c00440838afe 0x20c32c80830132 0x16941bd87a88107) (w 0x16c42d485ad012f 0x15cc0798550844f 0x15c604185b281e7 0x44a2bfc0a10a75))) (q (q (w 0x10f416541138322 0x1c06884ea8323 0x13ae0a381f08597 0x97612e80d10685) (w 0x181a2cfc25f0595 0x19f421445c98196 0x1642303c459027a 0xc6422746538ce6)) (q (w 0x14d432985b30ac2 0xf04344832e8cb3 0x12ac12b8147047a 0x12ae29a8503094a) (w 0xa9c023832506e9 0x45c24e43258a6a 0xeb437d449d8a6a 0x11541ca84268a07))))) (q (q (q (q (w 0xcc42bd4395860a 0x1d3a2bdc5350d2e 0x15ea336c09b0142 0x15ee29a854109b6) (w 0x14d432984d90b21 0x19f634b85ac89b3 0x169431e83470b52 0x19b61c0866d0576)) (q (w 0x15f2344c1eb07da 0xc14059821f0bce 0x136c26682bb06c6 0x95c2a0860d0af6) (w 0x16942d485ad0a6a 0x1ecc2ba457b8c7a 0xd1c2bd457d8b6e 0xd1c33e457b8d12))) (q (q (w 0xd6420382bb0c7a 0x15ec2d485a506b6 0x10b22bdc1eb0cda 0x1c82306c74f00fa) (w 0x24c2b0466d842e 0x196235ac3190cfb 0x16cc2d7839b0126 0xfcc31e80a10b56)) (q (w 0x7a22bdc57b07d6 0x6443ab81bd0126 0x4f431880a10c2a 0x15ec0f5809b086e) (w 0x10a416884c08323 0x1b1c1d383810f26 0x115431881eb0322 0xe820c8c57b086e)))) (q (q (q (w 0x2841e281e90786 0xf0e23b85ae837b 0x18c40c880930379 0x6462bd8437027a) (w 0x16920dec3eb0d11 0xd1c18385af0a7a 0x69a0dec1bd0322 0x109c0dc82d10142)) (q (w 0x7ac1f683810c6e 0x6f417784370eae 0x127c0f841a78322 0x13b427184890956) (w 0xa942d742d1828e 0xf0c1b8849f8b4a 0xb442d644ab8a6a 0xcbc3ee857c85a3))) (q (q (w 0xe0421382bb0662 0x1294168858307f6 0xc1c0d384ab09c6 0x10dc17787570402) (w 0x14d41a38191037a 0x7be05981ee834f 0xc7436381a70b51 0x7ba0d3c191037a)) (q (w 0x12ac27185730a6a 0x80421b830707d6 0x10dc17787570b52 0x6440de8347034e) (w 0x6440de831d0d8e 0x156408b854e8323 0x6f612b8324834f 0x15420f7c6030e65))))))) (q (q (q (q (q (q (w 0x6f62d285ad037a 0x22168c61309dd 0x2fe30181ef017e 0x220f7c61303fd) (w 0xbbc353432582a2 0x37c2f6433185d2 0x2ec04f80eb0012 0x67409e83d081bf)) (q (w 0x166a0cec2e905e6 0x14d425743d18322 0x10b425481c8894b 0xd1c34b82bb092a) (w 0x1f6c36841c98a6a 0x150426d8363015a 0x14d41a386970576 0x12be0498672892b))) (q (q (w 0x16a431e85ad092a 0x12562c885a507a2 0xdfc1ec84bb0a21 0x13cc28c838d09ca) (w 0xd9c27184e702fe 0x45c2d7839b0f12 0xd742c1826b07d6 0x10641a3833107ee)) (q (w 0x16ac2d2866d076a 0x3c433e43d98b66 0xfcc2b9859107b2 0x4c06f40f1892a) (w 0x7f40fd86d90be6 0x1d1206fc20d0176 0xc1c20341fb81da 0x16b434b82bb0d26)))) (q (q (q (w 0x16a41f985350b4a 0x16b425781c887b3 0xf6406f85a50702 0xf441ac835b068e) (w 0x3c42c885a90c7a 0x3c41e8820d03f6 0x3c629a869481bf 0x19fa09bc1370271)) (q (w 0xfec1c0842705ce 0x37c336843707e2 0x109c17386068273 0x37c21b86c50393) (w 0x676177819c83f7 0x1a402680510011 0x4343d1818b0276 0x6f42d4418b8726))) (q (q (w 0x160c0c583c3094e 0x11140fd81c907fe 0x82c1048139068e 0xa0c13e84370eae) (w 0x37c1e8819d06ba 0x62e37387568273 0x37c21b83d10662 0xba40c5419d8cda)) (q (w 0x4f40f2819d072a 0xf4409c831f0c62 0x16ba09cc0df086e 0x16943d684a706ce) (w 0x3a402881ee8317 0x3a6037868d009a 0xd1c1cc813f0316 0xea0c5c28304fa))))) (q (q (q (q (w 0x15cc2b08551091a 0x2400584ab09da 0x4940ff80ad0192 0x196a005c09b060e) (w 0x13b42c885ab0952 0x804005818d0956 0x75c09d80e9060e 0x4dc1e6818b0f46)) (q (w 0xfdc2c1834707d6 0xc7c1ae828304fa 0x824105810d027a 0xfcc33683310eae) (w 0x10dc09c83c507a2 0x304070400b81be 0x25405380a90012 0x5b431b8607034a))) (q (q (w 0xeac3c782590702 0x8343768455074e 0x1dc4086403b886e 0xec1e283e10792) (w 0x10dc1ad878f0d16 0xd64388820d0d8e 0xf4406f800b06b6 0x1c3401a860a8017)) (q (w 0x2e050800a806b 0xdda01dc53505ed 0x14d41b940958a6a 0x30629a832e814f) (w 0xdc206fc53506e9 0x14d417d40e18a6a 0x4e629a82fc81d3 0xcd20b6c53505f1)))) (q (q (q (w 0x14d4147418b8a6a 0x6f629a8292833b 0x1a1a0e4c5350d25 0x14d429941e58a6a) (w 0x7ee29a86a483df 0x11c212cc5350be9 0x14d434d428f8a6a 0x7ce29a81f28527)) (q (w 0x1c8a17bc5350bf1 0x14d42fe42f98a6a 0xbf629a85f685f7 0x128a197c535090d) (w 0x14d433143318a6a 0xd9e29a87be866b 0x18921b8c5350a95 0x14d414443738a6a))) (q (q (w 0xdd629a87388513 0x1a8a1bbc5350a99 0x14d415643958a6a 0xf1629a85cc855b) (w 0x20a1e4c535089d 0x14d409840838a6a 0xbe29a802e8263 0x10321e6c5350fd5)) (q (w 0x14d42b843d18a6a 0x101e26e875c87b3 0x1c52206c4d501d1 0xcba227c4370c36) (w 0xc5c261432f8166 0x6fc0f443138626 0x1bf41178396837f 0xd2c06f422f8752)))))) (q (q (q (q (q (w 0x1d240bd43178542 0x5ca0bdc15101a2 0x18740704127824e 0xd2e23a830b0eba) (w 0x1662238c08d0011 0x51c0f944878192 0x1256048855a891b 0x7fa251c6c90b51)) (q (w 0x1b6a03dc19f00f6 0x18c2255c3c70c4e 0x3c2257c4c50e12 0xad436140f18586) (w 0x5a403744bb856e 0xdec27d44c182ce 0x99613b8264898b 0x164213bc3ef0785))) (q (q (w 0x16ac2d685b10746 0x1e2c37384668747 0x15ca276c3ad09cf 0xeac38e432f865e) (w 0x13ee1b083a289e7 0x8f62e7823d0a49 0x2cc28584dd06c5 0xd6c2b985a5044e)) (q (w 0x18f413b86ed0322 0x16b40a383470b52 0x89e13b85a48323 0x12400682c70a01) (w 0x18440b9803b0252 0x141c250862309ee 0x111c0a385570a1a 0x7ac1e184010c7a)))) (q (q (q (w 0x88c2d685b106f6 0x1522006c2270b56 0x16a426985b1086e 0x169c113863d060e) (w 0xb1e01c82ca8253 0x117c37244d382ae 0x78430a4501886e 0x109c0db8085021a)) (q (w 0x13ec28cc63d0c6e 0x18f4223845703ae 0x1b141f583ed0802 0x166c1e183f10b06) (w 0xb1e163877689f7 0xb1c3b886f90de9 0x14041f286e508c6 0x9dc31e83c307d6))) (q (q (w 0x12a432d8590858f 0x63415d803b09ae 0xb1c31b84270a3a 0x140422b84fb03ae) (w 0x18f4183827707ca 0x88c1f886c507d6 0xf0c1f685ab0b4e 0x199c27342c7844e)) (q (w 0x134c38744d78c7a 0xf0c1f883eb020e 0x4340b0870e89cf 0x1b9423084e702c3) (w 0x9dc3c584d7086e 0xb1c1e183eb0c7a 0x14060b384fa89cf 0x166c00684370f0a))))) (q (q (q (q (w 0xb1c20b817d09ce 0x92418e85a70252 0xc1c10b8219046a 0xfb42d586c50c7a) (w 0xfc42c183eb0b5a 0x103c27d400d8786 0xf0c31484650e0e 0x1bb40c886ea846b)) (q (w 0x1b1431e82350252 0xfac2d683ed0b56 0x166c1e183f10b06 0x63435485908323) (w 0xf8c3958521082e 0x1144229821d0b62 0x6442178441086e 0xfb42d5863d0b36))) (q (q (w 0xfc42c183eb0b5a 0x12e20c8c00d0786 0xe440a4804b0442 0x128427b817302ee) (w 0x19842868507057e 0x5261bd82570776 0x18a412e80cd09dd 0x16ac11381490b52)) (q (w 0x160c1f585ad07da 0x5f41e1826b07e2 0xfb42d58117032e 0x5261e183f10b06) (w 0x5dc1c8828b0775 0x148c25085fb0a12 0x45c0a484210a4e 0x160c11386a90b22)))) (q (q (q (w 0xfb42d5837b07e2 0x5f41e183eb0b5a 0x18a40fb846a8293 0xeec12782570b52) (w 0x63421085230a12 0xf8c1bd84170292 0x1144229821d0b62 0x18f42178441086e)) (q (w 0x16b41f685ab044e 0x64400683c307d6 0x105420984d68293 0x13b420b41f78786) (w 0x1cea110c3c30c7a 0x1bb410e812905de 0x5240fb822107c6 0x18f413b800d0322))) (q (q (w 0x16b41f685ab0d8a 0xcba006c3c307d6 0x166c2d4814704ae 0x8041a3835b06aa) (w 0x119c2328221043a 0x18f420b84510492 0x160c1f585ad044e 0xf4c34283c307e2)) (q (w 0x14042334129801a 0x5261e1841503ee 0x64608b81950a3d 0x51c0c881230b21) (w 0xdec0be85830b36 0x5d2091c5ab0b62 0x108429384a10d9a 0xf0c13b818d0faa))))))))) (q (q (q (q (q (q (q (q (w 0xc7432e419182fa 0x93c2d482bb0b4e 0xf043d4841f0f9a 0x126c282864d09ee) (w 0x164408b81730932 0x160c11381910d52 0x110c217817d07e2 0x10dc2d8837b08a6)) (q (w 0x341e981290292 0x16b41f685ab0c7a 0x169a0b9c3c307d6 0x9c402586ed0512) (w 0x63c289864b04d6 0x100420f842100ea 0x16c41bd817d044e 0x16442c181450b56))) (q (q (w 0x50c3b9810d024a 0x10dc229812302e6 0xfc41f585ad085e 0x52422183c307da) (w 0x18f400683d30252 0x1284366817680eb 0x4340c480750a4e 0x9dc2c88773022e)) (q (w 0x48c0be85830b56 0x18f4221843708a6 0x341e98149085e 0xfc41f585ad0252) (w 0x5cc0a183c307da 0x48e13b86cc80eb 0x48c0de82230e31 0x1f5421085230996)))) (q (q (q (w 0xee403a86a9031a 0x114c2d8837b02e6 0x5242178443086e 0x160c00683d30252) (w 0xfac1f885ab0b5a 0x89c1e1863d07da 0x16c425585a8801b 0xfb435984bb0b56)) (q (w 0xa7c11383c30c7a 0x57c18d85a70822 0xf0c18385e90c7a 0x13ac2cd4075801a) (w 0x107c29384890d76 0x2b4100842f06f6 0x1c2c23285ad0576 0x9d41f5833f0e9a))) (q (q (w 0x1c542d882b904fe 0x18f41e1827709a2 0x7c40a385ac8253 0x166c1e1820107d6) (w 0x67439b83c08293 0x16b41bd8257028e 0x89c1e1859b07d6 0x5de050859082e7)) (q (w 0x10840a28513031e 0x141432683c10776 0xdec12b819d098e 0x10bc09283eb0b5a) (w 0x8241058465021a 0x12ac2d3846b02e6 0xfb42d581290b52 0x1c54135827f0b62))))) (q (q (q (q (w 0x9dc03a84d10572 0xf0c200863d060e 0x91c2f4829f044e 0x10440064075801a) (w 0x340af86850786 0x3603a81230786 0x3403ac3f10b05 0xdec264400d8786)) (q (w 0x1212091c2c3096a 0xdec3cb839103ae 0xfb42d586a7022e 0x87c2c182770b5a) (w 0x1152092c00d060a 0x5ce35781458f26 0x16441f883eb0249 0x18f42d381258142))) (q (q (w 0x63e15d83c30586 0x16c421b86c5084d 0xf0c0c7863d0323 0x12b40a4418f8576) (w 0x51c227846b0b62 0x16b42d5821b07c6 0x9dc1f583ed0d32 0x2b419f824f001a)) (q (w 0xfc42c1859b0682 0x61c0f141f18caa 0xb4019816f01d6 0xb619d82670072) (w 0x43401680c70689 0x11840eb83a30a06 0x115422d85830886 0x9dc1f683eb07e2)))) (q (q (q (w 0xd5c1aa84470802 0x7c431483ab0c76 0x1172016c59b001a 0x31e00686b90742) (w 0x63c31e802d0b51 0x19020f1c3c30576 0x82c3878039029e 0x1e0a0fbc0cd068a)) (q (w 0x1902110c0070072 0x434281822107d6 0x78c066834503ee 0xeac31d8277018e) (w 0x342d481f10c52 0xf0c15d818f0c7a 0x7c431483ab0e3a 0xaec0c7863d0b52))) (q (q (w 0x13ca0c7c3c3001a 0x18a4016863d001a 0x33431e83c303e2 0xfac1e141e3868a) (w 0x884281810c846b 0xeac31d827703ee 0x7c419d800d0c52 0xeac063802d0c7a)) (q (w 0xd5411a82670c52 0x9dc1e1863d03e2 0x18a41d5871d03c6 0x18f41e1800d03e2) (w 0x10bc1bd8660805b 0xf4c1f684550b56 0x3431d85b10b5a 0x78e1ee824f0c7a)))))) (q (q (q (q (q (w 0x7c631e800d08a9 0x16ac2c8872b0b05 0xfb4281859b07e2 0x110c22f810d0d76) (w 0x16c40f181f1085e 0xf4c31e800d0c76 0x103c1ee85ad07ca 0x44a0f1c18f0786)) (q (w 0xe341e080710052 0x17ec284814903da 0x51c29385230912 0x5642cd8583083e) (w 0x80410583f106f6 0x16c421785ad021a 0x1bac1f5851b08d6 0x1b0c31487170b56))) (q (q (w 0xe641d583ad074a 0x4a42c140298c7a 0x59c2d5841707e2 0xd541f3846b07da) (w 0x2840f44071842e 0xfac372845b0126 0x31c006863b04ee 0x1c43618219020e)) (q (w 0x28416c40718c7a 0x160c0eb83a300fe 0xfb41f583f108b6 0x3431d84470802) (w 0x166c1a981138c7a 0x119422081128253 0x78c014859b0252 0x18f41e1818f005a)))) (q (q (q (w 0x13c43a184ee8253 0x140c11083eb07e2 0x119403886bb021a 0xa4063800d0c76) (w 0x78c1e1818f005a 0x1c609480cd0c7a 0x140c0a680a30011 0x13c436e84610c8a)) (q (w 0xfac1f8845508b6 0x33403883530c76 0xb40f180290252 0x18f40c783c3001a) (w 0x44c277859a8053 0x1c04283f107d6 0x18ec174876905b6 0x166a016c63d001a))) (q (q (w 0x110416d84f10226 0x18ec1f583f108ca 0xf0c016863d001a 0x8c416a402d8052) (w 0x1acc232844100e3 0xeac014800d04ee 0x18f41e1802d074a 0x2c36287d08147)) (q (w 0xe9405182e900e2 0x3413b802d0756 0xb6014863d0786 0x18f400685190c61) (w 0x62c112847c80e3 0x13dc26e852b0716 0x1984283850b086a 0x1c42d8837b0776))))) (q (q (q (q (w 0xba40d686f30b36 0x16ac1c082df0882 0xeb41d2821d021a 0x111c1e183990756) (w 0x1c62d682570c7a 0x95c1bd867b0cc1 0x18f4006863b0b62 0x31e1f685aa8147)) (q (w 0xf742d680710146 0xb41e983e507c6 0xa42d4818f0786 0x1c61f683c2805b) (w 0x88c0b386e309e9 0x146c2d3842f021a 0x63c092846b08ca 0x16ac1f585ad06f6))) (q (q (w 0x18f4016819100e2 0x10bc09141138786 0x48e09284650b4e 0x16ac2d48113053e) (w 0x64403883eb0b5a 0xf0c014863d005a 0x16ac09185a88227 0x64403883eb0b5a)) (q (w 0xf0c014863d005a 0xa7c37f84168247 0x3408983ad0246 0x1152089c3c30c7a) (w 0x169c21784c50732 0x44c1a381250526 0xfac2d6825706f6 0x16ac2d4818f001a)))) (q (q (q (w 0x18f4016819100e2 0x169a089c3c30052 0x13dc1c5822302e6 0xeec1cc842f0a0e) (w 0x95c1bd80a30cc2 0x44c1e983dd0b5a 0xb40c880710b56 0x9dc31e80290b52)) (q (w 0x360c783c3001a 0x552014c71d082d 0x34113402d89a6 0x1c6064814c801b) (w 0x165c2d083730b1d 0x44e16181388147 0x48e210853f0949 0x4e2092c3ef0b49))) (q (q (w 0x1d6c3da412989aa 0x5362a1828e8293 0x55622a81bf08b5 0x18c20acc509051d) (w 0x2140d4418b8dde 0x37e15780de810b 0x1eba0c7c2a50129 0x42c3e54191801a)) (q (w 0x6fe266875c835b 0x4c20a6c2570299 0x6fc25a41318c7e 0x88c206875c83c7) (w 0xdfc08c839083d3 0x5660ac83c08233 0x7b624381530da5 0x7ca0f8c4190cd1))))))) (q (q (q (q (q (q (w 0x13c432041f3832a 0x7f2067c007019e 0x14e20fbc20d0176 0x54c3b34217841a) (w 0x7be15281ee8443 0x16d2091c37b0245 0x16fc2dd85b90812 0x3740b642278b6e)) (q (w 0x37625286230392 0x44a118c09d0fad 0x9ec3cc41138446 0x91e25185a6846b) (w 0xad420b42498b62 0x2ac319802107c6 0x173a010c1410496 0x161a01ec5d1007a))) (q (q (w 0x16142c5858906ca 0x7a42aa40ab8b1a 0x17640b641418ab2 0x14fc11385a703d2) (w 0x195400684a50c46 0xfbc300877d07d6 0xc1c05081fd08c2 0x50602381408497)) (q (w 0x5d40a083ef044d 0x12943db853f0942 0x54c1f6853b0156 0x624125814303ea) (w 0xc1c010865f02fa 0xeb4281800d08ae 0xfc405080c900e2 0x73c0cf81a1031a)))) (q (q (q (w 0x86118800303a6 0x1d72055c00d05ed 0x92e26a8141801a 0x3fa117c22f00e1) (w 0x59c086818503ee 0x108c161803c830b 0x13541868248807b 0x6842b085a70282)) (q (w 0x1fc20fbc0910142 0x8400181d3045e 0xb2c06485bd070a 0x7dc0d080a10b3e) (w 0x6140bd40218462 0x7d41b480eb0042 0x24406481f70a76 0x6640cf81a10142))) (q (q (w 0xb6a010c2310006 0x1c9c22c817b85d6 0x6661808242830b 0x58e03d81630bd9) (w 0x1fc0b185d50d21 0x169203dc00700f6 0xe0c004416387f2 0x27405081630eda)) (q (w 0x10242d4407b80f6 0x16b42d585a70b62 0x16ac09185b082c7 0x17c2091c00d0b5a) (w 0x11043e1419f8616 0xc2c05341d38432 0x75601081d483eb 0x3fa08ec11d03c2))))) (q (q (q (q (w 0x11dc06f41f7817a 0x63e23b818e81bf 0x15e2041c4750105 0x11cc1e8422f800e) (w 0x90e064857e8463 0x13620f6c00703d9 0x180437d4249801a 0xea408f83f9072e)) (q (w 0x66600b819884cf 0x742041c4470105 0x34435041d183be 0x9c623b83cc84d7) (w 0x43213ac3a90701 0x1e3213bc20b0412 0xf42ec427b837e 0x96201ec1490c9a))) (q (q (w 0x83405f427f83ba 0x1acc0b5810c817f 0x7bc2d7428b8f76 0x16942d585b30ac2) (w 0x1eec0b586b283df 0x83e21f820e8527 0xae61a187650689 0xa2207ac0f505ed)) (q (w 0x16ca144c0470302 0x342d785ab0e62 0xa3c26581bc857f 0x4f621b813c858f) (w 0x4c600684070261 0x432165c14706e9 0x47c0ea42d5827a 0x1e7c1a6815a823f)))) (q (q (q (w 0x1bc20adc1c905ee 0xb7e3dd8631027a 0x1162177c3590f8d 0x1e9c2b043018fc2) (w 0x1eec3248212860b 0xbda0cdc19b0526 0x51c30442138616 0x343b782c68637)) (q (w 0xb7e14982de858f 0x16a42d68257058d 0xcbe1cd87e4858f 0x3d219dc3470695) (w 0xbac29b40f5854e 0xf601e87b4867f 0x5b200ac01503a9 0x7942d7435989aa))) (q (q (w 0x1fc29741e58aa2 0x3ca1b2c1a10d22 0x118421543698c8e 0x137c34743758e4a) (w 0x4420b437f859e 0x130a008c16b02d2 0x72417b83490546 0x1d7430e83170626)) (q (w 0x88c18580e882d3 0xbde1e5846a82d7 0x1792189c0b90c5d 0xfec2c143178652) (w 0x1c413387948653 0x63c07683688693 0x41c13380db0c32 0xfb42d780710212)))))) (q (q (q (q (q (w 0x18d40f584e30b4a 0x343d783490006 0x15ca06dc3850b4e 0x1eb430841eb8166) (w 0x2cc09842678d9a 0xc340c743498b52 0x1e6c07680fd0ac2 0x99c3d885730692)) (q (w 0x36c2cd83ed0b5e 0x1ebc3db84e30942 0x1694194800d0b4e 0xb0421240db8b5a) (w 0x144423c84bd0326 0x100c1ed85130a1e 0x9c007815d025a 0x1e740bc83710476))) (q (q (w 0xa3c2fd87b70942 0x56413687b50c9a 0x6fc146400f86f6 0xdbc12885e4804f) (w 0x88c0f481390612 0x12c3ae84d5099a 0x1d74266836f078e 0x4e618b80e0825b)) (q (w 0x6f412b811904a1 0xdb431684b700e6 0x17ec09c82a30542 0x50414784dd0c3a) (w 0x1ce11182bd0586 0x25208cc7510b61 0xb0c2d3409588ea 0x17841f7800a8273)))) (q (q (q (w 0x5e621685b082bb 0x5e20c9c4190ed5 0x6fe15d8379083a 0x1aca11dc6170b61) (w 0x32c31742518016 0x9b6154828884cf 0x1eda144c3d30e81 0x343dc428d801a)) (q (w 0x69c02385928543 0xa8e16785b0834f 0x16c215ec4290b61 0x184c2d842c18856) (w 0xc2620c8384859f 0xb6a0d4c4190351 0x3405342db8832 0xc5e21b85b0814f))) (q (q (w 0x11321a4c43d0b61 0x342244369801a 0xb3616685b086db 0xb7216cc41905b1) (w 0xb4c2d842dd8832 0xdbe006840a85a7 0x16c2070c00d01c1 0x6942d841a18342)) (q (w 0x68e0d185b0834b 0x7221c1c00d099d 0x1acc2d841c9801a 0x7ee00681fa870b) (w 0x9620e0c4190381 0x340974259801a 0xe2e00684a4825f 0xa3a1c8c00d0f69))))) (q (q (q (q (w 0x14542d8428f801a 0xe6620c86e0872f 0x1b7a1d0c7090b61 0x1c5c2d843a38832) (w 0xea60068546874b 0x1c7a1d6c4190e51 0x6ec2d843bb8832 0xf0620c87528377)) (q (w 0xbe20d9c00d0365 0x3417d42f9801a 0xf0e31b85b085f7 0xbf2043c0870b61) (w 0x1e142d842fd801a 0xf2e3d185b0878f 0x16c21e6c74f0b61 0x9042d843d18e06))) (q (q (w 0xf6e22285b08483 0x16c2044c4190111 0x3419a4245848a 0xf7631885b0866b) (w 0xd9a1f1c6ad0b61 0x340804367801a 0xdc600683708203 0xd7a1b9c00d06e5)) (q (w 0x341bb435f801a 0xf9e20c86f486ef 0xab21cac00d0729 0xbc42d842ad801a) (w 0xf2600683c885e3 0x16c2135c41904d5 0x3401742c5858a 0xf6600683d8805f)))) (q (q (q (w 0x16c2121c4190485 0x2c2d840818102 0xfee006849c8017 0x16c2203c60d0b61) (w 0x1eac2d84035806a 0xb4616885b08813 0x3c209bc1370b61 0x1a042d840f1801a)) (q (w 0xb620c802c8817 0x28a206c41909d1 0x1ac42d840a3801a 0x104e31d85b08823) (w 0x16c220ec4af0b61 0x340f9418b8316 0x7a600681e883e7 0x5320acc00d02b1))) (q (q (w 0x10640f6414d801a 0x78e00681e283db 0x3720fac00d03e9 0x1ec2d840dd801a) (w 0x58e20c816280f7 0x89a0c2c4190309 0x106409142278832 0x107e20c86d48247)) (q (w 0x9ea0a4c00d0291 0x10640bd427b801a 0x108e21c85b082f7 0x16c215cc4190571) (w 0x340ad42938526 0x4c620c813082b7 0x16c205fc0bf0b61 0x83c2d842d585aa)))))))) (q (q (q (q (q (q (q (w 0xa2e14585b0841f 0x9fa213c00d0919 0x4f42d8427f801a 0xbbe17785b0827b) (w 0x16c2165c00d0595 0x3401e437586ea 0x340b4403d8832 0xb7e16f85b082d3)) (q (w 0x16c2042c4190109 0x66c2d843018602 0x3d600680f48337 0x16c21bfc37f0b61) (w 0x34109436586ca 0x36e20c80da8427 0x9a007c00d001d 0x340964027801a))) (q (q (w 0x360068072825b 0x16c2039c15d0b61 0x10ec2d8415d84a2 0x16ac04b85a884a3) (w 0x10663f48580812f 0x922214c09f0c69 0x187c0868133083a 0x63439e83c10126)) (q (w 0x82c050805703fe 0x10a4321815103fa 0x169415382fc8267 0xa3c1bd83bc8493) (w 0x42608481d0877b 0x48a0e8c3470391 0x10a62c88123832a 0x16ac2d687e50b21)))) (q (q (q (w 0x10b60ca84268857 0x10d6160842f04b1 0x722125c24b0d91 0xbf221bc0f30f2a) (w 0x61c21b4439853e 0xe3a21dc357068e 0xd2c27b829f0dc6 0x45c1a382230716)) (q (w 0x16ac1f283f10b06 0xfbc1f685b30b4a 0xf321c7c5a70876 0x1f420b846102c2) (w 0x91412080870232 0x18a4362838f0546 0xf94083810b0386 0x58614f834a810f))) (q (q (w 0x2061e680810681 0x188c2d385d70075 0x16cc2d3830b0716 0x1b1404082bb0546) (w 0x21c0e187d907de 0x1cd420b403b87da 0xd540b386c30756 0xec1498317078e)) (q (w 0x61c2a8403b87ca 0xbf414f82a7082e 0x11c1b940818756 0x11e0be81830b06) (w 0xd1c31480810249 0xadc382408787ca 0x60c07980868307 0xd5c1f286290756))))) (q (q (q (q (w 0xfac091859a810f 0x1f6438383ed085e 0x16b2043c03b010e 0x160c2cd8195066a) (w 0x82c10083f107d6 0xee01d808703e2 0x6542d1859d04b1 0x84433640878542)) (q (w 0x8641f281f10382 0xa7c19d87068247 0x3cc2d981870766 0x169c1f2810708de) (w 0xec0918087085e 0x48e10881f0810f 0x21c085820b0325 0xc2c1b4408787ca))) (q (q (w 0x10bc2d3838b0bde 0x64e2d983e508ce 0xd7433682b50765 0x130400f83b28383) (w 0x460b381070022 0xba41ba807d0581 0x440af834908ca 0x64c105821101e6)) (q (w 0x3b41f281c3010e 0x21e0498304803f 0xfbc00541678422 0x64e1f281f108d6) (w 0x7e01d801f02ce 0x13401f867502dd 0x28a01fc3e5030e 0x1284031806707ea)))) (q (q (q (w 0x7a4146834b0b4a 0xc2c1a383ed0b56 0x1a7c05c804101ca 0xfc2a880f30b66) (w 0x23400483f10b06 0x64c2d38673011e 0x70c076801f0076 0x443968160803f)) (q (w 0xec1f285b301e6 0x59c2d3821101da 0x4b40064011803e 0x16a42b985ab0f66) (w 0xa3c265815d0b4e 0x362d2839109b6 0xe541f583350479 0x12242cd800d032a))) (q (q (w 0xfbc1f88583051a 0xfb4100803b07ca 0x36008820b0422 0xc14076803f0ef5) (w 0x60a00fc00d01e6 0x1b1c199403f8756 0x169a01fc3e5007e 0xfac20b803d0746)) (q (w 0x10bc1d583c707da 0x10604985a6807b 0x16ac0a483990271 0x119c217803d008e) (w 0xd6c36386ef024a 0x1fbc2b085510b52 0xfc34f859b032a 0xf1c076803b003e)))))) (q (q (q (q (q (w 0xf600883e5001a 0x1bdc21783ed0851 0x70c2cd803d08da 0x7c34f83e5078e) (w 0x360768011001a 0x1b1c09283e50101 0x461998347001a 0x8a4039401f8246)) (q (w 0x7d418385a70016 0x138c17787d30392 0x7c23583470322 0xec006821107ca) (w 0x1062008c0110b66 0xf9a00fc2fd0426 0x4942d687a90286 0x166c2d6820b06f6))) (q (q (w 0x42c0e183eb0b52 0x16ac01d828f0a12 0x119c2178428807b 0x2cc1ca820107d6) (w 0xec1f281c30b52 0xf60088573007a 0xf201fc1eb0b51 0xc1c180403d87da)) (q (w 0xd1c18b86c50392 0xec01f40478526 0xb2c23d40638022 0x18e03183f10b06) (w 0x15441cb81870381 0x1cb4124820b08d6 0xfbc1f281070b36 0x44006803b0d8a)))) (q (q (q (w 0x169a031c063007a 0x82c0234067886e 0xf940e18063078e 0xb1a006c03d001a) (w 0x19a023c5a50d9a 0x61c1a383ef0016 0xbcc1ae827d0766 0xec336810708ce)) (q (w 0x8041e3801108d6 0x3601e83e5001a 0x1ba2008c2ab01c1 0x22201dc09b0f62) (w 0x145c06d836f07a6 0x169c13d81910b56 0x18d414380a10816 0xfcc2d6403d8552))) (q (q (w 0x5d41b7819d0772 0x5042508517099a 0x10043d6828d0322 0x1342a882a90b06) (w 0x17402d80130012 0xdcc2d54063808a 0x1eb401e859100c6 0x13401980310aa2)) (q (w 0x1742c180130012 0xce022840100b6 0xf60dd807d0231 0x52202ec0c90781) (w 0x1fc33540638586 0xf740e783c280cf 0xa72039c02f0702 0x14da027c04f0c0a))))) (q (q (q (q (w 0x50203ec2eb05d2 0xc1c06e40818252 0x2ce1fa85368147 0xd1c16f40db8436) (w 0x1d3415981f681c3 0xcfa072c0cb01d6 0x39416b87750436 0x24403f83f5052a)) (q (w 0x39632880590142 0x1aaa083c2df0ac9 0x1fc17382d70432 0xa740cc80728233) (w 0x46412f80cb0572 0x16404e83f9005e 0x3941fa807f0142 0x1dd2039c3ef0ca2))) (q (q (w 0x27c36740e5866e 0x1fc0c2841c8247 0x4960e581d70ca6 0x164409281170b55) (w 0xe04310838b0906 0x97c13083f900e6 0x1c6c16c41238246 0x169c05182df024b)) (q (w 0x28c2b280dc8147 0xfe403f80e50b4e 0x1d8c134833d07de 0xb5a039c0730246) (w 0x1ca051c21b04b6 0x1fc09180a307ea 0x1fc130800880e7 0x7a072c073011e)))) (q (q (q (w 0x174a091c36b0316 0xc2c09180c108b2 0x50426a84dd02da 0x3e405485a7049e) (w 0xb7417382bb01d6 0xdc02c82d705d6 0x1cc04980a304d2 0x22072c0e500fe)) (q (w 0x1fc04780e504be 0x10e414e407380e6 0x3961a380730606 0x169c04086d705f9) (w 0xd0c1a382bb01ca 0x19bc072c06700e6 0x5b418381068247 0x49415d814109aa))) (q (q (w 0x13540b683070aca 0x27c04785a70282 0xaec1f783f90246 0x396072833900fe) (w 0x87c18180810b4d 0x48e07c8312820f 0xb5c10c83f90465 0x5c181807f01ca)) (q (w 0x178c3d8872c824b 0xbf40c88517057e 0x24c35b4129853e 0xd1c16f81290ada) (w 0xa7c17382fd0156 0xfe402c83ef053a 0x394039812507fa 0xb5c17580da80e7))))))) (q (q (q (q (q (q (w 0x27c06dc3ef0eea 0x39403f80730d9e 0x5ec1f780b280e7 0x1cc16d82e90436) (w 0x3aa039c07f01ca 0x3b43aa40b3867a 0x28a02cc05900e6 0x3ac01b82690c86)) (q (w 0x1cc076807f0536 0x86416b403787ea 0x1fc18180170466 0x5c033829c802f) (w 0xa7200bc3f9006e 0xde15d8067020e 0x5c01b829b0165 0x2200bc07301da))) (q (q (w 0x181201bc07f00b2 0x159425382b30d56 0xaec2d3816d060e 0x135401b808f013e) (w 0xfbc1fc869d0282 0x1cc07680170532 0x34c03e804e806f 0x27c25382b10c6a)) (q (w 0xfbc1fa807f0126 0xa640758297052a 0xdc03980ed002e 0x16405c864280b3) (w 0xa64075803701b6 0x1fc03980ed002e 0xa340d38746802f 0x80c3de403786e2)))) (q (q (q (w 0x2c4057833508f2 0x44408a842d032a 0x19e18380e080b3 0x8b200ac1df0029) (w 0xd4c3604073802e 0xb7c37586ec80fb 0x47408640a3862e 0x19e40ac4015802a)) (q (w 0x1ec400440b1876a 0x1a0c16540b3813a 0xc9c2b9803f05f2 0x6f41c4864e807f) (w 0xf4c01f80b30d9a 0x5640a684cd0942 0x16ac1438141051a 0x2c41da8381058a))) (q (q (w 0x28a05cc257028e 0x26405940a38016 0x78c3c387a08167 0x169a069c03b0b4e) (w 0x16bc20281e30076 0xfec14386cd01a6 0x5341e9838b09ee 0x164408b837102fa)) (q (w 0xfc0a385ab0172 0x51c12b814d07a6 0x2e609885a6807f 0x34e17882750795) (w 0x126025804908f1 0x12e0d781b500c5 0x1042031c20b03f9 0x10bc15e40db8232))))) (q (q (q (q (w 0x94416a40e1831a 0x41e2ae85c481cb 0x7e204ac30b0129 0x8ea088c10d0e26) (w 0x143a5411985a6 0x4960998582823b 0xd1201ac2430069 0x32e12f80cb002e)) (q (w 0xa840a0841b06b1 0x16b2094c1dd04fe 0x3c1de412d8cee 0x6ac0f0811e801f) (w 0x1ce1838072823f 0x125a043c03b010d 0xb7a043c0870126 0x12423f4133863e))) (q (q (w 0x4e61ef83848093 0x8c22d813b02a9 0x4ee18a82728047 0x14ac21981b10541) (w 0x4ac093414d897e 0x4ae0a58582824f 0x18a2083c223020d 0x52e16f8413074e)) (q (w 0x1f340e6818d037d 0xfdc2c1415d822e 0x59e166842282c3 0x188c12583c50b6d) (w 0xc2c156416f8716 0x177415281e282f7 0x17042e985df0bb6 0x1bbc1ef83d08307)))) (q (q (q (w 0x1cc2d341858646 0x61e1bc82bc80e7 0xcc428b83110275 0x4ca09dc19104e2) (w 0x1bb416f41338016 0x19c17e418b8272 0xc74090406784e2 0xa61d580288243)) (q (w 0xa8c18b83a102e5 0xc5c1d0814482e7 0x9e423241938546 0x109421782bb0a6e) (w 0x7d403941998842 0x1ce0a0861d0392 0xcb40a48289077d 0xe4428283470656))) (q (q (w 0xc6c03283fa8293 0xc2c1384065828e 0x2bc024864e833b 0x10b402c8203040a) (w 0xa342508195066a 0x88c0ae80808093 0xe2c27b828d0952 0x1a641a3837680b3)) (q (w 0x2be151837f0126 0x10420a2c2bb0289 0xa320aec3c30f8a 0xc3c09441a78f82) (w 0x46e08d85828253 0x55a030c17100c1 0x5442c1415782e2 0x15e02b858282a3)))))) (q (q (q (q (q (w 0xffa029c0530b05 0x187c2c141ab82e2 0x6c61e08582835f 0x160a0dac17109dd) (w 0x5c41ed41bb8bfe 0x6fe0b882d0837b 0x8ba016c1710059 0x17c2c141c182e2)) (q (w 0x33e0b880ce80bf 0x160a05fc0bf0b05 0x48c2c141cb864a 0x17602e85828247) (w 0x48202dc05b0b05 0x99c2c1412182e2 0x73e04385a682e3 0x35e21380d70669))) (q (q (w 0x21c07684e101d5 0x77e08b81cc83af 0x4ec26a816b039d 0x16bc24f85a50282) (w 0x16cc1fa83b50b56 0xb840b6413b87d6 0x3840e341e38866 0x14c4225875f01c3)) (q (w 0xde414684a90322 0x13dc1cd8117071a 0x102407241c78716 0x62c0c9800a81cb) (w 0x1bbc1ad81388017 0x1c6c10e40e581ca 0x77a0c5c3bb0dda 0x12a42cd85ab032a)))) (q (q (q (w 0x1642d24193851a 0x64c00585a70b56 0x16609d816107ea 0x16cc2d4830b0495) (w 0x1661f980588277 0x1584091c1230ef5 0x9c41b383190ae6 0x16bc24f85a50b52)) (q (w 0x6742d241df8b66 0x7920cec5b30b5e 0x127a01dc03b0d6a 0x16a4396836700e6) (w 0x4540e640738ae6 0x79607e8762822b 0xa3412c84a901c1 0x2b415d834481c3))) (q (q (w 0x14fc0ca81f3084a 0x86403e41eb8716 0xbf41a3819880fb 0xe2c29f849f0cf2) (w 0x166c3108059032a 0x10bc18381448333 0x10a40b1818f084a 0x77c2d785a50cf2)) (q (w 0xe2c29f819109c6 0x1640e186210332 0xc120a2c59b032a 0x1e0402d869d0ef2) (w 0x58a0b8c0ed02e2 0x654043838b0a7e 0x5142cd862102e2 0x100c365414580b2))))) (q (q (q (q (w 0x16b433c842b0636 0x166c0e185ab0b5e 0xe2c27b828d0942 0x51402c83910a0a) (w 0xedc0f585a8828b 0x179c013824f0772 0x145c11f823909ca 0x16bc0a084cd0322)) (q (w 0x58e1948144804f 0x14c02d808d092d 0xd441ea854480a7 0x9c171814901b2) (w 0x169424f818f0f12 0x644271814507f2 0x51c2d783910a0a 0x16b419a8201085a))) (q (q (w 0x58c2cd819500b2 0x74c16c87e2804f 0xbb404582d881b3 0x22e1ab87e301c6) (w 0x11e421882370c59 0x1d64397834b0022 0x16a405b8149016a 0xc2c0fd85610116)) (q (w 0x50426a819109c6 0x2b40ca838b0a7e 0x13fc08082068023 0x12e23e804b0966) (w 0x1f8c06c807901c5 0x16cc02585a906ae 0x442b98201015a 0x35c08a82010ae6)))) (q (q (q (w 0x6540a3842d066a 0xe1c2cd85af0b5a 0x12a40c88517028a 0x3b402c8163051a) (w 0x4601381cf010e 0x9e1e187c902b9 0x12e00880590386 0x1ecc2b94079835e)) (q (w 0x15842d482bb0246 0x169c18c803d080e 0x16ac2d9817b055a 0xe04008859b0386) (w 0x16bc02c814109ba 0x5ec0208652807b 0x70c2d585b3038e 0x16bc01e859b0022))) (q (q (w 0x18840b585a4807b 0x13540e785ab0b66 0x78a020c03d0282 0x7640bf84810a5a) (w 0x71c0cf831b0616 0x64429885ab0b66 0x50426a828d0942 0x166c02081cf0022)) (q (w 0x16bc02c803d0b5a 0x190a020c329007b 0xec03980af0196 0x50430e803d0022) (w 0x67201dc5b300b2 0xec039c5a707f2 0xdf41eb403b807a 0x123c24884b7020a)))))))))) (w 0x3660c087ec815f 0x13e41df825306a1 0xe3828e 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(5,9187537021078056058994),(6,16174653495),(7,34760565381062160053256230),(8,131953878523959),(10,1121499123834781831),(11,1728719),(14,62870636635070971071570062),(15,9150566931046450462752),(16,136901748514995),(17,9187451426292628529286),(19,75264487762132616812609650),(20,75264524597068472994308272),(22,70730241085224981237751855),(23,1117024664419754118),(25,102814136262769),(26,8080520683831348519046),(27,69520835506133846121111594),(29,1117024661465915424),(30,1117024664419778615),(31,8485984209099603533871),(32,1117024661465915438),(35,70730646931632093450600495),(36,284758550716163460821070184477),(37,1121528263778713655),(39,7822351843439678726283),(41,9596944417),(43,9597706286),(44,15772106807),(45,9799065646),(46,842273195205484590),(47,113810192154670),(48,7600707155339020124207),(49,102815948423322),(50,747748126294438480562763456529),(51,9186992021192653266976),(56,102816619495563),(57,1117024664487116832),(58,1974318),(60,1121528261093285934),(61,102816619053134),(62,9187559541275484659916),(64,5839142982),(65,126456119214201),(66,950359589014364275),(67,1761313),(68,1062978718233084019),(69,542282421675042377043832676467),(74,1585333595127021600),(75,109416273159295822887477290),(81,9187564036078750515314),(83,193520221224992),(85,5906235424),(87,60153428707927383641183237559411925032),(88,1035891143395065898),(89,12282208401),(92,8634058128876406464538),(94,14698496157),(95,842259450974584878),(96,1558296054712647754),(97,120409073991837),(99,1974374),(101,14698537099),(103,8634062628076712517679),(105,75264266311108648865300594),(107,3947868971642803986461),(108,91278068826993755846729745),(109,75264487744118220450873458),(110,986372986695770144),(111,1585329197415661585),(112,68308773433751125872795686),(113,60149757574451916661089303077694332956),(114,1121525510368862322),(116,188022394642502),(119,1585333594590093344),(120,517964540790104090),(121,10470162465),(122,48383813427217),(131,69521130518900802700566599),(132,1121528264047124661),(136,842273747176341672),(137,12618090917005437362255),(138,1396146124410445831),(140,1121516715685077106),(141,100616656707630),(142,12013691018),(143,136904701305001),(144,75264192600716640523984943),(146,14429937710),(147,1360118426701742121),(148,544998782669348889),(149,102815948431406),(150,128655343083563),(151,931039717331005828323848421448),(152,8634058124472252817434),(153,9187460451637449138290),(154,1080992019110232231),(155,9187559539073642471538),(156,1121525514597146738),(157,136354072518743),(158,136903694557298),(160,428),(164,465500215336639020521167863835),(165,1121523315506872434),(166,35365286459720864111198263),(168,102815813951534),(170,9187523502580377649304),(171,1053936882281431087),(172,58830449360938),(173,8043708243432174190624),(174,9187496464489939107954),(175,132505379938449),(176,1925166),(178,16375980203),(179,1121520566727778418),(180,1837518681048088601),(182,188022394642514),(183,8486484171882576412759),(185,9187564036628506329202),(187,1761334),(188,124258908258418),(193,614090803668837668371406192727),(194,9187537015030875889778),(195,134152364900451),(197,616566683599780431486799937651),(200,413),(201,1035930176594567215),(205,9187496483181703692402),(206,1117024662808354848),(208,102816619585650),(209,100617327632498),(210,102816350888050),(211,56628607377455),(212,819754100241612915),(213,1080992568866095151),(214,1121528264315601077),(215,1859630),(216,6899902023371278147630),(217,930967483754975380807849967688),(218,8633918497493259206703),(221,846779545893888046),(222,9003065053097269018671),(223,70729060223369592003510319),(224,8633918500242038349871),(228,6174736416),(229,842267148361449518),(231,704545),(232,14831779872),(234,1121499123901980838),(235,819739804778512417),(237,11437526291494759424041),(242,963870386621128843),(244,56630755123279),(246,8670811987839701573747),(247,74962256289203563610439712),(250,1585333595462623264),(263,120958427046002),(265,66526292607008),(266,220457719136328),(267,12550815901),(272,129205234262155),(275,7505070978810781986970028349177906),(277,129207381745837),(280,544997684231667760),(282,111611974221965),(285,136903291977842),(291,1540350933690376280),(293,63228026224727),(296,1121515066619011186),(300,66528238829624),(302,990912328303599755),(306,995415378242396298),(309,8080637777418975797363),(310,34155954825249060334985233),(312,62128313196576),(315,12685107368),(325,1121517265575280754),(326,432),(327,424),(328,12322888959833657434129),(329,136903963025522),(348,8080637785666051260531),(352,134154512908402),(355,8634112174271494742030),(359,842271545871089778),(361,120410684416114),(362,1121515066552057970),(367,136903963377778),(379,990905181343809707),(381,517972787932479526),(382,6174670880),(386,10470228001),(388,15705333875),(395,16712114290),(397,91277847448039477437923375),(404,1892398),(407,886401642377635721902182293551),(410,481918149437308975),(421,66526628208720),(431,34760565381070958293868591),(432,136901614297260),(433,12765628834750780792858),(434,8338910223695779127410),(438,1693419988130267224),(440,26391433527334),(449,396364601333694496),(450,136905037152370),(453,420),(456,416),(466,9187564036628237844594),(468,4243215057748501389391),(470,1117025213504659571),(481,136904365719666),(483,136905036890226),(484,66527433523256),(485,136904768422002),(492,136354878382214),(494,136903694680178),(497,1121520564311597170),(500,8634062628074497925258),(509,463901001343385614),(518,579422134970316159343226077299),(520,136904365981810),(521,136904768684146),(527,6899902032168378056819),(534,4243233054552609906714),(538,7748434218219788238904),(568,10268786822),(579,129205167079563),(581,12282200097),(585,216059672625224),(586,12281651287),(587,10201727009),(591,16107814993),(592,3547439),(596,3547447),(600,13208332681418425950255),(609,224306009833544),(613,3481935),(618,3514711),(622,3514715),(635,3449191),(641,1121528812863414441),(642,3416427),(644,3481963),(670,62128581705807),(671,3449203),(681,131955220938833),(690,136353804386393),(695,136349643120727),(714,136351656386614),(740,129207382007947),(747,126458200178759),(757,1117019161626460249),(775,3481903),(782,3514721),(784,1695790),(788,14832853192),(789,113812004143243),(794,12550627462),(796,2892111),(800,8634062630277010899082),(801,1761418),(808,1499274),(809,136351656902713),(811,1396172513092231215),(818,120409074057386),(824,120960977551494),(828,128658296430691),(847,12550668445),(858,14429397081),(861,120960977551547),(863,14698111110),(864,9187559541275551695048),(866,1974499),(867,14832697501),(869,13355929156955920621615),(870,113259361722383),(887,136903761952921),(893,1121523865061089449),(908,1499222),(918,14631010397),(919,12618090910408166268998),(926,102816485294234),(927,981904030141407378),(932,842273747042099354),(933,12013617286),(939,1098998170074448028),(940,111829918476942290041921591),(943,11437499272096421175334),(944,15705333967),(954,995415378779332754),(960,128657558978707),(964,1585329197416046624),(968,963883580156223566),(978,12282118282),(982,131951059410991),(999,9187577548526832779416),(1002,132503232192657),(1003,842273747645841542),(1004,132505916629165),(1007,1121530463137374361),(1019,6899906528621179781254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb9407183d50299 0x14141e48259073a 0x2bc07b40e38722 0x38c09381dd03b2) (w 0xfe42d2853d01b2 0x141414684a101aa 0xe1c2d681470722 0xdb2057c1cf0616)) (q (w 0x10bc1b886cb0806 0x5e416081c506f2 0x14140c88531086a 0x3560c681470722) (w 0x35c06a82bb02d9 0x73c18580af0ae6 0x16cc2d6814109aa 0x4401e859b0082))) (q (q (w 0xee2d780590076 0xf62d2849f00cd 0x12a020c0790075 0x19e02c803b0ec2) (w 0x95c183814b0b51 0x19c2d785a50a7a 0x1b2c1e98385068e 0x51c1c881590a0a)) (q (w 0xde41c080410b5a 0x4402c803b0096 0xee03a80118b36 0x16a2020c3ef0021) (w 0x169c04581f50292 0x15cc07c8093015a 0x51c02085a50092 0x12a40ed81410c3a)))) (q (q (q (w 0x80421685b3051a 0xec2cd8195066a 0x130a020c0590b5a 0xd2c000823704aa) (w 0x2dc39780c10862 0xb0c3ac8149016a 0x4542b9808b0b52 0x21c0e780d70616)) (q (w 0x51c2d9804101da 0x12a40a084dd09aa 0x2b41c5853f051a 0x65419a8201085a) (w 0x1642d6803b0b36 0x1d7c08b80c68083 0x166c0e180410ca6 0x4401d828d0952))) (q (q (w 0x1544022801c8083 0xc6c03283fb02fa 0x434063829f028e 0x84c0fa8347041e) (w 0x3407c80930b4e 0x50430e85b30b36 0x16b401d828d0942 0x7602080590022)) (q (w 0x1ac00c82350ce1 0x154402280fd00da 0xc6c03283fb02fa 0x10ca00cc29f028e) (w 0x13f41cf812f0206 0x85424981b30a52 0x16ac1fc85a501de 0xd1c396834f0032))))) (q (q (q (q (w 0xc2c10981f504de 0x742b980930b4e 0x16cc2cd800d0802 0x64429881410c3a) (w 0x16b401d828d0942 0x3602080590022 0x16ac1f781e90b49 0x340e7830b07da)) (q (w 0x382006c0110b66 0xfb41c085ab022e 0x194c2b083190033 0x16cc0e18041001a) (w 0x3602c80110076 0xcd4365818d030d 0x11a4232820107a6 0x1060b980a2803b))) (q (q (w 0xf2a01dc1930075 0x6e40db83c7081e 0xe0401d83c302ba 0x3400880590386) (w 0x16b40e8801c801b 0x3200ec3910a0a 0x1f2006c01107da 0x342c840118436)) (q (w 0xec04e802e8077 0x122a024c3f907de 0x68c08c404b8166 0x1cfc3ba82de80b3) (w 0x32c02c800880cb 0x91a02cc0db013a 0x242b080cb061a 0x2842d380990122)))) (q (q (q (w 0xec0a084d5013a 0x19c013804880cf 0x162013c3f50702 0xe0401380490142) (w 0xfbc1fc806707ea 0x1261d38120804f 0x9c202cc00d02ed 0xec01385a5092a)) (q (w 0x1662d780590b4e 0x19e06987cf0515 0x3c2035c091092d 0x1aa036c5a90e5a) (w 0x342c8804b8096 0xfb402cc059001b 0x1e603a805880d7 0x20a03ec3eb00b1))) (q (q (w 0xfb401d85b3013a 0x44c2b4408b80b2 0xae2051c5630ace 0x1afc057c34500fe) (w 0x25c12780a1013a 0x142409685ad0162 0x1e403e8027051e 0x169a035c06b0076)) (q (w 0x2cc2a880a10522 0xfb42d580270b4a 0xa203ec03b00b2 0x7431487d5060e) (w 0xf8c2cd83170336 0xa442a8815f00fa 0x3403c80a10b4e 0x9c14784cb0b4a)))))) (q (q (q (q (q (w 0x59c1f685ab07d6 0x22c035803b0d8a 0xfb401f400d80b2 0x16b403c800d0b52) (w 0xfac013859b0b4a 0x194208400d80b2 0x6c40428640803b 0x9e006873d03fe)) (q (w 0x32014c2090019 0x54c006403b829e 0x166167800c807f 0x32035c0d10019) (w 0x3240064079819a 0x21605d800c80fb 0x32045c0c50019 0x83400640b183fa))) (q (q (w 0x2de0ff800c816b 0x3205dc1a10019 0x54400640c18256 0x31e0d2800c818b) (w 0x32064c20b0019 0x8ac00640cd8c6a 0x34e0da800c81a3 0x32061c0c30019)) (q (w 0x6f400640d58376 0x366135800c81af 0x32070c25d0019 0x6fc00640e38fee) (w 0x3de243800c81df 0x3207cc6bb0019 0x1c400641018382 0x33e067800c80e3)))) (q (q (q (w 0x32081c1ed0019 0x1ec00641058442 0x44e13b800c80f7 0x3208ac1d50019) (w 0x107c00640218042 0x48610b800c8233 0x32091c7d90019 0x1a7c006412786ca)) (q (w 0x4b6332800c8257 0x3201ac0350019 0x72c00640bf817e 0x496092800c825f) (w 0x3202ec05d0019 0xcc00641458c56 0x51e3eb800c8067 0x3200ac0150019))) (q (q (w 0x18c00641498e92 0x36088800c80c7 0x2d405e835705ed 0x446064800c817b) (w 0x46e0f0811b0229 0x4ba000c1970001 0x352060c0c1002a 0x103206ac10d0192)) (q (w 0x1e4310864100fe 0x1fe092816100ba 0x6720a6c34d01e1 0x188409285a700ea) (w 0x16a418583a8829f 0x1d40c185ab0b4a 0x4940b086210b4e 0x1e0402d407f80fe))))) (q (q (q (q (w 0x53c076805f01d6 0x3a202dc07902c2 0x23c2b2805f8bae 0x4940a084d50b4e) (w 0xa9403a85ae81d3 0x3a405f801f0b4a 0x16c03f81250b4e 0xd341b1405b8c42)) (q (w 0x2fe046812e80ff 0x3ac074c08f0199 0x3b40958053060a 0xba02dc05b00a7) (w 0xbe02d809d00ea 0x170c2da807f0aed 0x5342ba405b8b8e 0xfa4097407f8b6e))) (q (q (w 0x58403c802700ba 0x2a41ee40278c42 0x1e0406e80a5060e 0x1e409285a701d6) (w 0xb4c097812c814b 0x29402b864100b2 0x58403c802f004e 0x41c3c840278c42)) (q (w 0x15e2d3808101ba 0x15a02cc0bd0185 0xc04786410576 0x4943108161004e) (w 0xc340b7402780f2 0x28c05f80b680af 0x50426a805d0e96 0x169c013862100ae)))) (q (q (q (w 0xb1c2d2405d824a 0x17403a80da8103 0x5841c08125005e 0x15c051405d804e) (w 0x14047801d0147 0xe040a0805d09aa 0x169c017862102c2 0x28a02ec027024a)) (q (w 0x50406684d5011e 0x169c013805d0c42 0x23c2b340a3824a 0xe04051801c814b) (w 0x9c092802f02c2 0x9e029805d0116 0x4b2029c0c50ca1 0x2c2029c0530042))) (q (q (w 0x42406a80c10222 0xbc013811b00ea 0x58431080b880bb 0x49a03ac0ad024a) (w 0x49402e8075035e 0x9e017802700a6 0xec2017c0970b59 0xca40134053827e)) (q (w 0x164419785ac804f 0x5d202ec5ab0b66 0xbea03ac28f0c1e 0xfc044400f801e) (w 0x994044409784c6 0x5401d80d107c2 0x25c23180b08113 0xfe01f85c900d6))))))) (q (q (q (q (q (q (w 0x4d201dc03b00c5 0x78437d8115075e 0xa601481ac80c7 0x9c065814701a5) (w 0x3ac009806080d7 0x2401c80f880c3 0x33c04f86290232 0x2204bc02700f2)) (q (w 0x334051c0eb009a 0x2c63a580d28153 0x1cb43c440b9804e 0x50430e80bd8b4a) (w 0x12404b80bf8b5e 0x169c1f980270612 0x47c0388650812f 0x3ec0954097812e))) (q (q (w 0x30e08186428183 0x30c062c09f0199 0x25c01385a70356 0x87204bc7190182) (w 0x44314800901c2 0x12405f8027019e 0x169c1f980270612 0x140d480d28023)) (q (w 0x9c00880c18006 0x11aa008c3f30052 0x1dc07386c1050a 0x48405a86c70352) (w 0x169c02480c50022 0xfcc0148309004e 0x26c08c40118e32 0x169c01b8143018a)))) (q (q (q (w 0x25c00887190f5a 0x7940044011804e 0x1c05840498146 0x9c06080270092) (w 0x2b403c813080ef 0x1de17a8077012f 0x4640a186cd00e9 0x47406940758f5a)) (q (w 0x1d60138075000e 0x34a051c077012e 0x1c41f980270042 0xa40518097023e) (w 0xe0a04bc01107e6 0x175c2b0849f061a 0x2404680a385ea 0x30608180970022))) (q (q (w 0x304068c08f0145 0x16ba060c0970022 0xa403b40bd817a 0x34406640778022) (w 0x25c00880770182 0x48404680fe80ef 0x9c030874b0012 0x4640a1803680c3)) (q (w 0x9c0818061000a 0x1dc3d6809700ea 0x1cb417e4037804e 0x154c01b8079010a) (w 0xf3c05b403780ee 0xfe01f80af028e 0x18601381ab017e 0x1f403c80890199))))) (q (q (q (q (w 0x186071806080eb 0x18408280b50179 0x6ac01f81410c3a 0xec00a403f804e) (w 0xdc0d58075007e 0x9c00882f5012e 0x1340f280ea8023 0x6a40858156806f)) (q (w 0x16ba01dc0d30232 0xfe400840338066 0x164433c84b0807f 0x3fc027821f0b56) (w 0x9c0c580930436 0x13dc00880cb028a 0x37a01fc03f0716 0x1242a885af0e5a))) (q (q (w 0x6a430e8121007e 0xa406580390282 0x441fa80090232 0x9c1fa80b0807f) (w 0xfe01f8011000e 0xfd406980290351 0x9c01f8003000a 0x2b4036403f8022)) (q (w 0x33404f85a7010a 0xfe01f804d80f2 0x13540318307048d 0x1ac004814100e2) (w 0x9c1fa83f90202 0x4401f80a1013a 0x13e1fa806a8023 0xfc04e80cd0021)))) (q (q (q (w 0xc1401b84708023 0x4c043812b01e6 0x4401fc0ed01d6 0x214074830480c3) (w 0x18c025806080c7 0x1ad413840118022 0x442d285af0b66 0x12c0ce85a68097)) (q (w 0xfe402e404b8022 0x9c1c584f70186 0x1762d7804b0022 0x24094808d0ac1) (w 0x169c2c8804b0196 0x12e00885b300ba 0xc2c025824b0b51 0x442d9805d0b4e))) (q (q (w 0x135406e82468097 0x23c2d3856f0282 0x134008804b013e 0x674027813a8097) (w 0x12c00880a10b4e 0x1e92008c04b013a 0x12c008807d0116 0x44031803e8023)) (q (w 0x3ac04c8032807f 0x44031803f01da 0x62420a81548023 0x16407f815f00d2) (w 0xbfc16480930046 0xc415c834501d6 0x46400480390056 0x40b440238022)))))) (q (q (q (q (q (w 0x12c42b081cd044a 0x13dc2d58679022e 0x16a4146838b0952 0x9408185910b4a) (w 0x9c00483ed0126 0x11a000c0230022 0x24081803707da 0x4401380230002)) (q (w 0x9c1f580ce8003 0x15aa011c0010022 0x962af856906be 0xe2c29f822700ae) (w 0x634069402b8b4e 0x8c1f583ed0056 0x4003808d0136 0x17aa000c011004e))) (q (q (w 0x12a40e485950cae 0x24c32983ed051a 0xe415c80f9068e 0x4401381190012) (w 0xae08180088047 0xba018c3ed0021 0x141401581190286 0xc400080230722)) (q (w 0x8e1f580108003 0x600080070172 0xc01380230075 0x172a000c001000a) (w 0x842b2808301ba 0x284016812d0122 0x33c00480350192 0x4404e83ed004e)))) (q (q (q (w 0x1712001c0230002 0x5bc0a185c7001e 0xc1c08a810f0292 0xfb4038850303c2) (w 0x40400480a107b2 0xc04e83ed004e 0xfbc00880010046 0xfbc00840018022)) (q (w 0x15c04780248007 0xc406285a700fe 0x2b401380cd0046 0x1e0008079010a) (w 0xc3405240098142 0x1374053805b01e2 0x1a2007c1410c3a 0x56c028801b0312))) (q (q (w 0x16c00f829f06d6 0xeb4021814109ba 0x48c00a8157001a 0x24066800f068e) (w 0x4401380070046 0x1e4042807d015a 0x1032000c0030002 0x202001c0cf01b2)) (q (w 0x11401180030062 0x21c076802701d6 0xe00080630002 0x4c02a8471092d) (w 0x18c076814501d6 0x16ba000c0010006 0x16942d5855104da 0xc5c03340038b22))))) (q (q (q (q (w 0x16bc043803c800f 0x2600080410002 0x21c1f583f303dd 0x169413885ae801b) (w 0x15842d98319010e 0x16cc18c800d0032 0x9c00080090ca6 0x28a004c5910ac2)) (q (w 0xfac00485a707e6 0x3b40958304801b 0xc34055400d801a 0x14077400f8ac2) (w 0x125c042803703ae 0x160008027060a 0x461f681e90b55 0x34002800f093e))) (q (q (w 0x242d3830d0b4a 0x2605080058ac2 0x405d80f70ca1 0x594096400d800a) (w 0x8ec06b836100ca 0x9c18b8029000e 0x1400680010176 0x169c18680110012)) (q (w 0x1e2b085a50012 0xc140ce83ed00bd 0x3d426a85510166 0xc6405085a70282) (w 0x15842d280070b66 0x1e1fa8005800a 0x1042004c3f90009 0x1c1c08001002e)))) (q (q (q (w 0x69a003c0050012 0xa1c03d85910ca6 0x16ac0038001000a 0xf1a002c0270012) (w 0x4f416a811307c2 0x1e002800104a2 0x260028001030a 0x392006c24d00a5)) (q (w 0xa2a007c0050002 0xc5c37787df06aa 0x1400080290296 0xc8c1d584128023) (w 0x140008411074a 0x7400b81328027 0x41e18411018e 0x24c0024015800a))) (q (q (w 0xa043778412802f 0x32400e83c70726 0xfe408681330526 0xc5c01487df01ae) (w 0x400280270022 0x32c04780ee8023 0x23c06680488033 0x4200fc08d0037)) (q (w 0x5c039401187e6 0x1e400c40118022 0x660028001004e 0x3ca008c3ed0021) (w 0x234043812b0036 0x46002801101da 0x3400180fd00dd 0x44c0f381370796)))))))) (q (q (q (w 0x4e413e82830eae 0x2c37783210b4e 0xfd40078009000e 0xc5c0088005004e) (w 0x6400a40038002 0x9c00183810356 0x5c00f40038022 0x2340544007800a)) (q (w 0x2600280fd011e 0x16bc2a882af0461 0x243d685ab0b66 0xe00880270006) (w 0x2600080130039 0x22005c3eb0005 0x9c020831701ae 0x2c1c080030002))) (q (q (w 0x18e404a40018022 0x16942d982a70522 0x5c2d385ab0aa2 0x440008027000e) (w 0x4aa000c00307de 0x1c00080f301da 0x50122 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h75 h79 h95 h96 h97 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1500,Z2859,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R u98 Z1948 98),Z3328,(R u65 Z449 65)⟩,⟨(R u18 Z890 18),(R u75 Z2205 75),Z3800,(R u18 Z890 18)⟩,⟨Z1192,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3959,Z1192⟩⟩,⟨⟨(R Z189 u66 66),Z1752,(R (R Z2934 u59 59) u61 61),(R Z189 u66 66)⟩,⟨(R u79 (R u75 Z557 75) 79),(R u48 Z2013 48),Z3543,(R u79 (R u75 Z557 75) 79)⟩,⟨(R Z964 u81 81),Z2265,Z3837,(R Z964 u81 81)⟩,⟨Z1274,(R Z2671 u50 50),Z4059,Z1274⟩⟩,⟨⟨Z281,(R u98 Z1826 98),(R u126 Z3003 126),Z281⟩,⟨Z652,Z2074,Z3639,Z652⟩,⟨Z1021,(R (R Z2325 u111 111) u125 125),Z3882,Z1021⟩,⟨(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),Z4112,(R u82 Z1332 82)⟩⟩,⟨⟨Z349,Z1894,(R u126 Z3222 126),Z349⟩,⟨Z718,(R u34 Z2125 34),Z3756,Z718⟩,⟨(R u82 Z1103 82),(R u63 (R u48 Z2388 48) 63),(R (R Z3925 u32 32) u96 96),(R u82 Z1103 82)⟩,⟨Z1429,(R u126 Z2788 126),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u126 Z1533 126),(R Z2881 u55 55),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z471,Z1962,Z3339,Z471⟩,⟨(R u82 Z907 82),(R u48 Z2228 48),Z3806,(R u82 Z907 82)⟩,⟨Z1227,Z2610,Z4028,Z1227⟩⟩,⟨⟨(R u1 Z212 1),Z1777,(R (R Z2960 u123 123) u125 125),(R u1 Z212 1)⟩,⟨(R u75 Z597 75),Z2021,Z3579,(R u75 Z597 75)⟩,⟨(R u18 Z974 18),Z2281,Z3847,(R u18 Z974 18)⟩,⟨(R Z1285 u81 81),Z2682,(R (R Z4069 u32 32) u96 96),(R Z1285 u81 81)⟩⟩,⟨⟨Z316,(R u98 Z1839 98),(R Z3092 u59 59),Z316⟩,⟨(R u79 Z658 79),Z2091,Z3683,(R u79 Z658 79)⟩,⟨Z1039,(R u48 Z2330 48),Z3886,Z1039⟩,⟨(R (R (R Z1364 u11 11) u31 31) u59 59),Z2733,Z4120,(R (R (R Z1364 u11 11) u31 31) u59 59)⟩⟩,⟨⟨Z402,(R Z1903 u97 97),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z402⟩,⟨(R u79 Z752 79),(R u98 Z2148 98),Z3762,(R u79 Z752 79)⟩,⟨(R u82 Z1119 82),(R u63 Z2399 63),Z3934,(R u82 Z1119 82)⟩,⟨(R Z1441 u96 96),(R Z2802 u114 114),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 Z1546 126),(R u119 Z2888 119),(R u65 Z115 65)⟩,⟨(R u79 (R u75 Z544 75) 79),(R Z1983 u55 55),Z3471,(R u79 (R u75 Z544 75) 79)⟩,⟨Z922,(R u48 Z2235 48),Z3813,Z922⟩,⟨Z1242,(R (R Z2620 u55 55) u59 59),(R (R Z4035 u32 32) u96 96),Z1242⟩⟩,⟨⟨(R u65 Z232 65),(R Z1795 u97 97),Z2968,(R u65 Z232 65)⟩,⟨Z626,Z2041,Z3596,Z626⟩,⟨(R u82 Z997 82),(R Z2299 u61 61),Z3858,(R u82 Z997 82)⟩,⟨(R u18 Z1297 18),(R Z2696 u114 114),(R (R Z4076 u32 32) u96 96),(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z331 79),Z1854,Z3111,(R u79 Z331 79)⟩,⟨Z664,Z2106,Z3719,Z664⟩,⟨Z1063,(R Z2354 u62 62),(R (R Z3903 u32 32) u96 96),Z1063⟩,⟨(R u75 Z1375 75),(R Z2751 u125 125),Z4130,(R u75 Z1375 75)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1917 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u1 Z423 1)⟩,⟨(R u48 Z790 48),(R u98 Z2157 98),Z3769,(R u48 Z790 48)⟩,⟨Z1129,(R u48 Z2456 48),Z3945,Z1129⟩,⟨(R (R Z1471 u31 31) u61 61),(R u127 (R u119 Z2841 119) 127),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1736 98),Z2912,Z172⟩,⟨(R u79 (R u75 Z550 75) 79),(R u119 Z1994 119),Z3538,(R u79 (R u75 Z550 75) 79)⟩,⟨Z936,(R u48 Z2242 48),Z3829,Z936⟩,⟨Z1262,Z2647,Z4048,Z1262⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1801 34),Z2994,(R u65 Z239 65)⟩,⟨(R u79 Z646 79),(R Z2059 u112 112),Z3632,(R u79 Z646 79)⟩,⟨(R u82 Z1009 82),Z2309,Z3868,(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),Z2710,Z4108,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z341 79),Z1867,(R (R Z3120 u123 123) u128 128),(R u79 Z341 79)⟩,⟨Z681,(R Z2114 u97 97),Z3733,Z681⟩,⟨Z1076,(R u126 Z2374 126),Z3912,Z1076⟩,⟨Z1398,(R (R Z2778 u50 50) u62 62),Z4155,Z1398⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1937 98),Z3317,(R u65 Z441 65)⟩,⟨(R u79 Z804 79),(R (R Z2193 u11 11) u59 59),Z3789,(R u79 Z804 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2488,Z3955,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R u119 Z2849 119) 127),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1506,Z2872,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u98 Z1949 98),Z3333,(R u65 Z450 65)⟩,⟨(R u18 Z891 18),(R u75 Z2211 75),Z3801,(R u18 Z891 18)⟩,⟨Z1212,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4019 u32 32) u96 96),Z1212⟩⟩,⟨⟨(R Z191 u66 66),Z1763,(R (R Z2935 u59 59) u61 61),(R Z191 u66 66)⟩,⟨(R u75 Z558 75),(R u48 Z2016 48),Z3574,(R u75 Z558 75)⟩,⟨(R Z966 u81 81),Z2269,Z3839,(R Z966 u81 81)⟩,⟨Z1277,(R Z2673 u50 50),Z4063,Z1277⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1827 98),(R u126 Z3004 126),(R Z298 u66 66)⟩,⟨Z654,Z2076,Z3641,Z654⟩,⟨Z1023,(R (R Z2326 u111 111) u125 125),Z3883,Z1023⟩,⟨Z1341,(R u119 Z2727 119),Z4114,Z1341⟩⟩,⟨⟨Z362,Z1898,(R u126 Z3223 126),Z362⟩,⟨Z720,(R u34 Z2128 34),Z3758,Z720⟩,⟨(R u82 Z1107 82),(R u63 (R u48 Z2390 48) 63),Z3928,(R u82 Z1107 82)⟩,⟨Z1430,(R u126 Z2793 126),Z1430,Z1430⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z1535 126),(R Z2883 u55 55),Z88⟩,⟨Z486,Z1971,Z3341,Z486⟩,⟨(R u82 Z910 82),(R u48 Z2229 48),Z3808,(R u82 Z910 82)⟩,⟨(R Z1230 u96 96),(R (R Z2615 u55 55) u59 59),Z4029,(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z226 65),Z1780,(R (R Z2961 u123 123) u125 125),(R u65 Z226 65)⟩,⟨(R u75 Z600 75),(R u48 Z2025 48),Z3589,(R u75 Z600 75)⟩,⟨(R u18 Z981 18),Z2283,Z3848,(R u18 Z981 18)⟩,⟨(R Z1286 u81 81),Z2690,(R (R Z4073 u32 32) u96 96),(R Z1286 u81 81)⟩⟩,⟨⟨Z319,(R u98 Z1840 98),(R Z3093 u59 59),Z319⟩,⟨(R u79 Z659 79),Z2093,Z3684,(R u79 Z659 79)⟩,⟨Z1051,(R u48 Z2331 48),Z3895,Z1051⟩,⟨(R (R (R Z1366 u11 11) u31 31) u59 59),Z2736,Z4122,(R (R (R Z1366 u11 11) u31 31) u59 59)⟩⟩,⟨⟨Z403,Z1905,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z403⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z2151 98),Z3763,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R u48 Z2446 48),Z3935,(R u82 Z1120 82)⟩,⟨Z1447,(R u127 (R u119 Z2834 119) 127),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R Z1547 u96 96),(R u119 Z2889 119),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u79 (R u75 Z545 75) 79),(R Z1984 u55 55),Z3488,(R u79 (R u75 Z545 75) 79)⟩,⟨Z924,(R u48 Z2236 48),Z3817,Z924⟩,⟨Z1245,(R u119 Z2621 119),Z4038,Z1245⟩⟩,⟨⟨(R u65 Z233 65),(R Z1796 u97 97),(R (R Z2990 u50 50) u62 62),(R u65 Z233 65)⟩,⟨Z628,Z2044,Z3603,Z628⟩,⟨(R u82 Z998 82),(R Z2300 u61 61),Z3860,(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),(R Z2697 u114 114),(R (R Z4077 u32 32) u96 96),(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z334 79),Z1855,Z3113,(R u79 Z334 79)⟩,⟨Z669,Z2109,Z3721,Z669⟩,⟨Z1069,(R u126 Z2361 126),Z3906,Z1069⟩,⟨(R u75 Z1381 75),Z2753,Z4131,(R u75 Z1381 75)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1922 34),(R u63 Z3269 63),(R u1 Z424 1)⟩,⟨(R u48 Z792 48),(R u98 Z2160 98),Z3784,(R u48 Z792 48)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2458 48),(R (R Z3946 u32 32) u96 96),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u127 (R u119 Z2843 119) 127),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z173,(R u98 Z1739 98),Z2922,Z173⟩,⟨(R u79 (R u75 Z551 75) 79),(R u119 Z2000 119),Z3539,(R u79 (R u75 Z551 75) 79)⟩,⟨Z948,Z2252,Z3830,Z948⟩,⟨Z1265,Z2652,(R (R Z4050 u32 32) u96 96),Z1265⟩⟩,⟨⟨Z249,(R u34 Z1802 34),Z2995,Z249⟩,⟨(R u79 Z647 79),Z2064,Z3633,(R u79 Z647 79)⟩,⟨(R u82 Z1010 82),Z2311,Z3875,(R u82 Z1010 82)⟩,⟨(R u82 Z1323 82),(R (R Z2721 u55 55) u61 61),Z4109,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z343 79),Z1880,(R (R Z3122 u123 123) u128 128),(R u79 Z343 79)⟩,⟨Z694,(R Z2115 u97 97),Z3735,Z694⟩,⟨(R u18 Z1087 18),(R u126 Z2375 126),Z3914,(R u18 Z1087 18)⟩,⟨Z1403,(R (R Z2779 u50 50) u62 62),Z4156,Z1403⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R u98 Z1938 98),Z3318,(R u75 (R u65 Z443 65) 75)⟩,⟨(R u79 Z805 79),(R (R Z2195 u11 11) u59 59),Z3791,(R u79 Z805 79)⟩,⟨(R Z1176 u95 95),Z2499,Z3956,(R Z1176 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u127 (R u119 Z2850 119) 127),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1508,Z2875,(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u98 Z1950 98),Z3335,(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2217 u111 111) u123 123),Z3803,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1214,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4023,Z1214⟩⟩,⟨⟨Z194,Z1765,(R (R Z2938 u59 59) u61 61),Z194⟩,⟨(R u75 Z562 75),(R u48 Z2019 48),Z3575,(R u75 Z562 75)⟩,⟨Z970,(R Z2271 u112 112),Z3840,Z970⟩,⟨Z1280,Z2678,(R (R Z4067 u32 32) u96 96),Z1280⟩⟩,⟨⟨Z300,(R u98 Z1828 98),(R Z3015 u114 114),Z300⟩,⟨(R u79 Z656 79),Z2077,Z3680,(R u79 Z656 79)⟩,⟨Z1027,(R (R Z2328 u111 111) u125 125),Z3884,Z1027⟩,⟨Z1343,(R u119 Z2729 119),Z4118,Z1343⟩⟩,⟨⟨Z363,(R Z1900 u97 97),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z363⟩,⟨Z721,(R u34 Z2134 34),Z3760,Z721⟩,⟨(R u82 Z1109 82),(R u63 Z2394 63),Z3929,(R u82 Z1109 82)⟩,⟨Z1436,(R u126 Z2794 126),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z1536 126),(R Z2884 u55 55),(R u1 Z100 1)⟩,⟨(R u79 (R u75 Z539 75) 79),(R Z1979 u55 55),Z3458,(R u79 (R u75 Z539 75) 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2230 48),Z3809,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R (R Z2616 u55 55) u59 59),Z4031,Z1235⟩⟩,⟨⟨(R u65 Z227 65),Z1789,(R (R Z2964 u123 123) u125 125),(R u65 Z227 65)⟩,⟨Z618,(R u48 Z2028 48),Z3594,Z618⟩,⟨(R u18 Z983 18),Z2285,Z3849,(R u18 Z983 18)⟩,⟨Z1288,Z2691,(R (R Z4074 u32 32) u96 96),Z1288⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1841 98),(R Z3094 u59 59),(R u79 Z328 79)⟩,⟨(R u79 Z660 79),Z2096,Z3686,(R u79 Z660 79)⟩,⟨Z1057,(R u48 Z2333 48),Z3896,Z1057⟩,⟨(R (R (R Z1367 u11 11) u31 31) u59 59),(R u119 Z2739 119),Z4127,(R (R (R Z1367 u11 11) u31 31) u59 59)⟩⟩,⟨⟨Z404,(R u34 Z1911 34),(R u126 (R Z3228 u125 125) 126),Z404⟩,⟨Z777,(R u98 Z2152 98),Z3764,Z777⟩,⟨(R u82 Z1121 82),(R u48 Z2450 48),Z3936,(R u82 Z1121 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u127 (R u119 Z2837 119) 127),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2892 119),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u75 Z547 75),(R u119 Z1987 119),Z3491,(R u75 Z547 75)⟩,⟨Z934,(R u48 Z2240 48),Z3823,Z934⟩,⟨Z1248,Z2623,Z4039,Z1248⟩⟩,⟨⟨(R u65 Z237 65),Z1799,(R (R Z2991 u50 50) u62 62),(R u65 Z237 65)⟩,⟨Z637,Z2053,Z3613,Z637⟩,⟨(R u82 Z1000 82),(R Z2302 u61 61),Z3861,(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),Z2700,Z4103,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z335 79),Z1860,(R (R Z3118 u123 123) u128 128),(R u79 Z335 79)⟩,⟨Z671,(R Z2111 u97 97),Z3722,Z671⟩,⟨(R Z1071 u81 81),(R u126 Z2363 126),Z3907,(R Z1071 u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2756,Z4153,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1932 98),(R u63 (R u48 Z3270 48) 63),(R u1 Z426 1)⟩,⟨(R u48 Z795 48),Z2170,Z3786,(R u48 Z795 48)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2459 48),Z3949,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1478,(R u127 (R u119 Z2846 119) 127),Z1478,Z1478⟩⟩⟩,⟨⟨⟨Z184,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2932,Z184⟩,⟨(R u79 (R u75 Z555 75) 79),(R Z2006 u111 111),Z3540,(R u79 (R u75 Z555 75) 79)⟩,⟨Z951,Z2257,Z3831,Z951⟩,⟨Z1268,Z2664,Z4054,Z1268⟩⟩,⟨⟨Z261,(R u34 Z1811 34),(R u126 Z2997 126),Z261⟩,⟨(R u79 Z648 79),Z2065,Z3635,(R u79 Z648 79)⟩,⟨(R u82 Z1011 82),Z2320,Z3880,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R (R Z2722 u55 55) u61 61),Z4110,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z344 79),Z1887,(R Z3123 u128 128),(R u79 Z344 79)⟩,⟨Z695,(R Z2116 u97 97),Z3739,Z695⟩,⟨(R u18 Z1089 18),(R Z2377 u112 112),Z3918,(R u18 Z1089 18)⟩,⟨Z1404,(R u126 Z2781 126),Z4160,Z1404⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R u98 Z1942 98),Z3325,(R u75 (R u65 Z446 65) 75)⟩,⟨(R u79 Z808 79),(R (R Z2196 u11 11) u59 59),Z3794,(R u79 Z808 79)⟩,⟨Z1182,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3957,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),(R u127 (R u119 Z2852 119) 127),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1526 u32 32) u62 62),(R Z2880 u55 55),(R u65 Z28 65)⟩,⟨Z460,Z1958,Z3337,Z460⟩,⟨(R u82 Z906 82),Z2223,Z3805,(R u82 Z906 82)⟩,⟨Z1224,Z2594,Z4024,Z1224⟩⟩,⟨⟨(R u1 Z207 1),Z1766,(R (R Z2959 u123 123) u125 125),(R u1 Z207 1)⟩,⟨(R u75 Z594 75),(R u48 Z2020 48),Z3577,(R u75 Z594 75)⟩,⟨(R u18 Z972 18),Z2276,Z3841,(R u18 Z972 18)⟩,⟨(R Z1282 u81 81),Z2681,(R (R Z4068 u32 32) u96 96),(R Z1282 u81 81)⟩⟩,⟨⟨Z310,(R u98 Z1836 98),Z3071,Z310⟩,⟨(R u79 Z657 79),Z2080,Z3682,(R u79 Z657 79)⟩,⟨Z1038,Z2329,Z3885,Z1038⟩,⟨(R (R Z1363 u31 31) u59 59),(R u119 Z2730 119),Z4119,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z373,(R Z1901 u97 97),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z373⟩,⟨Z722,(R u98 Z2145 98),Z3761,Z722⟩,⟨(R u82 Z1113 82),(R u63 Z2396 63),Z3930,(R u82 Z1113 82)⟩,⟨Z1440,Z2795,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 Z1545 126),(R u119 Z2886 119),(R u1 Z101 1)⟩,⟨(R u79 (R u75 Z543 75) 79),(R Z1982 u55 55),Z3469,(R u79 (R u75 Z543 75) 79)⟩,⟨Z917,Z2233,Z3810,Z917⟩,⟨Z1239,(R (R Z2619 u55 55) u59 59),Z4034,Z1239⟩⟩,⟨⟨(R u65 Z231 65),(R Z1794 u97 97),Z2965,(R u65 Z231 65)⟩,⟨Z624,(R u48 Z2031 48),Z3595,Z624⟩,⟨(R u18 Z985 18),(R Z2297 u61 61),Z3854,(R u18 Z985 18)⟩,⟨(R u18 Z1293 18),Z2693,(R (R Z4075 u32 32) u96 96),(R u18 Z1293 18)⟩⟩,⟨⟨Z330,Z1852,(R Z3096 u59 59),Z330⟩,⟨Z663,Z2102,Z3716,Z663⟩,⟨Z1058,(R u48 Z2342 48),Z3901,Z1058⟩,⟨(R u75 Z1370 75),(R u119 Z2742 119),Z4128,(R u75 Z1370 75)⟩⟩,⟨⟨Z405,(R u34 Z1916 34),(R (R u126 Z3229 126) u128 128),Z405⟩,⟨Z788,(R u98 Z2154 98),Z3765,Z788⟩,⟨Z1126,(R u48 Z2453 48),Z3938,Z1126⟩,⟨(R (R Z1470 u31 31) u61 61),(R u127 (R u119 Z2840 119) 127),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u98 Z1735 98),(R Z2911 u128 128),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u75 Z548 75),(R u119 Z1990 119),Z3496,(R u75 Z548 75)⟩,⟨Z935,(R u48 Z2241 48),Z3826,Z935⟩,⟨Z1251,(R Z2644 u123 123),Z4045,Z1251⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1800 34),(R u126 Z2992 126),(R u65 Z238 65)⟩,⟨Z638,Z2056,Z3620,Z638⟩,⟨(R u82 Z1007 82),Z2307,Z3866,(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),Z2706,Z4104,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z340 79),Z1866,(R (R Z3119 u123 123) u128 128),(R u79 Z340 79)⟩,⟨Z674,(R Z2112 u97 97),Z3724,Z674⟩,⟨(R Z1072 u81 81),(R u126 Z2365 126),Z3908,(R Z1072 u81 81)⟩,⟨Z1394,Z2757,Z4154,Z1394⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1936 98),(R u63 (R u48 Z3272 48) 63),(R u65 Z440 65)⟩,⟨(R (R Z798 u15 15) u32 32),(R Z2191 u59 59),Z3787,(R (R Z798 u15 15) u32 32)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2460 48),Z3950,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1479,(R u127 (R u119 Z2847 119) 127),Z1479,Z1479⟩⟩⟩,⟨⟨⟨Z185,Z1746,(R (R Z2933 u59 59) u61 61),Z185⟩,⟨(R u79 (R u75 Z556 75) 79),Z2011,Z3542,(R u79 (R u75 Z556 75) 79)⟩,⟨Z952,Z2259,Z3835,Z952⟩,⟨Z1273,(R Z2670 u50 50),Z4055,Z1273⟩⟩,⟨⟨Z276,(R u34 Z1813 34),(R u126 Z2998 126),Z276⟩,⟨Z650,Z2070,Z3637,Z650⟩,⟨(R u82 Z1012 82),(R (R Z2323 u111 111) u125 125),Z3881,(R u82 Z1012 82)⟩,⟨(R u82 Z1329 82),(R (R Z2724 u55 55) u61 61),Z4111,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z346 79),Z1893,(R u126 Z3220 126),(R u79 Z346 79)⟩,⟨Z713,Z2117,Z3745,Z713⟩,⟨(R u18 Z1094 18),(R u63 (R u48 Z2385 48) 63),Z3923,(R u18 Z1094 18)⟩,⟨Z1424,(R u126 Z2787 126),Z4163,Z1424⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R u98 Z1943 98),Z3327,(R u75 (R u65 Z447 65) 75)⟩,⟨(R (R Z829 u96 96) u112 112),(R u75 Z2200 75),Z3799,(R (R Z829 u96 96) u112 112)⟩,⟨Z1186,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3958,Z1186⟩,⟨(R (R Z1499 u95 95) u125 125),(R u119 Z2855 119),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
