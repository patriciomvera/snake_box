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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133052584837166) (lf 155655) (lf 155655)) (lf 7315365933) (lf 7583965257) (lf 9150688575524852891828)) (node (node (lf 11745222795) (lf 16643981413) (lf 11745222795) (lf 11745222795)) (lf 4094107701) (lf 8120901717) (lf 3440943)) (node (lf 50031738707979) (lf 33539064438813) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 1876149) (lf 8560262142083443769480) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 1171591) (lf 117660227125306) (lf 1171591) (lf 1171591)) (lf 25841409253391) (lf 63228026183699) (lf 1121530463204868280)) (node (lf 1204243) (lf 170428060852274) (lf 1794139) (lf 3277117)) (node (lf 8043618171440365453450) (lf 175925887369248) (lf 57731273482279) (lf 3441009)) (node (lf 100617059360903) (lf 129207314800843) (lf 1925351) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 117661569302606) (lf 2885902347) (lf 2885902347)) (lf 7583703057) (lf 5973385299) (lf 3293443)) (node (lf 99516339658901) (lf 3825541145) (lf 120410617757850) (lf 3293511)) (node (lf 1318945) (lf 47834058006599) (lf 66527500754985) (lf 3449251)) (node (lf 15637815465) (lf 6241755149) (lf 16175177961) (lf 12215148598))) (node (node (node (lf 918828891648401546) (lf 136353804124246) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619602099) (lf 48934106587207) (lf 3375385)) (node (lf 1761463) (lf 1414163272303001626) (lf 778319) (lf 3391835)) (node (lf 352291) (lf 5973286983) (lf 1925227) (lf 100065222246416)) (node (lf 102816082665643) (lf 12322848423588720590862) (lf 134156727894226) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 11611234445) (lf 114912858316945) (lf 66527500640313)) (node (node (lf 13892968591) (lf 133056342933606) (lf 13892968591) (lf 13892968591)) (lf 7852236853) (lf 8120901657) (lf 3162419)) (node (lf 12550643867) (lf 12685107381) (lf 1089997568963535010) (lf 3359083)) (node (lf 56628003282983) (lf 58829979623499) (lf 13429734148748914294828) (lf 117657945423896))) (node (node (node (lf 9740205152083120300038) (lf 126456320278586) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1360112928808026126) (lf 133605092925651) (lf 15906611389)) (node (lf 5570453523) (lf 12416639155) (lf 50033349713947) (lf 3473729)) (node (lf 85837127663781805736280076) (lf 680003) (lf 1612345848116068390) (lf 3539313)) (node (lf 1384489) (lf 1053962173398221003) (lf 1892527) (lf 117658213859356))) (node (node (node (lf 13624254603) (lf 126457662455886) (lf 13624254603) (lf 13624254603)) (lf 132503030800529) (lf 7852466261) (lf 3482023)) (node (lf 12282175635) (lf 136901614297269) (lf 6241869853) (lf 3359055)) (node (lf 270365) (lf 47834057990151) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 1085497268139327664) (lf 13825761358))) (node (node (node (lf 43433863553039) (lf 128657491050586) (lf 43433863553039) (lf 43433863553039)) (lf 133603213631667) (lf 1540282755446358086) (lf 3490077)) (node (lf 48932092846089) (lf 103916399648923) (lf 6241853521) (lf 3318163)) (node (lf 1400995) (lf 7047159881) (lf 1630362445917470762) (lf 119856431841296)) (node (lf 6862972516324592599178) (lf 14027448463) (lf 2007157) (lf 16644333688)))) (node (node (node (node (lf 89070240874630) (lf 15369420854) (lf 89070240874630) (lf 89070240874630)) (lf 15906250925) (lf 1728595) (lf 1693419987324829752)) (node (node (lf 82209907429036952849072136) (lf 136355146301546) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16443154611) (lf 136903762043081) (lf 3473719)) (node (lf 120409073885339) (lf 12684992669) (lf 893029) (lf 3506539)) (node (lf 56628003266567) (lf 58829979607051) (lf 16175177933) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 136351925076026) (lf 92919001391241) (lf 92919001391241)) (lf 3288719401) (lf 133605092909203) (lf 15839494332)) (node (lf 1269907) (lf 1515577) (lf 12765570287405265141786) (lf 3178821)) (node (lf 8117414157133615939732) (lf 1679561) (lf 15638257831) (lf 3506547)) (node (lf 3825606697) (lf 1679437) (lf 62129722695761) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 136353267253326) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 14832804051) (lf 3293449)) (node (lf 12282175623) (lf 136901614280857) (lf 14832853205) (lf 3162451)) (node (lf 270353) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3473791)) (node (lf 58827831877675) (lf 14832738445) (lf 63228563054643) (lf 14631067738))) (node (node (node (lf 9731956875) (lf 15435874405) (lf 9731956875) (lf 9731956875)) (lf 8929061901273753084066) (lf 118761685926086) (lf 3260709)) (node (lf 12416458905) (lf 103366643761306) (lf 1585318752055656528) (lf 3490145)) (node (lf 1384611) (lf 14564270279) (lf 15906726091) (lf 128652524994576)) (node (lf 1417261) (lf 1712209) (lf 13724918087123332661300) (lf 113261375242286)))) (node (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488486540) (lf 63227623530515) (lf 136905574121656)) (node (lf 7674566190327676371080) (lf 16443154581) (lf 136903761928345) (lf 3359035)) (node (lf 14698111115) (lf 4094042145) (lf 1941733) (lf 3309933)) (node (lf 100617059377319) (lf 129206509478091) (lf 1974507) (lf 136349643374616))) (node (node (node (lf 1138699) (lf 15435874371) (lf 1138699) (lf 1138699)) (lf 3288702993) (lf 1089988771796639890) (lf 3162371)) (node (lf 14161240211) (lf 8120639543) (lf 120410684874907) (lf 3293509)) (node (lf 10805797007) (lf 1876173) (lf 66528037642343) (lf 3342709)) (node (lf 12416524455) (lf 6241787981) (lf 1657386792527921232) (lf 136349911810076))) (node (node (node (lf 86321394720907) (lf 126458199326806) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 16443449557) (lf 3375377)) (node (lf 1761427) (lf 1531963) (lf 14832738461) (lf 3490135)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 136904835670185) (lf 85771570872336)) (node (lf 58827831861259) (lf 44535523139655) (lf 1666395090623021106) (lf 15436374118))) (node (node (node (lf 96216999387271) (lf 16107044965) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 8120901719) (lf 3162411)) (node (lf 1269787) (lf 4094124085) (lf 1585317652275527712) (lf 3309923)) (node (lf 1482921) (lf 15638077641) (lf 15772442827) (lf 85772107743256)) (node (lf 7315234859) (lf 5436465169) (lf 16443662549) (lf 15369355310))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351119769646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234829) (lf 5436416017) (lf 2039929)) (node (node (lf 13892706443) (lf 16644874360) (lf 13892706443) (lf 13892706443)) (lf 3825639445) (lf 5973385241) (lf 3457327)) (node (lf 10404368996933625331722) (lf 4094074909) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 1026919682631073954) (lf 1663051) (lf 62129722712141) (lf 102264782405656))) (node (node (node (lf 1368199) (lf 119859250413626) (lf 1368199) (lf 1368199)) (lf 1360113478899417126) (lf 102157552558725185994768402) (lf 16443613405)) (node (lf 3422724115) (lf 170428060852262) (lf 51133398278219) (lf 3350935)) (node (lf 1286173) (lf 175925618933792) (lf 56631493189671) (lf 3457393)) (node (lf 127005875298439) (lf 120410416439435) (lf 1925327) (lf 102265050841116))) (node (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 6241820755) (lf 3326211)) (node (lf 117108525703317) (lf 8120639529) (lf 1810525) (lf 3342663)) (node (lf 2214830105) (lf 56630151028807) (lf 66528037642313) (lf 3187075)) (node (lf 12416524425) (lf 14027432139) (lf 16175177905) (lf 12482723875))) (node (node (node (lf 918828892453707914) (lf 14630559834) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945179827) (lf 12617996333166656897094) (lf 3424537)) (node (lf 14429905031) (lf 1414163272302936090) (lf 6376087639) (lf 3490139)) (node (lf 417827) (lf 7047028807) (lf 59930564976683) (lf 102264245534736)) (node (lf 102815948431499) (lf 12322848423038629232654) (lf 134156727894194) (lf 16241279011)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 114912858284177) (lf 1693419988130267224)) (node (node (lf 7600842263877932630150) (lf 136354877866086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7852171285) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 14698127515) (lf 12685107373) (lf 1089999767986790562) (lf 3391851)) (node (lf 56628540153895) (lf 58829979639883) (lf 16175177963) (lf 119856968712216))) (node (node (node (lf 9740205152083657170950) (lf 128655343566906) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 792729753094504590) (lf 133605361361107) (lf 16376496348)) (node (lf 10109185075051814354963) (lf 12416639143) (lf 12765570287955625001034) (lf 3506497)) (node (lf 121508719763613) (lf 811075) (lf 1612345298024710182) (lf 3391859)) (node (lf 3288670247) (lf 1053955576194228362) (lf 1695919) (lf 119857237147676))) (node (node (node (lf 11476787339) (lf 128656685744206) (lf 11476787339) (lf 11476787339)) (lf 1080961229026328744) (lf 5973385237) (lf 3514795)) (node (lf 1253511) (lf 101717107875993) (lf 6241820701) (lf 3457359)) (node (lf 2214797329) (lf 56630151012359) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 1400875) (lf 14832771277) (lf 1990771) (lf 14362001443))) (node (node (node (lf 43433863536651) (lf 131956025983066) (lf 43433863536651) (lf 43433863536651)) (lf 133602945163411) (lf 14564384979) (lf 3178789)) (node (lf 10330428900450345582600) (lf 103916399583387) (lf 6241853473) (lf 3375457)) (node (lf 1466531) (lf 5973286921) (lf 1630362445917274154) (lf 9664503824)) (node (lf 8633913991695816810658) (lf 13893198023) (lf 66528306159701) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 50033618231379) (lf 136905641238745)) (node (node (lf 82209907429036952849055752) (lf 133057014022256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685090997) (lf 119311441666201) (lf 3522871)) (node (lf 12550627475) (lf 851282596235411612) (lf 958565) (lf 3539307)) (node (lf 56628540137479) (lf 99739700883462732043010058) (lf 16175177901) (lf 128653061865496))) (node (node (node (lf 110511187435657) (lf 13825065027) (lf 110511187435657) (lf 110511187435657)) (lf 3288719377) (lf 133605361344659) (lf 134156258083004)) (node (lf 1466515) (lf 3825655861) (lf 121510733439179) (lf 3195205)) (node (lf 8117414157133615939724) (lf 1745097) (lf 15504007335) (lf 3539315)) (node (lf 7046832169) (lf 5436448843) (lf 62129722695729) (lf 128653330300956))) (node (node (node (lf 13624500363) (lf 119861129461846) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 16443416787) (lf 3162383)) (node (lf 14429659271) (lf 136901614182553) (lf 14832853197) (lf 3342675)) (node (lf 10805813401) (lf 118211393167559) (lf 128108608430249) (lf 3506559)) (node (lf 32438747488267) (lf 15906480269) (lf 1666395641519816786) (lf 1335397))) (node (node (node (lf 96216999387275) (lf 15436914790) (lf 96216999387275) (lf 96216999387275)) (lf 8929043885775664726162) (lf 1777753) (lf 3309861)) (node (lf 14563942553) (lf 846779546229620890) (lf 1585318752055656480) (lf 3514795)) (node (lf 1417379) (lf 15638012103) (lf 15906726059) (lf 131951059927056)) (node (lf 3288703019) (lf 5436465229) (lf 16712114419) (lf 117659421818926)))) (node (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 63228026216531) (lf 136905573990584)) (node (lf 7674638247921714299016) (lf 1499191) (lf 1117012018962530504) (lf 3391803)) (node (lf 14698373275) (lf 3825606689) (lf 2007269) (lf 3342701)) (node (lf 96218610196615) (lf 113813212455051) (lf 1974503) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 16107044931) (lf 1812062219) (lf 1812062219)) (lf 7583703085) (lf 1089990970819895442) (lf 3187075)) (node (lf 14161436819) (lf 66524279136281) (lf 120960977617098) (lf 3342661)) (node (lf 1319055) (lf 1876181) (lf 62129454243913) (lf 3252619)) (node (lf 15637749927) (lf 7315529805) (lf 1657386792527921200) (lf 11677319203))) (node (node (node (lf 95117487743115) (lf 128657222615126) (lf 95117487743115) (lf 95117487743115)) (lf 63225610002451) (lf 16443482325) (lf 3490065)) (node (lf 14429905043) (lf 33539064487979) (lf 995415378645057692) (lf 3539287)) (node (lf 88521156264080) (lf 1035945575462789254) (lf 8855486620552901755048) (lf 9663963152)) (node (lf 90067113590792198824411146) (lf 44535523139599) (lf 134706483716275) (lf 15704342563))) (node (node (node (lf 113809185431687) (lf 16108003440) (lf 113809185431687) (lf 113809185431687)) (lf 3825639475) (lf 5973401625) (lf 3309867)) (node (lf 32437539397651) (lf 4094124077) (lf 1859683) (lf 3342691)) (node (lf 1876137) (lf 15638143177) (lf 15772442795) (lf 10200834072)) (node (lf 4094042157) (lf 62127843434513) (lf 16443662517) (lf 126455514972206))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 7583965201) (lf 66528306077753)) (node (node (lf 11745222791) (lf 128658296356966) (lf 11745222791) (lf 11745222791)) (lf 7852204085) (lf 8120901705) (lf 3506479)) (node (lf 10537361555) (lf 4094009373) (lf 133606435250403) (lf 3309929)) (node (lf 1368103) (lf 50033081294923) (lf 62129722712109) (lf 10201096216))) (node (node (node (lf 1630343) (lf 12483076154) (lf 1630343) (lf 1630343)) (lf 1360113478899417102) (lf 102158438002440724053245970) (lf 16443613373)) (node (lf 3422773267) (lf 170427993702438) (lf 51133398278171) (lf 3375425)) (node (lf 51131384569869) (lf 581699) (lf 1612345848116297798) (lf 3482023)) (node (lf 6715398561535624495238) (lf 129206509461643) (lf 1925295) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 13825253454) (lf 9597722763) (lf 9597722763)) (lf 132503030849705) (lf 7852433491) (lf 3350935)) (node (lf 954862087250813074) (lf 8120639513) (lf 6241869909) (lf 3162443)) (node (lf 2214830105) (lf 56630687899719) (lf 66528037642281) (lf 3219847)) (node (lf 15637881001) (lf 14832738507) (lf 16175145137) (lf 12483584058))) (node (node (node (lf 918828892453732493) (lf 15369715802) (lf 918828892453732493) (lf 918828892453732493)) (lf 133603213615283) (lf 1540282755513507922) (lf 3277083)) (node (lf 963870386017157254) (lf 1414162721943142426) (lf 6376087631) (lf 3539291)) (node (lf 811043) (lf 5973352521) (lf 58830516477995) (lf 113259361976336)) (node (lf 102816082649227) (lf 14027448523) (lf 134156727763122) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 132505178579089) (lf 1693419988130267192)) (node (node (lf 1187857) (lf 131957099724906) (lf 1187857) (lf 1187857)) (lf 12416622771) (lf 136903762043093) (lf 3408183)) (node (lf 102814874558611) (lf 12685107357) (lf 827491) (lf 3441003)) (node (lf 30239724199943) (lf 50033081278475) (lf 15906726093) (lf 10201374744))) (node (node (node (lf 84122371432583) (lf 131953878499386) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 133605361377491) (lf 16376496316)) (node (lf 12013707411) (lf 12282388647) (lf 12765570287955625000986) (lf 3522881)) (node (lf 6936696433977169445004) (lf 696393) (lf 15638257891) (lf 3424627)) (node (lf 3825541159) (lf 1053962173263995018) (lf 1080992568866095278) (lf 10469810204))) (node (node (node (lf 13624270987) (lf 131955220676686) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 7852499029) (lf 3547567)) (node (lf 1499289) (lf 136901614297257) (lf 6241755165) (lf 3490127)) (node (lf 2214797329) (lf 56630687883271) (lf 136905372803303) (lf 3408255)) (node (lf 32438747504683) (lf 15906513101) (lf 64329148555347) (lf 14362632278))) (node (node (node (lf 43433863536647) (lf 133055537627226) (lf 43433863536647) (lf 43433863536647)) (lf 133603213598867) (lf 14564384967) (lf 3195173)) (node (lf 10330573028833030774804) (lf 103366643826858) (lf 6241787937) (lf 3440993)) (node (lf 1859747) (lf 7047028745) (lf 1630361895557480490) (lf 15369109520)) (node (lf 8633859947400709554314) (lf 13893197967) (lf 66528306159669) (lf 102266258800686)))) (node (node (node (node (lf 2617319431) (lf 128655075131446) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 63227757764691) (lf 136905641238713)) (node (node (lf 114908697059469) (lf 136355548954736) (lf 114908697059469) (lf 114908697059469)) (lf 16443187381) (lf 136903762043033) (lf 3211577)) (node (lf 14698111123) (lf 4094107697) (lf 1876195) (lf 3178861)) (node (lf 88858040197222780681601030) (lf 99740291233316286277107722) (lf 15906480301) (lf 131951596797976))) (node (node (node (lf 900803498022609030) (lf 14362001475) (lf 900803498022609030) (lf 900803498022609030)) (lf 7583703087) (lf 1089990970954121427) (lf 134156258083004)) (node (lf 1728659) (lf 3825655849) (lf 121510733439131) (lf 3227973)) (node (lf 8117414155484147122316) (lf 1876169) (lf 1044962122311188646) (lf 3277173)) (node (lf 7046897705) (lf 6241755211) (lf 62129722499121) (lf 131951865233436))) (node (node (node (lf 7453250302387237781643) (lf 14362124374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225475784723) (lf 14295916693) (lf 3211535)) (node (lf 14429905049) (lf 833265998702641304) (lf 14832853149) (lf 3359063)) (node (lf 10805813393) (lf 127008023060679) (lf 136905372803273) (lf 3539327)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 1876131))) (node (node (node (lf 113809185431691) (lf 15704342629) (lf 113809185431691) (lf 113809185431691)) (lf 8929061900174174208146) (lf 5973401685) (lf 3326245)) (node (lf 14563877001) (lf 102816283967642) (lf 1585318752055590944) (lf 3539297)) (node (lf 1482915) (lf 13490512009) (lf 130307900334251) (lf 133050571571216)) (node (lf 4094009387) (lf 5436465225) (lf 136905641320661) (lf 119858445107246)))) (node (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 26941189349415) (lf 50033618214931) (lf 1121530463204868280)) (node (lf 7674638256168252850316) (lf 31339772796967) (lf 977398781112287384) (lf 3506491)) (node (lf 120409073868947) (lf 175925887434800) (lf 1892455) (lf 3285391)) (node (lf 100616656707719) (lf 129207314784459) (lf 1974479) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 16241279043) (lf 2885804043) (lf 2885804043)) (lf 3288670225) (lf 1089990970954113170) (lf 3195139)) (node (lf 15944596496403) (lf 3825639449) (lf 120960977617050) (lf 3162439)) (node (lf 1269903) (lf 125358554317000) (lf 62129454243881) (lf 3375481)) (node (lf 12416589993) (lf 5436448781) (lf 1657386792527724592) (lf 11678277678))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 63225878437907) (lf 16443416725) (lf 3522833)) (node (lf 1499271) (lf 32439015923739) (lf 778331) (lf 3211609)) (node (lf 1335331) (lf 1646665) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 90068884478223274941366282) (lf 12322848423588720623686) (lf 134706483585203) (lf 15704809578))) (node (node (node (lf 11745239183) (lf 16241279077) (lf 11745239183) (lf 11745239183)) (lf 4094074931) (lf 48934106505241) (lf 3359023)) (node (lf 50031738724379) (lf 4094124061) (lf 63229100089443) (lf 3359079)) (node (lf 1482925) (lf 14564270217) (lf 129207851638955) (lf 10939990040)) (node (lf 3288702989) (lf 7583965261) (lf 16712114389) (lf 128654538260526))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 101553901283135817486237712) (lf 66528305946681)) (node (node (lf 13892706439) (lf 131956831289446) (lf 13892706439) (lf 13892706439)) (lf 4094074901) (lf 5973286937) (lf 3522863)) (node (lf 10537361547) (lf 11658617006051033448476) (lf 1053968771944571042) (lf 3342697)) (node (lf 30239724216359) (lf 58829174317131) (lf 13429720636300764741676) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 15369453626) (lf 13356032135) (lf 13356032135)) (lf 1360113478899384334) (lf 120410953392339) (lf 16443482301)) (node (lf 5570256915) (lf 101717107957927) (lf 51133398212635) (lf 3440961)) (node (lf 85837127663781805736280084) (lf 614467) (lf 1612345848116297766) (lf 3506545)) (node (lf 8486285992611741450374) (lf 129207314768011) (lf 1892559) (lf 113260167282716))) (node (node (node (lf 11476770955) (lf 15369617486) (lf 11476770955) (lf 11476770955)) (lf 132503030833297) (lf 6241853525) (lf 3449251)) (node (lf 1253523) (lf 94300641405253634983526424) (lf 6241869901) (lf 3244363)) (node (lf 2214830097) (lf 56630687948871) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 15637749897) (lf 15906480331) (lf 132507057856721) (lf 13825064995))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 1540282755513507910) (lf 3375389)) (node (lf 1253401) (lf 103916399648939) (lf 6376054863) (lf 3244381)) (node (lf 1368227) (lf 7047094345) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 129205167022219) (lf 14027448519) (lf 133605831098546) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 12214640694) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 132505178546321) (lf 1693419988130136120)) (node (node (lf 82209907429036952849072140) (lf 133056611369066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058227) (lf 119311441764505) (lf 3424567)) (node (lf 102814874558603) (lf 12685058205) (lf 860261) (lf 3457387)) (node (lf 56628540203047) (lf 58829174300683) (lf 15906726061) (lf 15369175064))) (node (node (node (lf 92918464454791) (lf 133053390143546) (lf 92918464454791) (lf 92918464454791)) (lf 3288719405) (lf 120410953375891) (lf 16376365244)) (node (lf 14161191059) (lf 101167352135846) (lf 12765570287955624935450) (lf 3547567)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 128108608643271) (lf 3473779)) (node (lf 7046766631) (lf 1053962173398212746) (lf 1974385) (lf 15369207836))) (node (node (node (lf 11476885643) (lf 133054732320846) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 14564368595) (lf 3383707)) (node (lf 1761433) (lf 136901614297241) (lf 12839352759550854397980) (lf 3211601)) (node (lf 270361) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3441023)) (node (lf 58827026571307) (lf 15906611405) (lf 64329148424243) (lf 14630469667))) (node (node (node (lf 9961593089371192508422) (lf 136354072559706) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 6863008549520194945170) (lf 14430134471) (lf 3227941)) (node (lf 12416393365) (lf 103366643826842) (lf 5973352481) (lf 3473761)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 15906726115) (lf 126453501706256)) (node (lf 8633913991695749628042) (lf 936862535504150670) (lf 13724904574675183108148) (lf 11677491246)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 63228026200147) (lf 136905574121688)) (node (node (lf 6493974569610265067656) (lf 136355683172466) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443220149) (lf 136903762026649) (lf 3326265)) (node (lf 12550627467) (lf 4094107681) (lf 1908965) (lf 3244397)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 8855504637150434525356) (lf 133051108442136))) (node (node (node (lf 900812294652502150) (lf 14630469699) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 981902380739747986) (lf 3129438)) (node (lf 12013756563) (lf 3825655833) (lf 121510733373595) (lf 3260741)) (node (lf 1319067) (lf 1745101) (lf 1908841) (lf 3309941)) (node (lf 7046766601) (lf 7315497035) (lf 62129454063665) (lf 133051376877596))) (node (node (node (lf 1155085) (lf 15369683030) (lf 1155085) (lf 1155085)) (lf 32439284424723) (lf 14832836821) (lf 3293455)) (node (lf 1499283) (lf 1116994424494424216) (lf 14832803997) (lf 3424599)) (node (lf 10805780625) (lf 963883583378350214) (lf 136905372803241) (lf 83572547584016)) (node (lf 58827026554891) (lf 1695823) (lf 1666395641519685682) (lf 15435874339))) (node (node (node (lf 9731956871) (lf 15705350250) (lf 9731956871) (lf 9731956871)) (lf 8929061901273685835922) (lf 5973401673) (lf 3162407)) (node (lf 7969822190145161560200) (lf 1548349) (lf 1585318751787155488) (lf 3162467)) (node (lf 1417385) (lf 14564335817) (lf 130307900137643) (lf 136349106503696)) (node (lf 3020251149) (lf 7583965263) (lf 136905641320629) (lf 11677769774)))) (node (node (node (node (lf 13355786375) (lf 113262180548666) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 63227757748243) (lf 136904768684216)) (node (lf 7674638256168252833928) (lf 1396146674501828646) (lf 1117012018828214424) (lf 3522875)) (node (lf 120409073868939) (lf 175925887434784) (lf 57731273482311) (lf 3375473)) (node (lf 127005875314855) (lf 120410282221707) (lf 1974447) (lf 95667980976156))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 7583703081) (lf 1744981) (lf 3260675)) (node (lf 86321931657363) (lf 8120639541) (lf 120960977551514) (lf 3211591)) (node (lf 10738679950) (lf 1630279) (lf 66527500755017) (lf 3424633)) (node (lf 11879653513) (lf 7315628109) (lf 1657386792259289136) (lf 12214255651))) (node (node (node (lf 112710479126669) (lf 133055269191766) (lf 112710479126669) (lf 112710479126669)) (lf 92487031301390908245950482) (lf 1761367) (lf 3522835)) (node (lf 1761415) (lf 1414163272303001642) (lf 778327) (lf 3359067)) (node (lf 319523) (lf 5436416071) (lf 9150666052578913616040) (lf 95667175669776)) (node (lf 90068884532266470469812234) (lf 12322848423588720623630) (lf 133605898215603) (lf 16107044899))) (node (node (node (lf 13892722831) (lf 16242221170) (lf 13892722831) (lf 13892722831)) (lf 7852171315) (lf 66526426882073) (lf 3408175)) (node (lf 50031738707987) (lf 33539064504349) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 1876141) (lf 15638012041) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 7315267629) (lf 5436448785) (lf 16712114357) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161a44cc42d08e1 0x8d43af489b8a22 0x13841ee489d8482 0x1492450c3f7113f) (w 0x149a451c3250656 0xcf2452c15f02ca 0x9043bb48a786ee 0x22ae3a586fc9153)) (q (w 0x1e42456c7410d01 0x1d2c35248af8912 0x225424487949163 0x22d605882ee9167) (w 0x222a356c64d0d59 0x1d0439f48af915e 0xcf245cc6a7116f 0x1d2c33e44938926))) (q (q (w 0x1cfc3a086ec9177 0x182a45ec4f70e7f 0x1d2431b48bf8a72 0x1d2c37548c18c9e) (w 0x23163a587489187 0x13dc463c6370dd6 0x1a663a586989193 0x232e44384050edd)) (q (w 0x5bc35c86e90ce5 0x1c02467c32f119b 0x234e29588d18c92 0x18dc462c8c50e79) (w 0x19f246bc8bf11ab 0x10b425d467d9162 0x236e3a5871e91b3 0x102c19e48dd8e92)))) (q (q (q (w 0x1cec38b48df8812 0x5bc2c3866f11c3 0x161c47086b491c7 0x1bcc32d4587865e) (w 0x23860c782228cb7 0xc8a472c26905d9 0x13243da48e7846a 0x1d4c31b48e990d6)) (q (w 0x18dc326875491d7 0x23be17e87b491db 0x23c6202814d09ed 0x23ce26e84df10a5) (w 0x16fa47ac1d50449 0xc8c27b88f78c12 0x23e635286eb0e3e 0x23ee0b5826d0021))) (q (q (w 0x97c33587430d11 0xae414f425f82de 0x1bf646d86fc8d13 0x18b246dc28d04dd) (w 0x1a9247ec2070416 0x125430f48ff8d32 0x240e2f985e49203 0x202a482c0cf0fe5)) (q (w 0x2102483c0cd019e 0x242609f80cf0112 0x42485c089027d 0x243e040890d8f9a) (w 0x1aac488c6f30de1 0x1b2e39286ca9227 0x1a14366c6f30d99 0x245e323868e922b))))) (q (q (q (q (w 0x1bac36fc74b0dbd 0x192e325869c9233 0x1b8a34dc7470d35 0x1f44008464b8c96) (w 0x1f163e280108fa3 0x18da48dc105020e 0x23b4349474f8e9e 0x134c1cb84be91db)) (q (w 0x123e2478492923b 0x124e3fa80891085 0x89c48fc6490d05 0x20c00849218d52) (w 0x138426f87cd1082 0x249626f87f29247 0x1f5619e87d50021 0x183a493c74b0d15))) (q (q (w 0x249c35249299172 0x18aa496c2a31257 0x1b5a497c5190a36 0x1d2c36a46d78e82) (w 0x16fc32687288dab 0x24ce3e080109263 0x1a0c49ac7250ea1 0x24de11386838c6e)) (q (w 0x218249cc64d0d0d 0x24f6405893b8572 0x206a49fc4d30679 0x1baa4a0c80b08f2) (w 0x1d1433649438daa 0x4fa34ac16f0d2a 0x251e08b89458106 0x60a4a4c1170021)))) (q (q (q (w 0xcba4a5c8570f9a 0x146c316494d8d62 0x191433a494f8a32 0xa0c466464582de) (w 0xe8c25f4675865e 0x2546040813e919b 0x25224a9c5f30c35 0x146c2f147cd8f9a)) (q (w 0x22ec37549498a2a 0x1f04063801092ab 0x2566489832092af 0x1f424adc4df1041) (w 0x257608d81170226 0x178a4afc69b0d19 0x248419049618be6 0x1b263a586c892c7))) (q (q (w 0x1d1c37049658dd6 0x259e2f986168dc3 0x12ea456c8ad0d1d 0x106c43349698746) (w 0x1d224b6c88912d7 0x25be31b83211162 0x25c641482fd0f61 0x25ce3db82fd105d)) (q (w 0xb1a37ec6fd0b7d 0x4234ac8810d2a 0x1f2400849758f7a 0x145428d85e08f93) (w 0x69e0b381a692ef 0x18623a9c6f30ea5 0x1c8a4bcc5170a36 0x11e4401497b8c92)))))) (q (q (q (q (q (w 0x1d2c384497d8fe6 0x25fe11983228e97 0x260611989210645 0x1c22396c7410e59) (w 0xeaa384c31f1162 0x22c625e84c1078a 0x1da24c1c64d0e65 0x124c03f818f1302)) (q (w 0x19c27084dd1086 0x261604380108927 0x261e406818f10cd 0x1a324c0c18f1301) (w 0x424c4c72b0e8e 0xb824c5c0df01b2 0x18e24c6c31f11fe 0xc335898f8e86))) (q (q (w 0x73c0eb899182de 0x26562f5860e9327 0x46c4ae80770ed1 0x2666244860e932f) (w 0x8a2395c7470e55 0xae4448499b83aa 0x89433e8320933b 0x18ec31c8002933f)) (q (w 0x37406b80108c73 0x257e4af82a48c77 0x268615b82b90f31 0xc7c47fc8ff05c5) (w 0x20c40ea88029347 0x269e15c87ea934b 0x20224d4c4e1109d 0x138442849ab89c2)))) (q (q (q (w 0x26be08d84bc935b 0x26c626e84e11085 0xb924d9c18f0545 0x193434f49b584b2) (w 0x1a7e15b87888c9b 0x14aa4ccc2bb1331 0x145428449b7831e 0x1924348450982da)) (q (w 0x26ee290829e9373 0xc8a4dec4df1081 0x1cfc30849bf8572 0x14e430849c189f2) (w 0x192632486a89387 0x26324e2c5e90c55 0x1924391498d85fa 0x17a417b862e8c93))) (q (q (w 0x271e2c5862a8e47 0x24fa4c6c2591319 0x272625d893f89a2 0x13024dec4e11379) (w 0x18024e5c115016a 0x24ac15049cd88b2 0x18ba4e8c31f139f 0x16044e249d38522)) (q (w 0x12d417849d58ba6 0x276608e84bc93af 0x276e25d8353127d 0x18aa387c7250e1d) (w 0x1c02392c631052e 0xa5c30049b99372 0xb824eec6310c56 0x7542b549df84b2))))) (q (q (q (q (w 0x1c2e3a3870a93c3 0x18b23a3c4e10f91 0x114c21c49e38bd2 0x279e2c0863093cb) (w 0x193416f49e985ee 0x191c347829e93d7 0x26ac04189848c8f 0x138440f468f8f82)) (q (w 0x261608d82f48f83 0x219a4f6c18f053d 0x116c31849ef89ba 0x27ce270884893e3) (w 0x1b424fac2b91359 0x27de35886d18e86 0x270620285391381 0x1ac4362c7430d89))) (q (q (w 0x25d24fcc32f0726 0x1dca4fdc0870112 0x8d44fec7ff0466 0x22744fe49ff8436) (w 0x280636a871e93fb 0x1bfa501c42d0981 0x13c09f46ff8e82 0x281e22b833c940b)) (q (w 0x13f434989830bb1 0xdf419e4983854a 0x22b41114a0988b2 0x282e1478312915b) (w 0x187a4eac9d50acd 0x283e1588a0d8a6e 0x156a508c28d05a9 0x284e30b861b038a)))) (q (q (q (w 0x1a1a50ac70f0ad5 0x1df400846879262 0x24c601b80988efb 0xcbc001898f0d61) (w 0x16a42d285068d63 0x93c12b8990931f 0x63c37e8526942f 0x5c400846fd8a72)) (q (w 0x2866038813e82e3 0xbd250dc4fb0bc5 0x8b42e44a1d84d2 0x288617b8630943f) (w 0x12ea511c4590c55 0x3f43d44a25889e 0x63c4004a2790a6 0xa8415182591112))) (q (q (w 0xc8c352864f0d16 0x1d9411987f08c9f 0xa92514c9fd0b3a 0x141a456c18f115a) (w 0x138442545078a2a 0x28b627087f09457 0xd5a517c0b501c9 0x2564279435786e2)) (q (w 0x28c620284f692b3 0x12fa519c6f30e4d 0x178251ac4d3073a 0x10ac25e8a3788b6) (w 0x156424886169473 0x185c0e2861a9477 0xa844958322838b 0xf2c1e8809a9257))))))) (q (q (q (q (q (q (w 0x80e10188ce947b 0x28fe26083c50979 0x183a520c2690bcd 0x13ca462c637118a) (w 0x1b843a64a43918e 0x291e31b84ab148b 0x29261c2838d0d61 0x12f425d80510755)) (q (w 0x24a6494831e9497 0x1762526c11b05dd 0xbd2527c56d05ba 0x15f608d84c10afa) (w 0xfdc1ef896509e1 0x119c4a184f694a3 0x107420986b09287 0xa4414b82ec94a7))) (q (q (w 0x122445e861094ab 0x7401b48bd8a72 0x233a00ec09f013a 0x13ca52bc41504a2) (w 0x1bc248cc4ad1232 0x9a42f146f19466 0x14ec20085b89467 0x296e085813e94b3)) (q (w 0xa8252ec141063d 0x5443af48ed91da 0x298617b82f094bf 0x16e2531c2f50fd9) (w 0x5243cf4a6587ee 0x514083879e94cf 0x29ae0f38a1c94d3 0x13ca536c3f509ed)))) (q (q (q (w 0x1d4c36c4a6f8912 0xd1c23387538c6e 0x1d363a6863694e3 0x29ce264830d0f3d) (w 0xcba53ac4c30c5e 0x1ef431d46bb8d76 0x1c0231dc7eb000a 0x14e42928637126a)) (q (w 0x3543bf47018ffe 0x1a2e461868a926b 0x1d263a488c309e1 0x23ea36cc6f30db1) (w 0x19343aa48c383ce 0x29e631b82e514ef 0x1a4a53dc141027d 0x9423846938d5e))) (q (q (w 0x29fe0a78a4294fb 0x2a062fc856f0bc1 0x11c2541c2ed0fd9 0x11cc542ca7d06b2) (w 0x2a2603f875e950f 0x69a545c3f70b79 0xcf2546c2af0046 0x1fe45408a8f8b1a)) (q (w 0x113c2298a129503 0x2a043fc858d067a 0x16e450084629523 0x1fc2500c3f7068e) (w 0x25f45008a938b46 0x163419e84290fe6 0x1ffc54888030a72 0x2a0420885810ff2))))) (q (q (q (q (w 0x28062c584dd0ff6 0x28043fa842b151d 0x18da500c7f91502 0x1ba439b48dd91ba) (w 0x2a0619785ef0d72 0x182c30883fd050a 0x1c7c39e8a590b72 0x14e42924a8f8a72)) (q (w 0x2a5636b84649523 0x98c2f14a978dda 0x1ad41974a998bee 0x28062d08a008d6b) (w 0x178254dc54d0c2d 0x17cc3154a9d8be6 0x1ef63de898a953f 0xcba4c5c1bb0ab5))) (q (q (w 0x13ec2f046b98d72 0x2a8e261862a9543 0x161a552c0cf093d 0x6bc2a54aa783fe) (w 0x2a220d7c5250a56 0x1d2431b4a8982a2 0x27de4fb832e8e93 0x1b8a554c4970c35)) (q (w 0x47c26046e38de6 0x29de53b86369557 0x1fea556c8d70ffd 0x2ab43fd47018e02) (w 0x2abe26e87f4955b 0x24d253bca7705c1 0x13d249ac9a7058a 0x291425649a7918e)))) (q (q (q (w 0xd1c1ee4a458c6e 0x2ace1a388a09563 0x1fb255ac2b70645 0x5b42834ab785c6) (w 0x9d60b582748a0f 0x18020d2c1670349 0x5b428546018a36 0x9ce0b582728a17)) (q (w 0x7aa0f4c16903d1 0x5a40f641eb82d2 0x9de0b5827683db 0x9ba138c16b04e1) (w 0x5a40f7426f82d6 0x165e28c859683df 0x157a2adc5170ab5 0x145c2ae455f8a2e))) (q (q (w 0x236e0b588da8abb 0x28224fdc08313f5 0x146c4e64a098a36 0x263e0b6898e939b) (w 0x151a0eec16103b9 0x144c2f745478a1e 0xd4619283508bdf 0xe4a1cac3270729)) (q (w 0x5840ef4393864e 0x1526287854883bf 0x17c22a5c50f0a95 0x57c0ca45f18a26) (w 0x16262888588832b 0x1092211c3290845 0x5840ed44258652 0x65e0af819683b7)))))) (q (q (q (q (q (w 0x14021a7c325069d 0x59427f450182ca 0x140e0b2850289ff 0x1a5212fc16304bd) (w 0x5844c946958fce 0x250e26f89429327 0x294a524c3271491 0x137448c4a538652)) (q (w 0x295e1948a569233 0xa320c6410005 0x18f400146438c86 0xe31f80028c7b) (w 0x5ba055c65f0155 0x19b40b7463f8cd6 0x19ae337816e8cbf 0x5ba336c67102dd))) (q (q (w 0x1acc197416f8ce6 0xcbe35b832e8cdf 0x18da338c7550c6d 0x1d0433146378ea2) (w 0x19a637986688cc7 0x2aa32ec6af0cb9 0x1d0c37b40ab8d5e 0x1abe3a186bc8ce7)) (q (w 0x19da329c7430ca5 0x1d0c33c46778e86 0x18f63a2863c8cf3 0x19ba32fc7450cbd) (w 0x1cec335466f8e8a 0x1ace39d86b48cd7 0x19b2001c71d0005 0x1c74197466d8e3a)))) (q (q (q (w 0x19463748650865f 0x1b0232bc6e90cad 0x1ba432046b58dd2 0x1ade37486b88c83) (w 0x190a34bc6a30d2d 0x59c00846438d46 0x5d60ba801082cf 0x420b6c16d0021)) (q (w 0x5a4008415d82ba 0x5ae0b5801082d3 0x420b9c1730021 0x1f6400846a38fa6) (w 0x1af63f280108d73 0x42360c7e10021 0x1fa400846e98f3a 0x1bde3ee80108de7))) (q (q (w 0x60a008c75d0021 0x340c140098012 0x3e0078182801b 0x13fa0c1c32b0a01) (w 0xcac28144ff8656 0x60e28681828a03 0x140227fc50d09fd 0x145428545018a1a)) (q (w 0x142e28a898e8a07 0x295a38ec4e114a1 0xe2c558473b82c6 0x1d0e15488da8e83) (w 0x1d16006800902d5 0x233a3a8c2fd063d 0x7b229fc53f0a82 0x81c0f64755809e))))) (q (q (q (q (w 0x2e43aec2f505de 0x2304352479d8016 0x1f6632485bc8fa7 0xa823eec39f097d) (w 0x114451b47e18d26 0x178c22985e68fcb 0x18e407f81da8fd3 0xefc35b894d0cf6)) (q (w 0xf41a4834103f2 0x159c2b684ab0962 0x1c3c37183df07ba 0x1fdc31b88eb0d96) (w 0x76e1c587bb0fde 0x18bc33dc2150b2d 0x28de08482ee931f 0x29461a483410d61))) (q (q (w 0x295e06e80d702d9 0x10da558c0b5086d 0x13ec2f34ab98176 0x2af602581ec9577) (w 0x19123ecc7d90641 0x1f4c1914abf8366 0xc8c45c86109583 0x3c00489749173)) (q (w 0x10442f24ac3801a 0x104455d4ac5849a 0x93450d4abb849a 0x2b1e20884bc9437) (w 0x18ba564c7d3063d 0x16042dc4acb861a 0x17a42e94acd8c56 0x2b4635b8704959f)))) (q (q (q (w 0x197e32f87030a8d 0x25d2569c11b097d 0x25d256aca7d0162 0x18aa56bc119022a) (w 0x2b6e2fe8ad9931e 0x16fa56ec5fd0c55 0x180256fc3230c92 0x9341774ae1852e)) (q (w 0x2b843184ae381f2 0x280433d4ae18c56 0x17e42618aa30c5e 0x1d24572c7f9067a) (w 0x2b9e3ff83f71002 0xf7c1a4803d14a5 0xe2c0ed856d1142 0x1c2c1fb87bb0fee))) (q (q (w 0x76e47586cd0e9a 0x76c574c5a10ff9 0x1adc37c81db8306 0x182c2788543098a) (w 0x1d3c47588b71222 0x200c3f787f70fe6 0x2bae28e87f107ee 0x6433786bf06a1)) (q (w 0x182c45083df0a86 0x1d3c47588b70d9a 0x6fc04c4aed87ee 0xebc026800d013a) (w 0x18c41ea85fb0622 0x2bb20dfc05f0c56 0x1ffc3f787f7098a 0x200c556851d0762)))))))) (q (q (q (q (q (q (q (w 0xebe3fa838b08be 0x1b4c1a8832d0849 0xec05386430d86 0x228425584af0032) (w 0x1c7437586c90dbe 0x1fbc1c583af09e2 0x2b9c3ff83f70f76 0x200c556851d0fea)) (q (w 0x2ab45758ae908be 0x2b9c1d887ff1006 0xf7a196c7f10fea 0x27f41c5809d00ce) (w 0xf342de87fd045a 0x2a8c2c083d30b1a 0x1b34488871f09e2 0x1ffc1fb88eb1182))) (q (q (w 0xebe2088470813b 0x2b9c19685e90139 0x1d7a196c7f50fe2 0x1d041f883f9037e) (w 0x13243cf859b0ff6 0x1fd43f887f90986 0xf8a0dfc5910ffa 0x1fec1a3813f00ce)) (q (w 0x6fc25780f90b36 0x1d3437087f50716 0x1fc43fe88eb0d9a 0x60c1a28462837f) (w 0x5bc33984110d6e 0x13ec15f863f0bc2 0x1fb42b5856703a2 0x131c5518a750b02)))) (q (q (q (w 0x20043dd87ef0fee 0x141c28e85468da7 0x104433785e10e06 0x13c4255836707e6) (w 0xcf421f85f90da6 0x244430581b5037e 0x1b5c45b86e10e16 0x1d3c3a688eb118a)) (q (w 0x1fdc3fc87fd0716 0x20043fa87f10fde 0x1fcc40185990b5e 0x118c07f8a50837f) (w 0x1784126841105c2 0xcf40ec84fb0fd2 0x1fb417b856b0ace 0x29d431785810b22))) (q (q (w 0x130c263844d1546 0x1eec3f787f70ff2 0x1622369c38b0bd2 0x1c762b6856703f2) (w 0x178435984fb0e2e 0x104420983f507e6 0x244436984ab09e2 0x193436b86e10e16)) (q (w 0x19c43a7874d11d6 0x16bc3f787f70716 0x16643fe46d38bd2 0x1fcc0df86d315cf) (w 0x6fe40087f50fe2 0x2b0a369c9351189 0x5244ac4ac38ff2 0x10964fb842495d7))))) (q (q (q (q (w 0x17824fbc6d31005 0xcf4214859b0a0e 0x130c55189c70b22 0xe2c25549c78ff2) (w 0x1b8454287fd0822 0x271c2cd874d0b32 0x166c28349c78fe2 0x27dc2f489c695df)) (q (w 0x20043fa832d037e 0x130c5398630865b 0x27de54a874e938f 0x2a563f98a738836) (w 0x13c2523c38b148d 0x244423184ab07b2 0x1d3447586d70dc2 0x641a84af18e9e))) (q (q (w 0xfdc1ef88a106a3 0xbdc0f982e295e7 0x29d4317816f0fda 0x1eec3fb85e90bda) (w 0x128c2e94af58986 0xe2c25384ff15ea 0x1adc35f86f915e6 0x14e42a285430cde)) (q (w 0x1fbc3fb85b90b7a 0x19341fb84c5098e 0x1b343a7872d0ce2 0x2bd6460871f11d6) (w 0x160457bc9c50da5 0x130c22f880315ea 0x2bee2cd87fa95f3 0xe2c2c0856709fa)))) (q (q (q (w 0x130c57b880295fb 0x162c57e87fc95ef 0x1d343858af715ff 0x2a543f88af90ffe) (w 0x1d261fb874895ef 0x231430581b50a8d 0x1d3c45b84fd0b9a 0x1acc38187170e3a)) (q (w 0xe2c52384170cde 0xfcc573874d0e16 0x23ac48884f107ea 0x1ffc2a3c7ef0fee) (w 0x1fc457b88030e92 0xe2c27e85668e3b 0x2b9e2c0858b0ffa 0xcb63fa871d0659))) (q (q (w 0x18c417b8935063d 0xd4238ec4c31006 0x159c1ef83dd09fa 0x1ffc2c587fd0716) (w 0x1b3438e858115ea 0x1d3447586ad0e16 0x19bc35f88030ce2 0x1fdc26384eb09d2)) (q (w 0x11e4242897d0fde 0x1b0a57bc8030902 0x108401d80190c86 0x12bc45083df15e6) (w 0x1dfa361c3f70956 0x2c062448af9819e 0x2c0e26b84d90679 0x200c582cb0112f9)))))) (q (q (q (q (q (w 0x228428f85b8960f 0x1b3438f856715e6 0x1d3447588c10e16 0xcb6583832c9613) (w 0x2c2e3ff84730e91 0x2a52586c6450e35 0x200c2398af508be 0x2b8257ac7f10ffe)) (q (w 0x2bd42c08aa308b2 0x2bb257ac4c30b96 0x230404e8a8f0bd2 0xe2c3ff87ef0fee) (w 0x200c2c08a010ffa 0x2ba2547c80108be 0x1fdc5768ae98716 0x147426284c70fde))) (q (q (w 0x2a3c55185e9155a 0x2b9419b849b08be 0x131c2628af51002 0x1fc440187ff1616) (w 0x1c2c57e4a8f88e6 0x2b962c587fd0e9a 0x288a2a3c5af0a8d 0x151c4014a2388ae)) (q (w 0x2a842b34aed88e6 0x113c1c5874d0e16 0x16443fe833d0bf2 0x2a863fc85811402) (w 0x288c24f80cf0935 0x1fc457688011542 0x2a863fa832d151e 0x172c5728a2315c1)))) (q (q (q (w 0xb14384856695cb 0x17843bf84fb029e 0xbdc0df87f9091e 0xe2c2fc844f0c5e) (w 0x28042c887fd067a 0x1fc440187f90b02 0x6fe40084730fea 0x288c2f486d30935)) (q (w 0x130c57281bf1546 0xcb42398a8f1542 0x6fe3fa87f11006 0xd42196ca4f0961) (w 0x19bc1ef83dd0d7e 0x1dfa369c48509d2 0x53c18f4709829e 0x106c25186d29403))) (q (q (w 0x17b415f85d3118a 0x1adc37c816f09fe 0x14e42a285430476 0x1b341fb85b90b7a) (w 0x25ec3a7872d11d6 0x293e26284c70c6e 0x2a3e25083d7037d 0x1dfc0ac889d11f1)) (q (w 0x13dc26484890f3e 0xeba550c14109ea 0x2c143a44ae5867e 0x2bd657b8aed9006) (w 0x172c5708581149d 0x24445508a8f0666 0x130c1fb88c111d6 0x1fbc3dd880315da))))) (q (q (q (q (w 0x6ac0b74a4f8fee 0x22fc29385bf0bda 0x2bcc2c2853909fa 0x22dc37f83f71612) (w 0x2bde31b897b0e9e 0x2bdc57ec41b08c9 0x1afc57a8a4f0716 0x131c262866f0d6e)) (q (w 0x2a84547835d15da 0x230436686d91222 0x1fbc3fb83f711d6 0x10ea527c8030f76) (w 0x151a547c471016a 0x293c3ff8803160e 0x2bd60a78af88a8f 0x2b9c3fe838b0da5))) (q (q (w 0x131c3f787f70b16 0x25f2369c479098a 0x1c2c36984eb0e3a 0x19c43a686cd0d5a) (w 0x1ffc2a3880311d6 0x114c54246d3949e 0x277431583331446 0xf5c3fc8aff0b36)) (q (w 0x2bf43f9471d8b96 0x1b64385871d15cf 0x151c26188eb0e9a 0x151e3698a4f0ffe) (w 0xf72369c22d0645 0x290a1a8c3df06a2 0x293e583871d95ea 0x119a57bca710ff5)))) (q (q (q (w 0xd1c0c14aff8692 0xec02083e30ada 0x253437c8aff0c72 0x13c41fa83f30d6e) (w 0x1c2c3668911095e 0x1d3447586d70dc2 0x16643fe838b0e9e 0x1fcc578841d0826)) (q (w 0x1eec3f787f7149e 0x2bb43ff8b070a8e 0x2bb6116896e949f 0x117c3fd8ae906a1) (w 0x19bc35f87ff07ee 0x17ba574c7ef0fee 0x22fc578c611050a 0xcbc39a8ae90a72))) (q (q (w 0x244455081bf06ba 0x23ac46088b70d9a 0x1fdc3ff83f70e9e 0x128440183d70fde) (w 0x151c52784c5098e 0x10a42f041bf960e 0x2ba62cd81be9543 0x182a550c5f91541)) (q (w 0xa2418f4af195e2 0x19c435688c50bde 0x147c1ee84ed126a 0xd74197873515e2) (w 0xe2c2b38aa1067a 0x162c2c887fd0a0e 0x1fbc3fb87f90b02 0x22dc26284c71002))))))) (q (q (q (q (q (q (w 0x1b343a6870b0e9e 0x200a584c7fb11d6 0xfc450f4935926a 0x17a449a88c49617) (w 0x6fc5748b091546 0x2c1c2a38a4f1006 0x118c25188a0837f 0x1be40ed87fa926b)) (q (w 0xd1c3f787f70d6e 0x1b5c36689350682 0x1314263874f11d6 0x1be657d87fe83b7) (w 0x2c1c0df87f303b6 0x1ff249ac547149e 0x2ba62c0858b0ad6 0x18c44e382f7156d))) (q (q (w 0xfd4529803d15d2 0x129457f83dd07c6 0x1c2c36684630946 0x1d34475864d0dae) (w 0x24d41a386710e9e 0x6fc3f981db0ffe 0x131c26187bb0fee 0x6fe5838547149e)) (q (w 0x76e13185fb0bc5 0x98e1dc83b507b9 0x2b8419b85991495 0x25f453887f28a8f) (w 0x293e1a08466926b 0x2ade26786e70d66 0xeaa49ac93515f5 0xfd435b4ae9878e)))) (q (q (q (w 0x18ac2298ae095f7 0x2d44ba45478a8e 0x12fc0268077160f 0x16f2584c13f097a) (w 0x2c461df8b0f8636 0x1fbc3fb8149156e 0x52455b4b1387ee 0x2b0a55bc7ef0fee)) (q (w 0x10442324b15861e 0x159c2e68464962f 0x231455b83bf076a 0x1c2c3a786d71626) (w 0x13dc31b897b0e9a 0x17361fb88eb1222 0x133e35986e7099d 0x1fdc373c1491622))) (q (q (w 0x5242674ab78fde 0x1782588c7ef0fee 0x2c662328b138822 0xefc1da856709f6) (w 0x2adc46285e91622 0x1ff42e68801149e 0x1d3c36b87fb0b42 0x18dc4bd874d0e16)) (q (w 0xfdc475891109ee 0x1fcc4be89350ffe 0x119a2e6c1bf1006 0x1fcc2e68935868e) (w 0x17363a786d712fa 0x1b5c2e6844308c9 0x17363f9897d0e9e 0x17542e980a90845))))) (q (q (q (q (w 0xf7401f83948847 0x37c56b439587c2 0x159c1c184bf149f 0x1ff42cd87fb09fa) (w 0xf5c2a385810b16 0x1d3438585cd0986 0x151e2e581bf0fea 0x231430585430dcd)) (q (w 0x1d3c45b87ef0fee 0x244427b863712f6 0x1ad41a846e791d6 0xed411d816f0a72) (w 0x15142a18149099e 0x27142c085b90b7a 0x1fbc3fb86e70bda 0x25ec36684c30f76))) (q (q (w 0x24441fb84f70c6e 0x160458746e791d6 0x1b9c21f899515c2 0x151c3ff83f709ee) (w 0x117c26188030b96 0x24443a788b70b9a 0x6fc31b897b11d6 0x1b9e085879e8a8f)) (q (w 0x12ec25e80510f79 0x130c2a38801085a 0x2c040df87f50b9a 0x2a9a0dfc5cd1006) (w 0x151e2dc85bf077e 0xed42b345cd8a72 0x191438349c5877e 0x24d43a486f8956f)))) (q (q (q (w 0x6fc3f9874f0dae 0x24d60a486e68df3 0x1c72587c35508e1 0x13ca0dfc6f9037e) (w 0x2c4618f86f99226 0x6fe4018b05037d 0xf7a58dc355127d 0xbba58ec0670706)) (q (w 0x13ca58fc5e50c4e 0xbf45754a97952e 0x2c86147827295d7 0x2c9617a8b2385e2) (w 0x2c9e1fb85990ffd 0x178a594c24d0541 0x4ca2fdc5fb04ca 0x43c1784b2b861a))) (q (q (w 0x10e2597c1e7165b 0x118a598c4bf0172 0x10442314b33868e 0x1e7605d879c966b) (w 0x175a59bc23b02dd 0xeac25f4b398822 0x10e400580b91677 0x9a41574b3d9496)) (q (w 0x2d061858ac2967f 0x2d0e4628723063d 0x2c1a5a2c6450e71 0x12f425f83a70196) (w 0x53c3cf877f0216 0xac418f4b078292 0x2d2606f8974968f 0x5343af4b4b874e)))))) (q (q (q (q (q (w 0x4fc3de877f00e2 0x24160a087f3120a 0xe561ca86c51299 0x2acc23b8347076a) (w 0x2d2a362c44707ee 0x293c25e84bf085e 0x13d427b86c50fe6 0x24442cc87ff07ee)) (q (w 0x1fec31b88eb0d96 0x1fd43f787f70b42 0x1b163fa8b070ac2 0x13d2527c3f7134d) (w 0x23ac4888b270292 0x1b1426184d50f3e 0x2b442a446c58fea 0x42c0aa8b08960f))) (q (q (w 0x2d2e2c8862a9613 0x175420885e91496 0xe0c4ea4b4d8bb2 0x275625e84bf0822) (w 0x1fb431dc2590c75 0x2d344ea811b15ae 0x1d3c3a6872d0e16 0x1ffc2cd87fb09fa)) (q (w 0x2d363fe83d707ee 0x133c44e85830b79 0x1fbc3fb81231612 0x3c430d4b098fea) (w 0x117c23d89e50efe 0x13344a686af15e6 0x4fc05a8b090f3e 0x22841ef836100ce)))) (q (q (q (w 0x1fdc25e84bf0706 0x111c239851d0fde 0x2bce3fa859b0ffe 0x16f40d98369119d) (w 0xbfc31885810b72 0x96417082f70602 0x1e7c26680dd0fd6 0x46c56b810b0fda)) (q (w 0x166c3ff8af301f2 0x244427a84f7088e 0x23ac34d86cb12f6 0x1fbc3fb874d0c6e) (w 0x6fc3fa88010f76 0xb8439185d485ff 0x46c56b87ed0c76 0x1a6c38589d501f2))) (q (q (w 0x13f43a7874d0e5a 0x20045a682ff0ff6 0x4fa17fc7f50ffa 0xfdc49a84bf163a) (w 0x18dc365859b0ffe 0x24d44ea43018282 0x1d3c3a6872d0e16 0xbfc18087fb09fa)) (q (w 0x1b143fe87f51002 0xac436985c885ff 0x155430b861f0c46 0xfc41fb84730ffe) (w 0x6fc26184f51486 0x19c435688eb1222 0x24fc26a879f0292 0xbfe3fa87f905fe))))) (q (q (q (q (w 0xc06248848d0679 0x1fb20f4c04f03d1 0x125c19e463b84b2 0xf2c45346c58932) (w 0x2cc425d46d388ae 0x229e1498ac28e47 0x187c2ff82d31585 0x1dfc2a385370c2e)) (q (w 0x13dc223847b08ee 0x24d63f787f709ea 0x69256bc1b3160d 0x14d401181b90556) (w 0x14dc3098acc8557 0x17fc1648618959b 0x2c1e22186ba95e7 0x18ba155c2ab0c3d))) (q (q (w 0x15fa584c5ff0612 0x28d42c6863105d6 0x2dc13942eb873a 0x142258ec2ed05e2) (w 0x2d361758b318b42 0x174a5a7c3830e45 0x22825a8c74f0e5a 0x10442548471067e)) (q (w 0x2d56164861a96a7 0x2d5e2c783110c61 0x2c5631781c51629 0x187c57982cd1585) (w 0x16042c785b90a6e 0x2d6e166861e96b3 0xd1c2344b5d8aa2 0x26ec2ea4b5f8836)))) (q (q (q (w 0x8ec18f816f04fa 0xac4169877f029e 0x1fac35b85370c3e 0x2d6452c85bd0b72) (w 0x1eec3f787f70b02 0x26ee2cc87ff0352 0x129c33c81dd05c5 0x226c4508715071a)) (q (w 0x14dc2a385b90686 0xc84158823b0c3e 0x131c3f787f7063e 0xbdc57a83f7098a) (w 0x26ec4e386310fda 0x2b0c2cc87ff07ee 0x1fcc58a85e90bfe 0x13243cf8b5716be))) (q (q (w 0x158426184c7098a 0x230438f86a5037e 0x245c47586d90d9a 0x1d3434d874f0e5a) (w 0x16843fd880105fe 0x23ac36c8b5e83bb 0x13d22a3c80105fe 0x1ffc1fb86eb15ea)) (q (w 0x7742a387f30b32 0x7762d087fb1182 0x2b0a2a3c3830afd 0x18c44ddc30f0622) (w 0x2bd626184c90f3e 0x1d2420d83610d85 0x16e42c08af5148e 0x15443ff83f71142))))))))) (q (q (q (q (q (q (q (q (w 0x1eec3f7851d0a9a 0x1c7c29b838b037e 0x23ac37186cd1182 0x200417f81dd0ffa) (w 0x76421086428d87 0x271c35d87ed065a 0x1fbc3fb84c7098a 0x159c2c0856d0f76)) (q (w 0xcb41d78a46865b 0xd1c1a583430fe6 0x1fec27e8525067e 0x1bfc396870b0d86) (w 0x23ac3a7874d0dc6 0x7743fe838b1002 0x12aa361c53705fe 0x2b5a58ac4af16a6))) (q (q (w 0x22842de85b906c6 0x16042cd87ff07ee 0x147430187ef0fee 0x2bd40dc853495af) (w 0x166c3ff88a1067e 0x1314263861f15ae 0x2bd6500877e95af 0xb6c12c87eb059e)) (q (w 0x187c2f482b10baa 0x16044e387ed0c2e 0x1fec27e85670ada 0x1b34396870b15ae) (w 0x1d3c3a686a50e3e 0x140c40088c111d6 0xbfc0ee87fd0716 0x1ffa4e3c6c3037e)))) (q (q (q (w 0x1fcc58a8ad78b36 0x291c36686e30836 0x1ff41c5880111d6 0x2c564e382ff03ba) (w 0x175412682dd14c5 0x3e40e586170bd2 0x1cb438584af0ada 0x23ac3a7874d0dc6)) (q (w 0x271c58a87fb09fa 0xe2c40081bf0d86 0x77617f81dd0ffa 0x13243cf89bb0c5d) (w 0x2d5c3cf42dd8986 0x2b9a361c4c30992 0x23ac36c81dd08e6 0x13da4e3c80105fe))) (q (q (w 0x1ffc1fb8a63829e 0x271c24a877f0b36 0x77423988c10dd6 0x1b6423249c7837e) (w 0x2c5620d8b3295cf 0x23043758b2714c5 0x2c543f984950efe 0x271c3fd88eb0db2)) (q (w 0x6fc40082ff08e6 0x29fc3bf4b2783ba 0x2c543f98b33892a 0x271c3fd88eb0db2) (w 0x77440082ff08e6 0xd0c19641dd837e 0x2d4e27e838b0696 0x14ac1fa80170659))))) (q (q (q (q (w 0x7745a983dd07c6 0x2c9c3fe838b09fa 0x1b8c37f872d0e16 0x23ac3a7874d0d9a) (w 0x200417f89c70ff6 0xbfe3a98b1483bb 0x2a7a4e3c5f716a9 0x91c2e44b27927e)) (q (w 0x2a8c2c885ac96a7 0x2d5610a862e9547 0x299a5acc5810c59 0xf1c25d4a679376) (w 0x134c54f43c7879e 0x2d7e2168301078e 0x1c9c0a4891109ed 0x26ec1fb8acd0f3e))) (q (q (w 0x11cc2a685510ffe 0x2b361e5833c8e4f 0xb3c3bf847b14c5 0x2d8613482ee94c7) (w 0x2bde23985a115ed 0x141c1a38b350bc1 0x9942f24b358ff6 0x5145214b638bee)) (q (w 0x2a7c26184d90f3e 0xc0424a858d0efe 0x7740df84730ff2 0x2d9457b87f296cb) (w 0x1ffc16e874895ef 0x17cc239854d0aa2 0x2b5a5b2c1dd037e 0x297256bc4730e92)))) (q (q (q (w 0x166c317809d05ee 0x18641588ad70986 0x6fc2f9847316ca 0x27646086a503ba) (w 0x17842088aa3148d 0x1fe4180809d0a0e 0x7740df85f307ae 0x2bd204ecaf70ffa)) (q (w 0xb7431782d305ee 0x18641588ad70986 0x7740df85f316ca 0x1fcc59a88c10d4a) (w 0x11cc47586d9013a 0x2bdc0ee81bf0be6 0xb7608d82f0813b 0x1b541508ac508c9))) (q (q (w 0x53c18f86a5124e 0xb4c166877f0fd6 0x186415882931586 0x18bc17b82150e4e) (w 0x11cc56b84c3153e 0x1fd45af87f30be6 0x1fe40df81dd013a 0x10443a984628e4f)) (q (w 0x1fec28383470bc2 0x1fd45af87f30e4e 0x11cc2f98af7013a 0x2760df81dd0ff2) (w 0x1c2656182d10e11 0x5243cf8111027d 0x299c5ac47278282 0x1bac38f84f50b72)))))) (q (q (q (q (q (w 0x18b418684da94bb 0x2972551c5f3153e 0x14dc0e283f71182 0x77404e85f30c2e) (w 0x164c3164ac3837e 0x2bd61498b4095af 0x1ff42838b13148d 0x185c56187ff0a9a)) (q (w 0x6fc0ee809d0be6 0xcf42c88a9e95ef 0x1fd2589c42b127e 0x141c2f08b1315ee) (w 0x1ffc2a685550b32 0x17cc30b87f91586 0x15360df81dd013a 0x2a7c3178215114d))) (q (q (w 0x71430d854d0986 0x6fc0ee809d0be6 0x178455c85e2813b 0x1fc0aa813e837f) (w 0x3e407e879f03bb 0x229e084879e8a9b 0x24120e0c1c10ab5 0x1ef2373c1450dce)) (q (w 0x4fa482c90514d2 0x1e7c3af810b00fe 0x29a60a08145029a 0x2412549c09d1525) (w 0x11cc599490588be 0x2a562398801152a 0x12543bf86e71485 0x1c8a55cc47308be)))) (q (q (q (w 0x24fc19e8ac3872e 0x290a57bc499092e 0x11cc04e87f114d2 0x1fd455c8af70efe) (w 0x2743f887f9152a 0xccc2fe8a1294d3 0x64e0c987ea952b 0x13d42dbc5b70645)) (q (w 0x1c7424589051573 0xac420b866f0dba 0xec42f4861f0ba6 0xcf450985370a76) (w 0x2a3c19f83530a4a 0x1fec3ff84fd152a 0x168c2d3859d0ffa 0x1a9437586ff0e5a))) (q (q (w 0x1fdc3fc88c10e9e 0x180c04e87f10fde 0x2bde22f88010942 0x2bda599c4530679) (w 0x1d44ba4af794d2 0xd34292407b80f6 0x29430b86390a6e 0x13f42e985d90bd2)) (q (w 0x176413f85f0966b 0x2cd44a6427f8ba6 0x169c3fe87fb0712 0x12ac25680430b46) (w 0x11d437186ff0e5a 0x29cc475874f08ee 0x1fc43dd87ef0fee 0xe26400841b013a))))) (q (q (q (q (w 0x29ce0a08a89027d 0x9640a488a70fd9 0x17a430d8a630fd6 0x229e2e985d914e6) (w 0x1fca539c2b10645 0xe265348af70712 0xcf257bc47b08c9 0xcdc5614adb95b6)) (q (w 0x2742d387f09587 0x13d43738af8966b 0xe8c3de46e78fe6 0x11c4217807b07de) (w 0x2743f88525067e 0x1ef63a786ff0fe6 0x174c20889db08e1 0x185c2b385e90706))) (q (q (w 0x1d7c3de85370b62 0xfc42ce87ff080a 0x1bac396870b0dce 0x13f4460874f0e9a) (w 0x1fe43f985a30ffa 0x20043fa809d0fe2 0x1ef631186168dcf 0x276e49f8add0679)) (q (w 0x16d417b8a670641 0x16043528a5d0c5a 0x10140a384f495bb 0x13543cf807f0ebe) (w 0x2743f8872307de 0xcfc46086eb08be 0x2b764608adc95f3 0xabc3f5818b0e75)))) (q (q (q (w 0x18542e985d5049a 0x16142ac8add0bd2 0xe5c2b3833d0b06 0xd140c28af90706) (w 0x1fe429b85250a4e 0x13f404e87f10fee 0x1c2c3a7872d0dfe 0x2ae256ec8010e9a)) (q (w 0xac446086eb0d4a 0x1354292879f0292 0x1bfc22f872315f2 0x299c5414ab98e9e) (w 0x118431c8a4303b2 0x72c3dd87ef069a 0x1cec53187ea83b3 0x764292853d0b62))) (q (q (w 0x16141ae81c3129a 0x15b419e83810b06 0xe0c1cb83eb0ace 0x105420f824d1572) (w 0x187c2f485d30baa 0x1ffc54a8add0c2e 0x1fbc3fb87f90b3a 0x1bfc46086eb09fa)) (q (w 0x1d34385874f0e5a 0x1fec37385a30ffa 0x200404e87f10fea 0x2a24393863a83b3) (w 0x17a453185d50fd6 0x149429b86170c3e 0x13d427888a708c2 0x1bfc39681d907e2))))))) (q (q (q (q (q (q (w 0x13f4460874f0dd6 0x1fec37385a30ffa 0x1fc41c487f5166a 0x7665348801013a) (w 0x13ca1c0c6f10b79 0x1afc1a743898e7e 0x17ac293866f0036 0x2ab429c840107fa)) (q (w 0x1fbc3fb87ff0e02 0x1d3c37f87fb013a 0x2743f884f10b3a 0x1fec46086eb09fa) (w 0x200c580845f1006 0x7cc2b4463b9002 0x6b40b785850b76 0x17b430885270d6e))) (q (q (w 0x14e420083fd0bd6 0x1fbc3fb87ff155a 0x1cf438f84fd0f76 0x1c2c3a786ff1182) (w 0x1674373c7fb0e9a 0x1fc431d897d09e2 0x200c46086eb013a 0x1afa31dc8010ffa)) (q (w 0x2cd431d46bf8cde 0x136a0ecc1d91526 0x8fc322463b8666 0x62c29347278476) (w 0x173c15045418a82 0x1cee13d825e8b9f 0x18b403d82170131 0x1c24533837f0862)))) (q (q (q (w 0x185c0e28a130bc2 0x1d7c24a85070c36 0xfc4202877f0b4e 0x13cc2788141120a) (w 0x2743f887f9118e 0x200c54985f30ffe 0xf14503470983b2 0x12cc4c78a9e8e7f)) (q (w 0x27da453c5f3072e 0x2cd428385e10822 0x17cc54987090fe6 0x2c62384c1d91006) (w 0x2ab447585e90db2 0x1c743f985a30a0e 0x2743f88709166a 0x12ac3fa470983b2))) (q (q (w 0x1ec1f78383114e 0x297437184050ebe 0x2743f888c111d6 0x2ec20885f30ffe) (w 0xdcc1bc85e10bc6 0x2a4c59a8a130a0e 0x17cc30b81c50a6e 0x11cc0ec87f91006)) (q (w 0x6c1a7407b8e12 0x180c58241d98a4e 0x126a03dc70900f6 0x9ba24dc331066e) (w 0x9b417a4709851e 0x1fc42ce807a8e3b 0x2354308407b813a 0x231e2a78616914f))))) (q (q (q (q (w 0x13da46ac6b70e6d 0x263e2dc89058de2 0x14924fbc44f0875 0xcb42d885270036) (w 0x1b9c13f84a30ace 0x23ac37187fb09fa 0x1bfc3a6872b0e16 0x100435b87370e9e)) (q (w 0x13143f787f70ffe 0x1ff22d8c07b098e 0x1bac27b85b11526 0x200459a859d1182) (w 0x16c604e87f10fea 0x281e27484850b99 0x128c19680e10325 0xda430b85e90ba6))) (q (q (w 0x149429588030a6e 0x13f4239807b0e02 0x1cac38588eb0dc6 0x1fec3a786ff0e9a) (w 0x14e41d7827e8327 0x1cdc1a7801b0a4e 0xd844a686b70d5e 0x1fdc3ff8193067e)) (q (w 0x1ec26284c70fde 0x13f4239809d0fe6 0x1d3c37f874d0e56 0x1ff42d3859d0ff6) (w 0x2743f885b11526 0x22720c9c7f51002 0x1b8c19084b10a9a 0x1fc446088eb0d4a)))) (q (q (q (w 0xbdc190432d813a 0x227636c87308a9b 0x2b8252ec5e90bad 0x187a531c3370b22) (w 0x24d2533c55105a6 0x1ffc46086eb0e3e 0x1fc42b086c30b3a 0x9fa361c07b013a)) (q (w 0x1ff427e874d0e56 0x1cdc59a87fb0d86 0x11e44be84770d6e 0x106c2d8847309d2) (w 0x131c262819308be 0x1ec3f787f70fea 0x4544fd41939002 0x16d42a686308b63))) (q (q (w 0x12ec1c185670b02 0x153627e84c30822 0x1134361c8d504fd 0x1b9c200854d0ba6) (w 0x1c2c39584f7138a 0x23043a686a50dd6 0x16743fe87ff09fa 0x1ec3f787f70b46)) (q (w 0x1fec04e87f10326 0x2b522a6c801166a 0x76429246e792d2 0x1c04509880283b3) (w 0xfbc2f4833f06a6 0x1b9c20884b90ba6 0x1c0604e87f10ff2 0x14dc2d98a730c3d)))))) (q (q (q (q (q (w 0x9fc2b384610a4a 0x1adc39187370706 0x25f423c8477152a 0x1fbc3fb87f90fe6) (w 0x200427e87ff08e6 0xf3433d49358ff6 0x174c2f4862f0c56 0x24d437387010822)) (q (w 0x1bfc4e289d50b62 0x1d3c352870b0e56 0x1ff427e88c10e9a 0x11cc22385a30b3a) (w 0x64c59a87fb0a9a 0x130c04e87f11002 0xb3430c419380f6 0x2ab4401454d8aa2))) (q (q (w 0x7622d8c5e90be6 0x281c280871f1156 0x76629c848508f2 0x183433dc2bf0c89) (w 0x18ac4dd85e90352 0x16e42c085850c62 0x1d3c46088b70e3e 0x1eec3ff853903b2)) (q (w 0x64c2e584c3013a 0x1aec27484c90f3e 0x253435786730ff6 0x13143fb87ef090a) (w 0xb820ecc07b098e 0x1d34196869b094e 0xbdc3f68411049a 0x18bc53a85e10bc6)))) (q (q (q (w 0x141c03d81930986 0x764401432d8ffe 0xcb40c985f30b62 0x1fc42d185a70b3a) (w 0x18420ecc7f5013a 0x22dc35284f70b6e 0x23ac3a788c11222 0x12f40588b48865b)) (q (w 0x1ec261842d12d2 0x2743f881d90326 0x1b9e37885be8b6f 0xc4a380c4051462) (w 0x26ec1688af5042a 0x71430d877f0c5e 0x25f423d85f3153e 0x1fb23ddc7f308e6))) (q (q (w 0x247407c82e914ee 0xbdc10a824d0b2e 0x1fc4315862f0bc6 0x141c2ce85b1013a) (w 0x16dc59a87bb1526 0x2743f8819303b2 0x25d203dc07b0986 0x77408281070196)) (q (w 0x5243cf814f0efe 0x2743f8807b14be 0x27647d82ee80f7 0x11c20c9c64b05c5) (w 0xaba0ecc42d06a6 0x17fc30d45b1849a 0x18ac36986168b6f 0x1e7e32682e28c97))))) (q (q (q (q (w 0x1fb439982590fc1 0x104413982ef0ba6 0xdbc23880d9026e 0x28c23ddc7eb1002) (w 0x15a21c0c4050702 0x3f425647e18396 0x1fde23d87f28fdb 0x77e31f867903bd)) (q (w 0x1e822bec57d0bcd 0xbc233cc4c9061a 0x112c33a493583ca 0x49c0d881fd077a) (w 0x41449941298252 0xef60e5822483fb 0x1e02225c2c51035 0x250433ac489019e))) (q (q (w 0x41c0fe49699036 0x25f60f382f483fb 0x2c424ddc0a504bd 0x18fa503c489058a) (w 0x2baa52fc22f0462 0xaf418f4a698992 0x8c40b74a7385f2 0xa3c17a4a75845e)) (q (w 0x344994a8385e2 0x1912544c811001e 0x4441784a938586 0x2a260048a88955b) (w 0x2ae622c844f0bc1 0x18d256ac44f086d 0x2e425d4add8bd2 0x113c5584aeb897e)))) (q (q (q (w 0x2bd6261862e9563 0x2be608b81131265 0x2bc2580c96507bd 0x204454448d591aa) (w 0x2c1613682ee9513 0x22e611a85391171 0x27c0e3837f0039 0x8341088630803b)) (q (w 0x9942fb85e28423 0xbc405b82ec9623 0x4c410980609633 0x24fc25e4b35825e) (w 0x2d2631382f09683 0xa8a363c66b0d8d 0x17a415885d31312 0x5aa4c4c6170c3e))) (q (q (w 0x14aa5b2c0b30042 0x24e411249b99372 0x1a1e343822696cf 0xc825b4c2b71301) (w 0xadc4e848ff91fe 0xbd25b5c2fd13a3 0xadc4954b6d855a 0x2dbe49683229257)) (q (w 0x2b325b8c0b302d5 0x2dce26084bf08a2 0x179c2f0829104dd 0x24b6496831e96eb) (w 0x1d1a5bbc2fd056e 0x36409f80df0232 0x1d1a5bcc9bd1362 0x2040428b7b81b2)))))))) (q (q (q (q (q (q (q (w 0x179a5bec9bd16f2 0xa442f34b7f885a 0x179a5c0c42d0bc2 0x2e0e2168b8104de) (w 0x137c27080df1081 0x13545b587a6970b 0x33c3c38141097a 0x2e1406c87c90232)) (q (w 0x137c4208b7d1362 0xadc1504b7d89c2 0x10442ec87330d26 0x13f4067878716fa) (w 0x16a44f985a51456 0x1cce27084df1082 0x1cca5bec1e51649 0x4645be881f04b2))) (q (q (w 0x138442080d90f92 0x2e1414d89b109be 0x15f41d547339352 0x15f608d8a3f11f6) (w 0xbc428586270bc1 0x280c25e857d03ca 0x2e0a2bec42d0236 0xa6c5bd800b0a16)) (q (w 0x26c45c287330afa 0x15f626f84e11082 0x5040aa8b770f4d 0x270624489c08e67) (w 0x9344e8c2f713a1 0x26aa5bdc2f505e2 0x1384420857d01c2 0x2684496457d89be)))) (q (q (q (w 0x15f62d5857c925b 0xa925c2c2b716dd 0x1f424dcc4fd1372 0x26c25c3c0df01b2) (w 0x33c3c54b898b4e 0x2e2a5c6c14f1717 0x1eaa5c5c8f3056e 0x1e2c083882316ee)) (q (w 0x4fc0678b8712ba 0x2e2c06f8b8d0926 0x15f43fa88f3031e 0x23ca249cb8913de) (w 0x7541114b7781c2 0x2ddc249880c9713 0x257c4da449389ba 0x2da4347495f84b2))) (q (q (w 0x54406780e10efa 0x27ec00889230d72 0x21c03f808300ce 0x124c2d383ed1396) (w 0x96417a881e9247 0x280c49589a9049a 0x134025814f1452 0x1f24347878700e2)) (q (w 0x15f401080e1019e 0x1384491884101b2 0x1a3e09e849309be 0x1e24491c0d90ef9) (w 0xbf426a87a8936b 0xe8442d81d5133e 0x272e11984c1097a 0x256c0ea82fd1345))))) (q (q (q (q (w 0x4fc42d80f90236 0x26f434784930b46 0x51426f857d0fe6 0x28a626f869e9347) (w 0x28a44d18a5b0f51 0x1a3c24980cb0f12 0x46409f49a389be 0x3744d1880a9453)) (q (w 0x137c2498a29121a 0x257c35e49a38d1e 0x63c3e28b8303aa 0x1bdc35c80f90236) (w 0x5b42d185a7027e 0x38451489751266 0xd5419e495f81be 0x268c4af8b7896d3))) (q (q (w 0x257e34784930afa 0x1a3c4af8115027d 0x6244c844938926 0xf3c26d468f8322) (w 0x124a4afc62f0c5a 0xaec4e04991826e 0xc9435f834e9347 0x1afe11a8b84869f)) (q (w 0x160c24189f90ad9 0x20142de84f903aa 0xbbc4bd870f1222 0x174c139872f0e62) (w 0x185c2f485ff0c4e 0x130c40c880f100e 0x2034408893f06ba 0x14e437384f88e5f)))) (q (q (q (w 0x8dc397881b12d2 0xfc41bc840b0ec2 0x11ac23784fd07de 0x2064261893f0822) (w 0x205450184bf0982 0x1e042d180390746 0x36406780df1266 0x20443f584dd101a)) (q (w 0xf5c24981410afa 0x2622397c99101c2 0x1cac2eb473189fa 0x124c0a086be9383) (w 0x8dc37e49f9831e 0x102c4c487570f32 0x1e5c49f84fd06f2 0x63c4fc878f0f26))) (q (q (w 0xac43dd46fd87e2 0x187c2f485ff0c4e 0x1d7c4d188030c2e 0x24fc27e83790816) (w 0x1fe43bf88010ffa 0x33c0a0857d0dfa 0xfbc2d184c30926 0x1304208846b08de)) (q (w 0x3841d18a03097e 0x88a37ec72f1322 0x63c35f475f9272 0x124c0a0872f0d7f) (w 0x1fe626e878a8f77 0x1bf43fc87bb155d 0x1df237ec0cf0afa 0x37c37e89750d7e)))))) (q (q (q (q (q (w 0x5042be80d9019e 0xa7a37ec72f0926 0x169c439472f84b2 0xaec30f888a8f77) (w 0x50432747f98562 0x24aa327c7fb046e 0x50409582ef049a 0x1fe4327882902b6)) (q (w 0xde4205876f046e 0x11ac23783ef16e6 0xe8c50184bf0982 0x1ae440987fb0f22) (w 0x36406780df0b4e 0x264407084930afa 0x2ad2327c6fd0f76 0x169c4f747bb846a))) (q (q (w 0x21aa327c6fd0c9e 0x19f411146fd89ba 0x193c2ce86fc8cfb 0x13e434582a28dfb) (w 0x1cc444a88b30576 0xfbc1f88b7306f2 0x130c208846b08de 0x280c25f84c11126)) (q (w 0x1e54446818f0746 0x21ec44387ff0d82 0x169c067859d102e 0x168c07080d901be) (w 0x124c0a089910c9e 0x211a1bcc6fd0afa 0xa3c4e944f989c2 0x11cc1aa88988c9f)))) (q (q (q (w 0x17a422d860f067a 0x27d4150824d0bca 0x3844d584f9135a 0xde44d88a3f097a) (w 0x1872345c493026e 0xcf422d85e511b6 0xc0444c852f06aa 0x1c3434988b70d16)) (q (w 0x13ec283856d0e26 0x12f407084f91706 0x75416c8383147e 0xe9c515857d145a) (w 0x1d1c24981370982 0xde44d880d901be 0x1bf627087868d17 0x2d02386c2b10c35))) (q (q (w 0x124c09b89b106aa 0xde427c830108e2 0x27cc0c789b88e27 0xc04238833f0e26) (w 0x96427c857d145a 0xde407089ab1352 0x13e45a089b08e27 0x11cc4f1860e8e63)) (q (w 0x27cc398835508e2 0xb7c2c084fd05ee 0x1a6c39e856b0ada 0x1a4434689270e1e) (w 0x1c4c4d689f50542 0x75434589a904b2 0x3844d5857d145a 0xe9c5158383147e))))) (q (q (q (q (w 0x1d1c24981370982 0xde44d880d901be 0x1a2c5bd87c08d17 0x26c40a084c100a6) (w 0x3844d58493026e 0x1bf406c80df0e8e 0x18b2345c379019e 0x260a389c59b0b2e)) (q (w 0x186c2af4731831e 0x14d4389859b0662 0x28ac281873113e6 0xa440d282f103ce) (w 0x5e40be828f051a 0x15f4516824d04e6 0x3844d58493026e 0x104406c80df0e8e))) (q (q (w 0x10b44d4846f08d6 0x6961bc89b10d16 0x50449386a5063d 0x322afc2f70926) (w 0x14d449f83090aa6 0x27d42af82a3030a 0xb522a9c4f91362 0x157e30d81c50526)) (q (w 0x24b42a9818f13e5 0x28b424981410abe 0x189c17b89ab0afa 0x14c0f18503097e) (w 0x69417a82ef03ce 0x3842498137019e 0x11ac06c80df0e8e 0x26c4345842d08de)))) (q (q (q (w 0x9644e841a586f2 0x1bf40a089ab1352 0x153c15545538926 0x15ac2c08ae08557) (w 0x27d415086910e1e 0x75439889f30556 0xe9c19e8a2b0a06 0x28b425f8383073e)) (q (w 0x124c09b84f90afa 0x104406c80df0e8e 0x964213846f08d6 0x10b44d481a50f82) (w 0x3844d589b10d16 0x85c02a42ab86f2 0x166c4f9439f8416 0x28b451585970e62))) (q (q (w 0x96420884d30afa 0x3844d581a50f82 0x12cc1cf842d1352 0x1d1c4d8868b0556) (w 0x4dc06c837901be 0x1384399455f8926 0x27cc02a818f00ca 0xe7c2af85a10ae6)) (q (w 0x1bf42be8a2d0c5a 0x36406f87470aa6 0x17a425980cf026e 0x1cac2eb84d509a6) (w 0x124c4fa82a10d1a 0x6943e082590822 0x10b44d480e11356 0xaac1bc89b10d16))))))) (q (q (q (q (w 0x175c2f4870c80cb 0xe7e48b872d0542 0x63c30f854f13e5 0x28b415082a50562) (w 0x1eec3da45538afa 0x17a430b855516d6 0x154c346872b0bae 0xe7c35384d5127e)) (q (w 0x1f0412c82ab00ca 0x11ac21689a9034a 0x26c40a0868b0822 0x124c27c857d145a) (w 0x33c37e80e11356 0x196249813b06f2 0x4ee0e582f7133d 0x696032857d1249))) (q (q (w 0x114c05782990189 0x15c4e58633026a 0x42c0a984d50b02 0x196c3d4856b011e) (w 0x1a1417b82fd0e16 0x754112899f0cfe 0x5041c183a110b6 0x42c26a84be80af)) (q (w 0x7542d1885a815f 0x1ea414cc2fd133e 0x5044ad8057015e 0x19447989bd0926) (w 0x10140d2823709be 0x26044a9893a80af 0x3cc06680f11016 0x194249814102b6)))) (q (q (q (w 0x169c42c808d034a 0x12fc05a84d10872 0x46c4de80af0982 0x2832155c06511e6) (w 0x1a1c158869f0d8a 0x5040c789811276 0x8dc03288570926 0x35c4864379834a)) (q (w 0x169c42c439f81ba 0xe7c405837909f3 0x26f448e82ab0746 0x15c03288f30236) (w 0xa6202bc40509be 0x1944de84930282 0x26f214cc1a5046a 0xbd2155c0650b46))) (q (q (w 0x1a9412688bb077a 0xde611a87bb1256 0x9a4177813b05e9 0x2aac25f84510872) (w 0x202c06b839f0746 0xa64410811b06f2 0x5543c487a9046a 0x50402b876702ae)) (w 0x19447989bd0926 0x2bc4df034a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,70427603630808318149271692),(43,7584079886),(50,1761375),(61,11677712430),(78,8965964399367460831366),(85,15975249690491451768851),(87,14698496157),(148,212523165492200682788326650029407069528578917757329434),(174,80273610948643),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(186,99515601338502),(193,194621209362531),(201,1562782060006162458),(202,10846928735012546469894),(203,10847144912192706764806),(210,778286),(211,1035923583082487942),(215,7302553858654636807934968194465862),(223,9003105606939157643476),(224,1080992019110232241),(226,136905573990569),(236,8966104026902922125513),(237,133605830877365),(238,113809990828177),(239,2150183023526277184971203076702218),(244,837765199746654363),(245,1053944579064430763),(246,1053937981860438154),(247,1053944579064422538),(254,819741454247182390),(257,18112759891526742782501742838389424141),(264,14765400237),(303,282280554095039643588122443794),(305,12322848430735546228806),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,1089973376486105234),(315,1089973376620322962),(319,112443752355270242096283730),(341,1925215),(366,120409141239978),(373,8670987649120252567739),(383,34760417766588171598618703),(384,1121521666105204940),(406,4464621024278556901408),(407,14794739153262386675778),(423,247614002861602096447494873094),(424,6775131975356348764950071230414920),(427,977398780709625990),(448,34156139324219942154534929),(452,1697908742739918880),(457,12175256455500821782538),(458,3724368744495445259213762556098501381221564482),(463,117660026224726),(471,118761685827667),(483,130306826453197),(529,916177787583101432530488442964),(530,2312442308819152052944432278290450),(549,1116992766971658265),(583,1026940026482163865),(585,1310815),(589,136354006221005),(615,247616118703174372530829410332),(636,117661636542550),(639,194620672491619),(640,194621209395299),(641,16242262243),(643,15705358563),(644,16242229475),(645,1859759),(671,20106703344301110340738612848971055138),(672,13208413748962376736809),(675,1062978719843696715),(676,13282196222757367775272),(677,13282196226605859799080),(678,1121530463137489065),(685,1080992019110232232),(686,1117020816129196200),(707,269902968788159846498022473772),(708,1639371844329504812),(715,1080994218401956012),(728,101167352037427),(731,136903694680245),(742,500915750973232424705161973518060919259202),(743,11437508310083813441591),(759,1675403390463148084),(760,1675405039931916340),(765,133605830910133),(768,1117027414004367540),(795,3473502),(796,14351864145614343323654),(797,995415378108162204),(798,14499438098204019736582),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,1896046233139953702),(804,3023169),(805,9187577556774378307793),(806,3547451),(807,14765433011),(808,3318025),(809,3186959),(811,3318031),(813,3514641),(814,3547409),(815,2271889873848535090615370251567138),(817,3449113),(820,3514653),(821,14647165183078376472610),(822,14794739135668052885538),(823,14499591248083033849922),(824,3539038),(825,3187043),(826,968373983563685942),(827,3186983),(828,6973711533054328791094),(829,123617129618052972596756514),(830,1445681871819456550),(833,2482270),(835,34155991687194967395319822),(836,1396182408629731366),(839,17115838850114959986196219847254360074),(841,3547447),(842,614054529363309102598229131288),(843,3350841),(844,3383611),(845,3416379),(849,80273610948709),(854,3547457),(855,3187015),(856,2028448957264014187361744988487686),(857,14647165200672710262850),(858,3318087),(859,14942313105852063088706),(860,1035908187906162790),(861,15052993570294320398402),(862,1089951383434608754),(863,4169428061659701968921),(864,1080944184179867760),(865,61479228978961233119319965065135325250),(866,1121521666105114777),(867,12212194965348715659298),(868,3383631),(869,3481935),(870,3514703),(872,3187027),(873,125359158403281),(874,3383639),(875,3449175),(876,3514711),(879,3383643),(880,3416411),(881,3514715),(883,1589832797848731696),(884,702641815480746012),(888,3023201),(889,1116972981198831736),(891,1053922586415644778),(892,1445707163607171104),(895,3449191),(896,34155991750267352478122001),(900,851282596369686674),(901,3416427),(903,3481963),(910,1094477525197996179),(913,8929215044004330766538),(914,15839494325),(915,15089945614031377539106),(917,3416435),(918,3449203),(919,11437499272096421175334),(925,282280554205729115229634494482),(927,1026942225639629000),(928,826976288808761382545797021775),(929,102266997989522),(930,8412526043962317013138),(932,508958441114107983),(933,3383659),(934,3407966),(935,3440734),(936,1441184320109936669),(937,2809950),(938,1053937981860438171),(942,8633918497494601515146),(943,1950085030084952102),(958,684627416971264024),(974,1053958323832209555),(975,1950091627960025114),(989,11806425144171730042905),(990,1121526614914212056),(994,837749804301860922),(996,927821796849270862),(998,7896048721899956518998),(1000,981864992377716826),(1001,2629726),(1002,7822338331537795268742),(1004,4169450593402606714912),(1006,990912328303329419),(1008,1630397080600928354),(1010,133605831188693),(1012,133605831123122),(1014,104575551798932480008347677),(1019,963865983741968409),(1100,1094495120471548102),(1101,1639370194860736556),(1102,3039575),(1103,1504246261309063238),(1104,1504264403250921542),(1105,196819561537603),(1106,196819561537571),(1107,544992735825428536),(1108,1116971880479072305),(1109,3383655),(1110,3800277004654685315114),(1111,1117019161626460249),(1112,8634062630277010899082),(1113,1117024659184681049),(1114,103366643826835),(1115,3449209),(1116,36574175471422334782791712),(1117,3383599),(1118,299615645461918801333137440793),(1119,13872496542763753201752),(1120,3383390),(1121,8966176068551625236614),(1122,544999332895195192),(1123,1121530463137759433),(1124,51682952740896),(1125,1080990364070625361),(1126,990912328437547147),(1127,2028448957264014187371642338213922),(1128,3481959),(1129,1914086473058533414),(1130,62476170255734852596722090179832643650),(1131,4464634545523806421080),(1132,1094495670428688586),(1133,837771247731761298),(1134,3022942),(1135,1026937277300465809),(1136,11142297321521979711530),(1137,269902968788123804504984715298),(1138,1094478076094898346),(1139,1441214006924009504),(1140,1080983767806247005),(1141,3506270),(1142,51680805052466),(1143,1080949679992578107),(1144,12987016786332369494033),(1145,14631485535),(1146,11142315338119512449038),(1147,111225640025567413313937456),(1148,124523824041331083014701088),(1149,1094477525801844870),(1150,16375980203),(1151,2213875027614258954266),(1152,1121523864993988761),(1153,136905506832562),(1154,1661879945452453920),(1155,10268360758),(1156,6457081086411386044494),(1157,113811198836890),(1158,963850593868234838),(1159,7895994673756424421462),(1160,3514721),(1161,2892097),(1162,2744623),(1163,3449143),(1164,3394610785512663023642),(1165,837755852756664378),(1166,120410416455834),(1167,3481903),(1168,1445681871819423758),(1169,968357492030488600),(1171,3383607),(1172,4464634531777025081376),(1175,1876188),(1176,4219236424356049666835867795292294),(1177,819735405792378934),(1178,846779546028163211),(1179,423364756406321166),(1180,3547439),(1182,1117010367546572857),(1183,125359158419656),(1184,1117010367546597430),(1185,396364601333694496),(1186,113810192154763),(1187,113812004143243),(1188,16309330098),(1189,963869287847886934),(1190,14315123807345938333762),(1191,1876156),(1192,96218006110347),(1193,136905506881720),(1194,2892079),(1195,819739254083076150),(1196,3468402265405652336672),(1197,117660227199034),(1198,102814740168794),(1199,1098998170074448028),(1200,136905506963634),(1201,2213825487468333629454),(1202,2892111),(1203,136905507012824),(1204,136351656386614),(1205,8486484121853924925523),(1206,8929260079443331440723),(1207,51681073430560),(1208,1035930179346415677),(1209,1089973374874959933),(1211,16309330130),(1212,16711983288),(1213,3481969),(1214,1058448728715903115),(1215,1441182670238515217),(1218,120409074057386),(1219,8486484158686758821927),(1221,8855486620552901755047),(1222,34758794281953104350126106),(1223,34156139369259239647871008),(1225,2170465435547780508135207559380998),(1226,13872496542212319518776),(1227,842258352066740240),(1228,1693419988129865753),(1229,11142315338119445266446),(1230,1117021357562339383),(1231,2213825487468602064910),(1232,136349642858551),(1234,9150422825756194070571),(1235,51683221176352),(1239,120960977617083),(1241,1396172513092231215),(1242,684623018655924248),(1243,13208332681418425950255),(1245,282280554095039643588122443803),(1246,14362984543),(1247,1441218404903419936),(1248,1878064824006098994),(1249,13872496541113814548536),(1250,1630361895557636173),(1251,1121529912375042229),(1252,1026941125658230984),(1254,1117027414004408500),(1255,176475374805042),(1258,916185044975410292786373419106),(1259,8154447284909110681770),(1260,990912328639144083),(1261,9187541523578440220872),(1262,9150675061427435962580),(1263,11585073225236054728730),(1264,13355929156954310008879),(1266,1103514963975757970),(1267,14765490285),(1268,14764843069),(1269,1950091627960090666),(1270,11437445227251558137903),(1272,134706013839548),(1275,1089990971155439762),(1277,113809252540462),(1278,131953073455153),(1279,131951059410991),(1280,175925887434777),(1281,1094495120404332698),(1282,94018982756491),(1283,4464535454784245989401),(1284,134704738697353),(1285,851282596168302748),(1287,136903694032953),(1288,833265998635532440),(1289,75264635363109006095352008),(1290,1914089222441615402),(1291,16616688732438838669006218255830958086),(1292,87971266175115),(1293,134156726853683),(1294,1094477526070542490),(1295,1085497268139327537),(1296,15839494205),(1297,15839469781),(1298,990912329109119178),(1299,8043744272225300602907),(1300,120407261823115),(1303,963886330949075078),(1304,12987016786332369551377),(1305,1099011914909311159),(1306,129207314784410),(1307,103366643826845),(1308,1094498968963555482),(1309,1121530462063894697),(1310,8154384215269987958920),(1311,120410617782426),(1312,1094498968359362743),(1313,51683221241888),(1314,423388948615282714),(1315,3948026620722459328591),(1316,2028466290842674116885172300431366),(1317,8634067138824709456076),(1318,120409141239986),(1319,508958441114034208),(1320,16617114724944771795730637837180223498),(1321,2028466291749516060052333485178886),(1322,134702725243050),(1323,15235211402),(1324,1657386792527913033),(1325,120407261945998),(1326,1666466560019677234),(1327,14315123789751940145186),(1328,102815746965565),(1329,1117025764669882573),(1330,1657386792527921231),(1331,1121523315305160857),(1332,3468397761805957857309),(1333,8966176068551893532811),(1334,12986931214640310984736),(1335,12987052815129656950809),(1336,463922444571959375),(1337,1441184319908610073),(1338,14905419600110645796898),(1339,423371354281492506),(1340,423370803921633306),(1341,10335928353),(1342,118761685926023),(1343,51683221241881),(1344,289712427268365160154757873716),(1345,102816485294234),(1346,8486475169637500305608),(1347,8486470663288825380953),(1348,819754099772031030),(1349,1657386792527716400),(1350,8486331036855090659496),(1351,8929206035155875692742),(1352,13208413754460270772294),(1353,123617129618052973133660194),(1354,9187559539077065408725),(1355,3468402265407464554528),(1356,1121529913046130869),(1357,1121530463808970968),(1358,136905506963666),(1359,136905507045596),(1360,133605831139541),(1361,75264598451599862023159995),(1362,1117012019029639368),(1363,269902968788159846498022473777),(1364,1121530461929537689),(1365,986403780672577675),(1366,986391685037899933),(1368,119861331804371),(1369,12322934004626561294410),(1371,13318999609771288756258),(1372,133605831155925),(1373,133597307232307),(1374,1053937981860438159),(1375,123616539322239865447612450),(1376,51680804995104),(1377,8929215044004330725581),(1378,134156726722611),(1379,120960977158227),(1380,51681073496096),(1381,134155184070813),(1382,1026942225304133832),(1383,1666466560019808338),(1384,13318999627365622546498),(1385,120960977551547),(1386,981904030141407378),(1387,134156593365165),(1388,1099010266179010764),(1389,75264487762133718606119112),(1390,129757137567861),(1391,4169432579003828797472),(1392,1117025764334338260),(1393,103366642786331),(1394,118761684885575),(1395,1932095923094741074),(1396,1067481768373346442),(1397,120960977551507),(1398,97313087782944),(1399,16175153379),(1400,113652751966364216383438932),(1401,136904768413877),(1402,16376103005),(1403,1540282755446358041),(1404,842273196279382070),(1405,122407428963142850071593026),(1406,12618090912057635045463),(1407,12617996333166656872455),(1408,13023824698389683585038),(1409,125359158263965),(1410,1094478076094660755),(1411,123314123368387317909225538),(1412,136903963140277),(1413,1085497268138287153),(1414,13466573562360965169186),(1415,1040450275608510665),(1416,1121529913046163637),(1417,75264598474123358187970760),(1418,846785747288966696202599587919),(1419,1540347077346394199),(1420,103366643761299),(1421,8523422704279586791623),(1422,8929070911221921120426),(1423,8966113030801762697370),(1424,1089975025887764626),(1425,73146911988722182323912850),(1426,8929066404872709161106),(1427,9187573053174482428104),(1428,170436315250743),(1429,8117409653533988569228),(1430,846779545692643467),(1431,1058449279075721355),(1432,16242270435),(1433,1103507267192979656),(1434,544755278406032920444406988938),(1435,122105677195626758332022818),(1436,1666447868389384242),(1437,70730278001249820706291850),(1438,599233709292125307270466224332),(1439,1094477526137757862),(1440,1026941125658214554),(1441,96722182681550004043579424),(1442,13761721467540317995042),(1443,175934276075552),(1444,1103503417291391130),(1445,134156593627341),(1446,8929282598548832624827),(1447,8929215044004330766411),(1448,522480785271013458),(1449,8892393620597372199057),(1450,134156325191853),(1451,129207381631133),(1452,16376103021),(1453,1121523865061089449),(1454,1121523315305275561),(1455,9187573048775831920855),(1456,1094478076094898330),(1457,1121529911972421813),(1458,12013658250),(1459,1950085030084952078),(1460,8523422700980582056135),(1462,842273747042099354),(1463,252231818924048416),(1464,12013617286),(1465,8412701700842472407194),(1466,8966135548799832473746),(1470,73146911988719982226849931),(1471,1094498968963571890),(1472,1094498968963571893),(1473,73450582456316567458594962),(1474,247724370334842905),(1475,119861196963930),(1476,11142315338119512449062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c09dc5a70a0d 0x10e413482ef0c4e 0xe8c55584bf08a2 0xa6608d80d7073e) (w 0x22ec111818f09f1 0xde617b83210d4a 0xbbc12688ad09f1 0x50414c880b06f2)) (q (w 0x114425f42998236 0xe8c1bccaab0872 0xef6405839f04d2 0x13e6002800b01c9) (w 0x6944de82990925 0x19447984df0556 0x249c35283208533 0x154e17882f70282))) (q (q (w 0x2cc2a982a50779 0x72c11082f5049a 0x6944de84930532 0x23cc08d805709be) (w 0x14d442c422180ca 0x61427d85210a6e 0x25ec111856d0b7e 0x1a9435488bb0e96)) (q (w 0x234091815a8533 0x1954332806f0206 0x202c31e8003019a 0x5c0c7803b014a) (w 0x1a6411182e305be 0x50419086a51176 0x23cc25084e10926 0x19441a87cb034a)))) (q (q (q (w 0xa643dd880a8007 0xe8c1f58405073e 0x2bc3c487670706 0xbf43d4815302aa) (w 0x7542d388590006 0x8844ad82ab10b6 0x50426f8057046a 0x19447989bd0926)) (q (w 0x6142d84003834a 0x24e4326822305be 0xabc06e8b7080af 0x40e2288438811b) (w 0xc03284df10b9 0xe03289bd0b3a 0x19619e842b1681 0x21a20d2c1850445))) (q (q (w 0xdcc1ad422189fa 0xaae1b8835a8533 0x28ca1b8c4fd0ba9 0xb9c13743bd8be6) (w 0x18b41e2828f0afe 0x15fa1f5c58d0c56 0x18ac31684b305ce 0x124e31489d68857)) (q (w 0x124c31782e9097d 0x236c21585710ae6 0xc041bd81bf0c32 0x178405d83eb067a) (w 0xba655c85f30bc6 0x1464137842b1545 0xfac55c82e90302 0x17cc2f185e10176))))) (q (q (q (q (w 0x163c185862c85d3 0x236c14685170e8a 0xba430d81c50c2e 0x17cc2f185e10176) (w 0xfae1a383e085d3 0x13da215c3f7131d 0x1ea249c3f71602 0xfdc1ef455393da)) (q (w 0x221c1a383e28abf 0x27ac3384571909a 0x3400486bc8ae7 0x243e2457d90fe) (w 0x24622d8c827001a 0x3c2d846298836 0x199626186308b63 0x180233fc11705e1))) (q (q (w 0x1a2e318862d08b6 0xbb21c4c3890c1d 0x2e42f2468d8526 0x1a7e1858b1c8d23) (w 0x180237ec451086d 0x2d54315470d93e2 0x146426d862a8e27 0x1cc628d83390676)) (q (w 0x1cce29a85a10a05 0x8aa346c28d0d19 0x21320dcc1bd0372 0x178a3a3c3f9080a) (w 0x12243bc47c18a16 0x12243c547f98f72 0x13243d147ff90de 0x19962c08664915b)))) (q (q (q (w 0xf72479c6c907bd 0xe2c1ef43dd8716 0x1f404080109233 0x12c1784925810a) (w 0x2bba495c117027e 0x2d94177492d8b32 0x17cc316493b827e 0x25d627e881292b7)) (q (w 0x294a49dc92b1275 0x165a4c0c38d070a 0xc241764597879e 0x262636588a09307) (w 0x2c4c7c0b51161 0x1a463488b049323 0x165e31685970c5d 0x262a4d1c45b1599))) (q (q (w 0x262e30c861b06f6 0x561b580150055 0x7dc00a865102dd 0x6ba00ac08f0122) (w 0xfdc27a402b868e 0x7de29c85ba835f 0xc34556436b846a 0x18b44d186309353)) (q (w 0x17242cd855c9347 0x17fc184862c9357 0x26c639685d8935b 0x1f4a4dcc00314fd) (w 0x162c31649bd8006 0x171e2e3862a9397 0xcf24e8c38b095d 0x1c1ac49d3881e)))))) (q (q (q (q (q (w 0x15a21acc43b151e 0x245411349d783aa 0x2c0c188863493c7 0x53c15b8ac093d7) (w 0x13f4469863693db 0x1df423f86f291a7 0x27c60b3808c93df 0x27ce23c847b0f31)) (q (w 0x9d24fac4890f11 0x177614885dd0176 0x27d64f989f510c1 0x27e63c3847b1081) (w 0x2a12506c291055d 0x1e4a515c47106e6 0x11ec3cb4a2d88f6 0xabc0598274955b))) (q (q (w 0x1861e98060955f 0x106c57e889d0bb1 0x11c41b9861e913b 0x11cc30f89f4956b) (w 0xbc40f28b70959b 0x279c2de4aef85de 0x2d5638f8b018986 0x2d9640b83f71011)) (q (w 0x24ca5b5c4d50f41 0x12725bbc0c70196 0x2ac25bcc331066e 0x3841cf4ab188d6) (w 0x2dde0668b76873f 0x2bf23a2c00f0e89 0x13943a04afd89c6 0x2c562728b148e83)))) (q (q (q (w 0x2ad2215c4e10855 0xca42124ab58922 0x2a5619d8a94884b 0x262a17fc4e505fd) (w 0x5fc4f5498b92f2 0x264608a899093d7 0x1a3a57fc4e715fd 0x143c29f468f82be)) (q (w 0x2bde26f8af68a7f 0x6ba2afc4e10abd 0x9b434841af89c2 0xbae26982ea8d23) (w 0x124a534c4dd14d1 0x2c5be449389c2 0x1d26270874896f7 0x281a523c4e5148d))) (q (q (w 0x134c5a64a07829e 0x2df617e896e969b 0xd1c1fc806907c1 0x12dc1d64b8b89be) (w 0x209c2d844b780a2 0x2e3626184bc8b63 0x149a5c7c201119d 0x24442794b9189fa)) (q (w 0x65600d81949727 0x2e563ac83f90f4d 0x69a5cbc3470a51 0x186213ac275000e) (w 0x35c0b44b998be6 0x19449f87dc9737 0x1f7655b854880cb 0x59a299c5330bc5))))) (q (q (q (q (w 0x16f20d0c08d0342 0x14e44484ab796b2 0x3c3794b9d910a 0x2e7e4418009001a) (w 0xda5d0c38b0ad9 0x1d54177403786fe 0x2e8e2c986308eab 0x2b5a5d2c41b0ba5)) (q (w 0xbb2386c5930e1a 0x5b2153c22b054e 0x1454004800d001e 0x2ea61308744974f) (w 0x1782350c66d0d41 0x10b453e4bab885a 0x2eb608884be94fb 0x15fa555c3a71555))) (q (q (w 0x8c59f4b319662 0x2ec639386ba975f 0x10da5d9c47f15f9 0x99c1764bb5896a) (w 0x2e362088b8c976f 0xbba5dcc2590541 0x14c5014bbb8612 0xb5430d4bbd809e)) (q (w 0x117c06f89b4977f 0x35c06e877c936b 0x2f0e3ce85e49783 0x5a258cc1e11631) (w 0x1f225e2c00f0012 0x211c007800d0012 0x21240c78808978f 0x2b46568854a9793)))) (q (q (q (w 0x213a5e5c61515ad 0x75440a4bcd80d2 0x12245214bcf900a 0x2f4e001878317a3) (w 0x2f460018bd10f2d 0x2f5637484c90fa1 0x2f5e37481470021 0x2f66006800f0012)) (q (w 0x2f6e0a381450ead 0x246640a89191011 0x1ae25eec00d0021 0x21cc006800f0012) (w 0x15f6007857c97bf 0x2456112891507bd 0x222a3afc75f0ce1 0x22625f0c81b031e))) (q (q (w 0x22621b9c37306f6 0x28aa1b7c36f06ee 0x14bc059816b0746 0x1f9453e88990bca) (w 0xdcc19e873f08b6 0x10b425e8a3f1406 0x149c2f48a1a86ef 0x245c37f860d0d12)) (q (w 0x8d4190473f916e 0x2f8e12b82a49437 0x18ba5f2c00311d5 0x2f9e42987a909aa) (w 0x2fa628d85170c2d 0xf7c1a3838b1109 0x6f41254beb87c2 0x2b0615c8ac08497))))))) (q (q (q (q (q (q (w 0x2fb616882d3178d 0x15fc17585a503d1 0x142c2bd81ec83d3 0x64e0c984ae85d7) (w 0x28022bfc6ad1401 0x41c4864bef858a 0xc4604bf1827e 0x2fd6084893a97e7)) (q (w 0x2fde24084850d6d 0xa242f787270e71 0xc7c308860d0902 0x23242c18bf697f3) (w 0x16e631b897b0b72 0x2aba536c48514d9 0x24f418f4bf78b96 0x89400b819697f7))) (q (q (w 0xbe454941978446 0x8d419088e705f6 0x2ff608481dc9527 0x65a212c0a70849) (w 0x22fa5ffc63f0cee 0x19dc5218197089a 0x1aec31f89390902 0x75454982fb0ce2)) (q (w 0x239c16182bf0642 0x2a4e21989d8832f 0x149a600c07d027d 0x65629c8a91032a) (w 0x161a601c25911d9 0x1c3c2b44587877e 0x301e0838a18980b 0x24223cfc79f0ce1)))) (q (q (q (w 0x1fa421b490982a6 0x6141154c098bce 0xc3c188894a9817 0x16f433284f4981b) (w 0x1aa4355897b1222 0x304620285bc981f 0x2fea609c3fd1761 0x19c431786ad0be6)) (q (w 0x27d44624bfb8006 0x305e26487ec982b 0x18fa2f8c4450be1 0x131c27a46778cee) (w 0x1a4c49e8bb89833 0x306e405885f0ce2 0x307627e85a910b1 0x16442ab86c50c3d))) (q (q (w 0x164c4a54c1f85a6 0x1d3260fc857183e 0x8545054c218006 0x18d40ac80609417) (w 0x5f41488131026a 0x9c400580b7015a 0x85c030427184ee 0x2b4098813502b2)) (q (w 0x17745ba800b016e 0x9c431786310bb6 0x2b62f48b3880c3 0x17cc3e04271897a) (w 0x32c026890c84ef 0x54c05780c714b6 0x177600186708bb7 0x1ab418f82771279))))) (q (q (q (q (w 0x96442f824d0bba 0xc7a31ac8211016 0x308e15b8b39937a 0x31c4874c258f12) (w 0x18e4009890f827e 0xad415981f30c7e 0x40407f831f05be 0x29dc356864d01f2)) (q (w 0x214c001867112de 0x215441a81530bb6 0x18d440588210f96 0x1e220f9c80b184a) (w 0x32c5f84635829e 0x1d9c03e8bf1818e 0x18d40f9814102a2 0x2fc431a41f383e6))) (q (q (w 0x5040a8876700fa 0x54c0448bf08c6b 0x204082890c8113 0x54c0658bf1121e) (w 0x1aec1f98c1897e3 0x120430681b30c8a 0x231448888b7090a 0x24f4475874f1582)) (q (w 0x215441a827710c2 0xbe417d880b0f96 0x214c001882100c2 0xbdc31785e90bb6) (w 0x186044884103e6 0xfdc2de83151805 0x17fc4bd8c1f10ba 0x18442f8c1b0c6e)))) (q (q (q (w 0x210431786310b02 0xbdc40580030112 0xc8a030c82103e6 0x176e1168089937a) (w 0x21844dec0031829 0x305631785e90be6 0xadc60cc00311d9 0x305442f8c1b84b2)) (q (w 0x202c0308789056e 0x18d441081f305ee 0x12f40108a2e80c3 0x7ce07c8a27027e) (w 0x217231ac24116f9 0x1ea431a8a2f8b3e 0x1d9c001882100c2 0x282c54f463582ae))) (q (q (w 0x18d4612427784ee 0x1843d482fd1016 0x24f459c46359042 0x1843d482fd04ee) (w 0xc53b4a0b9042 0x243e065890f01f2 0x1e240f982b71319 0x282c42f8259121e)) (q (w 0x1ea417e880b0c6a 0x2fea0f9c82100c2 0x208403087a905fa 0x9c4317463583e6) (w 0x1d3c07c8a270e5a 0x217c12c800314ee 0xbf440581f30c6a 0x7ce41080610f52)))))) (q (q (q (q (q (w 0x7ca138c5f30c5d 0x18603087a90292 0x21020f9c25914ed 0x52431ac5ab149e) (w 0x18d442e490f8006 0xc3c4814f0b3e 0x18d603084c317e2 0x184261890f145d)) (q (w 0x269a030c6350f52 0xd8c2a546358992 0x8a2487c5270a56 0x1214278498d923e) (w 0x15ce0ea85729417 0x19c4513c6931365 0x8d42cc885c97f7 0x24f45fd4c15863a))) (q (q (w 0x15ca60fc80b0006 0xba44b0885b049a 0x14dc29384fb184b 0x1bfc0c785f30c32) (w 0xa92613c80b0e9e 0x30ae42f8c2984b2 0x1a4c4d982b1184e 0x202c0c780030ce2)) (q (w 0x14dc1588b98984f 0x20846138c1e985b 0xa8a60fc0610fe6 0x202c3388c278d26) (w 0x15b442d4c2f8006 0x10c3398183182a 0xb8c1278a1714be 0xc74117821d05be)))) (q (q (q (w 0x19c434d870b0d5a 0x215441a85cb0e9a 0x63400188210f96 0x1843f9880b030e) (w 0x30c610e831c982b 0x19c434d86ad05be 0x305442f82590e9a 0x1fcc4058821185e)) (q (w 0x307c49e800300c2 0x8d42cd885c985f 0x141442d81d50446 0x21643388939184a) (w 0x15cc2d0885a984b 0x30944058c15053a 0x1843f9800310b2 0x17c42ec4c159042))) (q (q (w 0x1ce427f85f18baa 0x309631f86450ce6 0xa7a619c2b50566 0xb7c0e68c331862) (w 0x1a6c39586ad0d26 0x9642b9874d0ce2 0x1f2c42a8c1510be 0x1843f9880b1042)) (q (w 0xba260ac6030006 0x30546174c318a0a 0x8d447a4c15983e 0x15a41db803f0b12) (w 0x285c2d0885b0ada 0x191438d883505b6 0xbe43e582fb10aa 0x18fc339818311da))))) (q (q (q (q (w 0x1a4c151818d030e 0x1d34338870b1272 0x216417c82fb0b96 0xc60a893d17f6) (w 0x208440580610fe6 0x217a5fdc8550f96 0xc4058bfb1806 0x1e225fdc93d1042)) (q (w 0x185c11a86c513da 0x149c2c5853710ba 0x13540df84fb0a0e 0x256c13884d709b2) (w 0x147400188570be6 0x1a4c37f8c2b031e 0xc0c786710e9e 0x300e17e87a905ee))) (q (q (w 0x275c0a78b930e21 0x11cc362885b0f12 0x6fc30b84fb0a0a 0x2c0c26c84d50a9e) (w 0x9c42c084c309ae 0xc42b85f312b6 0x2e24619471190b2 0x96417d829f062a)) (q (w 0x279e26a89e69713 0x40402188530ad6 0x29c52e8be69727 0x29e45c9864101fe) (w 0x1ce42f884ff03aa 0x5bc31f86450ce6 0x1a4c5c4818d030e 0x19c4385872b1272)))) (q (q (q (w 0x1c4442f82590e9a 0x1f2c42a88351806 0xbe417d82f70006 0x2fec30182fd0f52) (w 0x1fcc4058821182a 0x1f9456d406180c2 0x18ba388c333066e 0x7341114a5d927e)) (q (w 0x2e4e05d826e9713 0x252a5f3c5f90c5d 0x122a5fdc2c9059a 0x274a245c66f0dba) (w 0x75416f46dd881a 0x924123894a93a7 0xb7c052873a9807 0xa4c316473b85c6))) (q (q (w 0x13f42ec4c15852a 0x30ae17b896e983f 0x1a9439e8bf90645 0x30be46088f897f3) (w 0x652619c0c91219 0x8fc11d82f90cee 0x1bfc191831f09fa 0x23043a786a517f2)) (q (w 0x1f2c42a88590a72 0x208443080610536 0x2e641bd81c0832b 0xdec58141c192a6) (w 0x19de4a98b9904e2 0x17fc2ad837b0c35 0xff45834bf995e6 0x11cc32288c91486)))))))) (q (q (q (q (q (q (q (w 0x17545a8861f04a6 0x14dc29d853d03e2 0x262c293894b0bd2 0x20d455781850332) (w 0x1842d787cb10aa 0x1bfc3a6872b10be 0x2c1e41088590e9e 0x5f42ff828f0b2d)) (q (w 0x30de3e988e6986b 0x18261cc0031855 0x1cec18f4c3b819a 0x184422485ee987b) (w 0x2c342c444498c1a 0xff42008196961b 0xedc2c4419791f2 0x310611a896e987f))) (q (q (w 0x2304352873d032d 0x2b5c5fd4197846a 0x310e42b85f30cee 0x88c1db81891619) (w 0x1c2c48f89d70ada 0x217c27e874d0c6e 0xbf417c87a91886 0x21544b782f705f6)) (q (w 0x7542d780610f96 0x1c6c2c44c459042 0x1ce42f84c47876e 0xfc347864504ba) (w 0x15b447a8223035a 0x1c2c395891f0646 0x23043a686370d4a 0x215441a885f09fa)))) (q (q (q (w 0x6fa624c1d50f96 0x17cc388827109aa 0xbe43d48c491897 0x141c4b782fb05fa) (w 0x8d4301885710b2 0x165a624c85b10ba 0x23742df4c4d8bfe 0x1c2c2b648dd8a72)) (q (w 0x1e22627c4fd0e9a 0x314e0a78c51819a 0xbdc4608b55134d 0x210411a83f712de) (w 0x16642d187f310ba 0x16e459b4b558b4a 0x14e44b782c3057e 0x2164420819507ee))) (q (q (w 0x167c2d485ab10ba 0x1f2c42a88350fe6 0x311c4eb45b990c2 0x94c27e8c4f0c8a) (w 0x1a9434d870b187a 0x23043a68231045e 0x21640cb857312de 0xa6c3e58855106a)) (q (w 0x20840ea886100c2 0x166c620885c832f 0x23e20cbc5b9032e 0x6541fb88c1062a) (w 0x16a42d5885d1082 0x65c43087f30b3e 0xc8c1628c50832b 0xee429f45b980c2))))) (q (q (q (q (w 0x290c4648611089a 0xc5406689f5137a 0x2304352873d0b72 0x1843e5883510b2) (w 0xbe417d88610006 0x303c2dc469b9042 0x2174420823507ee 0x65434d859b0b4e)) (q (w 0x216c430819705ee 0x2ada0cac00316aa 0x307438f8b070bfe 0x1ea433b885f1182) (w 0xc8419182fd0562 0x208442b8c2b181e 0x1604593419787ee 0x11cc29b837b0856))) (q (q (w 0x1c444a98b99037e 0xb340cc8aaf0be6 0x18442b8c0d061e 0x17fc583442b90ba) (w 0x217c30d85b9983a 0x11cc18f82770562 0x269c46486a50986 0xfdc2d4885b1182)) (q (w 0x210421582f710ba 0x6542cf850b0b56 0x217a13bc00316aa 0x9c431782b10b72) (w 0x269c35284c3063e 0x215c625442b9182 0x160452c86ba8b73 0xbe44e286310e4e)))) (q (q (q (w 0x1c7c38584c3088e 0x1d344d388c90856 0x20d442f88c1183a 0x216441087cb10aa) (w 0xc7c6168a648857 0x1bd437786ad12f6 0x130c3d481af05fa 0x256c13885b90b02)) (q (w 0xfdc0cb82770856 0x16a42d5885d1082 0x216c410859f0a16 0x65e0ca800316aa) (w 0x61446483db1319 0x2abc2398c4f0c6e 0x155c5cc8b5b10be 0x184606830f059a))) (q (q (w 0x254a13bc82103aa 0xc7c27982b108e6 0x2a7c48886a50986 0xb7c2c9869d0d32) (w 0x25840ed824d0626 0x1c1c487442b85ee 0x1bfc34785b98c8a 0x1d3c1c7825d04a6)) (q (w 0x217c27e8c4f0ae6 0x167442082770856 0x8d4118822f10ba 0x20d442c850712de) (w 0x180c03087cb10aa 0x65c3f981d5032a 0xc5aa885b1042 0x111c358427785ee)))))) (q (q (q (q (q (w 0x13dc05283690b06 0xb8c2df85bd035e 0x1a644bd891105be 0x1aa4355806b00da) (w 0xfdc190899f0d4a 0x169c42e8841046a 0x20d417b82770b36 0x1fcc0ea87cb10aa)) (q (w 0x2d5442d8821032e 0x279c4eb40a58006 0x1d341c5870b10a6 0x310c42f84fd189e) (w 0x9de41081d500c2 0x2b5c2e08bfb1731 0x275a215c5f312b6 0xe1c3858253161a))) (q (q (w 0x13f4627874d0ae6 0x1ea417e842b10be 0x2104118822f04ee 0x31242d7859d188a) (w 0x1843e5885510b2 0x9de42d882103aa 0x1a0c0d2c1a5155d 0x10ae11a862f0bfe)) (q (w 0x1bd457989390349 0x130c58181af0a9e 0xac43d486770856 0x303c19088e705fa) (w 0x2174420823507ee 0x29413b859b0b4e 0x6540cb87f303aa 0x208442b8b5510b6)))) (q (q (q (w 0x184629800300c2 0xa3c14982ae814b 0x65e1c589e0832b 0x2aba0d2c199155d) (w 0xae43d042778bfe 0x1a6e11989be8857 0x1af2354c1e51659 0x190453a471195fa)) (q (w 0xc941948468931b 0x26f619f83ee933f 0xad411ec23d0645 0xc1e350830693c3) (w 0xba2350c347136d 0xfd44a145df8bbe 0x1dda4a1c34108ee 0xfdc3b949e788f2))) (q (q (w 0x22523a3c7470eca 0x13d4279840508f2 0x2ade1fc884294b3 0x186422b837b0939) (w 0x112c3c0437b8c36 0x345e2444b9342 0x17fc168861a960f 0x2cde2f981be965b)) (q (w 0xcf45aac5910c61 0x63c49b4bc59606 0x2fee32485ba926f 0xb0c15f830502dd) (w 0x303611a88e70642 0x303e12382490e89 0x30ae0c7834711a5 0x15f23aac75505d9))))) (q (q (q (q (w 0xc2c5d1457d90fe 0x1ddc15c8760985b 0xc8418f8233187b 0x14c2bb8ae89887) (w 0x2a2e11a8a8a95d3 0x311654586f1035d 0x1bc60d786f114c9 0x1b9e1fb86e7035d)) (q (w 0x6bc623c91311cd 0x133426586ba9893 0x314618186449897 0x12bc25580a70c71) (w 0x314e036806b07b6 0x278e0c789e307d5 0x2e8a332c2f70cc9 0x3f43d34ba38622))) (q (q (w 0x143c3054c559086 0xbec0b74c578a26 0x25bc35b82bf0586 0xc7a62cc40312fe) (w 0xb8a33dcc4b0cf6 0x1aac34e8321043e 0x316e0cf8b3e8d3b 0x269c37083b3095d)) (q (w 0x302262ec4c70e9a 0x1740994c5f82da 0x345d48bba8267 0x47c08e87c898c3) (w 0x240078bdc98c7 0x319617b821897bb 0x4c2099c3110265 0x233a060c0c1061e)))) (q (q (q (w 0x26944484c67898e 0xc1c13e8688934b 0x1a0e341822898d3 0x31ae2c7831112b5) (w 0x23b2636c2351581 0xe2c3d948ed849a 0x5240a8875898df 0x31ce5c5888a98e3)) (q (w 0x282a63ac4fb0a55 0x17dc30d4a0b87ea 0x63c5cb4c7785a2 0xae423c861098f3) (w 0x31f61a3852a98f7 0x2142215c42b0f71 0x2e7a63fc8090572 0x1862640ca890572))) (q (q (w 0x16c2641c2d30aa2 0x2df2642c311061e 0x13543184b7d8292 0x11dc1fa88c8990f) (w 0x2400786c09913 0x5243d34c8b801a 0x323e1238764991b 0x218c3e78837119d)) (q (w 0x21e441d88ce9923 0xa7416f4c938fbe 0x178c05d88da992b 0x4043204c978bc2) (w 0x326e2ab8b989933 0x1d1264cc0ff1931 0x10543584c9d8616 0x32861028b06993f))))))) (q (q (q (q (q (q (w 0x2312651c18f1721 0x7544484ca588f2 0x1d146044ca79062 0x32ae14b85e29953) (w 0x32b641681d51119 0x18ba657c4791485 0x32ce2ff8cb186f6 0x32a265ac14f0f29)) (q (w 0x1f42654c00f174e 0x32de007800d0012 0x67c2a88b99155d 0x322e43d8c8a9973) (w 0x214265dc347110d 0x232265ec7870912 0x219465b4cbf87ee 0x33062448830996f))) (q (q (w 0xfe43bb84890ead 0x330e27984f5197a 0x2f72662c2c90b6d 0x5343ac4bdd8eda) (w 0x1e0a5edcbdb0ef2 0xfdc4594cc19982 0x331e27984f5197a 0x1ed2664c47b0f21)) (q (w 0x2aba665c795028a 0x31cc4304ccd832a 0x1d144b04c738eee 0x2ae42ac849c999f) (w 0x235255ccb9912a6 0x10041dc88b7089a 0x290c3a7853911ae 0xcdc24f48d59192)))) (q (q (q (w 0x213c1fc8774893f 0x100424186ba99a3 0xfe44794cd387fa 0x13243d348f38dd6) (w 0x2ac42f04cd59086 0x229a66bc5f312a6 0x22b44114cd98a72 0x942368356915b)) (q (w 0x2a3413a8aae99b7 0x1c0611b870084eb 0x27c24eac4fd13a9 0x11ec42e4cdd8746) (w 0x28b442d4cdf8f2a 0x2516083894499c3 0x338e3c1847b1041 0x33963bc847b0f51))) (q (q (w 0x232673c0711451 0x1b020d1c9f10346 0x33a635c86f319b2 0x33ae3bb806910a1) (w 0x12da5e6cbcd0ee9 0x71c01b43c5878a 0x12de06789b4806f 0xdda4dac0cd1781)) (q (w 0xc3464243778a2e 0xfae27383ea9783 0x305a1eec4e507b9 0x55460344dd89ba) (w 0x22d605988b4980f 0x1f72536c4e114d9 0x5f438647dd8a1e 0x2f0e1368bc28e1b))))) (q (q (q (q (w 0x32e22c3c5110b0d 0x14445864c17859a 0x2fae2718bea961b 0x296250bc163142d) (w 0x139c61544df89be 0x29662728c5289cf 0x282a00ac1610029 0x13944e844e189c2)) (q (w 0x27460bc8c1689cb 0x7a2271c4e31139 0x31cc42841e98b1a 0x282e1fc83ea913b) (w 0x2e6a60bc04d06f1 0xcdc59d4b9b81ba 0x2cee458843908a2 0x1d663b484c90eb1))) (q (q (w 0x2f5448686290d79 0x18a608b80f912ba 0x12fa615c5eb119d 0x15bc2834c5399ba) (w 0x81610281ec98e7 0x305a642c0fd0f65 0x14dc2e44cb98016 0x17462e8856c99bb)) (q (w 0x138a676c34710a1 0x27bc67444e389fa 0x33a61a3886693df 0x20d2677c46715fa) (w 0x3f4433499f933e 0x99c0b54cf18f62 0x208623c882099e7 0x6e293801b069d)))) (q (q (q (w 0xd3e29e853b119d 0x1fb2290c5210ebd 0x1a6436f82e1158a 0x6960bc81a485c3) (w 0x29e2562cb0f0679 0x2d640fb4b0f83aa 0x252c23c8b9e96b3 0x225423c885c99eb)) (q (w 0x33e6410883099ef 0x245267dc4c910dd 0xfdc1f549158716 0x33fe16288b899fb) (w 0x13da680c2c50ef9 0x4243144c47988e 0x24960a889248c53 0x16b2681c14f0f05))) (q (q (w 0x27ba682c3a70746 0xfc44de49ef9a02 0x1e2c1628cd8937b 0x301c3604d0190ce) (w 0x342631384be9a0f 0x141c0298a331812 0x342e53582ef05ea 0x3436178830b18c1)) (q (w 0x342a687c0cd13e9 0x78c6304d0b84d2 0xb143ab41e39a1a 0x1c0629c88b90e02) (w 0x1e4446582c5188d 0x2c68547018e02 0xdac2c086329197 0x1c7c2f484c305ee)))))) (q (q (q (q (q (w 0x230446b8a4312de 0xb1461b4c47846a 0x30de03d8c470f22 0x30de61b80e113e9) (w 0x1de4630c30d17e9 0x30dc0a08149029e 0x5a45b882f4986f 0xbbc13381689a17)) (q (w 0x33461b4d0d85e2 0x30ce06a8c32986f 0x344608981090dd1 0x1d4c5d94d13822e) (w 0xbdc3528a008ea7 0xde402982f11182 0x232c449875310d6 0x384162800b10ba))) (q (q (w 0x1d4e0668c370f2a 0x17a425f85770c55 0x281c49484c311d2 0x19f41904577858a) (w 0x15dc06487948cfb 0xbd467b82f7061a 0x99c06d8d0d0eba 0x32661b87530d82)) (q (w 0x15de08b81130d81 0x32d2064cc370192 0x32661b80c9019a 0x301c62389711881) (w 0x1ec07089f50e02 0x130c54b47018192 0x1d4e26084bf0822 0x16fa380c0cd0e01)))) (q (q (q (w 0x14445c74905920a 0x228c45282c3057e 0x1bfc473836b07fa 0x3104352871f11f2) (w 0x14e411a88c10e9e 0xdae6238481090a 0x24a61fb8235185d 0x53c0668a190ead)) (q (w 0x1c0454bc14102a2 0x2ece1b5807a971f 0x2e3c5d980d70d71 0x30be066877c9767) (w 0x2e3c5d9814f01ae 0x22bc06a80a4971f 0x2c435c4bb388f2 0x1c0403d8b8f06d6))) (q (q (w 0x2c4619877c8e03 0x41c0668778986f 0x1c04623c14f0292 0x2c46174d15971e) (w 0x1c0468a8d17829e 0x27fc62c4701971e 0x23a42628c070ee6 0x1f7c4648a430772)) (q (w 0x230435288791076 0x241c4594b8f90d6 0x292483c29b08f2 0x10440708c5988ca) (w 0x290c5c784c3097a 0x1b64416807b120e 0x241e38080c911d6 0x1adc18f828314e9))))) (q (q (q (q (w 0x121417e8b7d024e 0x2e3c3da88e90902 0x21e441d87df020e 0x317446086670d4a) (w 0x20b403d80f910d6 0x32438089070232 0x32406b86c08193 0x35c68340c98e02)) (q (w 0x5240a887b50ee6 0x8aa064c7010192 0xbd417b82ad15da 0x2122093c1e515de) (w 0x2bf446a82838b56 0x1cf436c8c57133e 0x199e46088eb197e 0x130c6808ac708c9))) (q (q (w 0x23ac52186670db2 0x3344fa8127014a 0x49e064808101c2 0x199e65f8cd51485) (w 0x214c3d484c9035d 0x16ac33347019082 0x25bc10081f68ccf 0x113435d87270c8a)) (q (w 0x336446b82c3057e 0x1c7c29c88a3114a 0x1cf462b874f0dfe 0x38405248a39182) (w 0x199c483c479114b 0x199e08b81070232 0x290c1fe84011145 0x199c06448a39192)))) (q (q (q (w 0x10a42f24127824e 0x199e61987888853 0xc7c15880db13e1 0x12243338d0d05ee) (w 0x230435288a308f2 0x8ec200867a8ccf 0x25bc4648a430d4a 0x35442c467b9182)) (q (w 0x6a433d8479115e 0xc341858b070f62 0x343417a8bbb05ee 0x21c443986b904ce) (w 0x199e33387d71072 0x36c33dc0d50ef9 0x228c23c8489014a 0x2ecc65f828290e7))) (q (q (w 0x49c064866710e6 0x5d407382d68507 0xb5e33d89f102e2 0x228c23c8489186d) (w 0xa0c09380b10d72 0xa0e26a84bc824f 0x30ba333c14112a1 0x21ce333867b829e)) (q (w 0x21ca451c30d1a19 0x21ce09380c901ae 0x2b1e0a4814f0ef1 0x311c05880cd13dd) (w 0x311c1cf812710e6 0x2132439c12710e6 0x33dc23383470b56 0x23ac07086d910ba))))))))) (q (q (q (q (q (q (q (q (w 0x32643980c9110e 0x14fa439c0cd0f29 0x2fbc53988a705f6 0x27be46086a5058a) (w 0x2d12576c2f7168d 0x13f42b485f10b0a 0x72c0f388971122 0xbc4140824d04d2)) (q (w 0x1cac17b88e705de 0x1d3462086a50e16 0x6a444087e71182 0x200c445888303c6) (w 0xbdc68641a9912a 0x225440181a91882 0x14f429d8c668353 0x28c42df89a7088e))) (q (q (w 0x230438f86eb080a 0x1ddc0aa8a188a77 0x20fc3f3886f0a76 0x310417c82fb1102) (w 0x8d44188b7d0f72 0x1d7a29dc803112a 0x2694450856d0a46 0xe8c1d388511122)) (q (w 0x14ec26a84bf0706 0x2df4366870b0f72 0x200c11a88eb0e9a 0x6a44458831112a) (w 0x35c37941a98192 0x6a606481a90a47 0x1cc115819903c5 0x25bc11682410eee)))) (q (q (q (w 0x225444182f105ee 0x148c0d481e50192 0x9ec5d840738192 0x317453b84010882) (w 0x18d426e831f1486 0xbf42648b7d01fa 0x23ac37188c10d4a 0x1ddc4fa8a308883)) (q (w 0x1bac4a881dd02a6 0x21bc22087b91182 0x1f9c41f88811062 0x1cc44a81a901c2) (w 0x13141a7453b8192 0xfdc0d785bf098e 0xbec17c853b10a2 0x220441f87e712de))) (q (q (w 0x222c460871f0dd6 0x21bc0398831112a 0x301c3bb434f8192 0x11043dc834f0482) (w 0x220441f87e710de 0x32444a80731062 0x6a62d581a8869f 0x12fc1c18ab31149)) (q (w 0x6a442881af0986 0x23ac37586cd069e 0x1cc44a888b1182 0x1ce06485230192) (w 0x41c3dc41a9822e 0x20fc3f3886f0882 0x6a408c88311102 0x6a6064889500e6))))) (q (q (q (q (w 0x3240d481130de5 0x4143dc434f80e6 0x220441f87e70882 0x1bcc44a886f1062) (w 0x3241a780730352 0x3240d486f3022a 0x45c379407380e6 0x301c37941a98226)) (q (w 0x5443dc877701ae 0x1ce06480730292 0x1e9a064cd0f1485 0x1edc23c82ff0b3a) (w 0xd3e26487b10f52 0x1b642ce8cef1085 0x214c436847911d6 0x32646580c9069e))) (q (q (w 0x1804023845d0269 0x18bc17882ef0522 0x27d452184c3061a 0x1cc46580c9019a) (w 0x11761a3884e8193 0x322291c7d312fd 0xc404d40c981c2 0x2f54657890c8a77)) (q (w 0x1f4e133875c8c03 0x36c16b46018c02 0x2bbe20d8c1e94ef 0x32453b88a30c01) (w 0x1cc2cf80730b32 0x119c22e88888193 0x1664039445d95fa 0x8f6161823c8c03)))) (q (q (q (w 0x5840b18a790f85 0x221411988f49147 0xd3400c84071052 0x1b3c4518a5315fe) (w 0x11941af84a50cde 0x131c052899f08ce 0x1d3c45b8c57098a 0x19c449c8a431192)) (q (w 0x29423c88eb0db2 0x101e2d7803900f6 0x2b244b782bf14e9 0x1cc07084068d9f) (w 0x1804039859f0192 0x1b6406b8710880f 0x32420380a511d6 0x324483840714ee))) (q (q (w 0x9ac05a85e68e23 0x29de28387c51147 0x26d44cf815d13dd 0x27be47586d901ae) (w 0x1bac27984c7098a 0x141c45186b91182 0x324203871114ee 0x2d1645182d694ef)) (q (w 0x1c44283840714ee 0x11e45a280a494ef 0x324283840714ee 0x1b3a203c6010e22) (w 0x10fc17b8c890d6e 0x16744ee86311086 0x75427e85690b02 0x21a438584c30772)))))) (q (q (q (q (q (w 0x16643a68a431192 0x21943e78863106e 0x11e4436882310ce 0x1c462cf807a8d9f) (w 0x1b3e03980a50d9e 0x1f3e07080c9080e 0x182c4eb83150a41 0x18c42f48581194a)) (q (w 0x1cf423c82f70c5e 0x7543a6870b1182 0xb0c11789ba8a43 0x25bc2b982e3057e) (w 0x21a40ea85211592 0x290c32684c30b32 0x172c41188630ce2 0xa6c052871108f2))) (q (q (w 0x1a945a1460b90ce 0x38430547119182 0x32420387cf00e6 0x14c00583788193) (w 0x3432203c2dd1a1a 0xe9c1bc47cf926a 0x11943c448378016 0x1d7249ac6d9019a)) (q (w 0x104449a49bb82d6 0x1dd429d8796926b 0x5941958c2a8a77 0xd7429d85d90bae) (w 0x8cc49a8427067a 0x9344b7822d045e 0x12417882f505ee 0x26ec0f1804d00a6)))) (q (q (q (w 0x1e7415f82c3058a 0x24bc3888c570822 0x1cb425e84bf14c6 0x130c1dc83f10e7a) (w 0x232446088eb0e9e 0x1cc064807b1486 0x216a29dc0730b32 0x1b4421184fd0b32)) (q (w 0xc7c30382bf14be 0x23043a786a50e5a 0x217c42a82f712de 0x128420388590f96) (w 0x1ec070848108f2 0x167c03980c90a76 0x27543c9453b80e6 0x316249ac7910f2e))) (q (q (w 0x1044162893501aa 0x290c26184bd0e22 0x1cb447586d90192 0x16643a6870b0e9e) (w 0x14ec483853b00e6 0x1d745de88ca8a77 0x24d61348a1d0b32 0x294475847915cd)) (q (w 0x24d425e8411085a 0x275603980c90a76 0x275426189071485 0x32429d8073126a) (w 0x18a2064c0730b3e 0x44c064811705ae 0xb5c486453b8192 0x11e406481170c53))))) (q (q (q (q (w 0x46c06481130a76 0xd3c367453b8192 0x290c070853b00e6 0xbfc2ce87c8869f) (w 0x1f4435e86b90c52 0x1cc064834f020e 0x1da21a7c53b120e 0x2c41a74629956e)) (q (w 0x13344f7434f8192 0x1ae43748a430996 0x1b3e08c810b0f8a 0x1ae40ea85210f3d) (w 0x322290c6f70f8a 0x45429d834f0d9e 0xe7a367c34f0192 0x324483c45f0232))) (q (q (w 0x292367c34f0d9e 0x3243678479120e 0xb5a1a7c34f0a76 0x1fa405c8437022e) (w 0xd3c06482691482 0x2c3c3d942d78a0e 0x30241268107115a 0x130c07c85070a42)) (q (w 0x1ec3058a430992 0x167c05880a508f2 0xb5c1a780c900e6 0x46c06442d781c2) (w 0x2c5c25d453b85ae 0x1b5c261852100a2 0x11e407c874f1486 0x1ec05280c905ae)))) (q (q (q (w 0x2e42f345218a76 0x241c29040b7816e 0xd3c28382d7016e 0x1804039859f0192) (w 0x5440a787568193 0x35c54b867a85af 0x3442290c0c9069f 0x345a29dc1170292)) (q (w 0x3260648521188e 0x2bf2290c4fd1741 0x38443080cd13ea 0x21bc44b874f0dae) (w 0x38446546018192 0x33ac1fc89148c17 0x167444889a510a2 0x8cc300860b0b32))) (q (q (w 0x1bcc43780730eee 0x29fa300c0c91006 0x1ee43cc89f50992 0x2864603815701c2) (w 0x324379886f0c02 0x2692300c0730b3e 0x200c11982250b32 0x180606b86008c17)) (q (w 0x33b233dc0e1080d 0x21841bc84670746 0x28640ab80e113ea 0x25bc36c82330eee) (w 0x1bcc33d82f711d6 0xe8c05746cf9006 0x182c5be8ceb0f72 0x20c440187770466))))))) (q (q (q (q (q (q (w 0xd3420f86388c17 0x29cc233846514be 0x1e644fa886116fa 0x301c0ab80e10f72) (w 0x1b6449c860b1432 0x230447586710d4a 0x1cc44b86cf1062 0xd3c440883f0fce)) (q (w 0x200c37980390c02 0x2272305c0c91116 0x1b34141859d085a 0x1cc5be88eb0f72) (w 0x3243bb82330c02 0x2142367c0c91062 0x27d43a983a314e2 0x21843678a1902ae))) (q (q (w 0x200c305893501c2 0x18041a7888b00e6 0x327a1a7c0c90de6 0x167c1a74601883e) (w 0x10a21a7c0d700e6 0x47c1bc44298bf2 0x75417143798016 0x1b3e08c88cc8c17)) (q (w 0x227647382351241 0xde2217c42f13b1 0x161446748cd8746 0x241e0c78688919f) (w 0x1a2248ac11b1275 0x2da444c468984a2 0x71450885e29243 0x21ec19e49358c36)))) (q (q (q (w 0x27660a8876493ab 0x1dc24eec1510ed1 0x53c3c949ef82a2 0x15b455d84aa9423) (w 0x1a641c581d513a6 0x1a66001874b0dbe 0xfe403488f309e9 0x104452348f38006)) (q (w 0x29de06782d694e3 0x1a0e001818f0d05 0x2b1254bc55716b5 0x2fa45094ab792ee) (w 0x185c29785e09427 0xfdc435452f88e2 0x1fb43d94abb9086 0x2dd2562c003148e))) (q (q (w 0x2b12564c0d901c2 0x2b16001874d0dc2 0x24444488a6f0f25 0x29be00188eb148e) (w 0x32f4573ca7f0f0d 0x2c3e00184c3019e 0x29fa537c4c314dd 0x1ffe001878b0ffe)) (q (w 0x1ffc5378a471421 0x2c3c537c0cf0986 0x166c2838ac90822 0x5242204a7f85b2) (w 0x1f1c42187a7109a 0x2c5e00188451066 0x2d0e4758911198d 0x1ed25a2c0cf0006))))) (q (q (q (q (w 0x11c407e833f1142 0x1b84366841109ca 0xe2c3a688eb158a 0x33c5084ac58006) (w 0x1eaa562cac5168f 0x2d145628b698292 0x13743d34ac5962e 0x130c56244dd9086)) (q (w 0x2d1c0d74ac594fe 0x23ac5238911111a 0x2adc20880030986 0x2ade58784d909ae) (w 0x2adc587c0cf0ffd 0x2ade5628a7f0986 0xdac663890900f5 0xdae001884d10a2))) (q (q (w 0xdac0a780cf0f0d 0x1b8448884ad01f2 0x117c424874d11d6 0x29fc53780030986) (w 0x141c5648411158a 0x130c58782d9156e 0x2dd405985e686d7 0x18ee198863a9213)) (q (w 0x24442cc80cf198d 0xdac00184c311d6 0x299455385be94df 0xfdc3a485390902) (w 0x1e943da87b109c2 0x1fb426e87b90f5a 0x23ac375871f0dc6 0xec45b480031182)))) (q (q (q (w 0x2a14208845109b6 0x130c2cc85a10c76 0xdae1b58a6f0ac2 0x12da475c2350639) (w 0xdac0a78a77180e 0x33c16a436b94de 0x236c214895f0526 0x17cc0e2895301c2)) (q (w 0x10a61b582d901b2 0x28ac2f184310e85 0x10a4581854f0a0e 0x185c5f4895305b2) (w 0x3052214c36b0be6 0x38417482d50ade 0x7144a98429019e 0x2a921b5c36b0be6))) (q (q (w 0x10a61b584570c76 0x24222b7c9b90f0d 0x291c2b6841109f6 0x28440ea856f0716) (w 0x11cc52182d9091e 0xc3a6870b0986 0x25dc53888768e87 0x3843a148db908e)) (q (w 0x130c46d859f00f6 0x10a41b584d90006 0x219424787fe8e87 0x10a426c85990e86) (w 0x1ed23a1c36b0986 0x32343a487ff8292 0x29a2484c0031486 0x29be3d9888d046a)))))) (q (q (q (q (q (w 0x29de65a874915cd 0x11cc46d8a43091e 0x29dc52148db8006 0x21ea53bc00308e6) (w 0x29dc24788470e92 0x1d0c1b584c308e6 0xc8a214c42909b2 0x38413747438896)) (q (w 0x25842f0828f0862 0x257c16c859b0a0e 0xdac21484570be6 0x1a6462a82e294ef) (w 0x75437a86eb0c9a 0x1a661fb8cb485c7 0xc27984f1191a 0xb8e1718a6e94ff))) (q (q (w 0x1fb42558c6f09b9 0x16a428385e10822 0x1bac36f82e300f6 0x12542398a7714fe) (w 0x17cc22b895f05ee 0xc261836b0852 0xb8607e82e085c7 0x280415b80e11019)) (q (w 0x51427986f50d5a 0xbdc26184730f56 0x1e2c2f9845712be 0xc1b58429092a) (w 0x1b92171c2e309bb 0xe2c17b84ab0afe 0x1e3c4a784110562 0x211c4bb897910ee)))) (q (q (q (w 0x130c1718b0310ca 0xdac2148491092a 0xc17042e38006 0x8d40a7895885c3) (w 0xb843bc87b50dbf 0x29fc37585a500f6 0x12542f984730b32 0x257c26e800305ee)) (q (w 0x130c17185f308ae 0x1ea170c36b0852 0x27542d282f70dbe 0x2c0c2cc878f129e) (w 0x124417182e109b2 0x11cc22b8429092a 0xb8600184c306d6 0xb8e3b7818f0ec1))) (q (q (w 0xdae13281e10e89 0x15ba04ec6a90139 0xdac1774429997a 0x23ec3ae436b85e2) (w 0x15be603877c89bb 0x23ec086816905d9 0x1eea04ec6a9013a 0x20243c3814f0df2)) (q (w 0x1b9a086c003109a 0x24440d746a9846a 0x1b9647d82f48dbf 0x2f4a37cc1e502d1) (w 0xae439f47ed9a06 0x114422b8a848e7f 0x5a409588b492ef 0x4ae08480df027e))))) (q (q (q (q (w 0x2756443818f102d 0x116c5b181c5177d 0x33c3f64a6f88a2 0x17823f6c4c31062) (w 0x29c6415850714e2 0xbdc2bfc2b70afd 0x13cc4af87830dea 0x130c2398457092a)) (q (w 0x29de00187a30292 0x20b462485a900f5 0x29dc4a98a9b0562 0x201426187a30292) (w 0x231a53fc0030be6 0x29fc26c8b030602 0x130c3f685f314e2 0xb8440f8823104e))) (q (q (w 0x16fc39f87208fdb 0x20b41fb8539046a 0x169403d818f0b32 0x16844148831103e) (w 0x1fb4402800305c2 0x1664509472185c2 0x231e2f9863b14ee 0x160468186f11059)) (q (w 0x305416885370aaa 0x28ec5d389530c2e 0x13645818c6b0602 0x201441384c3118e) (w 0x1c8461882e90be6 0x1bc6170881f0fda 0x2ca2390c0030e9d 0x104433885e70d26)))) (q (q (q (w 0x1fb600184c3148e 0x10a2463c6630d4d 0x130c5a24a71819e 0x3e44768b1e94ef) (w 0x10443a686e109ca 0x1d3600184c3148e 0x1d34476c1490f65 0x269a53bc2b914ee)) (q (w 0x225453fc3f70292 0x1fd2552c0030f72 0x21ac0a48c490b52 0x2a9415c8a770f56) (w 0x1bc42618a710986 0x293c40b4a778b36 0x20243d081490b36 0x29de00184c314ee))) (q (q (w 0x1d3c1168cdd0e7d 0x21245e48c8d1582 0x1d3e00188511012 0x291c5218411150d) (w 0x63c5b74a878006 0x1c7437b4aa58572 0x2af409c807700e2 0x71c0bb8a3d013e)) (q (w 0x8cc2e489ab0ee2 0xf3c1e58aa5045a 0x2244001807b07a2 0x2a9e2618a87110a) (w 0x1d3455bc0cf1341 0x23b6553874d91da 0x1dc038871d1375 0x5dc51e8997157a)))))))) (q (q (q (q (q (q (q (w 0x17244d58769038e 0x524552822d0466 0x23b43d5886f10ce 0x167c03d874f0de2) (w 0x136c1e583cf0c76 0xc53b85071542 0x20540a48a868e3b 0x1d3c38e880d0f42)) (q (w 0x130c31d859f00f6 0x2a8426d83cf0796 0x1c760018a770a0e 0xfdc45e80cf0f25) (w 0x2244442888d0572 0x32423a7c003150e 0x184418184850902 0x8fc35688b7063e))) (q (q (w 0x1b9c37a86ed0476 0x21ac29c82b9035e 0x1d3c3d5886f10ce 0x1b9c3a68b688dcf) (w 0x2a8426d83b10c76 0x29dc38e8a710a0e 0x205a373c4c30de2 0x29c437387a114fe)) (q (w 0x1b9e00184c30e3a 0x2f24473873f0d4d 0x213442485391012 0x324a38ec85118fe) (w 0x13cc27083030902 0xc35386ed063e 0x138448b82a289c3 0x63c5528231045e)))) (q (q (q (w 0x22543da88870572 0x138638e83b10986 0x312239fc2b91891 0x1c7426184e1156e) (w 0x205c29c86a889c3 0x1c74270881b1026 0x169426d807b0b32 0x1b9c2d084c312ee)) (q (w 0x1de2270c0030c76 0x1aa60a4814f019e 0x166c42644e189c2 0x1b9e001885118da) (w 0x223452388db075d 0xebe15c8c4910d6 0xebc3a6ca4f1129 0x136426186e70b36))) (q (q (w 0xc344a78b0306aa 0x1bc42d4807b09c2 0x24a440b43558006 0xd54404881b0b36) (w 0xd5600185a900f6 0x1a943498c69063d 0x23043388231045e 0x214463f8bc91582)) (q (w 0xebe00188450f8e 0x1a4c34d85530edd 0x93466186f50d5a 0x33c49d82ef02aa) (w 0x1ec18684c30212 0x154e2cf80030572 0x28ac3118c0f0b91 0x11cc3bb85e10bce))))) (q (q (q (q (w 0x290c479841107e2 0x22441c58a47134e 0x1ec1d7855310de 0x48c17084c30b3e) (w 0x17ec270830d129e 0xc37883550a0e 0x1fc4069809c85c3 0x2d0a1d7c71d0852)) (q (w 0x2232214c0030986 0xae439f886b0fda 0x1ec3a685070986 0xebc21480d3013a) (w 0x1bc418684c305c2 0xb86001835509c2 0x130c17089691485 0x8409542e18006))) (q (q (w 0xbc41778b2f1186 0x1bc4170830d0212 0x5045fa412b89c2 0x1384378830d0256) (w 0xb865f986ea8257 0x7021aac0031489 0x2ac450941c1837a 0x167c2d485070bc2)) (q (w 0xebe095863b0be6 0x10a62f08ab11269 0x138609585f3125a 0x5c22a9c45714dd) (w 0x70c04d807100ee 0x14b45d38b990496 0x27fc5ed89588497 0x185c311c4730006)))) (q (q (q (w 0x1ec2f9852d0496 0x138421480030b5a 0xbdc1d784c31786 0x17cc4af830b0612) (w 0x154c26d83d10796 0x257a125c12b0de2 0x141c4bb8961193a 0x18ec09585f30de2)) (q (w 0x10a65d38cce875f 0x14bc228895f0616 0x254c0e282d1075e 0x1bc4125849517d2) (w 0x1b92125c12b0be6 0x28f4038813900ee 0x71c31182d1813e 0xebe1e883cb0986))) (q (q (w 0xc17b862300f5 0xebc5cc81c305a2 0x130c2cc81c10af6 0xf2c17b85a500f6) (w 0x71424a84db07a2 0x257c184830b174e 0x1bc42d0863b12ee 0x4ac2f9824b05d2)) (q (w 0x43c096424b8006 0x34c07780f102d6 0x85c4b0893504da 0x155433b85970a0e) (w 0x253c18086170a9e 0x2e9a069c5f3061a 0xba42c785750d1a 0x136433b8a3b01a6)))))) (q (q (q (q (q (w 0xc344a78b030be6 0x92c26c84d71546 0x2392069c6f10256 0x34a027cb61009e) (w 0xc1c440d381c2 0x43e001846281df 0x13ca095c00309ed 0xc478412d8006)) (q (w 0x92e00184ae842f 0x12aa168c0030959 0xc27a43898006 0x118e00184f0875f) (w 0x11a2233c00308cd 0xc23244698006 0x12ae00184b088cb 0xf7a256c00311f1))) (q (q (w 0xc1f043df8006 0xf8e00183e287c3 0x2562257c0031485 0xc51844b18006) (w 0x13c600188c489c3 0xd42279c0030c6d 0xc53c43518006 0x98e001826289eb)) (q (w 0x281a1cac0030729 0xc03d44f78006 0xe06001838080f7 0x2322297c0030ae1) (w 0xc46945538006 0x188e0018b508ae3 0x269a31bc00313d9 0xc46b46718006)))) (q (q (q (w 0x1a6e00189188d1b 0x2b020c9c0030325 0xc2b946e58006 0x1b9e001896e8ae7) (w 0x313a31ac0030c69 0xc3af46f18006 0x1cfe00189368e3b 0x31723a6c00313c5)) (q (w 0xc3cf474f8006 0x1e7e0018b7c8ebf 0x31023d5c00318d9 0xc0f947ed8006) (w 0x22f600188d483e7 0x33ba460c00319b1 0xc45348c38006 0x2316001899e914f))) (q (q (w 0x322464c0031209 0xc29140c98006 0x1176001845c8a47 0x49a039c00300e5) (w 0xc65f41278006 0xcb6001832c91a7 0x1d4a46ac00311b9 0xc22047538006)) (q (w 0x1c4600187108883 0x119a001c003069d 0x3f40c9434f8db2 0x235e1a384688327) (w 0x236e1c58beb10b5 0x16fc2de82010fb9 0x120c24386ba91bb 0xa5614a82d491db))))) (q (q (q (q (w 0x186a478c9130255 0x14d2479c2c9141a 0xd5e2a88b5d06ae 0x16f2479c8f3155d) (w 0x1bac38f83af077e 0x155459948f987fa 0x15f2482c61f0c36 0x131c1d7491983e2)) (q (w 0x1014048492987e6 0x47c5b6822a8123 0x130c319493783ca 0x24ee0d682228c67) (w 0x231e47388c701d9 0x226a478c8f112fd 0x6d43ee495983aa 0x24ee49d8bfe8fbb))) (q (q (w 0x5bc15982f90639 0x6340e681d30c82 0x24e41138225030e 0x1c435e46418d5a) (w 0x301c35e496f80ee 0x1dd44bbc0c70196 0x5240a887970f6e 0x24442314997829e)) (q (w 0x1af24cfc47917ca 0x278e06589a7818e 0x3de09786d301ed 0x213a369c11712f9) (w 0x1634598497d87ee 0x281e117873a93db 0x2a02506c1d509e9 0x150c226828b07fa)))) (q (q (q (w 0x1844307812b025a 0x1a9c35588b71222 0xa2e16288e7118e 0x1ce435d836715e1) (w 0x8bc11882bf0c8a 0x1b9c388873d0772 0x265c5f98553095e 0x11cc3f1883d10fa)) (q (w 0x115c31782f7087e 0xd7c233454388b2 0xc7c15e8a750d6e 0x1b9c35286d90772) (w 0x2fcc5f28553095e 0x125c42f8797029e 0xbdc2a188970602 0x20f443e887f0c5e))) (q (q (w 0x10fc19b84730fc6 0x1eda21fc45708b2 0xe644f6445782aa 0x11060a4844088b3) (w 0x150e13380b105e9 0xf12463c11d131d 0x254a1e2c3ef0b46 0xd524f6ccd716be)) (q (w 0x1f8458e4a318836 0x834109809e8fc3 0x294584894a9477 0x290e12c882c947b) (w 0x291643489d31909 0xde2527c5a30a0d 0x1ea537c1ed00a6 0x28ac30b4a718b3e))))))) (q (q (q (q (q (w 0x292a53cca9b14ef 0x10d253fc5910b16 0x19121acc5fd06b2 0x1ef42e442398472) (w 0x1ef653781ea886b 0x78a2e3c5c70c41 0x106c16841e3822e 0x29be20d84688c43)) (q (w 0x2cda540c14b0a45 0x2c9c069892d0fca 0x15545e38593153e 0x2a5c4238967138e) (w 0x182e07e860a938f 0xc4418587a7103e 0x3844204a8785ee 0x2a1c5e34a9b8836))) (q (q (w 0x17a430d862d0592 0x17743268a9b0c46 0x18ac2aa893e950f 0x2a046474a9b8c2e) (w 0xb3c30a87870b92 0x2f1c1268a8d0562 0x2a6c2f485ff0baa 0x1c843968a871086)) (q (w 0x167c42587f109fa 0x2a5c42488470b32 0x2ce24e3c9c7109e 0x50c56b8a8785ee) (w 0xb3c4f587870f4e 0x185c30d85550562 0x2a5c6628bc70b26 0x8c40c4871c9537)))) (q (q (q (w 0x275c2b683b7161a 0x2a86610870b03aa 0x2a84551c59f0fe1 0x13f42ea82531543) (w 0x1c8439685991096 0x2a960f887c70b5e 0x10d412686151519 0x1cb412386dd0baa)) (q (w 0x13f454087210eca 0x18c442385991096 0xc2c2cf87f10b26 0x17cc4278aa5103e) (w 0x212454d85e90bfa 0x10d654b8cc5178e 0x2f1c2c989a3138d 0x15544238a97198a))) (q (q (w 0x166c21a82b10c3e 0x2a8440f46158b3a 0x212c27e86150616 0x16bc21a82bd0b32) (w 0x213c0f888490f8e 0x33145e38a9b0be6 0x10d62cd859d152e 0x9342ea872d0e41)) (q (w 0x212c27e859f151a 0x10d43c382cf0b32 0x213c2f48a971092 0x16742cd8a9b0be6) (w 0x186c1588c18886b 0x1cb412c85d50bd2 0x167421a88090e42 0x160431287e08c2b))))) (q (w 0xf0c50f86e68c4b 0x12ec5258c8d0aae 0xbdc185830d178e 0x308438586250c62) (w 0x17fc30a881f0ac2 0x10d42f486230822 0x312c59d109e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1117019163707261062),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,24846642993039092099235815724867576661325478240270),(13,487301631484064890391735115939970007236679),(14,70427603630808318149271692),(21,59822521210098784730603259450071048264),(27,128103306305670),(39,1094478076094898315),(43,1072111691360620170398830813226),(48,117660227911766),(50,8966144560947828834443),(57,1117024664419754118),(61,1425454),(68,3758489632),(70,101167352037514),(72,82211124914145817679478792),(78,8965964399368870273158),(82,14362820694),(85,15975249690491451768851),(86,1666466566462398514),(87,14698496157),(91,133605830647955),(96,8117382631936224346265),(100,1117019163707097209),(105,1094496220117393614),(119,4464634533977927385120),(123,37887237359087562859652910133361606792),(129,1089992620221554834),(134,594273485251992125911155195951),(135,1540279456911474758),(147,614090803521052000414050689056),(148,212523165492200682788326650029407069528578917757329434),(149,193519952724000),(150,193520221224992),(153,8117346603139205382289),(157,15705333967),(174,80273610948643),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(186,99515601338502),(193,194621209362531),(201,27808651491857247890653213),(202,103916131229862),(203,109411771653779054783848495),(208,828762948495360138),(209,1040432681274458250),(210,8929061902373466005673),(211,1035923583082487942),(212,1116995522328051832),(215,1585329197416046624),(220,833262149740863630),(223,9003105606939157643476),(224,9187573055373639557289),(226,136905573990569),(236,8966104026902922125513),(237,133605830877365),(238,113809990828177),(239,2150183023526277184971203076702218),(241,1026923531659968651),(244,71032730817081812624703643),(245,1053944579064430763),(246,1053937981860438154),(247,1053944579064422538),(249,517946946456313882),(251,13577348635934797389872),(254,819741454247182390),(257,18112759891526742782501742838389424141),(258,1053939631262097546),(264,14765400237),(267,1585329197147168785),(272,8634058074443668545626),(284,123616354638624696366809105),(286,1441218403963764753),(293,1558296054712582170),(303,282280554095039643588122443794),(305,1504253408134668358),(311,837769598330101906),(312,136905506914492),(313,1089971177462849682),(314,599232499111769452597506064552),(315,75264672265580160560324774),(319,112443752355270242096283730),(321,120410617389210),(325,2454453846526653337281364748402713),(330,1103483625746530456),(332,1049465171377447046),(339,465521978879489530049099808910),(341,1035947225669755014),(360,1558296054712647706),(363,10201727009),(366,120409141239978),(368,353),(369,8486322008206566809616),(372,1121529913650462902),(373,124806113878154),(383,4243215057748501389391),(384,1121521666105204940),(387,247606446115881701997610811420),(406,544997683224838176),(407,14794739153262386675778),(423,235851150450758),(424,827042477460455760500823244872),(426,50583642456090),(427,5050891987919620723782104919621766),(428,5050926655077014342760017788780744),(437,73450656103665879947215002),(439,1094495120404390089),(440,13651113095330943262770),(441,1094502817254269129),(443,1094502817254269082),(444,8929210537655118815371),(445,9187577548526832779416),(448,4169450597799847788561),(452,1558296054712647754),(457,12175256455500821782538),(458,454634856505781752285016908601761049657410),(463,12282052694),(471,193520221159456),(478,1121529913046163639),(482,8154397743114857177230),(483,130306826453197),(494,12322906976431257542726),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(501,12322888959833724805134),(515,599229175598801197092744413318),(529,916177787583101432530488442964),(530,282280555275775397087943393307),(532,9187573048773214306472),(533,1116992773615460380),(535,990912328974688403),(538,1121528812863414350),(543,1089990421130395695),(544,34155844162791870029905949),(548,113652751966364216383176756),(549,136351656902713),(555,1089959630241415196),(556,1090000316333138090),(558,103372086837123639960862807),(561,193520221225040),(562,188022394642514),(563,188022394642502),(564,188022327492678),(581,2434136767347830231678982132613144),(583,1026940026482163865),(585,4169360520861242884110),(589,136354006221005),(591,1117012018358452376),(597,1558295504352788506),(598,15200662114419358433312),(599,6174736416),(600,414379548256632864),(603,14429536280),(615,247616118703174372530829410332),(622,73450877460084016599351430),(623,106394622792062421254275089),(624,1585329197147226129),(625,34760565381073157921366066),(626,12765628834750780792858),(627,34760565381070958293868591),(632,66528238829624),(633,424),(634,32438948806682),(635,66526627987481),(636,117659959230603),(639,194620672491619),(640,194621209395299),(641,16242262243),(643,15705358563),(644,16242229475),(645,1859759),(656,109412029908202684592807978),(657,30789479956497),(663,827016490278240978391219650574),(665,1099011915244781735),(669,102814740168737),(671,2454431560583041301546289728946210),(672,13208413748962376736809),(673,102816619511955),(675,1062978719843696715),(676,13282196222757367775272),(677,13282196226605859799080),(678,1121530463137489065),(681,5906235424),(685,1080992019110232232),(686,1117020816129196200),(687,1504264403250921486),(695,5792962266562240233496),(696,517972787932479526),(697,481918149437308975),(699,1080966725309087856),(702,1089970077414260850),(703,238048294395929),(707,32947139713123221101887532),(708,1639371844329504812),(715,1099010266178748588),(728,837768498281513018),(731,136903694680245),(732,487304290122605574901487157182466651111458),(739,75264635367607107359219896),(742,500915750973232424705161973518060919259202),(743,11437508310083813441591),(744,109412029908191688335450154),(749,11878727712),(750,432),(751,9187573052623585460403),(759,1675403390463148084),(760,112443752355270242096021554),(765,133605830910133),(768,19109680895795185690677187267669344262),(773,94904624852840719457837085),(778,75264524574494942137270331),(784,12765664863547799822362),(785,63779392733266),(786,41377191158394226115694495791777071182),(788,981897978128842833),(793,134156257820765),(794,50033148035101),(795,3691380761),(796,14351864145614343323654),(797,121510666248348),(798,14499438098204019736582),(799,14315123789751604543522),(800,71946493676244855658828510660783128590),(801,15089733908562725388294),(802,15089887040847405711394),(803,1896046233139953702),(804,3023169),(805,9187577556774378307793),(806,3547451),(807,14765433011),(808,3318025),(809,3186959),(811,3318031),(813,3514641),(814,3547409),(815,2271889873848535090615370251567138),(817,3449113),(818,7315628093),(819,96217603334177),(820,3514653),(821,14647165183078376472610),(822,14794739135668052885538),(823,14499591248083033849922),(824,6174670880),(825,3187043),(826,968373983563685942),(827,9187573048773751275677),(828,6973711533054328791094),(829,73148092607368896418365574),(830,2213825487468602114080),(831,103366643761291),(833,463901001343385614),(835,34155991687194967395319822),(836,11437526324480443850790),(837,1117025764334076084),(838,544999334170386520),(839,2089335797133173826439968242941962),(840,1099011912359174291),(841,3547447),(842,614054529363309102598229131288),(843,3350841),(844,1080947478889095201),(845,827014676003959742973000204302),(846,129357276573792385525563407),(847,8929066404873380405418),(848,108202661326189092844003375),(849,80273610948709),(852,14429683745),(854,3547457),(855,3187015),(856,2028448957264014187361744988487686),(857,14647165200672710262850),(858,3318087),(859,14942313105852063088706),(860,1035908187906162790),(861,15052993570294320398402),(862,1089951383434608754),(863,4169428061659701968921),(864,1080944184179867760),(865,61479228978961233119319965065135325250),(866,1121521666105114777),(867,12212194965348715659298),(868,3383631),(869,3481935),(870,3514703),(871,120960977592459),(872,3187027),(873,129205167079563),(874,3383639),(875,3449175),(876,3514711),(878,1085492868750647441),(879,1932106368723574816),(880,3416411),(881,3514715),(882,66524144861216),(883,4026925088),(884,702641815480746012),(888,517972787932512298),(889,1116972981198831736),(891,1053922586415644778),(892,842269349062525062),(894,995415378779332754),(895,3449191),(896,871575682010211001659422326816),(900,851282596369686674),(901,3416427),(902,1117025764669620397),(903,3481963),(904,990858444381028384),(905,16376365229),(910,26391433527334),(912,420),(913,8929215044004330766538),(914,15839494325),(915,15089945614031377539106),(917,3416435),(918,3449203),(919,11437499272096421175334),(920,15369715868),(921,1089998668676251814),(925,52174511276858908223245567086349860904),(927,463901001410535438),(928,100949254004974105169363023),(929,11807033199947459985440),(930,1026919683100868776),(931,131955220938833),(932,62128581705807),(933,3383659),(934,255041945181199821217651351566),(935,50032946708506),(936,1441184320109936669),(937,8080583716077814079520),(938,8633923006042299809964),(940,981870490338172944),(942,8633918497494601515146),(943,32989308600346),(958,684627416971264024),(974,1053958323832209555),(975,3959816221),(981,544997681010171936),(989,11806425144171730042905),(990,73148646149317538956542123),(992,134156727500975),(994,837749804301860922),(996,927821796849270862),(998,7896048721899956518998),(999,6936818045462168944774),(1000,981864992377716826),(1001,70729060353993773749002378),(1002,7822338331537795268742),(1004,4169450593402606714912),(1006,297137347494716231541116469282),(1010,133605831188693),(1012,133605831123122),(1014,62126433886240),(1019,963865983741968409),(1020,1116978479696125980),(1023,131951865233441),(1040,963872582959571002),(1051,73148683042805687247913099),(1081,131953677172760),(1100,1094495120471548102),(1101,1639370194860736556),(1102,4169216388078565064718),(1103,1504246261309063238),(1104,1504264403250921542),(1105,133605830877331),(1106,12483747926),(1107,66527433523256),(1108,1116971880479072305),(1109,3383655),(1110,981886983817895994),(1111,1117019161626460249),(1112,8634062630277010899082),(1113,1117024659184681049),(1114,12617998483),(1115,3449209),(1116,36574175471422334782791712),(1117,3383599),(1118,299615948062349129858532524064),(1119,13872496542763753201752),(1120,544997684231733304),(1121,103371644061172647422779471),(1122,22952984643),(1123,8634062628076712517770),(1124,4169432583403485921312),(1125,73450730007735765633810571),(1126,8929210537655454359691),(1127,153825742750172195953045889649568328777762),(1128,3481959),(1129,62128313196576),(1130,544997684231667760),(1131,1540287703248683087),(1132,1094495670428688586),(1133,6774904233079173723743311811403790),(1134,500915584819723041118006952914951292125218),(1135,1026937277300465809),(1136,11142297321521979711530),(1137,269902968788123804504984715298),(1138,1094478076094898346),(1139,1441214006924009504),(1140,1080983767806247005),(1141,1441214007192518703),(1142,15052993573043099418649),(1143,1080949679992578107),(1144,3246987275732550680593),(1145,75264561468022127991382182),(1146,11142315338119512449038),(1147,111225640025567413313937456),(1148,1855545174051389472),(1149,1094477525801844870),(1150,16375980203),(1151,2213875027614258954266),(1152,1121523864993988761),(1153,136905506832562),(1154,75264524628593670587252920),(1155,11437526317883374059567),(1156,1080977170736316504),(1157,113811198836890),(1158,963850593868234838),(1159,891425031574052344718489354278),(1160,3514721),(1161,2892097),(1162,120409141239968),(1163,3449143),(1164,1089970077145382957),(1165,837755852756664378),(1166,120410416455834),(1167,3481903),(1168,601708682971479263127449272524),(1169,968357492030488600),(1170,96217066496033),(1171,3383607),(1172,1585317101915709472),(1173,103366643679371),(1174,1974499),(1175,1876188),(1176,4219236424356049666835867795292294),(1177,819735405792378934),(1178,75264635376617605148623000),(1179,66195588530440015264727179),(1180,3547439),(1181,411078048925822023393198867443441444667426),(1182,1117010367546572857),(1183,125359158419656),(1184,1117010367546597430),(1185,47834058006560),(1186,113810192179339),(1187,113812004143243),(1188,16309330098),(1189,963869287847886934),(1190,14315123807345938333762),(1191,1876156),(1192,96218006110347),(1193,136905506881720),(1194,2892079),(1195,819739254083076150),(1196,110016271317445334008168491),(1197,136905507045564),(1198,102814740168794),(1199,1098998170074448028),(1200,136905506963634),(1201,2213825487468333629454),(1202,2892111),(1203,136905507012824),(1204,136351656386614),(1205,8486484121853924925523),(1206,8929260079443331440723),(1207,1089951383904444530),(1208,1035930179346415677),(1209,1089973374874959933),(1210,8486321992267675230262),(1211,1089957431755284594),(1212,16711983288),(1213,3481969),(1214,1089984367172657233),(1215,1441182670238515217),(1216,2028466291749516073564784185065478),(1217,102816485359786),(1218,120409074057386),(1219,8486484158686758821927),(1220,1914091969341636678),(1221,9187577558973266985127),(1222,2028404384168196360188290012364806),(1223,8634062628074497925258),(1224,128657558978707),(1225,2170465435547780508135207559380998),(1226,13872496542212319518776),(1227,16241279009),(1228,1693419988129865753),(1229,11142315338119445266446),(1230,1117021357562339383),(1231,66526628208720),(1232,136349642858551),(1234,9150639005139001606187),(1235,1089955231725305970),(1236,120409073991837),(1237,74962293209714411527602344),(1238,136905036882101),(1239,120960977617083),(1240,1896078671618916402),(1241,1396172513092231215),(1242,12282052632),(1243,13208332681418425950255),(1244,6174736409),(1245,70729060313450381449445510),(1246,932356183070220359),(1247,1441218404903419936),(1248,1878064824006098994),(1249,13872496541113814548536),(1250,1630361895557636173),(1252,1026941125658230984),(1253,134156593750204),(1254,1117027414004408500),(1255,176475374805042),(1256,1121523313292009641),(1257,11585037196439035723823),(1258,8855473083357954695207),(1259,13355929156955920621615),(1260,113259361976353),(1261,9187541523578440220872),(1262,119856431841313),(1263,11585073225236054728730),(1264,1441182120080048145),(1265,133051175747698),(1266,1103514963975757970),(1267,1116971878398484496),(1268,14764843069),(1269,1099008064873668765),(1270,9187573048776301666488),(1271,128652524994593),(1272,828762946549137542),(1273,136349643120727),(1274,136353804386393),(1275,1089990971155439762),(1276,963883580156223566),(1277,113809252540462),(1278,131953073455153),(1279,131951059410991),(1280,175925887434777),(1281,1094495120404332698),(1282,94018982756491),(1283,427413596380028176164827685574127175155752),(1284,134704738697353),(1285,12322888959833657188366),(1286,481917599077490714),(1287,136903694032953),(1288,128653061865505),(1289,9187577558973267247304),(1290,1914089222441615402),(1291,2028404386284037923462673126735878),(1292,87971266175115),(1293,1441214007192444960),(1294,1094477526070542490),(1295,1085497268139327537),(1296,15839494205),(1297,15839469781),(1298,990912329109119178),(1299,1950115267258802223),(1300,120407261823115),(1301,8597218685024632193230),(1302,1053925882802675799),(1303,117659489140822),(1304,517964540790104090),(1305,1099011914909311159),(1306,129207314784410),(1307,103366643826845),(1308,1094498968963555482),(1309,7674696810111240904840),(1310,9187469458284666486870),(1311,120410617782426),(1312,1094498968359362743),(1313,8855274888140710928435),(1314,52176945458194211648724393209652174875),(1315,481935743771099215),(1316,2028466290842674116885172300431366),(1317,8634067138824709456076),(1318,120409141239986),(1319,15436898511),(1320,16617114724944771795730637837180223498),(1321,2028466291749516060052333485178886),(1322,134702725243050),(1323,15235211402),(1324,64640729236572871077548868048787881999),(1325,120407261945998),(1326,1099003668102447292),(1327,14315123789751940145186),(1328,102815746965565),(1329,1117025764669882573),(1330,1657386792527921231),(1331,1121523315305160857),(1332,409875948562153501),(1333,8966176068551893532811),(1334,1585333594590093344),(1335,1540294300586926150),(1336,1974318),(1337,1441184319908610073),(1338,14905419600110645796898),(1339,75264635318065312367788238),(1340,75264635367604908268863694),(1341,10335928353),(1342,1094495120471548039),(1343,8892398117600668303566),(1345,102816485294234),(1346,8486475169637500305608),(1347,12684034080),(1348,819754099772031030),(1349,1657386792527716399),(1350,8486331036855090659496),(1351,8929206035155875692742),(1352,13208413754460270772294),(1353,1094495670428459155),(1354,1121528264047395029),(1355,1121528812863414441),(1356,1121529913046130869),(1358,136905506963666),(1359,136905507045596),(1361,132504976212014),(1364,1121530461929537689),(1365,1058466323049701515),(1366,1089954680358510679),(1368,14631510227),(1369,12322934004626561294410),(1370,1121514518809747640),(1372,75264598406561664846864536),(1373,1080983771161509969),(1375,123616539322239865447612450),(1377,8929215044004330725581),(1379,10470228001),(1381,134155184070813),(1382,1044952773643403353),(1383,1666466560019808338),(1384,2434166482744992868098160277864488),(1385,120960977551547),(1386,981904030141407378),(1387,134156593365165),(1388,1099010266179010764),(1389,75264487762133718606119112),(1390,129757137567861),(1391,4169432579003828797472),(1392,1117025764334338260),(1393,103366642786331),(1394,118761684885575),(1396,130305953980587),(1397,120960977551507),(1398,175934545535008),(1399,111829881547431942942285874),(1401,136904768413877),(1402,16376103005),(1403,188022327492633),(1404,842273196279382070),(1405,122407428963142850071593026),(1406,1540294300586934359),(1407,1540279456911450119),(1408,13577650377108824391728),(1409,125359158263965),(1410,1094478076094660755),(1411,1026919682631098536),(1412,136903963140277),(1413,1085497268138287153),(1414,33853944681719847509622818),(1416,1121529913046163637),(1417,75264598474123358187970760),(1418,103367400792108542938767439),(1420,846779546028318867),(1421,8523422704279586791623),(1422,8929070911221921120426),(1424,1089975025887764626),(1425,73146911988722182323912850),(1426,8929066404872709161106),(1427,9187573053174482428104),(1429,8117409653533988569228),(1430,136903694655641),(1432,1090000867967975594),(1434,544755278406032920444406988938),(1435,9187573047676253159636),(1436,4026990624),(1437,599233709255209296722970951818),(1438,599233709292125307270466224332),(1439,1094477526137757862),(1440,1026941125658214554),(1442,9150666042681831686176),(1444,1103503417291391130),(1445,134156593627341),(1446,1090000317138444475),(1447,8929215044004330766411),(1449,8892393620597372199057),(1450,132505916776636),(1451,129207381631133),(1452,111230178262397112317435952),(1453,1121523865061089449),(1455,9187573048775831920855),(1456,1094478076094898330),(1457,1121529911972421813),(1458,1080977172481056822),(1459,1950085030084952078),(1460,119857237147681),(1461,995415926386376732),(1462,842273747042099354),(1464,12013617286),(1465,8412701700842472407194),(1466,8966135548799832473746),(1467,10268786742),(1468,119311374590104),(1469,8929066404873044705419),(1471,1094498968963571890),(1472,1094498968963571893),(1473,73450582456316567458594962),(1474,247724370334842905),(1475,119861196963930),(1476,11142099159290017587238),(1477,12322888959833657434129),(1478,120406858768467),(1480,13208386729564038815782),(1481,950361788171845811),(1482,927827294809628700),(1483,13208337187767973437478),(1484,136905507012792),(1485,12282323082),(1486,9150639029324163661929),(1487,1116991675178483832),(1488,13355924648408021327914),(1489,132505916514461),(1490,13651113095330339184727),(1491,124806650757288),(1492,8412557571359201657000),(1493,1099011914909573335),(1494,990912328102273181),(1495,1094477526137757831),(1498,8154424767462272884882),(1499,846779546565165203),(1500,1396179110363332663),(1502,1094495120404078731),(1504,103915124400186),(1505,9003105611335123452051),(1506,8892357580804700209309),(1507,927840490828922958),(1508,8486430115490425069607),(1509,9187564044323275612333),(1510,8929151952371149299727),(1511,8633913996085943459883),(1512,8928908745346887942176),(1514,8043483057952845250653),(1515,5756041755717075517473),(1516,68915413320611903751454753),(1517,85772108693537),(1518,810742502202146832),(1519,1035926881885814886),(1520,9150620988537844391975),(1521,1396148323769171987),(1522,428),(1523,133605428469948),(1524,16711983320),(1526,9187406391946964574286),(1527,175929981108249),(1528,963866538062061654),(1529,413),(1530,103366643679389),(1531,6863017558368784269427),(1532,75264487744095128357609640),(1533,1445717610041507888),(1534,113812004118673),(1535,411078048925814595148352666896638757109794),(1536,96218006110353),(1537,8892294512816187121750),(1538,1914089222441812010),(1539,10537279627),(1540,8966135553199758000274),(1541,792729753094307879),(1542,8194885798074592952539619394846749),(1543,8892357563211104788625),(1544,1657386792527462417),(1545,2292159898610926742703633380810786),(1547,599229175598796675348692066443),(1548,3758546994),(1549,63225878470681),(1550,7895994656711577985110),(1552,416),(1553,32989040082969),(1554,503637843795665278203456558679590902759458),(1555,238048025960486),(1556,1396179110363324454),(1558,132505916629165),(1560,1121529913650503862),(1562,1121528264315543731),(1564,12683968544),(1565,117660227674198),(1566,1116992772810154000),(1567,1639371844329496620),(1569,96723215973965194959642656),(1570,4169450600000951541792),(1573,15052993575241854238749),(1574,9187559541273404022956),(1576,123616354679154344234074141),(1577,544759813611972031365770264710),(1579,206716307021912),(1581,8966158054153451397289),(1583,73450287285873046319087750),(1584,12550668445),(1585,8080601748622762098766),(1586,8707655931444491026493),(1589,1121529913650028701),(1592,10470162465),(1593,15906685155),(1594,1612413468081176614),(1595,1121529912375025817),(1596,108202698242195238399959087),(1597,1693419987324821559),(1598,13208332681419566997542),(1599,1117005969499996217),(1600,9150404814659709632569),(1601,1121530463137374361),(1603,129757070459037),(1605,1080962878159519856),(1606,113260167282721),(1609,594245071879327059109264850984),(1610,94902890714780953148211239),(1611,9003105606937009922230),(1612,122407096840672632358789126),(1613,1121529914052772009),(1616,1026919682966642856),(1617,108203104088588605979025455),(1619,9150639005135377129515),(1620,73450656238788712510881960),(1621,1094498966950027442),(1622,8855491099955487432747),(1624,9187577544676797251736),(1625,9187442422394056515736),(1626,131951596797985),(1627,981883686357368922),(1628,73148092724462484783751307),(1629,8855473044873370263623),(1630,1117005967486820430),(1632,1116994972370542650),(1634,136903694672053),(1636,1035911484024758359),(1637,1080949682677350433),(1638,8929075414271926919334),(1640,1089984369185931345),(1641,123314603015261730619539481),(1645,14564311239),(1646,1085497266528452713),(1647,1080981568514555993),(1648,1053959970750283865),(1649,963872585039945786),(1650,963856092365529116),(1651,120407261847691),(1652,8486484108109022879815),(1653,9150512881256066572303),(1656,8486484144393913065499),(1657,842273747645841542),(1658,9150548929847785488473),(1659,1117024663345430617),(1660,1117010367815032890),(1661,1117012562409136157),(1662,12322934004626561294350),(1663,36574175471422334178689049),(1665,102264782405665),(1666,8855473103705027756171),(1668,1103502318786551962),(1669,842257802512646278),(1671,136353804640345),(1673,102814740168732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc419f8bc90ae1 0x213c424859f151e 0x1894421841b1082 0x166c2f486230bfa) (w 0x18962ce8435109e 0x15c400c803f1319 0x2f24341856d0446 0x167c58e87f10396)) (q (w 0x96c12886250c4e 0x21142f485ff0baa 0x1cb442487c71066 0x247c610870b0e42) (w 0x166c21a880909e6 0x16744278615103e 0x149c5e48aa28c2b 0x212430a86170a6e))) (q (q (w 0x166c21a87210dfe 0xc2c13746158b3a 0x2cb45f680bb15ae 0x17cc49a85e10bc6) (w 0x9be2ce843512a6 0x9bc42784fd0c29 0x167442485610a0e 0x1664425426f8b36)) (q (w 0x2b7a137c59d04de 0x25ec2794615846a 0xd161a285248c4b 0x23da3f0c2410b79) (w 0x1fc6279808912f6 0x22247bc6d908d1 0x236c1ef4935846a 0x26364e08c2091b7)))) (q (q (q (w 0x32c60380c71219 0x270650a84f29347 0x1ea40a789a30f11 0x5443b349c78292) (w 0x298419049c7938e 0x2caa50ac2330d5a 0x285437a4a618986 0xfe453089c7075e)) (q (w 0x20c022804b1082 0x4fc3b380cb121a 0x54c61d80c71346 0x292022cbf10fe6) (w 0x4ba022c0450212 0x271c338412f817e 0x1604185895a942b 0x29845fd832294c3))) (q (q (w 0x186c4a585370562 0x29864e381c50c2e 0xa5630b82950c3d 0x165a30bc70f09e5) (w 0x14142fb817d0b5e 0x18418480611622 0x16a43f687f28a0b 0x165a2fbc9c705ee)) (q (w 0x5dc2d785a10be6 0x10143384a818bee 0x254c362837a9537 0x2a8e2f988571543) (w 0x2a8c53086c505a9 0x17cc138895b079e 0x215c03087f3046a 0x16a42828a810bee))))) (q (q (q (q (w 0x16a43d587f28a0b 0x1414430880b138e 0x17de11a86368a0b 0x8d44e38b850f11) (w 0x32c3e6813e94c3 0x28523e6c0c702ae 0x24f44734a158992 0xebc37a89530d5a)) (q (w 0x243446686cf0986 0x46c09f80cb01e6 0x1a44208a1510a6 0x1ea43e68767080a) (w 0x271c5308045018e 0x19c3f9880b031e 0x1b144a9404580c2 0x1b3e66983ae81e7))) (q (q (w 0x31c065892b1219 0xadc17b878902ae 0x18411a889d12c6 0x1fcc405818f138e) (w 0x111c10147cd808a 0xebc04781b706da 0x24427086870b7a 0x244432d840511f2)) (q (w 0x89c45d871f0d0a 0xa8c152827b046e 0x8dc1138681122e 0x63c02287cd0ece) (w 0x271c41a87cb10aa 0x1fb2022c7f31016 0x6de4e3809185ee 0x2fd448a85a70e01)))) (q (q (q (w 0x271c5f981b70dd6 0x11403087f310b2 0x494034808e836f 0x1fb433888410cba) (w 0x1d9c20285a70bba 0x1e240a981570f52 0x1fcc11a89c70bee 0x11442c880b036e)) (q (w 0x23e05d8272808b 0x24d205dc405075d 0x11415887f3138e 0x4962618670808b) (w 0xac40dbcc270bb9 0xfdc09542039016 0x9ee4e38473046f 0x21045f986eb12a6))) (q (q (w 0x80c0db893d0b56 0x80e022880b10be 0x9ec1b6c5ab1081 0x16ac022427b808a) (w 0x15c453388588bef 0x1c6c185889b147a 0x16040ff87270c62 0xda41b08a650b7e)) (q (w 0x21041fb812b0916 0x130c26584cd0bee 0x20d43e5885500c2 0x1c7c15982b9138e) (w 0x80c5f986eb04f6 0x24f440582b70f12 0x17dc0d7836c8bef 0x2fcc3758045138e)))))) (q (q (q (q (q (w 0x804608436d8f52 0x1d9c1208321060e 0x1c7c1b681231346 0xacc3c48bf30d4a) (w 0x1f2c42a82b7056a 0x18416c880b138e 0x1c8413e864686db 0xc8c0fd823f060e)) (q (w 0x48c5f986a5063e 0xb644e387cb10aa 0x100420b86b68bef 0x13243a783af05a2) (w 0x46c4298c210dc2 0xa7c12682ef01f2 0x8fc0b78721122e 0xc8c17b81fb0606))) (q (q (w 0x215435286eb063e 0x1ea44e388350f96 0x202c101836d0bee 0x17c2101cbf300c2) (w 0x299c42f885909fa 0xc2413d894b12a6 0x1c9c3c487390616 0xadc15c82b3053a)) (q (w 0xc7c19082b1127a 0x1f2c42a806105ee 0x1a94101880b138e 0xb46390872d0dd6) (w 0x165c42c85e906e1 0xdb62b0817714ce 0xeba2fbcc1d10bd 0xa7426180890b6a)))) (q (q (q (w 0x252c2c0836d0c62 0x2c740e581e10ad2 0x1142d7880b138e 0x1cb4279870f0406) (w 0x217c13d80610e42 0xdb60be8c4c8407 0xdb402285f70405 0xdaa101c5af0ac2)) (q (w 0xb4c3488437096a 0x17cc28385e1152a 0x80c282895304e2 0x1142d7885704f6) (w 0x19c2101c0610ac2 0x191435b8c4b07fa 0x1204242830302de 0xcb418f823f0476))) (q (q (w 0x2154430893d0dca 0x202c4e388350f96 0xdae36789b884f7 0x312c20084870255) (w 0x8ec181864506d6 0xadc31b831f047e 0x215413d82030f12 0x202c4e388350f96)) (q (w 0x80e16886eb0d4a 0x8ec183827d1831 0xadc31b831f047e 0x80c3d489a30f12) (w 0x202c4e387cb10aa 0x80e352806105b2 0x9042028b010175 0x1bac4e382030ece))))) (q (q (q (q (w 0x80e5f982d10e3e 0x11410185a510b5 0xc2452a862c808b 0x9ee0d9865e8407) (w 0x2f92168c29d121d 0x114517436b8d9a 0x18bc57685c68a0b 0x314462545c78bfa)) (q (w 0x29b418f89a30f52 0x171c430893d13ea 0x1f2c42a8231045e 0x1b743f989c7106a) (w 0x130c022885d10ae 0x171c43045e188e6 0x1a9440585e10dca 0x215c36e8bf30dd6))) (q (q (w 0x154c23986710986 0xfc44e3804510ba 0x1bfc39045c78a0a 0x217c42d8ca30bc3) (w 0x1d9c1018c028bef 0x1cfc11180690396 0x1674420822d0b86 0x80e2cd8859031e)) (q (w 0xf64429812515a5 0x16042b383830716 0x271c03082030b92 0x15c427e859d1082) (w 0x14dc42f818f10b6 0x1fcc2cd88590bee 0x1c3c2ee89391016 0x11442e859909e6)))) (q (q (q (w 0x8cc11341258a0a 0x4942e3876700d2 0x21040c785dd1272 0x202c2cd859d10b2) (w 0x14143f9804510ba 0x80e1c589c0824b 0x21741588c9b1279 0x17722e1c125008a)) (q (w 0x93414f85c78d26 0x2a1c030880b0eaa 0x17ec0c7894b0b86 0x166c2cc892d10b2) (w 0x202c4e385050fe6 0x184092804510ba 0x179c05b8bb48a0b 0x1b742e445c385de))) (q (q (w 0x8b43b385370bef 0x1cf4191897f0c1a 0x93414f89270d4a 0x24b442c818f0b86) (w 0x1fcc430893d0b36 0x256c31885e90bf2 0xc2c2c98ad70b3e 0x215c40589c70a0a)) (q (w 0x184092804510ba 0x12d405c8436808b 0x32ac3aa406188a2 0x9940be8599125a) (w 0x106c1c584aa8173 0x4964068809102a 0x12ae23a84770d75 0x141640d89c31025))))))) (q (q (q (q (q (q (w 0x1b9a2fdc36b0e81 0xd3c5f2460d85fa 0x294c087434f868e 0x14040c8852a8c8f) (w 0x197e2d480728cbb 0x20c230bc6170ad9 0x79c59146818572 0x172c38646858da6)) (q (w 0x1a4611a82228d0f 0x1c72324c6491515 0x1b3e417888f03aa 0x2c08e879d1161) (w 0x19263248a1a8e03 0xbc2386c4d51759 0x2323a0c30d0212 0x2361788b1d00a2))) (q (q (w 0x28da122c2451125 0x79c33f47cd861a 0x212457788408cff 0x202e421884f1096) (w 0x119241ac47b0ead 0x1c8436b84af171a 0x14dc11a85be913b 0x243e0958acd19be)) (q (w 0x29ba48ac0dd19e5 0x8240f6492b868e 0x10342e442098136 0x3d450480350b22) (w 0x21a201ac1c906fa 0x1eca07ac86d06e2 0x138c3fa41c986e2 0x20043f987fd0ff6)))) (q (q (q (w 0x1dbc1a7876686e3 0xd3c4b6846486fb 0x138c4e3832089c7 0x1b5c39686a51016) (w 0x16644d7872117e6 0x189c2ce8cdb0e66 0x11cc07082f105ee 0x1fce034837c89c7)) (q (w 0x8943f9859d1015 0x1c842ee872d1272 0x79c2cd840706e2 0x92427181cb05ce) (w 0x11cc01a89e5045a 0x78c2ab8a970c32 0x25e42cf80e1022e 0xaa41338269049a))) (q (q (w 0xd648a8005055a 0xfbc17b80530119 0x154c47483f11436 0x4fc0a08c07095e) (w 0x2fcc35281170106 0xfbc1f8890e83cf 0x1b9c17b82f100a6 0x244438f81e713fe)) (q (w 0x4fc0a08be517e6 0x98423981170106 0xd406682ad0552 0x245400282ab04d2) (w 0x5042a944e381c2 0xfc408b8083027e 0x1fd64ff86e68fe7 0x14c04682f703ce))))) (q (q (q (q (w 0x50413087f307de 0xd408b8083027e 0xdc4271861f0532 0x93413482ad0b56) (w 0x38448a80050552 0x79e36c8be4811b 0xfc446f89ff0b7d 0x156419e839b07de)) (q (w 0x11cc04181e3152a 0xa6429b8bf30e3e 0x187c66f8517000a 0x245406682a908e6) (w 0xa6604680e1006a 0x23414c87f70efd 0x169c2d580cd01c2 0xa661ab81e2811b))) (q (q (w 0x140c07080050b5a 0xab448a8035011a 0x1d040ad408d84d2 0x90e10687450486) (w 0x2044a8822b0f9e 0xab4130808d03ca 0x245408b80cd000a 0x145c24e861c811b)) (q (w 0x23419a851b0676 0x23606680e10552 0x3d62eb841b01e9 0x19fc17b82d70fd9) (w 0x1fb40a08a1886af 0xbdc08b807b06ae 0x337c57e43578cfe 0x21ac42e8be50db2)))) (q (q (q (w 0x2342d283571126 0x334070803504d2 0xa64682408d922a 0x1415682a912f2) (w 0x45c41b8503006a 0x9a407088cd06f2 0x24da01ac915011a 0x4fc4bc80350486)) (q (w 0x23420382e7182e 0x9a407080cd022e 0x14154826104ce 0x114c21d4035922a) (w 0x90e4fb861b011b 0x986002811f18a5 0x1f7214cc2cd18b5 0x11ec23342ad86ce))) (q (q (w 0xaae23682aa85cf 0x2d842e184b501a5 0x290418585930c62 0x24b42ce82690fd2) (w 0x318c44e884086af 0x2a5c558846b159a 0xac44288baf0aae 0x2fcc352831f17de)) (q (w 0x2f1c2cc875505ee 0x29042cf80b906ae 0x53c0738269125a 0x47c46540e78b3a) (w 0x34406a89f11812 0x2f1c07387870596 0x24b405c88a306ae 0x9a42cf859b0b3a)))))) (q (q (q (q (q (w 0x39e208810e81ab 0xb2e2a182071169 0xd5e47288b502d1 0x2d416582eb1481) (w 0x69a165c00b0a86 0xa5c0ca87c10a66 0x11fc145419582f2 0x1e1c14c814310a2)) (q (w 0x21345e387a71082 0x169c03d88451066 0x35418585cb0b52 0x3740ca80cd01c2) (w 0x5a206ac30d04d2 0x317a0caca1d1196 0x3540ca81170236 0xb2c13480dd01c2))) (q (q (w 0x13c06e835681ab 0x134c56140d581aa 0x1d743278272832b 0x2b4c3ce8b2500a6) (w 0x1a7a0d3c9af0236 0x134c531428b82fa 0xa6623c88be852f 0x2972165c11d0fa5)) (q (w 0x4b2175c3330bfa 0xd4157437188f2 0x22342fb8770855f 0x27c21bcc2350466) (w 0x2c165426184c2 0x39e1a380e68597 0xe6e0ce82cd055d 0x56a1abc04f06ad)))) (q (q (q (w 0x8d46564407815e 0x138e67386f688db 0xbaa05cc59f0171 0x2c46342eb8676) (w 0x14ce00587d28a07 0x7a22a1c59f0cbd 0x143c13d41e9873a 0x156608b867a84f7)) (q (w 0x1a12194c3290c01 0x7e44ac45c38016 0xde611683788bef 0xaaa1acc61306b1) (w 0x180c06442ab804a 0x18061648bf88193 0x49a32fc11f1971 0x21dc1bc41278c06))) (q (q (w 0xd662f9835886f3 0x2e9a33dc5510a0d 0x18bc33fc30b0612 0x1a7e28785268d0b) (w 0x146443f80d30c55 0x33a4429479d8a36 0xaba3e0c8db07c2 0x1a43b947cf830a)) (q (w 0xea61e183a88fa7 0x263439580f512d9 0x1e0c162883081eb 0x276186809c8787) (w 0x1d123f9c30116b5 0x25841388a9f042a 0x1fde12087f08e8b 0x2252340c6811009))))) (q (q (q (q (w 0x22523fdc8170572 0x2a7a3fec85111a6 0x1b9a41bc271042a 0x32f467f48a38482) (w 0x2124426878710a2 0x232e29f827a918f 0xc8a46dc347021d 0x1aec0b787270582)) (q (w 0x1302472c48b0d6e 0x154a081c4bf0206 0x32ec426490f829a 0x4b434c8462922b) (w 0x24de1fb882c8d33 0x227c1da83270729 0x4a61b28128872b 0xed640a89bf1121))) (q (q (w 0x71249ec38b07bd 0xbf43d341c58be6 0x25660ea884a9297 0x1e2a4b1c1d50ebd) (w 0x714214496d856e 0x26fe0cf82ae9347 0x270643582031119 0x16f23f0c3fb0fc1)) (q (w 0x2b8c4c649c3846a 0x14924f2c41b1462 0x280c069401b8036 0x3f417e875e93ef) (w 0x28560a887769413 0x154c5ca84c90c51 0xb143bc4629895e 0x297c5c4863e9433)))) (q (q (q (w 0x1a0a517c2b3056a 0x11920e9c1d300d6 0x28de36a89270b9e 0x28f61d983bb0acd) (w 0x6b60da81ad0a4d 0x10a22c3c3690b0d 0x254c0e28be90526 0x135c5f3429384e2)) (q (w 0x295664b861a89af 0xc4a52ec1490ef1 0x76c41b8271077a 0x20ac27e882883b7) (w 0x25d64ba8814877b 0x2382530c4790aa5 0x1b341f14a6f83aa 0x159437f86a09503))) (q (q (w 0xdac1f186830e42 0x20dc1494565868e 0x1041a586b08527 0xd7c21084171742) (w 0x13f427283e3147a 0x1b2c1c5893d148e 0x2f9437184f30e1e 0x10862f98aa086bf)) (q (w 0x243a358c4c3133d 0x8452d490f87f2 0x2a8e2298ad89543 0xe4a312c6250b7d) (w 0x14441db82010d8e 0x1b1e261892e8727 0x2152102c2050411 0x1434431887d174a)))))))) (q (q (q (q (q (q (q (w 0x3d461042098a26 0x21564fe808881eb 0x11924fec023055d 0x8b46324aa58db2) (w 0x2322553c323063e 0x2d460448c9846a 0x1722520c2691482 0x154a557c3cb079e)) (q (w 0x8da3f8c2350fe2 0x1bca489c8e71226 0x2eaa55bc0df01b2 0x10b425e8b751692) (w 0x1c2431385e4957b 0x41c08286f29583 0x2b261208770958b 0x37c25b814d0021))) (q (q (w 0x1b2444f414d81b2 0x10c43844ad78dd6 0x9c42f98a9d0bc6 0x4fc08b86bc8863) (w 0x1c26063896f0196 0x854109801d0b91 0x53c49a8800803b 0xd9c4654213858a)) (q (w 0x229c14481fb089a 0xee459c808909e2 0x1f8c170812d0256 0x1224162814f107a) (w 0xfcc46542138426 0xa240fd844d06ce 0x22427888a70aa6 0x20f43f18b3917a2)))) (q (q (q (w 0x1e5c24482c5029e 0x84e1098796842b 0x1edc41783a30e19 0x36c18282fb0d7a) (w 0x217c472884f01ba 0x1a9447c83f71032 0xaf42418aad090e 0x12bc5f986710c6e)) (q (w 0x1f8c11a89350fda 0x53c400887d107a 0x155c48c40db8f2e 0xaf430f85b70c8a) (w 0x21f43f182b10582 0xeac02c81348b6f 0x10bc5d68331018a 0x1edc08884d5178a))) (q (q (w 0x29d417582790606 0x16dc59c808905ee 0xfcc2cc88ed0d6e 0x19c42398483090e) (w 0x1f8c2ce884f095e 0x200443f887d107a 0x224c44b8797029e 0x26e2062c21301b6)) (q (w 0x1e5c062885f08f6 0x29d42db8322818b 0x20f43f188ed0d6e 0x225c0a7880110fa) (w 0x446243848308e6 0x4441d983bb0ad5 0x29cc2cc888f03aa 0x2fcc338870f0d4a))))) (q (q (q (q (w 0x31441784af09e6 0x53c40080db1126 0x26ca062c2130f2e 0x38440c80db856e) (w 0x1774349859b1112 0x1e5c556885f1002 0xac40c288f28223 0x18dc19186cf1032)) (q (w 0x20042ee86ad029e 0xeae18a873a826b 0x25cc6628ba30af9 0x206454b83ab1672) (w 0x222406d82d910fa 0x4d411782310b36 0xb643268693112e 0x20042ee888f03aa))) (q (q (w 0xbdc5aa40db829e 0xadc1d541359672 0x21f41178231026a 0x223c0ea85dd0c9a) (w 0x2f144b941359002 0x124409a832105ee 0x1ab443f848d0602 0x18ba1d5c2d90bba)) (q (w 0xbdc158818504ee 0xc8419186cf1032 0x1774356814f0c6e 0x2cf213bc2d91002) (w 0x4d4400843f0b3a 0x225c06d83ab04ee 0x1fcc0d340db829e 0x164420888db10be)))) (q (q (q (w 0x15f42ab85c914fe 0x2c242ce884f185a 0x21fc116859b1112 0x20bc5f286d9112e) (w 0x53c2a983f101b6 0x72c16e41358986 0xac415781850e3a 0xc84191881905ee)) (q (w 0x36c41781350c6e 0x53c06284c30222 0x1ab410988970f2e 0x4462cc88010bba) (w 0x3740e58bb704c1 0x2a2c0c2884f0e3a 0x8d42618665055e 0x2004279897b05ee))) (q (q (w 0x234c2d1884e826b 0x9dc17d864511da 0xaf440c8135105e 0x18dc47c82b10582) (w 0x8d449a87ed17e6 0x20f43f181111126 0x1e5c0a7880110fa 0x3142618213112e)) (q (w 0x213c10e8202818b 0xc1c13e859d053e 0x18dc59c822f0462 0x162c44785dd0d26) (w 0xb6418686310b02 0x1edc261887d0fc6 0xadc49a88930992 0x154a088c14f1002)))))) (q (q (q (q (q (w 0x191435b88ed07ea 0x8bc11882f914ea 0xadc0a786371672 0x24d42ce8892826b) (w 0x4d44278801056e 0x13142638111105e 0x200443e883d0fc6 0x9f414f4111829e)) (q (w 0x1aec4448645031e 0xfcc11782310b36 0x2ce42418487122e 0x12bc39086710c6e) (w 0x224c43e883d0fc6 0x53c40082b7126a 0x11cc13741358f2e 0x224c5e884af112e))) (q (q (w 0x53c40082b7126a 0x1e5c4368111026a 0x1f3c3484111818a 0x4d617d81f5105e) (w 0x100444b86bb0c8a 0xaf426284c7123e 0x154c15882c1058a 0x24d43f684af09e6)) (q (w 0x20f43f1859d1126 0x21b40a7880110fa 0x23e409a88e4834f 0xac415e891f0d4a) (w 0x24d43f684f317e6 0x21f441e87e3046a 0x121c241814f1002 0x224a09ac489112e)))) (q (q (q (w 0x122444b8135086a 0xf5c0d38473155a 0x44440c80c50f2e 0x164c5e585c8834f) (w 0x19c42fe8af48427 0xbdc10983f10dba 0xc8c500857d045a 0x21fc15882c9059a)) (q (w 0x84e5f986a5029e 0x120c55684870849 0x223c0968a4709ca 0x164c31885990986) (w 0x24a4371887d0afa 0x213c0a78be51222 0x1e5c062886d034e 0x152c10e8b9684c3))) (q (q (w 0x1fcc381820310be 0x17245aa866f0b02 0x130c26283f51112 0x12bc2a9859b0dba) (w 0x1864239888f0bfa 0x20f42ab8a970b32 0x1c8437f887f10fa 0x16bc5f289111252)) (q (w 0x2004118822d112e 0x13240cb830684df 0x11cc4e584af111e 0x9e466285ff161a) (w 0x1f8c17b826f04c2 0x84c279870f10fa 0x24a42d78215112e 0x213c0a78be51222))))) (q (q (q (q (w 0x21b40888819034e 0x8c41178797018a 0x131457d42619002 0x191447684af0aa6) (w 0x98418f82bd14ea 0x20f43f1822f0462 0x24a45f986a510fa 0x53c4008be51222)) (q (w 0x213c062886d0f2e 0x1f3c1114261834e 0x200417d81f5105e 0x13141fa86ba8447) (w 0x24a447684af0aa6 0x1b9a137cbe51222 0x247c400822f0446 0x984191422389e6))) (q (q (w 0x1a943f18645057a 0x20f443e826f17e6 0x225c43682130446 0x69c42785af042a) (w 0x53c06281111032 0xb0404440c58f2e 0x2ab409a42138462 0x31444988d3026b)) (q (w 0x20640d3884f0426 0x1e5c0a788010222 0x154c09a8818818b 0x1e5c0a784050c6e) (w 0x200406287750466 0x23b41e080928223 0x196c338855301d2 0x166406d409397ca)))) (q (q (q (w 0x132c261886d060e 0x23b435b84af098a 0x5bc04983ff0806 0x206444b82230c8a) (w 0x1b9c15882c5057a 0x20f43f185230c6e 0x1dd4119814f10fa 0x122447840939002)) (q (w 0x1e5a06dc14f058a 0x44444980c50126 0x53c29187748127 0x1e5c06280930582) (w 0x6d446740939002 0x25ec31289c306d2 0x25dc04940c589e6 0x32c67389a681d3))) (q (q (w 0x20ba088c09302ae 0x193438487b70c16 0x223c2ee815701d2 0x24c11985990eea) (w 0x265c3f6889310da 0x4d64cb86e71002 0x1dd40d3c2330dcd 0x265c40081350222)) (q (w 0x111c1008586826b 0x2ec27089c30b7e 0x101411986f50e52 0x182430f8896842b) (w 0x1ab44bf82b108e6 0x15842cc8893042a 0x20044cb883d026a 0x88e29b81110eea))))))) (q (q (q (q (q (q (w 0xe0410083bf11c5 0x8cc43e87e30446 0x1ab44bf81b50502 0x15842cc8893042a) (w 0x20044cb883d026a 0x101433881110eea 0x1dd44cb85991126 0x27a409a42158222)) (q (w 0x85431242238986 0x8cc2cc8893080a 0x85640081110eea 0x2ec27084470189) (w 0x148c119840511f2 0x2b42062cbf30dd6 0x9860da83690c12 0x16442ce89051495))) (q (q (w 0x33c42f42778c62 0x9dc44b827988f2 0x19c42a984c308e6 0xac417b809310fe) (w 0x148c14080c51126 0x1dd410a888f026a 0x21f440089970222 0x334213bc7e3107a)) (q (w 0x31444982770b3a 0x85444785230502 0x20f43f181110eea 0x4d44cb880110fa) (w 0x3a438489728223 0x24e09a809302ae 0x213c6688bcd1279 0x2f94366809310da)))) (q (q (q (w 0x223c2ce81111002 0x148c14080c51126 0x21f441e87e3111e 0x1dd409a89971002) (w 0x88c4e140c58126 0x10145f986710e3e 0x1dd406285991126 0x24e40089970126)) (q (w 0xeec47140c58b4a 0x446574863081d3 0x278c09ac10712a1 0x224a10ac09302a6) (w 0x24c42788d30b3e 0x37c42f8aad0b56 0x88e4f189970126 0x300213bc5ab0125))) (q (q (w 0x21b43ba84c908ae 0x213c28184af121e 0x36442f8aad04ee 0x1e5c11186bd0226) (w 0x265c04989e3018a 0xbd401a80728447 0x2c00285a9164a 0x24c11181e5022e)) (q (w 0x263a111c0930b3e 0x119a1c0c6bd0162 0x167c04943ab88fe 0x296c137886c8767) (w 0x1c9c3ba815500fa 0x1f8c15b80890482 0x25cc049887d107a 0x8543cb43c185b2))))) (q (q (q (q (w 0xecc44989730782 0xf0616c8277109e 0x3ac42f847d0051 0x405180e101da) (w 0x8fc0b7825f0ca2 0x21f43f183150482 0x217a000c81904fa 0x97c07080a911ae)) (q (w 0x1e5c00080890582 0x25cc33186d7042a 0xf0440c872105f6 0x213c449887d04fa) (w 0xecc444827705b2 0x227a000c4f50ebe 0x52431a40298946 0x147454a8a8e8147))) (q (q (w 0xe2c1ee8351067e 0x9dc42740eb8942 0x225c4a686af01d6 0x2ab4244848710be) (w 0x31444782150f2e 0x20f426384c90f6e 0x11cc27986cb10fa 0x265c2a98671088e)) (q (w 0x72c11540eb8b5e 0x20bc35e8001004e 0x265c0498ad30232 0x19c57584bf01f2) (w 0xcfc45083e10706 0x19c426184f30d96 0x6075886d132e 0x98c4e2851f14c9)))) (q (q (q (w 0x95c05540278b06 0xe431c80fb017a 0x38406f88190702 0xd2c245894d099e) (w 0x21f441e87e306c2 0x217c427886d088e 0xe0201cc223105e 0xe0c25f80df0232)) (q (w 0x11c420880391142 0x11cc2ee885f0002 0x9c30184c30aa6 0x16a444485ab109e) (w 0x223c04980eb10da 0x1b2c38789970ce2 0x65f9871f09e6 0x422f8b4f1565))) (q (q (w 0x16ac4448a95109e 0x13cc36580930b52 0x19c4261855308e6 0x3ac43685af132e) (w 0x122413c87968003 0x9e4cb8553112e 0x224a000c0c50002 0x15f2000c0010766)) (q (w 0x16042ff85bd048a 0x24c31882110c5e 0x1b9c17b822d0986 0x19c4000822d004e) (w 0x65f9871f132e 0x167c2d5897d1125 0x1c42000c0010126 0x2ce2013c2c508fe)))))) (q (q (q (q (q (w 0x10642ec40398c0a 0x1c5c31c86b304aa 0x16cc2c48b0d0e2a 0xfc00c81ff0366) (w 0x2e44114871d06c6 0x13cc46885dd1272 0x185c1db8c210e56 0xdac1ee409389fa)) (q (w 0x2f639b827e8157 0x31617b831516b1 0x16ac2858bab01a5 0x3ee2c0819681d7) (w 0x11dc2778981113d 0x1b341a3834f08d2 0xf82108cbe50db2 0xe24524806d0692))) (q (q (w 0x11dc277847509d6 0x1314263894c842b 0xfac03682108447 0x9165f286cd09de) (w 0x2602014c02908c5 0x29641f1838b0cba 0xfcc276894d0ce6 0x2444468802907ea)) (q (w 0x106c5f284f30dc6 0x842014c3470826 0x3004082877d0026 0x29743c6877b026a) (w 0xa2009c14105ae 0x4c3bf8be50d9a 0x8463c687850ef6 0x95606f8c071245)))) (q (q (q (w 0x297410882578f12 0x12dc3c4421185ae 0x29740a081350026 0x1dfc12282568027) (w 0x1e343bd82110026 0x2972009c2d714ba 0x118a108c2d704aa 0x1e5212bc4c707e6)) (q (w 0x97e035855f0b36 0x294c12f85a90efd 0xd24230898104ae 0x97e3c6877b0682) (w 0xf8c276803b0495 0x191a13bc38d113e 0xfd41f984ef15fe 0x16843c94279913e))) (q (q (w 0x97c13b82790716 0x1bac36686d90dc6 0x1e343bd8bf317ca 0x8443c480130f22) (w 0x37406b856e8027 0x1b8c10a84648423 0x28410ac6cd0db2 0x1e2403b877d17ca)) (q (w 0x1e343bd8255027e 0x97e0a08c010efe 0x97a10ac21517c9 0x11943c4425f980e) (w 0xd5436c84eb04aa 0x4c12f80f917ca 0xd52009c2d714ba 0x207fc21501fe))))) (q (q (q (q (w 0x8d4537421585d2 0x1e543c9877f0f22 0x16742d185ab0b4e 0x24e40ee81091a06) (w 0x1e0400987870bba 0x4e16b8a5d0422 0x2a843be80b50505 0x50416b821109f2)) (q (w 0x4c3c58a5d0216 0x84616b8a5d04aa 0x198212fcb7f0001 0x16740694277924e) (w 0x2e8465b42799132 0x179c00042c1978e 0xd262e5868a85d3 0xb7a1a5c41b0711))) (q (q (w 0x240c0004363942e 0xe060698a9e86d7 0x25420f4c1e91469 0x160456e438d8232) (w 0xf062e382a48767 0x13e40ab88a30eed 0x112c60c43eb912a 0x287440d83eb019e)) (q (w 0xbc417b82f5049a 0xfae33389510b3e 0x167c03c88a91129 0x66c373822d0456) (w 0x834011822a80f3 0x29ec03c419b810a 0x23ec042819b173e 0x2a0c17882f707d6)))) (q (q (q (w 0x374590407985ea 0x66e178800700f2 0x150c5bd422b96e2 0xbd403c822b0336) (w 0x66e5ce888c80f3 0x2f22115c2591831 0x2132171c2e300d2 0x10b400043eb8fa6)) (q (w 0x996132800087e7 0x21ffc5e30001 0x23ec00044198bca 0x9ce2e58272884b) (w 0x2216c5cb0875 0x17e400044358be6 0x10e62e584388877 0x221ec5cb0879))) (q (q (w 0x9a400044338866 0x10fe2fa800084d3 0x2136c26d0001 0x280c000426b84d6) (w 0x11862e5850888af 0x2231c5cb1399 0x29ac00044679472 0x11f654f800088d3)) (q (w 0x223fc5cb15c1 0x1fa400044838fca 0x123644c8000890f 0x2275c5cb1679) (w 0x172c39144ed96be 0x13d62e58b4c89df 0x2281cb130001 0x172c53141bf837e))))))))) (q (q (q (q (q (q (q (q (w 0x7660ec80008a13 0x228fcb830001 0x172c5bd45439702 0x155e58280008a97) (w 0x22afc9610001 0x2eac000456f94fa 0x19603280008afb 0x22c3cbaf0001)) (q (w 0x2cfc000458b9466 0x16de4ad80008b67 0x22e3cb990001 0x2dd400045e396c6) (w 0x179e5de80008bcb 0x22f9cb270001 0xdbc000437786ee 0x17d65e1800086df))) (q (q (w 0x22fcc5cb1661 0x9c4000437386e6 0x17fe4a9800084e3 0x2304c6770001) (w 0x3024000460b9532 0x18d661880008c33 0x2c72323ca930001 0x172c13a46518b96)) (q (w 0x196e2e58ccc84eb 0x69232ecab90001 0x172c32f41a58b96 0x11762e5845c8cbf) (w 0x156214bc5cb052d 0x172c46645598b96 0x2de05b80008cc3 0x2069c0d30001)))) (q (q (q (w 0x13c000466391b2 0x19966358000809f 0x2333c9210001 0x137400045df8bbe) (w 0x7060e0800089bb 0x1cca22cc5cb08b1 0x172c3de466f8b96 0x19de2e58b3a8ce7)) (q (w 0x2345cca90001 0x2a7400046af966e 0x1af64b380008d67 0x2367c9ed0001) (w 0x2d8400040f381e6 0x2e605c80008e07 0x2b0a2e1c5cb0b85 0x35400047098b96))) (q (q (w 0x90e2e5824281ab 0x2386c5cb1015 0x172c0ca435786ae 0x1c562e58b24832b) (w 0x232391c9490001 0x172c145408d8b96 0x40e2e581028517 0x2394c8370001)) (q (w 0x10a4000409d813a 0x1cae4d180008853 0x2399c9f70001 0x71400047458e8a) (w 0x10c62188000838b 0x226bc4d70001 0x2b0400044218842 0x3d62e580f48eeb))))) (q (q (q (q (w 0x2104c5cb0411 0x172c04742938526 0x172e52a8000811f 0x20edc1db0001) (w 0x2af4000477b9482 0x3ae07580008eff 0x213cc2790001 0x31dc00043818702)) (q (w 0x15240fc88e08003 0xda435b870502de 0x247c4e185bf077e 0x220441f87e712f6) (w 0x23bc41641f9846a 0x14c6298861e877f 0xbc22a4ccfb0f71 0x2ce23c2c5570df2))) (q (q (w 0x12dc57c82b70286 0x45c17b8d1301c2 0x1be40b582ed01be 0x1e2608b80df0226) (w 0x342a3c6c3f31161 0x1e5e06c80df0f12 0x3aa3dbc0e11265 0x152c1f989af0c4e)) (q (w 0x1e5c0f282f101c2 0x112c59c40eb8f12 0x142c00681b90d9e 0x50406785ab0f3a) (w 0x3ac541854b12a2 0xc2c070808105ee 0x1e243cb81e505e2 0x3ae2258088801b)))) (q (q (q (w 0x6e627984fd1809 0x20223c4c47910dd 0x20a2101c8150406 0x3b23cbc82b0ae2) (w 0xa244c640ed84ee 0x1774326825313a6 0x16f415685ba84ef 0x5e60bc8600855b)) (q (w 0x20ac4148ca31009 0x1ef62008c128c03 0x4a3e7c4c3095d 0x22b42574013829e) (w 0x1f8e39a85f08fa7 0x1f9641688d3103d 0x1fa63ca8c1b102d 0x13c23f9c2591419))) (q (q (w 0x1f3a400c4190bd2 0x1e840a4880b88e6 0x18c42ca87549033 0x13d4584842f04e6) (w 0x205a217c8110602 0x13d617b85910fda 0x1b9c1f88a1f102d 0x18ac30985530fda)) (q (w 0x11cc21782f709ea 0x10be408830100f6 0x10bc40684c9095d 0x514006881908e6) (w 0x13d63d084950f02 0x20222cac473095d 0x20de469882f8b4e 0x20dc41ec59b102d)))))) (q (q (q (q (q (w 0x1e840a4883788e6 0x123c2258710909f 0x217e40d84731022 0x1fb438f85e90189) (w 0x205c45c8bf30d1a 0x204c0a4885f0a12 0x1ec27a881b109e 0x1e842398819001a)) (q (w 0x205c14b880c818b 0x201417e87ed1412 0xaf41178b0c89eb 0x2ce43cf82130372) (w 0x1efc2d7859b1026 0x20541d8880505fa 0x1a3603d8bcf0292 0x244448e82371011))) (q (q (w 0x23fc355880d01f2 0x205c11a8a1b14d2 0x13d424a87810d1a 0x1e8417e84730292) (w 0x1ec0628bcf100a 0x244407e869c89eb 0x205c11b8493101a 0x16644048383073a)) (q (w 0xc4c10384590bf2 0x163423987250c62 0x20143d082fd0292 0x1ec27a81490f9e) (w 0x81e06287a108e6 0x20343de8297102d 0x154c15f84c90996 0x206c59c879f095e)))) (q (q (q (w 0x11cc40387bf101e 0x1e840a4880505fa 0x1ef42cf8816852f 0x2ce43cf8553057a) (w 0x11cc40387bf101e 0x2014265814905fa 0xa5c24a87810f42 0x11cc0a484af018a)) (q (w 0x2ce2103c2070f42 0x123c22582978292 0x1e8417e88110602 0x31610380c5100a) (w 0x205a103c331093d 0x9fa22cc80911a6 0x289427744938822 0x292c22784ea893f))) (q (q (w 0x31424d85990b3a 0x1e84264880d0986 0x204c4ba802a89d7 0x203c39086ff0b36) (w 0x180c40b80c5008a 0xfd435b87051012 0x201c407859d1012 0x13ac2cc84cb099a)) (q (w 0x1e84239812b102e 0x16d461c86308057 0x25d41c185670b02 0x2b6c19985a709de) (w 0x205438485af1022 0x1b9a275c4f30e1e 0xafc3de8645060a 0x13ac40d832d0586))))) (q (q (q (q (w 0x10044048c4b0b46 0x203c095802b046e 0x31423988070f7e 0x132440684cb0986) (w 0x24ca015c2e10f42 0x1d8406580c719ce 0x5040a281470f02 0x1e84264880d0056)) (q (w 0xe7426984ee8057 0x52425740c5866e 0x1e84239802b028f 0xb860f38afc8057) (w 0x1aec17d8abf0111 0x17ac2f680390c0a 0x2f3c1ec856c8073 0x25d429b807b0a4a))) (q (q (w 0x1724409859f102a 0x234c40b859b0b32 0x13cc38787210dfe 0xe76239855307e2) (w 0x2dda1ecc14f0f01 0x1645bb44eb980e 0x1c45bb40598132 0x13ae275876089eb)) (q (w 0xf640a487a102a2 0x7f4097893287b3 0x4fc04a807100ee 0x25406581fc812b) (w 0x2a2202cc4f500b2 0xc40fe81330182 0x3142016c059005a 0x1ddc255832113c2)))) (q (q (q (w 0x20fc44087e70f72 0x2fcc25786a508f2 0xfc4338405998e2 0x7f623c84ae812b) (w 0x1ee430682dd1061 0x32841068c7103fa 0x5dc0be822d048e 0x13d626a84c302fe)) (q (w 0x33ac1fc82330e99 0x31e22dac8510eee 0x103c2e485370bc2 0x200c44588510b6a) (w 0x167c2ce829b008a 0x14a22dac5930b36 0x267c37f83f119ba 0x63c26183470e42))) (q (q (w 0x14a62c9859f00f6 0x17ae23c8c8d095d 0x17ac29481470f61 0x16742cd85b508f2) (w 0x130c14d804509ea 0x51e0bf893f09aa 0xb7227ac9cf0e85 0x172431385e51942)) (q (w 0xdbc2be825f0166 0x24b40a383f306e6 0x5dc0be829b127e 0x12f20a3c59302fe) (w 0x13c205bc5e5016e 0xa6c02284790572 0x28bc036863886e7 0x74c5f18149063e))))))) (q (q (q (q (q (q (w 0x222c5f088311336 0x1f9c3dc889110a2 0x1ab414d883f1102 0xdcc2ee86931272) (w 0x2dc1f9859f00f6 0x2e8c2ce8599125a 0x30b438985e905ee 0x164c0a386310536)) (q (w 0x192c2e440b78b36 0x134c10689db0aaa 0x2dc39484350b6e 0x2a9a05bc59302fe) (w 0x3284107861f0562 0x5f433883f10b92 0x1ab42aa817f02ee 0x130c49f81478bba))) (q (q (w 0x4b2107c59302fe 0x1bac261820f08e6 0x103c5a9420f97e6 0xdcc638820e86e7) (w 0x164c0bf893f0aaa 0x10445a0420f89aa 0x9640f985d701f2 0x15542cf807b0c02)) (q (w 0x17a40bf829b0a6e 0x1664390872d0dfe 0x18c417b87130b36 0x2dc1078c2d0b26) (w 0xc842b98378881f 0x69c3b1452984b2 0x167c638807b0a52 0x1ab420785c90dba)))) (q (q (q (w 0x8342fe85990bba 0x2e8c616871305ee 0x164c0bf820f0c62 0x1a0414b41a7816e) (w 0x241c442420f8f46 0x96416f8573134a 0x1774349864d041e 0xa6c2cf859900f6)) (q (w 0x1a1c188830b05ee 0x2de2cd80b7034e 0x964418882109e1 0xc4431d41a79832) (w 0xccc2c9868708fe 0xa5e0a487b8841f 0x26ac1f886b10e25 0x27ac6388297048e))) (q (q (w 0xa6c022859302ee 0x2dc10781a70bd2 0x83e1888686834f 0xd260be830b0691) (w 0x183a0d3c593034e 0x11439088b708f2 0xa6c2c9862d0bd2 0x2fd40f7440f942a)) (q (w 0x17602e8219180e 0x136c31d840d1355 0x164c2cf805c83df 0x91c0f782470b32) (w 0x2dc318862d0876 0x69c20781770b26 0xcc4d5405d8282 0x8340bb801d1476))))) (q (q (q (q (w 0x1dd40598418803b 0x1b7421d862b08a2 0xc2c1888c71003a 0x5fc14d81a700ba) (w 0x1aa200ec1410b26 0x167406940338622 0xcc2c986870c62 0x86200ec0b7003a)) (q (w 0x91c038805b140a 0x54461e40338b26 0x32c06381730066 0xa6c0a0801d1342) (w 0xc4415c829680b7 0x1e8a00ec05b003a 0x914014405b8292 0x1eb43d287b101fe))) (q (q (w 0x1145b481490f36 0xa6c39483810986 0xa664684f30d96 0x7cc2cc85731489) (w 0x193402d802904b2 0x16742cf807b0bba 0x166c17b80b70b26 0xa600e830b0622)) (q (w 0xcc06380cb02e5 0xa46388ac70282 0x1762aa83728067 0x5fc02e8b031745) (w 0x33c02240ff8b26 0x17a44c6841b034f 0x8443b182590c5a 0x16dc14d8151029e)))) (q (q (q (w 0x27740a08c610b26 0x2dc019802901fe 0x164c0a3401d803a 0x130c00e817f1606) (w 0x2e8c26185951746 0x29bc4454029803a 0xa410740339062 0x34c1a9827881ff)) (q (w 0x12bc1b88473008a 0x1bac26b817f178a 0x3fc31884c317e6 0x2dc00e83110b26) (w 0x31e402241478536 0xdcc42880d30a6e 0xc1a0f7c29b0b3a 0x8cc4f082b314de))) (q (q (w 0x7bc621877712fe 0x1c8435689390dfe 0x22444458bc50bba 0x1ec0a388810fce) (w 0x7c40bf829b0b3e 0xa4091801d016e 0x164c07f863109ae 0xa62cc859b0622)) (q (w 0x3fe3388a610a91 0x1cd438382d10be1 0xacc15a866d0c8a 0x2e8410f835e828f) (w 0x16742cf881f00f6 0x2ce417b86310986 0x20ac41181470112 0x16bc412881d0f86)))))) (q (q (q (q (q (w 0x1bfc00e859303e2 0x13cc38787210e5a 0x8c42dc41ef816e 0x63c34f818f041b) (w 0x16bc044859f00f6 0x83e39086ff03e2 0x83c0a3829d0d3d 0x17a42ea816304a2)) (q (w 0x16bc0f7830b0c5a 0x1bfc00e859303e2 0x212a0f7c7210e5a 0xd64515420f8b3a) (w 0xde42aa82198c26 0x27940e580450e3a 0x63c10783d70516 0x130c2f485fd00f6))) (q (q (w 0xc2c318862d0b3e 0x7bc27e83bd10d2 0x166430185930536 0x1a0454341ef816e) (w 0x83e2c986870692 0x27942e482190089 0x1dbc2ce805d0dba 0x219c0bf85db0a46)) (q (w 0x17f42f486310986 0x17618585930c5a 0x219c523896b034d 0x69c2ce8848834f) (w 0x1ec02e82b70f22 0xc2c318859f0986 0x16640f78829110a 0x742c9829b041e)))) (q (q (q (w 0xbf40f9405d816e 0x51a0d3ccf10f62 0x58443185990442 0x277c16f82b901fa) (w 0x7c42d782fd0ea2 0x19343568259003a 0x1c8439686ff0bba 0x2dc014805d034e)) (q (w 0x83e27e87b283df 0x18b42f485990391 0x83c0a341c98b26 0xbdc59c85990572) (w 0x7bc3cd87ad0392 0x1c8437f872d034e 0x7c42d7805d04b2 0x17605b8029003a))) (q (q (w 0x1720d3c0fd10dd 0x69c3dc405d8b36 0x12bc23985ca834f 0x130c21a81c9925a) (w 0xae459c41ef8e52 0x2dc14d81ef034e 0xb6402e8029003a 0x258c4ce8b38834f)) (q (w 0x742cf807b0b32 0xb640e441a7834e 0x69c39484c3086a 0x69e02e801d0536) (w 0x136c557822d0dcd 0x72631d84830aba 0x72461686811671 0x5dc14d859b125a))))) (q (q (q (q (w 0x174014801d016e 0x16402241a7834e 0x16dc18581ee80b3 0x742c9829b034e) (w 0xac42ff401d80ba 0x16740698058834f 0x8b41d884c303e2 0xf2c4d582470536)) (q (w 0x5dc316845b09b6 0xa431880b70c76 0x164c00e82f70b6e 0x168c069401d80ba) (w 0x16623c88c08053 0x244457e82170ed1 0x53c108405d8db2 0x7260a487b0816f))) (q (q (w 0x22fc27d85e90af9 0x199c19f88131522 0x14120f7c811091a 0x7bc2d0848f0896) (w 0x13442698599102e 0x22dc37588ab1022 0xf64261812d0dda 0x2cc12f41ef9036)) (q (w 0x112c07740b38a3e 0x11cc24783011036 0x20442be85e907b2 0x12f42618a3f0a0e) (w 0x303c04d40ef87e6 0xfdc1fc88170ec2 0x2b5c1d7420f9022 0x13402483d9041e)))) (q (q (q (w 0x24cc19f83751012 0x3bc2b7848d03b2 0xcf4261838306de 0x119c25e8457147e) (w 0x97c136854307e6 0x12640885070166 0x1361f989af0165 0x199c4998aab0091)) (q (w 0xfcc51f83010ade 0x2044059825f04da 0x76608d80b281df 0x11cc29a81ef0091) (w 0xddc2b78023004a 0x1dfa011c48301de 0x9b401189330bce 0x1340ec80b304be))) (q (q (w 0x37c08a89328047 0xfcc33184bd00a2 0x136408893f0093 0x1ad42d48c0d0fd5) (w 0x46c22b838306a2 0x203c0f785070a3a 0xfdc011845f0f7e 0x1bac36486f50d5a)) (q (w 0xf642398809046e 0x134248881b06ba 0x3be0248b6b0092 0x15b40ea85a90fd5) (w 0x13ec0f788150a0e 0x8dc375874b0046 0x12441ec84731012 0x3bc4028049009a)))))))) (q (q (q (q (q (q (w 0x4643db404d902e 0xe0c39980b101be 0x8c4968049009a 0x3be06c816c809b) (w 0x8c02685a7149d 0x2c408c8932809b 0x8a0ecc04d0ade 0x76422b83a701de)) (q (w 0x141a077c04d0ade 0x8c40880ef1636 0x8e026848d0092 0x119458a8415099d) (w 0x166c403880f1026 0x11cc1fb83f5102e 0x1141dc802b0246 0x20bc024c8110602))) (q (q (w 0x12bc2a987210dae 0x2022026c3d908e6 0x1c8436b80490b46 0xf6423984af0aa6) (w 0x1054226862281df 0x1adc20d80bc83b3 0x3bc4ba81d9099e 0x48c403880f0802)) (q (w 0x154c25783b90056 0x1c84396847307b2 0x204418080450c06 0xd9c1a2404d809a) (w 0x2f64ba81d9099e 0x2024026859d102d 0xf642a984af0092 0x12639086d708e6)))) (q (q (q (w 0x201c40780bd1025 0x12bc1dc802b0246 0x1bfc23983d90aa6 0xf6441b404d8e42) (w 0xf64469883c817b 0x193c23140ef88e6 0xac33c87cd0c5e 0xb8402241ef8986)) (q (w 0x124408844b091e 0xe2107c80d08e6 0x83c45384f106ce 0x154c40387bf101e) (w 0x7bc402881b098e 0xf6423984af0092 0xd9c2674039901a 0x203c2258995114e))) (q (q (w 0x22dc0158123100e 0x12bc2a983b90e42 0x7be40d83d908e6 0xf5c41785a30099) (w 0x12f2026c0390942 0x202405e881301ce 0x20442478045009a 0xf6423984af0986)) (q (w 0xac08587210dae 0x128402481ef0072 0xa0418340398072 0x286c4648201036a) (w 0x1ab41fb8a8b11ce 0x8dc377897b0dea 0xac0a98c608093 0xe419b8331093a))))) (q (q (q (q (w 0x1bc40778812809b 0x202440a8bcf0706 0x20340ca80c509de 0x11cc022804d05c2) (w 0xac26c87eb066e 0x2f44ba404d8072 0x3145ab81e8818b 0x113422185d309f6)) (q (w 0x48c403880f099e 0xe401584d90762 0xf6423984af0942 0x2022062c7210e5a) (w 0x10041fa88170b3a 0xf642398553018a 0x13640ac802c818b 0xb601c82070056))) (q (q (w 0x1d842028509102d 0xf642398553005a 0x39e01c802b09b2 0x131439684a30d85) (w 0x12bc39086170806 0x201c40789750aa6 0x1a6a077c81507b2 0xfe4034812b12ca)) (q (w 0x2f3c07785a71012 0x205a077c7eb07b2 0x1aac48884e10b32 0x18c417b82330642) (w 0x3bc26c83d90b1a 0x3be30187eb0762 0xc3c54482490739 0x205c5d185910c62)))) (q (q (q (w 0xac26c83d907ee 0x25d430b41598072 0xe6440a8bcf017a 0x2f63f580390706) (w 0x163440a8bcf0371 0x169c1ea88130b02 0xfc40ac8809017a 0x11cc077876100be)) (q (w 0x1364062880d01ce 0x154c01c87eb0056 0x12205ec3d908e6 0xb641ec87bf101e) (w 0x188c25185668093 0x20342578c210e16 0x16042f483d9085e 0x20242d38975102a))) (q (q (w 0x2f1440b8acb0092 0x1fac4088331066e 0x163402684730246 0x136405e830d0c62) (w 0x1d82024c0390056 0x1242a98405005a 0x2f41868bc5102e 0xac40883d908e6)) (q (w 0xb601c83370662 0x12624d80cf040d 0x1d8448785ab1011 0x12543c0847302aa) (w 0xac01c802d0092 0x4d406c87b68093 0xb401580df0092 0x54c09a8b768093)))))) (q (q (q (w 0xcc40158049093a 0xae0168039066e 0x2504016c3d908b1 0x1263e787108073) (w 0x152a026c8d30f29 0x54400840bd822e 0x39e17d8c24818b 0x222077c5e91319)) (q (w 0xae418f41598562 0x7a620d898c832b 0x7be2ee86ad0639 0x81e08a81190f89) (w 0x21ec35282b111d5 0x16845f9807b04ea 0x6040bd85a50b32 0x85e26a8312841f))) (q (q (w 0x1354610870b0581 0x24bc5ef831309fa 0x6042cd859d129e 0x1e3a10cc17f02f6) (w 0x9640a78811019a 0x87e03d85730dce 0x166443b81d50431 0x8662cf82d900f6)) (q (w 0x13540df859d0f39 0x864315894f0626 0x146c28a818105b2 0x86628c833b02fe) (w 0x145c3738b0b0ce1 0x24bc26182f70a32 0x253c18687af0292 0x10cc219104e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121515066619011186),(1,1117019163707261062),(4,1026919682631073927),(6,14429937839),(7,1026919682631073939),(8,657604719695413264),(9,10201292833),(10,24846642993039092099235815724867576661325478240270),(13,59485062437019639940397353020015870024),(14,16174653495),(17,986406528108871734),(19,990858444313722905),(20,1058467423098429554),(21,119309226369078),(22,1080977172481114166),(25,6125901788082387373775800200724527),(26,136901748514995),(27,128103306305670),(28,9150666042132076609590),(34,14362787926),(36,66526359519264),(38,8855121750907758575640),(39,846779546564911218),(43,1072111691360620170398830813226),(44,544997684231725112),(45,102265050841121),(46,1062218445477205542467281805337),(48,121510397894811),(50,8412701695891448356978),(57,1117024664419754118),(60,9150427329908933083256),(61,1425454),(68,3758489632),(70,1103501769634365555),(71,950359589014364275),(72,103911432511520),(73,156548001685547136136507382776407676731426),(74,14026506272),(78,842269348122902642),(81,6107562013),(82,14362820694),(85,481935193277063238),(86,1666466566462398514),(87,14698496157),(89,8338914727845095194738),(91,1245217),(92,132503701987442),(93,1585329197415661585),(94,842273197621600371),(96,8117382631936224346265),(98,657604719695413281),(100,126456119214201),(105,995415378846400626),(106,102816619053134),(109,544979538531262481),(115,4125801216374089959042716460785138797541392418),(116,269902968788146322503121567778),(117,1116992773346951200),(118,11474271161403022974996),(119,134697892593714),(121,9187505481584932495474),(122,70730646931578211273465906),(123,37887237359087562859652910133361606792),(125,109416530913750071848165423),(127,9150566931046450462752),(129,8080637785666051260531),(134,594273485251992125911155195951),(135,1540279456911474758),(136,990905181343809707),(146,7018293144695921571928420030791706),(147,72544035503384064085073952),(148,25942769225122153660669548427196984680334556897306),(149,193519952724000),(150,193520221224992),(151,66496823744058005826723980),(153,8117346603139205382289),(154,96218006134923),(157,15705333967),(163,4126125166018348756271647798104106132606124066),(166,118207164792865),(172,12415533088),(174,80273610948643),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(186,99515601338502),(188,1121528264047124661),(193,194621209362531),(201,27808651491857247890653213),(202,1441218405239021600),(203,109411771653779054783848495),(205,9150666053128802877545),(208,828762948495360138),(209,1040432681274458250),(210,6863017558368448749683),(211,136903694106681),(212,1116995522328051832),(214,1612345298024603689),(215,1585329197416046624),(219,3758546982),(220,517973337956999210),(223,9003029041347177382002),(224,9187559539073642471538),(226,136903694557298),(228,126454307012641),(233,3800385095994014294027),(236,517967839459205205),(237,9187496483181703692402),(238,113809990828177),(239,2150183023526277184971203076702218),(241,1026923531659968651),(243,343),(244,522480784801194034),(245,1053944579064430763),(246,1053937981860438154),(247,4026990640),(249,517946946456313882),(251,13577348635934797389872),(252,4739245934736455067874795538843840301515530280),(254,66526628208672),(257,70729761325728686972256298),(258,579418808948415062281202778248),(259,986390583378493498),(260,1666451723256750181),(262,3991996744684384869592982791661288652735299618),(263,8671001141225020350524),(264,10200817688),(265,25841274978329),(266,1121525514999611506),(267,8154447272814348501164),(268,1974501),(271,69217423157847956222599216),(273,14315123812294747291714),(277,63225878478903),(283,1585329197147611168),(284,123616354638624696366809105),(286,1441218403963764753),(289,9187460449436949430387),(293,1558296054712582170),(298,968360241749172248),(299,1585317102519705677),(303,1017933926738837618),(304,277330306792439746886575341625),(305,1504253408134668358),(306,102816485367922),(308,102816619585650),(309,100617327632498),(310,102816350888050),(311,123314123359377918959812633),(312,136903963148402),(313,819754100241612915),(314,569508639911113083534869594227),(315,4243233067197262110767),(317,277330306866150144393750085666),(319,112443752355270242096283730),(321,120410617389210),(329,136903963377778),(330,9187523502580377649304),(331,136349911810081),(332,13872496542763753201751),(339,465521978879489530049099808910),(341,15436816583),(342,61146921975065661993044060364001869858),(343,1121499123901980838),(357,8634062617631083839635),(363,10201727009),(366,120409141239978),(368,63228026224727),(369,69520835506133846053937167),(371,188022327394329),(372,124258908258418),(373,136903896244412),(383,4243215057748501389391),(384,1121521666105204940),(387,247606446115881701997610811420),(404,2332724718724998253256490438705158),(406,544997683224838176),(407,14794739153262386675778),(421,12765664863547799822410),(423,56630755123279),(426,50583642456090),(427,846779546564870258),(433,427411269541433626037819477481425268195334),(437,136903291977842),(438,1121528264315601077),(440,1585333595462623264),(443,1049459124130234482),(445,9187577548526832779416),(446,8486466123397394456592),(448,9187541518080613662834),(452,1558296054712647754),(454,120408268603531),(457,2211005499581924213504224828604426),(458,55497419007054343473973257905663180870),(461,1121499123834757255),(463,12282052694),(468,1053962173599563979),(469,1540297598853234713),(471,193520221159456),(473,120958896480365),(474,96723216208173269390852128),(478,8634112156672665083962),(479,1080966175620202557),(480,3691397158),(481,1116994972370288697),(482,8154397743114857177230),(483,130306826453197),(492,12214255649),(494,12322906976431257542726),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(501,8855364976076176875535),(505,120410953375858),(511,134155586650226),(515,986399379874316432),(524,134154512908402),(528,75264044981721456765763698),(529,916177787583101432530488442964),(530,842271545871089778),(532,9187505468389987778674),(533,1116992773615460380),(534,981901281160478835),(536,75263971190242110848024690),(537,120410684416114),(538,16712114290),(540,963886882650996851),(542,981902380672106611),(543,136905641074802),(544,34155844162791870029905949),(548,113652751966364216383176756),(549,136351656902713),(558,103371644007129452095668311),(560,15436898419),(562,188022394642514),(564,8670811988389457387634),(566,8855491099951259574315),(574,136905037152370),(579,124259109585010),(581,2434136767347830231678982132613144),(585,112443752765100558107033684),(591,8117553800061971415155),(597,15052993573043837698114),(598,15200662114419358433312),(599,6174736416),(600,414379548256632864),(603,14429536280),(615,247616118703174372530829410332),(622,70729060313450380912541810),(623,106394622792062421254275089),(624,1585329197147226129),(625,70730240842016305963909226),(626,12765628834750780792858),(627,34760565381070958293868591),(629,819741454112309264),(630,9187505489833484804210),(631,8117553798412569755763),(632,66528238829624),(633,424),(634,614073271218403512204176785440),(635,66526627987481),(636,117659959230603),(639,194620672491619),(640,194621209395299),(641,75264524628595319854661746),(643,15705358563),(644,1117025213504659571),(645,1859759),(656,109412029908202684592807978),(657,30789479956497),(663,827016490278240978391219650574),(664,1121523315305283751),(665,8633918500243380584595),(669,102814740168737),(671,2454431560583041301546289728946210),(672,13208413748962376736809),(675,1062978719843696715),(677,6899902034917157068915),(678,1121530463137489065),(681,5906235424),(683,846779544618819698),(684,66195625441946407068024947),(685,1080992019110232232),(687,136904365719666),(690,32342566095827116572925966),(696,517972787932479526),(697,481918149437308975),(699,1080966725309087856),(703,238048294395929),(707,842274297670066290),(708,1639371844329504812),(709,1099002566443196530),(715,1099010266178748588),(728,837768498281513018),(729,842274297670320242),(731,136905036890226),(737,8670811987839701573747),(739,136904768422002),(741,75264635300050911911919730),(742,500915750973232424705161973518060919259202),(743,11437508310083813441591),(744,109412029908191688335450154),(750,432),(751,9187537010630480781426),(752,359),(753,1121511768487010418),(755,986406527370879090),(759,1675403390463148084),(760,112443752355270242096021554),(761,9187541523578440188018),(762,9003065053099081228402),(763,13429720619805338624043),(765,3948067152569081397327),(767,136903694680178),(768,7261682063565781206096727329161263),(772,9187505472788839506034),(773,1121520564311597170),(774,32438814507037),(778,4169432579003828789280),(779,58830449360938),(780,8338910223695174844530),(784,12765664863547799822362),(785,63779392733266),(786,62129386946608),(788,8043708243432174190624),(793,134156257820765),(794,1121525515335155826),(795,3691380761),(796,14351864145614343323654),(798,14499438098204019736582),(799,14315123789751604543522),(800,71946493676244855658828510660783128590),(801,15089733908562725388294),(802,15089887040847405711394),(803,990912327095312498),(804,4169450592852850892832),(806,3547451),(807,14765433011),(808,6936818044912748806259),(809,3186959),(811,3318031),(813,6973707030560253460595),(814,75263971163203469512474738),(815,8080637777418975797363),(816,8080637788417044865139),(818,1121525511442636914),(820,3514653),(821,14647165183078376472610),(822,14794739135668052885538),(823,1044962120431878259),(824,6174670880),(825,70730241085226080816947315),(826,968373983563685942),(827,579422134970316159343226077299),(829,1121524965713928361),(830,2213825487468602114080),(831,124807254859944),(832,1116994974383554617),(833,463901001343385614),(834,1099003118413635752),(836,11437526324480443850790),(837,68916815462319288170643570),(839,2089335797133173826439968242941962),(840,1360149213027319846),(841,3547447),(842,614054529363309102598229131288),(843,3350841),(844,12987588775371151704143),(848,108202661326189092844003375),(849,80273610948709),(854,3547457),(855,9187496482084272898162),(857,136904365981810),(859,14942313105852063088706),(860,1035908187906162790),(861,15052993570294320398402),(862,136904768684146),(863,4169428061659701968921),(864,1080944184179867760),(866,1121521666105114777),(867,1876061),(868,3383631),(869,3481935),(870,3514703),(871,9187505493681641029746),(872,3187027),(873,129205167079563),(874,3383639),(875,3449175),(876,3514711),(878,1085492868750647441),(879,1932106368723574816),(880,3416411),(881,3514715),(882,66524144861216),(883,4026925088),(884,702641815480746012),(888,517972787932512298),(889,1116972981198831736),(891,1053922586415644778),(892,842269349062525062),(894,995415378779332754),(895,3449191),(896,8634062628076712738963),(897,846779546565034098),(901,3416427),(902,7505070978810781986970028349177906),(903,3481963),(904,990858444381028384),(906,6899902032168378056819),(910,26391433527334),(912,420),(913,15369388146),(915,15089945614031377539106),(916,136903963025522),(917,9187505488181733982322),(918,3449203),(919,11437499272096421175334),(920,15369715868),(925,52174511276858908223245567086349860904),(927,463901001410535438),(928,12550750365),(929,11807033199947459985440),(930,75264045004242751826755698),(931,131955220938833),(932,62128581705807),(934,255041945181199821217651351566),(935,50032946708506),(936,1441184320109936669),(937,8080583716077814079520),(938,8633923006042299809964),(940,981870490338172944),(942,8633918497494601515146),(943,32989308600346),(957,8338910223695779127410),(958,684627416971264024),(962,6936818041062712983666),(964,1117012560395837527),(966,70730241089747271422132338),(971,70730646787462470421659686),(974,1031444175865364594),(975,3959816221),(981,544997681010171936),(987,968354193495605302),(989,11806425144171730042905),(990,279804675123404140096965189666),(992,827014676889565655717609332750),(994,837749804301860922),(996,927821796849270862),(998,12550815901),(1000,981864992377716826),(1001,8043618171435868438560),(1002,7822338331537795268742),(1004,4169450593402606714912),(1006,297137347494716231541116469282),(1008,1657386792527716369),(1009,120906233092572646318964786),(1010,8855364999164310536224),(1012,8855256894083368353851),(1014,62126433886240),(1016,544997682687893536),(1017,4243233054552609906714),(1018,1080943079433035808),(1019,4464621021529240764433),(1020,1116978479696125980),(1021,1117024661197946937),(1022,9150666037728257966112),(1023,131951865233441),(1024,7748434218219788238904),(1029,14832836640),(1050,684626314170916880),(1066,1080959577744670752),(1081,131953677172760),(1101,1639370194860736556),(1102,986372986695770144),(1106,12483747926),(1107,66527433523256),(1111,1117019161626460249),(1112,8634062630277010899082),(1113,1117024659184681049),(1114,12617998483),(1115,3449209),(1117,3383599),(1118,299615948062349129858532524064),(1120,544997684231733304),(1121,103371644061172647422779471),(1122,22952984643),(1123,614090803521155593098198638624),(1124,4169432583403485913120),(1128,3481959),(1129,62128313196576),(1130,544997684231667760),(1133,12618036865563303231567),(1134,500915584819723041118006952914951292125218),(1135,1026937277300465809),(1136,11142297321521979711530),(1139,1441214006924009504),(1140,1080983767806247005),(1141,1441214007192518703),(1143,1080949679992578107),(1146,11142315338119512449038),(1147,235851083300934),(1148,1855545174051389472),(1150,16375980203),(1152,1121523864993988761),(1156,1080977170736316504),(1157,113811198836890),(1158,963850593868234838),(1159,48383813427217),(1160,3514721),(1161,4169360520860035047456),(1162,8855473096552094556231),(1163,3449143),(1165,837755852756664378),(1167,3481903),(1170,96217066496033),(1172,1585317101915709472),(1173,12618090917005437362255),(1174,1974499),(1175,1876188),(1176,4219236424356049666835867795292294),(1177,819735405792378934),(1178,62126165450784),(1179,1080966170586767418),(1180,3547439),(1181,411078048925822023393198867443441444667426),(1183,125359158419656),(1184,1117010367546597430),(1185,47834058006560),(1186,113810192179339),(1187,113812004143243),(1189,927827290380279867),(1190,14315123807345938333762),(1191,1876156),(1194,2892079),(1195,819739254083076150),(1196,8634004010904221769771),(1198,102814740168794),(1199,1098998170074448028),(1204,136351656386614),(1206,981868287690743863),(1208,1035930179346415677),(1210,8634112154473641828406),(1212,16711983288),(1215,1441182670238515217),(1217,102816485359786),(1218,120409074057386),(1219,8486484158686758821927),(1220,1914091969341636678),(1221,9187577558973266985127),(1222,63779392602162),(1223,8634062628074497925258),(1224,128657558978707),(1225,2170465435547780508135207559380998),(1228,1693419988129865753),(1229,11142315338119445266446),(1230,1117021357562339383),(1232,136349642858551),(1236,120409073991837),(1238,136905036882101),(1239,120960977617083),(1240,1896078671618916402),(1241,1396172513092231215),(1242,12282052632),(1243,13208332681418425950255),(1244,6174736409),(1245,70729060313450381449445510),(1246,932356183070220359),(1247,9187518983037966016681),(1248,72544183234950545218854954),(1250,1630361895557636173),(1251,14362001441),(1252,1026941125658230984),(1256,1121523313292009641),(1257,11585037196439035723823),(1258,8855473083357954695207),(1259,13355929156955920621615),(1260,113259361976353),(1261,9187541523578440220872),(1264,1441182120080048145),(1267,1116971878398484496),(1271,128652524994593),(1272,828762946549137542),(1273,136349643120727),(1274,136353804386393),(1276,963883580156223566),(1277,113809252540462),(1278,1121499123901980807),(1279,131951059410991),(1283,427413596380028176164827685574127175155752),(1285,12322888959833657188366),(1286,481917599077490714),(1287,136903694032953),(1288,128653061865505),(1289,9187577558973267247304),(1291,2028404386284037923462673126735878),(1292,702645112874147868),(1293,1441214007192444960),(1296,15839494205),(1297,15839469781),(1299,1950115267258802223),(1300,120407261823115),(1301,8597218685024632193230),(1302,1053925882802675799),(1303,7870322672225898957079418149060642),(1304,517964540790104090),(1306,129207314784410),(1307,124825907931286051821649975),(1310,1630361895557537869),(1311,120410617782426),(1313,8855274888140710928435),(1315,481935743771099215),(1318,120409141239986),(1320,16617114724944771795730637837180223498),(1323,15235211402),(1325,120407261945998),(1327,14315123789751940145186),(1328,66526292607008),(1330,1657386792527921231),(1331,1121523315305160857),(1334,1585333594590093344),(1335,91277847448039477437923375),(1336,1974318),(1337,1441184319908610073),(1339,75264635318065312367788238),(1340,75264635367604908268863694),(1344,1932087675817869326),(1345,102816485294234),(1346,8486475169637500305608),(1347,12684034080),(1349,1657386792527716399),(1350,8486331036855090659496),(1354,1121528264047395029),(1355,1121528812863414441),(1357,62128581246993),(1360,120407261945991),(1361,8855491118653964443852),(1362,235851150450770),(1364,1121530461929537689),(1368,14631510227),(1369,12322934004626561294410),(1370,1121514518809747640),(1371,136353871380600),(1373,1080983771161509969),(1378,1116979029653635192),(1380,1053921485226065969),(1382,1044952773643403353),(1383,1666466560019808338),(1385,120960977551547),(1386,981904030141407378),(1388,1099010266179010764),(1394,118761684885575),(1396,130305953980587),(1401,136904768413877),(1403,188022327492633),(1404,842273196279382070),(1406,1540294300586934359),(1407,1540279456911450119),(1409,125359158263965),(1411,1026919682631098536),(1412,136903963140277),(1414,33853944681719847509622818),(1420,846779546028318867),(1430,136903694655641),(1434,544755278406032920444406988938),(1436,4026990624),(1440,1026941125658214554),(1442,9150666042681831686176),(1445,134156593627341),(1453,1121523865061089449),(1458,1080977172481056822),(1459,1950085030084952078),(1460,119857237147681),(1462,842273747042099354),(1464,12013617286),(1465,8412701700842472407194),(1467,10268786742),(1468,119311374590104),(1475,119861196963930),(1477,12322888959833657434129),(1478,120406858768467),(1480,13208386729564038815782),(1481,950361788171845811),(1485,12282323082),(1488,13355924648408021327914),(1492,8412557571359201657000),(1500,1396179110363332663),(1504,103915124400186),(1507,927840490828922958),(1508,8486430115490425069607),(1511,8633913996085943459883),(1514,8043483057952845250653),(1515,5756041755717075517473),(1516,68915413320611903751454753),(1517,85772108693537),(1518,810742502202146832),(1519,1035926881885814886),(1520,9150620988537844391975),(1521,1396148323769171987),(1522,428),(1524,16711983320),(1527,175929981108249),(1529,413),(1531,6863017558368784269427),(1534,113812004118673),(1535,411078048925814595148352666896638757109794),(1536,96218006110353),(1539,10537279627),(1541,792729753094307879),(1548,3758546994),(1552,416),(1553,32989040082969),(1554,503637843795665278203456558679590902759458),(1556,1396179110363324454),(1558,132505916629165),(1562,1121528264315543731),(1564,12683968544),(1566,1116992772810154000),(1567,1639371844329496620),(1569,96723215973965194959642656),(1570,4169450600000951541792),(1573,15052993575241854238749),(1579,206716307021912),(1584,12550668445),(1592,10470162465),(1593,15906685155),(1594,1612413468081176614),(1596,108202698242195238399959087),(1597,1693419987324821559),(1598,13208332681419566997542),(1599,1117005969499996217),(1600,9150404814659709632569),(1601,1121530463137374361),(1603,129757070459037),(1605,1080962878159519856),(1606,113260167282721),(1609,594245071879327059109264850984),(1610,94902890714780953148211239),(1612,122407096840672632358789126),(1619,9150639005135377129515),(1622,8855491099955487432747),(1624,9187577544676797251736),(1625,9187442422394056515736),(1626,131951596797985),(1632,1116994972370542650),(1636,1035911484024758359),(1637,1080949682677350433),(1647,1080981568514555993),(1648,1053959970750283865),(1649,963872585039945786),(1650,963856092365529116),(1651,120407261847691),(1657,842273747645841542),(1658,9150548929847785488473),(1659,1117024663345430617),(1660,1117010367815032890),(1661,1117012562409136157),(1662,12322934004626561294350),(1665,102264782405665),(1668,1103502318786551962),(1671,136353804640345),(1673,102814740168732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc014857310ed 0x253c17b831309aa 0x14540c0807b0c56 0x146419d817f0a36) (w 0xa6391824d104e 0xc4c26a879d037d 0x6042d5862b129e 0xcec0bf851b0a2a)) (q (w 0xcb2014c0290a32 0x24ba0dfc2b908f2 0x5fc0c0894f042e 0x8860678012842f) (w 0x3202122c4c3035d 0x21dc158820f12f2 0x1ec11a821f03de 0x21ec0bf818102f6))) (q (q (w 0xbdc01488270432 0x88442b4029929e 0x2f7c1fb86710bf6 0x16ac2d48877108e) (w 0x130c43280290b4a 0x5ec0c0892f042e 0xa610c887b02fe 0x83e0a780cf0f1d)) (q (w 0x49a10bc00d0051 0x169c4418c8101c6 0x6bc23988470c3a 0xac428b851b095e) (w 0x5fc0c0817b126a 0x1ec5f986eb041e 0x18cc10c887b042e 0x85c03d87ed05ee)))) (q (q (q (w 0x21ec28c851b041e 0x2fa467a40e38432 0x5fc0bd818108e6 0x1b1c25780e381c6) (w 0x53c063878e824f 0x2f745508c070faa 0x5040a481510f5e 0xcec19c8335024e)) (q (w 0x49e0bf818102f6 0x21ec42380e30e91 0x1cc2071c6c70432 0x54454d4127824e) (w 0x38c0938bfd0eda 0x86443d80290d8e 0x53c23d87528053 0x2ddc499877d073e))) (q (q (w 0x20c01080670d06 0x169c5ef40e393f6 0x168c37b81d501c6 0x5d40b882f50b62) (w 0x27ec5b8816902e6 0x38e05a80210106 0x198421e41278966 0x157a0bdc3d701aa)) (q (w 0x1cc28385ff0552 0x1d446f83ee82ff 0x114c2288ad880eb 0x83e49a882c8303) (w 0x1d210bc2b11269 0x23dc5f240758052 0xcdc2288b348433 0x886239889c843f))))) (q (q (q (q (w 0xcdc123c5a315b1 0xa2e48f84f284f3 0x13f439082591361 0xb0637b86b90f8a) (w 0xe7a168c4c30525 0x38405a80a502f6 0x2dcc205840682f7 0xc3e0148119027e)) (q (w 0x10dc37e83371545 0x2d42d183e5061e 0x154a187c0e1019a 0x5ec4da847b029e) (w 0x5ec041830e82f7 0xa4c4fa417b87e2 0xc462298a12861f 0x2d455884370666))) (q (q (w 0xfbc155817e8627 0xc4c1d181190206 0x20c06e85a700e6 0x5ec2d180b501c2) (w 0x53c10b89f082f7 0x1ec0bd89b50d82 0x167406e80b50b56 0x5fe25986fc82f7)) (q (w 0x24cc35c86bf00f5 0x1b042d384b70b56 0x85e06f817b016a 0xa405a82430d9d) (w 0xa8c121c2b10896 0x27543dd87908557 0x24d2155c2ab031e 0x245c15588170486)))) (q (q (q (w 0x90e5f986a50e42 0x90c155c5ab00f5 0xe942d3817b0a0e 0x85e2ce82170746) (w 0xa4c121ca950871 0x2272110c0450442 0x5fc022822113ea 0x12e42ce85a7016a)) (q (w 0x5ec10b84f9075a 0xcdc1cb843682ff 0x8842d1817e8443 0x2ea0bfc0b5042e) (w 0x1d8440687a10992 0x5d43454217902e 0xe9421e817302e2 0x33c06580b50742))) (q (q (w 0x3fa19ac02902fe 0xce601484e901e6 0xce41c4861b10dd 0x1b64371846508f2) (w 0x3c4022838317ca 0x5ec208813f02a6 0x10dc229843d1562 0x8841d680510106)) (q (w 0xcd405a817f019e 0x23d411980108673 0x2614033807f0f8a 0xcee2d5807b027e) (w 0x55c00882330c19 0x5a44c2833b0f8a 0x177449c84b900f6 0xcd45b885ab0dee)))))) (q (q (q (q (q (w 0x2d406583390746 0x54c19d401182fe 0x177449c80110dd2 0x12e40b48b710dee) (w 0x32c19a83390746 0xfba008c0b502fe 0x130c008846f012a 0x8644de8670812b)) (q (w 0x5ec2088095008a 0x49c00884bf0986 0x33d204ac011097e 0x154c12f83ff086a) (w 0x5c40ba86f70fe6 0x2dc4499820702e6 0x16ac03d80f9016a 0xfbc1f8811b0232))) (q (q (w 0x442d385a30a0e 0x49e0bd8095027a 0x1b642328473061d 0x27d4121841117ca) (w 0x2f9436c846508e6 0x49c06f80cb008a 0x2d4208859d0b4e 0x25604a84b502f6)) (q (w 0xcfc23782190089 0x5ec2088095024f 0x5fe0a98134812b 0x10dc19985a706b5) (w 0x9423780b5012a 0xa8c0d38ab68487 0x1c8445b89171332 0x18641ff84b70bd2)))) (q (q (q (w 0x24cc0b686b9031e 0x2ac40bd80b516e2 0x169c2d5807b012a 0x160451087ec834f) (w 0x1c7c03d82350b7a 0xfc433884c317e6 0x22cc0678cf684bf 0x154c261829304be)) (q (w 0xfbc1f88ab10ce2 0x90c2d580830b3a 0x9e2008c0950022 0x167437e843708a6) (w 0x440d380df0487 0x91a008c095016a 0x114419b808d0b3a 0x2d404a8011085a))) (q (q (w 0x10e422a821e8023 0x1fc09e814d17b2 0x5c40b980110282 0x23601480b502ea) (w 0x28a204ac4b9027d 0x5ce04180110282 0x37c0a681711261 0xcc41e48221019e)) (q (w 0xfb409f8051075a 0x168c0088141016a 0xd6c199843680a3 0x9605a846f004a) (w 0x2345b8814d0c31 0x168c2d385070022 0x20c05a802100fe 0x169c028802507de))))) (q (q (q (q (w 0x14609e80e2804b 0x1044028812707dd 0x252028c17b004a 0x504012805107da) (w 0x237c5eb40258022 0x10445b882c1090e 0x5cc2d3850707b2 0x4fc2d1811b14b6)) (q (w 0x440a0802507d2 0x14601480b502f6 0xa4205831111bd 0x119423989f517b6) (w 0x32c06f8411008a 0x296c5f286d900a2 0xfa42ce85a702f6 0x1460088141004a))) (q (q (w 0x344c090818100e9 0x2f6c2048211028a 0x168c05a80cf01be 0x4fc1f383e50b3a) (w 0x440a0802507d2 0x4c5c3407580a2 0x90c0678075020e 0x941f4813f00a2)) (q (w 0x4605a80110282 0x1c742ee82e316cd 0x96014893e8027 0x22007c029001d) (w 0xa44ed40098052 0x1d6014830080a3 0x140a041c02909d9 0xa4362408d8052)))) (q (q (q (w 0x38e0148b02812b 0x2d02090c0291391 0xa45d441278052 0x1960148064827b) (w 0x18220a2c0290be5 0xa4583414d8052 0x5ce01486dc82e3 0x78a07bc02901ed)) (q (w 0xa407941758052 0x5ee01488de81e7 0x1caa0c0c0290851 0xa43a241a78052) (w 0xa6014842083c7 0x10441b5421f89a6 0x306436c824d08ca 0x11cc168422197ca))) (q (q (w 0x91e16489fc8487 0x1fbc0c785e10a55 0xc942cd88390b3e 0xc944db425f8656) (w 0x7d40ef42798656 0x9e62f0827883bf 0x20cc160c98909e5 0xc9413c88390b4e)) (q (w 0x1fbc12f883b064e 0xc9c19282c084f3 0x9e62d582788583 0x20ec13c82c11065) (w 0x1b64462425f84be 0x384403427997ca 0x2d2c03a425f84be 0x9e2160c4350526))))))) (q (q (q (q (q (q (w 0xe6c0b8425f84be 0x34c1604171848e 0xb061cd800884f3 0x184430785ed04f5) (w 0x197433d85c68593 0x24d460c881685a3 0x2754151881685c7 0xc063908935122e)) (q (w 0x205c3b981510dc9 0x8c4586430f912a 0x1912188c1ff046a 0x2ce4109822f04fa) (w 0xadc31b826f1832 0x1d42192c25f029e 0x52c4bf41438286 0x154c2648aba8297))) (q (q (w 0x1fec59c4327895e 0xcae5f986a51436 0xcc64268c7f1269 0x206c40983f711a9) (w 0x111c0fc4335846a 0xad43fe83f7035e 0x24d414083350f56 0xcac5f2891109e6)) (q (w 0x1ac31c41f98662 0xa8a19ac25f00da 0x7e440b89d50ff6 0x19120fcc721122e) (w 0x21e412f826f0426 0xce665a87950fbe 0x205c31a89a109e9 0x1f3412682e10e06)))) (q (q (q (w 0x20b43da89c10212 0x8bc18281f50402 0xbdc250885d05f6 0x3b4150430599be) (w 0x4240f48703102e 0xa1c14487b5105a 0xaf418182f904fa 0x217466f83050672)) (q (w 0xb02076c2f70f2a 0xc4c35941e9848e 0x59463e87d6848f 0x40d3427d82be) (w 0xaf66648858850f 0x4aa160c4790255 0x97c528412b88f6 0x2409e8982860b))) (q (q (w 0x47408f86c08013 0x4f61df8b38823b 0xc8418f81b10e75 0x1062189c6ad0c9a) (w 0x2c003843516e2 0x130c0fe43398866 0x21742198115097a 0x7f619c80d9112a)) (q (w 0x45406382831995 0xdaa0fec1fd0866 0x337c34c43398866 0x1c0058b708677) (w 0xd160038b70867b 0xa2e446828b11e9 0xbba1a4c0d7102d 0x1e5208ac115067a))))) (q (q (q (q (w 0x2e6c06388171846 0x45417b800b130a 0x4540638cb4822b 0x1e5466f890e822b) (w 0x45619e811486a3 0x1fa219ec4fd1119 0x45441680c701ae 0x11d4130411583fa)) (q (w 0x31e41a782a3070a 0x21e444389d50a5e 0x23445f286cd109a 0x205c390891709e6) (w 0x332c09641fd84be 0x554600426191d2 0x52e15b814a86a7 0xaaa0a1c2b70285))) (q (q (w 0x1ed40ee87730296 0x2fcc35287950286 0x31c05880d7102e 0x52e66f82608287) (w 0x1c643af82010b11 0x32b435b8101032e 0x104c1a08305111a 0x2bdc17382570b42)) (q (w 0x21e43ef8cdf03fa 0x1bac42682d90f2a 0x1c3c5f286d917e6 0x97c14d885d09e6) (w 0x4fc600806700f6 0x21ac08281430142 0x28606380d9022a 0x36405083510ee5)))) (q (q (q (w 0x2860a1884d018e 0x2784539823904dd 0x5040aa87730c6e 0x1f7c5f986a50142) (w 0x21ac063879510f2 0x97c0a1884d022a 0x337c19340a18692 0x2843da8ccb01b2)) (q (w 0x28606381150286 0x32d425787cd11d1 0x284416811504ce 0x40606380d919be) (w 0x1f340a5857f0de9 0xb84212855705ee 0x217466f8101102e 0x21ac005800701b2))) (q (q (w 0x44c0638795022a 0x264a050c0a1105a 0x97c321410184be 0x65e12f85cc8287) (w 0xcba0eec25f099d 0x97c35b41fd84be 0x95e12f894c8473 0x18e2130c25f0d75)) (q (w 0x97c31e426784be 0xb9e12f868e85b3 0x285a182c25f0a7d 0x97c625432f84be) (w 0xd4612f8c988693 0x11021acc25f1179 0x97c320435b84be 0xdae12f848a86bf)))))) (q (q (q (q (q (w 0x1ef21b7c25f0955 0x97c094437384be 0x9be12f826e8253 0xd8a049c25f0125) (w 0x97c111436384be 0x1ec4ea81b68447 0x1d435e425f902e 0x1e5417b84f7112a)) (q (w 0xddc51f80cf05ba 0x179c1f984bd0986 0x37c08e81150d82 0xdd6006807a823b) (w 0x11c4174833f18e9 0x1e541528495049a 0xadc3fd89170dfe 0x1ec12f89d50e42))) (q (q (w 0x205c00888870b56 0xba62d383d701aa 0x21e419280cf0f29 0x205c08e886b0fbe) (w 0xba4426800d00f6 0x1564027400d81c2 0x47612e8a0c809f 0xe8c08c80110981)) (q (w 0x205c05d876084bb 0xba61f984bc8177 0x8921bbc26704ad 0x2e421bcc23300d2) (w 0x161c1ab43858bc2 0x6d417c88dc86af 0x189404486e70e3e 0x173c307438997e6)))) (q (q (q (w 0x1cb40a343978572 0x22427e82fb11a2 0x1b9437384f30e42 0xe663ef8879111a) (w 0x24442328b8d0259 0xe6e35286ab0daa 0xaee42882bb0f0d 0x19345dc831705bd)) (q (w 0x96439085dd122e 0x24e04981b8873b 0xe861a38a8117c9 0xe8e3ca89150755) (w 0x1f721d2ca43102d 0xc8c11b828106d2 0xda635286eb0642 0xeae4e882cd137d))) (q (q (w 0x16fc2de820106d1 0xec60c28226875b 0x2da1dfc1510edd 0x41409743c9819e) (w 0x5043e28d03020b 0x7cc18b822a825f 0xf5624a829283e7 0x6f40bd80c301ed)) (q (w 0xc404c80970752 0x3640b487408063 0x6da04bcc0701be 0x1ae425b818f056e) (w 0x16ac2d3807b0133 0x1f42061c0df1266 0x1a8c52d84b7064a 0x1bda07bc0d902ba))))) (q (q (q (q (w 0x8d40ea86c10b32 0x6de35c873f0d06 0x1f140db806701ed 0x1f220dbc0d90f92) (w 0x38449980c301ee 0x55406f8c0701b2 0xe241b083e081ef 0x1eac11a83f711a6)) (q (w 0x1b021c4cbe50d9a 0x3dc03383890b36 0xf2403d81b70a3a 0x1f240ae87c51266) (w 0x37c06c8c070186 0x302a061c0e102aa 0x18dc34982a3045a 0x1f412a85dd056e))) (q (q (w 0x24cc0b480c3019e 0x38406f80d9180e 0xadc1514097812e 0x11cc02687868187) (w 0xac41e4861f1202 0x3de2c6847c809b 0xa520aec5070861 0xde01b861f0386)) (q (w 0x1bda0dbcaa109c5 0x301c37b4255818e 0x32521c4c0cb018e 0xcd431f8a2f039a) (w 0xad4159831706be 0x1eca18dc9390636 0x28444f781490712 0xe26242819686bf)))) (q (q (q (w 0xea600b80190ae1 0x10602080430c2d 0xaf2021c1e100f5 0xac459c41e1868e) (w 0x1af42a7802487cb 0xbec49d40258526 0xfa617d832087cf 0x11921f6c5a500f5)) (q (w 0x22dc48b86d7072e 0xb844618842872f 0x21aa1f7c7210dae 0x4543604407837e) (w 0x79408f8078822b 0x234c443411f8de6 0xe2c55944099092 0x33dc3c488511122))) (q (q (w 0x10042a9440b88f2 0xca61948218881b 0x204c40783591035 0x22441fb85fa881f) (w 0x214443788951116 0x2244ce88148827 0xdc442844198c2e 0x16340a24421835e)) (q (w 0x1220a2c499012a 0x8bc189442988f2 0x14040a186fa885b 0x8a423682268287) (w 0x10be62b88808453 0x92e33883db0495 0xf6e12084050959 0xcb641886810659)))))))) (q (q (q (q (q (q (q (w 0xda61fb83690b7d 0x16ea1eecae507b9 0xda2218c50f0a22 0xda635283e90e3e) (w 0xfa61b884211129 0x1086287851114c9 0x283221bc5a900f5 0x48407c83830ba2)) (q (w 0x48620881d5024e 0xffa093c27b114d 0x1a443ef443b89f6 0xbf40c9443d82be) (w 0x12041c441938992 0x12040cb43898e3e 0xfdc46981af14da 0xae415041978842))) (q (q (w 0x1c8448b881304b2 0x15a461f86168543 0x1c6c39c85f105b6 0x1cb417c82fb0c8a) (w 0x7fc2b444418e42 0x6ac1c241d183a2 0x2ce404484410366 0x80407441ab89fa)) (q (w 0xb0c18a81f70b7e 0x982074c539057e 0x132412541b386c2 0x11220fbcbe50dc6) (w 0x19c20ffc6450e72 0x92e5f988d30712 0x1044052847911b5 0xd8626a828305d2)))) (q (q (q (w 0xe16445892b10dd 0x207a1c4c23f0645 0x34c1ea4449926e 0xe2615a838887ab) (w 0x1d607b80750525 0x90e46982430ce1 0x692228c0830049 0x20c53c41a5859a)) (q (w 0x29da229c3f3086a 0x20e1f984350106 0xac417b814d1295 0x51a1f9c9350fda) (w 0x115e27e81ab03a2 0x2fcc38f83ad0dcd 0x284c2088ace875b 0x14dc0264459950a))) (q (q (w 0x1f5c3978527056e 0x1bfc48b815f02ca 0x115c1cc415f8e42 0x2b641e3862a88af) (w 0x17542ec85e90822 0x10fe21f8aa8878f 0x50a19fc33f0cdd 0x1214206414382ca)) (q (w 0x24c1a68100881b 0x1e5c29e825b04a2 0x20940c78601054a 0x20ac40288290f86) (w 0x116e39086ff122e 0xb6603782d90ca9 0x129c4c683b30ad5 0x308438584c3094a))))) (q (q (q (q (w 0x9dc25482e48767 0x9de2ee864d04a6 0x5bc17383510239 0x15b42c2839104ee) (w 0x1efc40789750372 0x6440c48c210e16 0x10841ca411d9026 0x11d41fb81af068e)) (q (w 0xe9c08142e588ee 0x6a173c00b0232 0x14e426384c5081a 0x210c426885109fa) (w 0x1c8437f8849108a 0x180c2498a768037 0x188c1ee84228723 0x1b4439a83910bd2))) (q (q (w 0x11641ae825703fa 0x6bc2398447138a 0x20b41de87e50892 0x2f9448886cd104a) (w 0x308438587210e5a 0xea4194425788be 0x6bc23b8263071e 0x1f941a38ab319fa)) (q (w 0x1b344128829105a 0x1bfc13e8be51222 0x28dc4cc42638e42 0x1aca15dc7870576) (w 0x1772194c55f1726 0x24544db438f944e 0xe5612c83c68723 0x4fa1d3c5810a8d)))) (q (q (q (w 0x66403d43c780ce 0x216042807a8333 0x7aa045c21b0115 0x86c0f641eb8436) (w 0x7960f2807a83db 0x1ea040c08100f5 0x86c2d6407d80fa 0x1086285807a87bb)) (q (w 0x1d72211c54b00f5 0x68403d44638436 0x119e10d8a8c8343 0x17d2236cb1900f5) (w 0x86c13a446f8436 0xa9e153807a84eb 0x1372238c21b1375 0x86c33944758436))) (q (q (w 0x120e10d853288ff 0x1d52242c90b00f5 0x86c38044878436 0xb2e10d82ca8917) (w 0x1ea246c21b10a9 0x86c1024135826a 0x1e603c807a840b 0x1ea04ec09d00f5)) (q (w 0x5fc03d448f8df2 0x12463c2807a82ff 0x1ea05ec0bd00f5 0xd4c03d4493924a) (w 0x86e10d825e86a7 0x1ea08fc11f00f5 0xe3403d41a5834a 0x97e1e489c680f7)))))) (q (q (q (q (q (w 0x339c06380cb0d71 0x125606586c0871b 0x92e02c825f0495 0x20b224dc18f0549) (w 0x207a24ec82900b2 0x20a441684490496 0xae411582b9104a 0xfb2125c5a30ac2)) (q (w 0xe12252c29b03f2 0xa5c5598383015e 0x1b3436c84a504be 0x214444a888b17ca) (w 0x92e2cc85a30496 0x1141c2c0cf1981 0x20b4414849d1182 0x127614d86811062))) (q (q (w 0x8fc11d82f903fd 0x2fcc3728b390e7a 0x1eac10d41ff8572 0x119211dc2b90536) (w 0x19b439a85ef088a 0x1f5c17d82f9047f 0x11e402c854511d6 0x1a9410d80598a1e)) (q (w 0x2fcc45384f10db2 0xa6c0fc421b97ca 0x129e1f685a3094b 0xae414d821b0939) (w 0xfb4253825f08f2 0x50c350421b8496 0x1c8434986ff17c6 0x1d34036806b0bba)))) (q (q (q (w 0xfdc11a84a504be 0x214444a888b17c2 0x168c1f6821b1062 0x166412585610536) (w 0x86e5f1831a8287 0xe3a125c09719f1 0x2b4515431b8572 0xa1a056c61f0c36)) (q (w 0x20c06942878cca 0xbdc138407580ea 0x136407b40838986 0x77a1c7c287012a) (w 0x20a439f88e1007a 0x1f5c61241df8f86 0x77c12c82fb0936 0x1fb41c489350502))) (q (q (w 0x24e45f986a5046a 0x1c8439685dd0d26 0xac40148270894b 0x129e3f6893505ee) (w 0x12a6289850d0ba9 0x77c38b815f0cd5 0x144410083bb1136 0x13429b86250b76)) (q (w 0x177449c8bf30e3e 0x2112026c281046a 0x1294287887118f2 0xe2449a804d008a) (w 0x180c14d87bb0fda 0x1c8437f8bf30d4a 0x27541d282a4809b 0x1774349829b009a))))) (q (q (q (q (w 0xbdc2c685b6809b 0x221a0afc7ed094e 0x1140af81df8722 0x13410a84fb00ea) (w 0x1bfc2b0829b0b46 0x1360a183ed0e42 0x1cbc17c81871849 0x20a43eb825905f6)) (q (w 0x30920afc8eb1366 0x882100c2df039a 0x1af42e384730562 0xe9c559422184be) (w 0x72c614881f1516 0x8d4230818f11c2 0xad415982008723 0x21c412c815f062e))) (q (q (w 0x15841c888290fae 0x80612f81430c06 0x2754426821b0e5d 0x8043ef8879105a) (w 0x2fcc38f86a50536 0x177432686931272 0x1c843968be50d9a 0x8062d1804d07da)) (q (w 0xf45f1815105b1 0x238440f87c7069a 0x63c35089b70e7e 0x1bfc2ee86931272) (w 0x38a01ec25f0e42 0x1604143847d0932 0x21240a78a8b0422 0x1c7c11a803d0392)))) (q (q (q (w 0xa6c10a84fb17e6 0x85427d81df0286 0x13412f85a30402 0xa6c1f687210dfe) (w 0x126c612403d8286 0xacc16f8161039a 0x12a40af8317056a 0x104425d404d84b2)) (q (w 0x1d8c48d83528287 0x340c02d81510196 0xbec0c58644829f 0xadc6118a730e5e) (w 0x1a4c5f986a504de 0x1c8439684a90bba 0x1a8440f415f84b2 0x166401e418b9052))) (q (q (w 0x73623c82e0807b 0xf20efc40710dd 0x55c27c403d8b42 0x8bc17c81268403) (w 0x1b9459c87df19ee 0x229a093c2b9126a 0x49c67b8a6106ce 0xae414d8045126a)) (q (w 0x84604a8b2c824f 0x86e09e80970ee5 0xeb2137c2350b75 0x20b440f8449046a) (w 0xacc07342878f86 0x39e49a87ed0712 0x11216fc185067d 0xa6c40f826304ae))))))) (q (q (q (q (q (q (w 0x1274155803d1056 0x212c0cb888484af 0x1c7c375888d1122 0xfa4022419797e6) (w 0x1cb41ca4263968a 0xa84445433f8e42 0xcfc2618262869b 0xa6c0cb834d09fa)) (q (w 0x95c1558bf30dd6 0x5540db4353807a 0x2243a88ac90f66 0x11406c80ad0562) (w 0x221411b847305ca 0x1bac352888d1096 0x2f943668bf30e3e 0x2b625087210e5a))) (q (q (w 0x1cdc2f882851771 0x12bc51e83650472 0xcfc22284c30ce2 0x177434985d90baa) (w 0x9642548c210e16 0x6de30187210e5a 0x1e443b781570719 0x21241b482b70482)) (q (w 0x59427e88870456 0x2b43018bf3036e 0xf412c829b06a6 0x2aa056c2570556) (w 0xadc437836b0686 0x8dc1fb822b0c0e 0x12a45f986eb0036 0x1cb42ea85d9088a)))) (q (q (q (w 0x1c2c4e282590e42 0xa6c1a684fd1842 0x6c0df84128037 0x29b40e88c928037) (w 0xe6442685410bda 0x98c4e2801b112a 0x1c2c37f8bf30dd6 0x17542ec84451842)) (q (w 0x1cb414d834d09fa 0x6e0cb82590e42 0x1ecc0bf80cb04a9 0x21a40af835b0f26) (w 0x1f6c446884b110a 0x1c8439682590952 0x154c04b874682bf 0x29dc1ad84730f4e))) (q (q (w 0x12a438687c71086 0x1cda0b2c7210e5a 0x1142f884770472 0x27141158a770566) (w 0x59411b81af08e6 0x175420884450bd2 0x1bac14d84fd0bb2 0x12a4610870b17e6)) (q (w 0x180c390872d04b2 0x2ac26281b282cb 0xfdc0d787271252 0x21241b488670566) (w 0x5943eb822b0812 0x9642548bf30dd6 0x57c30187210e5a 0x1f7c22b888682cb))))) (q (q (q (q (w 0x12a4610870b0dfe 0x594390872d04b2 0x2b400d860302be 0x6e12b803d0556) (w 0x19dc056c0f903e5 0xf240a0807b1322 0x504056813e80f7 0x1f43a387c0815b)) (q (w 0x1b3438680ad00ce 0xf24390872d17ca 0x53c155807b04b2 0x221a00dc03d0036) (w 0x96c3f1407b867a 0x7d41d481010cda 0x286c15982290d22 0x83c0c785390a7a))) (q (q (w 0xef4300882b105a 0xa6c3e188251052 0x177449c8bf30d4a 0xf4390872d0dfe) (w 0x63c1e041018036 0x40412c888502bf 0x1cba0b2c03d0036 0x15cc0c78a6f062a)) (q (w 0x321c4c3417f84b2 0x5bc0c6858106a2 0x24d41c48691055a 0x221c1508971046a) (w 0xbdc17c82fb02fe 0x7543f98573087a 0x40412c84a902ca 0x2fcc38f86a50536)))) (q (q (q (w 0x1cb42ee86931272 0x20b2080c01b0e42 0x6c01e829b08b6 0x13415c89b282cb) (w 0x2fcc352888d110a 0x1cb42ee864d0d26 0x59400d803d0e42 0xe72026c10104be)) (q (w 0x594026817f83aa 0x6e00d810104be 0x31c16b404d886e 0x2b403ec07d0926) (w 0x4060b0843c815b 0x1eac28e85a7050d 0x586026801b105a 0x59644682350769))) (q (q (w 0x10ac0338153027d 0x8d447388f50e86 0x177449c8bf30d4a 0x65e14d832b05fa) (w 0x1b94093809713fd 0x3e40cb87b5112a 0xcac17e81650fe6 0x2fcc352851d0536)) (q (w 0x1a94073888c832f 0x1cb412c84a917e6 0x177449c81010e42 0x29c077862c81cf) (w 0x63401d858104ce 0x1a4447a863f055a 0x1a9411a838911ce 0x1cb42548bf30e3e)))))) (q (q (q (q (q (w 0x177449c81010e42 0xbe417b87f303aa 0xee12c857305f6 0x29e17584390505) (w 0x21ac1c583b30695 0x1dcc04b8045014e 0x2842d3884d06f2 0xbdc17e803b0f6a)) (q (w 0x7543f9857301f2 0xa6c0cb860301ce 0x1b8c2ee89390a3a 0x13400d825917ca) (w 0x10e201dc161007a 0xa0c0988455017e 0x33e41cb40bf89aa 0xc2073c7211062))) (q (q (w 0x10e403880550506 0x41409785b103d6 0x136402f80c10266 0x32c02d83c9066e) (w 0x246a018c1411a06 0x169c40f40558196 0x208c261841b148e 0x2f042d880bf0266)) (q (w 0xc4108809514ce 0x5443b180e700aa 0xf240a08d0300b6 0x6c01e882b04be) (w 0xd7a00dc04d0076 0x13400d803d02fe 0xe1467c401b8076 0x30d41944031865a)))) (q (q (q (w 0xf414d803b8abe 0x156210804d8036 0xc614d882d0062 0xc411a86e51061) (w 0x134c4af405f905a 0x5340798271087e 0x18dc15882f70f06 0x10d411a89350fda)) (q (w 0x2444122847c817f 0x286c32486ab0b02 0x130c2c08c448183 0x30417b82710b6e) (w 0x6c05f805e8183 0x53c018c031105a 0x141c026849c80bf 0x7c42cb40bf807a))) (q (q (w 0x17a414482f7060e 0x31ec0f784f10a8a 0xa6c418868119f2 0x8d41e488250f86) (w 0x1cf40a4882d00be 0xc412f803d17e6 0x38c2a7822080bf 0x10d46418bc104e2)) (q (w 0x340c02d80bf00be 0xf7a018c0310036 0x1f8403483fb0ac6 0x14e40ff405b86f2) (w 0x66c0ff889080bf 0x17a05fc8750fb6 0x9043b7876b0eb6 0x1eb41ac405f8dca))))) (q (q (q (q (w 0x33c04b87b10ff2 0x1a9415c875100be 0x90431b405f97e6 0x25c1a1877706d6) (w 0x24a426287b90156 0x21445a2835b07ee 0x222c3f387fd10de 0x2cc155805f1102)) (q (w 0x2fc5f986eb008a 0x6c018829b0a0e 0x50c10c405f807a 0xd1c55984c30706) (w 0x1ff4428840b04c6 0x117c15581bf1116 0x2fcc375829b00be 0x17e01e8be50d9a))) (q (q (w 0x1dcc536823d1925 0x21ac42684c7098a 0x2cc1558b45012e 0x4f437585070036) (w 0x1b940fd829b0ff6 0x1a9444a819505f2 0x17c018803d17e6 0xee422683048157)) (q (w 0xdc41608c7b09e2 0xbe4055804519ee 0x1fec372819503f6 0x17c3ef8887112a) (w 0x1bac35280310536 0xca02fcbf30e7a 0x6c3d580bf046a 0xf42ee89390062)))) (q (q (q (w 0x8ec44a40ab80be 0x72202fc05f0156 0xffc52d85e90532 0xae460c824d0c32) (w 0x2fcc39e85070036 0x2c401e825f0792 0x2ae0a0807d027e 0x2ac14b8a5b0825)) (q (w 0x50401e807d0556 0x1252055c05f04be 0x28465a80b1826a 0x17c0a080ab0ffe) (w 0xae402c84f08157 0x8d40198c7b08f2 0x2fcc39e86a50036 0x2f9436c85dd1272))) (q (q (w 0xd7c01880ab04be 0x225202cc03d00be 0x2ac02c88870636 0xe4a02fc43700b3) (w 0x283420c804106a2 0x1bec0c6829d0306 0xda434882ad02de 0x329c15982fb0c8a)) (q (w 0x1fb40b283891102 0x40411a87ab126a 0x1774352871f1272 0xf414d805f17e6) (w 0x16428e80310036 0x148c10d81268083 0x10444a87fb086e 0x16428e80310536))))))))) (q (q (q (q (q (q (q (q (w 0x2ae5528be48083 0x11e4217823f09e1 0x2f9436c8bf30e7a 0x75434881870572) (w 0xbec17c85dd1272 0x2fcc35282b911d6 0x177449c825f0202 0x2e8443740bf86be)) (q (w 0xe0c01f80af00de 0x1bec32981830ada 0xbe417d86450c7e 0x274a071c7e71102) (w 0x63407188eb053a 0x1a440a888f5030e 0x75405f8297046a 0x24e4326870b00be))) (q (q (w 0x2fcc2ee8c210d4a 0x6c02c851d0062 0x17e01e804106be 0x1252058c0a10161) (w 0x43a05fc0a1128a 0x200413d84110682 0x8bc4e9824d049e 0x1934453825f0632)) (q (w 0xcbc60c40e38bba 0x1ac0c382fb01cf 0xa2c38e81ef00da 0x1b6405f884d01c6) (w 0x32d40588be5195a 0x1ffc44a87fb19ee 0xd7c02f87df10f2 0xf402081410792)))) (q (q (q (w 0xa6c02c851d0062 0x15602a80418036 0xf4020813b0099 0x17e06083f280b3) (w 0x2bc26184731211 0x21ac1c1847d004a 0x275c5d086170b02 0x17c4468cad109a)) (q (w 0xc402c8c210e16 0x13428384fb0036 0x16601e80550082 0xc4418e829d0e39) (w 0xbdc4e98163049e 0x275c2c083b70b6e 0x185c352864d0e16 0x7545f985dd1842))) (q (q (w 0x13ec02a805906be 0x6c01e8041009a 0xc6538801b8062 0x1a22020c59d0035) (w 0x20944148307031e 0xae459c8bb90f86 0x8c411785dd0d26 0x166c09180310dca)) (q (w 0x26cc4b8404d8036 0x1a4c15c80559672 0x6c026859b0bba 0x92c024404d8062) (w 0x3ec31840598ec6 0x34c3b887650ed2 0xf414d80970166 0x10a402240b18062))))) (q (q (q (q (w 0xa6c28380410162 0xbdc610870b007a 0xc4291804d00b2 0x6c2cd82b91672) (w 0x177434980548083 0x166c15c80410062 0x166c00d40418036 0x297c17c8362809b)) (q (w 0x214419a81d300da 0x1f9c440859d17c6 0x8bc445829b17c2 0xcc5f0899b0462) (w 0x224441880338536 0x1a4c49c8031194e 0xf402085dd0c9a 0x62a020c04d0036))) (q (q (w 0x6c11583bd0b3a 0x20a202ac03d04be 0x177434982b91366 0xc6c071884880b3) (w 0x15cc0b182b903de 0x1b61af825f08f2 0x5c035818701cd 0x23d438e88711092)) (q (w 0x1b418c82fb14de 0x7542ee89390572 0x15402c859d06be 0x2f9439086d90dfe) (w 0xf4020801b0b5e 0x13602682b90062 0x15cc4eb824d0875 0x18bc31582f70b02)))) (q (q (q (w 0x1a4c49c803280b3 0x20c400d85dd0c9a 0x1342cd803d194e 0x6c01e804106be) (w 0x94418340338062 0x22414f81fb0462 0x1062ee86931672 0x1360e7822f11c1)) (q (w 0x22402083030419 0x16bc1de81471672 0x20943e186030036 0x1c8439686ff031e) (w 0xcc2ee8939009a 0x10601e882b1052 0xca42e5880b0c9d 0x141c02084350abe))) (q (q (w 0x106019803d0536 0x102036c45304f1 0x10600d80310b36 0x9640af40b18456) (w 0x31c05388668167 0x1c7400b8351019e 0xc544b8816f11ea 0x15cc07c82f705f6)) (q (w 0x1f5c3c881d5141a 0xadc15a80b3110a 0x96425480b10566 0x1cb42ee8939007a) (w 0xc401980410e42 0x16dc2e085c6802f 0x157c194828f051a 0xf414d8507002e)))))) (q (q (q (q (q (w 0x6c2cd80330036 0x1540268146802f 0x20940a783bd1052 0x180c00d85af0f86) (w 0x177449c803d06be 0xcc390872d0dfe 0x1061158031802e 0x10418b85730159)) (q (w 0xf41af803104b2 0x87c3574031802e 0x172c227828d0c9e 0x10d4359855f0652) (w 0xf414d85070062 0x166c00b83c90066 0x1c7c07440178036 0x204c195893517e6))) (q (q (w 0x203c1ec88171036 0x158415580170f7e 0xc606e80728037 0x1bc4207401b8036) (w 0x9840378481007e 0x160c32b840d07b6 0x9bc322816f11ea 0xbe417d871f1272)) (q (w 0x177429c81910312 0xcac11a871d17e6 0x2f3c40d8813102a 0x1efc40783d9102e) (w 0xaac1eb8017100a 0x374039801b8036 0x4b200dc59d0036 0x132407e80a30252)))) (q (q (q (w 0x19a417e879f0ea2 0x2fcc3528be51222 0x21bc56287b90067 0x32400188810fce) (w 0x18941dd85f6807b 0x13fc2ea860504de 0x191416d86fb0e36 0x1c7c49c872d17fe)) (q (w 0x1c8417c82fb0586 0x1fb449a8bf30bba 0xbe41f3403f846a 0x17743f689351272) (w 0xc4c37a4041846a 0x6e2d3801a809b 0xce202ac0cd016d 0x1bf4149406f84d6))) (q (q (w 0x5ac1ff40ad95aa 0x37412e806f02da 0xb62037c247086a 0x174c2ea84e10152) (w 0x17a423981d70032 0x2d6c34882290a56 0x9d40c281bb1316 0x24441eb817917ee)) (q (w 0x1bfc2ee893917ca 0xaac00d87210e5a 0xac42d1882b077a 0x20144168829041e) (w 0x6615580170f86 0x4741c180af1019 0x183438e86170f42 0x25d45e78815046a))))) (q (q (q (q (w 0x2a61558017102e 0x1a440ea80d70ded 0x24d41588bf7030a 0x5e406e825d022a) (w 0xaac2ee89390152 0x3d445240b18036 0x262c34885e905b6 0x1fb41588bf7030a)) (q (w 0x24e40548179126a 0x2c400d82ab0bba 0x110418880568167 0x6b41db82770562) (w 0x1ec0dc86170356 0x221c4358cad111a 0x40405880b310f2 0x308449c86ff0e16))) (q (q (w 0xaac30185dd0e42 0x6c00c85a30152 0x6401d801a8033 0x1ba01dc5a30a0e) (w 0x141c01d801b01c2 0x16742d380190b46 0x6e02a83d88033 0xf8200cc0170032)) (q (w 0xb201dc22705be 0x5c40d80390cea 0x10dc01840578032 0xac455a405780ae) (w 0x1c9c13f80890822 0x9840fe8a730e6a 0x271422c835d06d6 0x203c3df860312ea)))) (q (q (q (w 0x117c40a802b102e 0x20145f986a5088e 0x308438587210e5a 0x19c421b8019002e) (w 0x2d941f68057005a 0x13ba037c0170032 0x2acc406807b8706 0x205c4098a950bf6)) (q (w 0x1b3426184370056 0x1bc0528be50ce2 0x20245b283ed102a 0x1be02b8019002e) (w 0x3344fc40a981c2 0x5ba058c0190aa6 0xdcc11c8089035a 0x1e1c2578a7303b2))) (q (q (w 0x2f1c0f880cd13f2 0x2c420083fd02f2 0x1f1c422884909fa 0x10dc0d2881f1096) (w 0x1bfc5f986a500de 0xfb405480a50e42 0x1e2a058c0570032 0xaf42fd8ab300f6)) (q (w 0x10dc54a80cd19c2 0xfdc0528be50d9a 0x6bc09584c308e6 0x1bac05883f711a6) (w 0xfb405480a517e6 0xd3a02bc06f00ae 0x221c03dc0cd19be 0x2a60528019109a))))))) (q (q (q (q (q (q (w 0x10dc037805701c2 0x24d4507862480af 0x206c015806f846a 0x6402b8b650fe2) (w 0x384058c017102e 0x644ac881e8167 0x15c06588c6817f 0x38e05880730032)) (q (w 0x33e423d82fb0d29 0x1fc431281b50502 0xfdc49a87ed11a6 0x2cc052801701c6) (w 0xfa071c057046a 0x1f1c422804103aa 0x6400b881f10a2 0x1fc43f383ac807f))) (q (q (w 0xfc073c3f7046a 0xfe02b80e30a3a 0x2b343c380a700b9 0x59c0668107180e) (w 0x9d45fb81bb033a 0x207c4a5817901ae 0x24d4158801917ca 0x29402b87ed05ee)) (q (w 0x14f434b82c680bb 0x189409583ad06de 0xa0447c83f711a6 0x1c7c21889350fda) (w 0x24ea053c23517e6 0xbec28e85a1017e 0x404053881f00ba 0x1c7c49c82810862)))) (q (q (q (w 0x177449a87ed1222 0xfc3018be517e6 0x5c05980a5046a 0xfe058801900ae) (w 0x94c26684cb1925 0x6c419d8943045e 0x4f40ab86e70ae6 0x301c67388ef0f6a)) (q (w 0x223465683790ee6 0x2fcc375884d05ce 0x2942ee8939105a 0x2cc06e86c10032) (w 0xfc05080b100ae 0x33407687f480bb 0x21ac01987b5180e 0x2a406e86c100ba))) (q (q (w 0x20b4050884d0166 0x2c401f87df10f2 0x1d8201fc01900ae 0x28c3fb87a1012e) (w 0x203400c8b65005a 0x206c00b803f0046 0x1d40ae402d802e 0x6400b802301a6)) (q (w 0x38401f802d086e 0x2984121881a805b 0x6400b880916ca 0xb402bc0a5007e) (w 0x29e21b803100bb 0xaa4168837b03c5 0x5e428383ff019a 0xfc054c3ed086a))))) (q (q (q (q (w 0x10dc053805d005a 0x202406081f8805b 0xfc0708019002e 0x1d41ee405d805a) (w 0xc402e8056814f 0x6402f881e8063 0xc402bc0c1007e 0x206a018c02d007e)) (q (w 0x6400b8b650fe2 0x17e01680e100bb 0x6400b80c11011 0x38401f802d00be) (w 0x17602e802c80bf 0x207c00b80bf0081 0x168400c88450f8e 0x298444840418a3a))) (q (q (w 0xbec49d81d50b42 0x24e450d81010502 0xf0c37a850f0d5a 0x27cc48982371192) (w 0x17402083f7019a 0x294018851d002e 0x15c016823500be 0x4f2016c03f005a)) (q (w 0x1e5436082c5180e 0x29843a380cd01ba 0x6444a80e1014a 0x5c01688170142) (w 0x205c07080a88063 0xb4018803f002e 0x38440b4041886e 0x29c0184057802e)))) (q (q (q (w 0x17600c803f0082 0x221c02e807b0149 0x5c0168817109a 0x7c4026405d8032) (w 0x2bcc2618c8b0676 0x15345bc854f15b2 0x21e421a802500ca 0x32b4066884d105a)) (q (w 0xc402e80570b42 0x46401f80410032 0x5c40b80dd0d82 0x20b4477802d0142) (w 0x25541bc4031805a 0x21343a387730256 0x21ac1c58192807f 0xfc60387b50062))) (q (q (w 0x1e542d0888d195a 0x29406e80cd0d82 0x2134020805d00ae 0xb440b882d0142) (w 0x1e1a016c019002e 0x1f22013c851004e 0x6a018c7d11256 0xb6016803f802e)) (q (w 0x19141a440418b36 0x15e538802c809b 0x1d443cf82bf0621 0xe0c40680af0f42) (w 0x275c2b68521076e 0x16644ba8815179e 0x2fcc27986a50e1e 0x1efc40488131036)))))) (q (q (q (q (q (w 0x640168017100a 0x17e2cc802c80bb 0x1961e18cc10091 0xc8203dc0dd0191) (w 0x15b422083870622 0x13f40dc821314e6 0x222c3cc8891194e 0x20c444087e710a2)) (q (w 0x1a9401685af00f6 0x64279870f17e6 0x15c02e805f019a 0x5c00d802d0b36) (w 0x1d5c50587908037 0x24ac3c8405d8f0e 0x292053c7870f16 0x2e2c27540a9819e))) (q (q (w 0x13cc36588130152 0x15c00b80191012 0xedc18886e68153 0x2f3c4eb84410ada) (w 0x29cc2cc8975102a 0x1c3c05487810426 0x16bc5f984f30d4a 0x1efc402803f0c06)) (q (w 0x5c016801b101e 0x2a6016859b00ae 0x1df435c847b069d 0x10540ee40b18f92) (w 0x117423284030772 0x27e43b284af0aa6 0x645f286d9108a 0x20d41be40b3814a)))) (q (q (q (w 0xfe4095805c8183 0x301c05980c100d2 0x2fcc37581230162 0x29400c84f30d96) (w 0x3342cd80e101ae 0x15c054802d007e 0x1eca02ec0a901ba 0x4842e940a98356)) (q (w 0x15542cc8975102a 0x203430d861f0bd2 0x203c3df802d0066 0x1cb4279870f0056) (w 0xbf459c82b10e42 0x6c402805d0f42 0xae00b805707b2 0x1f1c3d380331085))) (q (q (w 0x9d2058c019103e 0x2a5c30d84670522 0x2d408140b3805a 0x38401540c18982) (w 0xedc129831081c7 0x13f44eb85730de2 0x252c42580bf0f3e 0x207c3e388490f4e)) (q (w 0x2fe00c84f30e1e 0xe0c044821d0de1 0x81c5fb80c10562 0x61429b80dd15e6) (w 0x20ac1a387970a4a 0x13cc4688829077a 0x33465940c1814a 0x1ec2074cbf70cb6))))) (q (q (q (q (w 0x1a943a887ad0152 0x2a6279870f17e6 0x110c035887506ed 0x236c1d08571083e) (w 0x94c322406b868e 0x1b9c2b98231045e 0x25c43d888850692 0xe0c57f806b10e2)) (q (w 0x130c1dc83f5093e 0x2f9436c84af0aa6 0x29427988d104fa 0x2cc074818508e6) (w 0x9f406080a90562 0x234430185af017e 0x294016805f09e6 0x17402b802b01c6))) (q (q (w 0x11cc1f7406b8036 0x1f4a059c0190166 0xac416780a919c6 0x9f4301802d0b5e) (w 0x1c8439682090162 0x2cc05284f311a2 0x17c03580e1014a 0xac00d805700ba)) (q (w 0xd8200dc041007e 0x64404810b03ce 0x154a015c01b002e 0xbe411380db002a) (w 0x8cc11e83f906f2 0x203c3b08c4300d2 0x2fcc32c86a51036 0xf8a00ac5dd1272)))) (q (q (q (w 0x88c20e84a3066a 0x25041a38371021e 0x29b400a8097014a 0x2f9437586cb0db2) (w 0x20144068bf309e6 0x64404880f0f7e 0x15c01580171036 0x13200ac0171036)) (q (w 0x12bc118822f057e 0xae17e879f1672 0x8c4a0855307ea 0x64404880f0f7e) (w 0x543d0881b00ae 0x8e00d8017100a 0x1efc40280331019 0x1e840118017101e))) (q (q (w 0x5c4098017002a 0x27d405580a4802b 0x135414182e90822 0x5408580cd0036) (w 0xce07080148047 0x194024802b1431 0xae5f9873d085e 0x84c30682fd140d)) (q (w 0x1e6465387b90ea2 0x9f41fa802b1062 0x154c26180cd004e 0x5c687842f095e) (w 0x2fcc39e86a5014a 0x13cc46885dd0c9a 0xcc0168a710b32 0x6c00a80190046)))))))) (q (q (q (q (q (q (w 0x9e03d80148047 0x9c41880dd0079 0xb42cd80150046 0x135402c4015807e) (w 0x2054279870f086a 0x540168a7100be 0x8e00b88050036 0x5400d806d0059)) (q (w 0xa3c19440278032 0x160427d855f0b6e 0x6c00a82030c2e 0x6440488150716) (w 0x20c096402b802e 0x2f3c0154033863e 0x8c406805700be 0x10b43cf4023802e))) (q (q (w 0x29c45e782fd0bba 0x201400d802d00be 0x8c3d083d9101e 0x2e3446d4017802e) (w 0x1e0c67188291372 0x1b640528019103e 0xb3432e401997ca 0x33430584d503c6)) (q (w 0x5c016892d01c2 0x62011c01b002a 0x134c25a8029059e 0x24b407081db0d66) (w 0x5400b802d0b36 0x12ba00cc0230036 0xac4167875119ca 0x76c26184d30052)))) (q (q (q (w 0x1a9449680e1007e 0xb400d801717e6 0x6600c8023002a 0x9c011c0ad0d65) (w 0x5400c85990a0e 0x5c06b801b005a 0x22c200ac02d0b36 0x2a0c17a8423011e)) (q (w 0x99400a4017802a 0x6e18480148033 0x52013c4250029 0x45c00a40298236) (w 0xb608480148057 0x5201ec1130029 0xbc400a403f85da 0x12617980148083))) (q (q (w 0x52026c2ef0029 0xbd400a4057861a 0x176134801480b3 0x52021c0430029) (w 0x9b400a405f83ca 0x1ae185801480cb 0x5203dc95d0029 0x2c2400a408388d2)) (q (w 0x25e57c8014811f 0x52052c4630029 0x26b400a40a985ba 0x2b64d480148157) (w 0x52058c8b50029 0x16cc00a40b38b16 0x3062f18014817f 0x5206dc46d0029))))) (q (q (q (q (w 0x191c00a40e388de 0x3b6153801481d3 0x52077c65f0029 0x6a400a40f388e2) (w 0x3f6689801481f7 0x52082c5770029 0x194400a410788ea 0x42e36980148213)) (q (w 0x52089c9af0029 0x120c00a411595a6 0x4660ba8014822f 0x5208dc7410029) (w 0x122c00a411d890e 0x2e605c80148243 0x52091c5c30029 0x19fc00a40d581aa))) (q (q (w 0x4a61578014824f 0x5201ac0350029 0x1f3400a412b8e2a 0x4c65268014825f) (w 0x52099c2cb0029 0x30b400a41358d0a 0x4f63bd80148277 0x5203cc0790029)) (q (w 0x261400a414398c2 0x13e0278014828f 0x520a4c53b0029 0x123c00a409d813a) (w 0x53e2488014829b 0x520a8c3750029 0x251c00a40bd817a 0x57e679801482bb)))) (q (q (q (w 0x520b0c1710029 0x2db400a416383d2 0x26004801482cf 0x52006c00d0029) (w 0x47c00a416f86ae 0x2bc26a8110802b 0x1ac004405780ae 0xb340cc8128815f)) (q (w 0x203429088088223 0x234c3d3411f9026 0x5840a64171864e 0x1ac06d40438086) (w 0x2d433b400f801e 0x2f401482ab1162 0x28c206dc15107da 0xbfc42641618992))) (q (q (w 0x11e40df81df0812 0x11453884130072 0x36c155815107da 0x2da423c82fe82eb) (w 0x50c20981c9191a 0xaac022814114e2 0x36c0a883ed02ea 0x214463f842881b7)) (q (w 0x27d4065801482eb 0x245200ac15108f2 0x10443fe810f037e 0x130c07484bd002a) (w 0x114538803907d2 0x1b5c375802902a2 0x36c155872117e6 0x4fc4c88492802b)))))) (q (q (q (w 0xfb400a8141090a 0x2a1c02640158052 0x32c2258c19049a 0xfdc53880a081d3) (w 0x53404e80ff02ea 0x36c0a8804501d2 0xe204ec2ab002a 0x65201cc15114e2)) (q (w 0x2740a7807905ee 0x2fcc35280db01d2 0xdc203cc2ab0072 0xac01680fb17aa) (w 0x6fc1d1409d807a 0x2f9436c8a710196 0x3a626484e481b7 0x21bc44888510f72))) (q (w 0x3e4016809d01b6 0x1bac371803900f2 0x5440228bf317ca 0x561f682ab002a) (w 0x52201cc0c70299 0x2dc09f80798196 0x5403ec14100fa 0x2b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121515066619011186),(1,1117019163707261062),(4,824253301218672775),(6,131955824672880),(7,98967321993262),(8,1728719),(9,69520835506133846121111594),(10,136354878373934),(11,579422134675060176569446064174),(12,12148170866),(13,1548469),(14,16174653495),(17,9187496482084272357490),(18,1121523315506872434),(19,98415552807026),(20,1794203),(21,1269899),(22,1286299),(24,6937123888571066491783165218971735),(25,106397279163753526771253280),(26,16711606451),(27,9187451426292628529286),(28,94018512928814),(29,55501394686194538435812637581943103502),(30,1269907),(31,12617924778),(32,12617859226),(33,1121496924006006830),(34,14362787926),(36,103366039781530),(38,12617924762),(39,986391684769210502),(40,1121526064285843656),(42,1499169),(43,120410349068445),(44,11946770586),(45,911224825362320089969479507985),(46,12282388594),(47,11476754478),(48,121510397894811),(50,12013690994),(53,1548461),(54,1121528812796493938),(55,9187451388354644795424),(57,1117024664419754118),(58,9187537021078056058994),(60,10403127329),(61,10402971738),(62,376865),(64,9597706286),(65,1058446528081911922),(66,9597673518),(68,3758489632),(69,7600707155339020124207),(70,9187564036628237844594),(71,16711909557),(72,103911432511520),(73,2332742054721878693805620354924578),(74,136903761952921),(75,100065961099318),(76,69521167385394293544247343),(80,16107331696),(81,6107562013),(82,1053940179675463727),(83,846820508149536190439751344152),(84,14698381482),(85,16712040629),(86,14698234013),(87,851280946296848519),(88,1540243),(89,134155586691186),(91,1245217),(92,16174719090),(93,106394327382977051152007200),(94,100064887201838),(95,101167352037490),(96,136903292002418),(97,170427993604121),(98,657604719695413281),(100,126456119214201),(105,995415378846400626),(106,12281856078),(113,1099006961804787759),(115,9150094023398225469472),(116,12765628834200219263002),(117,1116992773346951200),(118,56826339641450343987003438),(119,986405975736017011),(121,8633769861112296161327),(122,70730646931578211273465906),(123,1121525514597146738),(125,136349844815992),(126,10402971676),(127,9150566931046450462752),(128,166042362306595),(129,8080637785666051260531),(130,131951798304880),(131,8633769856713981050927),(132,846776797584769139),(133,15772041355),(134,594273485251992125911155195951),(136,136901479964718),(137,14765744338),(138,14765744330),(139,1053942928454606895),(140,12282298507),(141,1392797),(142,1053945678844493871),(143,7342801794834034015669378200551466),(144,1053962723153567791),(145,1058445978326098035),(146,7018293144695921571928420030791706),(147,15235260584),(148,136901547188390),(149,819748601005752435),(150,193520221224992),(151,1458333),(152,14698381490),(153,1053962721610063919),(154,134155654103208),(157,16175038637),(158,1017933376915955826),(161,1310877),(162,9187537015030875889778),(163,14698299562),(164,10402971681),(165,106394327545145124940087408),(166,94018043166766),(168,1761326),(172,12415533088),(174,13892845707),(175,100617327558790),(176,517963990765379610),(177,136901479989383),(178,792356587398950580700332810272),(179,100616723816602),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,103366442541170),(184,72543592885121180576186400),(185,132505379938449),(186,9150512902144573161504),(188,1121528264047124661),(189,116562259992721),(192,1121495274805854322),(208,828762946549137454),(209,1040432681274458250),(211,1121515066552057970),(224,9187559539073642471538),(226,136903694557298),(230,66528171745367),(240,69521130518900802700566599),(241,9187496483181502464114),(246,1053936882281431087),(251,3357663223379833077775),(252,74962256289203565623631904),(256,963870386621128843),(258,579418808837617502599097942063),(260,1666451723256750181),(266,1121525514999611506),(267,871582331249684748320582844448),(268,5839142982),(283,1585329197147611168),(291,75264487744118220450873458),(302,14698537099),(303,704545),(313,819754100241612915),(329,136903963377778),(330,9187523502580377649304),(341,1695790),(349,562208948899739891632966947605378868297783),(350,1035945572240769113),(356,511804786755282129721090455014657052999714),(360,75264266311108648865300594),(363,10201727009),(368,63228026224727),(369,8855256841302447611936),(384,8855473083354196598816),(391,9150666024535729242160),(402,30226503153601754792476697),(405,9150666024530091565088),(408,74962256181103973447884832),(413,106394327527096638616862799),(418,12013691018),(426,50583642456090),(431,15704342561),(437,297135835857889432578000748568),(438,1121528264315601077),(444,1360130521329647633),(445,9187577548526832779416),(448,9187541518080613662834),(455,1121525510368862322),(461,11843796068308227907616),(463,12282052694),(469,136904701305001),(470,297139765346391501690844233760),(471,193520221159456),(472,1360178899908419598),(479,126453501706273),(482,8154397743114857177230),(483,10738679823),(484,1761313),(490,9187460451637449138290),(492,12214255649),(494,1080992568866095151),(498,12415631392),(501,8855364976076176875535),(502,1925166),(503,8486484171882576412759),(528,1859630),(532,66526292410400),(533,1116992773615460380),(537,120410684416114),(538,16712114290),(539,1892398),(540,963886882650996851),(549,136351656902713),(552,1121523315506864242),(562,188022394642514),(574,136905037152370),(575,70730241085224981237751855),(582,1080943079164600352),(599,6174736416),(600,414379548256632864),(623,106394622792062421254275089),(626,12765628834750780792858),(627,34760565381070958293868591),(633,424),(636,117659959230603),(643,15705358563),(644,1117025213504659571),(656,109412029908202684592807978),(664,1121523315305283751),(681,5906235424),(685,1080992019110232232),(687,136904365719666),(690,32342566095827116572925966),(696,517972787932479526),(715,1099010266178748588),(731,136905036890226),(739,136904768422002),(750,432),(751,9187537010630480781426),(755,986406527370879090),(767,136903694680178),(778,4169432579003828789280),(780,8338910223695174844530),(784,12765664863547799822362),(788,8043708243432174190624),(794,1121525515335155826),(795,3691380761),(824,6174670880),(827,579422134970316159343226077299),(830,2213825487468602114080),(840,1360149213027319846),(841,3547447),(849,80273610948709),(854,3547457),(857,136904365981810),(860,1035908187906162790),(862,136904768684146),(864,1080944184179867760),(868,3383631),(870,3514703),(874,3383639),(876,3514711),(879,1932106368723574816),(880,3416411),(881,3514715),(891,1053922586415644778),(901,3416427),(902,7505070978810781986970028349177906),(904,990858444381028384),(910,26391433527334),(912,420),(916,136903963025522),(918,3449203),(929,11807033199947459985440),(931,131955220938833),(934,255041945181199821217651351566),(935,50032946708506),(940,981870490338172944),(958,684627416971264024),(966,70730241089747271422132338),(981,544997681010171936),(987,968354193495605302),(989,11806425144171730042905),(996,927821796849270862),(1004,4169450593402606714912),(1014,62126433886240),(1016,544997682687893536),(1018,1080943079433035808),(1021,1117024661197946937),(1081,131953677172760),(1102,986372986695770144),(1111,1117019161626460249),(1112,8634062630277010899082),(1113,1117024659184681049),(1115,3449209),(1117,3383599),(1129,62128313196576),(1139,1441214006924009504),(1140,1080983767806247005),(1150,16375980203),(1158,963850593868234838),(1160,3514721),(1161,4169360520860035047456),(1163,3449143),(1167,3481903),(1174,1974499),(1178,62126165450784),(1180,3547439),(1195,819739254083076150),(1199,1098998170074448028),(1204,136351656386614),(1206,981868287690743863),(1219,8486484158686758821927),(1223,8634062628074497925258),(1224,128657558978707),(1241,1396172513092231215),(1260,113259361976353),(1267,1116971878398484496),(1273,136349643120727),(1274,136353804386393),(1276,963883580156223566),(1279,131951059410991),(1293,1441214007192444960),(1297,15839469781),(1302,1053925882802675799),(1304,517964540790104090),(1306,129207314784410),(1323,15235211402),(1334,1585333594590093344),(1336,1974318),(1355,1121528812863414441),(1388,1099010266179010764),(1396,130305953980587),(1406,1540294300586934359),(1436,4026990624),(1464,12013617286),(1468,119311374590104),(1485,12282323082),(1508,8486430115490425069607),(1514,8043483057952845250653),(1520,9150620988537844391975),(1522,428),(1527,175929981108249),(1529,413),(1548,3758546994),(1552,416),(1553,32989040082969),(1564,12683968544),(1566,1116992772810154000),(1569,96723215973965194959642656),(1592,10470162465),(1593,15906685155),(1601,1121530463137374361),(1624,9187577544676797251736),(1625,9187442422394056515736),(1647,1080981568514555993),(1659,1117024663345430617),(1661,1117012562409136157),(1668,1103502318786551962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5406e8a7100e5 0x210407487a8802b 0x1e9a04ec85b10a6 0x53206dc84302c2) (w 0xa400b80bd131e 0x17fa00bc2ab07da 0x2274072847301e2 0x544022813f1322)) (q (w 0x5340a340f18052 0x20445880270866 0xa400a801701e2 0x27e200bc2ab07da) (w 0x11410c889d03c2 0x15e02b80ac8103 0x32c45884110101 0xaac1f68017000a))) (q (q (w 0xfba00bc02902a2 0xe402c408188f6 0x1b6405e8b71014e 0x5c155808117ca) (w 0x1ae201cc151008a 0x29c412340318062 0x141c0a880150072 0x29a01cc01707da)) (q (w 0x32c01180a78102 0x2f9401c86d9000e 0x5415583ed0a0e 0xe600b8151008a) (w 0x3e403d8bd50c41 0x2b601e802b005a 0x422053c0cb014d 0x23a404782411872)))) (q (q (q (w 0x1d1c33884c30eb2 0x2b436c80a6811f 0xe41558be50dc6 0x2f60a88045002e) (w 0x8a078c0cb0f15 0x541f68507017a 0xe401e801702a2 0x17c5cd401780fa)) (q (w 0xe401a81468073 0x164057815e8073 0x5e400780430082 0x5c088811914e2) (w 0x35c0d0400f802a 0x1f6056890c80bf 0xbdc11680ed010a 0x2f9459c80890dc6))) (q (q (w 0xac401e802b02a2 0x214210813c810b 0xac01e805f0086 0x5c01c8151001e) (w 0x3e00b8055002a 0x156a00ac11f1029 0xbdc0264017838e 0x3e21b800e8073)) (q (w 0x10e279891f0449 0xea02fc0930ae1 0x1a9429b88bb0d92 0xee11a88e70c2a) (w 0x11cc15885310251 0x2161fb82370076 0xac449c83b10251 0x8d4042803b0dea))))) (q (q (q (q (w 0x6e00d836c8077 0x3c12e815f0149 0xfc0588168810b 0x57c00787ed05ee) (w 0x2be0b4812a8127 0x22a05ec0df01b2 0x3ca045c13f0042 0x35e007813f00e2)) (q (w 0x1f2405183f70209 0x35c015807b01fa 0x292076c0d901be 0x446007810f96e2) (w 0x2c13980910099 0x168400d800f0222 0x9cc01c8c22823f 0xe60508795102e))) (q (q (w 0x6c01c80df023d 0x11407681370b42 0x37c07941378b42 0x3c01481330cee) (w 0xeac08c839e8267 0x4dc0ab80ec829b 0x4de2d0814d008a 0x2f20a6c1550285)) (q (w 0x1eec3be40bd8246 0xf40158097020a 0x33c2ee86ad01be 0x3c02283dd017a) (w 0x11cc03740bd826e 0x21741fb806f91a6 0x3c05e80e11082 0x6c08f8038817b)))) (q (q (q (w 0x47e02280cf0b42 0x1400382730149 0x6c007811f026f 0x28c07e411f8b42) (w 0x3f606f80a380f6 0x2f43a38045023e 0x1d9c034803a823f 0x3843a3884110ba)) (q (w 0xee05e800f023e 0x72c07e80d90255 0x1d1c4ff80450026 0x2104037885c80d3) (w 0x1d1c01d806901c2 0x3ca01dc00f017a 0x1a600780d70402 0x3c034800b021d))) (q (q (w 0x1de2037c00f026e 0x25b44fc8a2d01d2 0x52c49a81710f76 0xa409280ad0196) (w 0x3c0a6806f01f2 0x2f9448886e308be 0x1fd2037c5dd0d5a 0x2f6139804d05ee)) (q (w 0x2f400583450149 0xeb406d40bd801e 0x4240e5804307d6 0xa401687f505ee) (w 0x27fc3a380bd01f2 0x177449c810100de 0xd405240fd801e 0x239c0a5411f801e)))))) (q (q (q (q (q (w 0x2b40d180d10562 0x534099811f007a 0x4642d0845f001e 0x168408f40d18756) (w 0x68a08fc3ab0232 0x27fc08f803d02b2 0x3f41d5811901a2 0x177437189110d5a)) (q (w 0x14742d0801b17ca 0x34601d8603001e 0x3f635586df1791 0x72c190867d0986) (w 0x2d40a382f70226 0x3c11a8b710162 0x48c06880af0142 0x286c07e867c816b))) (q (q (w 0xe6c18f40fd846a 0x1e5440b8cdf056e 0xbdc08984c301fa 0x9cc199804d0872) (w 0x72c57480ab00a2 0x1c065812b0206 0x117c0078a35016a 0x2ba028c0d10076)) (q (w 0x29e5f286d9014e 0x286c055c2f70161 0x177435680a70142 0xec007812300a2) (w 0x6c037405181a2 0x7dc3bc406f8076 0x10c5e489870102 0x8d42ee89390d22)))) (q (q (q (w 0x72c65981088087 0x24d417b82b10086 0x2b4065814b1436 0x177437189110d5a) (w 0x14407c802917ca 0x117c007814d00de 0x56a01dc0d10076 0x2dc4057812f018e)) (q (w 0x4a021c00f0116 0x10c003812b0396 0x2f2021c00f0246 0x27fc06880430036) (w 0x23a021c00f0076 0xa401680130396 0x3c01d89ff0086 0x24c360403b81a2))) (q (q (w 0x14601a810a8087 0x37404980a10085 0x34401d83dd00a2 0x80409f403b801e) (w 0x5f40f6404380e2 0x146052812b04e6 0x3c06787ed0071 0x1a43fa40398036)) (q (w 0x9cc02682f70072 0xec00785a30036 0x5a40b580488073 0x3c2d1810e80df) (w 0xe601c803b0016 0x168c052801b04e5 0x3c01c8005000e 0x18dc1b540398076))))) (q (q (q (q (w 0x100451884af082e 0x2f541aa874f046a 0x1ec08280a30d46 0xb401580f9012e) (w 0xf12045c029007a 0x5ec3188205003e 0x47408485fd0416 0x24d417b82b11962)) (q (w 0x3c065814b0fda 0x37c043802d0056 0x168c00d82730052 0xa7405d401f807a) (w 0x17a438e84c301ea 0x82c47e81cb0c62 0x123417b811d0212 0x244400f89ff0fea))) (q (q (w 0x6c2d3827317ca 0x37c022803d0b46 0xa400786030116 0x21aa00fc03b0072) (w 0x52a01cc8e91462 0xd4097804d0122 0x2145f28911019a 0x38406e800f0b46)) (q (w 0x243201dc03b003e 0x1ec5ea80e11462 0xac014802d007a 0x7c06e803b01f2) (w 0x10c06380ae803f 0xf240a18c71016e 0xee0a0813f0042 0x1b8c056404d803e)))) (q (q (q (w 0xa405b8be50196 0x154026408584be 0xcc200fc01f010a 0x1360fc851d01ce) (w 0x3b416481571165 0x22409189ff045e 0x1fec44a86c114da 0x7e4198851d009a)) (q (w 0x2fcc39e8be51222 0x7c2ee89390202 0x10c3a34087801e 0x13467b86c10aa6) (w 0x21e00f800f010e 0x214440488b70575 0x1d0c48986a50d4e 0x7c11a89f30896))) (q (q (w 0x22e00780c70142 0x21c04580d90089 0x37c67b82c8810f 0x14745368323045e) (w 0x1cf43ef87fb112a 0x7e419889110d5a 0x2f942ee8bf3009a 0x21e00f800f010e)) (q (w 0x33c22585a70601 0x1be058806e8117 0x21c00f808b001d 0x2bc055832a8117) (w 0x137a047c00f04ba 0x1fec61e87ab19f6 0x54c04482170856 0x57402184f913fe))))))) (q (q (q (q (q (q (w 0x1bc5f28911008a 0x22c047832b05ee 0x1be043801f001e 0xbdc435824d0261) (w 0xb84195893505c6 0x32c02289f30896 0x7c007806f01be 0x25c3d5810480df)) (q (w 0x1fc467d408781f6 0x244449a842b075e 0x23a41d7408b97ca 0x22e5f289110116) (w 0x23e11a80cb01d5 0x11425780cf1165 0x21c047803911d2 0x1bc07c8029005a))) (q (q (w 0x24a01cc01f001e 0x3c3f682f7009e 0x2fbc439406f8072 0x177402786ad05ee) (w 0x1bc05088950d82 0x2102037c039003e 0x39c4288843039a 0x3c07080730a3a)) (q (w 0x23e0378039003e 0x38442e8cf715f9 0x23c4358be50db2 0x1be01c801f00de) (w 0x1bc00f85a700e5 0x7e01c80dd0072 0x15400f80850075 0x171414a401f803e)))) (q (q (q (w 0x56c0b9809b0492 0x109c067803700ae 0x40c260813f08d6 0x2bc02980470096) (w 0x1eda01bc01f0256 0x1e4201cc59b0132 0x21c43eb8867064a 0x2f2406187868077)) (q (w 0xadc2908792808f 0xec0c782a312da 0x17743498015008e 0x4aa01dcc210e16) (w 0x48c01d80478396 0x3c01c859b019e 0x1dc201cc037003e 0x8cc3b2876f09ce))) (q (q (w 0x166c02380150026 0x1c2c05781230086 0xdc01c80451842 0x48200ac01f001e) (w 0x5400f800f0b32 0x1e442738792806f 0x1c3404080398f02 0x11e02287210e5a)) (q (w 0x166c023824d0149 0x31c06c80370b32 0x7c00780150016 0x25a44d988ae802b) (w 0x166c2ee8693095e 0x45426180cf0896 0x4ac05780530206 0x2ba01bc01f001e))))) (q (q (q (q (w 0x166c00f40478246 0x72c067803a80af 0xdc023800f0256 0x279a01dc057002a) (w 0x3fc314817507f2 0x10c09f80e502a6 0xdc09580af0096 0x5601d8045002a)) (q (w 0x44401bc599003d 0x142005c0150016 0x1c002800f006e 0x227443040058016) (w 0x33401a89f50192 0x1ac070847f028e 0x3c09080f3009e 0x1400f80dd0b36))) (q (q (w 0x17c42c4007806e 0xfbc0e587cb10b6 0x1c84396820902ce 0xb342398129030a) (w 0xc2cd8119152e 0x3c08b80f301c2 0xdc00380dd0b36 0x7c2ce801f000a)) (q (w 0x162ce801e8007 0x1b8c2cc84e50ded 0x1ec3e48bd517ca 0xf4016802b01f2) (w 0x3a440a40078052 0x2e40487a1101a 0xe200ac0df000d 0x11406d80810196)))) (q (q (q (w 0x1c01b8057002a 0xb407c801f001e 0x384003c0030052 0xf4015807c802b) (w 0x11ec07840358052 0x1b8c096809d1462 0x26a01ccbe51222 0x18a403b802f0492)) (q (w 0x27407f83f109d2 0x14240318be50dc6 0x4ec0b181ed0012 0x1b8c01a80390986) (w 0x1c01b801517ca 0xac07c801f001e 0x140018029005a 0x48407786768007))) (q (q (w 0x27642b283be800b 0x139c4fc400784be 0x10c01880c7057a 0x97c1e483d9000e) (w 0x50409f802100ce 0x1402b83ef00aa 0xdc1af8be50db2 0xf240a0800f027e)) (q (w 0xc042800304be 0xb5c06380c4800b 0x57409f802100fe 0x1e405b40078282) (w 0xe0018005000e 0x1fea002c16900b1 0xcc40448c3d00b6 0x2f9436689ff02ca)))))) (q (q (q (q (q (w 0x1c7c2ee89390d5a 0x184024400997e6 0x18b400c80c10aea 0x714149812705aa) (w 0x5610a84350bfe 0xdec00cc13503c5 0x114200fc43505a2 0x168403a40218006)) (q (w 0x2e6c0a3402f8006 0x4f2018c00300ba 0x177c0a3403594ae 0x46c26d80290982) (w 0x15ec5bc8a2308fa 0x85400a857918e6 0x56001802f0c6a 0x2dc017c1f9001d))) (q (q (w 0x41a00ac0150b42 0x26c09c807100ee 0x171c0e181bd013e 0xf343ec85510e8e) (w 0x2b6417b818107a6 0x34c2c0862f0e52 0x10d400d80210702 0xc00682350792)) (q (w 0x3c1ee8015001e 0x24d419d4021802a 0x130c355810d1222 0x2de417b8ad9063e) (w 0x5dc0e2859708e6 0x6c00f82b105aa 0x2dc001800f086a 0x22200ac0150042)))) (q (q (q (w 0x112c00782350792 0x86001800d002a 0x21aa01bc0291139 0x21e43ef8037064a) (w 0x24d442688170f2a 0x8402280b713ea 0x5600780150896 0xca010c00300d9)) (q (w 0x1b6c36a86ad0dd6 0x10440e2847308ca 0x7c35982b105aa 0x2dc05c892d008a) (w 0x5400180210b32 0x2a42f3878c803f 0x93460c40218052 0xbdc007801d023a))) (q (q (w 0xce1e4801d9672 0x1e0440d84890e21 0xbdc01080d30066 0xc2cc83c91672) (w 0x8600f844b002a 0x206a019c5990029 0xcc05b801d0852 0x7c2258021008a)) (q (w 0xf9405f4015802a 0x141c0018119033e 0xbdc08a86270166 0x4c402a808300a6) (w 0x1740148031028e 0xd200ec003002a 0x5402e810b01c2 0x5200fc01d0006))))) (q (q (q (q (w 0x1bac0a5402181c2 0x49a019c93517e6 0xac405f816f033e 0x8409e85070066) (w 0x174007812f003e 0x2dc00e8003002a 0x4c40298d08803b 0x4f40148031028e)) (q (w 0x166c01085070166 0xc00a805d0b32 0x762d18015803a 0x1aca00fc5a70029) (w 0x7428380030022 0x3a00ec015003e 0x7c00e844b0602 0xc00a83d701aa))) (q (q (w 0x5605b80150b3a 0x69c093858f0b6d 0x540018001038a 0xc10a81450003) (w 0xdfc00b401d802a 0xc0008214802f 0x54001838e8003 0x320c2698018803f)) (q (w 0x6c0128435012a 0x1af200cc0150006 0x1acc04684990aaa 0xf52010c0150006) (w 0x1acc03280230022 0x4600a80030abe 0x306415282b917c1 0x52012c721122e)))) (q (q (q (w 0x25435e4031819e 0x8c2db852d079e 0x6041ea872900d6 0x6c64180e30b4e) (w 0x540078019086a 0x32c08340198006 0x10c360401b84ba 0xce06380cb020a)) (q (w 0x2200cc5a10031 0x54007804d0066 0x642d080310b4e 0x3c014801a8013) (w 0x2200cc0150006 0x1e400340098b36 0x32c0a48068800f 0x31c1e4814318e2))) (q (q (w 0x168400a80090282 0x6e0ab809e8013 0x5c00d89ff0961 0x49c16981c10b8e) (w 0xf444af84c305ee 0x25424b80f70796 0x74000821508e6 0x2400a800f003e)) (q (w 0x42000c003086a 0x428383dd0032 0x1d32000c009001e 0x1f244ab806707ee) (w 0x3c021813f0d72 0x5406380cb02ae 0x5b430c4011808a 0xc0158029004e)))))))) (q (q (q (q (w 0x540a98142802f 0x4004802e8037 0x35a00fc5a3003b 0x55c06580c7010e) (w 0xc3a014c015001e 0x12340458c3d080a 0xa44ff801d0032 0x3c000801b003e)) (q (w 0xc00680328003 0x524008400d802a 0x3c065800d046a 0x400383c90012) (w 0xb41e3400d802a 0x31c44ec87470e9a 0x1c00683bf13fe 0x40a0825f07b2))) (q (q (w 0x60048015001e 0x5c02180270009 0x31c06580030062 0x840114005802a) (w 0x166400040078006 0x10d40718006801b 0x4001800f00da 0xe004800d0a0e)) (q (w 0xde418a84290eed 0x310c279891f0026 0x1e00785dd0d5a 0x3e412680250015) (w 0x72c0548041007e 0x1ab462182f7000e 0x5d461085dd0dc2 0x1400d8031008a)))) (q (w 0x24001800d001e 0x50a000c0010b3a 0x140008c710282 0x15019a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h75 h79 h95 h96 h97 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1094 18),(R u48 Z2028 48),Z3015⟩,⟨⟨(R u79 Z340 79),Z4149,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1299 18),(R u48 Z2235 48),Z3539⟩,⟨Z638,Z1508,Z2512,Z3789⟩,⟨(R u82 Z914 82),Z1850,Z2753,Z3923⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4054,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1141,Z2083,(R Z3123 u128 128)⟩,⟨Z406,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2276,Z3602⟩,⟨Z669,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2598,Z3828⟩,⟨Z960,Z1892,(R u127 (R u119 Z2843 119) 127),Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4103,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1202 32),(R u34 Z2119 34),Z3325⟩,⟨Z497,(R u32 Z1411 32),(R (R Z2328 u111 111) u125 125),Z3649⟩,⟨Z777,Z1751,Z2656,Z3861⟩,⟨(R u82 Z1009 82),(R u34 Z1923 34),(R u119 Z2886 119),Z3984⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4122,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1262,Z2172,Z3432⟩,⟨(R u79 (R u75 Z557 75) 79),(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2700,Z3901⟩,⟨Z1051,(R Z1983 u55 55),(R (R Z2959 u123 123) u125 125),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1108 82),Z2041,Z3091⟩,⟨⟨(R u79 Z346 79),Z4155,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u18 Z1306 18),(R u48 Z2242 48),Z3553⟩,⟨(R u79 Z647 79),(R u126 Z1533 126),(R Z2538 u97 97),Z3801⟩,⟨Z924,Z1860,(R Z2779 u62 62),Z3929⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4059,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1155 u31 31) u55 55),Z2093,(R u126 Z3223 126)⟩,⟨(R u1 Z426 1),(R u75 Z1370 75),Z2294,Z3617⟩,⟨Z695,(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨Z970,(R Z1899 u97 97),(R u127 (R u119 Z2850 119) 127),Z3950⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4108,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1227,(R u34 Z2131 34),Z3335⟩,⟨(R u75 Z541 75),Z1424,(R u48 Z2333 48),Z3680⟩,⟨(R u48 (R u32 Z793 32) 48),Z1764,Z2671,Z3880⟩,⟨Z1021,(R u98 Z1938 98),(R Z2911 u128 128),Z3994⟩⟩,⟨⟨⟨Z310,Z4128,Z310,Z310⟩,Z1274,(R (R Z2196 u11 11) u59 59),Z3456⟩,⟨Z585,Z1479,(R u48 Z2446 48),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),Z3908⟩,⟨Z1070,(R u119 Z1994 119),Z2965,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4043,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1115 82),Z2064,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z378,Z4160,Z378,Z378⟩,(R u82 Z1323 82),Z2257,Z3577⟩,⟨Z654,(R u126 Z1546 126),(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨Z936,Z1872,(R u126 Z2793 126),Z3934⟩⟩,⟨⟨⟨Z184,Z4063,Z184,Z184⟩,(R u32 Z1187 32),Z2106,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R u75 (R u65 Z443 65) 75),Z1394,(R Z2302 u61 61),Z3632⟩,⟨Z720,(R u98 Z1735 98),(R u119 Z2627 119),Z3840⟩,⟨(R u18 Z981 18),Z1905,Z2871,Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4112,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,(R u98 Z2148 98),Z3357⟩,⟨(R u75 Z546 75),Z1436,(R u126 Z2361 126),Z3697⟩,⟨(R u48 (R u32 Z797 32) 48),Z1770,Z2682,Z3884⟩,⟨Z1032,(R u98 Z1949 98),Z2932,Z3998⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4141,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1283,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨(R u75 Z597 75),(R (R Z1497 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3762⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),(R u119 Z2729 119),Z3913⟩,⟨Z1076,Z2011,(R Z2991 u62 62),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1126,Z2074,(R (R Z3119 u123 123) u128 128)⟩,⟨Z401,(R u82 Z1334 82),Z2269,Z3589⟩,⟨(R u79 Z659 79),(R u32 Z1620 32),(R u98 (R u82 Z2586 82) 98),Z3816⟩,⟨Z948,Z1881,(R u127 (R u119 Z2834 119) 127),Z3938⟩⟩,⟨⟨⟨Z194,Z4091,Z194,Z194⟩,(R u32 Z1196 32),(R Z2114 u97 97),Z3317⟩,⟨(R u65 Z450 65),(R u32 Z1401 32),Z2320,Z3639⟩,⟨(R u79 Z752 79),(R u98 Z1740 98),Z2652,Z3849⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨Z275,Z4118,Z275,Z275⟩,Z1248,(R u98 Z2157 98),Z3392⟩,⟨(R u79 (R u75 Z551 75) 79),Z1447,(R u126 Z2375 126),Z3722⟩,⟨Z814,(R Z1795 u97 97),Z2693,Z3896⟩,⟨Z1043,Z1959,(R (R Z2938 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨Z332,Z4145,Z332,Z332⟩,Z1288,(R u48 Z2229 48),Z3517⟩,⟨Z618,(R u32 Z1501 32),(R (R u48 Z2461 48) u64 64),Z3773⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R u119 Z2738 119),Z3918⟩,⟨(R u18 Z1083 18),(R u48 Z2020 48),(R u126 Z2997 126),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4032,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1095 18),(R u48 Z2029 48),Z3071⟩,⟨⟨(R u79 Z341 79),Z4150,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1302 18),(R u48 Z2236 48),Z3540⟩,⟨(R Z640 u15 15),(R u32 Z1512 32),Z2513,Z3794⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2756,Z3924⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4055,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R (R Z1151 u31 31) u55 55),Z2086,(R u126 Z3220 126)⟩,⟨(R u1 Z414 1),(R (R (R Z1366 u11 11) u31 31) u59 59),Z2281,Z3613⟩,⟨Z671,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2610,Z3829⟩,⟨Z963,Z1893,(R u127 (R u119 Z2846 119) 127),Z3945⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4104,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,(R u34 Z2122 34),Z3327⟩,⟨Z498,(R u32 Z1412 32),Z2329,Z3651⟩,⟨(R u32 Z789 32),Z1752,Z2664,Z3866⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R u119 Z2889 119),Z3985⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4125,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1265,(R Z2191 u59 59),Z3434⟩,⟨(R u75 Z558 75),(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3739⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2710,Z3902⟩,⟨Z1057,(R Z1984 u55 55),(R (R Z2960 u123 123) u125 125),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),Z2044,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z349,Z4156,Z349,Z349⟩,(R u18 Z1308 18),Z2247,Z3572⟩,⟨(R u79 Z648 79),(R u126 Z1535 126),(R Z2539 u97 97),Z3803⟩,⟨Z926,Z1866,(R u126 Z2781 126),Z3930⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4060,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1176 u95 95),Z2096,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R Z429 u11 11),(R u75 Z1375 75),(R Z2297 u61 61),Z3618⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u18 Z971 18),(R Z1901 u97 97),(R u127 (R u119 Z2852 119) 127),Z3951⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4109,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1230 u96 96),(R u34 Z2132 34),Z3337⟩,⟨(R u79 (R u75 Z543 75) 79),Z1428,(R u48 Z2342 48),Z3684⟩,⟨(R u32 Z794 32),Z1765,Z2673,Z3881⟩,⟨Z1023,(R u98 Z1942 98),Z2912,Z3995⟩⟩,⟨⟨⟨Z316,Z4129,Z316,Z316⟩,Z1277,(R u75 Z2200 75),Z3488⟩,⟨(R Z586 u11 11),Z1481,(R u48 Z2448 48),Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1814 34),(R (R Z2724 u55 55) u61 61),Z3910⟩,⟨Z1071,(R u119 Z1996 119),Z2968,Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u82 Z1119 82),Z2065,Z3111⟩,⟨⟨Z379,Z4162,Z379,Z379⟩,(R u82 Z1325 82),Z2258,Z3579⟩,⟨(R u79 Z656 79),(R Z1547 u96 96),(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨Z937,Z1874,(R u126 Z2794 126),Z3935⟩⟩,⟨⟨⟨Z185,Z4079,Z185,Z185⟩,(R u32 Z1190 32),Z2109,(R u126 (R Z3228 u125 125) 126)⟩,⟨(R u75 (R u65 Z446 65) 75),(R u32 Z1395 32),Z2307,Z3633⟩,⟨Z721,(R u98 Z1736 98),(R u119 Z2633 119),Z3841⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),Z2872,Z3956⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4114,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,(R u98 Z2151 98),Z3382⟩,⟨(R u75 Z547 75),Z1440,(R u126 Z2363 126),Z3706⟩,⟨(R u79 Z804 79),Z1777,Z2683,Z3885⟩,⟨Z1037,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨Z329,Z4142,Z329,Z329⟩,Z1285,Z2223,Z3495⟩,⟨(R u75 Z598 75),(R Z1498 u125 125),(R (R u48 Z2458 48) u64 64),Z3763⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),(R u119 Z2730 119),Z3914⟩,⟨(R u18 Z1077 18),(R u48 Z2013 48),(R u126 Z2992 126),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2076,(R (R Z3120 u123 123) u128 128)⟩,⟨Z402,Z1341,(R Z2270 u112 112),Z3591⟩,⟨(R u79 Z660 79),(R u32 Z1623 32),(R u98 (R u82 Z2587 82) 98),Z3817⟩,⟨Z949,Z1882,(R u127 (R u119 Z2837 119) 127),Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4095,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1197 32),(R Z2115 u97 97),Z3318⟩,⟨(R u65 Z452 65),Z1404,(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨(R u79 (R u75 Z755 75) 79),(R u98 Z1742 98),Z2653,Z3854⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64),Z3981⟩⟩,⟨⟨⟨Z276,Z4119,Z276,Z276⟩,Z1251,(R u98 Z2160 98),Z3397⟩,⟨(R u75 Z554 75),Z1452,(R Z2377 u112 112),Z3724⟩,⟨(R (R Z829 u96 96) u112 112),(R Z1796 u97 97),Z2696,Z3898⟩,⟨Z1044,Z1962,Z2947,Z4007⟩⟩,⟨⟨⟨Z333,Z4146,Z333,Z333⟩,(R u18 Z1290 18),(R u48 Z2230 48),Z3524⟩,⟨Z624,(R u32 Z1502 32),Z2488,Z3774⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R u119 Z2739 119),Z3920⟩,⟨(R u18 Z1087 18),Z2021,(R u126 Z2998 126),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R u48 Z2031 48),Z3086⟩,⟨⟨(R u79 Z343 79),Z4153,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1303 18),(R u48 Z2240 48),Z3542⟩,⟨(R u79 Z645 79),(R u32 Z1514 32),Z2525,Z3799⟩,⟨Z917,Z1854,Z2757,Z3926⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4057,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R (R Z1153 u31 31) u55 55),Z2088,(R u126 Z3221 126)⟩,⟨(R u1 Z423 1),(R (R (R Z1367 u11 11) u31 31) u59 59),Z2283,Z3614⟩,⟨Z691,(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z964,Z1894,(R u127 (R u119 Z2847 119) 127),Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1215,(R u34 Z2125 34),Z3328⟩,⟨(R Z509 u66 66),(R u32 Z1413 32),(R u48 Z2330 48),Z3661⟩,⟨(R u48 Z790 48),Z1754,Z2665,Z3868⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u119 Z2892 119),Z3986⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4126,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1268,(R (R Z2193 u11 11) u59 59),Z3446⟩,⟨(R u75 Z562 75),(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3741⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2719,Z3906⟩,⟨Z1063,(R u119 Z1987 119),(R (R Z2961 u123 123) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),Z2053,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,(R u82 Z1316 82),Z2252,Z3574⟩,⟨Z650,(R u126 Z1536 126),(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨Z934,Z1867,(R u126 Z2787 126),Z3932⟩⟩,⟨⟨⟨Z172,Z4061,Z172,Z172⟩,Z1182,Z2102,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u65 Z440 65),(R u75 Z1381 75),(R Z2299 u61 61),Z3619⟩,⟨Z718,(R u34 Z1720 34),(R u119 Z2621 119),Z3837⟩,⟨(R u18 Z972 18),(R Z1903 u97 97),(R u119 Z2855 119),Z3953⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4110,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,(R u34 Z2134 34),Z3339⟩,⟨(R u79 (R u75 Z544 75) 79),Z1429,(R u48 Z2344 48),Z3686⟩,⟨(R u48 Z795 48),Z1766,Z2678,Z3882⟩,⟨Z1025,(R u98 Z1943 98),Z2920,Z3996⟩⟩,⟨⟨⟨Z319,Z4130,Z319,Z319⟩,Z1280,(R u75 Z2205 75),Z3489⟩,⟨(R Z588 u11 11),(R (R Z1495 u95 95) u125 125),(R u48 Z2450 48),Z3760⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),(R (R Z2726 u55 55) u61 61),Z3911⟩,⟨Z1072,(R u119 Z2000 119),Z2969,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1120 82),Z2067,Z3112⟩,⟨⟨Z383,Z4163,Z383,Z383⟩,(R u82 Z1329 82),Z2259,Z3582⟩,⟨(R u79 Z657 79),(R u32 Z1617 32),(R u98 (R u82 Z2577 82) 98),Z3810⟩,⟨Z938,Z1877,(R u126 Z2799 126),Z3936⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4081,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u32 Z1191 32),(R Z2111 u97 97),(R (R u126 Z3229 126) u128 128)⟩,⟨(R u75 (R u65 Z447 65) 75),(R u32 Z1399 32),Z2309,Z3635⟩,⟨Z722,(R u98 Z1737 98),(R Z2644 u123 123),Z3847⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),Z2875,Z3957⟩⟩,⟨⟨⟨Z244,Z4116,Z244,Z244⟩,Z1245,(R u98 Z2152 98),Z3384⟩,⟨(R u75 Z548 75),(R Z1441 u96 96),(R u126 Z2365 126),Z3716⟩,⟨(R u79 Z805 79),Z1780,Z2690,Z3886⟩,⟨Z1038,Z1955,(R (R Z2934 u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨Z330,Z4143,Z330,Z330⟩,Z1286,(R u48 Z2224 48),Z3496⟩,⟨(R u75 Z600 75),(R (R Z1499 u95 95) u125 125),(R (R u48 Z2459 48) u64 64),Z3764⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),Z2733,Z3915⟩,⟨(R u18 Z1081 18),(R u48 Z2016 48),Z2994,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1130,Z2077,(R Z3121 u123 123)⟩,⟨Z403,Z1343,(R Z2271 u112 112),Z3595⟩,⟨Z663,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2594,Z3823⟩,⟨Z951,Z1886,(R u127 (R u119 Z2840 119) 127),Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4097,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1199 32),(R Z2116 u97 97),Z3319⟩,⟨Z460,(R u32 Z1406 32),(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2654,Z3858⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,Z1254,(R u98 Z2163 98),Z3399⟩,⟨(R u79 (R u75 Z555 75) 79),Z1464,(R u63 (R u48 Z2385 48) 63),Z3726⟩,⟨Z830,Z1799,Z2697,Z3899⟩,⟨Z1046,(R Z1979 u55 55),Z2948,Z4008⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4147,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1293 18),Z2232,Z3536⟩,⟨Z628,(R u32 Z1503 32),Z2499,Z3784⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2745,Z3921⟩,⟨(R u18 Z1088 18),(R u48 Z2025 48),(R u126 Z3003 126),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z2034,Z3087⟩,⟨⟨(R u79 Z344 79),Z4154,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1305 18),(R u48 Z2241 48),Z3543⟩,⟨(R u79 Z646 79),(R Z1525 u62 62),(R Z2537 u97 97),Z3800⟩,⟨Z922,Z1855,(R Z2778 u62 62),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1154 u31 31) u55 55),Z2091,(R u126 Z3222 126)⟩,⟨(R u1 Z424 1),Z1369,Z2285,Z3616⟩,⟨Z694,(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨Z966,Z1898,(R u127 (R u119 Z2849 119) 127),Z3949⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4107,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1224,(R u34 Z2128 34),Z3333⟩,⟨(R u79 (R u75 Z539 75) 79),Z1418,(R u48 Z2331 48),Z3665⟩,⟨(R u48 Z792 48),Z1763,Z2670,Z3875⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z2897,Z3993⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,Z1273,(R (R Z2195 u11 11) u59 59),Z3451⟩,⟨Z565,Z1478,(R u63 Z2399 63),Z3745⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨Z1069,(R u119 Z1990 119),(R (R Z2964 u123 123) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),Z2056,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z377,Z4159,Z377,Z377⟩,(R u82 Z1319 82),Z2253,Z3575⟩,⟨Z652,(R u126 Z1545 126),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨Z935,Z1868,(R u126 Z2788 126),Z3933⟩⟩,⟨⟨⟨Z173,Z4062,Z173,Z173⟩,(R u32 Z1184 32),Z2103,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R u65 Z441 65),(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3620⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),Z2623,Z3839⟩,⟨(R u18 Z974 18),(R Z1904 u97 97),Z2859,Z3954⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4111,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,(R u98 Z2145 98),Z3341⟩,⟨(R u79 (R u75 Z545 75) 79),Z1430,(R Z2354 u62 62),Z3690⟩,⟨(R u48 (R u32 Z796 32) 48),Z1768,Z2681,Z3883⟩,⟨Z1027,(R u98 Z1948 98),Z2922,Z3997⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4131,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1282,(R u75 Z2211 75),Z3491⟩,⟨(R u75 Z594 75),(R (R Z1496 u95 95) u125 125),(R u48 Z2453 48),Z3761⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R u119 Z2727 119),Z3912⟩,⟨Z1075,(R Z2006 u111 111),(R Z2990 u62 62),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),Z2070,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z400,Z4165,Z400,Z400⟩,(R u82 Z1332 82),Z2265,Z3587⟩,⟨(R u79 Z658 79),(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨Z941,Z1880,Z2802,Z3937⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4083,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,(R Z2112 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z449 65),(R u32 Z1400 32),Z2311,Z3637⟩,⟨(R u79 (R u75 Z751 75) 79),(R u98 Z1739 98),Z2647,Z3848⟩,⟨(R u18 Z986 18),(R u34 Z1911 34),Z2878,Z3958⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,Z1247,(R u98 Z2154 98),Z3388⟩,⟨(R u79 (R u75 Z550 75) 79),(R Z1446 u96 96),(R u126 Z2374 126),Z3719⟩,⟨(R u79 Z808 79),(R Z1794 u97 97),Z2691,Z3895⟩,⟨Z1039,Z1958,(R (R Z2935 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4144,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1287,(R u48 Z2228 48),Z3498⟩,⟨Z617,Z1500,(R (R u48 Z2460 48) u64 64),Z3765⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2736,Z3916⟩,⟨(R u18 Z1082 18),(R u48 Z2019 48),Z2995,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,Z2080,(R (R Z3122 u123 123) u128 128)⟩,⟨Z405,(R (R Z1363 u31 31) u59 59),(R Z2275 u112 112),Z3596⟩,⟨Z664,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2597,Z3826⟩,⟨Z952,Z1887,(R u127 (R u119 Z2841 119) 127),Z3943⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1200 32),Z2117,Z3323⟩,⟨Z486,(R u32 Z1407 32),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1746,Z2655,Z3860⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨Z288,Z4121,Z288,Z288⟩,Z1259,Z2170,Z3410⟩,⟨(R u79 (R u75 Z556 75) 79),(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z2699,Z3900⟩,⟨Z1048,(R Z1982 u55 55),Z2958,Z4009⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4148,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1297 18),Z2233,Z3538⟩,⟨Z637,Z1506,Z2511,Z3787⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R Z2751 u125 125),Z3922⟩,⟨(R u18 Z1089 18),(R u48 Z2026 48),(R u126 Z3004 126),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
