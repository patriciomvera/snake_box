import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 155659) (lf 33539064487963) (lf 2007157) (lf 1597541)) (node (lf 10403094675) (lf 129206509478091) (lf 3244331) (lf 16912449650)) (node (lf 1482921) (lf 14832803989) (lf 3391851) (lf 1482921)) (node (lf 1360112928808026126) (lf 106994141370980030466244642) (lf 123155772080156) (lf 1360112928808026126))) (node (node (lf 11208351879) (lf 68723570745373) (lf 70926889492573) (lf 13825261646)) (node (lf 7969822186296669536392) (lf 15906611405) (lf 3326265) (lf 7969822186296669536392)) (node (lf 7046766631) (lf 15101272265) (lf 3252619) (lf 7046766631)) (node (lf 11879702673) (lf 62129454243881) (lf 1335382) (lf 11879702673))) (node (node (lf 13624270987) (lf 1745097) (lf 8657969249) (lf 15369715802)) (node (lf 981886983818403986) (lf 7583948873) (lf 3293515) (lf 981886983818403986)) (node (lf 58827831894059) (lf 53332555816989) (lf 85771570872336) (lf 58827831894059)) (node (lf 3959840787) (lf 129207784521898) (lf 11677491246) (lf 3959840787))) (node (node (lf 3154239495) (lf 7047028807) (lf 3326229) (lf 15705350250)) (node (lf 1843357) (lf 63228026216531) (lf 3440987) (lf 1843357)) (node (lf 8633913990596238000266) (lf 8265136760400524181660) (lf 102264782405656) (lf 8633913990596238000266)) (node (lf 1098979476296319124) (lf 9298240007367613317292) (lf 119859250413626) (lf 1098979476296319124)))) (node (node (node (lf 1335431) (lf 1414163272302936090) (lf 16980549813) (lf 15705071722)) (node (lf 14161436819) (lf 8043708269824413548682) (lf 3440943) (lf 14161436819)) (node (lf 1876149) (lf 1540282755513507910) (lf 3178861) (lf 1876149)) (node (lf 96768768688270) (lf 893029) (lf 131951865233436) (lf 96768768688270))) (node (node (lf 13745036271623) (lf 614467) (lf 14020102025498824769596) (lf 138552290541646)) (node (lf 3959660571) (lf 5302181903) (lf 3506491) (lf 3959660571)) (node (lf 12416524455) (lf 12765570287955625001034) (lf 3375485) (lf 12416524455)) (node (lf 16174686381) (lf 132506789159081) (lf 15033720928) (lf 16174686381))) (node (node (lf 15944059559947) (lf 1876181) (lf 3227907) (lf 14630666330)) (node (lf 10478164998020038606868) (lf 7583948817) (lf 3244369) (lf 10478164998020038606868)) (node (lf 90068884478223274941366282) (lf 123709890978005) (lf 13087408144) (lf 90068884478223274941366282)) (node (lf 102816485367955) (lf 62129722712109) (lf 119858445107246) (lf 102816485367955))) (node (node (lf 113811198713999) (lf 15638143177) (lf 3408159) (lf 1876082)) (node (lf 123155772539024) (lf 102158438020455122562727954) (lf 3318163) (lf 123155772539024)) (node (lf 7315234859) (lf 6376087631) (lf 10201382936) (lf 7315234859)) (node (lf 20804206630) (lf 62129722695729) (lf 12483084346) (lf 20804206630)))) (node (node (node (lf 1597579) (lf 12550815898) (lf 1908953) (lf 1597554)) (node (lf 10182981059645284720658) (lf 630859) (lf 3309875) (lf 10182981059645284720658)) (node (lf 6912548903) (lf 48934106603545) (lf 3375473) (lf 6912548903)) (node (lf 62125695688749) (lf 1941733) (lf 11678277678) (lf 62125695688749))) (node (node (lf 5033287691) (lf 1663171) (lf 139104597410012) (lf 1876054)) (node (lf 6107127827) (lf 113813011087502) (lf 3178821) (lf 6107127827)) (node (lf 11879653513) (lf 121510733373595) (lf 3383707) (lf 11879653513)) (node (lf 132503030800529) (lf 1630362445917470794) (lf 15704809578) (lf 132503030800529))) (node (node (lf 918828892453707914) (lf 56630687948871) (lf 3449251) (lf 15033221216)) (node (lf 990878240020267148) (lf 7583899665) (lf 3342675) (lf 990878240020267148)) (node (lf 129205167038635) (lf 139103053766869) (lf 123154966773776) (lf 129205167038635)) (node (lf 3825639475) (lf 139104396091627) (lf 11677777966) (lf 3825639475))) (node (node (lf 927820697673220230) (lf 58829979623499) (lf 3522847) (lf 16107044966)) (node (lf 811043) (lf 5973385299) (lf 3162467) (lf 811043)) (node (lf 15906218155) (lf 778319) (lf 10469269532) (lf 15906218155)) (node (lf 3825541145) (lf 132506990739632) (lf 138550948364346) (lf 3825541145)))) (node (node (node (lf 1105927) (lf 68723570860085) (lf 134155989614776) (lf 119860592590926)) (node (lf 10134634630) (lf 630797) (lf 3473719) (lf 10134634630)) (node (lf 88859811084653856798556166) (lf 53332287332377) (lf 3424627) (lf 88859811084653856798556166)) (node (lf 97318524526737) (lf 1612345848116297766) (lf 1597603) (lf 97318524526737))) (node (node (lf 80396297311661228071944203) (lf 1646787) (lf 1056863) (lf 933974)) (node (lf 120409073868947) (lf 6510207053) (lf 3293509) (lf 120409073868947)) (node (lf 32438747504683) (lf 120960977551514) (lf 3506559) (lf 32438747504683)) (node (lf 3959857203) (lf 130307900137643) (lf 1335410) (lf 3959857203))) (node (node (lf 5301739535) (lf 113263121064130) (lf 3383707) (lf 138553498501216)) (node (lf 19193905166) (lf 50033618231379) (lf 3473751) (lf 19193905166)) (node (lf 129205167022219) (lf 123709890928797) (lf 9664610320) (lf 129205167022219)) (node (lf 7852204085) (lf 139104396091597) (lf 138550143057966) (lf 7852204085))) (node (node (lf 11879456905) (lf 99739700883462732043010058) (lf 3309861) (lf 15704408170)) (node (lf 1859747) (lf 14832804051) (lf 3457383) (lf 1859747)) (node (lf 25841409253391) (lf 15101305049) (lf 13087506460) (lf 25841409253391)) (node (lf 12416524441) (lf 1666395641519816786) (lf 14630469699) (lf 12416524441))))) (node (node (node (node (lf 9518817198302440800262) (lf 32439015923739) (lf 68727329415221) (lf 1876163)) (node (lf 12013707411) (lf 129207314800843) (lf 3309867) (lf 12013707411)) (node (lf 1876137) (lf 48934106587207) (lf 3441003) (lf 1876137)) (node (lf 97318524510351) (lf 125359560868002) (lf 15369207836) (lf 97318524510351))) (node (node (lf 13355835527) (lf 1515697) (lf 70926889492541) (lf 128656685744206)) (node (lf 1269787) (lf 1695823) (lf 3391803) (lf 1269787)) (node (lf 7046832169) (lf 14564270233) (lf 3449251) (lf 7046832169)) (node (lf 16174686383) (lf 13282160193960214593576) (lf 14630469667) (lf 16174686383))) (node (node (lf 11476885643) (lf 1876169) (lf 1729453183732678752) (lf 14630568026)) (node (lf 981886983818403978) (lf 5302198289) (lf 3457359) (lf 981886983818403978)) (node (lf 58827026554891) (lf 68725718605853) (lf 10939924496) (lf 58827026554891)) (node (lf 7718002739) (lf 1941613) (lf 13087653934) (lf 7718002739))) (node (node (lf 5301723143) (lf 729161) (lf 3424537) (lf 16107044965)) (node (lf 1253521) (lf 50033618214931) (lf 3473755) (lf 1253521)) (node (lf 1417261) (lf 6510338139) (lf 113259898847256) (lf 1417261)) (node (lf 3825623079) (lf 1974385) (lf 123157785346106) (lf 3825623079)))) (node (node (node (lf 1597575) (lf 1414162721943142426) (lf 1135041811574325428) (lf 16107044931)) (node (lf 15944596496403) (lf 8634004080183119200394) (lf 3457327) (lf 15944596496403)) (node (lf 1026919682631073954) (lf 1540282755446358086) (lf 3244397) (lf 1026919682631073954)) (node (lf 96768768655502) (lf 958565) (lf 10469916700) (lf 96768768655502))) (node (node (lf 900812294115631238) (lf 680003) (lf 14020102025498287898684) (lf 14630469718)) (node (lf 6107144219) (lf 12322848423038629232654) (lf 3522875) (lf 6107144219)) (node (lf 11342766217) (lf 12765570287955625000986) (lf 3391869) (lf 11342766217)) (node (lf 132503030833297) (lf 1080992018976014504) (lf 835619) (lf 132503030833297))) (node (node (lf 24740957921293) (lf 1026937276964864194) (lf 3293443) (lf 138553095848026)) (node (lf 10478164998020038606860) (lf 7584096333) (lf 3293521) (lf 10478164998020038606860)) (node (lf 102816082665643) (lf 123709890977997) (lf 113259361976336) (lf 102816082665643)) (node (lf 102266662445218) (lf 68726792478797) (lf 123156980039726) (lf 102266662445218))) (node (node (lf 113811198697611) (lf 1044953874296258696) (lf 3440927) (lf 16912449637)) (node (lf 319523) (lf 120410819158163) (lf 3375457) (lf 319523)) (node (lf 7315267629) (lf 778331) (lf 128653061865496) (lf 7315267629)) (node (lf 20804157478) (lf 13577380161132188991536) (lf 128655343566906) (lf 20804157478)))) (node (node (node (lf 1335443) (lf 12550750362) (lf 1908921) (lf 16912449603)) (node (lf 954848893111279762) (lf 7315497035) (lf 3359031) (lf 954848893111279762)) (node (lf 3154436103) (lf 53332287348809) (lf 3482023) (lf 3154436103)) (node (lf 26941189333009) (lf 2007269) (lf 12482723875) (lf 26941189333009))) (node (node (lf 2885902347) (lf 1728707) (lf 16980541676) (lf 835670)) (node (lf 3959644171) (lf 13893189774) (lf 3195205) (lf 3959644171)) (node (lf 15637815465) (lf 120410684874907) (lf 3408255) (lf 15637815465)) (node (lf 16174686353) (lf 1630362445917470762) (lf 16107044899) (lf 16174686353))) (node (node (lf 1171471) (lf 47834057990151) (lf 3482023) (lf 128657893703776)) (node (lf 19193348110) (lf 7584096273) (lf 3359063) (lf 19193348110)) (node (lf 102816082649227) (lf 139103053766861) (lf 9664512016) (lf 102816082649227)) (node (lf 7852171315) (lf 132507057873069) (lf 128654538260526) (lf 7852171315))) (node (node (lf 1140957193) (lf 58829979639883) (lf 3178789) (lf 933990)) (node (lf 1368227) (lf 6241820755) (lf 3342691) (lf 1368227)) (node (lf 15906250925) (lf 1843297) (lf 10940022812) (lf 15906250925)) (node (lf 1405154423310975000) (lf 16175169712) (lf 13826023502) (lf 1405154423310975000)))) (node (node (node (lf 2617368583) (lf 33539064438813) (lf 2072701) (lf 123159127523406)) (node (lf 1253401) (lf 14832738507) (lf 3506487) (lf 1253401)) (node (lf 95668787273890) (lf 53332287234073) (lf 3277173) (lf 95668787273890)) (node (lf 132503030849709) (lf 1612345848116068390) (lf 13825064995) (lf 132503030849709))) (node (node (lf 13624254603) (lf 1679555) (lf 25636634718) (lf 16912449622)) (node (lf 120409073868939) (lf 7583948877) (lf 3342661) (lf 120409073868939)) (node (lf 58827026571307) (lf 120410617757850) (lf 3539327) (lf 58827026571307)) (node (lf 7717953587) (lf 129758144512202) (lf 16912449571) (lf 7717953587))) (node (node (lf 43433863553039) (lf 109964519030918) (lf 3424519) (lf 835685)) (node (lf 157236471218190) (lf 63227757764691) (lf 3490135) (lf 157236471218190)) (node (lf 6862972516324592599178) (lf 139103322218701) (lf 138548129792016) (lf 6862972516324592599178)) (node (lf 12416622771) (lf 139104396091565) (lf 13087752250) (lf 12416622771))) (node (node (lf 792713258540826760) (lf 99740291179273090748661770) (lf 3326245) (lf 138554169589866)) (node (lf 10773348927599370633250) (lf 14832836821) (lf 3211625) (lf 10773348927599370633250)) (node (lf 1360113478899417126) (lf 15101296856) (lf 113260167282716) (lf 1360113478899417126)) (node (lf 1515689) (lf 1666395641519816754) (lf 14631329882) (lf 1515689))))) (node (node (node (node (lf 1138823) (lf 1414163272303001642) (lf 13724936101521842143284) (lf 1597542)) (node (lf 12013756563) (lf 120410416439435) (lf 3522861) (lf 12013756563)) (node (lf 1482925) (lf 12617996333166656897094) (lf 3457387) (lf 1482925)) (node (lf 792729753094504590) (lf 827491) (lf 10469818396) (lf 792729753094504590))) (node (node (lf 13356032135) (lf 1507504) (lf 14020102025498824900700) (lf 131955220676686)) (node (lf 1946378259) (lf 5302214727) (lf 3440955) (lf 1946378259)) (node (lf 7046897705) (lf 1794139) (lf 3187075) (lf 7046897705)) (node (lf 132503030849681) (lf 16175145161) (lf 14631067738) (lf 132503030849681))) (node (node (lf 13624369291) (lf 1745101) (lf 3162371) (lf 128657491050586)) (node (lf 1286173) (lf 7584096335) (lf 3178833) (lf 1286173)) (node (lf 58827831861259) (lf 68725987057693) (lf 95667175669776) (lf 58827831861259)) (node (lf 7717937171) (lf 68727060930667) (lf 113261375242286) (lf 7717937171))) (node (node (lf 5301985295) (lf 14564270279) (lf 3391773) (lf 16108003440)) (node (lf 1843353) (lf 63227757748243) (lf 3490139) (lf 1843353)) (node (lf 3288703019) (lf 794719) (lf 10201251864) (lf 3288703019)) (node (lf 170428060811302) (lf 70926084186217) (lf 12483076154) (lf 170428060811302)))) (node (node (node (lf 1204363) (lf 102816351084699) (lf 2007257) (lf 16107724912)) (node (lf 29139004497941) (lf 8634058123378647646346) (lf 3506479) (lf 29139004497941)) (node (lf 1368103) (lf 1777753) (lf 3342701) (lf 1368103)) (node (lf 96218677297294) (lf 1876195) (lf 138548935098396) (lf 96218677297294))) (node (node (lf 2885787659) (lf 811075) (lf 14020088509751603462204) (lf 15033172054)) (node (lf 50031738724379) (lf 13893189830) (lf 3350935) (lf 50031738724379)) (node (lf 15637749927) (lf 12765570287955624935450) (lf 3416479) (lf 15637749927)) (node (lf 11879653521) (lf 1925227) (lf 1335398) (lf 11879653521))) (node (node (lf 918820095555379338) (lf 1630279) (lf 3326211) (lf 15033213024)) (node (lf 14832345243) (lf 6510190609) (lf 3162451) (lf 14832345243)) (node (lf 96218878664843) (lf 139103322218715) (lf 9664380944) (lf 96218878664843)) (node (lf 98968060313746) (lf 68726792478765) (lf 11677769774) (lf 98968060313746))) (node (node (lf 113811198697607) (lf 1663051) (lf 3473695) (lf 16913309820)) (node (lf 352291) (lf 116562394103954) (lf 3514795) (lf 352291)) (node (lf 90673421238059478307651596) (lf 6376054863) (lf 131951596797976) (lf 90673421238059478307651596)) (node (lf 1515577) (lf 132507057856689) (lf 131953878499386) (lf 1515577)))) (node (node (node (lf 1597587) (lf 102816283967642) (lf 16443580633) (lf 16913031292)) (node (lf 10201784466) (lf 761933) (lf 3408183) (lf 10201784466)) (node (lf 6912598055) (lf 53332287348761) (lf 3359091) (lf 6912598055)) (node (lf 62125695688721) (lf 56631493189671) (lf 12483584058) (lf 62125695688721))) (node (node (lf 5033385995) (lf 1859779) (lf 16980541660) (lf 15704342614)) (node (lf 6107127819) (lf 13893157006) (lf 3227973) (lf 6107127819)) (node (lf 15637881001) (lf 120960977617098) (lf 3441023) (lf 15637881001)) (node (lf 8855234388183685070992) (lf 1630362445917274154) (lf 16107462768) (lf 8855234388183685070992))) (node (node (lf 1140973575) (lf 56630687883271) (lf 3514795) (lf 131956428636256)) (node (lf 19193905178) (lf 12396716473472877428808) (lf 3408215) (lf 19193905178)) (node (lf 129205167055019) (lf 139103053766813) (lf 128652524994576) (lf 129205167055019)) (node (lf 4094107701) (lf 139104127639757) (lf 131953073193006) (lf 4094107701))) (node (node (lf 9731956877) (lf 50033081278475) (lf 3195173) (lf 16912449638)) (node (lf 1400995) (lf 7852433491) (lf 3359079) (lf 1400995)) (node (lf 1062946280693907596) (lf 6510321753) (lf 95667980976156) (lf 1062946280693907596)) (node (lf 12416622745) (lf 16175136944) (lf 704579) (lf 12416622745)))) (node (node (node (lf 4764852231) (lf 68723570860077) (lf 70926889558109) (lf 13825253454)) (node (lf 48932092846101) (lf 15906480331) (lf 3522871) (lf 48932092846101)) (node (lf 92370185240710) (lf 15101272277) (lf 3309941) (lf 92370185240710)) (node (lf 11879702697) (lf 1612345298024710182) (lf 13825761358) (lf 11879702697))) (node (node (lf 10403045515) (lf 1745091) (lf 8658067569) (lf 123159932829786)) (node (lf 837755303000948874) (lf 5302231057) (lf 3162443) (lf 837755303000948874)) (node (lf 58827831877675) (lf 1810525) (lf 3309953) (lf 58827831877675)) (node (lf 63225878454323) (lf 129758144512170) (lf 16912769148) (lf 63225878454323))) (node (node (lf 3154239499) (lf 1646665) (lf 3457291) (lf 1876070)) (node (lf 1286297) (lf 63228026200147) (lf 3539287) (lf 1286297)) (node (lf 8633913991695816810658) (lf 123709890863261) (lf 85772107743256) (lf 8633913991695816810658)) (node (lf 12148170901) (lf 8855504637150434525356) (lf 113262180548666) (lf 12148170901))) (node (node (lf 3422773267) (lf 99740291233316286277107722) (lf 3309863) (lf 16107061360)) (node (lf 1482915) (lf 16443449557) (lf 3309929) (lf 1482915)) (node (lf 1360113478899417102) (lf 63229100089443) (lf 10469687324) (lf 1360113478899417102)) (node (lf 1515673) (lf 1666395641519685682) (lf 15033172035) (lf 1515673))))) (node (node (node (node (lf 1204359) (lf 1414163272303001626) (lf 16980549845) (lf 15704342595)) (node (lf 14161240211) (lf 129206509461643) (lf 3408175) (lf 14161240211)) (node (lf 1876141) (lf 1540282755513507922) (lf 3539307) (lf 1876141)) (node (lf 96768768688294) (lf 860261) (lf 128653330300956) (lf 96768768688294))) (node (node (lf 7305658333200028598407) (lf 581699) (lf 14020102025498824900668) (lf 13825359950)) (node (lf 1946378251) (lf 5302214671) (lf 3473723) (lf 1946378251)) (node (lf 11879653543) (lf 51133398278171) (lf 3219847) (lf 11879653543)) (node (lf 11879686289) (lf 16175145129) (lf 15033172003) (lf 11879686289))) (node (node (lf 13624500363) (lf 1876173) (lf 3187075) (lf 131956025983066)) (node (lf 10478164980977407000588) (lf 6510206993) (lf 3211601) (lf 10478164980977407000588)) (node (lf 90067113590792198824411146) (lf 68725718556701) (lf 102264245534736) (lf 90067113590792198824411146)) (node (lf 92487031319405306755432466) (lf 62129722712141) (lf 11677646894) (lf 92487031319405306755432466))) (node (node (lf 81605370723237347941498886) (lf 15638012103) (lf 3359007) (lf 933989)) (node (lf 1843345) (lf 63228026183699) (lf 3539291) (lf 1843345)) (node (lf 4094009387) (lf 6376087639) (lf 119856968712216) (lf 4094009387)) (node (lf 20804206642) (lf 7584194665) (lf 15369453626) (lf 20804206642)))) (node (node (node (lf 1335435) (lf 12550815914) (lf 2007225) (lf 933955)) (node (lf 46731190542357) (lf 1679437) (lf 3522863) (lf 46731190542357)) (node (lf 3154452519) (lf 53332287348821) (lf 3285391) (lf 3154452519)) (node (lf 1450033) (lf 1908965) (lf 11677319203) (lf 1450033))) (node (node (lf 1812062219) (lf 1630403) (lf 139104664527069) (lf 827478)) (node (lf 3959644179) (lf 113813011087502) (lf 3547567) (lf 3959644179)) (node (lf 12416589993) (lf 12765570287405265141786) (lf 3359103) (lf 12416589993)) (node (lf 16174686377) (lf 58830516477995) (lf 15704342563) (lf 16174686377))) (node (node (lf 918828891648401546) (lf 56630687899719) (lf 3350935) (lf 15369764960)) (node (lf 14832345229) (lf 7583932433) (lf 3277139) (lf 14832345229)) (node (lf 129204361732267) (lf 123709890977949) (lf 119856431841296) (lf 129204361732267)) (node (lf 1482805) (lf 110016824881924623227781164) (lf 15369355310) (lf 1482805))) (node (node (lf 783705509597364358) (lf 50033081294923) (lf 3490079) (lf 15704342630)) (node (lf 417827) (lf 1744981) (lf 3539297) (lf 417827)) (node (lf 11879686315) (lf 778327) (lf 10201481240) (lf 11879686315)) (node (lf 3825639449) (lf 16175169768) (lf 12483182650) (lf 3825639449)))) (node (node (node (lf 873787397950750854) (lf 33539064504349) (lf 16443449529) (lf 13825130574)) (node (lf 10201784454) (lf 893005) (lf 3424567) (lf 10201784454)) (node (lf 6912532487) (lf 48934106505241) (lf 3391859) (lf 6912532487)) (node (lf 11879702701) (lf 1612345848116297798) (lf 1597475) (lf 11879702701))) (node (node (lf 5033517067) (lf 11953940565911115726914) (lf 16980476124) (lf 16107044950)) (node (lf 6107389979) (lf 113813011087502) (lf 3260741) (lf 6107389979)) (node (lf 1400875) (lf 120960977617050) (lf 3473791) (lf 1400875)) (node (lf 1466419) (lf 1630361895557480490) (lf 933923) (lf 1466419))) (node (node (lf 3154255887) (lf 113812943986823) (lf 3547567) (lf 15033319520)) (node (lf 157236471218190) (lf 1728595) (lf 3424599) (lf 157236471218190)) (node (lf 129204361715851) (lf 139103322218709) (lf 131951059927056) (lf 129204361715851)) (node (lf 3825639445) (lf 139104127639725) (lf 11677876270) (lf 3825639445))) (node (node (lf 11879456911) (lf 58829979607051) (lf 3227941) (lf 131957099724906)) (node (lf 1466531) (lf 14564368595) (lf 3424615) (lf 1466531)) (node (lf 1433647) (lf 12987084341976450695256) (lf 102265050841116) (lf 1433647)) (node (lf 1515701) (lf 63228563054643) (lf 1597526) (lf 1515701)))) (node (node (node (lf 9666409167489381498887) (lf 68723570860061) (lf 70926889558077) (lf 15369617486)) (node (lf 1261056275853246472) (lf 13758980237) (lf 3309881) (lf 1261056275853246472)) (node (lf 3825541159) (lf 14564368537) (lf 3342709) (lf 3825541159)) (node (lf 132503030849705) (lf 1908841) (lf 704547) (lf 132503030849705))) (node (node (lf 11476787339) (lf 1679561) (lf 8658067553) (lf 14630559834)) (node (lf 981870491076804746) (lf 6510207049) (lf 3244363) (lf 981870491076804746)) (node (lf 32438747488267) (lf 68725987057755) (lf 83572547584016) (lf 32438747488267)) (node (lf 63225475784723) (lf 129758144315562) (lf 102266258800686) (lf 63225475784723))) (node (node (lf 5301723147) (lf 598087) (lf 3244303) (lf 15704342629)) (node (lf 1286289) (lf 63227623530515) (lf 3391835) (lf 1286289)) (node (lf 8633859947400709554314) (lf 139103322218653) (lf 95667712540696) (lf 8633859947400709554314)) (node (lf 16443154611) (lf 9298226494919463764140) (lf 12482953274) (lf 16443154611))) (node (node (lf 5570256915) (lf 120410416455883) (lf 3162411) (lf 138554572243056)) (node (lf 1417385) (lf 16443482325) (lf 3359083) (lf 1417385)) (node (lf 1360113478899384334) (lf 106993846205060452603936802) (lf 119857237147676) (lf 1360113478899384334)) (node (lf 1531963) (lf 1666395090623021106) (lf 15033983072) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0e2a881950b95 0x13d2342c05702f9 0x14c423344f58a62 0x1226291848888cf) (w 0xfc159468789ee 0x1a2e05b80d48d13 0x178a346c03f00dd 0x2dc2f4468f816e)) (q (w 0x14bc21d46918c86 0x14c159469388b2 0x13ac298852e8d2b 0xb4c2a9452f8876) (w 0x13a423c46978ce2 0x1a6611b80fb0972 0xe7434dc45309f1 0x1a7e02b85528d3b))) (q (q (w 0xeea350c2830669 0xab2351c231046a 0xf415946a5849a 0x11c622b84708d4f) (w 0x5ea354c1550319 0x28c10946ab822a 0x1abe29c843a8d5b 0x11b2358c46f08aa)) (q (w 0xad2359c48b0a26 0x2dc06b46b5849a 0x62402083be8d6f 0x1aee35980d68d73) (w 0xfba35ec1710865 0x7d408546bf87a2 0x17dc2d080168d83 0x116622c85288d87)))) (q (q (q (w 0x125a261c5130985 0x14b4251445188a2 0x5a363c4690d8b 0x5a2d2c5fb0b4a) (w 0x5a364c5bd0c2a 0x5a2d4c5a90bfe 0x10ea2cac5db0b2a 0xd5c12545358a6a)) (q (w 0x7e4360435786b6 0xd4c13f83388bb7 0x1b06229848a8bff 0x306061800d0181) (w 0x185a061c36f0c75 0x5405e46cb86de 0xdc436546cd8022 0x8c411983348d97))) (q (q (w 0x124e29884928d9f 0x10c2368c4550935 0x135a369c3910726 0x1b5623584d78a46) (w 0x14c426946d78612 0x1b66228846a89a7 0x70c23786d103d5 0x122c28985368da3)) (q (w 0x1b6e0bf848b8876 0x92a247c457091d 0x14b429546dd86a6 0x1b8622a846e8dbf) (w 0x11bc0bf84550919 0x18c42d0810a88ab 0x1b8e25882368b43 0x1b9607a80f7041d))))) (q (q (q (q (w 0x1b9e1c883930865 0x42a2edc6e50bb6 0x11ea2dec66d0b7a 0x83a227c0fb089e) (w 0x89223dc22502de 0x1b1424a466d8346 0x1ba629684de8dcb 0x68c33f44d589aa)) (q (w 0x122424b46eb8bb2 0x125e1b785c68913 0x18c2376c22f04b5 0x1b5c06c46ef86de) (w 0x18aa379c5c70de3 0x17da37ac36f06d6 0x170c00b46f786de 0x167400b45918b22))) (q (q (w 0xd94316459d8be6 0xdf432946f986de 0x1604055863c8df7 0x1bfe35980d88dfb) (w 0x2a42c2470182fe 0x13b429c47038bd2 0x362237c46f0a73 0x9a41fa47058d62)) (q (w 0x13fe29884fe8e0f 0xcea384c22307e9 0x1462385c26d05ae 0x14c428a470d8a46) (w 0x1c3e1e183f08a63 0xab2388c2d30a9d 0x190a389c22f0462 0x13fc2944715822a)))) (q (q (q (w 0x6dc10747178762 0x145238dc1370e33 0xfec214845988b2 0x145621c81c3043e) (w 0xf7a38ec2d30c6d 0x76c108471f8722 0x1c8e24481808e43 0x11cc392c5250889)) (q (w 0x50c393c0fb0006 0x14b428b41438276 0x1cae0c782248e53 0xec2396c3a707e9) (w 0x1114001472f84da 0xa141594445888e 0x7ac0e18638888f 0x1cce0d183f48e63))) (q (q (w 0x121a39ac16f02c1 0x128e25184878a5a 0x1cd60c687350315 0x1cd407980f50319) (w 0x46e079811a8e6b 0x82a39bc1af0449 0x115c25547398386 0x3e41c6838288af)) (q (w 0x114e22984988957 0xef239dc2d30c49 0x8442f0473d87a2 0x10c239fc1b70386) (w 0x940c547418802 0x1d1620084348e87 0x153238ec71d0a99 0xd4436e474785a6)))))) (q (q (q (q (q (w 0x1b760ef843486a3 0x83a243c4870a2d 0xf0c3a04517826e 0x144c282474187f2) (w 0x49e09381888a0b 0x81a229c45309f1 0x14b428044f98386 0x140a3a4c4950a03)) (q (w 0x14661db85190a46 0xcea3a5c2d30cf9 0x13323a6c2310466 0x12f2266c4b10a4a) (w 0xd341bd44bd8a4a 0x1d46141833a8e9f 0x13da3a9c3c50855 0xd2c12544f78a46))) (q (q (w 0x1d5e244817a8eab 0x92a3acc3210495 0xd243aa475b84ca 0x1d760db82148eab) (w 0x7a23a0c7410761 0x10aa229c39b08a6 0xed238bc4390e2e 0x1c94258475f8a0a)) (q (w 0x1c9a258c2370006 0x191a392c1b90382 0x1ce23b0c54f0592 0xbf421844a38946) (w 0x1ce609981b485fb 0x1d8e31580ad0af9 0xab23abc75703d5 0xd3421a47658506)))) (q (q (q (w 0xcec14d83368ecf 0x1dae1b780d48ed3 0xdda3b6c52d08d1 0x1ba4299452f8a5e) (w 0xcfc21d83290edf 0x12c23b8c363087e 0x822137c26f04ea 0x1dce054876b0d8e)) (q (w 0x1dd60f386d901b1 0xec21efc2a107bd 0x1db426f4777878a 0x2dc196868b0edb) (w 0xb8c16c84b08ef3 0x1d6618e875885b3 0x1dee13980ab0659 0xfd41f7817307bd))) (q (q (w 0x1df60ef820e87bf 0xcb23bfc0a901a9 0x49c0c64781867e 0x1a9e02286a6824f) (w 0x11be21d846f01ad 0x15123c1c6b101a9 0x1b640f34785858e 0x16438246d981aa)) (q (w 0xac602982b08f0f 0x1e2618386d501b1 0x136a36bc6d701a9 0xc2429cc43b0a72) (w 0x1ac6358868a8f17 0x14ba3c6c5330875 0xcfc297478f868a 0x14ac29685328f23))))) (q (q (q (q (w 0x12ee25d82368a57 0x10aa26dc4ed09b5 0x14ea295c43b0a56 0x10ec105879388ae) (w 0x1276257849c8f2b 0x1e5e21d81e70a76 0x8e15980230559 0x96a3ccc49d03d5)) (q (w 0xdea12dc2ad0046 0x135c183479b8542 0x12d625a82368f3b 0xa06125828104b5) (w 0x8da3cfc0b70659 0x14dc21d44b98972 0xe7409083a28a6f 0x133411b4121872e))) (q (q (w 0x13b427244cd85d2 0x13b605d833a89cb 0xa223c9c7930875 0x1e861de83bb008e) (w 0xcaa3c9c793040d 0x8923b7c43b0ede 0x2ac1954135826a 0x10ec299852d09be)) (q (w 0x14ce02c80d689bf 0x102a255c2350955 0x8bc12c440b8726 0x73607b81cc84b3) (w 0x5720adc0f502b5 0x3d40b0415d81ea 0x57e07a815e82c3 0xbb2144c2310511)))) (q (q (q (w 0x3cc08e42ed8466 0x72e07b81ca823b 0xf72146c2310519 0x8c414543dd8722) (w 0xeae1c783aa8517 0xe0a1f0c39107c1 0x3b40a4438381f2 0x9f6114827c8293)) (q (w 0x9e213dc22904f5 0xe1c1d142798452 0xe8e1c58404870f 0xf3a0e3c0ef038d) (w 0x8ac17443cf8712 0x51e076814685d3 0xdfa08cc0eb0231 0x3c41c0437f81e2))) (q (q (w 0xd961b280d88703 0x1e02202c36b0d15 0x3b40a1468b86c6 0x8a6114826e8287) (w 0xb62137c3630f21 0x125c37942d98456 0x112e225800286c7 0xa226c44d0005)) (q (w 0x116c00f40038892 0xe622e8038803f 0x3ea224c47301f5 0x11dc07d445b88ea) (w 0x3ee23c80fa88bb 0x8da0b6c48502d9 0x12dc11b44738966 0x10ee29d843a846f))))))) (q (q (q (q (q (q (w 0x1192221c53d0885 0x148c23144658a5a 0x7e291801e88c7 0x5b201cc5130071) (w 0x1494278416d895e 0x11de292847e88eb 0x11ca22dc52708b5 0x148400144738a4e)) (q (w 0x1176290845c8007 0x8da23cc5210969 0x13a426042378a1e 0x121627484ca88ff) (w 0x12e2225c4e90895 0x12b423044af89d2 0x128625684a088c3 0x5a226c4ad0899))) (q (q (w 0x3f400b40f381e6 0x3e607c801681fb 0x5a07ac0f5002d 0x16b400b40f781ee) (w 0x12ce2dc8016895b 0x5a25ac5b5002d 0x16c400b44b78ae6 0x5e2a180168973)) (q (w 0x42a004c0090215 0x4c085400f801e 0x42e2cc810a8027 0xe021bfc22d06fd) (w 0xe141bf422d845a 0x8b61c2822c86ff 0x3e21c0c2350705 0x180c08540f9846a)))) (q (q (q (w 0xe0e30284ac8217 0x12d2256c6110965 0x15e425b44b38c1a 0x12de30484b8896b) (w 0x1de200bc549002d 0x10fc13744b986d6 0x13061b7878a84df 0x132e007800901ed)) (q (w 0x842274c04302bd 0x1641b144f1810e 0x124622584908a1f 0xc1a289c6e10ed5) (w 0x9fc12d45218a72 0x149624e81e68a47 0x144e0f385130935 0x15d4293c0ab0ed5))) (q (q (w 0xab4020828c8a5b 0x5cc38f4539856a 0x14da29dc3ef07ea 0x174c2ea87770a0a) (w 0x150e13682b28a7b 0x15122b9c3430ef5 0xfc0af45798f0e 0x16b622684d08b33)) (q (w 0x3c00980090b21 0x16d602980d68b63 0x14aa2dcc0e10a59 0x14ae2e985d5078a) (w 0xcda301c1ed0449 0x1dac18380a305ae 0x1bce35786e109b6 0x1e0a3bcc37b061a))))) (q (q (q (q (w 0xd641b585750156 0x173c12583490b92 0xb8426f47818b86 0x7ec2d844df8b8e) (w 0xcaa3c5c5cf03ee 0x1e46055876b0eda 0x88c3d1c3d307e5 0x1e041bd47a58f16)) (q (w 0x1b660e186d88f03 0xf043d3c17107c1 0x8407947a98776 0x1eb625784fc8f57) (w 0x11ba3d7c72907f1 0x141426c446f80b2 0x9441be83050762 0x164226cc2e104e6))) (q (q (w 0xcce19986a70046 0x173c125831d0f01 0x101c21846a78b86 0x1e0614187a88863) (w 0x1ea605583430655 0x28c3d8c1b70421 0x1ed638684e08f67 0x12c22d8c5cf0b61)) (q (w 0x113c28647b780c6 0xbf617d82fc8a1b 0xfba3dcc2e1060d 0x6cc1fa47bb84ce) (w 0x94e12983088f7b 0x1afa3dfc05f0961 0x21c17647c184d2 0x94418247c38672)))) (q (q (q (w 0x13c604484f08f8b 0x13a22bcc0e70af1 0xf823e3c21102de 0x1f261e083bb02a2) (w 0xff2387c39f0e1d 0xa2c19c47cb85ae 0xf4425587a08f9b 0xf0415087a68f43)) (q (w 0x12040a447a78776 0x9b43a0414988ba 0x117619b833905ae 0x1efa240c2e50615) (w 0xaac16d82bf0572 0x9441298481060a 0xc8c18f824a84a7 0xc3c02f87b6863f))) (q (q (w 0x94424082530556 0x1c12129c2b9057e 0x17342e38253054e 0x135c2eb858f0b82) (w 0x174429b84c30a6a 0x1f0c19a42538b96 0xafe20484348573 0x83c10980850399)) (q (w 0x94e2bc82528647 0x11de2248477028d 0x16c2240c39f0735 0x91435345798812) (w 0xb843e247418482 0x148617085208f6f 0x9b435247bf8b8e 0x1e9c12282b88d4b)))))) (q (q (q (q (q (w 0xc3429747c38f02 0xab4132825a8f8b 0x1f163e285ca8f9f 0x56a3e8c27f0571) (w 0x12f413d47d382e2 0x74c1d1427b8dc6 0xc1a0e9c3f907fe 0x9143e847d5862a)) (q (w 0xd44218824a8faf 0xd4165827a8863 0xa0c3e1427b8656 0xc3c13d83288f87) (w 0x1e3429086e90626 0x94c2e085cd0baa 0x1ef4037427b85c2 0xacc01183a5007e))) (q (q (w 0x1f662e1825b0782 0x14b23edc2530b8a 0x28c2da452d81ba 0x157a3eec2130b6b) (w 0x11c426b87d50a5a 0x9b419484e709c2 0xb842e783810fb6 0x9ee2e383ad04f6)) (q (w 0x1b8c22282550615 0xca40e2827104ee 0x1ba4189830f07fe 0x1e3429084d70e1a) (w 0x9ec2e9837d0a6a 0x163c2e085cd05c2 0x84213dc5c70ba2 0x138605c833b0112)))) (q (q (q (w 0x8c01f859102b6 0xf041dd81710566 0xe0412985c50506 0x175c13d85c90b9e) (w 0x14c38243818b96 0x94c2e282b30a43 0xc0c28d81d28a5b 0xf9c1878397046e)) (q (w 0xf1c218825d06ee 0x14f41d885d90786 0x170c296826d04fe 0x17142e085cd0b9e) (w 0x13dc1be85c704a6 0x1e3428085350e1a 0x174c2e8869309d6 0x10620e9c5d50bae))) (q (q (w 0x14ec21781730f16 0xe943dd82b907ea 0x96c156823f0482 0x6ec1fd43038b86) (w 0xf2c25780fb0806 0x44412782ef0bb2 0xe641cb824b0862 0x5a41f7839f074a)) (q (w 0x9fc1d883b70786 0x170c0e9830304da 0x163c2e085cd0b9e 0xdf42e382530b8a) (w 0x140429a870d09ee 0x175c2e985d10f1a 0x1f1413d85c90702 0xf020b4c5d70b96))))) (q (q (q (q (w 0x9ee14381d38d12 0xce4143c0870665 0xd82177c2830d42 0xf4421943038482) (w 0xe0613382ac8667 0x14ea1e3c29d07dd 0x92a1e5c24b074a 0xbf61e887c105fa)) (q (w 0xfca201c3c70a75 0x12bc28e443187a2 0x5a419e82ee8a37 0x8a177c2530b8a) (w 0x1bcc2e3452d84da 0x172c2ec833f0b92 0x172c1ba8169067a 0x1efc2eb459182d2))) (q (q (w 0x5a42e583750b92 0x1752177c2ef06eb 0xe5c1cf83e707de 0xec415a83c3049a) (w 0x1b8428084f70b6a 0xdf4357878d0a6a 0xcdc350826d0ba6 0x17140b4833d066a)) (q (w 0x175c2e8837504a6 0x1ca4143845c87cf 0x174c1be878d0a02 0x5a419e83e705de) (w 0x94c2e283750b22 0xcd20b4c5d70ba2 0xa1e13f85ff050e 0xc12177c2570569)))) (q (q (q (w 0xb843c4430585c2 0xab4126836286eb 0x173c2e1875904fe 0x148415a43e7861a) (w 0xca426a830a88bb 0x164607081688a43 0x171c2dac2e10f21 0x15d42e483430bff)) (q (w 0x1d62344c5d90b22 0x170c2e781690696 0x171c0b487790d12 0x14c1f346a18d12) (w 0xaca1f3c27f0566 0x16fc13681370fba 0xdf410f853d0766 0x1f0c2e9852b078a))) (q (q (w 0x10ec3c684710a02 0x16442ba85d10956 0x17141bd85d5067a 0x1a24350816904a6) (w 0xa0c3ec452b8bb2 0x170c29ec3cb0956 0xdec1a5852b0b9e 0x5a43a086890d42)) (q (w 0x1172295c2530b8a 0x14ac2eb445d84ca 0x1d641a582b88a57 0x1a2618687be8b23) (w 0x1722350c2650a71 0x1722344c5d70d12 0x15d42eb833d09be 0x5a4344837b06be)))))))) (q (q (q (q (q (q (q (w 0xbf435044df8a56 0x11c42dc42fd847e 0xa1c22e86a68d13 0x14ac26f834d06f6) (w 0x5a60b482530b8a 0x1afc1e884150865 0xa1e20a843484a7 0xf6c0d782bf0b61)) (q (w 0xa1e14383ef07ea 0x105412582a10865 0xbec2e785c304d2 0x171c26c85d0882b) (w 0xa1c20a83ef0786 0x175418682530ba6 0x117621f85d90882 0x1e2c2d884090831))) (q (q (w 0xfbc1fa83db035e 0x10cc0d4857889b3 0x1e2c11244df87e6 0xe9c26f83db07da) (w 0x11742eb44d989b2 0x176422085d509b2 0x17242e585c5087e 0x1edc34484dc88bb)) (q (w 0x175c2e8830d0b8e 0xcf42ff857489bf 0x175c26f837b01c2 0x5a422e85c90b8a) (w 0x137e22b820888bb 0xfba295c49d03d1 0xbf420a824b0542 0xa1c17d85cf0b86)))) (q (q (q (w 0x11042ea843f0bb2 0x10fc2ea85d909b2 0xbf622e81690882 0x171c07085b50ae9) (w 0x16e43ce846a88bb 0x17242e385d705c2 0x15e618682fd0b96 0xcf42e4845d0bad)) (q (w 0x15e41bd82fd0b96 0x1e1217ec2fd0b96 0x105422085d50f7a 0x176422085d5050e) (w 0x11762e28169087e 0x1641b182510ba1 0xc3407385c70a8a 0xd8e22e85cb0b8a))) (q (q (w 0x10fc2e583e70eb1 0x146a1f3c5cf0b86 0xfec16d83a3059a 0x140c26b870d060e) (w 0x16fc1be81c30762 0x84c2eb85d1039e 0x9b4198815f0b62 0x6bc1e185450082)) (q (w 0xad415685c702e6 0x99438383ef0f7a 0x174c1a8841504ba 0x11042ea8253050e) (w 0x17042e685cf0b86 0x1f42020c5d9061a 0x172c3ac831d069a 0x170c1f385d90082))))) (q (q (q (q (w 0xd8c17e81690b9e 0x175426c85d88083 0x1dd2129c441087e 0x48422783f703e2) (w 0x10b418584fb0442 0x135c27b84730976 0x10040e782bd0dbe 0x16c4234846b0622)) (q (w 0x6bc06c850f0832 0x9443d283d30786 0xf7c1f783f50b8e 0x17342e785d70ba2) (w 0x97419e858f0b82 0x157c21e85d5074a 0x15142e2805901ca 0x94c2e585d901ce))) (q (q (w 0xd2c125857502d2 0xdec1a68349069e 0x173c2e182530b96 0xa1e02082fd02d2) (w 0x176421e853d0ba9 0xdec1a683490696 0x94c2e585cf0b86 0x5a417e8041050e)) (q (w 0x5a60b984328083 0xcaa129c2cb0975 0x87c2154287815a 0x2bc059844c85fb) (w 0xd741ac824a86c7 0x61a1aec37b06b3 0x55410943e78346 0x49c08e818c882b)))) (q (q (q (w 0xce40438334824f 0xbec17b8336810f 0xad414d875a85ef 0x1a40c5442b8566) (w 0x13660b9843688bb 0x83a096c12d0239 0x35a281c213010a 0x7a2287c0ab06d6)) (q (w 0x77c0e6451b8e92 0x15163bb86588a7b 0x84a2afc2c90aa1 0x3cc0c6457582a6) (w 0x504329457981ea 0x128c0be458f8bc6 0xf043e983ba8947 0x122624481ea8b6b))) (q (q (w 0xf022dcc24d0739 0xdf41fc45bf8506 0x17160ca85468b83 0x1d722e4c1c307f9) (w 0x5ec2e5c1eb026e 0xff639483fc8b9b 0xffa2e7c48f02f5 0x140439483b70e16)) (q (w 0xbb417c83388ba3 0xbe417644ed89da 0x176608a86508ba7 0x6e60dc82190409) (w 0x86623984c705a9 0x12e024804b0e4d 0x17fe1de829d0781 0x1a2632a82c70aad)))))) (q (q (q (q (q (w 0x1a8603280570a95 0x602353c55f0c35 0x194382448b8916 0x1b6e08a86da8de7) (w 0x1c1e2ee80a90af5 0x1c2e2f680a90b11 0xef2393c34506ed 0x944155474187a6)) (q (w 0x120a3adc6250ce2 0x15620a3c1470896 0x2425644838342 0x16523aec669001e) (w 0x1de62f3800f0012 0x2407a80f3030d 0x1eaa3c2c10b001e 0x1e260c48187007a))) (q (q (w 0x1e223bcc0130ef1 0x4c3c247918a06 0x1e463c882128f0b 0x1cd23cec17107e5) (w 0xef23d2c18d029e 0x1cea3d5c14f07ae 0xb14323473b858e 0x4a408e47b78c32)) (q (w 0x1efe16285568f77 0xa2e19d87690515 0x1da60fb81fb0011 0x14fa163c2c70aa9) (w 0xa841ee47c585a6 0x1f4e0aa83c087bb 0x157e30d855f0ca9 0x152e39d87bf0a95)))) (q (q (q (w 0xf7421a455f8abe 0x11405e43dd8866 0x1f560fd82248f7f 0xeca0cfc19f07e9) (w 0x1a7429b47d98282 0xb84290469d86fa 0x158c18a86168a43 0x194c18a856a8ac7)) (q (w 0x15bc18a86568fb7 0x1f7e0cb82248fbb 0x1ae201fc03f030d 0xfc0c546b982ae) (w 0x8fc14682b2807f 0xf7c1aa8538851b 0xb1a3f0c269047e 0x142134c2690f7a))) (q (q (w 0x9408e403b8076 0xb1e1b5879e80a3 0x1d4a265c0130995 0xdbc1834753887a) (w 0x1ee61b387b88f3f 0x1ea23bdc3690ef5 0xdc429947a986d6 0xda61b485728a67)) (q (w 0x3622b9c36b0d6d 0xbec21546b786de 0x51e07681468857 0x1e82291c23f0a45) (w 0xdac1ba47a18472 0xdd61b786f086d7 0x25a2c8c31d0b21 0xa2204ac095000e))))) (q (q (q (q (w 0x25e1dd83bd008e 0xc12144c10b0995 0x8fc3d0430586ce 0xd9e1b385208997) (w 0xe001845f00cd 0x21a033c5e70ef1 0xdf41cc445f869a 0x1bc614182b28a43)) (q (w 0x582012c0250259 0x1de61dc804702e2 0x62a3d0c2510735 0xfc23f1c053021a) (w 0x19d23f2c38f0722 0x1bb23f3c62904a2 0x11c159428d851a 0x1fa603482b48ddb))) (q (q (w 0xef41dd804702b5 0xef42ff83e082b7 0x1fb613983b68fd7 0x1ea3f7c2830045) (w 0x13a4108407b80d2 0xfe617083f889d3 0x3ea1d4c3a907e9 0xb2431347f18442)) (q (w 0x1fd633e87f38ab2 0x3e2168c2d1095d 0xe34004800f0026 0x11de0b384768fef) (w 0xada3fcc75906f5 0x8923a1c06d0e86 0x2fa3fdc1fb033a 0x1162818213008a)))) (q (q (q (w 0xab21c0c3810755 0x1f223e7c7cf045e 0x8d611a82310476 0x324045808d0095) (w 0x294226408b8196 0x6940c4408d814e 0x1ff619880448f93 0x1ffe3f581730779)) (q (w 0x79a3c4c0b90f11 0x2425b48018386 0x12de3308013001e 0x200e009800901e9) (w 0x5fa402c1150c41 0x94402d839d0d0e 0x1b0c08a859d06fa 0x18241c182ad095a))) (q (q (w 0x8bc005818f07a2 0x170c11880150022 0x4400a80170866 0x2a42bf45c38016) (w 0x1be437f817c8d0f 0x194c13486228dff 0x17841b585de84d3 0x4dc0a082130bde)) (q (w 0x10435082690dfe 0x3a41aa80cd0fc2 0x1be417d824b04ca 0xc3418f8759086a) (w 0xf441ec83ed0832 0x19b42e184330722 0x9a611281b3031e 0x4541fd848702f5))))))) (q (q (q (q (q (q (w 0x5041c181c306fa 0x1cf425b820f0b2a 0x242d8875d01ea 0xa240858013001e) (w 0x10041c984090fee 0x63c39b866d04d2 0xfba134c2250352 0x11aa1b5c38f0722)) (q (w 0xdf432144878e1a 0x16c605b86868b2b 0x19c3ec81150a35 0xf9c1be820f0f16) (w 0x1d74079838301ea 0x4c00484b70216 0xf441ed800f0512 0x7dc0f683910786))) (q (q (w 0x103c219826903f6 0x1d240f240f384d2 0x70c1be81150fb2 0xa4c17a87ac84d3) (w 0xfec1308123070e 0xe641ce83b707fe 0xdf40a0826902f6 0x1264282869b0d82)) (q (w 0x70c0f284950e52 0x16c31341e5822a 0x9a608a845280b7 0x3c00980090b51) (w 0xf6e055857687a3 0xf9e0be86b30ae5 0xe0a1e8c64f07a1 0x197400780130012)))) (q (q (q (w 0x146e009875c88a7 0x17a402b81150e01 0x9b41da45738a8e 0x15c1f345c38786) (w 0x173e2e7843a87cf 0x14da32ec35f06f5 0x1941554687887a 0x4dc0bd46ff84a2)) (q (w 0x47c0ec80fa82f7 0x1db43d447378716 0x172617085c88e93 0xf9a3aec0a901a5) (w 0x1f0c36543e78282 0x9b4163478b8dea 0x150e0298542858f 0x21a3d6c5050765))) (q (q (w 0x2cc22247d98506 0xf143d686868fc3 0x137e26f843a8d0f 0xa0c31580b70d15) (w 0x4b41fa468b84da 0x1fde0c381890042 0x201e36582830de9 0x15f238ec1a10e39)) (q (w 0x202e054880981c2 0x43410486e50e61 0x1b960c4818b026e 0x7b421e866d0c6d) (w 0x1bd405b86d90f06 0xb4c316480d8c56 0x9141a587d0901f 0x1e2c22381608fa3))))) (q (q (q (q (w 0x434029818d0956 0x1b84228873101a6 0x1e4c25484a50d96 0x10f4407880b040e) (w 0x6840cb86370a9a 0x20340e1841b0346 0x612252c5df0c72 0xd940f58053021a)) (q (w 0x127422b8205026e 0x18b421f843b08e2 0x61631c81c30df2 0x34a3c5c6e101a9) (w 0x12a437086e500a6 0x12940c2880b040e 0x6162ef86390386 0x18dc2a680e1101d))) (q (q (w 0x87c2be81a30342 0x18b421f8796894b 0x89407081ed0df2 0x61410f857d094a) (w 0x6162ef86390386 0x1dea164c2c90c2d 0x8409644a58eda 0xea61d4824a825b)) (q (w 0x62217ac2f50745 0xd3437a43a380a6 0xe941fa46e58df2 0x65c15f85a08f27) (w 0x70c3cb480d833a 0x203411281ed0c72 0x18b422086f90bbe 0x61431d80f30c6e)))) (q (q (q (w 0x20462078766901f 0x7b431c86d90dea 0x3842be80a9044a 0x61431d880d101e) (w 0x3cc38e480d8bbe 0x37c3a3471d8c5a 0x1b6636c86388e8f 0x7b43a3857d0152)) (q (w 0x177c316871d044a 0x203437280f30c6e 0x185a38ec1850c76 0xb9c1c081170452) (w 0x18e4319873105ba 0x18bc20481f70832 0xc8412e80f30b3e 0x18ac31885f706ae))) (q (q (w 0x1b62114c26d069a 0x8a42d087df03da 0x11ac3748451050e 0x1fec3bf84b908d2) (w 0xd342be862b0ec6 0x177c372871d06be 0x203419e81850c76 0xa0c0e985b4830b)) (q (w 0xe74130838683a7 0x1a2c15942298732 0xb7602980650c2e 0x1124173c0af0fc1) (w 0x874089810f070f 0x1e5410281b903d6 0x6e621d8457093a 0x139437082dd06c9)))))) (q (q (q (q (q (w 0x6e40a086350d5e 0x18bc2cf843f0386 0x1be431686390bea 0x177c31d81850b8e) (w 0x876073854c840b 0x87c40442dd80ae 0x16d608a863288af 0x43c39245f78302)) (q (w 0x4fe09c813f0226 0xb7425386c10bed 0x18e40e1880b0416 0x1b1422b8206894f) (w 0x18ec40580db08d2 0x171c16e86390386 0x201c25583c081b7 0x4dc0a0863501b6))) (q (q (w 0x171c2ef8205094e 0xbd41ff40db830a 0x147c1bf820587f6 0xbd6224844f08ea) (w 0x112a1a8c3510869 0x10ea22bc06100ba 0x3cc31b84410f32 0x177c08a86390386)) (q (w 0x1be406d81850b8e 0x126a253c6330c5a 0x34a2fbc1e90f16 0x126c345c6e105ba) (w 0x12a236cc80b1002 0x1a2e40584f90d16 0x4e40f5811505e9 0x128c39484510282)))) (q (q (q (w 0x654069846908d6 0x7c410e81c300ae 0x1a2c0ea80e50aca 0x106c2cf862f0db2) (w 0x18e440580f30c6e 0x36c0c285c70bbe 0x6941f940d3894e 0x61602b854c81b7)) (q (w 0xaba10ec50d079d 0x10241ee42af84da 0x1e3428083b68947 0x132c1ab44a786fa) (w 0x14362a183b48997 0x6020e3c491038d 0x62a248c0d90d66 0x8ac185454380da))) (q (q (w 0x1f40e34227844e 0x6c439641c781de 0x1a2e036818c8363 0x1952359c0570a81) (w 0xb1431446d9887a 0x1d0238ec67f0dcb 0x3c401415182a2 0x3c05f410b8216)) (q (w 0xc9c18347318026 0x1abc297878309b6 0xc9e274820e860f 0x153a274c6690a35) (w 0x191a28dc55b067e 0x8523a0c5890156 0x1e0a10ac10b0e62 0x2fa398c6f30e0e))))) (q (q (q (q (w 0x8523a3c005000e 0x77c14442158512 0x1c8e39181ea8ec7 0x1dc23c5c1150f41) (w 0x541c1477185c2 0xf1431247998022 0x4c25a47a18c46 0x12ca25ac00f0012)) (q (w 0x1f8600780090026 0x18fc2d185f90d31 0x19ec19f86448bf3 0x200e162859c8d33) (w 0x1482403c2db0961 0x3cc33b4809822a 0x4141ee480b8cf6 0x110421f867e901b))) (q (q (w 0x17b40a08676901f 0x40408281b49027 0x205e03285dc902b 0x56a2e2c5c50bd9) (w 0x2a42a048198722 0xc54183481b8a8e 0x3c00485a4860f 0x19943f040098026)) (q (w 0x1f86085820e8b4b 0x151a004c6410011 0x194287481d80ae 0x18a240fc58d0c52) (w 0xb4c28d47a18f42 0x17c40a0867a8a37 0x5a60b483dc9043 0x6d2411c0e30aa9)))) (q (q (q (w 0x2ac2f0482582e6 0x1e8a414c577104f 0xb1431047a38352 0x1dfc202857e9057) (w 0x20be07a83c0905b 0x12d235dc6bb02f9 0xc5431b44b58b06 0x1f6c31a45838ada)) (q (w 0x158418a85de8fb7 0x157418a857c9063 0x16e02d85588abb 0x148a39bc0eb0e6d) (w 0xdb437f423b8476 0x11de076847686db 0x4fa291c36f0ee9 0xdbc36b413f81de))) (q (q (w 0x8761c4821c8daf 0x1bca077c0ef0e49 0x1ff4109438986e2 0xdc61b8846e8de7) (w 0xbb417c82450f99 0x5c408542f98516 0x1bfe14487e088df 0x194a392c16f02bd)) (q (w 0x4dc35647cd878a 0x1ff6378861a8fc3 0x50440981950aa9 0x20d602b850e9067) (w 0x20de2ad864b0b1a 0x156432488350b15 0x89e11385f4906b 0x1e4241cc2b30abd))))))))) (q (q (q (q (q (q (q (q (w 0x1daa11ac155046a 0x1641ba47918152 0x18ec2ad86290fce 0x17a43bf85849077) (w 0xb4616782d0907b 0x39c38585330aad 0x87c05482068a67 0x12cc40185a8907f)) (q (w 0x8c403782b68b53 0x200e005822f0022 0x14ca420c10d0e69 0xa3415a453381c2) (w 0x17743588618851b 0x21161aa83369087 0xc2433982510c4d 0x1b3c41748478f72))) (q (q (w 0x1fb61be87ec905f 0x18d2403c2e5100d 0x9fc3ac484986de 0xe3408388189097) (w 0x21361b786c29033 0x18da427c36f0c65 0x2ec276485186de 0x11642e044ed801a)) (q (w 0xae222cc439084a 0x212a14ec245053a 0xdbc2ef45c18462 0x1bbc36787588bbf) (w 0xdec37c86cb0fa2 0xa1427647d18df2 0x214e1b786389097 0x15f23e8c7d10de9)))) (q (q (q (w 0x1f4437c834f06de 0x21560c1806e86df 0x8c13d83c100ee 0xf2c3c982830de2) (w 0x12ac1a4824b069a 0x1b2c37b87d10696 0xab242bc6f90dde 0xfec13681e30b72)) (q (w 0x13d427f85310eee 0xdf421c84250a52 0x1cac1f541e3878a 0x9b43bb84ff0a22) (w 0x10641cf8267055a 0x10e40f681e30802 0x21320f1c3c506fa 0x9b4011833b0172))) (q (q (w 0xb5c42584ff0eee 0x109422c85df0a52 0xdbc19e84390a2a 0xf14427885306fa) (w 0x12ac36587c31092 0xd34061885710a2 0x2132212c7d10df2 0xbf42ef884b09c2)) (q (w 0xf141b7833d0872 0x12ac36587c31092 0xd34061885710a2 0x125a22cc7d10df2) (w 0x45409b8223030e 0x13fc1ce83b3021a 0xf141be852909ea 0x214425587c31092))))) (q (q (q (q (w 0x30c429884f10ae 0x106412686cb069a 0x1d641a4824b04ce 0x1be43e8834b0dee) (w 0x109621284010dde 0x84428381b70a49 0x177c13683310eee 0x95c21282fd08b2)) (q (w 0x78c1e2837d0872 0x214425587c31092 0x214c3ac884f10ae 0xd241a5824b06de) (w 0xd3406186f70dde 0x1f4419e86cb0df2 0x8440db81e685fb 0x141c10f849d0bbe))) (q (q (w 0x9b419887770e2e 0xf140f182fd055a 0x21443e1884906fa 0x1d64255884f10ae) (w 0xd34061833d10a6 0xd2c377824b0d96 0x1bdc37c87d10692 0x6a408540c386de)) (q (w 0x9ec42a83c083c7 0xbf602283c084f7 0xf2a061c0c30de9 0x54c093436f86d6) (w 0x109606186928797 0x1ac438280590a9d 0x10e606188430186 0x116606180b70655)))) (q (q (q (w 0x116224bc0590ab5 0x178a22cc4050eda 0x45424544e1858a 0x1f3432a448b8186) (w 0x6960d2818a89eb 0xc0a27fc0c30bed 0x2dc1034303847e 0x19ec252881e8a2b)) (q (w 0x15ea252c6290b1a 0x1ea42c345258f52 0x30c194852504e6 0x16e6032848a8a63) (w 0x18a22efc1150aa5 0x17b22fbc61b087e 0x1962270c5dd09c2 0x54c07a44f589ea))) (q (q (w 0x5ee0c7817a8d27 0x19c2365c1150ce1 0x1b6432c45b98b72 0x30c29a46d9901e) (w 0x1bbe061876e8a6b 0x3520f1c1af03c5 0x30c06c40d58186 0xdde061837681b3)) (q (w 0xcb206bc0c301ad 0x30c195432d8186 0xca606183288657 0xc2a184c0c30611) (w 0x30c197430b8186 0xaae06182aa865f 0x1c0237ac0c30e09 0x30c3ba46f78186)))))) (q (q (q (q (q (w 0x14be061852e8df3 0x1e5a380c0c30efd 0x30c21d47058186 0x1c5e061878c8877) (w 0x14da357c0c30d5d 0x30c3ca45378186 0x1dd606187828edf 0x1d6a020c0c30081)) (q (w 0x30c143475b8186 0x1a76061869c850f 0x1a1a2b9c0c30ae5 0x30c0dc46878186) (w 0x129e06184a68373 0x1b6a2e7c0c30b9d 0x30c26f46db8186 0x1dfe061878689bf))) (q (q (w 0x1aea183c0c3060d 0x30c24846bb8186 0x1e0e061882c8923 0x1c9a3c3c0c31079) (w 0x30c39847278186 0x1e36061878e8e63 0x211a113c0c3044d 0x30c358478f8186)) (q (w 0x1ac607986808187 0x1e56220843f0cfa 0x15c3cbc1150ded 0x68c2ac85d70f9b) (w 0x19cc3c9818f0366 0x149c3b6832c8fa3 0x1d542c586490156 0x1844334833d06b2)))) (q (q (q (w 0x10441e3435984da 0xd641bd43c78eb2 0x18e43e8825b078e 0x19ca1acc6110cd2) (w 0x48433947d184a2 0x199c1f18369045a 0x8b627b86270d02 0x9f41d283ad0a75)) (q (w 0xcd400087550696 0x12f4116864905d2 0x1b8c27d84cf08ea 0xb5c15e8473046e) (w 0x1f44155830b04da 0x184433483170622 0x156402c860f0cce 0x15bc1ac862701ce))) (q (q (w 0x8b626b80f301ca 0x130c11687d106e9 0x11a4235846d0dd2 0x39c2ac805901b2) (w 0x8b631c83590c4e 0x8b611680e10b15 0x8de3e7836b0b81 0x17a2155c6d50615)) (q (w 0xdea18bc585043e 0x145c18b434b8eaa 0x1b7c360842d02fa 0x19d406c846908da) (w 0xd6640286f6862f 0xc5e3508797062d 0xa0c378802304f5 0xf7c0ef83c3062e))))) (q (q (q (q (w 0xcf41a4840b07de 0x3cc20c840106f6 0x63c07380e10956 0x8e3368041044a) (w 0x1c4c3cc86a10f2d 0xe941bd87550016 0x39c0c780410046 0x1d62011c2250cda)) (q (w 0xde41f786cf053a 0x472011c0230822 0x104c384427b8042 0xd2a011c36b0046) (w 0x1c40c54317846e 0x19b201fc11d007e 0x840c4879d0ed2 0x8639687e5023a))) (q (q (w 0x1e743c281f70cd9 0x863968021030e 0x1ba419540718fca 0x7dc3c2434988d2) (w 0x4b40c4434b83f6 0xb84292412d830e 0xfbe30b86290c32 0x102e321878b0c55)) (q (w 0xb842be83690c69 0x13e21b4c4a50a62 0x1e4410f84690d8a 0x16c4079857f0c96) (w 0x104601180e1045a 0xf6e06a840507b5 0x1f9c12887a90b09 0xca21f7c2e107de)))) (q (q (q (w 0xdec156833d04da 0xc2c186824d07de 0x11ac37484d70f72 0x3cc17083db08d2) (w 0xfbe070822d0046 0xfbc01184110bc1 0xda420543ef81a6 0x11a423586e909ee)) (q (w 0x1e5c319436981b2 0x135c3dc87148817 0x102c06c86f708d6 0x149c17087488823) (w 0xdec19e8368885b 0x10441868419073e 0xacc1e086a106b2 0x1140ef80bf007a))) (q (q (w 0x83c19185030426 0x8c07980e701c2 0xfbc112818f045a 0x123437080d8808b) (w 0x15c2a7435982fa 0xf1c1bd833d06ce 0xdac159824d04da 0x14c3508713056a)) (q (w 0x63c022813706b2 0x8b401180e7044a 0xfdc11440458956 0x116c3d481eb09f6) (w 0x1ba422884f703de 0x13fc24881650326 0x454205846908d6 0x18cc0c280ab0a1e))))))) (q (q (q (q (q (q (w 0x18ac2be854d0aca 0x11431d859f0c5e 0x3cc1f180e701c2 0x104072822d0046) (w 0x1f9423783f08047 0x7dc11184130646 0x8e1f7802303f6 0x8c022c1a300e1)) (q (w 0x169421e85bc8047 0x5960fd81f700e3 0x8940c9c1f70645 0xf1e0b2822486d3) (w 0x18da1f7c1050645 0x10f43238589085a 0x894373834a8823 0xda40a583c7085b))) (q (q (w 0x52c21643c78046 0x16406c436986d2 0x10f4208867c885b 0xdf43d784688823) (w 0x19d433d876b05c2 0x1024340863b0c96 0x2fc04081e10802 0x83c051815502a6)) (q (w 0xe5418540bf8422 0x114426b83ff03d6 0x149c234846b0e52 0x18ec325867505c2) (w 0xbf21cac6810b1a 0x102410a42fd82aa 0x2fa10ac6e707ba 0x8542de8395036e)))) (q (q (q (w 0x147205fc4ab05fa 0xffc10282db05a2 0x28c3b584690e52 0x81210ac66b0c26) (w 0xacc28f826d0a32 0x10b43b58629011a 0x60c00c85d108d2 0x15d410986c9026e)) (q (w 0x1a040db81c9042a 0x8560e786130b76 0xe5c12682b70fcd 0xedc1d9826d07ca) (w 0x11a4235850109ee 0x28c09b81830ed6 0xdf410a8211041e 0x1ffa10ac6750d02))) (q (q (w 0x18ec10a867b02aa 0x16f4375858d0ab6 0x65c0bb80e701c2 0x102437f4215833a) (w 0x2fc10a86e70ece 0x65c111802301c2 0x2fe25583c7033a 0xfec20f841d0115)) (q (w 0x11a400c84650e52 0x1dac07b837d03e2 0x28c05d86770a26 0x140c10987ff036e) (w 0x182c2d9841b041e 0x2ee21e860d0cc6 0x8841e6816d0a0d 0x12c13680fb076e))))) (q (q (q (q (w 0x2940f882b30896 0x3640f38625005e 0x11a424a842d0ed6 0x83407b85d10032) (w 0x182c2d981b70392 0x73c21e860d0cc6 0x7c427f416d826e 0x1084211808b0222)) (q (w 0x6423285010766 0x2e43b5857908d2 0xdf40b682110146 0x60c0aa81530cee) (w 0x169433880bb026e 0x18342b685570c6e 0x16cc2c4860b0cc6 0x2fc21e84110cfa))) (q (q (w 0x8c07380e10956 0x6740cb818f01ca 0x15c06c408b878e 0x2fe16286568177) (w 0x54e18c831b0975 0xd620b6c0e70fe5 0x1fc258421580ae 0x7d427442d185e6)) (q (w 0x11c421d41f583f2 0x5fe09f817e83f3 0x1dba16dc4250a51 0x110418342fd8282) (w 0xe560ca86848637 0x35a1cbc2e10ddd 0x2a428942ab8556 0xdb402043c78386)))) (q (q (q (w 0xf96170832e86db 0x516197814505b1 0x5740b0806b0dd9 0x57c2cc86ec82c3) (w 0xe061c084188823 0xa1a20ec4ab0779 0x13b2210c5c90f6a 0x132a023c15f008e)) (q (w 0x5400b4423869a 0x11c0ae40178022 0x5760518774808f 0x11d63c183db0bc1) (w 0x10ea252c4db0615 0xb6c21344b1893a 0xff61fe871685b7 0x1502213c06501ad))) (q (q (w 0x2ac06a44cb885a 0x141e3af8536899f 0x14da287c1f70449 0x10f416d45198a0a) (w 0x9ec0c342db878a 0x1a6c29b427b8312 0x123c24e85cc8a3b 0x149e05287748a4b)) (q (w 0x7ac0db85170b9d 0x115c07d81910962 0x18bc0f781f10a4e 0x15f408a85f50b3e) (w 0x646071856501be 0x1b04112817b0425 0x13fc0f480a30932 0x34c22081850322)))))) (q (q (q (q (q (w 0x171a0c8c5c7022a 0x6460c8862d05ba 0x39c31684410de9 0x64420542dd8322) (w 0x171c16e854d032a 0x23412941918c66 0x94e131831900c2 0x15340ca81850815)) (q (w 0x94c29742dd8b8e 0x18b422086f50eea 0x37c073833d0afa 0x7ec0fb846f086e) (w 0x167c317856505ba 0x64c2e386310bea 0x6440fe80d30322 0xb76295843a84a7))) (q (q (w 0x171a0c2c1850db5 0x6440f682dd0b6a 0x646129863b087a 0x34c06a87b303d5) (w 0x14d435784510dc2 0x1104045862c84a7 0x94c16ec0d30322 0x1b0c34582c884a7)) (q (w 0x1054281854d007a 0x55435481870342 0x94c08680d30322 0x28c16e877484a7) (w 0x77c3fd810a8593 0x18ca18cc14b07ba 0x18ec1e283b306fa 0xb7429b85050632)))) (q (q (q (w 0x84410981370c72 0x6441f186310592 0x646129863501a6 0x1fda129c1050945) (w 0xd2c11242c98346 0xb240d186310296 0x34e0c8863701a6 0xfb409a850f0b41)) (q (w 0x1ef40c28632826b 0x18dc1fa818f0b8e 0x20220c2c0d30322 0xb7631c86350a3a) (w 0xef209ac3d30269 0x123c09a83f302f6 0x18cc08a82dd0876 0x64431b8185073e))) (q (q (w 0x34e25580d30b8e 0x4d621f80230c59 0x34c09a80f30c75 0x141a069c1910c6e) (w 0x68c020413584e6 0x616148827882f7 0x64618783130975 0x9ae1ab837904d5)) (q (w 0x19fa13cc2510981 0x1dcc323821f069a 0x49c2f681370972 0x162412b86370116) (w 0x17b212bc33d01c2 0x1d54323808b0972 0x1994306833d04ae 0xbdc125425784da))))) (q (q (q (q (w 0x1834051874104fe 0x1b5c31b427f8cca 0xdec186826504fe 0xacc15a824d04ae) (w 0x15c02c85d50c4a 0x14c07380e10aae 0x191c3a0832c84af 0xcda13fc33d069a)) (q (w 0x31a16ec3350f7e 0x148a179c08f05e6 0x2054112409d813a 0x17b40c983230116) (w 0x162407380cb043e 0x97c1ba40cb81c2 0xa3c3fc419384c6 0xbca10fc6650c1a))) (q (q (w 0xc4404f879f00e6 0x64c10f84af011e 0x19fc221827f0c6e 0x39c2ab86630c16) (w 0x3942b680e10b12 0x118c23486e908ca 0x95c06b846b09ae 0xc4404f421f8caa)) (q (w 0x31c0398637013f 0x155c039c347011e 0x15b4070858901ce 0x118c234846501ca) (w 0x98e12b80d708d6 0xb54151875b0c6d 0x198c3058473098e 0x95c06b846d0986)))) (q (q (q (w 0x98e32a821f04c6 0x19da13fc1930c6d 0x32c3e18137076a 0xcb4323841b0956) (w 0xa6414b82bd0c4a 0x87c13f8263052a 0x11a423286e90a02 0x39c2ab825701ae)) (q (w 0x11442e540cb8caa 0x1adc08a846b0922 0x22c31b86710baa 0x87e070870b0146) (w 0x11e4014808f013d 0x27e26284c9088a 0x195412b821f0195 0x195412b821e8197))) (q (q (w 0xaac18884cc843f 0x45c00f42638dae 0xdf4090401f8052 0xb84239827d09f6) (w 0x18dc36b82ab0622 0x182c16182a50cfa 0x15b407385570cc6 0x13dc065829101ca)) (q (w 0x95c10f80d708d6 0x1ea2014c6710caa 0x121404f844305c6 0x61431b819305aa) (w 0x198c2d9860b0052 0x3842c480e70aae 0x32c14880e50ada 0x11ac23184690dd2)))))))) (q (q (q (q (q (q (q (w 0x195412b821f01ae 0xb0c03984788053 0x11942c486630c16 0x35c235846308d2) (w 0x9fc16a407384ae 0x12f422184c500e6 0x39c2ab84bf08fe 0xa44072856d01c2)) (q (w 0x195412b821f0196 0xbcc188879e80e7 0x182c31b81930432 0xa44072856d0cc6) (w 0x135c23484650196 0x95c10f80d708d6 0x162403980290092 0x1954073855701c2))) (q (q (w 0x4841fb809c813f 0x11cc19e84fb018e 0xaac186831106f6 0x198c30582630dae) (w 0x11ac27b846908ca 0x18dc024800101ae 0x27c1618275054a 0xa44072856d0ce2)) (q (w 0xa40658257043e 0x155c070858900e6 0xeda000c65501ce 0x2dc2f640298a32) (w 0x2a43ba40738c8e 0x1aac08a8488813b 0x2002065c1c3013f 0x842090c22503da)))) (q (q (q (w 0x1b1c41f415d82ba 0x1aba0c2c1c30e02 0xbc41744193887a 0x19f210cc3090616) (w 0x95e21e821f845a 0x3405c84f10515 0x6a40d784e884c7 0x9d607385588353)) (q (w 0x1bda13ec0570d75 0x1bec328427f80ae 0xa5e1c4861a8523 0x195201dc29f0075) (w 0x1a0c13f42998b06 0x1c4c2f9429f8aa2 0xaae1268366854b 0x1bca012c02507e9))) (q (q (w 0x83c10986dd019a 0xb0e05d8540857b 0x1b1410282170a29 0x95c34042d58e52) (w 0x9f6054827c84af 0x1f5a171c3e70cf1 0xe9c0cf42f386a6 0x9042038350833f)) (q (w 0xc461c8846e85ef 0xbda18cc43f0e4d 0xa8414e42498492 0xa860ff8832853b) (w 0x96a17bc36b07bd 0x3b40a4425b8e26 0xd1e21f878c8293 0x201a168c22b05a1))))) (q (q (q (q (w 0x8f4124422b8456 0x92622a80d6847b 0x209a1a8c6e70dfd 0x10f42c443538b62) (w 0x2a412443678b1a 0x1b74144424980ca 0xcac3b680d68513 0x284071802a8657)) (q (w 0x45403284908057 0x71a050c3830b3a 0xdd60f581e903a2 0x15421c8c0650c49) (w 0x174c19d43a7885a 0x7543f843d38672 0xeec18883c087bf 0xcbc35283048817))) (q (q (w 0x11a423586e909ae 0x3cc1d5430585c2 0x11642b942398472 0x39c0cb804107de) (w 0xcf4170816f031e 0x1f34020432f89b2 0x63c0d381970a9e 0xd3419784438c86)) (q (w 0xfbc2f7432f89b2 0x138c19680ad08ab 0x1fcc0cc836c88af 0xa8c13984570986) (w 0x192433e833d02de 0x13641af858b069a 0x66429c86268333 0x19e426c834d06b6)))) (q (q (q (w 0x99c1d2832f0ce6 0x136407f823906ae 0x10820ccc0d3020e 0x17742bd823985c2) (w 0x10740cc42738c32 0x20d20ccc17302de 0xcb427381a708e2 0xcbe324858b015a)) (q (w 0x156413683bf05c5 0x65c2eb81a7065e 0x192419e816f031e 0x5cc26c835f069a) (w 0x1d82171c16f08aa 0x103c21942398472 0x1354185432f82e6 0x93422182e1050e))) (q (q (w 0x7fc11c82730a72 0x15fc1f385868473 0x100420e82390a82 0x65c020832f0832) (w 0x5bc0c780f3034e 0x6641ad835f067a 0x13641a6817305c6 0x6661f7857682e7)) (q (w 0xcaa11cc16f07dd 0x151c02080ab00ae 0x8e419e81a7032e 0x13641af819905c2) (w 0xfbc2f0419982de 0x5bc17181730332 0x5ce06984d9069a 0x66605580b70aed)))))) (q (q (q (q (q (w 0x3520d3c5b11051 0x114409042398692 0x1d142e4412188d6 0x1b4438042738e52) (w 0xe5c3d983fc850f 0x8c1b342e385c2 0x101405b83048657 0x1dd43d98704860b)) (q (w 0xc741908280865f 0x49408f83988503 0x17ac1be85e8863b 0xdb6380858a8693) (w 0x195432982910a89 0x199c1fc862e8523 0xe5e1c583850c7e 0x202a1ccc0570aad))) (q (q (w 0x1ac1e543f9887e 0x6842af406b800a 0x5543ff82348797 0x14bc3ee8638846b) (w 0x85220ec6570f2a 0x175c0ca8213026e 0x1bd2210c559010a 0x6a430144438f2a)) (q (w 0x108433e86f90392 0x175c2ac8057036e 0x108608a86728353 0x1156235845103d6) (w 0x192419b833d0839 0x195c3ca81f9099e 0x38c07380df0b16 0x6a604280890352)))) (q (q (q (w 0x149220ec4550bad 0x8940c7843b0842 0x6a40e681db0bae 0x15c13a86568353) (w 0x10740d480d90f2a 0x3520d4c1b70bae 0x6a405181b7083a 0x9d622a80d48353)) (q (w 0x156420ec1950429 0x195c107813701ce 0x19f40d486f50f2a 0x6a40ae44558bae) (w 0x195c3ca815c88af 0x115402b855901ce 0x195a0aec1a90bae 0x6bc1d441a981ce))) (q (q (w 0x195c07982568753 0x57422b84558f2a 0x115e116865682bb 0x5cc11281ed09fd) (w 0x1d642c580ad02b6 0x19a421b835b06be 0x45425585ef0c22 0x2b62eb815d0ce6)) (q (w 0x39c0c7827f0ab1 0x7dc2744463844a 0x2b41eb846303f6 0x2b62eb8673022a) (w 0x39c2ac81950491 0x15640ca83e68493 0x19f4056867901ce 0x1e5432b825708aa))))) (q (q (q (q (w 0x19240ae85ef0bae 0x19240ae85ef0186 0x175c0328442815b 0xe5409f827487cf) (w 0x1564333860f0492 0x1d7423686c10152 0x39c02d80e10b16 0x5fc13e405b8546)) (q (w 0x5fe3ae846d0d82 0xf9c32b805b043d 0x16e0ae85ef0bae 0x19e40a084210301) (w 0x12ac0e9421f80ae 0x36423686c1043e 0x5742f785d700ae 0x16e056805b0c4e))) (q (q (w 0x1432056c7950351 0x6a629b86f50a0a 0x7e438080df0b15 0x17bc02d8559015a) (w 0x2c43ba405b82ba 0x1f4c15e832282bb 0x117c07441f982aa 0x60c11284ad03ea)) (q (w 0x16c0ab82b300da 0x8943a187ba80db 0x1eac03681a108ba 0x1b602d84ab0782) (w 0x189c3f980e7017d 0x195a036c67d00da 0x28c3ba80e10f2a 0x1b603683550672)))) (q (q (q (w 0x10240fb83810fe9 0x1fec3ac84e901ce 0x184433487950cae 0x192405b877500b6) (w 0xeec1ea87ab00da 0x79a036c4ab00b6 0x10ec24e87750402 0x1e5412b8656817f)) (q (w 0x17bc2c5809d02af 0x62c01282b4813b 0x276070809c804b 0x16c0d1874b0905) (w 0x106c0ab877483eb 0x1a0210fc6b10403 0x65c27482010812 0x13a4406805b033a))) (q (q (w 0x1a0402d819d032e 0x1d2a124c21f0402 0x195c02d8483043e 0x192419e84b884eb) (w 0x1b43b3843504da 0x1b84380406d8812 0x924036827484fb 0x16c0cb819d09d2)) (q (w 0x1b610f82010d02 0x137c11281ed017d 0x117c32440bf80da 0x12b401c826d04ee) (w 0x150c077804b00a6 0x45c08886790316 0x7a40a7814d021a 0x1fec0f6834b04f6))))))) (q (q (q (q (q (q (w 0x86c10b81c1044a 0x1b1422882090416 0x1c04234846b08da 0x195c07085590b16) (w 0x16dc05f8795015a 0x16c33486670c1e 0x19cc03682010d02 0x1e540b686568073)) (q (w 0x12e33e86e10d5e 0x1e5432b80e106d9 0x87c01c804b0eea 0x12e0a583ee8073) (w 0x1540c5810d06e9 0x183c37a8053005e 0x1b629a845100b6 0xb4c31387e90ab1))) (q (q (w 0x82056c05b058a 0x1ea05fc05b0cd2 0x3fc09580df0076 0x1a4159818b00a2) (w 0x19f416280ad0c4e 0x7d402d8559017e 0xb4c010867c8077 0x7d402d86690076)) (q (w 0x8404e86568043 0x195c045805a8077 0x2a403640518042 0x8422b40698eea) (w 0x64c37084ce80f7 0x1d542c586810c92 0x19a41bd835d06ae 0x19f401086570c22)))) (q (q (q (w 0xde432b40ad80f6 0xaca05fc0ad0042 0x2ac02986490b82 0x1dfc3ba86f50c4e) (w 0x8432b866902ae 0x55e15f84e88257 0x16c034819d032e 0x93c12a814480d3)) (q (w 0x1b5c01c826d0dd2 0x11d41a9825b08d2 0xa3c17985ef0c92 0x1d6431c80510fea) (w 0x15642c5812b00d2 0x199c2db80e701c2 0x19e433986110cd2 0x2fc056830d00f6))) (q (q (w 0x1e4a028c0210cae 0x51c0d4407b8346 0xbc05280550c4e 0x35411086f50efe) (w 0x15642c581ff0ea6 0x39c070809d067a 0x14a40bb860f06f6 0xf1421d8471084a)) (q (w 0x19e402d807b0cfa 0x8432b80510d02 0x195c028823f0eb2 0x1ee33486110042) (w 0xd342c584cf0c91 0x2b6010865706be 0x3842ac80690b15 0x8432b807b01ce))))) (q (q (q (q (w 0x10ec238807b015a 0x18e400f82d880d3 0xab4159824d00a6 0x189c136827704e2) (w 0x8e4374877b065a 0x133c055846908d6 0x199c2db80e70ab2 0x97433980210cae)) (q (w 0x18e429c878e803f 0xdec26b830d04ca 0x7c267833d08d6 0x3842c58679064a) (w 0x195c11f80e50ade 0xc841bd401f8042 0x95c00f8649069a 0x14403480210cae))) (q (q (w 0x16c11a809c803f 0x14625580210cae 0x14425581f900b5 0xb1c3244069803e) (w 0x4dc19e834d0782 0x1ba43ac803906f6 0x162c38080a908d2 0x14403485ef01c2)) (q (w 0x8432b86110cd2 0x1a611f801f0956 0x99c1bd82b50845 0x1cf435f87c10306) (w 0xea413d407b8862 0x554120823f0346 0x19a4034807b0076 0x12ac01086570c22)))) (q (q (q (w 0x352034c05b003e 0xec2ac81ff00da 0x68c010865701ce 0xee21d847100b6) (w 0x162a036c5ff0ff1 0xda407085ef0f22 0x1ee010865700b6 0x18e403d819d02ad)) (q (w 0x184433487ab06ae 0x8432b84ab00b6 0x1ec01d805080f7 0x1a400f843b08e2) (w 0x1461ab806c8077 0x195c07080a90b15 0x5542f780390042 0xec12b8051026e))) (q (q (w 0x1844334801f00d2 0x12ac010865700b6 0x861f6812c803f 0x11e40df82df07fd) (w 0x874284850b088a 0x5ac09183e9079e 0x173c1308031003a 0x10ec24785210302)) (q (w 0x1c5c39485370d36 0xe61be80290526 0x6e201dc0ab0acd 0x12ac0fc40518282) (w 0xd4420481a307ba 0x12e0258369033a 0x10422085d9053d 0xe64365872280b7)))))) (q (q (q (q (q (w 0x1af202dc04100b6 0x5bc1128069881e 0x10742a7406d87de 0x16c171407b8c8e) (w 0xd54108807b036e 0xcf400f80e9019a 0xaac03d405b8082 0x9b402d834d04d6)) (q (w 0x3cc06983bb0d46 0x104255833d003e 0x4cc21784010096 0x1f540d681370262) (w 0x1b9c191806d06a2 0x340e6405b8812 0xc8c02d832702be 0x16e036804b0812))) (q (q (w 0x1bc1bc842b0abd 0x1c00a81ad0832 0x1f54097813302b2 0x1b9c1a88323039a) (w 0x1b402d83dd0096 0x9c050409d81e6 0xf4c159830304b2 0x4dc1dc8159041a)) (q (w 0xaf41e04027812a 0x1dc03c811b004e 0x89441280e701be 0x27408081db0392) (w 0x10cc02580410956 0x3cc036805b07ba 0xc040408092804f 0x1e60fb81e080ef)))) (q (q (q (w 0x6b420c837901d1 0xd443ea812f0266 0x844066807700f2 0x9e036805b004e) (w 0x16e32384410c79 0x1de14c83150f89 0x155a03cc2150aa1 0x1ec10a853f0636)) (q (w 0x24e206837a8103 0x4dc21a808100f2 0x3cc02082bf0646 0x34c19383b90572) (w 0x10d420384370096 0x1f540d6818f0646 0x1b401382bf06a2 0x3443fc80e88103))) (q (q (w 0x20c0af83d5009e 0x14f41068015001a 0xc8c3ea81ad0102 0x10d421b82bf06a2) (w 0x1b402586e7004e 0x13e38d86f8804f 0x20e2040c33d0471 0x10c34687250772)) (q (w 0x1062021c8150646 0xee419a8083885e 0xa7439282ed063e 0x20543738323047a) (w 0x12c07181b50266 0x1b401385db044a 0x14003800b0e8e 0x39411280dd0086))))) (q (w 0x12c03685db01c6 0x14f2021c0f3004e 0xc0c1254095810a 0xeec35183310536) (w 0x10cc17f8095064e 0x3743738043086e 0x9c025806d01ca 0x438956)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,131950053294176),(1,1582191371073917348503010435743750),(4,981883686357368922),(7,1026919682631073931),(9,1026919682631073939),(11,107212048482320),(15,114),(16,1085497817961980074),(17,1974497),(18,1085481321462358158),(19,16980074648),(20,576519582752784426),(21,534850550051423518200377278598),(28,11693395901397533929811390012770551132068507861026),(29,981868283596857368),(31,7600851288121295372422),(32,1425454),(33,16980074651),(34,1974447),(35,1053962721006289067),(37,16980074671),(39,102808095645710),(40,2596457946619690480110059634679842),(45,1080987070502019162),(51,837768498281513018),(52,139100637470891),(53,113812004266123),(54,16980074669),(56,9298239976027773534337),(57,1080983769819512859),(59,72543814002849087069298775),(60,8264789916148000219178),(61,8855419019270228926506),(64,121502142447642),(65,9335119981966901575864),(67,120960977551507),(69,123707608916097),(70,15089733908563463725062),(73,16443515100),(75,8707921672962785788108),(79,463898252631466026),(93,19193520145),(96,119859250954395),(97,8590680123),(101,4243215040153630662698),(105,86),(106,2342938),(107,19193348110),(108,2342926),(109,132506990272657),(119,247607957310045204831870730246),(121,2072817),(122,873792345753075846),(123,873796743799586950),(124,124804368777350),(125,14905419600110310195234),(126,873797843311214726),(133,1026919682631098536),(140,10847144907794660253702),(142,11275657350),(144,157791730688059),(147,96218677100678),(154,4722852930459380867114),(159,30225580726323877744304167),(161,2170465435547780508135207559380998),(164,262473513392659557448776220682),(168,1085496717980688557),(169,123314123386405014953541657),(173,8707921672960638042284),(174,8590680083),(176,1053956124741828779),(178,1135039059909247105),(180,1139544862251368625),(185,1139534415279825069),(189,16174686254),(191,2028404386283890336000933097512974),(194,68727194738717),(200,123314123386405015691821122),(204,102265051111451),(207,16174669993),(210,1085463728604979342),(211,119859250954267),(212,932315498858504234),(216,16174620817),(227,282270278373146871828672757766),(229,12483723443),(230,12081062034),(233,8670987648569691291822),(241,1085492866602901675),(242,2332754435331308178302276473389103),(258,112443752373284640605503538),(266,26391433527313),(268,103375628089504463476801554),(275,2801731),(276,108816532138533191453835302),(277,2332724718724998253256490438705158),(278,16175079538),(282,9298240006267967332527),(283,1085491219953033423),(284,50583642456090),(285,14698537165),(286,16980336853),(297,139104328958133),(301,13893189832),(305,1053962723153895571),(308,468430990793441327),(311,68725987041368),(313,126039851738181534543962171),(316,576517383058546767),(317,96768768688296),(318,28790186013),(319,26391433494545),(320,8670996659068152176834),(323,63225878331421),(324,9335079442970366541992),(325,8634062630277010899082),(326,8634058125023820988550),(328,896344759624742161511382515786),(331,1008919574819373103),(334,15906595021),(336,72544182901655031775617067),(338,1597518),(343,113812742193227),(344,113813011087375),(353,1288115264998989852),(356,16174669994),(360,2028471242300489109506482273075206),(362,8458685869592918490303781568659485),(364,2028466291749516060052333485178886),(365,563013732679901244),(366,8117553796211801292946),(371,14351864159359312551942),(372,12470512453668838203410),(374,14228807826),(375,113812943519879),(378,503638508409663170661393010583121042931746),(379,1135039612953886941),(380,8634062628074497917066),(382,4722848400468722704410),(385,1008927827197239452),(386,7637470010506587332667),(387,576514084724989977),(388,188022394642502),(389,188022327492678),(392,130304208887976),(395,72846193360509345906360514),(396,1585335794821431325),(398,1612345298024603689),(401,12550832298),(403,1053945129088696492),(404,1558296054712647754),(405,1135030811625529372),(407,12550406200),(409,139104597450987),(419,68725987016733),(420,1053944575104409658),(421,1026922431678636204),(424,1139513522142937256),(428,26391433527310),(433,15089733922307694616582),(434,19193929742),(435,1135039057962737692),(436,139100771713199),(437,1974501),(439,9298244509316899504322),(440,70374045990929),(443,1585337444088905816),(447,194620672491619),(449,80273610948710),(451,2028404386283927211470834052063238),(452,8590581807),(456,1080977167783157775),(458,1360149213027319825),(459,24832065637),(460,1080943082922696719),(465,96768768688143),(467,1288152648394735695),(469,131957033337000),(483,517961789863297053),(485,1080987069697106095),(488,1008905284121591904),(493,157242646298715),(494,1139544862251368620),(495,1000293334364073784938147889181),(496,1135039063399170220),(498,12765664862997775466522),(508,1053913238821748833),(510,576524531696025650),(513,1135039612953886923),(514,19193880635),(517,1058470170803470504),(520,1053956123936522411),(522,129205167055002),(530,3383424),(531,157235464757274),(534,19193782289),(540,8043708259924848934971),(541,3539072),(546,14351864145614343323654),(547,120410415939723),(548,14315123789751604543522),(549,14942159955973048975366),(550,15089733908562725388294),(551,15089887040847405711394),(552,3449143),(553,98967590600806),(556,50583642456123),(557,14499591230488700059682),(560,3350805),(562,3416349),(563,3383583),(568,3547423),(570,157244794028188),(571,247606446115881703097323814922),(573,102816686686381),(576,1612416766616059942),(579,3039519),(581,576517380306714638),(583,3547439),(584,25841342136334),(585,3383607),(587,1134986279256711183),(590,3547447),(592,3350841),(594,235851083300934),(595,4722884455657577725994),(597,227),(599,14942313105852063088706),(601,1080944184179867760),(602,810742502202245148),(603,1053941280395296874),(608,70374650470470),(613,1288115264999251996),(617,3383639),(619,3449175),(621,3514711),(624,1080987069697179706),(626,3514715),(630,120410080764043),(634,9298240005718076661856),(635,3449191),(636,1414193508939948058),(639,3758407706),(640,3416427),(641,12550750355),(642,3481963),(647,1482928),(649,47832514314266),(653,9298140877040802078813),(656,13208386729564038815782),(657,47832514314254),(662,13892640843),(663,70375254491224),(665,10552618597779973734479),(666,3440768),(667,3473536),(670,16443138194),(677,131955220938849),(686,702645111263797276),(687,131956429406352),(689,927825092632322126),(697,837748699420819503),(698,102816082509963),(711,8634085135073625366571),(712,8412728727938801418434),(714,981847947866824794),(720,98967590600790),(722,1080962878159519856),(724,8855446074956612452486),(726,12507189738243388162054),(728,119857236893723),(732,8855013677710841339946),(734,1135006073687965820),(735,1058470171944542378),(737,1630433370859986986),(738,8855274904080005603375),(743,576487143736950822),(749,1139513522478481561),(751,79167991635984),(763,1135030265225158734),(764,539769061058762446553242501160),(814,139103322177693),(822,16174743727),(835,563012083009732650),(836,1080987065535823951),(838,783720353071489158),(839,1008908577555570715),(840,119859250511899),(841,7158178969948368552070),(842,13893189647),(843,131951059845217),(844,9298212975316300472413),(845,3481959),(846,4722884455657577693222),(847,79171682689039),(848,113259361722383),(851,1008919575893254240),(853,1360143715536330794),(854,12550750235),(855,3506304),(857,702640709861343247),(858,13892698183),(859,19193847822),(860,1062978716488294539),(864,3481903),(866,3416379),(869,131948911910951),(870,107214867234971),(871,14765744323),(873,16980418780),(876,138554573062273),(878,139102986346675),(880,3514655),(882,1135020364117450849),(883,2072805),(884,3416411),(888,129207314800782),(890,1048590),(891,26391433494542),(892,3758505998),(894,1008926173768187931),(896,19193618461),(897,102265051201563),(898,8590393394),(899,927843788289327131),(901,1080966175620202523),(902,3449203),(903,132502963200105),(904,981863891188064346),(906,119852807610407),(907,3408000),(908,12550750259),(910,1135039061318140001),(911,1135037413930401964),(912,102816753819802),(914,1053939631262097546),(916,3416435),(917,1507377),(918,16174678185),(919,1630414672786972770),(920,927843788289736751),(921,16175136943),(922,8633913992245169733770),(923,1819518574713471015),(924,8855486591412219510928),(925,131955220553745),(927,981869388880363571),(928,1080983767806246939),(934,14698438810),(935,139103322202328),(936,1058466323049865370),(938,8412728729038447247554),(939,225206372802052134),(940,1026944424662892738),(945,1103507265045233832),(946,129207314800838),(947,139104597319899),(949,19193847834),(952,4612203985716957077578),(954,1048602),(955,13356005721448725102666),(956,130305752514731),(958,134702725243050),(960,76171182131347190535807180),(963,157242646298726),(964,66195846802871445708161179),(968,157236001726493),(971,56628070440974),(973,130307229155533),(975,188022394642514),(976,9298240005716868702286),(977,16175161517),(978,6862977020473640075402),(979,9298240006267967611082),(982,1914089222441812010),(984,12550619187),(987,1080983771161567322),(988,1540294300586934359),(990,16175136913),(993,9298240006267967594703),(995,8633918497494803005611),(996,1085463728873414798),(997,1666447868389384242),(998,56628070440977),(999,14564319434),(1004,1058466873409659027),(1005,1053965468308422745),(1007,12349464749),(1008,12549709851),(1009,96768767614991),(1013,9298240006267967209642),(1014,109412029908202684592807978),(1015,129207314800775),(1021,1433769),(1022,8670978641366073737294),(1024,170432020308024),(1025,113812541128848),(1026,113254932537383),(1028,13208386729564038815791),(1030,1139544862251368629),(1032,139103322202297),(1033,8855491099955487432747),(1034,1080963428250927248),(1035,927843781712404495),(1036,129207985717422),(1037,837755302261776400),(1038,837748699420811279),(1040,9298212957725321977899),(1041,128653128974352),(1045,113257281798241),(1047,581900130890490747562029564038),(1048,837753100084912186),(1051,86447494243329625943932975),(1053,1135020365459718232),(1056,8633913992243559088167),(1058,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x10416985df0ead 0x8440db8213026e 0x2541cc8358812b 0x1e410981370082) (w 0x84c09b818f0082 0x26417d802a80f3 0x11c00283610606 0x10cc19983d90e4a)) (q (w 0xa240ef81c903ba 0x84403c81af03c6 0x39407180430426 0x9c06e85db044a) (w 0x16373804b00da 0x1dd437a80a91039 0x163a013c6f50d66 0x10407988130882))) (q (q (w 0x15c07385548057 0x45417a801e8087 0x5e406b84690e52 0x4e4087844905ce) (w 0x197c09f811301da 0x11e02081410c0e 0x194c40983fb0459 0x11c21f843d083e)) (q (w 0x11a43628729040e 0x13cc173837f01ae 0x4e4076844f0892 0x454089810f02f2) (w 0x504303865f027e 0xfe2023c04103fe 0x8c329404b8882 0x11a036c6770096)))) (q (q (q (w 0x5fc37b86f903de 0x161c2aa82a10086 0x39407080e70ad6 0x17ac303865f02ee) (w 0xf8c21e867b000a 0x10e025865300da 0xac2f1843f1041 0xae021814102ee)) (q (w 0x11e2ad843d0aad 0x44c0e281bb0285 0x1b60f481e7021e 0x1e61e8843f0b79) (w 0x183204ac0050db1 0x204cc615087a 0x10f43354001887a 0x6543cb409d8cc6))) (q (q (w 0x402b867f0cea 0xdcc0028001808e 0x15ca050c09501ce 0xac07380ad8b8a) (w 0x28602181410142 0xae05080230055 0x19d2027c057009e 0x45405fc651087e)) (q (w 0x8c112818f0dee 0x28402781ed01e6 0x10fc2fe404f80ae 0x33607980230c26) (w 0x1932068c4d7044d 0x116a074c66b087e 0x49411484fb03a2 0x454404837d03d6))))) (q (q (q (q (w 0x3b400f806d0cea 0x3a41f180430276 0x10e05080f30046 0x6cc036c43f0aa1) (w 0x28406682250086 0x10e02784f708a2 0x10c0f6871903cd 0x10e09b802b08a2)) (q (w 0x352027c06d0ab5 0xac021846b0fc2 0x194a015c0a10046 0x27c05f40438096) (w 0xac079818f036e 0x1b61c987628097 0x11a025c0230095 0xac36c80e7042a))) (q (q (w 0x1c9204fc04b031e 0x94c191853d001a 0x94c0e540a182d2 0x27c02581770142) (w 0x76c00281ca8097 0x1be204fc04b044a 0x39c011804700ae 0xed412682ae8143)) (q (w 0xe7c1e180bf04d2 0x12643de83f30a0a 0x15c0f385f7009e 0x1b6437c805300ca) (w 0xe7c35a839a8203 0x2840808042821f 0x27c025822503da 0x19c2025c02b036e)))) (q (q (q (w 0xcda04fc675087a 0x10fc2f840a1869a 0xc4419141018bc6 0x104c0f283f10202) (w 0x7c06681ed03ee 0x10c1f1872d044a 0x2ec02740cd81d2 0x6cc355848d0dc2)) (q (w 0x2fc01580cd031e 0x5dc19340bb8046 0x2ee07980ba819b 0x178a074c7c7041d) (w 0x1602089c5ed0882 0x19da08dc5890882 0x1242091c67b087a 0x10f432341258056))) (q (q (w 0x4b61fb801e8257 0x4be2d2844107a1 0x5f42ef81950d95 0x15c02341318302) (w 0x15442208398808f 0x1104338413980ae 0x44c065813b8ca2 0x2ec00f818f0056)) (q (w 0x4fe0bb804b01d2 0xac2b980cb0d3d 0x12c074801f031e 0x63c015835902ee) (w 0x12a2025c13f01ce 0x3a6054820b04fa 0x16142a081950195 0xac0e180e90b12)))))) (q (q (q (q (q (w 0x32e07080e70176 0xac2a385c50429 0x7c07380cb0176 0x48420240cb800a) (w 0x1b14054820a827f 0x5160e18801092a 0x4e608d80df0271 0x7c0e181450df2)) (q (w 0x7b406580050226 0x2ec015804b044a 0x49408a809e8057 0xac36c80e7008e) (w 0x41c038402b8176 0x17c2023c1090206 0x192a025c5ed087a 0x121c38040bb8256))) (q (q (w 0xe2c1c280cb87f6 0x7b429141258386 0x404984348257 0x24e07383730046) (w 0x4ac20c87390449 0xde404b83d7085e 0x1a84049835b069a 0xac25580d302ee)) (q (w 0x14056801f0386 0x39c01183730002 0x56c09980828127 0x88c0b981b506f6) (w 0xac0bb802301ce 0x20c09084748107 0x24c401828103a6 0x5dc40c84ab003e)))) (q (q (q (w 0x14056802b01c2 0x39c01183730002 0x85c0de82068003 0x7ec0fb80788107) (w 0x6cc13f804e80f3 0x2fc08a8225031e 0x1e8c00080f300f2 0x204139402b8056)) (q (w 0x101423480b705c2 0x1adc3808138809f 0xac36c80050226 0x126c37080d30002) (w 0x44c00f81c303d6 0x401586d9000a 0x4015813b022a 0xebc1f286328003))) (q (q (w 0x113c28f82d506fa 0x86c04186e9024a 0x1b1410580ed09f2 0x200408f80ab08d2) (w 0x11d4235845103d6 0x70c062832503fe 0xc343dc80d28057 0x20e07982528103)) (q (w 0xac041835100cd 0x7c0cb87fb0836 0x12d2015c0010082 0x1043fd80830cba) (w 0x101403340838002 0x1426e847104a6 0x1fec01580830102 0x104079801f032e))))) (q (q (q (q (w 0x94c25b402b8002 0x1040cb87fb0056 0x4ba015c0f30002 0x1040cb87fb04a6) (w 0xae079802b0002 0x10409f83690225 0xac00f80f30002 0x19c03481868103)) (q (w 0xf6c27f8121021a 0x7c0fb81ed0ff6 0x38411283690332 0x4020802b0102) (w 0x178409087008057 0xda400f88110afe 0x104070802b032e 0x105c3a740698002))) (q (q (w 0x1fec03483dd0012 0x10407982530056 0x1ca43e540698002 0x7c23480a10386) (w 0x243808401017a 0x19c1ee800f0026 0x1a43ef8351096a 0x1fec373825301c2)) (q (w 0x4020802b01e6 0x1c04090801e801f 0x94c09781970226 0x3c00080410ff6) (w 0xe8c37c406981e6 0x10dc00f81710386 0x44c034811b06aa 0x65c3ef81ed012a)))) (q (q (q (w 0x3c02d8253025e 0x402087fb0056 0x88c1a5400f81e6 0xae37380010082) (w 0x19c027c04f01a5 0x7c3fd83510012 0x8e2004c0010082 0x31a033c2e1034e)) (q (w 0x5242fc802d011e 0x82c27c8167059e 0x11a40f884650d8a 0x1cfc2d88791078e) (w 0x191c2a785670afe 0xeb403385e10c7e 0x104112801f0342 0x30400780f30002))) (q (q (w 0x1420c83ab04ba 0x394070837901a6 0x3cc00080410ff6 0x7a016c435067a) (w 0x44c079805b009e 0x73c204802d000a 0x2601580f30012 0xb62df81830de1)) (q (w 0x402081a10a96 0xb4353404f8956 0x1d9c255804f0caa 0x10411281a10812) (w 0x3c079802b0002 0xbb416e402b8012 0xd4400980e1069a 0x2411e802b025e))))))) (q (q (q (q (q (q (w 0x402080f30ff6 0xa6c02640098dce 0xefc21b80cf00ea 0xf5c0c481750d72) (w 0x3c0048197029e 0x19b2004c0010082 0xb24020400f83da 0x7ec13d40138002)) (q (w 0xae11280010082 0x4c00480e10db1 0xc1411d80ba805b 0x22c02581851076) (w 0x1b64186875901a6 0xb41b380470132 0x4020802b0342 0x11e00f80090026))) (q (q (w 0x12c1be81c30195 0x10043f5877d0246 0x65c03881650832 0x4020802b033a) (w 0x4c04f802d06ce 0x11c255801f0012 0xdf41de867a808f 0x86c227851f040a)) (q (w 0x444362872909f2 0xa1c0c2846901d6 0x2740e187010152 0xb41b38071039e) (w 0xf84255801f013e 0x67402383ab047e 0x4020802b032e 0x12a015c0090026)))) (q (q (q (w 0x1b64015802d8116 0x4c00080410012 0x4dc0e180e88027 0xcac00f802d0026) (w 0x402086d901c2 0x45c077402b8012 0x4343d2402d8222 0x1be434d80530a42)) (q (w 0x53440081c30932 0x53c021814b0202 0x2fc1f8839f03da 0x4c33681a302e2) (w 0x2401180010082 0x892009c02b003e 0x68c004801300f2 0xac01180010082))) (q (q (w 0x17ca004c6f50003 0x41bb401380ca 0xae00083ea8047 0x14ba021c0010851) (w 0x438240478002 0x13600084c08097 0x10ea027c0010849 0x429a405b8002)) (q (w 0x1a6000871680cf 0x14da038c0010d5d 0x43ba40758002 0x206000869c80f3) (w 0x173a041c001094d 0x41c4408b8002 0x24e0008306811f 0x30a04ac0010e61))))) (q (q (q (q (w 0x424540978002 0x27600084388133 0xdc204fc0010b71 0x413c40ad8002) (w 0xa600080288177 0xa5a05ec0010269 0x41fe40bf8002 0x30e000832e8183)) (q (w 0x6a2062c00105f9 0x40ae40cb8002 0xe60008038819f 0x9a028c00100a1) (w 0x70c02540018002 0x1d41be87ac804f 0x3a6310862301cb 0x141405e85950765))) (q (q (w 0x2042f440bd80ea 0x20242f440ef8bd6 0x70c06241018bd6 0x44609b8028818b) (w 0x44e3dc84d700cd 0x3fe07f814b04f5 0x1c208dc5630c35 0x30c2f34121894a)) (q (w 0xe3c20c81ed004e 0x1902013c01f0726 0xd3436940c38226 0xec4136825a8247) (w 0x199433083c506fa 0x140430f836b0f02 0x48c2de80690176 0x34c013830d0186)))) (q (q (q (w 0xe34084801f08a6 0x91c08381030486 0x30e1e280e4804f 0x187c3c087710c81) (w 0xe34205826d058a 0x16f4013864f048e 0x41c08181090dce 0x96c30f41238cca)) (q (w 0xdf43bb826d058a 0x90c33281230cc2 0x114c2de80270c9e 0x1b9c03485010b42) (w 0xdac08381030212 0x6543e64027803e 0x1b341a786ce8207 0x4260d38078820f))) (q (q (w 0x1d62091c0270495 0x9c2c84125804e 0x42e013810a8257 0xd2a097c0270ea9) (w 0x9c18b4133804e 0xb601681e8804f 0xb2012c1a30049 0x12c03c84510166)) (q (w 0x194407f85e300ce 0x4cc0b1864d0bfa 0xb633681a303da 0x88c07f82230265) (w 0x106209cc225026b 0x11dc16d84010f9e 0xa44061826d006e 0x157c1cf83a1003e)))))) (q (q (q (q (q (w 0x193432c84f50056 0x14440e7865103fe 0x19540348501009e 0x6841e880050ca6) (w 0x1f7c09c818f033a 0xae0168177026a 0x4343ef81610319 0x70c40081eb03da)) (q (w 0x186c029806708a2 0x37c03886e1074e 0x1e400480a90b02 0x862016c02b0bc6) (w 0xd8c268802d0d6a 0x15441d380550c36 0x2bc029858101be 0x2437084db0152))) (q (q (w 0x34c0388079012e 0xac2f185fd0b4e 0x1fc2d682e88057 0x94405d812105e2) (w 0x2403c802f00c6 0x1de41d2825a805b 0x68c1f983f504f6 0x3440334037833e)) (q (w 0x1fe36e81cc809f 0x9bc023851b0cfd 0xdf4088407780ee 0x1e204bc01f0a06) (w 0xaa402640bb8146 0x114436581ea81a3 0x4460db804100ce 0x89429981a10d11)))) (q (q (q (w 0x44431280710dc2 0xe1a088c1cb03b6 0x7ac06b831d022e 0x49c0f381cf00a6) (w 0x6dc33185b30396 0x17b409e813706fa 0x1d434d80710dc2 0x204c020806708a2)) (q (w 0xcec13686710106 0x35e02787510cee 0x7ac39b81170895 0x35a093c04f03ce) (w 0x2ec044801f000e 0x25c33840d78222 0x9b405d87510cee 0x22405d80d70676))) (q (q (w 0x1b841c886b6812f 0xa2c0aa804100e2 0x84c05d8089001a 0x18dc06b80970176) (w 0x19da006c0bb0422 0x13c0a1408986fa 0x35e027844a812f 0x12ba088c04f0899)) (q (w 0x13c2224135809e 0x236027808c8273 0x54a09dc04f038d 0x13c0c8413f809e) (w 0xe02780028287 0x14201cc04f0071 0x13c0164051809e 0x12e0db804a805b))))) (q (q (q (q (w 0x442027c1ff0139 0xf4223409d80c2 0x15440818650807b 0x48406941038caa) (w 0xcec16b82ad049a 0x20ba01ec03d050a 0xf407c803d0fb2 0xa541684087810e)) (q (w 0xbc00e80f984be 0x1b841b2876b008e 0x51603884db0f3e 0x1122068c0d10011) (w 0xa0c04341398272 0xe407240878fde 0x26400980408073 0xac404c40138082))) (q (q (w 0xe0c11781370026 0x4e07a82310082 0x8920a3c2a501e9 0x6840c5811d0252) (w 0x51c02c854900a6 0x1d32009c0f50026 0x4c00440f5820e 0x41e06e85868027)) (q (w 0x1434c82390156 0x18d4322801f05c2 0x11641a08106823b 0x7c170811d0bd6) (w 0x41a08ec6350c8a 0x4a62f580790152 0x322021c1d90085 0x47c0f981d703aa)))) (q (q (q (w 0x11a4232851303d6 0x3263b5846b08a2 0x24406380491045 0x3240e281bb0222) (w 0x26c2d784610942 0x1263b5846908ca 0x1a4a048c2cd1045 0x84410783270172)) (q (w 0x32400c81b708f6 0x4d40a1849f0092 0xc4c18781fd0122 0x3742c38319068a) (w 0x197c3b5846709d6 0x47431a809b0c12 0x12609480050cf6 0x124c35b801b03d5))) (q (q (w 0xf7c02140b988ce 0x79c0f5811f03e6 0x31e02a88228087 0x24422881350085) (w 0x14a406386b708d6 0x161c04687b10172 0x16bc187831301ba 0x19ec31a809b0cbe)) (q (w 0x1240518129000a 0x7408840438942 0x1e7c184802f05ca 0x13ac23884d30d6e) (w 0x16bc021802309de 0x50a011c0490c6a 0x197c01180470122 0xd1408340238c6a)))))))) (q (q (q (q (q (q (q (w 0x4a4002867b0046 0xdcc3ed4023803e 0x21040f540238046 0x16c004849d00a6) (w 0x1260a2804c8087 0x18d4011865f0b5e 0x6c00e80808047 0xcc01a80288103)) (q (w 0xd60a580408067 0x102048c3550b01 0x12431e409b882a 0x12608985a30c7e) (w 0x11c30e859b01f1 0x24017801d01a2 0x1c426d879f00f2 0x740014047809a))) (q (q (w 0x46406b847c803b 0x2e6347863c809b 0x3fa001c2d30005 0xb2c11540c78336) (w 0x2f605e80e88193 0x34609e83cd0765 0x28605088450b01 0x102048c34d0121)) (q (w 0x18c06c40db81b6 0xb0415d82d881b3 0x3fe3d3833881f3 0x3c42d786870b75) (w 0x2bc00140f181da 0x39c0274107805e 0x47c075804c809f 0x2560708094809b)))) (q (q (q (w 0x7aa088c02b0081 0x70c40080af009a 0x44e07081a6809b 0x194a08cc4010181) (w 0xd5421b40238046 0xe5406f8552823b 0x2a436581150b0a 0x5040e180c503d6)) (q (w 0x123c03384510046 0x1c540f5411f80b6 0x4742e183388253 0x47c00f411d86aa) (w 0x4f4072411f8082 0xdf41fd87370792 0x7ac00d80d7009a 0x5dc07880091002))) (q (q (w 0x2cc033870d08a2 0xfea00dc1c3015e 0x19fc1be80d1024e 0x70c00d86710b66) (w 0x1404033870d08a2 0x7c05780b300d2 0x6e03c811f0046 0x13638180df0d2d)) (q (w 0x9b41db813d024d 0xb5c422833b0ae2 0x70c1be83ff07f6 0x1404033870d08a2) (w 0xb408340d180d2 0x4b409040f1816e 0x45c12a81eb073a 0x41e03384f708a2))))) (q (q (q (q (w 0x45e076811d0ae1 0x34c35b810701e1 0x2cc03886e101a2 0x28c0548117015e) (w 0x7a057c0690a02 0xb5c21a84010182 0x47442283550406 0x5dc02680af0e16)) (q (w 0x13605180690a02 0x1cc0d380df0e21 0x1e405b804d00e7 0x47c01580230036) (w 0x3fc141882a8037 0xae33880a30956 0x13621a82d70231 0x70c0158355108a))) (q (q (w 0x1a4438180a3003e 0x62a015c01b0ca2 0x14c08686f10796 0x19c228800903d6) (w 0x2dc039801b0386 0x37c3534073803e 0x195405180ff0506 0x282057c0a90b02)) (q (w 0x70c0578091009a 0x13605480a30956 0x1adc01680530ff9 0x1c4370804d01a6) (w 0x6c03985a70172 0xae03c802b016e 0x136047880503d5 0x1144020801b03a6)))) (q (q (q (w 0x70c255802b00ce 0x10405b81288037 0x1e40e1806708a2 0x6e00f802b0036) (w 0x3e086800f03d1 0x39200dc0450035 0x3c0d2402b8e1e 0x19c004845100a6)) (q (w 0x14408e8674801f 0x1c5408a865b0e06 0x28c05b81eb01d6 0x11440a080c50386) (w 0x7c034850100ce 0x116011801b0082 0x114400487e303d5 0x74c38a405180ce))) (q (q (w 0x1144020804d03d6 0x70c25580b700ce 0x7c00d804500f2 0xa022c4e10037) (w 0x164c01e8043038a 0x2041a4803302ee 0xa8c2f485eb0012 0x17840678002809b)) (q (w 0x20402282a3009a 0x164c1a480330012 0x17b42f585e30bd2 0x1e400f81770036) (w 0xce06180388007 0x1840e281bb012d 0x19c228800903d6 0x40407783a10066)))))) (q (q (q (q (q (w 0x13dc2f585930bca 0xce2f4811500ce 0x17401cc1d10275 0x240f581e900c2) (w 0x454019804580f2 0x11442f480030082 0xe00d85ed00ce 0x11442f481150089)) (q (w 0x7a2019c01b00ce 0x151c08680550072 0x14c017800f0316 0x68c03c800900a2) (w 0x19c22880330082 0x151a007c0030036 0x40402b839f0f7a 0x4dc01585208067))) (q (q (w 0x68c0c58189021a 0x2402980330082 0x13dc2f585e9001e 0xe001801b00ce) (w 0x178c16980e30a8d 0x34a007c01b0bda 0x178c00785610126 0x14c00186f10bc2)) (q (w 0x6c270801b0012 0x2402980248007 0x20c43cf400f8006 0x7c4114812d01a6) (w 0x35c07184fd0ac2 0x177421680d90a8e 0x71408681e9001e 0x164c0d180510316)))) (q (q (q (w 0xf8c00f85e30bd2 0x1c426d86e10006 0x14c03384f708a2 0x6c03c8009005e) (w 0x151c08787bc801f 0x10408a881700ae 0x13dc0048053001e 0xc00d85e900ce)) (q (w 0x1bc407084748007 0x1b84001800900a6 0x39c2a3400f80e2 0x962ee842d0037) (w 0xc03886e1001e 0x1d3c3cd8780801f 0x3d409582830776 0xae25580030506))) (q (q (w 0xce03c81130005 0x132c2bd402b8056 0x70c02881a101c2 0x1e405480710dc2) (w 0xc04a80410073 0x15ec2b8802c808b 0x2a406980e10f0e 0xc9403880790dc2)) (q (w 0xa016c0450006 0x3c015802d009e 0xae0708002801f 0x39c133873300dd) (w 0x1bc43b28087025e 0x6a022c03d0fde 0x1142ee800900b2 0xb4007800301ea))))) (q (q (q (q (w 0xc00780f5008a 0x6e3368040801f 0x1cba007c00f0065 0x93407d82b70792) (w 0x4ec1a480ef063a 0x39c2a3805501ae 0x1cd408681e903a2 0x2403e80a700a6)) (q (w 0x127401e804300f2 0x140403384f700b6 0x164c2f2800300d2 0x9400785eb0bd2) (w 0x1b842f6802b0aee 0x7a012c00300e2 0xf400780430386 0xe400f400f804a))) (q (q (w 0x3e00780250006 0xc01580e70001 0x3e00780018082 0x600780370001) (w 0x1e4383842d1035 0x407380710dc2 0xac084802b0006 0xdec1d282f68003)) (q (w 0x102001c237004e 0x5dc346400f82aa 0x9e2ba8040804b 0x102015c7fb0081) (w 0x1e24020402d8f92 0xde0bb88148067 0x10201cc1770821 0x4cc020403f807e)))) (q (q (q (w 0x11603580408087 0x102026c2350081 0x31c02040218042 0xe2c1c283fa8083) (w 0x1460448670809f 0xacc12684810805 0x8ec1b74055856a 0x214198807e80bb)) (q (w 0xf040008213041e 0x400784ab009a 0x1ae002800080d3 0x20c13686950d6d) (w 0xf14065406f81a6 0x16c238806f0cea 0x400280690046 0x12cc2968082800b))) (q (q (w 0x8c002800d0ce2 0x16000803d00d2 0x4dc00086ad0ed5 0x16c23880d3000a) (w 0x1b94061882a800b 0xa9c1b2400d826e 0x3431280510052 0x16c238813700d6)) (q (w 0x1403481110046 0x361098000800b 0x2002c0050176 0x56400040238392) (w 0x3e0078000807b 0x2028c2110001 0x1c840004035806a 0x9e013800080d3))))))) (q (q (q (q (q (q (w 0x2019c0330001 0x26c000406f89da 0x1fe131800080e7 0x2041c1510001) (w 0x1340004045808a 0x2160668000809b 0x7a000c0410001 0x5ec0194005800a)) (q (w 0xce002800f00e6 0x91438f817b07e5 0xcc00080f300ba 0xa740914041800a) (w 0xfd401f83a501b6 0xa2c17580070e5a 0x140bd802705f2 0x1605d80330082))) (q (q (w 0x19c432387ed0c49 0x168c06486468067 0x64126812105c2 0xbc189828d056a) (w 0x11c435b804900a6 0x19c386839700b6 0x13402280d300f2 0x7c03580050956)) (q (w 0x1063d080e8807f 0x10416280330ced 0xc2c153801c8067 0x1adc05880b50652) (w 0x3b4069876b05c2 0x1edc19f873b0066 0x136c27285050e3a 0x16c038807508e2)))) (q (q (q (w 0xfc00f84ab009a 0x132002c00500d6 0x44400ec06b0956 0x5ec1fa4005800a) (w 0x6a010c3bd0042 0x400dc17b0086 0xbbc0914001800a 0x192c0618644800b)) (q (w 0x1a411240338c86 0xce0198646807f 0x155c2aa80c30aa5 0x8400e4043892e) (w 0xeaa007c4ab001e 0x3f420c80050482 0x42c03681db0046 0x24029802b00a2))) (q (q (w 0x1ac11d8003024a 0x10a001c0350002 0x1040738009085a 0x1c4370806b0036) (w 0x409b80350006 0xe0068027001e 0x16342c280c30b0d 0xcc03c87410156)) (q (w 0xd403580e10036 0xc0068001026e 0x605d801f001e 0x4c2001c1370019) (w 0x1603a86c10d42 0xea007c1cd00a1 0x1e437e855d062a 0x37c07180e70092))))) (q (q (q (q (w 0x1dc081401b81a6 0x406e80e100f6 0xd0c194401d81a6 0x20dc161807b05c2) (w 0x94159826d003a 0x139400d800f000e 0x1f0c06980710dc2 0x1ac09b80010956)) (q (w 0x23c08d8046800f 0x39c07180d3017e 0x4dc0008007000a 0x1440f6804a800b) (w 0x1401c816f044a 0x1bc17c40078002 0xed405e826d00fe 0x2643378675078a))) (q (q (w 0x1c020809f00ca 0x1ac00280750a0a 0x160068001026e 0x12003c1b10aa5) (w 0x1a6c02a400f81e6 0xc409c401b80ea 0x3940148081079a 0x6dc028401d8132)) (q (w 0x19c228811503d6 0x15c00340218002 0x842298009000f 0x12ac00280830002) (w 0x14c08a801a8043 0x25c00e401b8002 0x7ac03e81d1063a 0x166c1be807903d2)))) (q (q (q (w 0x6c31186290c3a 0x454004806100ca 0x19c22880750d36 0x1adc319401b8002) (w 0x7600d80710dc2 0x6ac1f983110019 0x15c003855308a6 0x84000801b003a)) (q (w 0x1aaa002c005001e 0x1e03a86c10e56 0xd1c165808d027d 0x15a4328858501aa) (w 0x154c07180e701be 0x16ac3388675072a 0x1b0403886e1000e 0x19c386804f00ea))) (q (q (w 0x8c07b806b0032 0x14409b803d036e 0x4002800d00d2 0x2140ef880c800f) (w 0xc355400f820a 0x4fa00cc50f031e 0xd9401780a5013a 0x161406a83470596)) (q (w 0x19c433a85690ca2 0x37c00c85ab0cb6 0x143c01b80e301ce 0x1b0403886e1001e) (w 0x14000800700ea 0x3e08a808a800f 0xfa00cc18f007d 0x2402b85530366)))))) (q (q (q (w 0x1e0008007000a 0x1c00c8003001d 0x7c05d8001000a 0x2001c00b0003) (w 0x8bc00040058466 0x2e0088000800f 0x2007c0150001 0x165c00040118462)) (q (w 0x663008000802b 0x2c001800f0025 0x2c00785a88027 0x39c00b401b8006) (w 0x419d80a3015a 0x1600880050006 0x34c12880f90241 0x17ec004805f00c6))) (q (q (w 0x400a8019000a 0x181425985f30036 0xc005800f0002 0x1640168016800b) (w 0x400285f300a6 0x32001c0130006 0x1c437084270146 0x600080130be6)) (q (w 0xab400080030011 0x70022 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h11 h15 h27 h31 h40 h55 h59 h61 h79 h80 h94 h95 h96 h123 h124 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1453,Z2965,Z4089⟩,⟨(R u65 Z437 65),Z1881,Z3521,(R Z4166 u121 121)⟩,⟨(R u82 Z907 82),(R u98 Z2161 98),Z3803,(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2513,Z3952,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z126 65),Z1520,Z3191,(R Z4108 u115 115)⟩,⟨Z615,(R u98 Z1948 98),Z3587,Z615⟩,⟨(R u18 Z974 18),(R u124 Z2266 124),Z3854,(R u18 Z974 18)⟩,⟨(R u96 Z1216 96),Z2654,(R Z3996 u107 107),(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1736 98),(R u63 Z3272 63),Z4126⟩,⟨(R Z667 u79 79),(R u40 Z2017 40),Z3668,(R Z667 u79 79)⟩,⟨Z1038,Z2333,Z3896,Z1038⟩,⟨(R u27 Z1247 27),(R (R Z2752 u119 119) u125 125),Z4020,(R u27 Z1247 27)⟩⟩,⟨⟨(R u15 Z317 15),(R u34 Z1802 34),Z3420,Z4144⟩,⟨(R u96 (R u80 Z819 80) 96),Z2076,Z3737,(R u96 (R u80 Z819 80) 96)⟩,⟨Z1074,Z2377,Z3924,Z1074⟩,⟨(R Z1337 u94 94),Z2805,Z4055,(R Z1337 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1471 u31 31) u61 61),(R u124 Z3004 124),Z4094⟩,⟨(R u65 Z452 65),Z1900,Z3539,(R u65 Z452 65)⟩,⟨(R u82 Z914 82),(R (R Z2195 u11 11) u59 59),Z3810,(R u82 Z914 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3957,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1666 1) 34),(R Z3200 u61 61),Z4113⟩,⟨(R u15 Z621 15),(R u40 Z1965 40),Z3595,(R u15 Z621 15)⟩,⟨(R u82 Z998 82),(R Z2297 u61 61),Z3873,(R u82 Z998 82)⟩,⟨(R u96 Z1223 96),Z2692,Z4000,(R u96 Z1223 96)⟩⟩,⟨⟨Z249,(R u98 Z1742 98),Z3321,(R Z4130 u121 121)⟩,⟨(R Z694 u16 16),(R u40 Z2021 40),Z3691,(R Z694 u16 16)⟩,⟨Z1046,Z2356,Z3905,Z1046⟩,⟨Z1267,Z2757,Z4024,Z1267⟩⟩,⟨⟨Z336,(R u98 Z1839 98),Z3462,(R Z4148 u121 121)⟩,⟨(R u80 (R Z825 u79 79) 80),Z2089,Z3756,(R u80 (R Z825 u79 79) 80)⟩,⟨(R u18 Z1083 18),(R u63 Z2396 63),(R Z3934 u115 115),(R u18 Z1083 18)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),Z2872,(R Z4059 u115 115),(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u124 (R u123 Z3105 123) 124),(R Z4098 u121 121)⟩,⟨(R Z483 u2 2),(R u40 (R u34 Z1906 34) 40),Z3560,(R Z483 u2 2)⟩,⟨(R u27 Z926 27),Z2227,Z3826,(R u27 Z926 27)⟩,⟨Z1186,(R u98 (R u82 Z2586 82) 98),Z3982,Z1186⟩⟩,⟨⟨(R u1 Z207 1),(R u98 (R u65 Z1692 65) 98),(R (R Z3224 u125 125) u128 128),(R Z4117 u107 107)⟩,⟨(R u15 Z631 15),(R (R Z2007 u104 104) u119 119),Z3632,(R u15 Z631 15)⟩,⟨(R u82 Z1008 82),Z2311,Z3881,(R u82 Z1008 82)⟩,⟨Z1227,(R (R Z2721 u55 55) u61 61),Z4008,Z1227⟩⟩,⟨⟨(R Z298 u66 66),Z1763,Z3333,(R Z4135 u115 115)⟩,⟨(R Z722 u94 94),(R u40 Z2030 40),Z3706,(R Z722 u94 94)⟩,⟨Z1058,Z2361,Z3909,Z1058⟩,⟨(R u18 Z1290 18),Z2781,(R Z4028 u115 115),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z348 u79 79),Z1860,Z3467,(R Z4154 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3765,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),(R u63 (R u15 Z2402 15) 63),Z3941,(R u82 Z1109 82)⟩,⟨(R u27 Z1402 27),(R (R Z2907 u119 119) u128 128),Z4064,(R u27 Z1402 27)⟩⟩⟩,⟨⟨⟨Z88,Z1507,(R (R u124 Z3123 124) u128 128),Z4104⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R u40 (R u34 Z1918 34) 40),Z3577,(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨Z940,Z2236,Z3837,Z940⟩,⟨Z1211,(R (R Z2616 u55 55) u59 59),Z3992,Z1211⟩⟩,⟨⟨Z218,(R u98 Z1730 98),(R u63 Z3235 63),(R (R Z4121 u107 107) u121 121)⟩,⟨Z663,(R u40 Z2013 40),Z3639,Z663⟩,⟨Z1025,(R (R Z2326 u111 111) u125 125),Z3885,Z1025⟩,⟨(R u27 Z1236 27),Z2736,(R Z4012 u121 121),(R u27 Z1236 27)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1793 u107 107) u115 115),Z3341,Z4140⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31),Z2065,Z3721,(R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31)⟩,⟨Z1069,Z2368,(R Z3915 u121 121),Z1069⟩,⟨(R u18 Z1303 18),Z2793,Z4033,(R u18 Z1303 18)⟩⟩,⟨⟨(R u80 Z396 80),Z1874,Z3495,(R Z4159 u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2148 98),Z3789,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1141,(R u80 Z2474 80),Z3948,Z1141⟩,⟨(R u96 Z1437 96),(R (R Z2933 u59 59) u61 61),Z4083,(R u96 Z1437 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1464,Z2972,Z4090⟩,⟨(R u65 Z440 65),Z1892,Z3524,(R u65 Z440 65)⟩,⟨(R u82 Z909 82),Z2172,Z3805,(R u82 Z909 82)⟩,⟨Z1158,(R (R Z2538 u115 115) u121 121),Z3954,Z1158⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u80 Z1649 80) 96),Z3192,Z4109⟩,⟨Z618,Z1958,Z3591,Z618⟩,⟨(R u18 Z983 18),(R u124 Z2269 124),Z3861,(R u18 Z983 18)⟩,⟨(R u96 Z1217 96),(R Z2673 u60 60),Z3997,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1737 98),(R (R Z3290 u32 32) u60 60),(R Z4127 u115 115)⟩,⟨(R Z668 u79 79),(R u40 Z2018 40),Z3684,(R Z668 u79 79)⟩,⟨Z1039,Z2339,Z3899,Z1039⟩,⟨(R u27 Z1248 27),Z2753,Z4021,(R u27 Z1248 27)⟩⟩,⟨⟨(R u15 Z318 15),(R u40 (R u34 Z1810 34) 40),Z3434,Z4145⟩,⟨(R u96 (R u80 Z820 80) 96),Z2077,Z3738,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1076,(R u63 Z2385 63),Z3928,Z1076⟩,⟨(R u27 Z1343 27),Z2859,Z4056,(R u27 Z1343 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1473 u31 31) u61 61),(R Z3016 u121 121),Z4095⟩,⟨Z460,Z1901,Z3540,Z460⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2196 u11 11) u59 59),Z3813,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),(R Z3958 u121 121),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1668 1) 34),(R Z3201 u61 61),(R Z4114 u107 107)⟩,⟨(R u15 Z622 15),(R Z1984 u55 55),Z3596,(R u15 Z622 15)⟩,⟨(R u82 Z999 82),(R Z2299 u61 61),Z3874,(R u82 Z999 82)⟩,⟨Z1224,(R Z2696 u115 115),(R Z4005 u115 115),Z1224⟩⟩,⟨⟨Z261,(R u98 (R Z1745 u66 66) 98),Z3325,Z4132⟩,⟨(R Z695 u16 16),(R u40 Z2025 40),Z3694,(R Z695 u16 16)⟩,⟨Z1051,Z2357,Z3906,Z1051⟩,⟨(R (R Z1283 u91 91) u121 121),Z2761,Z4025,(R (R Z1283 u91 91) u121 121)⟩⟩,⟨⟨Z342,(R Z1850 u104 104),Z3463,Z4151⟩,⟨(R u18 (R u1 Z833 1) 18),Z2097,Z3758,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1089 18),(R u63 (R u15 Z2398 15) 63),Z3935,(R u18 Z1089 18)⟩,⟨(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R Z2881 u55 55),Z4060,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u124 (R u123 Z3106 123) 124),Z4101⟩,⟨(R Z507 u66 66),(R u34 Z1911 34),Z3572,(R Z507 u66 66)⟩,⟨(R u27 Z934 27),Z2228,Z3830,(R u27 Z934 27)⟩,⟨Z1188,(R u98 (R u82 Z2587 82) 98),Z3985,Z1188⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R u65 Z1694 65) 98),(R (R (R Z3225 u94 94) u125 125) u128 128),(R (R Z4118 u107 107) u115 115)⟩,⟨(R u15 Z632 15),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3633,(R u15 Z632 15)⟩,⟨(R u82 Z1009 82),Z2320,Z3882,(R u82 Z1009 82)⟩,⟨(R u96 Z1228 96),(R (R Z2722 u55 55) u61 61),Z4009,(R u96 Z1228 96)⟩⟩,⟨⟨Z300,Z1764,Z3335,Z4136⟩,⟨(R (R (R u15 (R Z745 u11 11) 15) u16 16) u31 31),(R u40 Z2031 40),Z3716,(R (R (R u15 (R Z745 u11 11) 15) u16 16) u31 31)⟩,⟨Z1063,Z2363,(R Z3912 u115 115),Z1063⟩,⟨(R u18 Z1297 18),Z2783,Z4029,(R u18 Z1297 18)⟩⟩,⟨⟨(R u40 Z366 40),Z1866,Z3488,(R (R Z4155 u115 115) u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2122 34),Z3774,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),Z2435,Z3942,(R u82 Z1115 82)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4080,(R (R Z1420 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1508,Z3177,Z4105⟩,⟨Z565,(R u98 Z1936 98),Z3578,Z565⟩,⟨(R (R Z965 u91 91) u115 115),Z2241,Z3847,(R (R Z965 u91 91) u115 115)⟩,⟨Z1212,(R (R Z2619 u55 55) u59 59),Z3993,Z1212⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1731 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4123 u107 107)⟩,⟨Z664,(R u40 Z2014 40),Z3641,Z664⟩,⟨Z1027,(R (R Z2328 u111 111) u125 125),Z3886,Z1027⟩,⟨(R u27 Z1239 27),(R (R Z2747 u119 119) u125 125),Z4015,(R u27 Z1239 27)⟩⟩,⟨⟨Z310,(R (R Z1796 u107 107) u115 115),Z3343,(R Z4141 u115 115)⟩,⟨(R (R u15 (R Z750 u11 11) 15) u31 31),Z2067,Z3722,(R (R u15 (R Z750 u11 11) 15) u31 31)⟩,⟨Z1070,Z2369,Z3917,Z1070⟩,⟨(R u82 Z1316 82),Z2794,Z4052,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z402 u104 104),Z1875,Z3496,Z4161⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2154 98),Z3794,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3949,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z2934 u59 59) u61 61),Z4084,(R u124 (R u96 Z1438 96) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1469 u31 31) u61 61),(R Z2991 u60 60),(R Z4092 u115 115)⟩,⟨(R u65 Z449 65),Z1893,Z3534,(R u65 Z449 65)⟩,⟨(R u82 Z910 82),(R Z2191 u59 59),Z3806,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R u34 (R u18 Z2551 18) 34),(R Z3955 u115 115),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z3198 u61 61),Z4110⟩,⟨(R u15 Z619 15),(R u40 Z1959 40),Z3593,(R u15 Z619 15)⟩,⟨(R u18 Z985 18),Z2276,Z3866,(R u18 Z985 18)⟩,⟨Z1218,(R u124 Z2690 124),Z3998,Z1218⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),Z3317,Z4128⟩,⟨Z671,(R u40 Z2019 40),Z3689,Z671⟩,⟨Z1043,Z2345,Z3900,Z1043⟩,⟨(R u27 Z1251 27),Z2755,Z4022,(R u27 Z1251 27)⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1827 98),Z3452,Z4146⟩,⟨(R u96 (R u80 Z822 80) 96),Z2080,Z3739,(R u96 (R u80 Z822 80) 96)⟩,⟨(R u18 Z1077 18),(R u63 (R u15 Z2392 15) 63),(R Z3929 u107 107),(R u18 Z1077 18)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2870,Z4057,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1490,(R u124 (R u123 Z3100 123) 124),Z4096⟩,⟨Z471,Z1903,Z3542,Z471⟩,⟨Z917,Z2223,Z3817,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),Z3960,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z200 1),(R u34 (R u1 Z1669 1) 34),(R Z3202 u61 61),(R Z4115 u107 107)⟩,⟨Z628,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3613,Z628⟩,⟨(R u82 Z1000 82),(R Z2300 u61 61),Z3875,(R u82 Z1000 82)⟩,⟨(R u96 Z1225 96),Z2700,(R Z4006 u115 115),(R u96 Z1225 96)⟩⟩,⟨⟨(R Z295 u66 66),Z1746,Z3327,Z4133⟩,⟨(R u80 Z701 80),(R u40 Z2026 40),Z3697,(R u80 Z701 80)⟩,⟨Z1052,Z2358,(R Z3907 u107 107),Z1052⟩,⟨(R (R Z1285 u91 91) u121 121),Z2762,Z4026,(R (R Z1285 u91 91) u121 121)⟩⟩,⟨⟨Z345,Z1852,Z3464,Z4152⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2114 u107 107) u121 121),Z3763,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1100,(R u63 Z2399 63),Z3936,Z1100⟩,⟨Z1394,Z2898,Z4061,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1499 u95 95) u125 125),(R u124 Z3111 124),Z4102⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R u40 (R u34 Z1916 34) 40),Z3574,(R (R (R Z561 u79 79) u91 91) u107 107)⟩,⟨(R u27 Z935 27),Z2230,Z3833,(R u27 Z935 27)⟩,⟨Z1192,Z2610,Z3986,Z1192⟩⟩,⟨⟨(R u1 Z212 1),(R u98 (R u65 Z1695 65) 98),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4119 u107 107)⟩,⟨(R u15 Z633 15),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3635,(R u15 Z633 15)⟩,⟨(R u82 Z1011 82),(R (R Z2323 u111 111) u125 125),Z3883,(R u82 Z1011 82)⟩,⟨Z1231,(R (R Z2724 u55 55) u61 61),Z4010,Z1231⟩⟩,⟨⟨(R u15 Z305 15),Z1766,Z3337,Z4137⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31),(R u40 Z2032 40),Z3718,(R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31)⟩,⟨Z1064,Z2365,Z3913,Z1064⟩,⟨(R u18 Z1299 18),Z2787,Z4030,(R u18 Z1299 18)⟩⟩,⟨⟨(R u80 Z381 80),Z1867,Z3489,(R Z4157 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2125 34),Z3784,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1126 u94 94),(R u40 Z2446 40),Z3943,(R Z1126 u94 94)⟩,⟨(R u96 Z1432 96),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4081 u107 107),(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1509,Z3189,Z4106⟩,⟨Z581,(R u98 Z1937 98),Z3579,Z581⟩,⟨(R (R Z967 u91 91) u115 115),(R u124 Z2261 124),Z3848,(R (R Z967 u91 91) u115 115)⟩,⟨(R u96 Z1213 96),(R (R Z2620 u55 55) u59 59),Z3994,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1732 98),(R u63 Z3266 63),Z4124⟩,⟨(R Z665 u79 79),(R u40 Z2015 40),Z3661,(R Z665 u79 79)⟩,⟨Z1032,Z2329,Z3891,Z1032⟩,⟨Z1242,(R (R Z2748 u119 119) u125 125),Z4016,Z1242⟩⟩,⟨⟨(R u15 Z314 15),Z1799,Z3366,(R Z4142 u115 115)⟩,⟨(R u96 (R u80 Z815 80) 96),Z2070,Z3724,(R u96 (R u80 Z815 80) 96)⟩,⟨Z1071,Z2370,Z3918,Z1071⟩,⟨(R u82 Z1322 82),Z2802,Z4053,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1877,Z3505,(R Z4162 u121 121)⟩,⟨(R u82 Z903 82),(R u98 Z2157 98),Z3799,(R u82 Z903 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2499,(R Z3950 u107 107),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z2935 u59 59) u61 61),Z4085,(R u124 (R u96 Z1439 96) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1470 u31 31) u61 61),(R u124 Z3003 124),Z4093⟩,⟨(R u65 Z450 65),Z1894,Z3538,(R u65 Z450 65)⟩,⟨(R u82 Z912 82),(R (R Z2193 u11 11) u59 59),Z3809,(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3956,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R u34 (R u1 Z1663 1) 34),(R Z3199 u61 61),(R Z4111 u121 121)⟩,⟨(R u15 Z620 15),(R u40 Z1962 40),Z3594,(R u15 Z620 15)⟩,⟨(R u82 Z997 82),Z2283,Z3868,(R u82 Z997 82)⟩,⟨(R u96 Z1222 96),(R u124 Z2691 124),Z3999,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1740 98),Z3318,Z4129⟩,⟨(R Z693 u16 16),(R u40 Z2020 40),Z3690,(R Z693 u16 16)⟩,⟨Z1044,Z2348,Z3902,Z1044⟩,⟨Z1260,Z2756,(R Z4023 u107 107),Z1260⟩⟩,⟨⟨Z323,(R u98 Z1828 98),Z3460,(R Z4147 u121 121)⟩,⟨(R u96 (R u80 Z823 80) 96),Z2083,Z3741,(R u96 (R u80 Z823 80) 96)⟩,⟨(R u18 Z1081 18),(R u63 Z2394 63),Z3930,(R u18 Z1081 18)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R u40 Z2871 40),Z4058,(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u124 (R u123 Z3101 123) 124),(R Z4097 u121 121)⟩,⟨Z472,Z1905,Z3543,Z472⟩,⟨(R u27 Z922 27),Z2224,Z3823,(R u27 Z922 27)⟩,⟨Z1182,(R u98 (R u82 Z2583 82) 98),Z3981,Z1182⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R u65 Z1689 65) 98),Z3220,(R Z4116 u107 107)⟩,⟨(R u15 Z630 15),(R (R Z2006 u104 104) u111 111),Z3620,(R u15 Z630 15)⟩,⟨(R u82 Z1007 82),(R Z2302 u61 61),Z3880,(R u82 Z1007 82)⟩,⟨(R u96 Z1226 96),Z2719,Z4007,(R u96 Z1226 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1754,Z3328,Z4134⟩,⟨(R u80 Z712 80),(R u40 Z2027 40),Z3703,(R u80 Z712 80)⟩,⟨Z1053,Z2359,Z3908,Z1053⟩,⟨Z1288,Z2779,Z4027,Z1288⟩⟩,⟨⟨(R Z347 u79 79),Z1854,Z3465,(R Z4153 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2117,Z3764,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1103 82),(R u63 (R u15 Z2401 15) 63),(R Z3937 u121 121),(R u82 Z1103 82)⟩,⟨(R u27 Z1397 27),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4062 u121 121),(R u27 Z1397 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1506,(R u124 Z3113 124),(R Z4103 u107 107)⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R u40 (R u34 Z1917 34) 40),Z3575,(R (R (R Z563 u79 79) u91 91) u107 107)⟩,⟨(R u27 Z937 27),Z2232,Z3835,(R u27 Z937 27)⟩,⟨(R u96 Z1210 96),(R (R Z2615 u55 55) u59 59),Z3990,(R u96 Z1210 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u34 (R Z1729 u2 2) 34),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4120 u107 107)⟩,⟨(R u15 Z634 15),(R (R Z2010 u111 111) u119 119),Z3637,(R u15 Z634 15)⟩,⟨Z1023,(R (R Z2325 u111 111) u125 125),Z3884,Z1023⟩,⟨Z1235,(R (R Z2726 u55 55) u61 61),(R Z4011 u121 121),Z1235⟩⟩,⟨⟨(R u15 Z308 15),Z1779,Z3339,(R Z4138 u121 121)⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z2064,Z3719,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨Z1065,Z2367,Z3914,Z1065⟩,⟨(R u18 Z1302 18),Z2788,(R Z4031 u121 121),(R u18 Z1302 18)⟩⟩,⟨⟨(R u80 Z387 80),Z1872,Z3491,Z4158⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2145 98),Z3787,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,(R Z2458 u16 16),Z3945,Z1129⟩,⟨(R u124 (R u96 Z1433 96) 124),Z2932,(R Z4082 u107 107),(R u124 (R u96 Z1433 96) 124)⟩⟩⟩,⟨⟨⟨(R Z113 u11 11),Z1510,Z3190,Z4107⟩,⟨(R (R Z587 u11 11) u16 16),(R u98 Z1938 98),Z3586,(R (R Z587 u11 11) u16 16)⟩,⟨(R u18 Z972 18),(R u124 Z2265 124),Z3849,(R u18 Z972 18)⟩,⟨Z1215,Z2647,(R Z3995 u107 107),Z1215⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1735 98),(R u63 Z3267 63),Z4125⟩,⟨(R Z666 u79 79),(R u40 Z2016 40),Z3665,(R Z666 u79 79)⟩,⟨Z1037,Z2332,Z3895,Z1037⟩,⟨Z1245,(R (R Z2750 u119 119) u125 125),Z4018,Z1245⟩⟩,⟨⟨(R u15 Z315 15),(R u40 (R u34 Z1800 34) 40),Z3385,Z4143⟩,⟨(R u96 (R u80 Z817 80) 96),Z2074,Z3735,(R u96 (R u80 Z817 80) 96)⟩,⟨Z1072,Z2371,Z3922,Z1072⟩,⟨(R u82 Z1323 82),Z2804,(R Z4054 u107 107),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1880,Z3517,Z4164⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3801,(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2511,Z3951,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1447,(R (R Z2938 u59 59) u61 61),Z4086,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
