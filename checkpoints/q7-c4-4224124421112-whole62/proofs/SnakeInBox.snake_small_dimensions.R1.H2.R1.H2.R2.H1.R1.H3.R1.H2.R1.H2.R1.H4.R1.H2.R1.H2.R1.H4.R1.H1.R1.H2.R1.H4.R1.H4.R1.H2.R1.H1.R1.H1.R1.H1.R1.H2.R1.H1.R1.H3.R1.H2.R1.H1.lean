import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2577744 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13087752250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 170428060852274) (lf 53332287332377) (lf 3211535)) (node (node (lf 14429905049) (lf 131956428636256) (lf 14429905049) (lf 14429905049)) (lf 1441222253529727008) (lf 6376054863) (lf 3440975)) (node (lf 56628540203047) (lf 50033081278475) (lf 1925227) (lf 3424633)) (node (lf 15906250925) (lf 123709085573265) (lf 134156727763122) (lf 126454307012636))) (node (node (node (lf 13745036271623) (lf 14630469699) (lf 13745036271623) (lf 13745036271623)) (lf 3825541145) (lf 136903762026649) (lf 3162407)) (node (node (lf 14698127499) (lf 136354877866086) (lf 14698127499) (lf 14698127499)) (lf 1745091) (lf 123709823844560) (lf 3539291)) (node (lf 3825541159) (lf 8634058124478159274122) (lf 13429734148748914294828) (lf 95667175669776)) (node (lf 62125695688721) (lf 63227757748243) (lf 9150688575524852891828) (lf 14362001443))) (node (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 33539064487979) (lf 14832853203) (lf 3211577)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 1941733) (lf 3506535)) (node (lf 58827026571307) (lf 15906513101) (lf 1892559) (lf 85772107743256)) (node (lf 32439284424723) (lf 7852466261) (lf 136904768684216) (lf 16643981347))) (node (node (node (lf 96766755176584) (lf 128657222615126) (lf 96766755176584) (lf 96766755176584)) (lf 4094074909) (lf 14832853205) (lf 3547567)) (node (lf 10773348927599370633250) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3375473)) (node (lf 8633913990596238000266) (lf 53331750412361) (lf 16175145169) (lf 131951596797976)) (node (lf 7852171315) (lf 119311441748167) (lf 8657969249) (lf 136351119769646)))) (node (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (lf 12416639155) (lf 103972048106303450790821912) (lf 3490073)) (node (node (lf 14429905031) (lf 15436914790) (lf 14429905031) (lf 14429905031)) (lf 581699) (lf 53332555735073) (lf 3277139)) (node (lf 88859811120682653817520134) (lf 99740291233316286277107722) (lf 1630362445917274154) (lf 3416479)) (node (lf 8707709976289488486540) (lf 132506252353737) (lf 2007157) (lf 136349911810076))) (node (node (node (lf 110511187435657) (lf 827459) (lf 110511187435657) (lf 110511187435657)) (lf 136901614297269) (lf 136903761928345) (lf 3359023)) (node (node (lf 1794235) (lf 133057014022256) (lf 1794235) (lf 1794235)) (lf 1745101) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 7046897705) (lf 7315497035) (lf 16175177933) (lf 13087408144)) (node (lf 7583703057) (lf 133605092925651) (lf 66527500640313) (lf 15033172003))) (node (node (node (lf 95118293082253) (lf 13825253454) (lf 95118293082253) (lf 95118293082253)) (lf 172627285393450) (lf 1810525) (lf 3440955)) (node (lf 6509830169) (lf 127008023060679) (lf 57731273482279) (lf 3309929)) (node (lf 58827026554891) (lf 15906480269) (lf 1974385) (lf 100065759117336)) (node (lf 92487031301390908245950482) (lf 14832804051) (lf 15906611389) (lf 11677491246))) (node (node (node (lf 114361021636744) (lf 123159932829786) (lf 114361021636744) (lf 114361021636744)) (lf 12685107373) (lf 123709890928797) (lf 3260741)) (node (lf 1417385) (lf 13490512009) (lf 66528037642281) (lf 3506545)) (node (lf 4094009387) (lf 62127843434513) (lf 1085497268139327664) (lf 10940022812)) (node (lf 7852236853) (lf 118761685926086) (lf 3187075) (lf 113261912113206)))) (node (node (node (node (lf 319495) (lf 128655343566906) (lf 319495) (lf 319495)) (lf 1515577) (lf 123709622509769) (lf 3178785)) (node (node (lf 48932092846089) (lf 16108003440) (lf 48932092846089) (lf 48932092846089)) (lf 1630403) (lf 106390194929471084095471648) (lf 3473751)) (node (lf 127005875314855) (lf 129207314784459) (lf 15906726059) (lf 3441023)) (node (lf 3154468903) (lf 8855378520966094717072) (lf 13724918087123332661300) (lf 12215148598))) (node (node (node (lf 900812294652502150) (lf 15436636262) (lf 900812294652502150) (lf 900812294652502150)) (lf 136901614280857) (lf 9150593986187708924056) (lf 3522863)) (node (lf 10478164998020239958036) (lf 1630279) (lf 8929260084949279064226) (lf 3539297)) (node (lf 12416589993) (lf 7315628109) (lf 8855504637150434525356) (lf 123154966773776)) (node (lf 132503030833297) (lf 1089988771796639938) (lf 13872528070709319761976) (lf 15435874339))) (node (node (node (lf 5301985297) (lf 131955220676686) (lf 5301985297) (lf 5301985297)) (lf 12550824107) (lf 51133398229021) (lf 3277117)) (node (lf 319523) (lf 8486466154191170060422) (lf 1612345848116068390) (lf 3441003)) (node (lf 90068884532266470469812234) (lf 5436465223) (lf 62129454063665) (lf 113259898847256)) (node (lf 133603213615283) (lf 14564368533) (lf 15839494332) (lf 119858445107246))) (node (node (node (lf 46731190542357) (lf 128657491050586) (lf 46731190542357) (lf 46731190542357)) (lf 851282596235411612) (lf 14832803997) (lf 3211591)) (node (lf 1876141) (lf 15638143177) (lf 136905372803303) (lf 3473779)) (node (lf 7315267629) (lf 62128917192777) (lf 63228563054643) (lf 10469531676)) (node (lf 12685090997) (lf 48934106603545) (lf 3326211) (lf 12214640694)))) (node (node (node (node (lf 11208302727) (lf 13825065027) (lf 11208302727) (lf 11208302727)) (lf 8120639543) (lf 119311441666201) (lf 3227941)) (node (node (lf 1286283) (lf 16644874360) (lf 1286283) (lf 1286283)) (lf 696387) (lf 123709823844560) (lf 3359067)) (node (lf 8486285992611741450374) (lf 129206509461643) (lf 62129722712141) (lf 83572547584016)) (node (lf 3288719405) (lf 63228026200147) (lf 16443662549) (lf 1597475))) (node (node (node (lf 1155211) (lf 16107724912) (lf 1155211) (lf 1155211)) (lf 1116994424628740248) (lf 1558297154291458130) (lf 3408183)) (node (lf 18143888220177) (lf 56630687948871) (lf 893029) (lf 3359079)) (node (lf 15637881001) (lf 14832738507) (lf 1974447) (lf 128652524994576)) (node (lf 32439284441139) (lf 5973385299) (lf 136905574121688) (lf 16107044899))) (node (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 4094124077) (lf 123709890978005) (lf 3440961)) (node (lf 1368227) (lf 7047028807) (lf 1044962122311188646) (lf 3178861)) (node (lf 129205167038635) (lf 13893198023) (lf 13577380161131920359472) (lf 10201374744)) (node (lf 1089973376486105250) (lf 12617996333166656897094) (lf 25636634718) (lf 126455514972206))) (node (node (node (lf 1499289) (lf 15033213024) (lf 1499289) (lf 1499289)) (lf 3825606689) (lf 6510338135) (lf 3162443)) (node (lf 30239724216359) (lf 1663051) (lf 136905372803241) (lf 3309941)) (node (lf 11611234445) (lf 114912858316945) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 16443154581) (lf 66526426882121) (lf 3514795) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 113262180548666) (lf 1138823) (lf 1138823)) (lf 170428060852262) (lf 66526963769417) (lf 3293455)) (node (node (lf 1499271) (lf 133055940280416) (lf 1499271) (lf 1499271)) (lf 1441222253529661472) (lf 1843297) (lf 3457359)) (node (lf 56628003266567) (lf 58829174300683) (lf 59930565173291) (lf 3449251)) (node (lf 12684992653) (lf 132506252353741) (lf 1099011914909499570) (lf 128653330300956))) (node (node (node (lf 22541666230281) (lf 14631329882) (lf 22541666230281) (lf 22541666230281)) (lf 8120639529) (lf 136904298930377) (lf 3162411)) (node (node (lf 14698373277) (lf 131957099724906) (lf 14698373277) (lf 14698373277)) (lf 1679561) (lf 1859683) (lf 3244381)) (node (lf 7046766631) (lf 1679437) (lf 16175177963) (lf 100065222246416)) (node (lf 7583703085) (lf 63228026183699) (lf 2039929) (lf 14362632278))) (node (node (node (lf 42333143965709) (lf 117661569302606) (lf 42333143965709) (lf 42333143965709)) (lf 1414163272303001642) (lf 14832853195) (lf 3326265)) (node (lf 6509830173) (lf 98531217785703672605851654) (lf 2007269) (lf 3539303)) (node (lf 58827831877675) (lf 14027432077) (lf 1892527) (lf 10200834072)) (node (lf 63225878470707) (lf 5973385237) (lf 1121530463204868280) (lf 16644333688))) (node (node (node (lf 114358941221000) (lf 131955757547606) (lf 114358941221000) (lf 114358941221000)) (lf 4094009373) (lf 14832853197) (lf 3178821)) (node (lf 1384611) (lf 14027399367) (lf 66527500755017) (lf 3441009)) (node (lf 8633913991695749628042) (lf 62127843434569) (lf 16175145137) (lf 133051108442136)) (node (lf 4094107701) (lf 14564384979) (lf 1056881) (lf 102266795671606)))) (node (node (node (node (lf 1597579) (lf 12483076154) (lf 1597579) (lf 1597579)) (lf 12416639143) (lf 123709622509781) (lf 3375389)) (node (node (lf 117659959230598) (lf 15704342629) (lf 117659959230598) (lf 117659959230598)) (lf 614467) (lf 53332287299617) (lf 3359063)) (node (lf 100617059377319) (lf 120410416455883) (lf 1630361895557480490) (lf 3359103)) (node (lf 1433647) (lf 123709085524113) (lf 66528306159701) (lf 11677319203))) (node (node (node (lf 110512261243017) (lf 1597541) (lf 110512261243017) (lf 110512261243017)) (lf 101717107875993) (lf 9150593986187843240136) (lf 3408175)) (node (node (lf 14698373259) (lf 136355548954736) (lf 14698373259) (lf 14698373259)) (lf 1876173) (lf 106994141370980030466244642) (lf 3473761)) (node (lf 11879653543) (lf 6241787981) (lf 16175177901) (lf 113259361976336)) (node (lf 97318524526737) (lf 133605361361107) (lf 13872528070710125199448) (lf 15033720928))) (node (node (node (lf 112710479126669) (lf 15369617486) (lf 112710479126669) (lf 112710479126669)) (lf 103916399648939) (lf 53332555817045) (lf 3473723)) (node (lf 6509830161) (lf 127007083520135) (lf 57731273252903) (lf 3342697)) (node (lf 58827831861259) (lf 8707854109071898132620) (lf 62129722695761) (lf 102264782405656)) (node (lf 92487031319405306755432466) (lf 16443416787) (lf 16376496348) (lf 13087653934))) (node (node (node (lf 5570453523) (lf 14630559834) (lf 5570453523) (lf 5570453523)) (lf 12685107357) (lf 15101305037) (lf 3293509)) (node (lf 1482921) (lf 14564335817) (lf 108807456308923179341512744) (lf 3539313)) (node (lf 7315234859) (lf 62128917192781) (lf 1990771) (lf 95667980976156)) (node (lf 12416622771) (lf 1777753) (lf 3195139) (lf 117659958689846)))) (node (node (node (node (lf 581639) (lf 131953878499386) (lf 581639) (lf 581639)) (lf 3825655861) (lf 136904298930391) (lf 3244321)) (node (node (lf 10330573028833030774804) (lf 16241279077) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1663171) (lf 106390194929471083827036192) (lf 3490135)) (node (lf 100617059360903) (lf 120410282221707) (lf 130307900334251) (lf 3473791)) (node (lf 1360113478899417126) (lf 1728595) (lf 16712114419) (lf 12482723875))) (node (node (node (lf 1138699) (lf 15704342595) (lf 1138699) (lf 1138699)) (lf 136901614182553) (lf 1794139) (lf 3162419)) (node (lf 10478164998020239958028) (lf 47834058006599) (lf 8929278099347788546210) (lf 3162467)) (node (lf 11879653513) (lf 6241755149) (lf 1974507) (lf 9664503824)) (node (lf 132503030800529) (lf 1089990970819895490) (lf 136905641238745) (lf 15436374118))) (node (node (node (lf 5301985291) (lf 133054732320846) (lf 5301985291) (lf 5301985291)) (lf 103366643826858) (lf 53332555767837) (lf 3350935)) (node (lf 352291) (lf 1646665) (lf 1612345298024710182) (lf 3457387)) (node (lf 102816082665643) (lf 5302214727) (lf 13577380161132188991568) (lf 117657945423896)) (node (lf 133603213631667) (lf 16443482325) (lf 134156258083004) (lf 123156980039726))) (node (node (node (lf 116560313385109) (lf 131956025983066) (lf 116560313385109) (lf 116560313385109)) (lf 4094107697) (lf 14832738461) (lf 3293511)) (node (lf 1876149) (lf 14564270217) (lf 136904835915977) (lf 3506547)) (node (lf 7315365933) (lf 53331750363153) (lf 1666395641519816786) (lf 13087506460)) (node (lf 16443187381) (lf 53332287348809) (lf 3350935) (lf 15369420854)))) (node (node (node (node (lf 13355786375) (lf 13826023502) (lf 13355786375) (lf 13355786375)) (lf 66524279136281) (lf 136903762043033) (lf 3260709)) (node (node (lf 1532061) (lf 128658296356966) (lf 1532061) (lf 1532061)) (lf 11953940565911115726914) (lf 15101296856) (lf 3391835)) (node (lf 8486322021408760414342) (lf 8043708269824413548682) (lf 62129722712109) (lf 85771570872336)) (node (lf 3288719401) (lf 63227623530515) (lf 16443662517) (lf 1597603))) (node (node (node (lf 1400971) (lf 16241279043) (lf 1400971) (lf 1400971)) (lf 1116994424628641944) (lf 1558297154291458122) (lf 3424567)) (node (lf 2214830105) (lf 47834057990151) (lf 958565) (lf 3408231)) (node (lf 15637749897) (lf 15906480331) (lf 1925351) (lf 131951059927056)) (node (lf 63225610018867) (lf 6241820755) (lf 136905574121656) (lf 16107462768))) (node (node (node (lf 5436088337) (lf 14362124374) (lf 5436088337) (lf 5436088337)) (lf 4094124061) (lf 123709890977997) (lf 3473729)) (node (lf 1400995) (lf 5973352521) (lf 1908841) (lf 3244397)) (node (lf 102816082649227) (lf 114363102478534) (lf 16175177961) (lf 15369175064)) (node (lf 1482805) (lf 1540282755513507922) (lf 8658034801) (lf 128654538260526))) (node (node (node (lf 1761433) (lf 15369764960) (lf 1761433) (lf 1761433)) (lf 8657444897) (lf 6510338127) (lf 3244363)) (node (lf 56628003282983) (lf 50033081294923) (lf 136904835670185) (lf 3342709)) (node (lf 15906218155) (lf 123709085573321) (lf 134706483716307) (lf 123155772080156)) (node (lf 1499191) (lf 48934106505241) (lf 3547567) (lf 133053121708086))))) (node (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 170427993702438) (lf 53332287234073) (lf 3490065)) (node (node (lf 1761415) (lf 136354475212896) (lf 1761415) (lf 1761415)) (lf 1441222253261226016) (lf 53332555800657) (lf 3490127)) (node (lf 56628540137479) (lf 58829979607051) (lf 1630362445917470794) (lf 3187075)) (node (lf 15906349229) (lf 123709085556881) (lf 1099011914909499570) (lf 131951865233436))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (lf 8120639513) (lf 123709622395033) (lf 3244331)) (node (node (lf 1532043) (lf 133056611369066) (lf 1532043) (lf 1532043)) (lf 1745097) (lf 63229100089443) (lf 3318163)) (node (lf 3825606697) (lf 5436448843) (lf 15906726093) (lf 102264245534736)) (node (lf 3288670225) (lf 102157552558725185994768402) (lf 66528306077753) (lf 14630469667))) (node (node (node (lf 95117487743115) (lf 119860592590926) (lf 95117487743115) (lf 95117487743115)) (lf 172627352576050) (lf 14698569931) (lf 3359035)) (node (lf 2214797329) (lf 98531217821732469624815622) (lf 1892455) (lf 3211625)) (node (lf 32438747488267) (lf 15906611405) (lf 1695919) (lf 10939990040)) (node (lf 63225610002451) (lf 7852499029) (lf 16443613405) (lf 100067235512366))) (node (node (node (lf 936845489248239752) (lf 133055269191766) (lf 936845489248239752) (lf 936845489248239752)) (lf 11658617006051033448476) (lf 14832853149) (lf 3195205)) (node (lf 1417379) (lf 14564270279) (lf 66527500754985) (lf 3457393)) (node (lf 1417261) (lf 62128917192783) (lf 132507057856721) (lf 136349643374616)) (node (lf 3825639445) (lf 14564384967) (lf 1056865) (lf 12214362166)))) (node (node (node (node (lf 106663500660870) (lf 15369453626) (lf 106663500660870) (lf 106663500660870)) (lf 12282388647) (lf 136903762043093) (lf 3391773)) (node (node (lf 1253401) (lf 15705350250) (lf 1253401) (lf 1253401)) (lf 680003) (lf 106390194929471084095537232) (lf 3408215)) (node (lf 96218610196615) (lf 129206509478091) (lf 15906726115) (lf 3383707)) (node (lf 26941189349415) (lf 132505178546321) (lf 66528306159669) (lf 11678277678))) (node (node (node (lf 756688309946753158) (lf 1876163) (lf 756688309946753158) (lf 756688309946753158)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3440943)) (node (node (lf 119859250954378) (lf 136355683172466) (lf 119859250954378) (lf 119859250954378)) (lf 1876181) (lf 133606435250403) (lf 3490145)) (node (lf 12416524455) (lf 7315529805) (lf 132507057627309) (lf 117657408552976)) (node (lf 132503030849709) (lf 133605361377491) (lf 13872528070710125199416) (lf 1335397))) (node (node (node (lf 918828892453707914) (lf 126457662455886) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685107379) (lf 53332555817037) (lf 3506491)) (node (lf 10625756950164750401552) (lf 127008023109831) (lf 1612345848116297798) (lf 3359083)) (node (lf 90067113590792198824411146) (lf 1695823) (lf 62129722695729) (lf 10201096216)) (node (lf 102816619602099) (lf 14832836821) (lf 16376496316) (lf 113261375242286))) (node (node (node (lf 15944596496403) (lf 15369715802) (lf 15944596496403) (lf 15944596496403)) (lf 12685058205) (lf 123709890863261) (lf 3342661)) (node (lf 1876137) (lf 15638077641) (lf 108807751456828358694338600) (lf 3391859)) (node (lf 4094042157) (lf 53331750395921) (lf 64329148555347) (lf 100066027552796)) (node (lf 12685058227) (lf 53332287348821) (lf 3285391) (lf 119858981978166)))) (node (node (node (node (lf 4765048839) (lf 133053390143546) (lf 4765048839) (lf 4765048839)) (lf 3825655849) (lf 123709622509721) (lf 3178789)) (node (node (lf 10330573028833030774792) (lf 16242221170) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1728707) (lf 123709890961617) (lf 3539287)) (node (lf 127005875298439) (lf 129207314800843) (lf 1062978719843958954) (lf 3506559)) (node (lf 96768768688294) (lf 50033618231379) (lf 136905641320661) (lf 12483584058))) (node (node (node (lf 352267) (lf 15705071722) (lf 352267) (lf 352267)) (lf 833265998702641304) (lf 51133398278219) (lf 3277107)) (node (lf 14832607389) (lf 56630151028807) (lf 827491) (lf 3309923)) (node (lf 15637815465) (lf 100344827939109294114947084) (lf 1974503) (lf 15369109520)) (node (lf 1080961229026328744) (lf 1089990970954113218) (lf 136905641238713) (lf 15704342563))) (node (node (node (lf 5301985287) (lf 136353267253326) (lf 5301985287) (lf 5301985287)) (lf 1548349) (lf 53332555702301) (lf 3375425)) (node (lf 417827) (lf 5436416071) (lf 15638257891) (lf 3506539)) (node (lf 96218878664843) (lf 12322848423588720623686) (lf 13577380161132188991536) (lf 119856968712216)) (node (lf 837769598330101922) (lf 1761367) (lf 134156258083004) (lf 11677769774))) (node (node (node (lf 116560313417877) (lf 133055537627226) (lf 116560313417877) (lf 116560313417877)) (lf 4094107681) (lf 8265136760400524181660) (lf 3342663)) (node (lf 1026919682631073954) (lf 15638012041) (lf 136904835915945) (lf 3539315)) (node (lf 11879686315) (lf 62128917192721) (lf 1666395641519816754) (lf 113260167282716)) (node (lf 12685058197) (lf 66526963769431) (lf 3449251) (lf 126456051843126)))) (node (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 3825639449) (lf 136904298930389) (lf 3309861)) (node (node (lf 1794205) (lf 131956831289446) (lf 1794205) (lf 1794205)) (lf 1646787) (lf 15101296848) (lf 3473755)) (node (lf 1384489) (lf 8634004080183119200394) (lf 62129722466349) (lf 9663963152)) (node (lf 3288719377) (lf 63228026216531) (lf 16712114389) (lf 13825064995))) (node (node (node (lf 1663115) (lf 16241942642) (lf 1663115) (lf 1663115)) (lf 1116994424494424216) (lf 1558297154224275530) (lf 3473719)) (node (lf 53328528777241) (lf 56630151012359) (lf 1876195) (lf 3424615)) (node (lf 1400875) (lf 13758980237) (lf 1925327) (lf 133050571571216)) (node (lf 63225878454323) (lf 7852433491) (lf 136905573990584) (lf 16241279011))) (node (node (node (lf 5436219409) (lf 15369683030) (lf 5436219409) (lf 5436219409)) (lf 33539064504349) (lf 15101305051) (lf 3506497)) (node (lf 1466531) (lf 7047094345) (lf 66528037642343) (lf 3342701)) (node (lf 6862972516324592599178) (lf 1712209) (lf 16175177937) (lf 126454038577176)) (node (lf 3825639475) (lf 1540282755513507910) (lf 8658034785) (lf 131953073193006))) (node (node (node (lf 12282175623) (lf 126458870415456) (lf 12282175623) (lf 12282175623)) (lf 1441184869865881632) (lf 6376087639) (lf 3391821)) (node (lf 56628540153895) (lf 58829174317131) (lf 8855486620552901755048) (lf 3252619)) (node (lf 12685025453) (lf 114912858284177) (lf 134156727894226) (lf 10469810204)) (node (lf 31339772796967) (lf 66526426882073) (lf 3383707) (lf 136351656640566))))) (node (node (node (node (node (lf 1597575) (lf 119859250413626) (lf 1597575) (lf 1597575)) (lf 101717107957927) (lf 66526963769369) (lf 3424537)) (node (node (lf 1761463) (lf 15435874405) (lf 1761463) (lf 1761463)) (lf 1597507) (lf 53332555800609) (lf 3162451)) (node (lf 88858040197222780681601030) (lf 99739700883462732043010058) (lf 1630362445917470762) (lf 3219847)) (node (lf 15906218125) (lf 132505178579089) (lf 133605831098546) (lf 133051376877596))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 94300641405253634983526424) (lf 136904298930329) (lf 3309867)) (node (node (lf 1794187) (lf 136355146301546) (lf 1794187) (lf 1794187)) (lf 1876169) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 7046832169) (lf 6241755211) (lf 15906726061) (lf 9664225296)) (node (lf 7583703081) (lf 120410953392339) (lf 66528305946681) (lf 14631067738))) (node (node (node (lf 112709673787531) (lf 123159127523406) (lf 112709673787531) (lf 112709673787531)) (lf 172627352576042) (lf 120960977617098) (lf 3391803)) (node (lf 53328528744465) (lf 118211393167559) (lf 57731273482311) (lf 3228009)) (node (lf 58827831894059) (lf 14832738445) (lf 1080992568866095278) (lf 95667712540696)) (node (lf 63225878437907) (lf 14564368595) (lf 16443482301) (lf 102266258800686))) (node (node (node (lf 114361021636748) (lf 136353804124246) (lf 114361021636748) (lf 114361021636748)) (lf 12685107381) (lf 15101305045) (lf 3227973)) (node (lf 1482915) (lf 15638012103) (lf 66528037642313) (lf 3482023)) (node (lf 3288703019) (lf 53331750412305) (lf 132506789224625) (lf 10469269532)) (node (lf 7852204085) (lf 14430134471) (lf 3162371) (lf 13087719478)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 101167352135846) (lf 119311441764505) (lf 3490077)) (node (node (lf 31337759285257) (lf 16107044965) (lf 31337759285257) (lf 31337759285257)) (lf 811075) (lf 106390194929471084095537184) (lf 3424599)) (node (lf 100616656707719) (lf 113813212455051) (lf 15906726091) (lf 3408255)) (node (lf 3288719403) (lf 132506252353681) (lf 13724904574675183108148) (lf 12214255651))) (node (node (node (lf 900812294115631238) (lf 15435874371) (lf 900812294115631238) (lf 900812294115631238)) (lf 136901614297241) (lf 9150562459341049888920) (lf 3457327)) (node (lf 1286173) (lf 1026937276964864194) (lf 8634112179769926238370) (lf 3514795)) (node (lf 15637749927) (lf 5436448781) (lf 15906480301) (lf 119856431841296)) (node (lf 97318524493969) (lf 981902380739748034) (lf 13872528070710125068344) (lf 1876131))) (node (node (node (lf 5301739531) (lf 128656685744206) (lf 5301739531) (lf 5301739531)) (lf 12685107371) (lf 53332555816989) (lf 3522875)) (node (lf 1335331) (lf 8486430125394151096454) (lf 1612345848116297766) (lf 3391851)) (node (lf 90068884478223274941366282) (lf 5436465227) (lf 62129722499121) (lf 13087473688)) (node (lf 133602945179827) (lf 16443449557) (lf 16376365244) (lf 117659421818926))) (node (node (node (lf 29139004497941) (lf 126458467762266) (lf 29139004497941) (lf 29139004497941)) (lf 12684992669) (lf 15101304989) (lf 3162439)) (node (lf 1482925) (lf 14027399305) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 3288702989) (lf 62127843418129) (lf 64329148424243) (lf 102265050841116)) (node (lf 16443154611) (lf 66526426882133) (lf 3293443) (lf 123157516910646)))) (node (node (node (node (lf 1122439) (lf 136351925076026) (lf 1122439) (lf 1122439)) (lf 3825655833) (lf 136903762043081) (lf 3195173)) (node (node (lf 972878684850651272) (lf 16643981413) (lf 972878684850651272) (lf 972878684850651272)) (lf 1859779) (lf 123709823844560) (lf 3211609)) (node (lf 6715398561535624495238) (lf 120410416439435) (lf 1941613) (lf 3539327)) (node (lf 1450033) (lf 63227757764691) (lf 136905641320629) (lf 548899))) (node (node (node (lf 614411) (lf 16107044931) (lf 614411) (lf 614411)) (lf 1116994424628740264) (lf 12765570287955625001034) (lf 3359031)) (node (lf 990895282651824268) (lf 56630687899719) (lf 860261) (lf 3342691)) (node (lf 12416524425) (lf 14027432139) (lf 1974479) (lf 126453501706256)) (node (lf 1466419) (lf 1744981) (lf 136905641107641) (lf 15704809578))) (node (node (node (lf 1216014781417340934) (lf 119861129461846) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 4094124085) (lf 12839352759550854397980) (lf 3408193)) (node (lf 811043) (lf 5973286983) (lf 128108608643271) (lf 3539307)) (node (lf 102815948431499) (lf 14027448523) (lf 13577380161132188794928) (lf 123155503644696)) (node (lf 1089971177462849698) (lf 48934106587207) (lf 1056863) (lf 15369355310))) (node (node (node (lf 1253511) (lf 136354072559706) (lf 1253511) (lf 1253511)) (lf 4094042145) (lf 6510338139) (lf 3375433)) (node (lf 1368103) (lf 8560262142083443769480) (lf 136905372803273) (lf 3277173)) (node (lf 12684992683) (lf 123709085573325) (lf 1666395641519685682) (lf 117658213859356)) (node (lf 16443220149) (lf 53332287348761) (lf 3482023) (lf 128655075131446)))) (node (node (node (node (lf 1630343) (lf 14362894422) (lf 1630343) (lf 1630343)) (lf 8120639541) (lf 123709622493337) (lf 3326245)) (node (node (lf 12550643851) (lf 133056342933606) (lf 12550643851) (lf 12550643851)) (lf 1679555) (lf 15101264080) (lf 3490139)) (node (lf 3288670247) (lf 8634058123378647646346) (lf 13429720636300764741676) (lf 10939924496)) (node (lf 7583703087) (lf 50033618214931) (lf 16712114357) (lf 13825761358))) (node (node (node (lf 15944059559947) (lf 16643981379) (lf 15944059559947) (lf 15944059559947)) (lf 1531963) (lf 121510733439179) (lf 3522871)) (node (lf 2214830097) (lf 56630687883271) (lf 1908965) (lf 3457383)) (node (lf 32438747504683) (lf 14832771277) (lf 1925295) (lf 136349106503696)) (node (lf 63225475784723) (lf 6241853525) (lf 1121530463204868280) (lf 16241680498))) (node (node (node (lf 82209907429036952849055752) (lf 126458199326806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 33539064438813) (lf 123709890977949) (lf 3522881)) (node (lf 1859747) (lf 7047159881) (lf 62129454243913) (lf 3285391)) (node (lf 8633859947400709554314) (lf 53331750412365) (lf 16175177905) (lf 128653061865496)) (node (lf 4094074931) (lf 1540282755446358086) (lf 1056889) (lf 133052584837166))) (node (node (node (lf 14429659271) (lf 128657893703776) (lf 14429659271) (lf 14429659271)) (lf 1441222253529727024) (lf 6376087631) (lf 3408207)) (node (lf 30239724199943) (lf 58829979639883) (lf 9150634525732254580904) (lf 3375481)) (node (lf 11879686285) (lf 132506252353743) (lf 134156727894194) (lf 15369207836)) (node (lf 1396146674501828646) (lf 66526963769429) (lf 3162383) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147a457c3ad07d1 0x67c39048b18972 0x11ec1aa48b38352 0xa3c26648b586ca) (w 0x35c26748b78512 0xbac15748b981a2 0x22f638686b89177 0x221245fc7030c59)) (q (w 0x1d72460c87d09ba 0x1c3432a48c3880e 0x22042038760918b 0x17ec32f48c79156) (w 0x2284461887c8cbf 0x232638187009187 0x1c0c37148cb8cb2 0x6a414248cd8e02))) (q (q (w 0x234620c82ae919f 0x1aa2469c70d0c51 0x235624987010e06 0x176246bc4dd0b55) (w 0x1bfa46cc5fd0e16 0x1c3435348db8e1a 0x237e386870a91bb 0x124c470c5d90d4e)) (q (w 0x239645e86fe91c7 0x239e26e88d7099a 0x1872322c70d0c89 0x23a6070866b0d4a) (w 0x17dc35f48eb8536 0x1bfa477c4d311db 0x23c62ec88df91be 0x231431448f391ae)))) (q (q (q (w 0x236e46d86368c53 0x22ea47ac315088d 0x1c3437048f7866e 0x17642ac870b11f3) (w 0xde41be82ae91f7 0x199c37e86da86f3 0x181247ec29b0a3e 0x4040c946058d5e)) (q (w 0x24060cf828491ff 0x240e439844f0f09 0x1c5a482c7150bb1 0x1e22483c5d90bf6) (w 0x96c3c2490984b6 0x11dc23c88569217 0x216423e8868921b 0x16a42ac490d921a))) (q (q (w 0x1b8414284930b53 0x32487c6550d4e 0x1c14319491181ba 0x72607081c90c2a) (w 0x1ae2319c21903fd 0x7ac0ea48f991f2 0x5dc0bd85cc9227 0x245e3228654922b)) (q (w 0x160248cc41b0b81 0x109424f491b8b26 0x247e27b85b8923b 0x248640f87a30019) (w 0x1974491c6af0d59 0x1a0a493c491124b 0x109c2e146838dce 0x24ae1c4849e9253))))) (q (q (q (q (w 0x18ea342c6af0d09 0x24be101892d8bea 0x1a9c34cc70d0d31 0x17e62fc864c9263) (w 0x1a7a323c7090c8d 0x179440445f98bf2 0x24d62f288689267 0x1e9e41187a70019)) (q (w 0x32493c9270505 0x323d5c7ab104e 0x2643cac8010f2a 0x24e61bd82ae926f) (w 0x126c24f846b08ce 0x24e622d89389277 0x127249ec7110bb1 0xabc235893f86ee))) (q (q (w 0x250649d8425083e 0xaba483c9070c7d 0x2516235894388ce 0x215a207c40f11a1) (w 0x210a468c47f0902 0x217440f89479282 0x18ba4a4c47d08fe 0x9c42e6494b8bee)) (q (w 0x3c407984c10986 0x11ec2408858929b 0x25461088202929f 0x1fb24a9c377055d) (w 0x21b24aac7eb08fa 0x324abc85d08fa 0x29c00647af8f5e 0x207c3d1885712b3)))) (q (q (q (w 0x111a4adc47f0902 0x18da4aec293052a 0x232c2d7495f8e1a 0x258e4af865492c3) (w 0x6dc12249658406 0x130426185ca92cf 0x127422388f712d3 0x1c0c347496b88ba)) (q (w 0x25be386868a92db 0x324b8c3dd0dfe 0x1c4a4b9c7e70f22 0x176431789758dce) (w 0x18c62fd86308c5f 0x25de3f5821910cd 0x1ff24bcc463055d 0x25ee3f787eb07ea))) (q (q (w 0x25f63f782191109 0x38432087070c2d 0x1fcc4a087e88c83 0x294006497f8fce) (w 0x18d23c8c7e70f22 0x72e30d81cb0bda 0x17b642e87a301e9 0x173231ac6630535)) (q (w 0x187a3d1c4c10986 0x23a22f9c0e10be6 0xf7230fc29b03ca 0x164c2de468b8d16) (w 0x15fa4c0c42711d3 0xa0a4c1c4bd0986 0x11e44024985924a 0x2943d349879012)))))) (q (q (q (q (q (w 0x191c31c49898152 0x15fa4c6c2451317 0x11e4248498f8b26 0x264e1c489449323) (w 0x1a3434dc7090d35 0xabc1c18496932b 0x17042ce84f7128a 0x177c43349978b7a)) (q (w 0x1fcc4c987f89333 0x164c2dc49938fce 0x176c2f088849337 0x17942ef8884933b) (w 0x22fe45f863a933f 0x111a168c29105a1 0xe7443749a1862e 0x1c2a4d2c89f1347))) (q (q (w 0x269e2ec8283118a 0x26a6407825b0f01 0x26ae3c3825b1029 0x15624d6c4dd09a1) (w 0x190411348f991f2 0x1f2c0064641912e 0x1e7c00649af8f1a 0x129443f479f9036)) (q (w 0x12f4261857c9363 0x46606c81189367 0x22aa4dac6af0e29 0x26764ce88810bba) (w 0x26de25f84c30b75 0x1f824dcc5f70dc9 0x91a4ddc7cf07ea 0x3ac11c49bd828e)))) (q (q (q (w 0x67414242398476 0x26fe38186ee8477 0x231436646498c92 0x3bc11b46cd8502) (w 0x40443748c581d2 0x21400649c18fda 0xa0448b82449387 0x211c23f8868938b)) (q (w 0x272638285e6938f 0x272e07080010c2a 0x16ba4e6c1410292 0x1c2437649cf8b16) (w 0x1bb438486ba93a3 0x274e10c88a68d77 0x179e2f485e70001 0x16c22f4c98b0409))) (q (q (w 0x18aa46dc20311b6 0x8643b2498b8e12 0x245c12349d5842e 0x1f824ebc281122f) (w 0x1f124ecc817028e 0x11ec42249db8432 0x9224e3c9c708ee 0x17ec32749dd8386)) (q (w 0x193e10b87528bf7 0x12c24efc10109a5 0x18f2258c0df097a 0x13240ff49e18bee) (w 0x211c23c884293c7 0x279e10c828493cb 0x196a4f4c4dd0b61 0x96c4e249eb8bee))))) (q (q (q (q (w 0x27ac37249c58bae 0x173a4f5c2850dcb 0x172a4f6c58904aa 0x70c4e249ef8a46) (w 0x27c610c8840938b 0x25e24f9c1c30af1 0x27d6223897988c2 0x16824a7c94f13c9)) (q (w 0x258c10049e5879e 0x1bb24fbc28112c7 0x16242e746ed9316 0x27e616389789317) (w 0x192c4fdc6e70da5 0x7dc2e5464b8a16 0x278435f49fd8ba2 0x172c0fb85a093c3))) (q (q (w 0x70c12249ff8ba2 0x280e0a385089403 0x18e4367c7090d9d 0x1eac23d879e940b) (w 0x28261e583b0940f 0x1b42505c5170ba1 0x1414377c6ef0e06 0x17ec1214a0d8ae6)) (q (w 0x284608081fe941f 0x284e43e847710dd 0x1a1a50ac3d30ba1 0x136c26646878e0a) (w 0x19e63828678942f 0x24e250cc8410019 0x24e624d849f08b2 0x1cea467c5d7119d)))) (q (q (q (w 0x67c50dc7dd033a 0x22cc50d4a1d8316 0x286e26d85b89167 0x1af250fc96f0dc1) (w 0x116c15746bd8e06 0x288e205849a9443 0x64c26785030aa9 0x28961e782ae8a07)) (q (w 0xaba513c3cf0935 0x64a514c40b0822 0x28ae10188bf917e 0x8f2516c423055d) (w 0x23942674a2f81d2 0x28c60f6827091cb 0x8d2519c4591441 0x257c3704a358262))) (q (q (w 0x13444f08202946f 0x28ee2c485b89473 0x28f610884db0b81 0x1b8431686bf0a05) (w 0x18f42fe85f50bee 0x137410186370c76 0x140e08085d70436 0x13f22fac1eb0469)) (q (w 0x17de2dc85bd0272 0x140a2fec59d0b71 0xf4c24d46378342 0x28fe1ab849c8c77) (w 0x111a520c9fb0a11 0xdec4a94a4388ba 0x29161c0835a92a7 0x1f9c3a786371081))))))) (q (q (q (q (q (q (w 0x20d4043807b0826 0x150429e83e91062 0x26bc29b88390522 0x207c52287290a8a) (w 0x2c148882308fa 0x11f44904637800e 0x1d140064a478f4e 0xa5431b47458e9e)) (q (w 0x11fc43646378526 0x1b8c2ac4a499096 0x293601880629497 0xa6c00089c90cc5) (w 0x1b401280210cc7 0x2e4049809500e2 0x27264a2849c804b 0x293e2a1853f095d))) (q (q (w 0x29460dc81c11395 0x137408088f9099d 0x215423f887691f3 0x23e62eb88f894a7) (w 0x3252ac3c90935 0x11fc3cf40e381c6 0xe241574a578f4e 0x1fb423f87e894b3)) (q (w 0x1d4423f875494b7 0x297e251857e94bb 0x298624f833f0935 0x298e15182a9085e) (w 0x2344422847d1085 0xf3c29885ca91a3 0x8441074a65855e 0x29a626d85ba94cf)))) (q (q (q (w 0x29ae3cf84811241 0x126a536c1970ad1 0x1174537c49d05d6 0x29ce12a85d094e3) (w 0xabc53ac3cf0b95 0x111a53bc3830aba 0x120440d4a79878e 0x12043954a7b903e)) (q (w 0x12043e74a7d8e5a 0x164c2e54a7f8f9a 0x2a0e176849e9503 0x2a16402847d100d) (w 0x14dc53e819d14fd 0x290c31b4a7d9166 0x21ba31bc293052a 0x1f42543c85f08fa))) (q (q (w 0x1d52544c7cf08fa 0x21ca545c75308fa 0x12ba546c86308fa 0x11ec3e944af897a) (w 0x26142474a8f8f9a 0x2a4635786e8930b 0x173a549c3d30af9 0x105c2dc4a9588ba)) (q (w 0x4e42de4a9789f6 0x72c07041398b72 0xcfc1a380648397 0x2a6e0e985869533) (w 0x177c44084131155 0xe1424e4a9d8bca 0x176446f85ae953f 0x2a86470848e91bf))))) (q (q (q (q (w 0x10dc551c69b0e1d 0xc043314aa58bb2 0x6142e54aa785f6 0x111c01e831c9553) (w 0x177c4b08280863b 0x2aae2f185d892c3 0xba600d82e90061 0x2ab61cf83950cc5)) (q (w 0x2abe212841f055d 0x2962516c41d1459 0x1b9c34e4a598706 0x7dc129469d8da6) (w 0x23542d846d383de 0x23aa373c4dd080e 0x123a46ac3970376 0x1bca498c4391262))) (q (q (w 0x2ac634f85730d5e 0x15fa548ca910d59 0xdc42a94ab383a6 0x241c1004ab589be) (w 0x2ade1b28552920f 0x2ae605e80990ed5 0x123a55dc3610925 0x4ac08c4abd880e)) (q (w 0x17644da8692957f 0x1c3e38785d8936b 0x2b06227826b0ed5 0x173a345c70d0d15) (w 0xa6a561c4491582 0x61c05b466d8cda 0x1a2e34586a6958b 0x13342ec89750d7d)))) (q (q (q (w 0x1d1a35fc7dd09ba 0x15942dc49758102 0x2b26286857c958f 0x1c2e38588dd0919) (w 0x2b22349c6af0d25 0xf3c31d48dd8b32 0x2b261ae83548c77 0x924565c5fb0e2d)) (q (w 0x1f2c4ac4acd8bb2 0x23342a949598f1a 0x1f643ee84dd11ae 0x18fe330863e919b) (w 0xfa2330c21b120d 0x3245504acf803e 0x1f741b288cc95a3 0x2b4e12987c6919b))) (q (q (w 0x126a56ac35d0939 0xb3c1f44ad787d6 0x2b661f582cf959e 0xaba56dc22d0b81) (w 0x1f2c46e8add8a4a 0xd942ab48dd8fae 0x2b8620985f695bf 0x462571c413092d)) (q (w 0x17da572c20f003a 0x149415783c70796 0x2b9e46e87cb0fae 0xae42a98a1f07b1) (w 0x1f3250fc5e106ca 0x26ec50f8ae98a7a 0x149415783a90f9e 0x1f7457387e109ba)))))) (q (q (q (q (q (w 0xe4c28b87cb0fae 0x1f4c23b87d911ba 0xeac56e4a1f8a66 0x1f2c46e8a1f0fa2) (w 0xd0424b4a1f8fae 0xd0424e4add868a 0x2bae50f834515cf 0xabc52ac3c714a9)) (q (w 0x23743e587d715d6 0x1a9437c48dd943e 0x79c14d858f0cd6 0x154c2d585b106d6) (w 0x178437086ff156a 0x13742664a1f89ba 0x237629d88dc95d7 0x324576c07b0e8d))) (q (q (w 0x199e333829a95df 0x16e2578c4f10b71 0x2aac3ee4af38796 0x123435686af0e2a) (w 0x23742c985cb0892 0x1f2c16783eb08ee 0x14f43ee87cd06ca 0x1f2c3c689c295eb)) (q (w 0x120c54785d88f1b 0x123435686af0e2a 0x2a3c167836507d6 0x111c224853d0f9a) (w 0x120c57a87d10622 0x1f743eb87cb055e 0x104c29e82ce8d5b 0x1ab63e586ad0fa6)))) (q (q (q (w 0x17843e989451501 0x123238ac7cb0fae 0xd9415c84790d16 0x270e1f58a608d17) (w 0x2bd6188845b088d 0xf7257bc12f09f9 0x1f32347c7030d1e 0xfac29e87d30d16)) (q (w 0x2a042fb844908d6 0x1f2c15787d90b26 0x1c5435687cf0fae 0x10c2345c8dd0fba) (w 0xa6a356c3e90102 0x128c2be466b8cd6 0x2bee04387c495f3 0x147c38181711495))) (q (q (w 0x16ac46686d90e02 0x15f435985890e0a 0x1e2c3e484a30956 0x176c280856b0faa) (w 0x1f741b287d909ba 0x233622485ca8a3f 0x162438686a7091a 0x176c26688e70d72)) (q (w 0xd9423b87d909ba 0x16242e546b98fba 0x239e03d84308e1b 0x1a2c3e5853d059e) (w 0x1c0c3888aaa9497 0x11fc1f585ab0e02 0x162429e87cd059e 0x237452589450b96))))) (q (q (q (q (w 0x13742ed87d70f96 0x1f643ee868b0fc2 0x1c4618889f48e03 0x1f3415c851f0d71) (w 0x1f6446e89bb0a7a 0x1f3c3e887e10646 0x147e3eb87cb0e22 0x13742ed89710b55)) (q (w 0x162456b87cf0fc2 0x25143e685cb0572 0x2a2428f87d30a7a 0x1c443e887010f9e) (w 0x1f2c15787d911ba 0x147e3ee868b0fae 0x1762345c17111f9 0x48c27746b98e26))) (q (q (w 0x147a091c4cd09a6 0x1c2c2ec451f8a66 0x17dc1e68a808e03 0x165446e87d70a66) (w 0x1c4621085bc8e17 0x147a34fc6af0d3d 0x2b2c2ec470b8e16 0x23f647987dc8e27)) (q (w 0x1f624b8c6bf0fb1 0x166428f48fd91fa 0x147c1e685ca9497 0x1afa555c8dd1496) (w 0x1f843ec87cf0572 0x1f34299857d0946 0x1f2c29e82cf0a7a 0x1afe5558a4b0e16)))) (q (q (q (w 0xb3a525c4610b95 0x1f2c5478a7f0816 0x1afe28f86bf0a7a 0x25d2389c7130489) (w 0x172a4bac9db044a 0x2a3e2cc89db88ce 0x1242555c5dd0fa6 0x2aac35f4acb91c2)) (q (w 0x237428f870b0fc2 0x1afe1ae85588a3f 0x1c2e2ec8aa30871 0x2a8e24e83cd093d) (w 0x25c2555c9450b95 0xae41aa4afd8572 0x2c0615c88b495ff 0x147a166c2cd07d1))) (q (q (w 0x2c0e52a851f8a76 0x127a582c7cb075d 0x2c1419f8b0787c6 0x1f2c58182af08b6) (w 0x147a584c51f0fae 0x2c14584849b07c6 0xa12581c51f1606 0x116c24d4b05842e)) (q (w 0x2c2e12387c69613 0xfac586c9b507b1 0x29fc15782b91612 0x2c0c1d683ab0f9e) (w 0x147c1c987cb0fae 0x147e29e87cd0fb2 0x1c5638a85db0fc1 0x237429987dd0a3e)))))))) (q (q (q (q (q (q (q (w 0x12c614b84b08a3f 0x762257c0df095d 0x36408b41d981ba 0xebe14a83ae822f) (w 0x12ca2d0c4c30b41 0x3740eb44b381be 0xece14a83b283af 0x5820aec0db02b9)) (q (w 0x36c0af416181b6 0xc6e149831a82bf 0xed21d8c2950761 0x36408d43b5852a) (w 0x75606e81d48237 0xc7a0b1c0db02c5 0x1304298431f8526 0xc8614983208a63))) (q (q (w 0x13f247bc29311ed 0x12fc27f44fd897e 0x37606e891289ff 0x2792489c2951411) (w 0x37c52749e58986 0x293e2f18a9c9413 0x235a0a7c0d3029d 0x12dc27548d78bb6)) (q (w 0x163e25d858e89d7 0xc22162c2890589 0xa2c18343098516 0x5460698150860f) (w 0x13ba276c4b709d9 0x12ec2c844ef896e 0x41e06881068b23 0xe92290c4b90a41)))) (q (q (q (w 0x34c0a643a5851a 0x4260688108829b 0xb02161c2890585 0x35c25442c18512) (w 0x129e06b84a68953 0x2862255c0d70955 0x3540e447c38f86 0x19063e086408393)) (q (w 0x2a9a4e6c0d31399 0x125453b4a198516 0x26162f2898494ef 0x24c254ec28d1559) (w 0x26dc4cb493188ee 0x1b9e2ee86e6932f 0x2352487c5df121d 0x17bc00048d5851a))) (q (q (w 0x17c62f880008bdf 0x382000c5eb0001 0x185c07045eb8c2a 0x185e30c80e08c2b) (w 0x38230cc61b01c1 0x199414d40e18c3a 0xa6e334829a8c37 0xcd2170c67705c1)) (q (w 0x1c5c2ec43358cfa 0x1836384860c8bb3 0x181a19ac7090669 0x1abc30446078e06) (w 0x183e357860e8c13 0x19ba30ec7050d65 0x1c142ff46658e0a 0x188638286208bff))))) (q (q (q (q (w 0x2311c7050c45 0x1c1c30a40018e0e 0x186e383861a8c2b 0x185a334c6fd0d8d) (w 0x1bf433346178dfa 0x186636f86188ccf 0x180a14dc6df0535 0x1a9433946038d4a)) (q (w 0x17be35285ee8cdf 0x190a335c6a50cd5 0x194c2f846438ca6 0x36606c800c8be3) (w 0x32073c0e70019 0x33c00640df81be 0x36e06d800c819f 0x32072c0e50019))) (q (q (w 0x1ecc00646538f5a 0x19de3df800c8ce7 0x3233ec7bb0019 0x1edc00646a58ed2) (w 0x3638f800c8d5f 0x3d2002c00501e9 0x1e6c07a40098012 0x12a614784a881eb)) (q (w 0x12aa253c28f094d 0x12d425444ab851e 0x129e25a84a68953 0x1eba255c4b50955) (w 0xa5c25746b3905a 0x12ce25e84b28d8f 0x37a36fc4bd1411 0x1e6406740df852e)))) (q (q (q (w 0x194e4158652819f 0x19ca07ac82d01e9 0x20f433b46739062 0x19f641c867c8cef) (w 0x1aba352c7730d49 0x1ca400646af906a 0x1bf61c48a76801b 0x19aa381c0d511a9)) (q (w 0x125a1f7c3f907de 0x14ec28f47058672 0x1c1e17f8afe8a3f 0x372384c3c70935) (w 0x12bc2be47178412 0x18ec28f87cb0e3f 0x29543e587d7055e 0x18ee3e587d7055e))) (q (q (w 0x1da600480051221 0xa023cdc35b0f99 0x1a6c38747ad84b6 0x1ece17f8aa48f5f) (w 0x12741c183770a8d 0x18ee28f863b08d6 0x138e27184e511d5 0x83c3dbc083157d)) (q (w 0x1f5c3e589448f77 0x236432a47bf893a 0x1c3c34d843c91ab 0x29de37285569413) (w 0xd041c187150fb9 0x2a4e1e48a928e2b 0x2a962bf83cb0b0d 0x2a9e482869f0875)))))) (q (q (q (q (q (w 0x15043e64aad85fe 0x141428b89da957f 0xbfc25186b913f6 0xd3418e87d1144e) (w 0x1f5c15784670fb6 0x18ec55f851f0f96 0x2bfc513857c95ff 0x1f2c3eb82af08ce)) (q (w 0x282617f8a0895ff 0xabc233870915fd 0x14c2384c7cb0fae 0x2c0e2e78aff830a) (w 0xc743e84b0993b6 0x1f3453f847f0752 0x119c38485410f96 0x1f5c157863b0a3e))) (q (q (w 0xd7424f47098f96 0x2c4604180de961f 0x10ea589c37f0939 0xebc2be4b1585fe) (w 0x2c6604187c4962f 0xa0a58dc46d153d 0x23541424a7794ee 0x2c7e32a8282963b)) (q (w 0x2c8614288cb0b61 0x2c8e0048005135d 0x2c960db83930b01 0x2a02593c2b31539) (w 0x2a7421e4ae795ce 0xd54009804f0566 0x241417f869b0d0a 0xddc39087cd0e1e)))) (q (q (q (w 0x1e2c3ea835d070a 0x147c24e87db0646 0x2ca63e7870908d6 0x1d1c57d821b11bd) (w 0x162453083eb082a 0x1f5c3e583411556 0x12743848b290fc2 0x2b8a57dc70908d6)) (q (w 0x2ca457d8a810682 0x297a57dc70908d6 0x1a4c1ed4a5f836e 0x1c244e18b29920a) (w 0x111c1c983ad0f9e 0x2bec3e8845b066e 0xe4c1ed49c38e12 0x162412a89609657))) (q (q (w 0x1f4422d849c965b 0x270e4e1870915f6 0x298257dc09d0ed5 0xcdc2234b2f884e) (w 0x1f4423f8abe9663 0x2cd62a08a7e9667 0xeb422383130f19 0x270c599845b166a)) (q (w 0x2c22189c63b0e12 0xabc23385990a3e 0x18ec29a87cb0fae 0x147c38a87be8a3f) (w 0x1f5c4a143138626 0x26fc340451f8f96 0xe8c50c463b8ae6 0x1c5629987da8e13))))) (q (q (q (q (w 0x133421b869f0d81 0xa023dfc2ff0572 0x20c4d7494391aa 0x286628f849a9387) (w 0x2cce2e585170aa5 0xae41ec86911372 0x14f43ec87cd09ba 0x172c0c28a650a76)) (q (w 0x147c24e835d0b9e 0xe741e783eb0fba 0x1f5c157840b0f9e 0x2cd618987df0f96) (w 0xfac59bc39d1651 0x2cd43f04b398f9e 0x16242b94b359432 0x2cf633586c89677))) (q (q (w 0x127259fc5f10d95 0x28643eb87cb0dfa 0x13aa59acb350a3e 0x1a4230ac6150d8a) (w 0x12941ec850513f6 0x2d061ce82ff0572 0x19825a1cacf135d 0x1f1c04187c50386)) (q (w 0x111c01e80a9135e 0x28641e3841f0e8e 0x1f5c1578b350fa2 0x1f7c3f0851f0f96) (w 0x28fc53f4b358626 0x102c1e38a89088e 0x1f5c1578b350936 0xf6a28fc51f0f96)))) (q (q (q (w 0x2cd63e78a3f873a 0xabc28f841d1431 0x172a28fc7cb0fae 0x2d162ce8a199606) (w 0x111a5a3c59d0b95 0xf7c1aa839305f2 0x24f4482896d0d0a 0xa1437285589693)) (q (w 0x2d3620e849a9697 0x16825a7ca610a3d 0x2ac421b4b5183ee 0x2d4e03980b69563) (w 0x11ac24e834113fd 0x147c15483130fae 0x2d5e224870a96ab 0x2d462e58b510ba1))) (q (q (w 0x23342e788dd15fd 0x1f5c15785990892 0x1f7c3808b598f96 0x2a725adc7dd06ca) (w 0x142c45a82bb006a 0x1e2c3ea82ff1412 0x2414342870f0d9e 0x2d7629d87da9413)) (q (w 0x1ad4504c4a91412 0x1234273844b0cd6 0x241446489230b56 0x1f243ea87cf127a) (w 0x13143e683650fc2 0x186c33882c496bf 0x16ac45a84e70026 0x24f448288c90d0a))))))) (q (q (q (q (q (q (w 0x19c099806296c3 0x166c13783210012 0x12c2e585d10696 0x1f542258b608097) (w 0x131419187dd0f92 0xbfc1ea87e111fa 0x1a6421d43218fa2 0xbfc190848d0d4e)) (q (w 0x1f445ad87dd06ca 0x1f8447e8b5f16ba 0x1f445ad83230fba 0x19c45943218f9a) (w 0xd241a08557032e 0x1b8424688cd0a2e 0xd9448288d91246 0xe4c1f4434b8fba))) (q (q (w 0xd2a5b1c2b116bf 0x1f345ad83210b12 0xd9c02587208643 0x14d43ec870706ba) (w 0x1f5c224844f0ed6 0x14a43ed87d10f9a 0x1a6c3e882ff0876 0x1f6c48286850e1e)) (q (w 0xadc1ec404b8f9a 0x18741c9866b0952 0x87c2f5857d01c2 0x142428281430946) (w 0x233456185170f8e 0x1e2c3e487d5089a 0x13142754b5b8fbe 0x186c2be86c5095e)))) (q (q (q (w 0x10dc16e835f0726 0xedc2cc8b5b091a 0x16ac094804b055e 0x232434d86cf1246) (w 0x1c3c48288df12da 0x1f2c3ed82ff127a 0x1f343e487d50fae 0x14cc2a487df0fa2)) (q (w 0x2a92025c7cf0fc2 0x141415784a312ce 0x145c29487c704aa 0x11244668ac30b9e) (w 0xbfc2c487d70f96 0x14140b5852092cf 0x128c36d8b5b8a16 0xd841af857d0cce))) (q (q (w 0x10dc2468393072a 0x1a6c367892312ce 0x176438789050bf6 0x15243e487d505fe) (w 0x1f3c02587150b12 0x12e3ef87d10f9a 0x2c8a1cac97511bd 0x30c4c249678fae)) (q (w 0x2d961ca87e09647 0xabc1d485350e3d 0x112446689ef0a52 0x10da38fc7d70f96) (w 0xb3c3ed839305fe 0x14d438785330d36 0x16243e6871f0f96 0x1f44190804b16ca))))) (q (q (q (q (w 0x2b042e843218fbe 0x2cdc3e7471f8892 0xb1600982c49583 0x59c1234b37916a) (w 0x173c07087c704aa 0x1f542c4858d1586 0x15ca5b2c4490f16 0xbfc2538b65086a)) (q (w 0x19ac33886b5166e 0x137427484e70c36 0x1f243ea85530aae 0x17ec1b2844b089a) (w 0x1a1449e89bf0bb2 0x2d9646c86e1120a 0x145c5b3c70d0729 0x11241ea87e116ca))) (q (q (w 0x2dae29a87d896d3 0xbfc28b8505094a 0x11245b387e096db 0x148c5b687da96cf) (w 0x1c3c3678b6716df 0x1f343e98b690fba 0xd943804b679582 0x16ac09484ea8e03)) (q (w 0x2324252856d11be 0x1b1436d8b5b127a 0x1ecc1cc861b0cce 0x1c5438786cf05fe) (w 0x248c246836106be 0x1c563e487d5120a 0x2d9c3f087010fba 0x14125adc7cd0fa6)))) (q (q (q (w 0x148c3ed82ff094a 0x2d6c1904b678a2e 0xa02190c7d10fa6 0x1f842e8825512ea) (w 0x12941624b5b8892 0x1f6c17f850506aa 0x145c5b287dd0a46 0x197c367868516b6)) (q (w 0x1f842ec870f120a 0x121c242861b0ce2 0x26ec3e487d5089a 0x1f841ff83f50806) (w 0x2bb62038aec96d3 0x2dc62388473055d 0x1f845b9caed1375 0x22d4263855296eb))) (q (q (w 0x1a143708505166e 0x1c3c48288d90d9e 0x1f4c5ba832096ef 0x1f4c1f587008643) (w 0x17cc36e4b798fba 0x2d941ea8ac096f7 0x1f743f087d307d6 0xf3c5a84b658f9a)) (q (w 0x15ac5b28517119a 0x16245b04b658892 0x1f5446c834b143e 0x1f6c17f87dd0f92) (w 0xf543f0851711ba 0xbfc5ae4a1f8fbe 0x1f243ea8b6116bb 0x23f4262844b089a)))))) (q (q (q (q (q (w 0xf5450f88cd0b12 0x1f7c5ac82a90856 0x2de4226844b16ca 0x1f343f087d30fba) (w 0x1b3c5b64a1f87d6 0x2d6629187db0e1e 0x29d238ac5490e29 0x1c543e94a75879a)) (q (w 0x14125b0c3eb0fc2 0xbfc38786cf15f2 0x1f6c1578599078e 0x1f2c28b88dd0a52) (w 0x1ec2154af98fae 0x1f7c57c8a750862 0xc8450f87cd16c2 0x29d45a844318fa2))) (q (q (w 0x2d662b58b5915f3 0x32411286cd0a09 0x103c2be87470946 0x95402587d70f96) (w 0xbfc2cc83c70b9e 0x237429487db055e 0x1f843eb87cb0a2e 0x1f7c1f587d10f9a)) (q (w 0x16241ca842a8097 0x2d6402588cd14ea 0xfac50f84310892 0x1f343f087d30642) (w 0x19c4162404b8fa2 0x100c242861b06aa 0xe5606487468643 0xa02218c39d0879)))) (q (q (q (w 0x10d419046cd8192 0x87c2b988df073a 0x1ad407084a70b1a 0x13a427381a30cd6) (w 0xd942a9855709ba 0x24f44df89050d0a 0x112c22686b91372 0x120c1a6804a91bb)) (q (w 0x2dcc3804a1f8866 0x2d865b48b598fc2 0x15ac5a8851711b9 0x2d642248a1f054a) (w 0x1f543e4878b0fc2 0x163408f80e091bb 0x129446b84cf0ab2 0x2ddc59b851b09ba))) (q (q (w 0x24f446486bd06ca 0xbfc51f86b91372 0x19ac3388b6111ba 0x2d64226844b0c36) (w 0x1a143498a1f05a6 0x1e2c3e487d5120a 0xecc1f448dd8fc2 0x1c5259bc2c9143f)) (q (w 0x23743ee87e116ea 0x2d861c984388e2b 0x2d9c3ed82ff0641 0x11343e487d50a46) (w 0x26ea190c3f50896 0x1b3c190848716b6 0x176438786850cbe 0x1f7438a87e1120a))))) (q (q (q (q (w 0xf2c167432191ba 0x27fc2e582a514ea 0x1f5c3e58b6f0a6a 0x1b3c59a856b069a) (w 0x1124482870f0d26 0xc8446e87dd0e2a 0x1c560cb82848643 0x1f6a162c2c506a9)) (q (w 0x14cc3ee48dd955a 0x2d6646e8b5916b7 0x1a3e15c868f1279 0xb125b2c2bb07b9) (w 0xd941ea87d916ba 0x1f5430d86710fba 0x79c2c74b5d8f92 0x137446b8b678b62))) (q (q (w 0xb4c14d86f716ba 0x241446486850096 0x1f243ea87dd127a 0x10cc24187e1069a) (w 0xc845ac844b089a 0xea42be404b96ea 0x2da629a804a96bb 0x16aa5aec59916b9)) (q (w 0x7a41404b6796ce 0x176432f88df0b1e 0x131c1aa848912ea 0xb4c14d86f716ce) (w 0xbfc2828b5d055e 0x148c29487db095e 0x1f543eb87cb0a2e 0x112c22687df0f92)))) (q (q (q (w 0x1c3c367893d1192 0x131e3ec89050d0a 0x29b24bac9750fc1 0x25d446f4a6d86ba) (w 0x2da426388cd0b12 0xc845ac87e10096 0x10d445a404b96ea 0x28243ec44c787b2)) (q (w 0x1f243ea866b0d6a 0x1a1426382b30572 0x113449e890512da 0x2dac3ee44c78896) (w 0x12c3e784c70d6b 0x25d61908b5916ea 0x145c29185090fb5 0x1c7c12a8b0a9413))) (q (q (w 0x2a7401a8a090ba2 0x10d45b2835506c2 0x25b4367868507b2 0x24f438789050bf6) (w 0x1f744ba82b90bb2 0x1f5402587cf098e 0x2d6422684490f16 0x15fa025cb750642)) (q (w 0xc9c1aa43218b36 0x14cc18e44c78656 0x1f2c5a882a912eb 0x26ec34787ce9413) (w 0x2c2e11180e08d1f 0x199c5acc2b307b9 0x14125b4c4570d46 0x1a3c5b5435386a6))))))))) (q (q (q (q (q (q (q (q (w 0x2dae1b0866a8d1f 0x28242e583cb16a1 0x2db613c85569413 0x30c5b48b6f8662) (w 0x2dd61b287c90faa 0x1f243ea80c316d1 0x2dde136896696d3 0xc9c282856d07b5)) (q (w 0x2dd446f8b690662 0x1c3c367893d12da 0x248c24986b91372 0x115a2b6c365120a) (w 0x2dbc22bc6670d46 0x1f243ea86a38186 0x1f54061845696d3 0xe4c2be4b6f8f92))) (q (q (w 0x128c5bcc3db16eb 0x2dbc19883270a0a 0x2d645b488df0b12 0x14ec3ed856d0fbe) (w 0x1b3c49e896d0fb2 0x124c35c89b90e1e 0x1f741b289051246 0x1f843e789bb0d1e)) (q (w 0xae41ee456d8096 0x26ec3e7856d0d1f 0xf6a2b6c93d12da 0x24f44b6856d0776) (w 0xe922b6c7cf1376 0xe962ba857300d6 0xc261aa80370611 0x115c061834f0925)))) (q (q (q (w 0x15cc282858b05fa 0xb4c29a87d9094a 0xc741c983a7055e 0x145c29185290fb6) (w 0x1f543eb87cb1412 0x11243f0834d0f92 0x1b3c49e89bf0ada 0x1f4448289230e1e)) (q (w 0x1a8a504c56b0096 0x1f5446f85ab09ce 0x26e449e88c90f92 0x241449184930d72) (w 0x137433782c48d47 0x115c19381a301c2 0x155c27484e70186 0x163438685170aa6))) (q (q (w 0x1e2c3e487d50d46 0x1ae44dc86850892 0x241449183650926 0x2d4428b8b6c858b) (w 0x124c16283b7139e 0x15ac50487dd06ca 0x15b41ea84490fc2 0x2414491893d1192)) (q (w 0xb1602586b91372 0xeb4223803d0f19 0x15b422482c50fbe 0x1f84576804b0fa2) (w 0xcc4345404b8ada 0x1374162c5530ab2 0xcc419385048adb 0x19a633486da8cdf))))) (q (q (q (q (w 0x1ad2345c5f30d95 0x24f44b6868f0e02 0xfa2351c04b0f9e 0x2bbc55042c98592) (w 0x12e351804b0d6b 0xa04351c925091d 0x1f845b9804a939f 0x282612d8b228097)) (q (w 0xa12591c1b70401 0xec457a4b598caa 0x296424e4b698552 0x2dbe1d8844696db) (w 0x1f625bec2f1093d 0xae41ec4afd95fa 0x2e061c983d896ff 0x382347c68f0fb1))) (q (q (w 0x288c5b64b838346 0xa941718a1e9447 0x2cde1528b36970b 0x15da5c3cb85093d) (w 0x2d5c3e84b898726 0x2d565378b549717 0x2e1a5c6c39d0e15 0x1f445c687cf0822)) (q (w 0x2d54224894508ba 0x12c3e987d70f96 0xec418e4b558fbe 0x162412a8a94971f) (w 0x112429988dc9723 0xc4c537845d0fa2 0x2e4e02587d316aa 0x187417d86d91161)))) (q (q (q (w 0x2bf415c84ab06aa 0x1f645aa856b0fc2 0x1f3c5af8b8a95fb 0x154c2ac817115fa) (w 0x1f6c29d87d909ba 0x127c1ae82e3155a 0x11743e884490fc2 0x1f4c5aa831314de)) (q (w 0x1ae44dc86830096 0x1a3a57ecb930fba 0x1a3e49e896d0a76 0xfac20887cf11ba) (w 0x11743e8844915fa 0x1f4c5aa831314de 0x74c107404b8096 0x1d603a809691bb))) (q (q (w 0xa0257ec26912cd 0x26425aac8df13da 0xae45a449919246 0x1f741b2853b0fb2) (w 0xa025a4c7d30a66 0x26444824b8b8422 0x264629987dd06ca 0x26445c9c0c315f5)) (q (w 0x26463e98b490892 0x25625a4c5890b75 0xd945654b95810a 0x26445ca87ce972f) (w 0xc2433c86349323 0x19e61b28b5a8613 0x13b24c8c9910fa1 0x60c0334b5b967a)))))) (q (q (q (q (q (w 0x2e5629485ca8307 0x15d41c98589063a 0x70c58c4b998af2 0x2a44ac87c71633) (w 0x129449e89bf1732 0xd943ee85350fb2 0x2e663ed834d0f96 0x155c09382df11d5)) (q (w 0x9742e885170aa6 0x70c122825504be 0x1dac22a80830f8a 0x2a44ac809d0f8e) (w 0x124c1df85350fba 0x191c4dc89230922 0x1f5438786b9120a 0x1f443ef878b0f92))) (q (q (w 0x9144f6857484bb 0x2a44ac87c71632 0x24f438789bf0c8e 0x2e6412e87d9094a) (w 0x9763e887db0fbe 0x97212fc0c30ed5 0x26443e887d31726 0x84438a856884bb)) (q (w 0x13dc2dc85c10b8a 0xd741b283eb0fba 0x12c22484911542 0x176432f89051246) (w 0x25e4232876b0186 0x1f4c3eb87cb04ba 0x1034157425d8fa2 0xec0ae4715882e)))) (q (q (q (w 0x26460e187c692b3 0x27b62148421055d 0x22ee1e6833f1175 0x259a58cc1f112cd) (w 0x16e42e0859f0466 0xfcc3a382c509b6 0x124424983bf07ee 0x2d6a5c9c7c90faa)) (q (w 0x82c08b4b5b824e 0x45e26c801d025a 0x82e26d85b31665 0x2cce2cf82290b75) (w 0x17425ccc3bb0cd9 0x173a5cdc52704d2 0x14525cec59f04ce 0xc4429285d1049e))) (q (q (w 0x2e7e0eb82528623 0x2dba5d0c53b0961 0x188c0a64ba385f2 0x117424d4ba58bd6) (w 0x15ca5d3c25d0fa2 0x12725d4c93d137e 0x116c5d5cb6f11ee 0x2e9c516841d0826)) (q (w 0x1f5c3e587d104ba 0x8a42de425d8096 0x2eb65c687de974f 0x2e363ef8b8d04b9) (w 0x2ebe293826f0ba1 0x2dde2e7813916ed 0x1704599822d12cd 0x145c293855309b6))))) (q (q (q (q (w 0xe7415c83de9763 0x2ed609885c09767 0x3840ef89e30ae9 0x1d1c06481a30502) (w 0x136c2e082110466 0x155c2a987c50cd6 0x1f5428b8bb1156a 0x1f7408e878b0f92)) (q (w 0x53c12349e38a66 0x22d436c83010c46 0xb142a982b51162 0x8440d185c109b6) (w 0x1f243ea82810506 0x2bbc1b2844b089a 0x1c7c2e887c704aa 0x14cc3ee836513c6))) (q (q (w 0x2ddc2c4859f12ce 0x1dac5d78bb30f9e 0x1124226844b089e 0x195402587d30a02) (w 0x1a4c34288d90dc2 0x24f44df892d120a 0x1f7c12e870f0c8e 0x12420a7c53b0fb2)) (q (w 0xd9435382c595de 0x2e343e785330fba 0x53e3e988d9029e 0x278e15282a90a3d) (w 0xf7a577c2f90a29 0x1f6415c89050d26 0x1f7c12e839d0a76 0x10cc5c38b4e96ef)))) (q (q (q (w 0x53c5bb87cf04ba 0x9b41378966829f 0x17542ce8a1e969f 0x1dac21887cf169e) (w 0x10cc3ef8449089e 0x145c21d8b778562 0x1f741b288b50aa6 0xbfc02584f109ea)) (q (w 0x236437084db0fa6 0x1f6c482869f0d0a 0x17c25c3c25d029e 0x1f1c21e814b0746) (w 0x1134225871f0cda 0x142c3c587c90faa 0x1eca5c6c5050a2e 0xad43e78b8d16be))) (q (q (w 0x133415882b9057a 0x1b3c5c387d9094a 0x24f4387869f0d7a 0x1f6c17f87df120a) (w 0x136c3e9825d029e 0x154c16c8b5a970f 0x1f741b288b50aae 0x1f243ea85170a6a)) (q (w 0x13625adc4c50b46 0x22d41588b77025a 0x17045ad85350fba 0x1d1a5adc44b089a) (w 0x1f141178b778d9a 0x8442ba82410386 0x1f1c2dc85c10b12 0x141428585170e3e))))))) (q (q (q (q (q (q (w 0x1b3c5ad87d9094a 0x1b84342869f137e 0x241449e870f0caa 0x1f2c25987df11b2) (w 0x9740a787db05fe 0x2a9c5c3804b0fa6 0x9740a787db05fe 0xae450f87ce8e3f)) (q (w 0x251424d4aa78562 0x1c7c3e587d716b7 0x10c25c3c04b09e6 0xbfc3ef89050d3e) (w 0x10c60a787db04ba 0x25141588ac915c5 0x10c43e78b37022e 0x10cc3eb89050d0a))) (q (q (w 0x1f6c17f87cb0966 0x2e1c2e0825d029e 0x148208bc04b0e3e 0x152c0b581230cd2) (w 0x141428582dd065a 0x1af43678355099a 0x241449e870f0d0a 0x45c3ec84a5154e)) (q (w 0x1f6c17f871f13c6 0x12c2d187d5029e 0x45e3ef825d0866 0x1daa0a7c3990e11) (w 0x10c6224844f175e 0x1a4c08b83eb1669 0x19a63ef825d120a 0xd94384c0c90925)))) (q (q (q (w 0x106c3a385350fba 0xfac46c86a70cd2 0x19a63e9804b022e 0x2dfa38fc0c9091d) (w 0x19e43844aa7873a 0x1d1c46c86a70fa6 0x1a4c55387cf0836 0xfac33487d9120a)) (q (w 0x45c02587df04ba 0x1a9c38f87d28cf3 0x1c7e20d874711b2 0x24143498aa70f9e) (w 0x9741f586690fb2 0x2b2602581170fbe 0xbfc15e82b51719 0x445c64b35894a))) (q (q (w 0x2cd41aa84d306c2 0x1f6c17f84a51592 0x1a7c35e86cf0cf2 0x241449e870f0d0a) (w 0x9743e986690fb2 0x104c59c46698fbe 0x1f7c08b804b0cd2 0x26d4553411784ba)) (q (w 0x19a62cb8ba684bb 0x15a233cc9791501 0x14b629689b58362 0x113c2e78b4f0ed5) (w 0x14a42a34ac98892 0x145c2e648cd919a 0x97e5a7825e966b 0x2ce61a2833b088d))))) (q (q (q (q (w 0x1c525bfc4631501 0x124a5c3c3ad1672 0x1dac37480c31246 0x1f745a783650416) (w 0x82e1f584f109ea 0x8bc3a383f70e11 0x1a3e1f5868e8dd3 0x12bc15c8b810af9)) (q (w 0x7442c047098fb2 0x2f45504b818b2e 0x2a0422484730ed6 0x1c5420d85250e8e) (w 0xfac3e987d70f96 0xeba5d3c1170096 0x1a3c3e74baf878e 0x2b24380468f974e))) (q (q (w 0x1f4c27884f50fba 0x45c025859307d6 0x1c0429a87dc974f 0xd2a5d8c3eb0fa6) (w 0x164c1f587d30a6a 0x1eca1a5c1170096 0x12bc2be8393119a 0x1f5c3e587150696)) (q (w 0x45c0258593069a 0x2dda1a5c68f0fb6 0x2b242e7823304aa 0x16ec1088bb10892) (w 0x12c2c987d3174e 0x1c2446c8655022e 0x2414349834b0f9e 0x12c2c983eb0f96)))) (q (q (q (w 0x2dfa1a5c68f022e 0xf6a384c715170e 0x257c4b78201164a 0x1f1406482810caa) (w 0x259c119822d0e8e 0x82c2dd821103e2 0x2a042e78255030a 0xfac3e98bb10892)) (q (w 0x1f4438487cf0b26 0x1f5c02581170696 0xe4c586420b8f96 0x1f6425782b90afa) (w 0x1f4438487cf0416 0xfac2c9868f0696 0x12c08b87d70f96 0x259c11883948417))) (q (q (w 0x30c051876a8697 0x154c12f8b34872b 0x1a3e35386e10922 0x2a042e6826b08e9) (w 0x236434748cd8b26 0x136c09c87d306ca 0x45c10585930b72 0x14ac2e649678096)) (q (w 0x2bf60f88afc9593 0x1f6c2578b750f65 0x259c3ee84f10f96 0x45c10585930b72) (w 0x14a45404b0d8096 0xeae1d58979055e 0x15f41d58b0d0fa1 0x13c427b8533095e)))))) (q (q (q (q (q (w 0x1f5c3e589670fba 0x45c10585930b72 0x61458c49678096 0x259c2248a810b9e) (w 0x82c2c981390b7a 0x127a105c04b022e 0x2d841f4496785c6 0x164c54185b8961b)) (q (w 0x12c08b83130846 0xf1c5b7404b8416 0x26c3b5411791ea 0x4d609a84fc8417) (w 0x1e3247ac0bd15f5 0xfac38f4a839572 0x1c7e1f587df1582 0x1d1c47ac8f51541))) (q (q (w 0x2dba55cc3eb0836 0x25e41578ac18616 0x23d257dc4290842 0x2ae457d874707d6) (w 0x1f5c3e5871f0fa2 0x1c7e3e9804b0f9a 0x23d6152859d0bed 0xa12082c1050f89)) (q (w 0x2ae624885518aa2 0x1a5c35a84091506 0x15cc10883990c36 0x137c19185890b82) (w 0x133415785f709b6 0x23d450f82b1058e 0x1f6c3ec87dd094a 0x26fc29e85410a6e)))) (q (q (q (w 0x24f432a86a70d7a 0x1f543eb87cb11b2 0x168c02587cd0f92 0x1c7c1ea87df0866) (w 0x7842c84afb8fa6 0x1f1a58cc5730af2 0x1f140e180c30416 0x15e42c485bd0dd2)) (q (w 0x844142420b8ae6 0x2dde29385cc966b 0x2bee57d8bad0f9d 0x2b025a2cb45055d) (w 0x12c55f4b7f8552 0x2e1e17685b8957f 0xb143e74ba78b8a 0xd6c18b878c858b))) (q (q (w 0x12c3e684cd0562 0x2eb649e86bd0f9e 0xe4c1f489f9088d 0x14142c482f90ae6) (w 0x2eb426d854b0b72 0xb141ae85370fba 0x1c3c35389bf0d9e 0x1f6c25288d9127a)) (q (w 0x1f5c3e587cf0a7a 0x1f7c3e8804b0f9a 0x25e45a382ae858b 0x95412f828293f3) (w 0x195434785cd0a9e 0x12c3cd468f8a2e 0x2364347479b8562 0x1f1407e87028d1f))))) (q (q (q (q (w 0x15cc2ba81b7041e 0x13ec34785890b6a 0x141415785190a36 0x3dc3cd82f90616) (w 0x136c26684cf056e 0x1f343ea87d70f96 0x26fc35e84a50096 0x1f7c38786cf127a)) (q (w 0x1a9c32a8ab8856f 0x1dac061821111b2 0x2dbc3cd8465099a 0x1a3e49e86bd07aa) (w 0x2a840a5825f15a5 0x1f2415f83d70bce 0x1f120a5c13d0f16 0x13842a587030dd2))) (q (q (w 0x4dc31a814b099a 0xbdc28c851b05a6 0xd64282850b055e 0x6dc34782f90616) (w 0x15cc2ba83970742 0xadc2dc85c10b12 0x1f2c29b87dd11ea 0x12943e487d50fae)) (q (w 0x26fc35e88d90d4e 0x1f6c38786cf127a 0x1f443ec82c50a7a 0x52e3ef804b0f9a) (w 0x15d43e283951321 0x16e42e085890dd2 0x82c1eb84cd09b6 0x52c1ae8491091a)))) (q (q (q (w 0x24f435386bd137e 0x14f43ed84a511b2 0x1f4455f87d9058a 0x1f4c02587cd15f6) (w 0x2d420a5c71f0fbe 0x2ba2105c2af0a4a 0x19c416042b78096 0x162c267861b002a)) (q (w 0x23f426e837106d6 0x1f243ea87dd12e2 0x24f435e87d90096 0x12c3e6848d0a6e) (w 0x1f6446c86a7094a 0x1f8457683d50fc2 0x59c28342c58fbe 0x484070851b0aaa))) (q (q (w 0x16342d884cf0cd6 0x13741b8836b0b16 0x1f243ea87dd11fa 0x1bfc37084a50f16) (w 0x1b3c49e86bd11b2 0x14dc1acc7d90e1e 0x1f3416289bb091a 0x1f8446c86a70096)) (q (w 0x19c2162c7df0fb6 0x2afc16243958c36 0x52e0a587d3056e 0x17ca162c2a508e9) (w 0x133a338c1a3034e 0x18a272c4e501fa 0x97c17a85cd030e 0x16e409c85f70696)))))))) (q (q (q (q (q (q (q (w 0x1504390841b0b7a 0x2a0c1ae83750e8e 0x1f5c470848f091a 0x164c3ee804b0f9a) (w 0x97e3e9814b0fc2 0xc2c21f8b031501 0xe4c59442f58b26 0x1f3c55f84af0afa)) (q (w 0x1f842c982b704be 0x2de212fc14b0f96 0x23f448285890d26 0x1ad43e7853d095e) (w 0x1f343e5825f157e 0x97e0a587d30096 0xbe417a84370fa1 0x1f34482869f06b6))) (q (q (w 0xbb42be83930096 0x2afc2fb84af05ce 0x1f842c985b9056e 0xfac0a587d70f96) (w 0x168c5b9414b84be 0x52e0a587d304be 0x97e26780150581 0xbd615182a90855)) (q (w 0x52a1a5c1ed03a9 0x52e02587cd0a6e 0x1be2215c4f30b71 0x2a44249468f8cd6) (w 0xb7426646b58aa6 0x1c0e0e189f68dd3 0x152c26780150999 0x2c6421a8505171a)))) (q (q (q (w 0x1a7c3ec84a506b2 0x1c3c4e886cf120a 0x19ac37c893d0d7a 0x1f243ea87dd06e2) (w 0x52c3e9844d0896 0x1c7c15b87da8e3f 0x1f4c46c86a70926 0x1f443ef8abf0a6e)) (q (w 0x15b238fc04b0f9a 0x412390c4850806 0x15cc21a8b8d010e 0x136c16f85b90b12) (w 0x25c426684d30fc2 0x12941f5814b0fa6 0x274436789050d3e 0x1f6449e86bd0e1e))) (q (q (w 0x13745af8b18820b 0x1be41608015099e 0xb5c31a866b0cca 0x1f543ee81050562) (w 0x52c225844d0f92 0xfac02587cf0fa6 0x1af438789d1094a 0x150429b87d9127a)) (q (w 0x1f3438f82b70fb6 0x4163e887df0096 0xc7a21ac6930de5 0x14a45a846f3807a) (w 0x8cc2e0479b8552 0x1b845c9499189ea 0x14dc3ee88d90d4e 0x12c3e685010862))))) (q (q (q (q (w 0x2c62218c14b0fa6 0x1f6c252870f13a2 0x1be455f87d90862 0xfd44dd83f30cd6) (w 0xe7438f83eb090a 0x1134225810507aa 0x1f4c3e487d50fa2 0xa0a082c7df0296)) (q (w 0x145c2a785d104aa 0xe4c22382f90a0a 0x2c62218c4a50892 0x10c42b983c50d1e) (w 0x124c337835906e2 0x195435386cf13a2 0x1f7425288d90e1e 0x1f5429e85370fb6))) (q (q (w 0x4140a587d30f92 0x2afc3ec804b0f9a 0x26845a143598fbe 0x97e12f84cc8863) (w 0xb1c4b885f70fc1 0x15cc1ad85890562 0x1f5c2188393088a 0x170238fc04b0f9a)) (q (w 0x133426d854d166a 0xbe458c850507ae 0x23d43358b6f0df2 0x1f3c4dd83f507e6) (w 0xfac3e487d50fae 0x1f643ef84a50fba 0x172c1a08afe9507 0x15cc2c48ab98b9e)))) (q (q (q (w 0x2a0c218871f0726 0x1b3c4e886bd0cde 0x2364387893d0caa 0x14f429b87db094a) (w 0x1f641ac83eb077e 0x1f343ef8105157e 0x52c22487d30096 0x164c47e87e0820b)) (q (w 0x22f412f43598b12 0xfd439084ab0dc2 0x17ca12fc4dd0806 0x162408e85ad043e) (w 0x146c2e885cb169e 0x232437085530a2e 0x137412f893d11b2 0x1124025878b0fba))) (q (q (w 0x113c3b581050ad6 0x18743ec866d090a 0x1f2420186350cca 0x1f4c226844b0faa) (w 0x6dc389425f8296 0x2b0c2bf82550f8e 0x52c08284490b9e 0x10c63e584af0fa6)) (q (w 0x164c1ac825f0fc1 0x150429b8431020a 0x1f4402587cd0a7a 0x124c2a885b084bf) (w 0x236449188c90caa 0x1e32218c905127a 0x52c22483ad1342 0x12c3e6825f020a)))))) (q (q (q (q (q (w 0x1546548855884bf 0x8c457e818504e1 0x16f43a385cf169e 0xfdc2c98a810272) (w 0x19963e783eb1376 0x6dc12687130f8d 0xd642e7857f04aa 0xadc38fc4af0a6e)) (q (w 0x41412f8abf0cca 0x1f4c02587cd0f96 0x16c2082c14b0892 0x1dc4d7414b91e2) (w 0x1dac06487470132 0x4163e981050186 0x97e21b899507bd 0x2dba15bc5f9048d))) (q (q (w 0x17e6516841308b6 0x254c332c4231391 0x1f5c02587cd13c6 0x82a390c1050f96) (w 0xcec1ad420b928a 0x254c28f894513fe 0x1f5c02587cd13c6 0x83a28fc1050f96)) (q (w 0x15e43e2876b836e 0x1f3c3a3839d0436 0x84428f8411084a 0x133c2d882b101ee) (w 0x232425284dd12e2 0x1f6c3ec86bd137e 0x1f8429e8541127a 0x12c3e687dd0e42)))) (q (q (q (w 0xfac3e887df020a 0x147e02587cd0a6e 0x127a390c5c50b71 0x1f344f189530a3e) (w 0x4143e587d70096 0x12bc1ac8b168a3f 0xfac208853d0a82 0x278c02587cd0f96)) (q (w 0xd66082851f0626 0x127a257c2f906b5 0x1f344f1895306b2 0x4143e587d70096) (w 0xd6602587cd0a6e 0x3bc0c285a11529 0x11745168b510a62 0x111c1f0835a8a3f))) (q (q (w 0x125c28f830b16de 0x254c1ac845d0a7a 0x4143e587d713c6 0x1f3429b804b0f9a) (w 0x150438f43e18096 0x125c29e83eb07c2 0x278c4a9835908ba 0x1f2c02587cd020a)) (q (w 0x167c2de404b8fae 0xd661e982ae820b 0xf862e588bb0b71 0x127a28fc5e50fa5) (w 0x1f5c3e586658cca 0x2964233849a8e3f 0x1e363eb87cb0f17 0x147c38f85df0fc1))))) (q (q (q (q (w 0x17ec123471f8096 0x1f562f187dc8f8f 0x12c3eb87cb0dfa 0x1f662c98b868f97) (w 0x1f523edc63f0405 0x147c38f87cb0f1a 0x251449f404b8096 0x127228fc423145a)) (q (w 0xddc516471f88ba 0x116622c849a8f1b 0x16ea3e5c1810b99 0x76410747d583ee) (w 0x10e02183348fbb 0x16b219ac5510925 0x188c0a848bd92fa 0xf0c30f41518bd6))) (q (q (w 0x2c4092816f065e 0x8943fe416f8166 0xf0e03d8748865f 0xf0a30fc0510f89) (w 0x120c3fe897b080e 0x188e04c89728787 0x1f162038225139d 0x23c60cc819b0bd5)) (q (w 0x23f62368469055d 0xa0249fc44f1411 0x3824b8c257043a 0x2c7a4d0c1990336) (w 0x25ca4ddc8d904b6 0x273e00287f30012 0x278e1e783c70af9 0x7b42e74a09895a)))) (q (q (q (w 0x2afe03581c89507 0x288208bc315022d 0x7c1684a21879a 0x29bc2174ac385ca) (w 0x1a3e3478b6695a7 0x12724e7c7f3139d 0x4cc1744ae98702 0x2c82174c06300ce)) (q (w 0x15fa576c19f09ba 0x57a57dc1d10b2e 0x1d5a57ec253014a 0x2bfe10b897d0836) (w 0x75a35dc6bb0ae5 0x185c33d4b0383de 0x80c4f084d28cf7 0x2c7e48b828293c3))) (q (q (w 0x27de2eb821713ed 0x253c0538085140d 0x96c4fb4a07938e 0x2c864b2828493ef) (w 0x2434594c0850f55 0x2cd640480a9014a 0x7525a1c0a70f55 0x2d1e2c3857d03de)) (q (w 0x96c10b89650501 0x65c0ca4b4f8bae 0x2dce1d6858696bf 0xeb42be81ef0b0d) (w 0x2de40ea858696f3 0x15145034b79875a 0x2e3610b8b20970f 0x271a5c9c0850f4d))))))) (q (q (q (q (q (w 0x2d3c3bc49c78a82 0x26243aa8099100e 0x1d525d6c07b1726 0x1ec5d68bb18192) (w 0x21a44868101010a 0x271c5098b870fa2 0x2ece043890c975b 0x1fb25dbc1470325)) (q (w 0x2d3a5d6cbb3175a 0x4043bd8b4f8176 0x1eac3ab87ef0132 0x2cd4042807b010e) (w 0x2eb423b87d3121a 0x24364e38a13170e 0x271e12d80bf0505 0x233a509caff0fdd))) (q (q (w 0x20c5a14aff818a 0x128c2854b35921a 0x4042a0887c975b 0x2cd43f78b870fa6) (w 0x1dc5a787568fa7 0x2745a188090ef6 0x2cd43f7890d0152 0x27723e9ca070fa6)) (q (w 0x275a2f4c1c30bd2 0x2a44c3814704b6 0x243429e88610bae 0x11e45c387cf129e) (w 0x193a4a7c7d3017a 0x1dda327c7d308f2 0x1d4c327894f013a 0x1f4c23c890d00ee)))) (q (q (q (w 0x29c49080830fd6 0x11e63e98479121a 0x2de40a385e90ced 0x19cc05481010f2a) (w 0x37c29e85410d5e 0x21c05389af12e6 0x2e1c23c8a07010a 0x3ec4e54479921a)) (q (w 0xd1423a45e98206 0x934327c5cf0b9a 0x19242bb47d38afe 0x24361ae835a8c93) (w 0xb024a7c9b71131 0x2e32160c289072a 0x27442bb4395833e 0x23e60d088f8930f))) (q (q (w 0x7fa4d7c6310325 0x150444449d78386 0x281e0cf8b0493bb 0x272a314c6290325) (w 0x192a582c28f096a 0x257c0ff464b894a 0x1443984b358caa 0x2ece0418920970f)) (q (w 0x1daa5dcc0030115 0x17ec0c9824301ee 0x20c488476b8c62 0x40443e4bbb841e) (w 0x2efe07b8192977b 0x254a5e0c5d71719 0x2f0e24d849f08d2 0x21c25e2c0770f4d))))) (q (q (q (q (w 0x26c54281470a7a 0x28ac05d877911a2 0x2f1454582171782 0x14dc5464a2b88fa) (w 0x28ae4688a2b033e 0x404543854111a1 0x14bc2e84a2b9456 0x2eec00e87a69783)) (q (w 0x11f44118a2b0fda 0x147e28f893a9457 0x20c5234bc788f2 0x2f145e38238948f) (w 0x11f441188d112ae 0x127211cca471456 0x28ae23c849b0f1a 0x17aa4fbc1c313ed))) (q (q (w 0x1b42ab85e70a3a 0x24c1b7802100de 0x862eb8025012a 0x108c18782d106b5) (w 0xc4ab8479145a 0x276c58b402591a2 0xf4c50d40938b26 0x127c1ae89530ab2)) (q (w 0xfac1fe88771456 0x208c4ab84790bae 0x233a187c8d108fa 0xc3c01086090cba) (w 0xcc41087a510d6 0x68405c847d0472 0x1e341e985bc8043 0x1bac32f88ce86df)))) (q (q (q (w 0x254a010c0b90042 0x9424f436f86de 0x28ac2a0836f08f2 0x96468895708f2) (w 0x844012822510ed 0x8e423e88230042 0x26e418780948043 0x88432c865b0c0e)) (q (w 0x262454285d7138e 0x8c0d080b90006 0x8e429b8a8d0042 0x2912010c8d108fa) (w 0x84397838105d2 0x11e4046803d0072 0x86468823908fa 0x2502011c2e505a1))) (q (q (w 0x255c46884791046 0x8623e80210eaa 0x8e401080990ef1 0x1514544402188fa) (w 0x272a010c8d10042 0x15d2012c03f0082 0x164c559403f894a 0x145412581d48083)) (q (w 0x172c2e6833903da 0x92c28a40958a4a 0x8e62e585cd087e 0x374220824d0b9d) (w 0x1c541788b170b76 0x15f404a8295055e 0xba64f185930afe 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(16,119861129502807),(17,1035947225669755014),(18,16616688715103144019930474951534026758),(31,13651113095330943262770),(32,1121529913046163639),(33,1032474637155697984122497769489),(37,11677712430),(58,65289816507438526236926088),(73,75264598451604260942201046),(74,9003069578141266002099),(103,9262120995),(108,106663836205190),(109,106664104640646),(110,102266998014131),(111,15234842758),(112,14905419600110310195234),(113,106663970422918),(114,106664238858374),(115,106664775729286),(122,107214464712872),(130,136903694680245),(131,10846928735012546469894),(132,10847144912192706764806),(139,73148683047312037668110543),(140,1035923583082487942),(141,1035927981128999046),(145,7302553858654636807934968194465862),(154,1080992019110232241),(156,136905573990569),(165,4722911475605470642232),(166,10994520702001000833034),(167,2332724719933924086383570313297926),(168,2150183023526277184971203076702218),(174,837765199746654346),(175,1053937981860438154),(176,1053944578930204810),(177,1053944579064422538),(183,25942769225122153660684405521167855167062856171549),(193,936852638154465425),(228,282280554095039643588122443794),(229,2312442300355490579888528234397714),(234,102266796671155),(235,133053122248883),(236,133053390684339),(261,614091408168631960482851913922),(284,604186074465610485842040021171),(285,11806492698715896414225),(302,316947410474823938545774420047),(303,28413151371728748513148998),(333,14794739153262386675778),(347,190769294434346),(352,247614002861602096447494873094),(353,12027736546106405347334),(354,8265136760399987286172),(356,1040450275608510665),(358,1040450275608510671),(359,69521204589670402503540930),(360,1035945575462789254),(368,124523196739434889154707464),(372,75264598447101760893558966),(378,1117015867454570701),(387,12175256455500821782538),(388,3724368744495445259213762556098501381221564482),(392,8670987649120252567739),(393,1094498417932353582),(397,981897982156300426),(398,70730278001252019864174786),(399,1053962173263995018),(400,133605830860978),(407,1116992766971658265),(410,2596428235151942711924782415609888),(421,103916332564659),(425,13355929156955920785479),(428,9039931538342447481026),(444,8412670175645416308881),(458,38689795439552612528291865),(466,916177787583101432530488442964),(469,616567590700018550275856466114),(471,119861130461395),(472,133055269994707),(473,133055538430163),(474,133055538446547),(481,1116992769656299574),(496,75264635345095707097440450),(503,122408203798455938494070850),(519,8412692696941886718105),(533,1121530463137759433),(536,316949224232501754411876810784),(538,3039575),(555,247616118703174372530829410332),(556,123709756735701),(572,1835103),(595,194620672491619),(596,194621209362531),(597,194621209395299),(599,114363102445643),(600,16242229475),(601,133056612294850),(611,12322848430735546228806),(625,20106703344301110340738612848971055138),(626,13208413748962376736809),(629,13282160193960348811304),(630,13282196222757367775272),(631,13282196226605859799080),(638,1080992019110232232),(639,1117020816129196200),(641,2454451368833296749082463590277145),(655,1121521666642010306),(656,1639371844329504812),(662,8892375593004521857169),(664,1080994218401956012),(680,13023977838920633810992),(694,4103511361208363789542352484517682080536657986),(711,1675403390463148084),(712,1675405039931916340),(720,1117027414004367540),(724,911162559004888571988586995760),(748,28992077918),(755,14351864145614343323654),(756,17115838850114959986196219847254360074),(757,14315123789751604543522),(758,963869287847886934),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,833265998635532440),(763,75264635363109006095352008),(764,5050919223205353798890578637308098),(765,3547451),(766,136904768684245),(767,3186959),(769,3318031),(770,3514641),(774,3416349),(775,3514653),(778,2271889873848535090615370251567138),(779,14647165183078376472610),(780,14794739135668052885538),(781,14499591248083033849922),(782,3187043),(783,819750794995089425),(784,3186983),(785,100066095317046),(788,1445681871819456550),(791,20335034462),(792,3547439),(793,1396182408629731366),(794,14315123807345938333762),(795,123708951257183),(797,1508769654561849426),(799,3547447),(800,614054529363309102598229131288),(801,3350841),(802,3383611),(803,3416379),(804,1418697662014308402),(805,11621966739224950030378),(807,9003020034147788226716),(809,9262121061),(815,3547457),(816,4722911470105294946329),(817,2028448957264014187361744988487686),(818,1121521666642018498),(819,14647165200672710262850),(820,1121529912375042229),(821,14942313105852063088706),(822,15052993570294320398402),(823,1630361895557636173),(824,15089945614031377539106),(825,126453099315302),(827,133050169081970),(828,75264598451605360051028162),(829,12212194965348715659298),(830,131950657454192),(833,3481935),(834,3514703),(835,3187027),(837,13318999609771288756258),(839,511805949951477851509452113648690531991618),(841,3514711),(844,3383643),(845,3416411),(846,2974043),(847,3514715),(849,97021019827457707991564320),(850,85771169087516),(854,614085967264501865862003212471),(855,128652122570858),(857,15369060486),(858,2596428236361126799470541478166560),(860,28455207006),(861,1616856045618741330),(862,3449191),(863,13577744960948678754352),(867,15705358563),(870,11806492721256757395481),(871,3416427),(873,134702725243050),(879,15235301551),(882,3023169),(883,2454451367624149564049094705676313),(884,13208332681419164295238),(886,3039535),(887,3039595),(889,128657491853515),(894,8892357587952666812610),(896,38689795628729639025442895),(897,38689869249053503781265440),(898,1013428677374484683),(899,826976288808761382545797021775),(900,75264598415571615095644354),(901,576512435524690002),(902,15839494261),(903,27918336094),(904,1121530461929537689),(905,576512433376944178),(906,9187505488733838868674),(907,12483764403),(911,15101288656),(912,1121526614914212056),(930,83572145831960),(948,8412589094907325808808),(949,1072111691360620170398830813226),(965,8892357587952599703746),(966,75264044999737504878420162),(968,102816552108086),(970,102263843504186),(973,1117025764669882573),(975,113258959781966),(977,1876156),(979,119856029548634),(981,123154564431968),(982,11806492700365767835677),(983,23287824478),(985,38689574254288856049926223),(987,1035928531488850087),(989,8486331036855090684078),(991,17780534069267299817583672046115242063),(993,136348703965304),(994,316949223642192432152898175001),(995,238048294428714),(997,134153036505261),(1001,604188189753744410367380381852),(1002,1121523863249158325),(1004,1121529912375255241),(1005,238048025960486),(1006,8929061902373466046630),(1111,1094495120471548102),(1112,1639370194860736556),(1113,131953073455153),(1114,12322934001327489499206),(1115,196819561537603),(1116,196819561537571),(1117,1026942225639678146),(1118,7626800096939074717809861051875424),(1119,1400645875545751590),(1120,9150621011627119288416),(1121,9150621011629736509529),(1122,136351858475181),(1123,9150666047626010296409),(1124,3449209),(1125,3088705),(1126,616567590515533094590562795707),(1128,119861130412127),(1129,3383599),(1130,21542994014),(1131,13872496542763753201752),(1132,27717009502),(1133,38690090808156714818789414),(1134,1094477526137757862),(1135,4722911482202540408888),(1136,23690477662),(1137,4722803383716452892704),(1138,1697914241036337190),(1139,9150593986187910349000),(1140,136905506881720),(1141,2028448957264014187371642338213922),(1142,3481959),(1143,1914086473058533414),(1144,14315123789751940145186),(1145,38690090862213657397018712),(1146,9187559539077065408725),(1147,1026940026280878283),(1148,2454451367624186462040841685164049),(1149,4722875446808451612720),(1150,8412728729037172129949),(1151,11142297321521979711530),(1152,11806492730052581908512),(1153,8855419025868775497821),(1154,28723642462),(1155,576512433108475954),(1156,1116978477548412987),(1157,1080949679992578107),(1158,113813011087441),(1159,1020099166546597750554042433568),(1160,106664641511558),(1161,134706416500947),(1162,16375980203),(1163,176475643273258),(1164,1121523864993988761),(1165,136905506832562),(1166,123709018415257),(1167,1121530463808848073),(1168,117657006293078),(1169,3514721),(1170,2892097),(1171,316941969976585266139268251680),(1172,9187577554574884929689),(1173,132506252411081),(1174,3449143),(1175,231450956193830),(1176,38689205310399632647012384),(1177,123157785616442),(1178,123159933100122),(1179,102265118572602),(1180,8412728727938734350530),(1181,1026944424595808450),(1182,28186771550),(1183,29319919523416563444482077),(1184,1026944423991722137),(1185,576512433376919584),(1186,1026944424931295426),(1187,68917073716744015410020430),(1188,1013427574170968155),(1189,3481903),(1190,15369453724),(1191,15369437304),(1192,170436717895718),(1193,8412728724089973891266),(1194,981902378725531702),(1195,125908712865887),(1196,102266259734699),(1197,117656737538127),(1198,14765744323),(1199,3383607),(1200,4464634531777025081376),(1201,176475374805042),(1202,176475374805030),(1203,123709555286215),(1204,1876188),(1205,8302021240798932779202),(1206,3449175),(1207,3383639),(1208,11806492700365566509081),(1209,100064820248630),(1210,72845898185577620919910594),(1211,1117010367546572857),(1212,1026942225773822146),(1213,9150593984536427307062),(1214,1117015865104793657),(1215,1013409981984784438),(1216,1121529912979030169),(1217,16309330098),(1218,29319919527920163138961440),(1219,1878064824006098994),(1220,12550455386),(1221,14765490293),(1222,170978085134386),(1223,136905506963634),(1224,1121523315305160857),(1225,8302030243598126940214),(1226,2842967),(1227,9187564039927108223160),(1228,136353804197974),(1229,136905507012824),(1230,136355549806721),(1231,16644833409),(1232,14905419600110645796898),(1233,8486484121853924925523),(1234,8929260079443331440723),(1235,576512433376854048),(1236,1035930179346415677),(1237,1089973374874959933),(1238,13208413754460270542886),(1239,1950085030084952102),(1240,8634085096041432768608),(1241,16309330130),(1242,8892393620597372199057),(1243,16711983288),(1244,3481969),(1245,4722789853673432547357),(1246,1414189110893436975),(1247,3449203),(1248,8486484158686758821927),(1249,100616992014382),(1250,34760122461037761619296285),(1251,11806492700365230940177),(1252,1026944424058880194),(1254,2170465435547780508135207559380998),(1255,819754099772031030),(1256,3416435),(1257,1117021357562339383),(1258,136349642858551),(1259,11437499272096421175334),(1260,9150422825756194070571),(1262,15369625702),(1263,13208332681418425950255),(1264,3800470670434315460646),(1265,133605831155925),(1266,1117027414004408500),(1267,11806492734450561318944),(1268,113643749955255696299327544),(1269,1661898635002380320),(1270,9187505488733100589209),(1271,134156593750236),(1272,136352528539703),(1273,13651108582383788974135),(1274,8412701701392228221122),(1275,34760122461037210319953945),(1276,75264340161154582289383618),(1277,3481963),(1278,15839494325),(1279,9150675061427435962580),(1280,1414193508939948087),(1281,13355929156954310008879),(1282,2974007),(1283,96718788444590201238716441),(1284,1094503917571219669),(1285,14765490285),(1286,35063092006408789468790858),(1287,1950091627960090666),(1288,11437445227251558137903),(1289,8265118744350733107257),(1290,134706013839548),(1291,1612416766616289350),(1292,1099010266179010764),(1293,136905573990505),(1294,131951059410991),(1295,8929206035155875692742),(1296,68917073748282960992862402),(1297,8892357587952868188354),(1298,9039931536143424225474),(1299,134705275699413),(1300,8412728726839155589314),(1302,9187505493132019597506),(1303,1116994424494465176),(1304,851282596168302748),(1305,8412728729038447247554),(1306,833265998702715032),(1307,3023159),(1308,3837386676579871416358),(1309,136904768684149),(1310,136903694032953),(1311,12618090912057635045463),(1312,1914089222441615402),(1313,123709756686538),(1316,125908712800351),(1317,134156258074837),(1318,62871522074278510919254150),(1319,131955959718017),(1320,16616688732438838669006218255830958086),(1321,1117012568180719711),(1322,15101239507),(1323,981897977726550111),(1324,8892357587952331268290),(1325,981897980679020598),(1326,981897978665754648),(1327,134156726853683),(1328,15101264077),(1329,1117016417008984216),(1330,4868357729731675722535571008536748),(1331,100617260679225),(1332,136905573728361),(1333,963883579217068127),(1334,1085497268138287153),(1335,15101296841),(1336,15101288649),(1337,15839494205),(1338,15839469781),(1339,38689795678261536197312544),(1340,990912329109119178),(1341,117661570195551),(1342,963865987433357361),(1343,963883581632667694),(1344,136905507045596),(1345,134155184021683),(1347,1035947775424774239),(1348,981902378188660782),(1349,981902376712265752),(1350,1080983771698561119),(1351,133606502310101),(1352,3023201),(1353,133605831188693),(1354,134155519877308),(1355,1121530462063894697),(1356,995408229403074696),(1357,1094498968359362743),(1358,2028466291749516060052333485178886),(1359,123709823754385),(1360,4722803383716721393696),(1361,15101239504),(1362,133605831123122),(1363,846785747288966696202599587919),(1364,134155184087213),(1365,9003074082841747325122),(1366,4722848419712995123279),(1367,8412728726838417309849),(1368,287236849347507371761057022026),(1369,1099011914909311159),(1370,111225898279994892151955529),(1371,111225898279994892219064399),(1372,1099010266179010769),(1373,871548476862227118711013711904),(1374,871548477747684348347361263641),(1375,282280555164959807612756787240),(1376,73148129640483477639520461),(1377,126458401571015),(1378,8744747586222053105812),(1379,9187577559523492823249),(1380,134156593365165),(1381,4722803383716721328160),(1382,576512433309761578),(1383,118761685926023),(1384,4722803383716721393689),(1385,74961702841851407526166680),(1386,15101296721),(1387,15101296729),(1388,69521167673662057521627225),(1389,1121523865061089449),(1390,130307229155533),(1391,111225898279994891749154864),(1392,616567892894588977933727752392),(1393,1121520017039089872),(1394,8486331036855090659496),(1395,1121529912979325133),(1396,123709823770769),(1397,13208413754460270772294),(1398,316949224232528772708958593056),(1399,1062978719843696715),(1400,1121530463808970968),(1401,1121523865061335251),(1402,1058469622188753101),(1403,8855486620552901755047),(1404,1117025764334338265),(1405,1121529913046163637),(1406,8633923006042299809964),(1407,11806425166162566520849),(1408,100949475365906288218857546),(1409,134706416238771),(1410,245127845437653925773738852358),(1411,123709488259280),(1412,73753330487613782870368460),(1413,122105972343534686665277474),(1414,104580053358488043983175771),(1415,15101263953),(1416,15235211402),(1417,132506252443855),(1418,12765628835850359627855),(1419,9003105606939157643476),(1420,112443752355270242096283730),(1421,123708816728209),(1422,576512433108418592),(1423,4722636731286102032416),(1424,4722618714688569262112),(1425,170436315250743),(1426,134156726722611),(1427,16617195862012035674647215093927985158),(1428,123159731847264),(1429,1540347077346394199),(1430,9039755842973612834848),(1431,136904298832025),(1432,990912328639324365),(1433,136904768413877),(1434,1445686270402904102),(1435,8929264583050610270409),(1436,130306826453197),(1437,1666466560019808338),(1438,13318999627365622546498),(1439,13318846477486608433158),(1440,2332744531810993868252225357930575),(1441,123160000249952),(1442,616566683747399422821327765698),(1443,1094498968359354550),(1444,136904768422005),(1445,38689795660247137419395104),(1446,136904298954965),(1447,3505147116621949804569),(1448,1117025764334338260),(1449,66498742345067553988214924),(1450,792348120785633650647557931040),(1451,995365892702036050),(1452,1855553418979311648),(1453,1026944424595751106),(1454,133605831139541),(1455,96218677297201),(1456,1558361475855908955),(1457,118761684885575),(1458,12617996333166656872455),(1459,931043344366741608341088960596),(1460,8929282601297611768013),(1461,1002761658545695085601533558850),(1462,8892357587952868163778),(1463,8929215044004330766538),(1464,1026942224498704541),(1465,1094498968963571890),(1466,134156727894099),(1467,134156190711981),(1468,8966135553749580988598),(1469,13466573562360965169186),(1470,128108205834441),(1471,8929215044004330725581),(1472,1121529911972421813),(1473,122105677195626758332022818),(1474,8929206035155875668169),(1475,1008885487811289135),(1476,1666447868389384242),(1477,1441253594174554144),(1478,4722614207239980056601),(1479,4908922546521090517159659309727938),(1480,123709755924541),(1481,119861196963930),(1482,134156593627341),(1483,38689795628729639025369120),(1484,123314123368387317909225538),(1485,129207381745837),(1486,136903963140277),(1487,8929070911221921120426),(1488,16242270435),(1489,8929215044004330766411),(1490,2028384577127457100133599765872650),(1491,9187546023329575608521),(1492,4722888963654916227154),(1493,599231896087867832412541731028),(1494,1630427866859126826),(1495,119861331804371),(1496,981868288160776225),(1497,117660026224726),(1498,1121523865061040297),(1499,11142315338119512449062),(1500,117659959230603),(1501,873799495061913738),(1502,8486511133003174240295),(1503,1360178899908419626),(1504,120960037912749),(1505,8412728726288862822557),(1507,1121521665433944159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577744,get4 s2577744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c5c46684150469 0x13044a781d50472 0x278c17480f301da 0x15fc2be80950b46) (w 0x9a42e640958b26 0x7ac25f87690a4e 0x16f409c85b901ba 0x15fc2be8295012a)) (q (w 0x14439d40958b26 0x1562174c8510473 0xd9435a430f86d2 0x2ef43f7436f8bc2) (w 0x181e508804a8a3b 0x2442304c1310b75 0x1ec11a46b5810a 0x233e2f08ab68dd7))) (q (q (w 0x189a4a7ca0f0bb1 0x19da2f7c14d0bde 0x189e44a8009000a 0x203400480050f29) (w 0x6542a1811a9397 0x24c61ce89308237 0xeca4edc4490ba1 0x94a507c4410792)) (q (w 0x9a45cf4a1183e2 0x29161e483ae9457 0x14c250aca150b41 0x17340af83450a72) (w 0x57a523c9150b9e 0x17440bd85310a72 0x2a1652382a907a6 0x652508c1eb1421)))) (q (q (q (w 0x2142096c131025a 0x1eaa55bc36706ea 0x15fa5dec809014a 0x101c3a04bc58dbe) (w 0x101c3aa4bc98f12 0x1444014bcb90ee 0x2024227876e979b 0x276e28b89da979f)) (q (w 0x16c25e8c2ff06a9 0x2da5e9c49b07d6 0x2f56236849d0686 0x1c8a08dc12d0235) (w 0x1444224bd780a2 0x14438c4bd98e5e 0x2f7629a86c697b7 0x164c2e64bdf8a66))) (q (q (w 0x1afe35f849e97c3 0x2a725f1c4a50fe9 0x14c25f2c30105f6 0x99c1294be7868a) (w 0x2fae052874497d3 0x2f9e2e68be70b9d 0x6525f6c4411489 0x2cd413f410d821a)) (q (w 0xe141c582ae966b 0x25144bc847497df 0x2fc61e98b71067e 0x16ec2de82f115ed) (w 0x2fce15c812295ef 0x15525fac3650921 0x2fe60cf8bf789ba 0x17425fdc4f70ad1))))) (q (q (q (q (w 0x13fa5f8c5cd17e2 0x17325fec5690a6a 0x15e25ffc59f04ce 0x17945684c01937e) (w 0x300e241847915a3 0x125a602c3d70245 0x148c2e64c0794b2 0x302e1c682ae9813)) (q (w 0x173a35dc6bb0999 0x245c13f4c0d84da 0x303e0a38506922f 0x30465b8826f0ba9) (w 0x3242f282171639 0x129447786b89827 0x97e1ce825e91df 0x305640b83fd0e95))) (q (q (w 0x305e3fe83fd0e91 0x30663a283fd0f85 0x1d5a60dc0d91775 0x221260ec3f507fa) (w 0x307660e876507ee 0x1d4a60fc08710cd 0x21c610c859080e 0xd6260fcc1d183e)) (q (w 0x127c530849b05da 0xa94154839086b3 0x308e05380d894c3 0x308660e8c2110cd) (w 0x30963a883f71085 0xb3a613c1ef041d 0x1d7a614c3e905ce 0x220a615c87f07ee)))) (q (q (q (w 0x1752616c76307ee 0x30be15484670a62 0x24aa017c2ef005d 0x1702618c2a3155e) (w 0x155a619c3e905ce 0x1b842248c359416 0x30e61798062986f 0x30ee3fc83650fd1)) (q (w 0x249a61eca29093d 0x288261fc25b0186 0x1dc4b94a218822 0xa8c154842c9883) (w 0x12ce14b84b29887 0x8236fc2970dbd 0xf8c5d7402187aa 0x18de31b847887c7))) (q (q (w 0x31025d9c0871765 0x252423c4c4180f2 0x292e2cc8a4a9293 0x28fa296c3870a59) (w 0x11fc3834a3f88fa 0x2e161758b848e0f 0xdba553c47f154d 0x35c582436f88f6)) (q (w 0x2fd62f08bf4960b 0x1b325fcc5db17f1 0x105c61946cd8bca 0x31164ae831c9867) (w 0xeaa47ac2ad11e9 0x11fc12e43ab852a 0x17be06985ee84bb 0xd624fbc0bb13ed)))))) (q (q (q (q (q (w 0x26dc57b4359897e 0x30460788c1095ef 0x2d92479c5db11e5 0x17843804b658902) (w 0x1f162ee87c48e03 0x138a2f4c0d10bd1 0x25745c744e3896e 0x17e620e85f8971f)) (q (w 0x1da23dfc4810f7d 0x178455a476981ea 0x2fd623d8bf4956b 0x24fa188c4630621) (w 0x178c503493f88ee 0x1c0623d8700940f 0x1f123d9c47f0f65 0x11f412f47c58192))) (q (q (w 0x11f62408b4084bf 0x2bb21cac5e30729 0x176c2b64aed8bc6 0x2d060bd85308adb) (w 0x110e01e8443063d 0x133a623c17311d5 0x248c2474c49894a 0x41e00a81069897)) (q (w 0x313638d83670ee9 0xc6a627c2b909a1 0x112456a4c51866e 0x1a2e34584ec98a7) (w 0x1f7262ac03900c5 0x44c06c47b78f6e 0xda442341139776 0x13744564c578e62)))) (q (q (q (w 0x13744534c59913e 0x243e14c5b9136 0x216262ec899000a 0x142a62fc869147e) (w 0x14ac2e84c6185fe 0x31961ce857298c7 0x319e2958a151591 0x31a60ca820704a5)) (q (w 0x12f4002800901bd 0x7360e6876898d7 0x31b639e836910a5 0x1b1a328c6190ca1) (w 0x16162c28c6f8a86 0x9260bcc170fd5 0x2cc058806d00de 0x1b61d6857c804b))) (q (q (w 0x1452059c3ad159d 0x74c1294ba19742 0x31ce1ae806698e3 0x19b246ec01d11b9) (w 0x28542e64c758ce2 0x31de12a8252942b 0xeba63cc3fd147d 0xbac2e04c7b8882)) (q (w 0xff446d4c7d85da 0x70c10048db8436 0x320624f847898ff 0x16f2641c45d08f1) (w 0x175c5904c85846a 0x2a2c208893a990f 0x251423c874f0eb6 0x11e43a7875b1906))))) (q (q (q (q (w 0x21405387449913 0x1d442408a5d0ea6 0x2143a24c899912 0x323604187449917) (w 0x143ad80090e89 0x2aa42e74c8f8eb6 0xe4c32482489553 0x1406d4649888e)) (q (w 0x24002879e9923 0x4043f44c939096 0x1443cf4c95909a 0x303c3778574992f) (w 0x32660e186ef894a 0x1bb62ba86ed0325 0x16ea64dc0510019 0x2f343924c9d8b26))) (q (q (w 0x327e252886e979b 0x328642382ff10d1 0x172a651c0510e49 0x2962652c5b9092a) (w 0x15a465284c30b3a 0x303c50281fe994b 0x28160e184a50202 0x13bc19483bd1679)) (q (w 0x15e42ba82d9024e 0x64c26784d30a16 0x252c2528147140a 0x274431e89fb11da) (w 0x4040e181ff0c72 0x1cf402888528c73 0x28e60808a38940b 0x2cf63f181470fed)))) (q (q (q (w 0x2a82653c5dd1595 0x1d2c654c5dd080e 0x1d8a655c4791012 0x32a623c88831952) (w 0x1a943d5844f0f4d 0x2400287aa995b 0x1a94060800c995f 0x30405e87189963)) (q (w 0x32ce2ee88e28183 0x32ba65ac0090019 0x26bc2ec4caf90f6 0x1ff408088a0935f) (w 0xb8c17588ae996f 0x67c4f58bf885d7 0x18a6314827e915f 0x18cc267858914bd))) (q (q (w 0x232449686bd0b5a 0x297e0e8832093d7 0x81265cc19f0505 0x167c4cf41c18382) (w 0x16b416f84ea9977 0x257c63f44eb8b5e 0xd642e04cbd8caa 0x16e21acc4270b7a)) (q (w 0x226a65fc4c3097e 0x4c40da4cc18202 0x178c2ef88aa836b 0x2c7610c8b1c9987) (w 0x331611882331925 0x1454188853f12b1 0x25661e7842e8623 0x10ea517c0ef145d))))))) (q (q (q (q (q (q (w 0x197c36642b7856e 0x332611286cc998f 0x332e03b80991241 0x33361ff84030cd5) (w 0x126622483eb0931 0x163c667c6710df5 0x16c42d683ff03d2 0x14646664cd18502)) (q (w 0x1ae44dc85531966 0x2aee2018aba8aa7 0xa02666c56b0fb9 0x440844cd392ee) (w 0x42c2f641098326 0x17ac310810899ab 0x2bac08384ce8213 0x27ec283410789ba))) (q (q (w 0x336603c875299af 0x127a66dc7c70bb1 0x11a45f74cdd8702 0x338624f8cdf8936) (w 0xc3a671cb1b155e 0x2a941d7430f8352 0x263463f4ce58b0e 0x1d4c6658776931b)) (q (w 0x218a673c0c5017e 0x116c5604ce98a72 0x3dc0ca4ac18552 0x33b6468871299d7) (w 0x33be136826f0bd9 0x248c2ab89db0921 0x276e32d865d1372 0x334a678c36b18e9)))) (q (q (q (w 0x17642e7865f0b26 0x334e42c85e508f2 0x237a679c365194d 0xd045574cf59842) (w 0x33e6227843899ef 0x17aa2c8c3bd0b21 0x150c42f4cfb8c42 0x6145184cfd894a)) (q (w 0x2e262c48b889463 0x2606108898112ed 0x109c2ce8bef0941 0x33fe2c98bc48943) (w 0x25242ec4d01903e 0x25da681c09d10ae 0x340c32f82811a02 0x1fac0e18865036e))) (q (q (w 0x11e446c4d01900a 0x16144f788629a07 0x16c42cc83c709ba 0xfac42f8867085e) (w 0x126c537854319fe 0x195432c88c91a06 0x34043a982170502 0x207c0db81c310ca)) (q (w 0x1c4a2c2c7eb100a 0x201404e88571292 0x8043f54d018b0a 0x85c140865512be) (w 0x1fac2c28d010ea6 0x34065a68b6c8b0b 0x178c42c886710c6 0x207c42e85e50bbe))))) (q (q (q (q (w 0x166429f8b089a07 0x127458d82af071e 0x1d4c064885914de 0x1cb440f885d1996) (w 0x1616681858519ce 0x332c3a982171319 0x20142c288650386 0x11e467a45858fd6)) (q (w 0x2b4e569849a931b 0x164c2cc8867131a 0x241a67ac5cf0b12 0x70c04e854511a2) (w 0x1d4c10b8cf510ca 0x95468187eb1996 0x2da2c2c8050b0a 0x127423c40b787a2))) (q (q (w 0x127420f8bee99eb 0x341642c8d038936 0x1762683c1a91375 0x1c342d64d0988f2) (w 0x1c365fb84dd0a2e 0x28c667f8a311501 0x197c4648bd31a11 0x25dc26e82810cb2)) (q (w 0x14e44318a3110ce 0x96c40f854310be 0x2f4e40285850eee 0x1c4c23c895b128d) (w 0x251e40f885d00ee 0x1d4c10b89c50e25 0x2f4c43281c3128e 0x16143bb825b0fd6)))) (q (q (q (w 0x301c66949c5900a 0x23242d684dd10c6 0x258414083eb0cb2 0x16642c9886712ee) (w 0x150c2e7885f0b12 0x1ddc12d881f10ba 0x27164e288050b0a 0x1c0c10b89470ea5)) (q (w 0x1fac4e288650386 0x20142c2877704b6 0x251e2c985ce8e07 0x1d4a4e2c5e319d1) (w 0x2ec061872d1a0a 0x21744e2870319ce 0x16162c28777103e 0x2b2381c1c30e25))) (q (q (w 0xe2c48e8bd39772 0x207c42e894508ba 0x15144214cd38b0a 0x210a67fcbf519cf) (w 0x30c5cbc545172e 0x218a682c47910b2 0x1d4c0648539172e 0x11bc665847910b2)) (q (w 0x23625cbc5850892 0x34146744d0991a2 0x2e5c3bb85850892 0x218c4688d069a0b) (w 0x1cb405f85390a8a 0x1ddc682845d19a6 0x16162c28805172e 0x280632a86451401)))))) (q (q (q (q (q (w 0x241a2c2c9c50b09 0x2b2a4e2c8650386 0x29a42ac4b97889e 0x334e080820294d3) (w 0x133c26982d909dd 0x28b41a380669a0b 0x1cb41c7849f093a 0x65c0cf819d10c6)) (q (w 0x28b2685c81f10ba 0x3e4528445b88b6 0x343609f814501fe 0x253a687c4030919) (w 0xdc285494f828e 0x127c2368a2c9a23 0xe3c24f446d893a 0x345631f8cd29a27))) (q (q (w 0x25dc68bc5e50bb2 0x34663f5885908f2 0x263c43081b7129d 0x133c2518d1b812a) (w 0x4042c985bb09b6 0x34763f5893d0d7a 0x219468fc1c30409 0x334c1088d1d1a43)) (q (w 0x179423c85d90c7e 0x34763f5810110b2 0x136c691c2111939 0x201468e8d189a4b) (w 0x176268cc5850f9e 0x179423c87eb0fb6 0x6341234d1d90b2 0x1764323865f04fe)))) (q (q (q (w 0x179423c88050e1e 0x349e2c287cf10b2 0x3472694c18d04fd 0x218a68ec9771a4e) (w 0x64c695c19f0a6a 0x346c2568861028e 0x346e42f85d90c62 0x253c696c53b10c1)) (q (w 0x346c3f58d2703fa 0x11e442c85e510be 0x346e40285850f9e 0x16462ba85910af1) (w 0x17cc30e86fb094e 0x8541098d278bd6 0x34bc69481fe9a5f 0x197c31f8243027e))) (q (q (w 0x1c3c2ec864713a2 0x346c43281c3129e 0x1fac40287a110b6 0x179423c85850f9e) (w 0x252323c5a310b2 0x191c68e4d1b895a 0x344443046479a32 0x20741208a510a76)) (q (w 0x241c3d0825910b6 0x3e42f5861d0952 0x1b3c31f820301fe 0x17942b5870f0bb2) (w 0x345c42f825704b2 0x11e442c864712ee 0x20143f585850f9e 0x1fac4e2885b0f42))))) (q (q (q (q (w 0x201442c85e508f2 0x28dc31949c592ee 0x18ca51bc10117f2 0x304c3a948bf917e) (w 0x218c2dc819f13da 0x1b1c267852309b6 0x11cc2328b170946 0x164c5f0894708e2)) (q (w 0x216423c881f10ba 0x1af46908101098a 0x4042ec893d0c7e 0x95442c85e508f2) (w 0x1b52688c25b0eee 0x1d4c60780c91896 0x12b41f589ed10c2 0x13cc58b85b90946))) (q (q (w 0x11c45b8847308ca 0x2f844a385170892 0x11e440f885d0b26 0x312e42f88590bca) (w 0x7fc1398bb71a5d 0x282a5dbc1c304b2 0x51c5664a0b88ca 0x1bec2c884a71a2f)) (q (w 0x3e42f585f30c3a 0x2744318863f176e 0x21940e1870f0bb2 0x1e8442d8d111896) (w 0x95442c85e508f2 0x96c3bb825704b2 0x201432389c50b46 0x191e2c287cf0fd6)))) (q (q (q (w 0x2d124e2c51b181d 0x2ede15282a91526 0x173a625c13f0325 0x14cc4314d118b32) (w 0x259413f4d19833e 0x177c43089659a32 0xbcc4a24d1d8202 0x217424f849d00d2)) (q (w 0x218c396838f103e 0x18a40cb819f033a 0x4042ef8d1d028e 0x34865b688629a3b) (w 0x34a640f885d033e 0x2324370870d1a41 0x34a40c9862d11a6 0x90443285cf0b32))) (q (q (w 0x177c40f885d0386 0x1ddc23782550202 0x218a386cd1d04b6 0x174428b8523146e) (w 0x28de1c7849c91a7 0x67c0ce88630e5a 0x21840a381931a43 0x18cc31e894b11a6)) (q (w 0x96c3bb846f0e1a 0x1c360808d1d04aa 0x18a2469c5df12c9 0x234c43081471a56) (w 0x25dc386885f0bbe 0x16143e7864710ce 0x245a314c8050fd6 0x20743148d0d1a56)))))))) (q (q (q (q (q (q (q (w 0x217c2ef87a110b6 0x191c43389770e1a 0x20143f585850f9e 0x34644b1827e8c53) (w 0x9fa469c5df10c2 0x90c32286551a56 0x177c31488d3028e 0x219c4bb870d10be)) (q (w 0x1fac2c287cf0c8e 0x14ec42f4629900a 0x1f3c43389770e1a 0x20143f586470b0a) (w 0x232456b85ae91a7 0x34a40c9862d0b5f 0x16bc36849638bbe 0x187425485af981e))) (q (q (w 0x21844b180f90bd6 0x145c2c4859911a6 0x90443285d10b9e 0x177c3d0885b0386) (w 0x1f3c43389770e1a 0x96412a87eb0b0a 0x96c3bb846f04ae 0x234e32388050c52)) (q (w 0x18f44dc8ad50aad 0x145c29188630402 0x177c4308d190ba2 0x348445f463d88de) (w 0x145c2c485ae917f 0x15ac25485d10b9e 0x2c4c46845af8bbe 0x1b4446484ea92c7)))) (q (q (q (w 0x145c32482f90a12 0x258c54a85d10b12 0x126a275c46f10c6 0x11bc2e8464993ca) (w 0xf44562853092c7 0x126c1a08aaf085e 0x15244b1849d14de 0x21742d7886509d6)) (q (w 0x140438685df103e 0x11bc0a388bf01f2 0x1b2c48387eb10ce 0x3e42f585f30c3a) (w 0x234c31e8147117e 0x96c12b877708de 0x177c314825504b2 0x20143d0885b12ee))) (q (q (w 0x191c2c287cf0fd6 0x14439643d190ce 0x126c67b8af889d7 0x1dda2d7c45d093a) (w 0x95412d894708de 0x85c4c087528c53 0xbb44a2463d8fd6 0x16e424d870d8cca)) (q (w 0x218245fc593084e 0x343410148d39a36 0x1e8442d881d122e 0x9fc32a895f0fd6) (w 0x51c469885e922f 0x2cd412188d38202 0x195432287eb122e 0xe3c396491784fe))))) (q (q (q (q (w 0x207c42e80c50cca 0x6dc5ef898e92cb 0x234c0ff498190c6 0x257c32289810486) (w 0x218c4b2827d0caa 0x22fc3a989170bc6 0x207c42e86290c7a 0x191c68587eb100a)) (q (w 0x18f62c287cf07a2 0x1ca45fccbd04fd 0x2f541a085d50b3e 0x126c5168427083a) (w 0x96c3bb846f08da 0x234e40f885d04aa 0x245e2138c3116b5 0x4040a38d2d10bd))) (q (q (w 0x257c32289d70486 0x1d4c4b2827d0caa 0x22fc2f18863122e 0x1f3c685881f10ba) (w 0x22fe46987eb0386 0x218c22e85e319d9 0x109c4a089170936 0x234c45f82170ea6)) (q (w 0x217431e88650386 0x16143f58805103e 0x13621e8c3d10c8e 0xf42259c53b0966) (w 0x8b42f6458580f2 0x1a5c204463d8452 0xe1c60544098c36 0x160e1f185828c8f)))) (q (q (q (w 0x17b234bc1470485 0x336245fc1b30362 0x7c42e649178192 0x12942bc496583e6) (w 0x2b1666a87dc9303 0xa1256ac255134d 0x179432a86ff19a2 0x95c67d810695af)) (q (w 0xa0425281a70346 0x195456b86bd050a 0x217c26e88d9127a 0xf440fd87a110b6) (w 0x2b5e40288670bca 0x23a464e82f10269 0x251c1788b70826b 0x16f2589c8e9193a))) (q (q (w 0x2ccc2cf84fd05e2 0x2a841b58b98966b 0x6f41f585f311c6 0x5942ba8ba90b82) (w 0x162426d84df09c2 0x42c57b84cf0bda 0x216c40e87dd01ee 0x21941e885490f42)) (q (w 0x24f435e870f13a2 0x24025ccc80510be 0x73c19048d591aa 0x16c41e0858e8643) (w 0x2dec29043c18b5a 0x302e194852096f7 0x173c2948599055d 0x96c3bb8b710ba2)))))) (q (q (q (q (q (w 0x32f640f885d04aa 0x18f2668c19f134d 0x21742c98b131592 0x3ec5bd4cd5903e) (w 0x303c28581930652 0x1c3c35c86cf1296 0x1ddc66a8865094a 0x95412c825b04ae)) (q (w 0xf443d0885b134e 0x33b640281470a92 0x164267bc5e5134d 0x17cc0e38cfb8df6) (w 0x64c09080370bd2 0x27444a582850a16 0x1c3c35c86550d9e 0x207443284a511b2))) (q (q (w 0x34360a387a110b6 0x2edc4a38465162d 0x1ddc6868d1d8b26 0x269c12c825b04ae) (w 0x207c42e885f0d8e 0x2184431819f0b46 0x18be2f2862e9a1b 0x142a47dc4dd11f5)) (q (w 0x34a6252870f0d9e 0x95446c8c371595 0x210c0cf836519ee 0x14cc29e87cf10c6) (w 0x2e0a61bc5e50a7e 0x269c111821f0aa6 0x210c56b836509ba 0x150c2a2886310be)))) (q (q (q (w 0x216c40e87cf0a72 0x154e43385e50f42 0x20140a385e519b5 0x9cc48745538aa6) (w 0x210c56b836511b2 0x14e42a1854510c6 0x154c43385e50f9e 0xa141128cd895af)) (q (w 0xcac2714b8387a2 0x2a8465985b1078a 0x9cc03c8c21131a 0x236432a86ff1706) (w 0xf443d0881d10be 0x219c42c85e508f2 0x2636402825704b2 0x67c1b289db1705))) (q (q (w 0x14d42a088631086 0x154c12a8ad7131a 0x30dc43085e510ce 0x2b522a9c47910b2) (w 0x167c534498d8bca 0x236467e86e11732 0x8443bb8b1310ca 0x276c141828504b6)) (q (w 0x179440f885d131a 0x19e24c6c365100a 0x136c178836f0a2e 0x23a464e8b1707d6) (w 0x42c3ee8593176e 0x2174677826d045a 0xdbe43183d1103e 0x29a667e859f1731))))) (q (q (q (q (w 0x28c410888650b7a 0x195422483eb0502 0x207c46c8acb11c6 0xd942a188610bca) (w 0x210c1b7825510c6 0x154c29c86df0a8a 0xdbe42c8479186e 0x173c1088a6910c9)) (q (w 0x19542248281128e 0x28c62f288d91596 0x29a640f885d1a39 0x19c428b8ab50cd9) (w 0xefc12b866f0ba2 0x28c437086cf0892 0x33f43878acb11c6 0x216c40e886511b2))) (q (q (w 0x217c40285e50f42 0xa0469288ce9463 0x1ac4355865f1372 0x11243bb8bf504b6) (w 0x2f844a38a690a2e 0xd944c6836f1462 0x150c2a288631086 0x179440285390dbe)) (q (w 0x11e442c8c3710c2 0xd3c471436f8aa6 0x2b6c43283eb1a52 0x33bc11684f9193a) (w 0x1aae402814707a2 0x123c10883eb11d1 0x248c32a84490502 0x14ac32686451502)))) (q (q (q (w 0xc840db82710486 0x263612a85e5131e 0x28c62f986cb1a09 0x71c0de86bd0bd2) (w 0x34a44a7893d0606 0x1aac4c68865094a 0x66443185371086 0x1b1c4d3819f0336)) (q (w 0x1e8442d881d10be 0x154c2d185e507a2 0x20141b787cf028e 0x11e442c8c3710c2) (w 0x67c58f46ab84aa 0x954355853510c6 0xdbc3e781470bca 0x216461b8861100a))) (q (q (w 0x282c60746ab88f2 0x1c3c17f86cf10ae 0x335443284a51a52 0x2636402814707a2) (w 0x2b242ad863d1939 0x303a505c59317c2 0xbf436781bd16f6 0x1294694870f129e)) (q (w 0x1ddc12d8a0b10ca 0x210c0cd8199131a 0x34342a4853719da 0xf443d0885b10be) (w 0x26364308805028e 0x18bc505cbbf0fb9 0x18be0cf85cf0b3e 0x1ac459986311415))))))) (q (q (q (q (q (q (w 0x11245b88bf509e6 0x8443bb8b130c5e 0x276c141890104b6 0x218c421819f06ca) (w 0x1aac4c685350a82 0x154c1b787cf028e 0x207c42e8c3710c2 0x179423c83d1100a)) (q (w 0xf4442c891710b2 0x7b40f8820e86df 0x210c041895a8aa7 0x50c0ee8abe8c5f) (w 0x2eca355c247048a 0x256e1e88917814e 0x338c29185250721 0x17444a0849d14de))) (q (q (w 0x8943bb875308de 0xa0c142825504b6 0x34642ef881f10ba 0x276e4698246931b) (w 0x14ac516863d132d 0x282e40f885d0a52 0x280a049cbdd0125 0x14cc0494a0385fe)) (q (w 0x21745db8b168127 0x1f72534c593103e 0x18f4562410b8216 0x167c3ee463d87a2) (w 0x2b4c51385d4956b 0x95412d877708de 0x51c2eb8b1e958b 0x8944a0875295a7)))) (q (q (q (w 0x22be40f885d115e 0x207c42e8bc711a1 0x2cce0a387c695af 0x2c6c2368a2d19bd) (w 0x2ede516849a9733 0x116c24f4bbf870a 0x28b422c445b893a 0x1cb422d838517de)) (q (w 0x127222dc05108b3 0x6a422c4bbf977e 0x2f1e32a8b8288b3 0x219c2ef85371a12) (w 0x30de28b896297bb 0x155466ac2550eee 0x13744d386e11376 0x150c2a2885f1a12))) (q (q (w 0x195266cc8670bbe 0x177c29e898d1a12 0x26ec66a498d90ce 0x150442f88af134e) (w 0x2e0a66ac8670bbe 0x145c50186d70cbe 0x96c3bb846f0ba2 0x33544218cd104aa)) (q (w 0x33643e7898d10c2 0x219c2ef8bdd10c6 0x2636402885706de 0x9543bb8c370a09) (w 0x1c3c4d389bb0d9e 0x178c43282ff19fa 0x218c534884310c2 0x14e436f85450a7e))))) (q (q (q (q (w 0x17ec4ed4b8390ae 0x2194252850b0dae 0x218404982ff028e 0x14cc505884310be) (w 0xdbc1e885370a6a 0x2512049c80510ae 0x276e3328bbf0716 0x207c42e80510e5a)) (q (w 0x34325dfc53d1086 0x2b5643185e315aa 0x21840a388d3163d 0x24c43185e3177e) (w 0x20144c68b830f9e 0x1aac21e409386de 0x17ac3108107094a 0x1e8442d8281043e))) (q (q (w 0x68c0d383d103f6 0x1a7c2ec85fb0126 0x215c49e86bd120a 0x262a083c5df100a) (w 0x9cc3bb85ad08de 0x1bfc083825504b6 0x218426e82ff0caa 0x218c42f88431a12)) (q (w 0x14e42a185450a7e 0x201442b836f0316 0x41e43385df0126 0x91c24f82f11979) (w 0x145c252856910ca 0x17ec3678a030a16 0x217c17f85d90e1e 0x14d40a3838f1086)))) (q (q (q (w 0x218c430872d0a6e 0x1f3c0cf8d19033a 0xdbc43385df020e 0x24c0cb880510ae) (w 0x153467584ce820f 0x1b3c35e813d0a0a 0x33f4387893d1a52 0x21842f1886505fe)) (q (w 0x218c534885f1086 0x1b7c2a185450a7e 0x18860cb88570a72 0x41c3108d0b0f9d) (w 0x2f1a049c36f0126 0x41e43385df11b2 0x8941408b910b59 0x195437f8d030ea6))) (q (q (w 0x6a426e88d90e5a 0x14e42a1886310be 0x177c22e881f10ba 0x34843e7462190ce) (w 0x24c22e81070c42 0x1b5c285410786de 0x2dbc2db82f90ed6 0x21942ce84a5180e)) (q (w 0x2a042e5814704aa 0x1f3c42f88610ba2 0x14e429a85331416 0xf44402881f10ba) (w 0x178c4d3462188ba 0x2e3c297863c8d57 0x2a542e8859d0b3e 0x14fc35582550c52)))))) (q (q (q (q (q (w 0x218c22e88050a8a 0xdbc04981070c42 0x16742878b6e8c7b 0x9543148a950ba2) (w 0x218c40286ab08ba 0xdbc04981070c42 0x207c42e845a8a1f 0x143c56a85411086)) (q (w 0x2014310863d0f9e 0x116e083809306de 0x172c2b085b3092d 0x143e40f8a0b194a) (w 0x65c287845910c5 0x24c22e810708b6 0xdbc1e8881f10ba 0x117451b84ea8127))) (q (q (w 0x14dc3e7884311a2 0x145c45741078a72 0x2b4c4698ac510ce 0x14f43e7885f10c2) (w 0x23444a485450a82 0x41c43185d710ae 0x24c1b7880512b6 0x234422e8a36820f)) (q (w 0x116629c853714fa 0x67c3e785450c5d 0x24c083845910c6 0x11b2049c36f07a2) (w 0x2472083c46914b2 0x2645d9436f8716 0x16143a980bb0eee 0xf7a049c09307a2)))) (q (q (q (w 0xa1222cc289051a 0x9920d2c215034a 0xae44ef42658ca2 0x1cac1b2873a88b7) (w 0x195411d450f956e 0xd9c422458591b2 0xf34178842c86cf 0x1d22310c5bd0b76)) (q (w 0x3242197c9d5065e 0x16f207ac0f50012 0x2c5a314c59f0462 0x14a42e8462f8b26) (w 0x19465b882af0c7b 0x1da2355c6e50aa9 0x23ba457c1b10366 0x238a469c1010572))) (q (q (w 0xe743d9495b86ca 0x26361348c629317 0x282e39f82190e45 0x29a61418281033a) (w 0x2fd253ec19f15bd 0x233a55bca7d1522 0x2fd2548cbf51522 0x24022a8c3650aa2)) (q (w 0x19b2562cbf5124a 0x20ca569c45508a6 0x2b5614688210f66 0x216256fc2610be5) (w 0xd3c21d4b1f8bca 0x2e0e10885c0869f 0x318a5c8c4a308b5 0x12dc2d54bbf84de))))) (q (q (q (q (w 0x63c1234bc78976 0x193632e864d0506 0x2b2c34d83250875 0x33925eec44d0e1e) (w 0x1465a4c3781be 0x324612a818898c7 0x229a652c59d0b79 0x9bc5f049d993b2)) (q (w 0x67c58e4cb58a4e 0x178c6684cbd8bbe 0x30c065871a99a3 0x33661b08d0e99ab) (w 0x33ae11885970b79 0x16c2676c101189d 0x33be2f2821907ea 0x19ca67bc2b909a5))) (q (q (w 0x285c2e04d098016 0x1fa410c8854942f 0x273c10c8c5c9a17 0x2400286a4939f) (w 0x8cc27a85ba9a1b 0x34660618bf49a1f 0x9b6137826d1395 0x31824ddc0c31375)) (q (w 0xd8447149cb828e 0x1433e4d1d87e6 0x30c3ba4d218012 0x34ae0d8872a9a4b) (w 0x23aa4ddc5e51375 0x34b643587a51042 0x1ee4447883711d5 0x2c1602a8b0491d7)))) (q (q (q (w 0x15fa697c0990d5d 0x13e464e4d3181ba 0x34d613487689a67 0x3d269bc3970cc5) (w 0x4046244d3982ea 0x34f63b48ce49a77 0x1cda69fc3f511bd 0x13746764d4180a2)) (q (w 0x205c0a388a69a87 0x7de0fb857e9a8b 0x351e40981471145 0x352642881a10e55) (w 0x167c6a5c6210b9d 0x353e06487609a9b 0x348269ecc6b1a79 0xae444e4d219122))) (q (q (w 0x1d4420388549aa3 0x355620388169aa7 0x318a6abc2290209 0x31c38d4c638e6a) (w 0x1d2a060c0c10e82 0xd944634d559aaa 0x120c24784911aa6 0x1d72470c8e11ab3)) (q (w 0x2f43c24d5b87ee 0x154c3ee4d5d8ec2 0x357e3b4898e8aa7 0x10b26b0c9e3162d) (w 0x327447489e309f6 0x23241e2868e885b 0x137447983710656 0x1a3e6598aa1127a))))))))) (q (q (q (q (q (q (q (q (w 0xdac1b884010cd9 0x211422787749ac7 0x1f2e3e58be69acb 0x52a6b3c59315ed) (w 0xf2c6224d6989ba 0x173c2e885a10a5e 0x2f3e5e788068a5f 0x34320ecc1d915c9)) (q (w 0xfdc4314d0d8efe 0x30ac4304d6b8ec2 0x1d2c1fb88049adb 0x35c60418c1a9adf) (w 0x45660d81151775 0x18403382ef0061 0x1f0c6b4867c80c3 0x14442a4bbb8ce6))) (q (q (w 0xce42214d738e7e 0x35d603d8c8a8887 0x9b2646c0791919 0x2c5d9426d84d6) (w 0x2f4623f8bd09aef 0x33e2187c5e3061d 0xa74618447788ee 0x24062f189009863)) (q (w 0x2fda55dc47b1575 0x177466c4bf78bb6 0x2c262338b0899b3 0x319a345c4b70d15) (w 0x34c5d24c6781de 0x2dee25c8b7a974b 0x294261fc5e5187d 0x17945624a5181aa)))) (q (q (q (w 0x234e24088d2958b 0x921a7c47f069d 0x12b42be40258172 0x30c61538c3099f3) (w 0x336255dc5dd1575 0x11fc58a447b88f6 0x2c262cc8b08962b 0x29f22a8c5e10aa1)) (q (w 0x177c58e4a7d8bc6 0x2ade2f18ab6963b 0x36a188c5250621 0x2f46464cd98106) (w 0x24c433b4d798d4a 0x120c4c48cad1242 0x12943394931814a 0x35f603c8c209af7))) (q (q (w 0x57a6bfc50d0d8d 0x136c2b44d8182ea 0x36162b8850a9b07 0x15f26c3c45d162d) (w 0x2643d54d89852a 0x94a6c6c77b1b17 0x2a8c2174d8f8412 0x298c1c88d91893e)) (q (w 0x2e8429e831a9b27 0x365e04180e49b2b 0x45260acc151009 0x30645dd4d998132) (w 0x367605387949b37 0x2de23480b70935 0x126c234c41f16d9 0x28fc15c886e9b3f))))) (q (q (q (q (w 0x116440e4da187ba 0xab46c3896888b3 0xfd44044d878986 0xff43ae4805900a) (w 0x29c3e14da390be 0xbc04b4da58106 0x54160402f893e 0xa843564015899e)) (q (w 0x2f243bd40978522 0x132626489ae8583 0x1a641228b250871 0x28a416746458c8a) (w 0x42a356c3ad15ea 0xeb4223410b81d6 0xb2616482ae95eb 0x17b462e83f5195d))) (q (q (w 0x218c1fa8880964b 0x201440b4bc99156 0x36a622788769b4f 0x25a6d5c9451445) (w 0x2bb204bc29d052a 0x19f43a28dad844a 0x8943a24daf8ce6 0x24c604d89309b63)) (q (w 0x366a6d9c0c90e95 0x2643c24d9b9b62 0x36de04089209b6b 0x19f26dcc0810125) (w 0x36ee06187850132 0x174a6dec0a50cf9 0x9545fc85d38a2e 0x269c37085890892)))) (q (q (q (w 0x67c46c88f31542 0x1d7411288d49b7f 0x307a46ac04b1b7e 0x1d0246ac8d50906) (w 0x235406180c90136 0x307e0e98ce491ab 0x1a9246ac07911a9 0x37060528dbf8136)) (q (w 0x23546de4dc38186 0x37164d48cd091ab 0x88c10f84b9188d 0x2fe41b588b71172) (w 0x1b8448786bd1202 0x236449e8cd10caa 0x23ca623c4dd033e 0x12e41ff868f0b16))) (q (q (w 0xdc45fc88b7188e 0x24f447d86e10d7a 0x162e26e819f11b2 0xdc43358b0b1201) (w 0x195412c82570896 0x33445508cb317ba 0x20bc3d8886f11b2 0x12c2c5880f110e)) (q (w 0x2846e24b0b91aa 0x12c46a858b1616 0xfd46dc88c29617 0x12c241858b1616) (w 0x162c33948c391aa 0x1d122c5c8c30096 0x1e43a048c39b6e 0x3240618b0b8132)))))) (q (q (q (q (q (w 0x1d12623c58b17f3 0x311c6dbc0c900f2 0x264481458b8b16 0x63c66d4c479542) (w 0x36e63c2825b1376 0x19ac14081e51341 0x100c12d89bb0162 0x311c3c2890307fe)) (q (w 0x223c41b87b90132 0x2f7446c860b0caa 0x796409804b10e6 0x12c0f280a11b71) (w 0x19f446a858b1026 0x2862c58dbb0b16 0x7964ad8d651541 0x2fd2106c20d0329))) (q (q (w 0x210c42b8777089e 0x7962a281e48b17 0x17cc4d3817317ed 0x87c1e2866d0ce2) (w 0x22e46b488f30446 0x1af437084dd116e 0x236437f8bc7127a 0x22e666783c0916f)) (q (w 0xfd446ac0870125 0x26405381e5188f 0xdc445b41e5814a 0x22de6598aa106d6) (w 0x1602050c1e50141 0x2043a241e58752 0x39c046823c8103 0x25c0408c1b01c6)))) (q (q (q (w 0xfd420388c28103 0x25e0508673116e 0x25c5fc80791b35 0x28604b8bf91766) (w 0x96c3e280790ec1 0x29c40987851206 0x28433e80a50132 0x52c12c84e28143)) (q (w 0x19541128cc912e2 0x9545c543a991b2 0xee40ee8c748f8b 0x2a845ee871306e2) (w 0x26ec5cb84770502 0x236432a825b089e 0x1e220eec9050d3e 0x1f0443b81dd0132))) (q (q (w 0x29c40b8897107e 0x1f0c05088ab014a 0x2943e148b78142 0x2e2e04c87c29187) (w 0x22dc0618b978f12 0x14dc3ba40a18142 0x1ddc3c383f504ba 0x214a45bc44f0f02)) (q (w 0xe744c04c758572 0x227a664c6731303 0x31d651f83dd18ea 0x250c4d3821f1341) (w 0x116406783a89287 0xea64828693191a 0x95468e866b1285 0x27fc2e88845076e))))) (q (q (q (q (w 0x129428385170a6e 0x1b3c224832b028e 0x1c3c55088e310e2 0x1e9443588210a66) (w 0x21d4403886f10da 0x14e4025494387ea 0x284049894313ff 0x303c13984c89287)) (q (w 0x162428b8d3f0b56 0xfd412a85cf0ba2 0x1c3c36788d90dfe 0x51c12384c9828e) (w 0x17ec224853310e2 0xfd440385d91542 0x16ae437809313fe 0x27fe46c865516a9))) (q (q (w 0x245a541c1ef1505 0x2044984b5587ea 0x2482498c483014a 0x120c0528ccf8102) (w 0x24c6054893107ea 0x24c405088b71285 0x1e7a45bcaa1010e 0x19cc667825d0a6e)) (q (w 0x22dc04c87a70cee 0x24c462380a10906 0xd9e1b3872e916f 0x2a8422984550751) (w 0x2743ca86730d4a 0x132466d43a9814e 0x1abc3ca8673028e 0x24c41d488b68993)))) (q (q (q (w 0x245e1ea89168753 0x22dc5aa88b70752 0xebc05280808753 0x120c0e98a9b154a) (w 0x1e0a040c6c70752 0x6dc04c8bcf1a2e 0x1b1c24184c919ca 0x16ac550844f0892)) (q (w 0x14e404983f50096 0x21c04083a90142 0x111a1d4c0a90103 0x1124264803d1656) (w 0xfd449e8aa112da 0xea402580930102 0x28429c8081122e 0x20429980a08103))) (q (q (w 0x32c06487188103 0x2045fc8db68753 0x132606186a48103 0x34da2d5c4a518c1) (w 0x24e423c48b78742 0x24e61858a2c9263 0x250e437847f1099 0x2cae15185251555)) (q (w 0x2d56439847f10a1 0xd6a5fcc47f0e5d 0x10bc07182e5062e 0x24c40f985b7047a) (w 0x2a944a980790106 0x1b1c2bf863708f2 0xb94611820e85cb 0x2442172c6370106))))))) (q (q (q (q (q (q (w 0x18dc04182e5014e 0xb9405386b285cb 0x12043cf42e58106 0x1ace05380831766) (w 0x21c359853d05ca 0x1b1c60f809285cb 0x1ace01088d10a7a 0x6d60da813700c9)) (q (w 0x2d2a0f2c59903c9 0x308e2eb84dd044a 0x1aca623c59515c1 0x2f9a172c2e5010e) (w 0x1ace4a280f104e2 0x14c407781850a5d 0x117418e83a716a2 0xa441f4452f88f2))) (q (q (w 0x279454a4ccf852a 0x117457c80ef030a 0x2a5408b8530952b 0x11e4560845d15f2) (w 0x25744b482e51262 0x45e48b847908ba 0x23d424b835716dd 0x245c5608117145a)) (q (w 0x11744b4895d05ca 0xcec5b7411788f2 0x29c53542e58552 0xcea48bc0830677) (w 0x45e0418117010e 0x38c60d80790479 0x294049423d81ce 0x2eca19dc1170042)))) (q (q (q (w 0x21c08b833b0042 0x245c46841178a6e 0x201a08bc1170677 0x45a48bc80308fe) (w 0xa4c49c4117810e 0x1f3423f87d09273 0x2b065fc872a952b 0x11fe3ba847f0ef1)) (q (w 0x104c514834115f1 0xcea68bc49b17f3 0x45e08b8541010e 0x14ba18ecb310639) (w 0x296423c8b5115ba 0x14be0d48b4a8677 0xdfc1bb8b0912a5 0x226442082ae95bb))) (q (q (w 0x2512598c4130822 0x325c00642c7858e 0x1c0058a56992f 0x34de08086329a3b) (w 0x206269fc0bf0e31 0x295a6b2c5d715aa 0x34744a24a57810a 0x320c6cdc4791492)) (q (w 0x1dc5354cf599ea 0x36de1e38c4494d7 0x1c6a6dcc3fd0ea1 0x2f9a6ddc0bb018a) (w 0x14dc2bf86b3049a 0x3cc25e84c301e2 0x18dc23c846f128a 0x1ace23c849d19ea))))) (q (q (q (q (w 0x33d431b89c908f1 0x40447285b09393 0x151464487d70436 0x127c24e83eb082a) (w 0x222444884a509ba 0x223444a85410a6e 0x1acc4e488990fe6 0x33d408b84790bae)) (q (w 0x239669f87408d67 0x272639d80c50ec1 0x1ace67a853d0d65 0x9a429b853d14c9) (w 0x10bc15483cf0b9e 0xf4440f89451292 0x11e4010895710ae 0x32043598cf5022e))) (q (q (w 0x252638f84788d67 0x104424f46b38d66 0x11e435988d114cb 0x1acc53284789903) (w 0x2a240cf850294cb 0x2a2c5468a8710c2 0x2474532895510ce 0x14dc2a0853d0a8a)) (q (w 0x45c23c80211902 0x6a461145038d66 0x1ddc240877492ab 0x1a40bf804c94cb) (w 0x12044294a8780c6 0x29c423c4a8990ca 0x1fa2281c5030d66 0x1ace08b87eb0902)))) (q (q (q (w 0x29c63a884810ea5 0x16f409c85f50afd 0x3b411a89b68beb 0xc3c3fc4a8b81e6) (w 0x200a546c7e90e46 0x45c1e8848113ee 0x8456b49f78d66 0x140c23c849f0826)) (q (w 0x95401245039292 0x11bc2e680ff08fe 0x150c28b857b152a 0x12dc274855709b2) (w 0x26e407b80d11286 0x321c6118b4b0c1a 0x2bfc06286570cb6 0xfa403d81a914ba))) (q (q (w 0xbb41718b551582 0x366c1c48b850716 0x23441ae85d70432 0x11e424a811714b6) (w 0x294c2248d650a06 0x140c1ae8954804b 0x175e052891689b3 0x946cd87d91709)) (q (w 0x23442818479092a 0x2aac0628b2c804b 0x2fbc1a08ac117e2 0x126c1f5840b1452) (w 0x347452488d10a06 0x45c52d821b08f2 0x126a306c02514a6 0x183452e8657882a)))))) (q (q (q (q (q (w 0x183601288d108f2 0x234232bc65708f1 0x2b1c2ea465b94ae 0x1834209849a8fb3) (w 0x183601288d108f2 0x11e4306802514dd 0x32246dd8c22804b 0xd742a2807b1166)) (q (w 0xdfc44889dd08de 0x12541c086371276 0x24ec44c850308f2 0x18dc2818479092a) (w 0x31426c460d804a 0x277444887350eb6 0x126c2058a291662 0x140c1c0837f06ee))) (q (q (w 0x11e432b80250c6e 0xf3c49d44d98c1a 0xdfc1bb84671432 0x11e4012895712a6) (w 0x13642818021103e 0x1836052867689b3 0x23e6281835d11f1 0xf241e982cd15c1)) (q (w 0x254c24d8413197e 0xdfc1bd8637197e 0x136420980250a06 0x25145a242cd88f2) (w 0x13641668957103e 0x941bb837f06f6 0x8628184790042 0x19da012c0a70cf9)))) (q (q (q (w 0x2fe419d42cd814e 0x25a418e83ad074e 0x140c23c845d12ba 0x28a4498433b8042) (w 0x140c23c83770c6e 0x1f5a26cc33b0042 0x222425288f90a8a 0x1cd403686270a82)) (q (w 0x22643f9888d1122 0x12f407684c301e2 0xdfc1c084d901e6 0x140c08b84790676) (w 0x320c24d406d8042 0x8423c806d0826 0xcee641802080db 0x13664488839055d))) (q (q (w 0xf1c21780a714d5 0x29ec18e8a6f0936 0x1b4010850308f2 0x289c4a9406d8676) (w 0xdfc4b4895d1432 0x11e419d806d06ee 0x2d1a036c0210a06 0x2a0219dc297052a)) (q (w 0x111451685f90682 0x25a4281831d0936 0x11e422e895d00da 0xdec5a2431d8042) (w 0x25a4281837706fe 0x11e422e895d00da 0x2a22010c31d0042 0x2eda036ca6513ee))))) (q (q (q (q (w 0x1ec468431d96d2 0x2d3c04c847e86ff 0x14fc54a81010cb6 0x14ec4a1811714b6) (w 0x297432d85d70042 0x11e468b850288ff 0xdfe1bf847e8baf 0x257428182eb0d59)) (q (w 0x841bf845d12d2 0x166452c42eb88f2 0x25a44ae850313de 0x11fe23c802108ba) (w 0x14fc53f8c95169d 0x200c3598021022e 0x299405483d10902 0x14ec1758a71013a))) (q (q (w 0x45e010837f022e 0x11744b4895d0bad 0xbae08b847906fe 0xdfc054809d00d9) (w 0x1b608b82eb14e2 0x15ec18881770a29 0x23dc1a08b2b0ba2 0x126c530839112d6)) (q (w 0x11fc08b8d0314de 0x11744b4895d0a06 0x45e23c802106fe 0x1b432b831d0b5d) (w 0x11744ae8969022e 0x1b6010847906fe 0x86036853d0041 0x1dba036cdbb11c9)))) (q (q (q (w 0x236208bc74b0176 0xe4c3d942eb8042 0xc7604386ea8623 0xdfe42380cb0e55) (w 0x1eba23cc0870fd9 0x1de223fcb150042 0x2c52240c7550176 0x3243af45038d3e)) (q (w 0x32404c8d748af7 0x175e03d875e8b5f 0xea43ab80c50e61 0x211c556887e8753) (w 0x13e456d46378042 0xb264d982c88caf 0x2f4232dc5430095 0xb8c58646b38562))) (q (q (w 0x1a6c58a4735893e 0x1f5e1c5849e8f5f 0x84387869b0e69 0x17de65f85f68e6b) (w 0x15f2468c09901c9 0x196a26bc5b909ae 0x135c1f448e5833e 0x23de0108aca89af)) (q (w 0x21ca47ccb750f65 0x10e248bc84506ca 0x21c5a344398042 0x250e010870a9263) (w 0x25262338a59093d 0x255611f846f129a 0x1dd44288d070e55 0x137418749578042)))))))) (q (q (q (q (q (q (q (w 0x21dc43788730e5e 0x8446c89430dc2 0x1d4405d895692d7 0x271c39749578eea) (w 0x17644a1865f0ef2 0x25aa4e3ca1d0042 0x255c4e3804b0a86 0x2fbc17183e90726)) (q (w 0x8411f894d093e 0x119c224895500f6 0x8fc237894d128a 0x255e2ef885485c7) (w 0x330a4b5c5df10ed 0x1d7a171c2e312aa 0x248c43f88a7157a 0x255601089050f66))) (q (q (w 0x844348bcb1541 0x27765688750938f 0x1c2c42249ef9aa6 0x1c2e010899f0892) (w 0x2b424aac44912a9 0x8443487551796 0x15ee2bd887e93ef 0x11244fb89550f66)) (q (w 0xe4c385807b133e 0x8fc29a86c71262 0x30c0ee470b85c6 0x1e74422877510a2) (w 0x267c42388491032 0x2c5443f49558042 0x241434d89231ab2 0x289e4cf80210e1e)))) (q (q (q (w 0x32840a3825b056d 0x2926010887f0ef6 0x289a529c3931285 0x30fa513c95500f6) (w 0x21a4439836511ca 0x844aa8a270ef2 0x289e03d857a91cb 0x30c4344a5788fe)) (q (w 0x239452b8a5b8ef2 0x1dd2472c99f12aa 0x11de423884508ee 0x1de44348d1910e5) (w 0x1a6c49184771286 0x24c41c9870f120a 0x8fc22488e50d8e 0x8438582e3133e))) (q (q (w 0x211c03d89ee88ef 0x2fd2472c0210892 0x248c43f88a3144e 0x8422489050f66) (w 0x11c41648393133e 0x271a472c8e508e6 0x21a403d89559762 0xb8c4cf844911ca)) (q (w 0x2d5a23bc4770e16 0xe4c1718021133e 0x8fc23b86c71262 0x11dc03d89f688ef) (w 0xa02171c2e30892 0x197c19789011216 0x1ec04380210bb2 0xb8c29f804b0a66))))) (q (q (q (q (w 0x14cc66144778042 0x11de17184770e17 0x14cc44088c11171 0x21e4140828504ae) (w 0x25f245cc8850f52 0x197c37f88b9010e 0x15ac29d85d911b2 0x84237899f05c6)) (q (w 0xa8c162447788ee 0x22e603d8d58858b 0x112448289230a66 0xb8c0108483133e) (w 0x294c167447788ee 0x1cd416248e58892 0xb8c224853b11ca 0x23ec1a889ac8e6b))) (q (q (w 0x12c3f7819f0202 0x24f435e853f010e 0x21f429988810042 0x11bc42388850a76) (w 0x1cba1a8c2e30e6a 0x1de45f78735817e 0x21a4233846f093e 0x11dc385835110da)) (q (w 0x30c3bc435185c6 0xb3c1c9894311cb 0x1c2c224853b058a 0xd4424182e308ee) (w 0x1c2e0cf827e85c7 0x11dc1a885af05c5 0xd46176866485c7 0x164c2dc8cbf0e19)))) (q (q (q (w 0x193c0f886ea88ef 0x23a404380dd03ca 0x11dc11f85930272 0x1c5c2bf41e585c6) (w 0x7945b884f30d8e 0x16e465f88e9047e 0x25920f2c2e30b26 0x21c04a82350a1a)) (q (w 0x4e447481e500f6 0x7520f2c2e30b26 0xb2436342e3810e 0x10444a245af968e) (w 0xf3416288e68dd7 0x79411f894d0dd6 0x15f40a38bac8e1b 0x14e41c985890096))) (q (q (w 0x1c3c3d988df0d9e 0x8443f8ca1108e 0x22142078757044a 0x7941f5844910f6) (w 0x1c34237899f08e6 0x239e60187508e2f 0x142c1c984a3168d 0x51c47382ff0f66)) (q (w 0x2a8411f840f0af6 0x1c3c367844907d6 0xc4444649318042 0x24c2188c84b1366) (w 0xc4429c804b010e 0x11cc0108449133e 0x1c340f2871708de 0x21b420789f68e2f)))))) (q (q (q (q (q (w 0x11bc23985330e2e 0x1c5e0f284490e1a 0x349438080c30f09 0x24fa498c0211542) (w 0x24fe3c188a3033e 0x21c0db89070fdd 0x237c1c985890b02 0x21fc42384490f66)) (q (w 0x22143ab82250042 0x14ec6b4887c929b 0x103c3ab8225129a 0xfac43d88851102) (w 0x11bc38b8cc303ca 0x2536010870d08e6 0x2a846a7870113b9 0x271e0108cc307d6))) (q (q (w 0x103c42587011121 0x11244a683eb138e 0x1c34239871703ca 0x21a42078954929b) (w 0x11bc239894d10da 0x112438b8cc30e1a 0xcbc142470d83ca 0x6dc637898e8e2f)) (q (w 0x51c2fd804b048a 0x328458a82b70d42 0x84209884710fe 0x263c0f682e2848b) (w 0x193c11f85350d8e 0x1c3420983cd0b26 0x1f1c35842e383ca 0xd946a747c7828e)))) (q (q (q (w 0x123c2468d25129b 0x24fa4aac0210bca 0x2d842be47c78f8e 0x12c2a186c7127f) (w 0x255435386990f8e 0x91420d83eb05c6 0x164c1e6864f04aa 0x11240f2870d0826)) (q (w 0x191435342458042 0x85c23c42e38042 0x123c358865f0d9a 0xfac3bc80bd126a) (w 0x193c12a88690892 0x1d542098593079a 0x840f2870d0836 0x1a82122c24508f3))) (q (q (w 0xbfc12a8437198e 0x1d6c3d183930422 0x212c4d989b7111a 0x9145b8887b10da) (w 0x105c20d84130892 0x91601081e50e1a 0xd8c15a84df05c1 0xa04338808f0cda)) (q (w 0x14cc4408a4f0506 0x182c058806f00e2 0x21f405d86450caa 0x1ea442387570ef6) (w 0x104c1f58879104a 0x8412a841b0b26 0x67c064898480df 0x14cc171895480e3))))) (q (q (q (q (w 0x106c2c983eb00de 0x11d4191847904aa 0x14ec2c983cd0c9e 0x1c342098449048a) (w 0x1c4025406f83ca 0x1e8c26c853f04aa 0x2dc4299887b0eb6 0x105c122806f08e6)) (q (w 0xf3438684130836 0x8422481e507d6 0x1bc6bb833a80df 0x269a037c3d5047e) (w 0x2ec5f540718042 0x23c05286a4811f 0xda45a5408f810a 0x79610d8cd28163))) (q (q (w 0x91639b81010e45 0xb864238d5311cd 0x181a171c7b310fd 0x161c4968a13036e) (w 0xb8c1c9893d059e 0x84363887d0fde 0x137e20a849e88f3 0x2442305c0990e89)) (q (w 0x281a322c587159e 0x1fa43a880c90d46 0x1a66010884710a2 0x249a350c19f0aa1) (w 0x56c06d46a38042 0x20246d98caa82b7 0x1f1e10c89ea8e1b 0x239e1e483cd059d)))) (q (q (q (w 0x249e44e81010ff1 0xf4c5c081391909 0x177c3d949558792 0x201c2248477102e) (w 0x119c2d783931022 0x16be40686eb08d6 0x2f321a8c3510b71 0x8429f804b00de)) (q (w 0x251437585af0fae 0x16be0378803101a 0x112440b807b0e19 0x204436388f88e1b) (w 0x95410b8cc691f3 0x123c327874b0d62 0x11241f583cd0836 0x84404876f0186))) (q (q (w 0x204c562865a930b 0x26144748af10422 0x1f8c224876f0186 0x842c989331012) (w 0x2dc438a842a934f 0x164c47c89a708e6 0x203422489330e1a 0x1bc2d78803100e)) (q (w 0x15643e386e28857 0x204c1b284dd033e 0x14fc02581010a66 0x203c40b85dd1006) (w 0x1f8c010806f0a76 0x1bc2d788090856 0x261429985f68e1b 0x23e64998593058a))))))) (q (q (q (q (q (w 0x145c6d98a911025 0x259411884db09ee 0x2a5c63588e90b72 0x11cc5b88cb50e2a) (w 0x1f8c406844911f2 0x346c04a85931012 0x200c2d7842b0e1a 0x2d84164442b80de)) (q (w 0x162449f45af8042 0x1b1c42684dd0b5a 0x1c3c464869b0b5e 0x1bac4958851127a) (w 0x21544ab8d0b128a 0x11ac224884b108a 0xc422d7c02108ce 0xc4643688990bbe))) (q (q (w 0x161a386c0211279 0x177c6b948f9836e 0xc443758948927f 0x29435749498892) (w 0x26143d98988930b 0xb241c98cc3010a 0x11ac22483110dd6 0x10ac4a485af08ce)) (q (w 0x161c31f8b228593 0x11243d983930bb2 0x29432249858042 0x2c3c05d852e8c8b) (w 0x228c3af873909ba 0x2c2297c7831136 0x1cbc26e80bf0352 0x1ecc3bc886f10e6)))) (q (q (q (w 0x2614453452f8a5e 0xe4c3eb852f10ee 0x330c03d89d50c8a 0xc4437589450d8e) (w 0x8458e452f8892 0x2524297842a8c8b 0x2a32297c2c90b5e 0x137435c89b90fae)) (q (w 0x14bc3fe87f50ff2 0x112418889450dd6 0x8416489491986 0xb8603d82e08593) (w 0x236444086a71171 0xc46010899f197a 0x196a297c13d18c1 0xc4601084490622))) (q (q (w 0x16be01084491559 0x16bc3c180c310fd 0x2b2a188c99f0622 0x221432dc3650186) (w 0x22e601087891156 0x30c56285430fa1 0xc443bc887310d2 0x267c22488b90432)) (q (w 0x14d4164844905c2 0x14d467987f88623 0x1ff43b687ef0186 0xb2422483110fd2) (w 0x360c3e343118042 0x349458e893d032e 0x21543f4884d192a 0x22e6010899f108e))))) (q (w 0x1ecc550839315b1 0x40459048d98042 0x4ec54c493d8432 0x15a45fe87390277) (w 0xcfc49e8197033a 0x229c010804b068a 0x252622488d91136 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(10,487301631484064890391735115939970007236679),(16,95),(17,1035947225669755014),(18,131956093272176),(23,557138306461838821665126088838),(31,13651113095330943262770),(32,1121529913046163639),(33,1032474637155697984122497769489),(37,11677712430),(48,6494010602255776055430),(54,85772108693537),(55,8966113035201688485947),(56,70372771102752),(58,65289816507438526236926088),(64,614087779472288341232139903070),(71,968376734692081697),(73,14362820694),(74,1121529913650462902),(75,337599989490851838629855240043234178351136),(80,614090803521052000414520320094),(88,316946806048740046140057321489),(89,1094495120471548039),(91,1013427026764472460),(96,702645114417979425),(103,9262120995),(108,106663836205190),(109,106664104640646),(110,102266998014131),(111,15234842758),(112,14905419600110310195234),(113,106663970422918),(114,106664238858374),(115,106664775729286),(122,1026919682631098536),(130,136903694680245),(131,75264524628598619060584605),(132,411078048925814595148352666896638757109794),(133,8929061902373466005673),(134,792729753094529159),(137,873799495061987466),(138,1040438178900009098),(139,837755302798901281),(140,1035923583082487942),(141,6826115059173484216454),(145,7302553858654636807934968194465862),(150,101716571013289),(154,9187573055373639614641),(156,136905573990569),(157,8597178146578054324369),(165,4722911475605470642232),(166,10994520702001000833034),(167,2332724719933924086383570313297926),(168,2150183023526277184971203076702218),(173,873801143792525446),(174,837765199746654346),(175,1053937981860438154),(176,1053944578930204810),(177,1053944579064422538),(183,25942769225122153660684405521167855167062856171549),(193,936852638154465425),(210,11806492698165737947153),(218,594274089825681520845703487628),(224,1396148323769171987),(228,282280554095039643588122443794),(229,2312442300355490579888528234397714),(230,8412557571359201657000),(234,102266796671155),(235,133053122248883),(236,599232499111769452597506064552),(238,174243349237442104375855337083061368258589),(242,11437526317883374034969),(251,1094498966950027442),(261,614091408168631960482851913922),(262,824257149912080554),(284,1080943082922958895),(285,11806492698715896414225),(286,1116999372497830022),(290,8486322008206566809616),(302,38689869442725882091987023),(303,4243165518152533098566),(306,247606446115881701997610811420),(310,103915124400186),(333,14794739153262386675778),(347,28413151371721600211050538),(352,9150593952648576835612),(353,12027736546106405347334),(354,1008927827197239452),(355,68917073748280761298510018),(356,337600488032583909648671646550713358008476),(358,133055604899954),(359,69521204589670402503540930),(360,1035945575462789254),(368,9150593985087793758286),(369,579423642954255266904088920143),(370,8929291605748087439565),(372,1080977169931173935),(373,3383424),(378,1117015867454570701),(387,12175256455500821782538),(388,3724368744495445259213762556098501381221564482),(391,1657386792259280913),(392,337600488032598764929143071114012147499164),(393,1094498417932353582),(397,981897982156300426),(398,118209916600488),(399,1053962173263995018),(400,133605830877365),(407,136351656902713),(410,2596428235151942711924782415609888),(413,133603750527158),(421,103916332564659),(423,1558296054712639567),(424,75264635309063060982407362),(425,13355929156955920785479),(428,1121520015294005401),(435,8043708236831950323793),(439,123708548259985),(444,8412670175645416308881),(447,1008919575892967457),(458,4169211884478937694233),(466,916177787583101432530488442964),(468,123155504037921),(469,75264598474123358187970760),(471,119861130461395),(472,133055269994707),(473,133055538430163),(474,133055538446547),(480,931043344366741608341088698420),(481,1116992769656299574),(488,117660227911766),(496,75264635345095707097440450),(497,14631510227),(503,122408203798455938494070850),(516,2434136767347830231678982132613144),(519,8412692696941886718105),(533,601705660287977325182844354742),(534,616567590146598210915469172888),(536,316949224232501754411876810784),(538,3039575),(540,190221686366290),(545,15705284811),(555,247616118703174372530829410332),(556,188030850416707),(557,108202661326189092844003375),(564,72846193360509896333213849),(566,9187505493131415535773),(571,9187573047126698688706),(572,1489760786321393323912169566293196710007622064818677833807),(573,12987052816778924777545),(574,284758853980834210783664201807),(575,576519582350270543),(576,981870490875019297),(588,123709017530457),(592,616568194683299501423727943825),(595,194620672491619),(596,194621209362531),(597,194621209395299),(599,114363102445643),(600,16242229475),(601,1089998668676251814),(611,12322848430735546228806),(612,702637417165496353),(619,75264635376620353927962834),(620,1080980472493310064),(623,123709488234649),(625,2454431560583041301546289728946210),(626,13208413748962376736809),(629,963849490866495535),(630,13282196222757367775272),(631,13282196226605859799080),(638,1080992019110232232),(639,1117020816129196200),(641,1932103070188789839),(647,1080977169931051089),(654,8486511180284925698087),(655,1121521666642010306),(656,1639371844329504812),(662,1085495067303846033),(663,13356212883732445225039),(664,1080994218401956012),(680,34155991763780352463994912),(681,8929075414271926919334),(694,500915750973232424705161973518060919259202),(701,1053965468308422689),(705,9003105606939157668018),(706,4722789852024097996817),(709,7139947987027648525593988439916576),(711,1675403390463148084),(712,112443752355270242096021554),(720,1117027414004367540),(724,911162559004888571988586995760),(725,109412029908202684592807978),(727,995365893574451279),(745,134155184078957),(747,128657289723928),(748,28992077918),(755,14351864145614343323654),(756,2089335797133173826439968242941962),(757,14315123789751604543522),(758,963869287847886934),(759,163425616307353245215308726278),(760,15089733908562725388294),(761,15089887040847405711394),(762,75264635376617605148623000),(763,9187577558973267247304),(764,616567287988934789903635005634),(765,3547451),(766,136904768684245),(767,3186959),(769,3318031),(770,3514641),(771,93698170950993854387904562),(772,1121530463204548777),(773,86321864425496),(774,133053457416306),(775,3514653),(778,2271889873848535090615370251567138),(779,14647165183078376472610),(780,14794739135668052885538),(781,14499591248083033849922),(782,3187043),(783,819750794995089425),(784,75264635291046463315312792),(785,100066095317046),(787,1089970077414260850),(788,136903694655641),(791,9187573047676253159636),(792,3547439),(793,1396182408629731366),(794,14315123807345938333762),(795,70730425516612727025139803),(796,163354646046384696539016463816118745096239),(797,1508769654561849426),(798,132505916776636),(799,3547447),(800,614054529363309102598229131288),(801,3350841),(802,66524144861216),(803,8892357580805304238225),(804,9150688575524651630772),(805,11621966739224950030378),(806,15790989420836988248096),(807,9003020034147788226716),(808,72846193301952104517566621),(809,9262121061),(811,1121528812863414441),(813,38689795628729639025369117),(815,3547457),(816,4722911470105294946329),(817,2028448957264014187361744988487686),(818,1121521666642018498),(819,14647165200672710262850),(820,1121529912375042229),(821,14942313105852063088706),(822,15052993570294320398402),(823,1630361895557636173),(824,15089945614031377539106),(825,126453099315302),(827,133050169081970),(828,75264598451605360051028162),(829,12212194965348715659298),(830,131950657454192),(833,3481935),(834,3514703),(835,3187027),(837,297137347494716228791800496162),(839,174244678749431240544524034151255879729184),(841,3514711),(843,11585037196439035723823),(844,39881383643385002080045024622034927663),(845,3416411),(846,2974043),(847,3514715),(848,34155991763780352463986720),(849,38689205310393583453732896),(850,85771169087516),(853,11843386218203491139632),(854,40380067307745012927016967075641491650),(855,128652122570858),(857,12323321316393806856271),(858,118210520572042),(860,28455207006),(861,35063091988392191936053318),(862,3449191),(863,111229477412226949211553840),(867,15705358563),(870,1441205211099496473),(871,3416427),(873,134702725243050),(879,1859759),(882,3023169),(883,2454451367624149564049094705676313),(884,13208332681419164295238),(885,8412728729038313152706),(886,287236849347309189185243791398),(887,287236849716500806075570077743),(889,128657491853515),(894,8892357587952666812610),(896,508960090381549647),(897,4722884448507866341431),(898,1013428677374484683),(899,100949254004974105169363023),(900,75264598415571615095644354),(901,11806492730052850417711),(902,3440768),(903,27918336094),(904,1121530461929537689),(905,576512433376944178),(906,9187505488733838868674),(907,96723215973969597569564704),(911,15101288656),(912,1121526614914212056),(922,981863889644036125),(930,83572145831960),(948,1026919683100868776),(949,1072111691360620170398830813226),(965,8892357587952599703746),(966,75264044999737504878420162),(968,102816552108086),(970,102263843504186),(973,1117025764669882573),(975,113258959781966),(977,1876156),(979,119856029548634),(981,123154564431968),(982,11806492700365767835677),(983,1878059874660343887),(985,4722848418613416312911),(987,599232499111769452597506089134),(989,8486331036855090684078),(991,2170475350252355925755882562535503),(993,136348703965304),(994,1441255797023572000),(995,1042418960044743255793500348454),(997,1099010266178748593),(1001,604188189753744410367380381852),(1002,1121523863249158325),(1003,123709555286161),(1004,75264635367607107359219900),(1005,238048025960486),(1006,8929061902373466046630),(1026,8265105217604838694970),(1111,8892357563211104788625),(1112,1639370194860736556),(1113,131953073455153),(1114,12322934001327489499206),(1115,19109680895795185690677187267669344262),(1116,2765623199126225012944093523320781687512219695),(1117,1026942225639678146),(1118,7626800096939074717809861051875424),(1119,8892294512816187121750),(1120,9150621011627119288416),(1121,136351992299640),(1122,136351858475181),(1123,9150666047626010296409),(1124,3449209),(1125,3088705),(1126,616567590515533094590562795707),(1127,13577312604388730871887),(1128,106664239014022),(1129,316947410622438421332469669935),(1130,12483747926),(1131,13872496542763753201752),(1132,2564878374898251522096924981870120462117888032),(1133,38690090808156164995727385),(1134,1094477526137757831),(1135,4722911482202540408888),(1136,5030631855189759344536765025976352),(1137,4722803383716452892704),(1138,981870487184031777),(1139,69521389057112788866498754),(1140,136905506881720),(1141,594245071879327059109264850984),(1142,3481959),(1143,38689869460746878073749542),(1144,14315123789751940145186),(1145,4464634545523806421080),(1146,1121528264047395029),(1147,576514084792041504),(1148,133605831098419),(1149,38690090848697360352673840),(1150,8412728729037172129949),(1151,11142297321521979711530),(1152,1441214006924009504),(1153,8855419025868775497821),(1154,28723642462),(1155,576512433108475954),(1156,1116978477548412987),(1157,1080949679992578107),(1158,113813011087441),(1159,1020099166546597750554042433568),(1160,106664641511558),(1161,134706416500947),(1162,16375980203),(1163,8855419053355559501905),(1164,1121523864993988761),(1165,136905506832562),(1166,123709018415257),(1167,1121530463808848073),(1168,117657006293078),(1169,3514721),(1170,2892097),(1171,8855473083357954695207),(1172,9187577554574884929689),(1173,132506252411081),(1174,3449143),(1175,231450956193830),(1176,72543149938068035941924952),(1177,123157785616442),(1178,123159933100122),(1179,102265118572602),(1180,75264044999738604926918859),(1181,1026944424595808450),(1182,38690090803634972712624160),(1183,1117005966950277167),(1184,1026944423991722137),(1185,70374918938706),(1186,1026944424931295426),(1187,136905506914492),(1188,102033386240648553006793799440298625912058197610687821269216714784),(1189,3481903),(1190,8855121755855695503393),(1191,38689574254271261716135983),(1192,170436717895718),(1193,8412728724089973891266),(1194,616567589962094740831800311960),(1195,136353267327054),(1196,9150688561780017922200),(1197,38689795628729638756933664),(1198,14765744323),(1199,3383607),(1200,4464634531777025081376),(1201,129757473112221),(1202,15839207605),(1203,123709555286215),(1204,1876188),(1205,136354072633434),(1206,3449175),(1207,3383639),(1208,11806492700365566509081),(1209,100064820248630),(1210,72845898185577620919910594),(1211,1117010367546572857),(1212,1026942225773822146),(1213,9150593984536427307062),(1214,1117015865104793657),(1215,1013409981984784438),(1216,111829881547431942942285874),(1217,16309330098),(1219,1878064824006098994),(1220,12550455386),(1221,38689869460740830558609487),(1222,132505916629165),(1223,136905506963634),(1224,1121523315305160857),(1225,8302030243598126940214),(1226,2842967),(1227,9187564039927108223160),(1228,136353804197974),(1229,136905507012824),(1230,136355549806721),(1231,16644833409),(1232,14905419600110645796898),(1233,8486484121853924925523),(1234,8929260079443331440723),(1236,1035930179346415677),(1237,1089973374874959933),(1238,13208413754460270542886),(1239,4722789847626051567654),(1240,8634085096041432768608),(1242,8892393620597372199057),(1243,16711983288),(1244,3481969),(1245,436900844861259805),(1246,1414189110893436975),(1247,3449203),(1248,8486484158686758821927),(1249,100616992014382),(1250,109411956121223638827786285),(1252,1080947483117223969),(1253,109411734719758510718410799),(1254,2170465435547780508135207559380998),(1255,9150404814659709632569),(1256,3416435),(1257,1117021357562339383),(1258,136349642858551),(1259,11437499272096421175334),(1260,9150639005139001606187),(1261,1121521666641903761),(1263,13208332681418425950255),(1264,3800470670434315460646),(1265,133605831155925),(1266,1117027414004408500),(1267,11806492734450561318944),(1268,113643749955255696299327544),(1270,9187505488733100589209),(1272,136352528539703),(1273,13651108582383788974135),(1274,8412701701392228221122),(1276,75264340161154582289383618),(1277,3481963),(1278,15839494325),(1279,66495642990274712118427680),(1280,1445718706331541559),(1281,109411771653779054783848495),(1282,1089984369185931311),(1283,11806425144171730042905),(1284,1094503917571219669),(1285,1116992772810154000),(1286,35063092006408789468790858),(1287,16242155731),(1288,102816753819818),(1289,8265118744350733107257),(1290,1117025764334076084),(1291,108208048306936699987705926),(1292,1099010266179010764),(1293,136905573990505),(1294,131951059410991),(1295,8929206035155875692742),(1296,68917073748282960992985282),(1297,8892357587952868188354),(1298,9039931536143424225474),(1300,8412728726839155589314),(1301,8929066404873380405418),(1302,9187505493132019597506),(1303,136351858401432),(1304,487304290122605574901487157182466651111458),(1305,8412728729038447247554),(1306,833265998702715032),(1307,132506252443793),(1308,3837386676579871416367),(1309,136904768684149),(1310,136903694032953),(1311,1540294300586934359),(1312,1914089222441615402),(1313,123709756686538),(1314,121510666354899),(1315,1099006964556718218),(1316,38884462676264129820563821101253615663),(1317,133606502260949),(1318,62871522074278510919254150),(1320,2028404386284037923462673126735878),(1322,15101239507),(1324,8892357587952331268290),(1325,1008926173768138785),(1327,133605830910133),(1328,1080981022584717456),(1329,1117016417008984216),(1331,100617260679225),(1332,792356585258722914493660520480),(1334,1085497268138287153),(1335,15101296841),(1337,15839494205),(1338,15839469781),(1339,38689795678261536197312544),(1340,990912329109119178),(1342,13577312604388260962351),(1344,136905507045596),(1345,14765433011),(1346,1053959423410921610),(1347,7674764354758795935880),(1349,136904567079064),(1350,111230030769542853118722102),(1351,133606502310101),(1353,133605831188693),(1355,1121530462063894697),(1357,1094498968359362743),(1358,2028466291749516060052333485178886),(1359,123709823754385),(1360,4722803383716721393696),(1361,15101239504),(1362,133605831123122),(1363,103367400792108542938767439),(1364,16376365229),(1365,9003074082841747325122),(1367,8412728726838417309849),(1368,287236849347507371761057022026),(1369,1099011914909311159),(1370,75264672265580160560324774),(1371,34156139337732942140399648),(1372,1099010266179010769),(1373,12987052816778052313120),(1375,282280555164959807612756787240),(1377,126458401571015),(1378,34155733486838174024327200),(1380,134156593365165),(1382,576512433309761578),(1385,123314123386407213708361757),(1386,8634058081589755764803),(1388,69521167673662057521627225),(1389,1121523865061089449),(1390,73450877644759642559602882),(1391,123616354679154344234074141),(1393,1121520017039089872),(1394,8486331036855090659496),(1395,1121529912979325133),(1396,123709823770769),(1397,13208413754460270772294),(1398,36574175471422334782791712),(1399,1062978719843696715),(1400,1121530463808970968),(1401,1121523865061335251),(1402,1094495670428688586),(1403,9187577558973266985127),(1404,1117025764334338265),(1405,1121529913046163637),(1406,8633923006042299809964),(1408,100949475365906288218857546),(1409,134706416238771),(1410,245136005982115760396447137802),(1411,123709488259280),(1412,8966198612391372693708),(1413,100614642303000),(1416,15235211402),(1417,75264598415557869253886109),(1418,1558304301117038671),(1419,9003105606939157643476),(1420,112443752355270242096283730),(1421,123708816728209),(1423,123159664664662),(1426,74961665921321318558793817),(1427,16617195862012035674647215093927985158),(1428,123159731847264),(1429,9003069579242119995586),(1431,136904298832025),(1432,8302012232500166361208),(1433,1950117466550525999),(1434,75264487744095128357609640),(1435,8929264583050610270409),(1436,130306826453197),(1437,1666466560019808338),(1438,8633913996085943459883),(1439,13318846477486608433158),(1440,1080994218401956011),(1441,123160000249952),(1442,616566683747399422821327765698),(1443,1094498968359354550),(1444,136904768422005),(1445,38689795660247137419395104),(1446,136904298954965),(1448,1117025764334338260),(1449,66498742345067553988214924),(1452,1855553418979311648),(1453,1026944424595751106),(1454,133605831139541),(1455,96218677297201),(1457,118761684885575),(1458,1540279456911450119),(1459,931043344366741608341088960596),(1461,1002761658545695085601533558850),(1462,8892357587952868163778),(1463,8929215044004330766538),(1464,1026942224498704541),(1465,1094498968963571890),(1467,134156190711981),(1468,8966135553749580988598),(1469,33853944681719847509622818),(1470,128108205834441),(1471,8929215044004330725581),(1472,1121529911972421813),(1473,136904768684089),(1474,1089990971021205705),(1475,1008885487811289135),(1476,1666466566462398514),(1477,136349979033720),(1478,4722614207239980056601),(1479,599233709292125307270466224332),(1480,108207236141237370949656623),(1481,119861196963930),(1482,134156593627341),(1483,136348435415068),(1484,9187505493130475708561),(1485,129207381745837),(1486,136903963140277),(1487,8929070911221921120426),(1488,1090000867967975594),(1489,8929215044004330766411),(1490,247605539200129040543652315146),(1491,9187546023329575608521),(1492,4722888963654916227154),(1493,599231896087867832412541731028),(1495,119861331804371),(1496,981868288160776225),(1497,12282052694),(1498,1121523865061040297),(1500,117659959230603),(1501,5030631862442797780429116401188920),(1502,123154295685178),(1503,132505916514461),(1504,120960037912749),(1505,8412728726288862822557),(1506,1099011912761753775),(1507,1693423836756484184),(1508,9150666047630171045977),(1510,927843787483856943),(1511,8265123232005697019962),(1512,12322906976431257542726),(1513,8043744288724418265240),(1514,1013422628717961364),(1515,819734302320672815),(1516,981897978128842799),(1517,684626313499500568),(1518,4722803383716654194720),(1519,1974499),(1520,136905507045564),(1521,8486321992267675230262),(1522,2028466291749516073564784185065478),(1523,1099010266178748588),(1524,102816485359786),(1526,14832812243),(1527,8412728724089973784721),(1528,8707890138418337300668),(1529,59822521210098784730603259450071048264),(1530,12987016787981905813536),(1531,13577348635934797389872),(1532,599231896087867831312895844546),(1533,9187564045973885362352),(1534,74962293209714411527602344),(1535,136905036882101),(1536,1896078671618916402),(1537,53332488683545),(1538,490066093753129244513101901416082075967560),(1539,72846193360509896266252482),(1540,134156593750204),(1541,1639371844329496620),(1542,134155184021661),(1543,13355929156955920621615),(1544,9003074067446503940253),(1545,436900844592824345),(1546,9150548933144977547322),(1547,9150548930945954291766),(1548,9150269683578593550423),(1549,873799495061684358),(1550,1117015863091470423),(1551,8966135553199758074039),(1552,1117015867252736089),(1554,7896134288640320413774),(1555,1103483076057931942),(1556,70428415467721786926940354),(1557,8634085116382599127127),(1558,8929233021562488823895),(1559,73753330487613782400401580),(1560,132506252288153),(1561,1121514518809747640),(1562,111229292818685422549467184),(1563,8966099522201299533958),(1564,977395481838755980),(1565,8855364996965891448886),(1566,8412728725739174199490),(1568,10268786742),(1569,1008925627905581208),(1570,8634067138824709456076),(1571,5050921702712394336472547949453512),(1572,13208386729564038815782),(1573,11142099159290017587238),(1574,7600761199081552486428),(1575,13208337187767973437478),(1576,981899631557959818),(1577,15100256337),(1578,114358941212808),(1579,8265069165717538734161),(1580,9150675058121249792105),(1581,9150639029324163661929),(1582,1116991675178483832),(1583,103371422700298190545748056),(1584,13355924648408021327914),(1585,810742502202146832),(1586,13651113095330339184727),(1587,1117025764669620397),(1588,56826413437437686773571754),(1589,124806650757288),(1590,8929151952371149840465),(1591,15705333935),(1592,1094478076094898346),(1593,96766755176529),(1594,846824135369716860208856891479),(1595,102816283967549),(1596,12618117945200271351833),(1597,121510397903059),(1598,136903225057464),(1599,1396179110363332663),(1605,118207701663768),(1606,12282052632),(1607,810742502202212376),(1608,8707655931444491026493),(1609,927840490828922958),(1610,8486430115490425069607),(1611,927820697337643055),(1612,287236849716500806075570118703),(1613,648594221636902959),(1614,136905507012792),(1615,8486484121854260568154),(1616,8265123242997524987979),(1617,837748700830187567),(1618,136903694917816),(1619,4464548966684787605536),(1620,73148276912643758413807648),(1622,8265123215511814979677),(1623,1008905284121591904),(1624,5756032745219017154593),(1625,4464548966684519170080),(1626,1121529913650028701),(1627,9150620988537844391975),(1628,11806492730052850343968),(1629,134705208270977),(1630,4464621024276342235168),(1631,16711983320),(1632,8634112112688173015079),(1633,16644964481),(1634,9187406391946964574286),(1636,7505061047482074353876184387477554),(1637,117658281517142),(1638,6863017558368784269427),(1639,14497276099),(1640,508958438966288416),(1641,1396172513092231215),(1642,85771571437601),(1643,1914089222441812010),(1644,106664910217354),(1645,576512433376944170),(1646,123709555335313),(1647,68917073725759463754014865),(1648,8412728726287990104209),(1649,8412728714190879137937),(1650,1094498968896454834),(1651,117659488927822),(1652,117659489140822),(1653,1121529912375025817),(1654,108202698242195238399959087),(1655,13872496536165609562167),(1656,18777373921608059924081185396179214370),(1659,13208332681419566997542),(1660,1099011915513651410),(1661,123324084731801904668377138),(1662,7895994656711577985110),(1663,871574471645126482078554832928),(1664,9187564041576979857602),(1665,8412728728487013326993),(1666,891425031574052344718489354278),(1668,126456924520550),(1669,1117005969499996217),(1670,810742502202245148),(1671,1121530463137374361),(1672,133605428469948),(1673,132506252411025),(1674,1950115267258802223),(1677,1121529913650503862),(1679,1396179110363324454),(1680,1080962878159519856),(1681,136905507012665),(1682,927827291655487521),(1683,503637843795665278203456558679590902759458),(1684,38689869460746878073782314),(1685,8892258482369631731728),(1686,539769061058762446553242501160),(1687,128653397639274),(1688,9003105606937009922230),(1689,1121529914052772009),(1690,8412566580757546819752),(1691,11437526317883374059567),(1692,1026919682966642856),(1693,108203104088588605979025455),(1694,73450656238788712510881960),(1696,1035907085978165295),(1697,886401642303803698614343491631),(1698,9150639005135377129515),(1699,8855491099955487432747),(1700,8855364976073895190575),(1701,75264635291042613279785112),(1702,75263897376229374704394392),(1703,1080947480969617441),(1704,8855473044873370263623),(1705,9150512885652569923662),(1706,9150422813660022513722),(1707,136903694672053),(1709,8486186877131357364311),(1710,8855139800492855271457),(1711,75264598415575460902961320),(1712,9003105606939157668054),(1713,1010193227901060130431339872281),(1715,9187573055373639614631),(1716,38690090848697360352739384),(1717,8855401009271242760281),(1718,8634085150470546735193),(1719,7896044216647773003834),(1720,106664977424522),(1721,1117005966950203439),(1722,14429536280),(1723,13087727702),(1724,6752210968394861387809),(1725,8486123844329968328803),(1726,1117015867252990041),(1727,15906685155),(1728,1053939631262097546),(1729,1085497266528452713),(1730,109412029908191688335450154),(1731,1094500618700857558),(1732,134156727894211),(1733,123155839500384),(1734,123154295685148),(1735,846779546699489450),(1736,9150598488137800417432),(1737,614090803336724210853124178064),(1738,73148720008353628869181578),(1739,106664910233738),(1740,1040438178900009117),(1742,120409006587962),(1743,8892357587952868016281),(1744,846820508149126330986011484239),(1745,8486466127797655748697),(1746,136354140184696),(1747,9150593984536695742522),(1748,9150566911255912357917),(1749,8892357587952532521154),(1750,36574175471422334178689049),(1751,4868347803238745226942922807959584),(1752,684623018656211001),(1753,837753100084658209),(1754,131950724382748),(1755,70730278001255868624650444),(1756,7600743172038122463310),(1757,85771570913305),(1758,131953945788528),(1759,102813599318044),(1760,12550455324),(1761,102813330579489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0a4c2c07b13a9 0x25242d789a78186 0x11e64cf844908f2 0x15a45fe813b0e5d) (w 0x30c49e8197033a 0x1de443b886f10d2 0x14e402588b908f2 0x11d419f8345058a)) (q (w 0xb244cf86c716ba 0x236209dc0210622 0x1db43f787f70186 0x12c45c813b0fda) (w 0x1124162899f0a72 0x2d7423a8345067e 0x8416483110d8e 0xe4c56c8d688277))) (q (q (w 0x21f44be888105c6 0xb8e010899f110a 0x8641b286e70bad 0x2364453889b1146) (w 0x11e6010899f05c6 0x98420183ff1a59 0x197c46482810b62 0x1ac435481a3034e)) (q (w 0x137410c8bf50aa2 0x21dc437887310d2 0x11e64cf84790ef2 0x11242d789a705c5) (w 0xb1423c8a5b133e 0x1b1c5ae84750646 0xb24188813b05c2 0x196c3fc42e38892)))) (q (q (q (w 0xb84171876d0fde 0xb244cf84490276 0x1f1c32c413b8042 0x1fa464a89010593) (w 0x1afa170c84d09ba 0x67c64a87c70dc6 0x214442686eb09ba 0x330c42588550fd2)) (q (w 0x1374164828485c7 0x22640cf89cf0202 0x3cc07680f11112 0x119c235894509b2) (w 0x35cc26e87c68593 0x196411c8d410202 0x1f5c4ea88b3050a 0x10440258cc300f6))) (q (q (w 0xb8c66182c90042 0x14ec299853f0096 0x1c8a164c0210276 0x1ec3eb832f0162) (w 0x251437584dd033e 0x1ff43f987f50ff2 0x12c1718cc30592 0x4ec29d85330a7e)) (q (w 0x1ec04740b18042 0x2142058c42b0162 0xb2642a8d0b05c2 0x11ec13083ff11d5) (w 0x19643548281091e 0x66c0cc892f0042 0x220410c8101127a 0x11244558785113a))))) (q (q (q (q (w 0xb864cf82c90646 0x230432c81010f8d 0x864562890110fa 0x22144c28ac485c7) (w 0xb2422482e105c6 0x137435042e1933e 0x1ff43f787f50ff2 0x12c29982c905c2)) (q (w 0x1124473853f08ea 0xb144cf813b0a76 0x211a09dc0210162 0x30c44042c99a4a) (w 0x1ec3ab42e18f0a 0x1d02171c77b0176 0xb8c06180c900f6 0x26c058813b05c7))) (q (q (w 0x8447040b18856 0xc4617586a68277 0x4d223cc41308ed 0x359c0ca41358262) (w 0xaac3b48135025a 0x193c23a82690496 0x1b1c5e28b5d15f6 0x164c21585390a86)) (q (w 0x1f4a096c0b108f2 0x164c29a8bdf11ce 0x4d6058842b058a 0x3272125c3cd12a9) (w 0x6d626a8c6b036a 0x11ee42385e50d31 0x1794060850f0d45 0xfac23d8b87143a)))) (q (q (q (w 0x164c26a81b50b72 0x1f4c01085470096 0x9540968449026a 0x164c327826904ce) (w 0x92c23a8347067e 0x4b605884790856 0x239c4c78d350c9d 0x2c42c9842b0d8e)) (q (w 0x31ac6af4135858a 0xf243278269036b 0x4e4118813509ae 0x4b420d8cbf11d2) (w 0x2c42c9842b08f2 0x104c1a88944825b 0x4b404a84bd0b26 0xf8c2c041358162))) (q (q (w 0x9a46358139049a 0xb14473864f04ce 0x25421581350a76 0x4b60588593025a) (w 0x17d403f809f1221 0x16e427986c7131e 0x164c13587a30e2a 0x144c5088c6a80ff)) (q (w 0x2a5c03f80950a4e 0x2dc42c984731626 0x11bc466826b0f46 0x2c4096847308e2) (w 0x28ba03fc0870856 0x31c204fc8dd00f2 0x8448340b18076 0x25cc4f885df025b)))))) (q (q (q (q (q (w 0x6dc003800b1536 0x210414b82950b0e 0xa54400857d0b26 0x1be037807f052e) (w 0x124a03fc02107b1 0x8424741358042 0xd1e010843a8497 0x12421a8c021086d)) (q (w 0x8424643d98042 0xf7601083dc8857 0xf6a1efc02107bd 0x8421e43db8042) (w 0x10ee010890e886f 0x2a821aac02106a9 0x84330443d8042 0x123601088de88f3))) (q (q (w 0x1c3a247c0210bb1 0x8448244918042 0x135e01086b88927 0x2b32289c0211561) (w 0x8426345518042 0xc260108308898f 0x238a025c0210095 0x8430345af8042)) (q (w 0x176601088ee8baf 0x304a303c0211751 0x8447946598042 0x198601087128cb7) (w 0x32ca15bc021056d 0x8465346998042 0x1a8e010894e8d43 0x26ba354c0211a51)))) (q (q (q (w 0x845ee46b98042 0x1b8e0108cda8d7f 0x32f2373c0211375 0x84668470f8042) (w 0x1c0e01087028e27 0x35a2347c0210d1d 0x846d047d38042 0x23360108bba9173)) (q (w 0x11620a5c0210295 0x8419a44598042 0x2060108080866b 0x31d22c2c0210b09) (w 0x8405048d98042 0x25e01080968143 0x10c246ec02112b5 0x8447d44318042))) (q (q (w 0x77601081dc91bf 0x1e2a010c02113fd 0x225441e86650dfa 0x1e2e14b8d888dfb) (w 0x2a042c98529055e 0x85c51c48e192d2 0x239e34983dc91c7 0x2382477cbdf0af9)) (q (w 0x2382479c49b0846 0x23ca470c593123e 0x15a2479c6fd169a 0xae41ef48fb946a) (w 0x28cc211892a920b 0x11745ef8b16920f 0x2512487c59308ce 0x104c65f85b909ee))))) (q (q (q (q (w 0x243e2c9878b121e 0x3112479c6fd11e6 0x125c154856115e6 0x14cc29b8cbf180e) (w 0xaac5d5456192ba 0x155c0b9868a923f 0x1014336492f8ab2 0x309c2de493d8802)) (q (w 0x155a3eec7dd0452 0x1a9c37083d90662 0x594313494986d6 0xd7c22683d8929f) (w 0x256e090819292ab 0x1a2a4c2c1471161 0x256c084468b8252 0x269e04c867692b7))) (q (q (w 0x26ce3c389af80ee 0x26ee06480c30ec6 0xfd424989230855 0x1dc33b49c78bba) (w 0x27ae237849c93bb 0x2e824f7c46f0935 0x1f5c39e49f78682 0x25143c38425017e)) (q (w 0x220c41e889508de 0xbac32a49ff9376 0x340a517c27f144f 0x26ec441883d112a) (w 0x2fc4d949ff93fe 0x1b8a4d9c9ff0e7a 0x19dc00e8195027a 0x2ec3c3809b102a)))) (q (q (q (w 0x9ec0cb89b30ec6 0x11bc51b427b84ee 0x9ec3ef819f1152 0x31439e89bb1106) (w 0x26cc3b180bb0f0e 0x155c12a85d284f7 0x89432a86e104fe 0x28b42f188ad05d6)) (q (w 0x22a41ae8bef079e 0x11bc51b849d0936 0x220c58d883d112a 0x1e1c062873d1376) (w 0x9ec4d987630176 0x1d8c05d87870132 0xd94429427b9366 0x26ee2928ba08ba7))) (q (q (w 0x824ffc1470aa1 0x9ec1128a358bbe 0x107420f88ad0ec6 0x82527c3cd07d6) (w 0xf341f580c9044a 0x294e52788830bca 0x1bec33682dd16cd 0x6640cd821f0be6)) (q (w 0x1c401086ff0656 0x179417585af087a 0x224c52987631366 0xedc1f587bd1076) (w 0xf3c1e685cf04aa 0xf72010ca4f1106 0x8744d0866b05aa 0x1954349832b0502))))))) (q (q (q (q (q (q (w 0x124c2d7843d00e2 0x21943b180c905d6 0x8445687150842 0x95452788830bca) (w 0x224c41e88950b9e 0xaa41f587bd1076 0x861e683cf076e 0x110a16ac30d1375)) (q (w 0x2d7a186c35b0a7a 0xe744a143b781ee 0x110e028804a8843 0x14124d9c39d086d) (w 0x10d41ef469d8d3a 0x24c5ce85ec886b 0x293e25287be9377 0xce418d4a53906a))) (q (q (w 0xce634d84368637 0x220252bc5e5195d 0x287a52dc5e50bc6 0x254c24b845d08ee) (w 0x296c6678cc3197e 0x296c4a98497058e 0x333c29b8cc3197e 0x333c49d8a5a88ef)) (q (w 0x11de23b8537055a 0x21fc44186390fdd 0x179443c882510fa 0x3b40788a568c73) (w 0x17944134a5d81e6 0x17341348a5694cb 0x14dc52d4a6b97fe 0x330a23bc4770826)))) (q (q (q (w 0x22b223bc4770a6e 0x178c26c4a718bbe 0x29fe27c8a6a94f7 0x22a2544c5e510f9) (w 0xe744394a918bc6 0x2a4254ac5e310c6 0x179443f4a978c5e 0x2a862f288829533)) (q (w 0x51c5448507094a 0x1fba556c9331532 0x178c6904ab18bca 0x14dc24f8a5a957b) (w 0x2b160e188129583 0x29ec15682a11275 0x296c560837b06ee 0x8c42e1437b8a6e))) (q (q (w 0x330c2118a5a8463 0x2b1e2ef88a69583 0x2b02565c5df18b9 0x1f0a566c37b0a6e) (w 0x8a452b4acf8bbe 0x29ea568c639045a 0xd6a1bbca5b06ee 0x10741bb85411586)) (q (w 0x11dc29b8cc314b6 0x19921bbcacd06f6 0x296c20e8a7b0556 0xdec29b83571986) (w 0xd5e1bb8293159a 0x21ca1bbc5e30f09 0x178c3b0437b8bc6 0x2b0e2f1886288ef))))) (q (q (q (q (w 0x2922566c53d0d8d 0xd5c38a84730bca 0x24d45328a5d133e 0x17944234ad78892) (w 0x179443c4ad986ae 0xa341d08b3e95c3 0x48c029801101a2 0x25b435e819300fe)) (q (w 0x2ab436b86d10c62 0x15244cf85a3028e 0x129411f8ae114b6 0x2a2415c8a991542) (w 0x164c6b0412395b2 0xfac49a847d1542 0x2ab658f8ad9133e 0x2bce2c985c5171d))) (q (q (w 0x7ac52b822d01b9 0x295a06ec99f131e 0x3745684aff845a 0x267c2d185bb0422) (w 0x2f7c29985350a92 0x24cc52d85390096 0x291e0558a4695a3 0x291c5088aff173d)) (q (w 0x2bcc2958b8f0b92 0xd5c4cf8a5b0a66 0x18fc2eb8ab08b93 0x6dc1c9807f0d2a) (w 0x17244c7857d1566 0x2bcc2dd8ad10422 0x267c1f583570a56 0xae429c8bdf0a66)))) (q (q (q (w 0x296c29a8a89163e 0x182453545c995b2 0x5f456845d7933e 0x48c2c98be10c13) (w 0x15a40cb80a91266 0x105c58f8aad0b92 0xa8c15282d305e2 0x2a245ef899f07d6)) (q (w 0x12c2998a990a6a 0x2b42091ca5b0a72 0x25e42e58aa90ab6 0x17265328a5d14b6) (w 0x2ab438a8ad71729 0x299452e899f0b92 0x2a6429a8a8917be 0x296c29c804b0a66))) (q (q (w 0x1eec55845c99266 0x32643778569036e 0x16dc1578aa10a52 0x16242ce85930b66) (w 0x29744cf89330b92 0x2a6429a8a8914ca 0x296c29c804b0a66 0xad433145c98246)) (q (w 0x64c269814900aa 0x1b441cc86310d7a 0xbfc2828a0d0dae 0x2a449a4149894a) (w 0x7142f288250292 0x2a645708ad901aa 0x4040cb83230a66 0x14e402585351512)))))) (q (q (q (q (q (w 0xd4c269414994b6 0x15d437888ed13f6 0x1eec55881010292 0x129429c804b15b2) (w 0x14cc54c85351512 0x9342e8414994b6 0x141417f893512f2 0x6dc2ba86f113f6)) (q (w 0x14a425285690292 0x16cc2db82af1542 0x267c2c4859d0b26 0x2a2456c8a6514ba) (w 0x296c2998a990a6a 0x175a0a4c5c90246 0x175e52d85630abe 0x296c4cf8a7f0ad1))) (q (q (w 0x2ab41e68db68cc7 0x198c2948715055e 0x48c2e481490bae 0x299452e899f06ae) (w 0x2a6429a8a8917be 0xada091ca5b0a66 0x24cc49a814705fe 0xabc12a844908c6)) (q (w 0xbc42e685cb0cc6 0x29744cf85690b66 0x14cc54c8ad914ca 0x29d452d85390096) (w 0x17320a4c1230a2e 0x296c2b185d70c12 0x4040e186ec8ac7 0x17243db8ab08b93)))) (q (q (q (w 0x65c0258933028e 0x17265448aa1094a 0x175e02885e50e61 0x2b6452e8a5b115e) (w 0x2c7c20b89f48c13 0x116c17c89350726 0x1af42858c610ae6 0x18ac31686cf13a2)) (q (w 0x1eec55881010326 0x2b645328a5d0c12 0x16240cb85390096 0x2a8425285b70b3e) (w 0x145c0a485630b26 0x14d4544899f0246 0x182652d85331532 0x28ac52b81b30bad))) (q (q (w 0x16dc2e4804b15b2 0x16244cf859f0b26 0x52409185170ac6 0x14d429c85331532) (w 0x1726304813d14b6 0x22bc2ebc5d715b1 0x167c2db85c90f76 0x48c28b81490ac6)) (q (w 0x267c29a85390096 0x2a62091ca5d14b6 0x9542998247028e 0x48a0a4c93314b6) (w 0x191c53a8a5b0aba 0x296c5328a5d0246 0x14e402541238bae 0x48e52d81230ac7))))) (q (q (q (q (w 0x48c41a8a2d158d 0x206c51689568b93 0x29c2304c12306ae 0x20c4516462b8dfa) (w 0x18b609185df1142 0x198e003800b159d 0xe3c1ab841d127d 0x1b5e09185390096)) (q (w 0x2964003800b1935 0x14e4025838f0c12 0x25a436b81230706 0x48a36bc123092a) (w 0x1cfa376c6d71546 0x11745c746ef8c8a 0x2be422483508de3 0xe7434685170d36))) (q (q (w 0x25ac17f8aa708fa 0x28a431689990de2 0xd5c4ab812307d6 0x2b2a23ecac70cc6) (w 0x18b607980ed01e2 0x11f237ec46b0f35 0x18b437e85330a6a 0x11f6091862b0dda)) (q (w 0x12c269819118c1 0x1a4429c88ed13f6 0x342455382b9094a 0x1c40f85351046) (w 0xfac3048a2d0b92 0x48c23e84130c56 0xd444ca8aa68323 0x112417f839d1112)))) (q (q (q (w 0x2174446886d0a6a 0x1bc40c8884b12d2 0x18ac37683eb06ae 0x646091847d0826) (w 0x1b5c155829f0cc9 0x14cc091847d0322 0x11f62ef88a08323 0x23cc1ab8a371ae5)) (q (w 0x12c09181910ad6 0x1a32304c5390bbe 0xf741ab89570f5e 0x266429a847d0572) (w 0x1bac299896b0b92 0x1824224845d08d6 0x23cc4ab86630c5a 0xfac1ab81910ad6))) (q (q (w 0x31bc31741918246 0x644661841d0826 0x11f621985010246 0x1a322e4c5e31139) (w 0xe741f583db0672 0x2b0c17f847d1522 0x6440918cc30826 0x11f65f7849c8673)) (q (w 0xa7c15585e30472 0x330c20e8a7b08d6 0x12c09181911582 0x104c48f43398672) (w 0x330c20e8a7b08d6 0xdec09181911582 0x1b1a19cc1910672 0x11ac573460989aa)))))))) (q (q (q (q (q (q (q (w 0x2b04661841d14f6 0xce619c81230322 0x18ae1ab85e310a1 0x12a346c53f0095) (w 0x228c29f847d0472 0x11ac14f82ab0bc6 0x2b04661841d14f6 0x64431583390246)) (q (w 0x1c1c252863a8247 0x126c52d4191873a 0x1f5c5ad42398246 0x18ee2a184428673) (w 0x228c348c0510d19 0x1722376cbd10daf 0x18ee56182b90c76 0x266c5488a9507bd))) (q (q (w 0x296c11c845d0246 0x10e2378ccc31586 0x11741bd8449152a 0x128c54b8a5b0472) (w 0x136c27985c9099a 0x1a6c4b686bd0de2 0x18ec376867f0d02 0xdec23389451986)) (q (w 0xce439d823908ba 0x48c52d88911072 0x1a44363463b8bc6 0x330c4cd862f09e6) (w 0x1cec233845d128a 0x48c44888390672 0x19fe52d82390bc6 0x9f455e825516ed)))) (q (q (q (w 0x197c10882291166 0x228c36185bd0a7e 0x1aec3df84cd0b12 0x2fc22e837b0892) (w 0xddc09183390e76 0x330c27d84db08de 0x20e452d8239128a 0x1b5a13ec5e31122)) (q (w 0xce439d827d094a 0x296c2e48a910246 0x9f62f188911072 0x9f402588e30ff1) (w 0x136c52788a30a7e 0x11741bd84490bc6 0x17245488a5b0472 0xce4348873a84fb))) (q (q (w 0x296c2f188911072 0x129428943778246 0xddc45184fb85fe 0x172413e85b90b12) (w 0xdec2248cc30246 0xd7448e84771586 0x224441c89450c76 0x19fc5488a950bc6)) (q (w 0x9f652d823908ba 0x14ec45182ff04bd 0x112433f8a9104fa 0x8e4561845d06f6) (w 0xb212fca5b0bc6 0xbdc25981370032 0x1724279899b0b82 0x247412f82b10572))))) (q (q (q (q (w 0x48c19c863b06ba 0x296c11c89451986 0x2b0c2f188911072 0x1bc5c286648033) (w 0x8e44a2845d0032 0x296c2f188391122 0x23ea00cc3571986 0x844619402d8b8a)) (q (w 0x129408089e08473 0x2ac454c8a89042e 0x24ac12fc5e50eae 0x1ec16782b1010e) (w 0x12c091835707d2 0x6429a85330a72 0x217419c84ea84fb 0xe4c091827d163e))) (q (q (w 0x6429c804b073a 0xbde667881e84fb 0x9f61ce812304fa 0xdde5788c290b71) (w 0xb21bdc92b16b5 0x265c52c8c070b6a 0x16742cf8123197e 0x333c29a82ce805b)) (q (w 0x14cc59b825e88ef 0x15ac29c804b08ee 0xddc01683e90562 0x21c667807b06ae) (w 0x164c477402d8246 0x12a12fc8f31542 0x48c19c8539127e 0x198c316899f0032)))) (q (q (q (w 0xe4c13e825f06ae 0x14cc622427d8032 0x11742238497066e 0x48c1ab899f12d6) (w 0x158622e856088ef 0x158429c8bd90095 0x48c1ab8cbf0672 0x641c9827d08ee)) (q (w 0xa4c52188228b93 0x172613e83930b92 0x1744550864b0291 0xaa4294814711c2) (w 0x14d46228a991512 0xbe409183570a66 0x14e40258933088e 0x29c6cb463b8152))) (q (q (w 0x84431c865714ae 0x16e42e0804b0b3e 0x152429a85330a72 0x25e427b899b0b46) (w 0x48c5328a5d0c76 0x25942e146399266 0x12a2e1c1231976 0x18e449a45d78bae)) (q (w 0xe4c13e84770b92 0x172449a80a90032 0x18e400c427d84fa 0x16e223bc0a9133e) (w 0x12a2e4c99f0246 0x14e45448ab11932 0x2a429a86571266 0x17242c4859f14ae)))))) (q (q (q (q (q (w 0x267c091899b1542 0x148c54c852b0a2e 0x5222e4c0190ab6 0x12c2b986f50bf6) (w 0x295c1348539094a 0x174455085891532 0x2a245ca853313fa 0x13c44fc89790756)) (q (w 0x29744cf84f709f2 0x14e42eb414994ca 0xc742e043ab8a5a 0x266c1ab8533171e) (w 0xa9407485c30246 0x29944cf83ab13f2 0x48c4cd8a0f14ba 0x266c507431d933e))) (q (q (w 0x9c21d5c99f0246 0xc741d585d1013a 0x11dc2e481490b86 0x2a44cf801904fa) (w 0xc762ce83b28293 0x267c0a48a810b96 0x1bc5ef862e8757 0xd5c1d583c90766)) (q (w 0xeae0a4899f0032 0x267c09180dd11d1 0x1b5434f843681bb 0x37455084a50a0a) (w 0x2a2436383c9173a 0x13e427882af14ae 0x299452e801909ee 0x37654c82ff133e)))) (q (q (q (w 0xbfc2528a3b1419 0x267c091899b1542 0x11dc29a8a8888ef 0x14a42918a9901ba) (w 0x641d585170a56 0x3760a4893504fa 0x1aea1d5c5350031 0x295c15c817d1b06)) (q (w 0x172c4fe8b1f0b12 0x129413e802d0ba2 0xeac54485331532 0x5244cf80dd04be) (w 0x16240c8452d8032 0x170e01685cb163e 0x2a2449a852d06ba 0x97c1d585331532))) (q (q (w 0x640a4899f01ba 0x2a242e189348a5b 0x97c1d585331532 0x640a4899f01ba) (w 0xd745da85688b87 0x48c29684f90b86 0x293a296c019133e 0x144c58f85891436)) (q (w 0x12942968449005a 0x48c2998a9905fe 0xeac544893504fa 0x5244cf80dd04be) (w 0xddc58f402d8032 0x1b4435e84cd0572 0x283428284db0b12 0x2a6417f84a508ee))))) (q (q (q (q (w 0x2a2401685170a46 0x24d406e825f0756 0xd5c4cf8a650292 0xb613e80190246) (w 0xbfc252869d06a1 0x1c41a88231a12 0x125c224894508ba 0x145c26084f70aca)) (q (w 0x157424b40dd8a46 0x23cc29a80dd0e42 0x48c00c827d005a 0x526299883481bb) (w 0xbdc2b088230322 0x16242618c071062 0x23cc24b835d0b72 0x13ec41a41918bfa))) (q (q (w 0x14cc1bd88311046 0x117422488f304fa 0xb40c884c30b12 0x48c2dc81230032) (w 0x5220c8c0190a6a 0xbdc15c86bb094a 0x16242da89971062 0xbda12fc4f109b6)) (q (w 0x2514411883114a6 0x14cc2e5844908ba 0x12fc27b84f104be 0x23cc06e819109b6) (w 0xb413e80190246 0x198c316837a81bb 0x64091802d01ba 0xb6005800c8033)))) (q (q (q (w 0x18aa06ec7210ad1 0x206c4258ad906f6 0x661ab81230032 0x10e2091c2eb16b1) (w 0xe741ef4191873a 0x20243d6877a84bf 0x289c140427d8032 0xd5e062858486a3)) (q (w 0x1bc5ef8a930c5d 0x324c2958a810cf2 0x206c4cd866909ee 0x200a1d5c6571096) (w 0x11de12a8269137a 0x13c61ce80871085 0x173411484771925 0x13c430385890b7a))) (q (q (w 0x25e223bc48f0bf6 0x13c62dc85cb09ee 0x1d442b483571a55 0x2b94108822f0b6a) (w 0x167c2ba8c93036e 0x11dc42284f10b12 0x1f34252870d137e 0x206c2998539109e)) (q (w 0x214c32b884d1096 0x9541a843ab8756 0x1dd405d8ac908ef 0x8441178c110ea2) (w 0x206c2dc85bd09ee 0x195c6ab8c930a56 0x66c07d86b889e3 0x303c285832916f6))))))) (q (q (q (q (q (q (w 0x13ee24886cf028e 0x13ee27d85390f99 0x213c2528575037a 0x152438689bf0a66) (w 0x2b92289c1650f3a 0x15d406e81b70b6a 0x1cac4df81b10c8e 0x213c25283570e1a)) (q (w 0x14ac2e8884b0a66 0x200c13485390f9a 0x16742c988530a26 0x324c42684f10b12) (w 0x37640d86571aae 0x324c2958bf10755 0x212c40d86571aae 0x37410885c109ee))) (q (q (w 0xeae29b80190a6a 0xeac13484fb1005 0x874299884f094a 0x21343ce854901ba) (w 0x13c42c9885302ca 0x195c6ab8c930032 0x1c3206ec5350a6e 0x6dc2ba83ab937e)) (q (w 0x213c252853915ca 0x3743a8822f0a66 0x214c2c48657109a 0x6429a84f10b26) (w 0x25442e040dd8a6e 0x1f3464a84cf09b6 0x1af4496884d0a72 0x1fa429a80190e1a)))) (q (q (q (w 0x752278c53701ba 0x18a46628ac904d2 0x23a42c985f50afe 0x13c227dc53701ba) (w 0x1b1c27d8853094a 0x14d429b884d0a02 0x13c4299884e89e3 0xbac37044f18a6e)) (q (w 0x67c5a544fb8ab2 0x251401480748a27 0x14b60d485568053 0x135c09189b90b51) (w 0x159634983de8ac3 0x2f022d4c63f091d 0x67c09145c384d2 0x175e4c384908b93))) (q (q (w 0x17d603b80a51241 0x17f604980bb0ea6 0x17f43bb809b0125 0x18ae52084d68bfb) (w 0x18b661888fd1b3d 0x1f5231ccbef00d1 0x9a45f0463b83e2 0x1aac142464b8a2e)) (q (w 0x17b426d82110c96 0x17f409c85b90b7a 0x2f9c51680ef0c97 0x207c4a3859308d6) (w 0x135a331c86310ba 0x150c0af467993f6 0x74407782530076 0x19fe1e88afb095a))))) (q (q (q (q (w 0x2bec33f84d50c75 0x1c4c3e744d587a2 0x18ee2fe82550a86 0x48a33fc59317cd) (w 0x13d42fe819f1a46 0x12c29f867e8d03 0x6407485490d02 0x27b4310467f8c76)) (q (w 0x164c42e881f11d2 0x192c4f682348d03 0x2f8433183450d02 0x67c29d8593128e) (w 0x207c1e887cf0032 0x19fc31d854910ba 0x1f3a26ac54309aa 0x1fac2fe85430e1e))) (q (q (w 0x1d4a26ac4d510ce 0x27b4474463b971a 0x198e2fe81228c97 0x18ea33fcd6307b1) (w 0x640cf85fd0bea 0x1f3c3f5810107a2 0x17f412a87128beb 0x12741ae8c348c77)) (q (w 0x251463e86648d03 0x67c387868110ce 0x6426b89b90c76 0x21743f585fd103e) (w 0x15042c5463b8f9e 0xbac353809b0152 0xf442f0885f0bfa 0x162e31d88590bea)))) (q (q (q (w 0x25122fac37507b1 0x17221b7cd0306de 0x1f3c2fe863b8bc6 0x7fa2c5c58b0422) (w 0x123a2d4c1b70b52 0x1fac10886918fb6 0xd9409a469d8032 0xfac21388590d57)) (q (w 0x1a9c47486bb8bfa 0x1d4c2a2884305d6 0x1a743488977042e 0x642c587eb10ca) (w 0x1b4600c82ea8d3b 0x1aee2c586bb19cd 0x217a36ac5450b15 0x22c44dd85d91322))) (q (q (w 0x19c42e886dd04d2 0x233c2ac851702e2 0x4d420482df05ae 0x115436a884306ca) (w 0x216c1e8844908a6 0x8642fe881d0f42 0x1a9c35d86e10426 0x85c3a9869d0da2)) (q (w 0x33fc00c89770fd6 0x1a9c2c585fd10b2 0x128234ec7770da2 0x18a42de859d0052) (w 0x210c26d830e8053 0x1cb4250c5450b82 0x217440f869d0052 0x1aec37082110b16)))))) (q (q (q (q (q (w 0x85c3a986d10d4e 0x332c00c89770fd6 0x18a63f582170ea6 0xbfc6308571086d) (w 0x6431486908d3b 0x109c01446298fd6 0x1642014c85d103e 0x2644432885f094a)) (q (w 0x99c35d85ed11d2 0x19c43a986fb04d2 0x85c10c821303fa 0xa04141821112ee) (w 0x1e8442d83d104aa 0x195431487eb0bfa 0x6438689bf0d4e 0x217c2c4803e8d23))) (q (q (w 0x1404074899117ce 0x1b5e67e88648dab 0x1124091854f07b1 0x145c36a85d103fa) (w 0x4f40a985070bda 0x15243f585fd173e 0x135c4fd86290b16 0x1aec1e8870d137e)) (q (w 0x2f9a36ac8650032 0x1b52376c0ef0b3e 0x1404376858b0dae 0x23d463d46d58a92) (w 0x251c2c986c70afa 0x152435d86d509aa 0x1a8226ac5010032 0x17cc3358ad306d6)))) (q (q (q (w 0xffc201826101c2 0x10c414081a70346 0x216c43389770c8a 0x1fac2fe881d0f42) (w 0x19fc60146d58032 0xdc420281348cff 0x9842f9867f15a6 0x196414081a70346)) (q (w 0x1b5426a8753042e 0x17f440e87a110b6 0x1a9c32a80190fd6 0x77c09644d58d22) (w 0xa040d381a304ca 0x332c3a982170cb2 0x1e8442d84d50eee 0xf4411f87eb0bfa))) (q (q (w 0x128226ac6550032 0x25dc10b87530d76 0x17f40d482850422 0x1a9c32a858b0fd6) (w 0xa2250c0190dc2 0x25dc10b87531996 0xdba014c7eb0422 0x18e233fc85d103e)) (q (w 0x22c00b8bb9150a 0x162c42e881f032a 0x19fc0cb862901ee 0x128439680290246) (w 0x17f434884d510b2 0x6417585010032 0x5c29f8860802f 0x1b4c2e640178b16))))) (q (q (q (q (w 0x5c674402984ce 0x12860938614832b 0x124a26ac1fd1a09 0x86c246458b8d0a) (w 0x173c3e285bc8c2b 0x2b7c56946298b3a 0x2aec1408ccb0eee 0x18a443389771842)) (q (w 0x1e8442d819b0332 0x191c3e785fd103a 0xe3c42c885d103e 0xfac224801710c6) (w 0x191431488668c73 0x1a9c32a87eb0c72 0x217440f864705d6 0x16bc1f588f70892))) (q (q (w 0x5c431838f10b2 0x13ac0ca835d0bfa 0x34ec35e870c89d7 0x22fa314c86510c2) (w 0x14409e872d0052 0x210c0cb855f0326 0x14d442f81010a6e 0x15a428b83528053)) (q (w 0x14dc42183d10052 0x40443085d9094a 0x217c31484db10ca 0x18c43f587cf0a6a) (w 0x14cc26b89fb091e 0x13ac0ca801710c6 0x5c43185371086 0xa600c81950f9e)))) (q (q (q (w 0x25da1a9c2ff0c55 0x5c43182111a66 0x16a457e44eb8052 0x11dc00c83d10fd6) (w 0x297c08085ed09d6 0x14d42998bdf10be 0x1fac2fe81950f9e 0xf44014801710c6)) (q (w 0x31ec2c341958032 0x13ae323856888ef 0x16b40cb872d09b6 0x195437f82850476) (w 0x11dc0db81ff12be 0x14d45ef885f0202 0x16643e7886712ee 0x14e45f085d10b12))) (q (q (w 0x654134852b1592 0x21743f585fd103e 0xf44014801710c6 0x7dc57e40178032) (w 0x744077853317be 0xe7417f84368053 0x1fb43f487f7032b 0xfb41f9866c83a3)) (q (w 0x176c4f487f483ef 0x162c38343d18ffa 0x157e12d86e288ef 0x1c22d4c1a900e1) (w 0x18ae12d86298032 0x239c2494639817e 0x1fa348c2b90cff 0x150c05046bb953a))))))))) (q (q (q (q (q (q (q (q (w 0x1af41f58a168da7 0xae4252870d0d22 0x19e633c850a8dab 0x154236bc219102d) (w 0x67c0c945518386 0xa3c28288328de3 0x1b9453e46f58516 0x22940a386b88dcb)) (q (w 0x1b9465c46fd902a 0x107c212820a8dcb 0x1c8626e8a38883f 0x14fc2a18d7b0d5d) (w 0xfdc06485ae8e5b 0x112434047af86ca 0x262412686e10842 0x1ebc413819f05d6))) (q (q (w 0x19dc5d98c8d1222 0x93600c89c303a6 0x19cc35780190da9 0x93441c85350a66) (w 0x19dc5d989110412 0xeac2bc424d83a6 0x644c481b7073a 0x14f433986af094a)) (q (w 0x19dc126881b0a82 0x9365d9891103a6 0x1e9c1ce84350af1 0x1cb433982b90152) (w 0x1e7c5d981b70a86 0x9340e986770a8a 0x21344c08842849b 0xeae4228853109e)))) (q (q (q (w 0x1c6221ac9b110f9 0xae412f468187ee 0x1940bc815e84bf 0x25142e18b448dab) (w 0x12cc27a84f3000a 0x11ac2e144b3800e 0xcde19b89f68b87 0x21c2126c0830499)) (q (w 0x1e0a396c875007e 0x294126403f807e 0x1ebe00c8492849b 0x1cb23dbcd6b1101) (w 0x21122bbc577073a 0x113c47b472d9172 0x1efe1e583b28f77 0x32923e2c1570311))) (q (q (w 0x315c44047cd883a 0x65c091450f8a1e 0x1f56210883c8f9f 0x1f9c3f4895308d9) (w 0x165c2c186688faf 0x109c2e041cf839e 0x14d441c4583845e 0x8e1f280228b2f)) (q (w 0x2a6a334c03b0311 0x1fae06d80df052a 0x2a40418087186d 0x33620e9c1d3014a) (w 0x2176129803b1036 0x67c433c0bb0245 0x6433e87451b7e 0x84411780830096))))) (q (q (q (q (w 0x217429b854115ca 0x217607482530076 0x28aa444c5c91151 0x28a460348bf81de) (w 0xfd446b48e188ba 0x2d0445f853091c7 0x239e1fa824a8a63 0x1ce2107c24d041d)) (q (w 0x67c0ce88a309d6 0x2ac60d44eb906a 0x23be03b80e28157 0x23ce087822d041d) (w 0x1c7c1e78bf91755 0x102c59843cf8936 0x247e2c9857c91f7 0x2c22014c5390051))) (q (q (w 0x118c3cd492b8552 0x24d65858c8c9267 0x17d249fc5e31971 0x178435545f58bc2) (w 0x254625e8d868d57 0x2caa040c5dd0101 0xd1417249578556 0x25262f0894885cb)) (q (w 0xb3a369c5390da5 0x333c61442cf999e 0x25963d18bf092bf 0x311a19ac5e10669) (w 0x12dc250496b854a 0x1b962f286e48943 0x237a20fc427083d 0xa3445b48df8bb6)))) (q (q (q (w 0x1f5e3f987d6916f 0x10c204bc5e1012d 0x292443444318bca 0x26160b5898492ef) (w 0x13aa289c5e30a25 0x6449844eb832e 0x177e2ef87c69263 0x33720eec0c303b9)) (q (w 0xd6c2a0801f0046 0x6414147c78702 0x8e00f8022930f 0x255a040c5a30101) (w 0x176c3e94957853e 0x25ae156896a8fa7 0x23724c8c2291669 0x168c04b45e18bc2))) (q (q (w 0x237624a8bf8812f 0xc72275c88d09d5 0x17940ee431d8b26 0x265627a86c683bb) (w 0x173c134826718d5 0xb0e26582c29333 0x23824cfc4b7099d 0xf1c4ba43a7874e)) (q (w 0x25744b48b6d0706 0x3dc10743838e3e 0x25d604c8d7091c3 0x175c4e885771349) (w 0x26966d988088aef 0x26c63a58225102d 0x1da24ddc71515b5 0x263c4a38a81030a)))))) (q (q (q (q (q (w 0x221446088bc8ed3 0x1f8a45ec99d1102 0x86445546d78dae 0x178445549c38ff2) (w 0x251c0c28a8093c3 0x21546a98dac830b 0x27a642688510ea2 0x12822cdc59b1819)) (q (w 0xae403f49f789c6 0xbdc16383e8941b 0x88414242c787aa 0x19ac33680e10ce2) (w 0x354442843e98812 0x92c4a6842a941f 0x1dec05f8730929b 0xd944094a1199aa))) (q (q (w 0xc9c1458308942f 0x22cc038430986aa 0x5be16d816e864f 0x11bc4f78a6f1449) (w 0x30f45148cde9437 0x305c1e84a259636 0xbb42b384fc944f 0x1fdc4f388a689fb)) (q (w 0x279e12682528acf 0xd7427dc01909f5 0x14d427984d9093e 0x126c2358467032e) (w 0x13f424f4a2b89b6 0x219227ec0e91456 0x2e844524a2b943e 0x124251dc2f905fe)))) (q (q (q (w 0x290e34d8a418032 0x5d40c08a3b068e 0x20f428f88529477 0x5f40c08be101e2) (w 0x117443a84491476 0x5f40c08be10936 0x17041088a2e9477 0x6412d84fd032e)) (q (w 0xe740e185d6945f 0x11bc51787790eda 0x16e42c4849b08ba 0x48a2ebc01909fa) (w 0x1dcc3a083391b76 0x126c23780f1032e 0x170410885830032 0x1082517c4fd0bae))) (q (q (w 0x219c3aa4a478892 0x17041088a2f148e 0x65c00c85d70b06 0x126c22e8a3b09fa) (w 0x5d46c788068b07 0x17040be849b08ba 0x644a145d789fa 0x175c517c39d10cf)) (q (w 0x126a2ebc49b0892 0x201a524c019148e 0x160c2eb8a49117e 0x6045f081751476) (w 0x160e24d845d02fa 0x170410880190cc5 0x13f627e81970b06 0xbdc50f89671289))))) (q (q (q (q (w 0x3c45f084fd07aa 0x1174233817d0302 0x129457544fd8936 0x1dcc4a245838572) (w 0x22522ebc46f0efe 0x13cc4a2466392a2 0x4e62c9813892a3 0x213a4b3c25b0ee9)) (q (w 0x51c3714a3b828e 0x294e10b8754949f 0x1cf252bc1390369 0x270a52dc8a9061e) (w 0x297600c8281127e 0x279a296c3690a59 0x297e13485d102f6 0x1922532c19f0aad))) (q (q (w 0x192655480ef14be 0x1e9c4908cc90ced 0x26fc05280830d5e 0x19242a0845d0e1a) (w 0x9a412981b70032 0xf941864a5f82f6 0xecc0788a5f058e 0xf96324845d08ce)) (q (w 0x208c3eac7d5103d 0xf9424a8953058e 0x112400c80f10766 0xb1e324845d08ce) (w 0x16dc0038119041d 0xf9607880e9145a 0x28542a2824d10b9 0xd3413480ef058e)))) (q (q (q (w 0x2946ca424d8a7a 0x11742e1852702b2 0x13f43e242c78c92 0x3c40058039145a) (w 0x279a3e2c2690b86 0x3bc50a854702a6 0x217612682c704d2 0x836129820d0a8d)) (q (w 0x21c442b858310dd 0x5ec106458390ee 0xb1c134885d0302 0x28a459b420d849a) (w 0x2174210884290bb 0x2114429881b128a 0x117422485c301e2 0x291e00c8a4693cf))) (q (q (w 0x108400c847f10c1 0xb1c10689e70892 0x10863248019049a 0x229423fc5030f5d) (w 0x8344f384490842 0x64324824d058e 0x2f6451683388843 0x3c4077817b142a)) (q (w 0x12ca281c2690b86 0x170448882070596 0x285451684f30f8a 0xb1c13485c301de) (w 0x19240788945041a 0x155c639872e840f 0x145c0c081870a5a 0x26e42818253040e))))))) (q (q (q (q (q (q (w 0x21cc3e8819f09ae 0x150c22e82690842 0x1924126820d13ce 0x262c40f41818032) (w 0x6044118835107a 0x8344f3845d0892 0x64324824d058e 0x61e1ea8d768303)) (q (w 0x6040c3885d1289 0x11742e180f1041a 0x29645fd41818c92 0x1f520c3c467128a) (w 0x13f40c38823199e 0x2b2429a853907ca 0x11740c08c670a56 0x6407886490892))) (q (q (w 0x27a0c0c2690b86 0x2c40bd87eb17c2 0x27e134818118e2 0x96c1c988f90cc1) (w 0x2c6249869f0872 0x221200ac0150999 0x22120c0c85513c2 0x30c3b2873f06de)) (q (w 0x226442080bb017e 0x2214065873e830f 0x31342278366840f 0x1d02106c43d0b5e) (w 0x312c2f5424d844a 0xb1e109821511e2 0xb2e192832d0a09 0x4860948121099d)))) (q (q (q (w 0x4e465f81f10369 0x34421b3c94711d2 0x34c42de43e588e2 0x1d0406187568843) (w 0x32405d877a8873 0x10413844b38872 0x1061908185128e 0x140e40884a5101d)) (q (w 0x16ba296cbe30fed 0x51c47f45c387ea 0xd9e0c283668c93 0x192c4748a2d0c41) (w 0x19ec18347c58b26 0xc1e25c832902e6 0x1b5233dc2250fa5 0x319442d46d59b02))) (q (q (w 0x12ec25a886b1126 0x15de2bb84908fa3 0x1d5a3eac8b30245 0x7410747eb9b5a) (w 0x216e34983da803b 0x324242ec1a90c71 0x21ae1428281032e 0x9c219ac19f0669)) (q (w 0x15a2459c5cf1552 0x24d21a2c33f068a 0x158434c48f98192 0x20c3524561833e) (w 0x240449286aa8d33 0xd2c2e38580924b 0xd74571850e8b8f 0x262e0d487388a1f))))) (q (q (q (q (w 0x2146ba80c70019 0x164c1a5857e818f 0x356c43e434b928e 0x1d5c46d888493c3) (w 0x12461748db8fde 0x2c6c5f78a1b016e 0x2c5205bc46f093a 0x1dc30644998932)) (q (w 0x297e29e885293cf 0x29ae6188a331b3d 0x22a2483c9071a01 0x17243ef4a718a6e) (w 0x29ee11280c90032 0x27da188c0190621 0x7a40b683c505ba 0xd44091848d0296))) (q (q (w 0xc4412581350656 0x32400c883b0f7a 0x29ee53d8407044a 0xf1416e835f13ed) (w 0x52c2d781e902da 0xd446548123091a 0x120c00c883b0f7a 0x1d8c20382250192)) (q (w 0x29ee53d876293ef 0x9643c380a31029 0x19544a483e904c6 0x8742008c2d080a) (w 0x1724389843d05d6 0x224c41d87bd033e 0x32424180190fbe 0x13e44a74a7f8ec6)))) (q (q (q (w 0x8742e081050be6 0x224c3de82110442 0x9840518786820b 0x4141a881231342) (w 0x10141af893d0cd6 0x10f447b83eb0802 0x20ec3de853710a6 0x32400c87df1126)) (q (w 0x29fc45488ad0ec6 0x414142494f94f6 0x1ef449e866b1342 0x643ef88931076) (w 0x10041f588ad0192 0xcb42844105880a 0x22940a38105064a 0x27ec32a89710a66))) (q (q (w 0x10f426b82eb11ee 0x29fc454894f102a 0x1d8c06480190fbe 0x3dc3ee410594f6) (w 0xa1437e87fb0422 0x123c32f80c90cb2 0x91a192c7df0032 0x2efc313427384e6)) (q (w 0x9cc1a889ab1aae 0x8fc00c87fb0cae 0x1f7410b8cd28fbb 0x22b41928535113e) (w 0x51c11f85fb0c7e 0x3243ef848f114a 0x95431e43258032 0x17ec139801906a2)))))) (q (q (q (q (q (w 0x22940a38019091e 0x19444d542738fbe 0x105c139828304aa 0x20f444a840d0e2a) (w 0x8fc00c848f0cbe 0x3dc55a85ce881b 0x1bf43fd82550422 0x32432c8283050a)) (q (w 0x1f7c00c848f0cbe 0x14dc5c74283847e 0xa0c13987df0042 0x3244568325081a) (w 0x8405488148043 0x29ec3b181050892 0x20c05542738a66 0x178452f40ab907a))) (q (q (w 0xa0c12c85f3127a 0x8743fd80ab102a 0x19644a482110442 0x67c2e4871305d6) (w 0x20ec3de82731152 0x32400c87df1126 0x112453d88ad0ec6 0x6341a940ab820a)) (q (w 0x77c29b81ff10a6 0xd440cc819b04ca 0x2294247863f0cb2 0x9ac2e885170a46) (w 0x112444987bd047e 0x1724454844f0f0e 0x6406487df042e 0x24f41b085ae820b)))) (q (q (q (w 0x95c4d085f30cd6 0x19641a881990336 0x29c2139c2170192 0x1f7c10b82838b92) (w 0x205413988530032 0x1ef4225844d020a 0x3243ef88931076 0x77c0ff41058032)) (q (w 0x19b444f85f30202 0xd7c0cc819b0a6a 0xd442008405125a 0x10f438688f70cb2) (w 0x22a4449883b0f7a 0x3243ef82170b92 0x13c2139c0190ec6 0x32a421e88ad07d6))) (q (q (w 0x85c2e488a90906 0x9cc00c80c90fbe 0x2ac3b18875020a 0x1e1c04189a6820b) (w 0x32400c843d089e 0x2384378427390ea 0xfa412c8169102a 0x8744a586551292)) (q (w 0x1c4c26b82eb0422 0x20ec3de819f0b92 0x32400c87df1126 0x101c45684050802) (w 0xc9406e88a8864b 0xfac6168407115a 0x1d8c241834d04e6 0x37608287fb0156))))) (q (q (q (q (w 0x14ac2b485b51591 0x11241f587d884e7 0x191c47b85af0b3a 0x65c12a827306ba) (w 0x8b414286cd0c4e 0x20f444a82110452 0x6417586550192 0x112458a88a484e7)) (q (w 0x189c29585d10a66 0x214c00c84930d3e 0xfa6055887501ba 0x2194277818d189d) (w 0x145c4dd86c506a6 0x227c2b4863d0c36 0x191c224844b06c2 0x167421e85af0a6a))) (q (q (w 0x14cc2dd83eb114a 0x224c41d84f90cae 0x1c3435e883d112a 0x64249892312aa) (w 0x66c0cb88ad0a92 0x280c132418d8fbe 0x302421e88a5089e 0x355c2cf8b7b07d6)) (q (w 0x9540c683e903b6 0x135c4fd88930f7a 0x15244fb88ad04e6 0x324249892312aa) (w 0x1fec06e88530032 0x1d8c0558875020a 0x6363ef819b0332 0x10f42d7844b16d5)))) (q (q (q (w 0x8744d085f3127a 0x6640cd818d0502 0x1954449883b0f7a 0x124c491895505d6) (w 0x21d43b180c90fbe 0x6406e88530156 0x20544708192831b 0x64e3ef825902d2)) (q (w 0x16bc22583610cd9 0x248c4aa893d087a 0x64c03841db8926 0x135c4a587df0332) (w 0x63414241938032 0x19543de85f3043a 0x20ec44981db05d6 0x21d400c82730326))) (q (q (w 0x214c2a489f7115a 0x2ac08287fb01ba 0x48a055c7630192 0xc920c6c19b0442) (w 0x22a42f08273985a 0x374429818d0156 0x643ef81050ff6 0x2ae3b180c90906)) (q (w 0x19642d782730ff5 0x324241801906ea 0x2ac39e819d0ec6 0xccc02f40dd8fbe) (w 0x23dc2d78091127a 0x8202fc4930c0a 0x112443a82650a66 0x19ac21e844b08a6)))))))) (q (q (q (q (q (q (w 0x17c1b68373127a 0x22b40c985f301c2 0x844112821d0ff6 0x1ef42c2865900e2) (w 0x32400c88931076 0x1d8c3ef873d033a 0x8606e88a90156 0x88406485850e79)) (q (w 0x1f7c3b180ab0042 0x14f450240218032 0x14cc444405f8fbe 0x24613d80190fbe) (w 0x26ac38985331151 0x20c5cc8677014a 0x85c11287fb115a 0x20f444a805f0122))) (q (q (w 0x84441827b0fbe 0x2e644d5405f8ec6 0x20540a38247140a 0x123c2fd883d112a) (w 0x229411288ad0032 0x8444187df00be 0x20c30640918ec6 0x1d8c10b87fb0122)) (q (w 0x2ae2248b148123 0x172439e88a9146e 0x9ec1a680910476 0x124c34f848f0cbe) (w 0x6402f87df114a 0xa0a02fc0211106 0x3763ef801904f6 0x22b441e88950a3d)))) (q (q (q (w 0x214c06ec0dd044a 0x84441887500be 0x3743b1405f8ec6 0x26aa06ec0211106) (w 0x22a451b80a908be 0x8ec2e483510e7a 0x9ec02f80dd0122 0x123c32f80211106)) (q (w 0x26aa010c7df0032 0x26bc010405f93ce 0x279c4de88148123 0x14cc452848f0bf6) (w 0x1c4c45480210032 0x17a06ec7df04f6 0x8606e80210122 0x14e4454405f8a7e))) (q (q (w 0x227c48288528123 0x72c2a1854500d6 0xd4408f81df02da 0x85c09182030402) (w 0x1a4c01088930f7a 0x64247863f0926 0x2143b187fb10ca 0xc11f89dd0106)) (q (w 0x80a06ec27b0c1a 0xff41ee41058436 0x20f444a80b68327 0x27c45f41cb8a92) (w 0x3744d5422182a6 0x48c0d4873d0396 0x37612a85e300be 0x287a0e5c0c30f75))))) (q (q (q (q (w 0x151447a88530d66 0x22b421980210a86 0x1d8c616840710ca 0x1e1c02f88a5135e) (w 0x135c3418483089e 0x642d788f707d6 0xb3202fc54904f6 0x17c43a8865010a)) (q (w 0xf545d18b0084e7 0x227c47a885304e6 0x1a0c01085430a8a 0x11242d783eb09ae) (w 0x152400c827b11ee 0x219202fc05f10ea 0x101c3b183f500f6 0x9ec00c85af115a))) (q (q (w 0x14e4010405f80be 0x22a202fc05f1152 0x8429c85450ba6 0x150c010405f80be) (w 0x17c24f888284e7 0xb362378a6e8507 0x227c43a87071455 0x1514010432584e6)) (q (w 0x22b433d87628667 0x20f444a8a2d155e 0x9cc44f805f1106 0x31f44b2436d87d6) (w 0x155c10882550a2e 0x9ec41e812300e2 0x6417586e106ba 0x2fbc20e88f480e3)))) (q (q (q (w 0x225403881a90e7a 0x9cc02f8883107a 0x3741a840718a92 0xdbc3b1822501bb) (w 0x1c44568c5914b6 0x9ec41e88950a92 0x17c44182eb0dc2 0x9cc19988530032)) (q (w 0x28d2038c0210122 0x3721b9c22507fa 0x6402f888304f6 0x296c1b7876281bb) (w 0x20f444a84dd044a 0x9cc44f805f1106 0x9ee2a4833310a6 0xd5443a82f90bf1))) (q (q (w 0x104c43282b90e0e 0xccc429883d112a 0x14fc4528273113e 0x9ce02f88830042) (w 0x251422e82e70649 0x229413984970b82 0x9ec45687cd0a7e 0x20f444a80dd0422)) (q (w 0x1c402f88830042 0x124c34282eb0dc2 0x24419988530032 0x1c414140dd8042) (w 0xaa4235847c80e3 0x20f444a8c6d06da 0x374199805f1106 0x86010809100e2)))))) (q (q (q (w 0x199c0df839b0af1 0x2dec36c86db0bce 0x5c4093854d0a42 0x1ae416c80370026) (w 0x274426b88ed1892 0x129433c83290922 0x15140cf804a80bf 0x1b8455585170aaa)) (q (w 0xfac32d82eb0b12 0x1d8426e85db0822 0x1d3c3ad87510a6e 0x15043ae84130eca) (w 0x2f6c18940718ea2 0x1ab4037853f153e 0x1d6c3a78a290822 0x82a048c071069a))) (q (q (w 0x1044048874f0eb6 0x24629d84130816 0x1d6c028847d0e31 0x1d1c20589450e9e) (w 0x1d6c3a780710a86 0x2c6c45940dd8822 0xc3c55983210e32 0x196c370832f0b12)) (q (w 0xfac4a282eb0296 0x1d6c3a78a290822 0x176c04886c700e2 0x104c3b2876109ba) (w 0x1272038c0dd0eba 0x1d3c208894511ba 0x38c0710eb6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(10,59485062437019639940397353020015870024),(11,14362787926),(12,129),(14,1121499123901980807),(16,1982578),(17,15436816583),(18,131956093272176),(20,133606837543093),(22,107212048482320),(23,557138306461838821665126088838),(31,916146356987535491015058538524),(32,9187573047676387123356),(33,1032474637155697984122497769489),(37,1425454),(47,1427404240707645428194422476832271544059478050),(48,6494010602255776055430),(54,85772108693537),(55,1094496220117393614),(56,8855450584608184401944),(58,65289816507438526236926088),(63,1540279456911474758),(64,1035928528602734689),(71,968376734692081697),(73,14362820694),(74,1121529913650462902),(75,594280738843722252984926347296),(79,123707608981677),(80,74962256289190918019350625),(85,1558366974286454863),(88,73450582046421375026421789),(89,1094495120471548039),(91,594281949430158701951259484305),(96,702645114417979425),(99,968353093983674401),(103,9262120995),(108,106663836205190),(109,106664104640646),(111,15234842758),(112,14905419600110310195234),(113,106663970422918),(114,106664238858374),(115,106664775729286),(122,1026919682631098536),(130,1396182408629633049),(131,75264524628598619060584605),(132,411078048925814595148352666896638757109794),(133,8929061902373466005673),(134,792729753094529159),(137,873799495061987466),(138,1040438178900009098),(139,837755302798901281),(140,1035923583082487942),(141,6826115059173484216454),(144,1612345298024603689),(145,70372502667296),(150,70372502724658),(154,12987084341976047943712),(156,136905506881705),(157,614090802635468669987398058016),(164,16174833770),(165,576527279736946744),(166,10994520702001000833034),(167,2332724719933924086383570313297926),(168,2150183023526277184971203076702218),(173,873801143792525446),(174,837765199746654346),(175,1053937981860438154),(176,1053944578930204810),(177,1053944579064422538),(183,3166841946426044148030950735741819418986151965),(192,74962256262181963698995232),(193,936852638154465425),(194,136905506914477),(195,136347495178269),(198,576486593578401817),(200,1558308699163549783),(201,1540297598853234713),(202,12765664871794137030735),(210,11806492698165737947153),(218,9187573048773214306472),(224,1396148323769171987),(228,282280554095039643588122443794),(229,576514084724932637),(230,8412557571359201657000),(231,9187573047676252905653),(232,856725237389638863760793460790),(233,16308986039),(234,102266796671155),(235,133053122248883),(236,599232499111769452597506064552),(237,8275540061166663158907882950623257),(238,279804675603064522010156875805),(242,11437526317883374034969),(251,123314123386405015691821122),(259,1117015862554853409),(261,614091408168631960482851913922),(262,539804122564168692977491443744),(263,1121499123901980838),(272,1089994817432576173),(280,9187577554574280925337),(284,1121514518809747513),(285,11806492698715896414225),(286,1116999372497830022),(290,8486322008206566809616),(293,12987084341976316444704),(294,702645112874147868),(302,38689869442725882091987023),(303,12618090917005437362255),(306,247606446115881701997610811420),(310,103915124400186),(318,96722330548270654896406560),(333,14794739153262386675778),(347,3394610777814605455402),(352,9150593952648576835612),(353,98531328466168114862940166),(354,1008927827197239452),(355,7870322672225898957079418149060642),(356,1008919576698273825),(357,1630361895557537869),(358,15101141149),(359,8486475169637500305608),(360,1035945575462789254),(362,1090000316333138090),(368,1080987066341130273),(369,123159731994657),(370,1090001416650145997),(372,1080977169931173935),(373,3383424),(378,1117015867454570701),(379,14497112150),(387,2211005499581924213504224828604426),(388,55497419007054343473973257905663180870),(390,121509995208902),(391,1657386792259280913),(392,353),(397,995415378242396298),(398,136905641115859),(399,1053962173263995018),(400,133605830877365),(403,8855220860889174868000),(407,136351656902713),(410,34155991763778153507840032),(411,1090000316467355818),(412,1026944424595701905),(413,133603750527158),(418,1085495068377850032),(419,190221686366282),(421,9187573047676387147958),(423,1558296054712639567),(424,70372771168288),(425,4722852930459380867114),(426,1504246261309063238),(427,576491541783322641),(428,1121520015294005401),(435,136905506914520),(439,1026944423118971025),(441,990858444313722905),(443,616567892931419408538531381442),(444,8412670175645416308881),(445,1085492869623120066),(447,1008919575892967457),(449,8892344074405139914958),(458,4169211884478937694233),(466,916177787583101432530488442964),(467,596756016009292566063690121410),(468,123155504037921),(469,7505090787060779112545627602010162),(471,119861130461395),(472,133055269994707),(473,133055538430163),(474,133055538446547),(475,96218676338727),(480,931043344366741608341088698420),(481,1116992769656299574),(487,74055635702472137238077634),(488,931005871429744064899861381174),(492,12987084341976316379168),(493,188022394642514),(494,188022394642502),(495,188022327492678),(496,75264635345095707097440450),(497,14631510227),(498,133604958503069),(503,122408203798455938494070850),(516,2434136767347830231678982132613144),(519,8412692696941886718105),(527,73148683083344133221793945),(528,75264635376617605148655798),(533,12987084341976316444752),(534,616567590146598210915469172888),(536,4464621025927824343072),(538,8634112177563386011744),(539,190221619183690),(540,1008892088638775320),(541,124523824041332732282142752),(542,576514084792107040),(545,11677589521),(555,247616118703174372530829410332),(556,22952984643),(557,108202661326189092844003375),(564,72846193360509896333213849),(566,9187505493131415535773),(571,38689574294820702671994959),(572,576527276448301081),(573,4868332964280395761704454691864623),(574,8412728728488221622417),(575,58830046847055),(576,981870490875019297),(582,576527280542253112),(583,3539072),(585,3506304),(588,104580385368306145383096399),(592,277330306866150144393750085666),(595,194620672491619),(596,194621209362531),(597,194621209395299),(599,114363102445643),(600,16242229475),(601,123155772538913),(611,1504253408134668358),(612,702637417165496353),(618,59822521210098784730594229708680224808),(619,3473536),(620,1080980472493310064),(623,123709488234649),(625,2454431560583041301546289728946210),(626,13208413748962376736809),(629,71335257478441286274261039),(630,13282196222757367775272),(632,136905372663886),(637,62129386946608),(638,1121520016770343085),(639,1117020816129196200),(641,8634112156672665083962),(647,75264487699076176057335889),(649,4169432579003828789280),(654,8486511180284925698087),(655,1121521666642010306),(662,8634112154473641828406),(663,13356212883732445225039),(664,73148867591322213893497014),(680,576523978181894186),(681,8929075414271926919334),(687,70372703944733),(688,38690090848694060877996064),(689,1974318),(690,235851083300934),(691,792356587177355434948380983328),(694,500915750973232424705161973518060919259202),(699,4908922549543367785345734207529010),(701,1053965468308422689),(705,59487983428382150590640564383324520527),(706,576491541783379985),(709,2744448),(711,1675403390463148084),(712,112443752355270242096021554),(715,15503745136),(717,133605428207773),(720,1117027414004367540),(724,576522878737186833),(725,109412029908202684592807978),(727,576514084523606048),(737,4722911471756710117408),(739,8966113030801896980662),(747,123709890822172),(748,4722884455657577693222),(751,127248408177052279909048358),(752,508960090113040416),(755,14351864145614343323654),(756,2089335797133173826439968242941962),(757,14315123789751604543522),(758,963869287847886934),(759,163425616307353245215308726278),(760,15089733908562725388294),(761,15089887040847405711394),(762,12987016787981905428497),(763,9187577558973267247304),(765,3547451),(766,14362001441),(767,3186959),(769,3318031),(771,576524531696156754),(772,15705383139),(773,86321864425496),(775,3514653),(778,4722911482202137485337),(779,14647165183078376472610),(780,14794739135668052885538),(781,14499591248083033849922),(782,3187043),(783,819750794995089425),(784,75264635291046463315312792),(785,100066095317046),(788,4026925088),(789,32438814507037),(790,8892357587951122882713),(791,9187573047676253159636),(792,3547439),(793,1396182408629731366),(794,14315123807345938333762),(795,70730425516612727025139803),(796,32438814482449),(797,62126165450784),(799,3547447),(800,614054529363309102598229131288),(801,3350841),(802,66524144861216),(803,8892357580805304238225),(804,91277847448039477437923375),(805,75264598415563367214678169),(806,15790989420836988248096),(807,9003020034147788226716),(808,72846193301952104517566621),(809,9262121061),(811,1121528812863414441),(812,53330005327897),(813,544999334170386520),(815,3547457),(816,70372771192882),(817,125909182627954),(818,1121521666642018498),(819,14647165200672710262850),(820,8707709976289488240779),(821,14942313105852063088706),(822,15052993570294320398402),(823,1630361895557636173),(824,15089945614031377539106),(825,126453099315302),(828,576519582752784426),(830,131950657454192),(831,70374650470470),(832,5608458770086332391440),(833,3481935),(834,3514703),(835,3187027),(837,297137347494716231541116469282),(838,1925166),(839,21270102386405180730532719012201644064),(840,576517383058546767),(841,3514711),(843,11585037196439035723823),(844,100615784054812),(845,3416411),(846,896373164769245056596984619050),(847,3514715),(848,544988887400448032),(849,4722848401019082522671),(850,85771169087516),(852,4722884455657577725994),(853,12987016787981637378080),(855,128652122570858),(858,118210520572042),(860,576487143736950822),(861,465522895143708307142464802077541291606022),(862,3449191),(863,576514084724908064),(867,15705358563),(871,3416427),(872,413),(873,9150409315508007469153),(874,70729835076710823032340616),(875,1116994974383554617),(879,1859759),(881,70372771192874),(882,34156139337725794039750688),(883,53330273763357),(884,13208332681419164295238),(885,8412728729038313152706),(886,1121528264315601077),(887,9150233609146070204432),(888,1360149213027319846),(889,128657491853515),(890,199027308986435),(896,508960090381549647),(897,576523978249035831),(898,1013428677374484683),(899,100949254004974105169363023),(900,75264598415571615095644354),(901,11806492730052850417711),(902,3440768),(903,544997681010171936),(904,1121530461929537689),(905,62126433886240),(906,9187505488733838868674),(907,96723215973969597569564704),(911,15101288656),(912,36574175471412439178207279),(918,846820508149536170097108516951),(922,981863889644036125),(930,83572145831960),(948,75264598415575463587381416),(949,1072111691360620170398830813226),(965,16376553667),(966,75264044999737504878420162),(968,102816552108086),(970,102263843504186),(973,1117025764669882573),(975,113258959781966),(977,1876156),(979,119856029548634),(981,123154564431968),(982,11806492700365767835677),(983,428),(985,4722848418613416312911),(987,8855446079355061403737),(991,134706416533715),(993,136348703965304),(994,616567590220371676412767649976),(995,123708951314577),(997,1099010266178748593),(998,136904298897592),(999,97315369451552),(1000,1666464917665529957),(1001,544997684231733304),(1002,8855220860889174835232),(1003,75263934260707022521090102),(1005,238048025960486),(1013,4543636121564092401994488598618144),(1026,8265105217604838694970),(1069,235851150450770),(1070,62126366629905),(1075,6174761042),(1077,792352958149339777471309348896),(1111,8892357563211104788625),(1112,1639370194860736556),(1114,12322934001327489499206),(1115,2332724718724998253256490438705158),(1116,103371644061172647422779471),(1117,1026942225639678146),(1118,931005871798895180185370263648),(1119,1089973926376087722),(1120,9150621011627119288416),(1121,136351992299640),(1122,136351858475181),(1123,9150666047626010296409),(1124,3449209),(1125,3088705),(1126,614090803520849338431288574008),(1127,13577312604388730871887),(1128,106664239014022),(1129,316947410622438421332469669935),(1130,12483747926),(1131,13872496542763753201752),(1132,103372086837123639960862807),(1133,5030592233854947294684041630638118),(1135,544997684231667760),(1137,113643491678320666228826199),(1138,981870487184031777),(1139,106390195037559124419862560),(1140,136905506881720),(1141,594245071879327059109264850984),(1142,3481959),(1143,106663970545802),(1144,14315123789751940145186),(1145,1121499123834757255),(1146,1121528264047395029),(1147,576514084792041504),(1148,100611823771676),(1149,1013429227600052344),(1150,8412728729037172129949),(1151,11142297321521979711530),(1152,1441214006924009504),(1153,8855419025868775497821),(1154,1540287703248683087),(1155,9187564041576979849410),(1156,1116978477548412987),(1157,1080949679992578107),(1158,113813011087441),(1159,1121529914053107933),(1160,106664641511558),(1161,134706416500947),(1162,16375980203),(1163,8855419053355559501905),(1164,1121523864993988761),(1165,136905506832562),(1166,123709018415257),(1167,136905506963666),(1168,117657006293078),(1169,3514721),(1170,34155733468823775514845216),(1171,8855473083357954695207),(1172,9187577554574884929689),(1173,1094506666551681237),(1174,3449143),(1175,4103511361042210280158765329497078970909524002),(1176,8855364982672240377944),(1177,1117025764669874381),(1178,12281151512),(1179,102265118572602),(1180,75264044999738604926918859),(1181,1026944424595808450),(1183,1441214007192444960),(1184,1026944423991722137),(1185,70374918938706),(1186,1026944424931295426),(1187,136905506914492),(1188,15200626076826045120544),(1189,3481903),(1190,871582328814471303771961622607),(1192,75264229494205888125968578),(1193,8412728724089973891266),(1194,106390194929469433955590176),(1195,134156191015117),(1196,9150688561780017922200),(1197,411078048925822023393198867443441444667426),(1198,14765744323),(1199,8597218685024632193230),(1200,4464634531777025081376),(1201,129757473112221),(1203,927827290380279867),(1204,1876188),(1205,75264598469620858474914005),(1206,3449175),(1207,3383639),(1208,11806492700365566509081),(1209,100064820248630),(1210,106664977424541),(1211,4746638510286148659736794567761967),(1212,1026942225773822146),(1213,9150593984536427307062),(1214,1117015865104793657),(1215,1013409981984784438),(1216,111829881547431942942285874),(1217,16309330098),(1218,13429720619805338624043),(1219,175925887369248),(1220,12550455386),(1221,1053921485226065969),(1222,132505916629165),(1223,136905506963634),(1224,9187559539074045223080),(1225,8302030243598126940214),(1226,1121524965713928361),(1227,9187564039927108223160),(1228,1099003118413635752),(1229,136905507012824),(1230,136355549806721),(1231,1612345298226266150),(1233,8486484121853924925523),(1234,1008908581313396769),(1236,1035930179346415677),(1238,13208413754460270542886),(1240,1116994972370288697),(1241,1558308699096408138),(1242,8892393620597372199057),(1243,16711983288),(1244,3481969),(1247,3449203),(1248,8486484158686758821927),(1249,1117024661197946937),(1250,109411956121223638827786285),(1251,544988887400505424),(1252,1080947483117223969),(1253,109411734719758510718410799),(1254,2170465435547780508135207559380998),(1255,9150404814659709632569),(1257,1117021357562339383),(1258,136349642858551),(1259,11437499272096421175334),(1260,9150639005139001606187),(1261,1121521666641903761),(1263,13208332681418425950255),(1264,8486511163792654278743),(1265,133605831155925),(1266,1117027414004408500),(1268,5030631862445306618670890688569376),(1269,15101198493),(1270,9187505488733100589209),(1271,15101264029),(1272,136352528539703),(1273,13651108582383788974135),(1274,8412701701392228221122),(1276,75264340161154582289383618),(1277,3481963),(1278,15839494325),(1279,576519580135342127),(1280,1445718706331541559),(1281,109411771653779054783848495),(1283,11806425144171730042905),(1284,1094503917571219669),(1285,1116992772810154000),(1286,12618036865563303231567),(1287,8855473096552094556231),(1288,123155772473377),(1289,8265118744350733107257),(1290,1117025764334076084),(1291,8855274878243026100282),(1292,1099010266179010764),(1293,9039931540541470687389),(1294,131951059410991),(1295,8929206035155875692742),(1296,68917073748282960992985282),(1297,8892357587952868188354),(1298,8412728725738234290321),(1299,7626800098753644282063944331755574),(1300,8412728726839155589314),(1302,9187505493132019597506),(1303,63228093358167),(1304,487304290122605574901487157182466651111458),(1305,8412728729038447247554),(1306,990858444381028384),(1307,132506252443793),(1308,3837386676579871416367),(1309,8634004010904221769771),(1310,136903694032953),(1311,1540294300586934359),(1312,416),(1313,347),(1314,121510666354899),(1315,121503753134167),(1316,1013428671132426327),(1317,133606502260949),(1318,62871522074278510919254150),(1319,576519580202524719),(1320,2028404386284037923462673126735878),(1321,981868287690743863),(1322,15101239507),(1323,9187573048775630291116),(1324,8892357587952331268290),(1326,96723216235194864068059168),(1328,1080981022584717456),(1329,1117016417008984216),(1330,13577380161132188794927),(1331,100617260679225),(1332,792356585258722914493660520480),(1333,8892357587952800907417),(1334,1085497268138287153),(1335,15101296841),(1337,15839494205),(1338,15839469781),(1339,38689795678261536197312544),(1340,990912329109119178),(1342,13577312604388260962351),(1344,136905507045596),(1345,14765433011),(1347,7674764354758795935880),(1349,136904567079064),(1350,111230030769542853118722102),(1351,133606502310101),(1353,133605831188693),(1357,1094498968359362743),(1358,2028466291749516060052333485178886),(1359,123709823754385),(1362,133605831123122),(1364,16376365229),(1365,9003074082841747325122),(1367,8412728726838417309849),(1369,1099011914909311159),(1371,34156139337732942140399648),(1372,1099010266179010769),(1373,12987052816778052313120),(1375,282280555164959807612756787240),(1378,8855274888140710928435),(1380,134156593365165),(1382,15436898511),(1385,123314123386407213708361757),(1386,8634058081589755764803),(1390,73450877644759642559602882),(1391,123616354679154344234074141),(1393,1121520017039089872),(1394,8486331036855090659496),(1396,123709823770769),(1397,13208413754460270772294),(1398,36574175471422334782791712),(1399,1062978719843696715),(1402,1094495670428688586),(1403,9187577558973266985127),(1404,1117025764334338265),(1406,8633923006042299809964),(1408,100949475365906288218857546),(1409,134706416238771),(1410,245136005982115760396447137802),(1411,123709488259280),(1416,15235211402),(1417,75264598415557869253886109),(1418,1558304301117038671),(1419,9003105606939157643476),(1420,112443752355270242096283730),(1421,123708816728209),(1426,74961665921321318558793817),(1427,16617195862012035674647215093927985158),(1428,123159731847264),(1431,136904298832025),(1433,1950117466550525999),(1436,130306826453197),(1437,1666466560019808338),(1438,8633913996085943459883),(1440,1080994218401956011),(1441,123160000249952),(1442,616566683747399422821327765698),(1443,1094498968359354550),(1444,136904768422005),(1448,1117025764334338260),(1449,66498742345067553988214924),(1457,118761684885575),(1458,1540279456911450119),(1462,8892357587952868163778),(1463,8929215044004330766538),(1464,1026942224498704541),(1465,1094498968963571890),(1468,8966135553749580988598),(1469,33853944681719847509622818),(1470,128108205834441),(1471,8929215044004330725581),(1472,1121529911972421813),(1473,136904768684089),(1476,1666466566462398514),(1477,136349979033720),(1479,599233709292125307270466224332),(1480,108207236141237370949656623),(1481,119861196963930),(1482,134156593627341),(1483,136348435415068),(1484,9187505493130475708561),(1485,129207381745837),(1486,136903963140277),(1487,8929070911221921120426),(1488,1090000867967975594),(1490,247605539200129040543652315146),(1491,9187546023329575608521),(1495,119861331804371),(1496,981868288160776225),(1497,12282052694),(1500,117659959230603),(1502,123154295685178),(1503,132505916514461),(1505,8412728726288862822557),(1507,1693423836756484184),(1508,9150666047630171045977),(1510,927843787483856943),(1511,8265123232005697019962),(1512,12322906976431257542726),(1513,8043744288724418265240),(1514,1013422628717961364),(1515,819734302320672815),(1516,981897978128842799),(1517,684626313499500568),(1519,1974499),(1520,136905507045564),(1522,2028466291749516073564784185065478),(1523,1099010266178748588),(1524,102816485359786),(1526,14832812243),(1527,8412728724089973784721),(1529,59822521210098784730603259450071048264),(1530,12987016787981905813536),(1531,13577348635934797389872),(1534,74962293209714411527602344),(1535,136905036882101),(1536,1896078671618916402),(1537,53332488683545),(1538,490066093753129244513101901416082075967560),(1539,72846193360509896266252482),(1541,1639371844329496620),(1543,13355929156955920621615),(1544,9003074067446503940253),(1546,9150548933144977547322),(1547,9150548930945954291766),(1548,9150269683578593550423),(1549,873799495061684358),(1550,1117015863091470423),(1551,8966135553199758074039),(1552,1117015867252736089),(1554,7896134288640320413774),(1557,8634085116382599127127),(1560,132506252288153),(1564,977395481838755980),(1565,8855364996965891448886),(1568,10268786742),(1569,1008925627905581208),(1570,8634067138824709456076),(1572,13208386729564038815782),(1576,981899631557959818),(1577,15100256337),(1578,114358941212808),(1581,9150639029324163661929),(1583,103371422700298190545748056),(1584,13355924648408021327914),(1585,810742502202146832),(1587,1117025764669620397),(1588,56826413437437686773571754),(1595,102816283967549),(1596,12618117945200271351833),(1598,136903225057464),(1599,1396179110363332663),(1605,118207701663768),(1606,12282052632),(1607,810742502202212376),(1609,927840490828922958),(1610,8486430115490425069607),(1611,927820697337643055),(1614,136905507012792),(1615,8486484121854260568154),(1616,8265123242997524987979),(1617,837748700830187567),(1622,8265123215511814979677),(1623,1008905284121591904),(1624,5756032745219017154593),(1626,1121529913650028701),(1627,9150620988537844391975),(1631,16711983320),(1632,8634112112688173015079),(1638,6863017558368784269427),(1639,14497276099),(1641,1396172513092231215),(1643,1914089222441812010),(1646,123709555335313),(1648,8412728726287990104209),(1649,8412728714190879137937),(1650,1094498968896454834),(1653,1121529912375025817),(1654,108202698242195238399959087),(1655,13872496536165609562167),(1656,18777373921608059924081185396179214370),(1659,13208332681419566997542),(1660,1099011915513651410),(1661,123324084731801904668377138),(1664,9187564041576979857602),(1665,8412728728487013326993),(1669,1117005969499996217),(1670,810742502202245148),(1671,1121530463137374361),(1673,132506252411025),(1674,1950115267258802223),(1677,1121529913650503862),(1679,1396179110363324454),(1683,503637843795665278203456558679590902759458),(1686,539769061058762446553242501160),(1687,128653397639274),(1691,11437526317883374059567),(1692,1026919682966642856),(1693,108203104088588605979025455),(1694,73450656238788712510881960),(1697,886401642303803698614343491631),(1698,9150639005135377129515),(1699,8855491099955487432747),(1700,8855364976073895190575),(1701,75264635291042613279785112),(1702,75263897376229374704394392),(1703,1080947480969617441),(1706,9150422813660022513722),(1710,8855139800492855271457),(1718,8634085150470546735193),(1719,7896044216647773003834),(1721,1117005966950203439),(1722,14429536280),(1723,13087727702),(1724,6752210968394861387809),(1726,1117015867252990041),(1727,15906685155),(1729,1085497266528452713),(1730,109412029908191688335450154),(1733,123155839500384),(1734,123154295685148),(1736,9150598488137800417432),(1737,614090803336724210853124178064),(1740,1040438178900009117),(1742,120409006587962),(1745,8486466127797655748697),(1746,136354140184696),(1747,9150593984536695742522),(1748,9150566911255912357917),(1749,8892357587952532521154),(1750,36574175471422334178689049),(1751,4868347803238745226942922807959584),(1752,684623018656211001),(1754,131950724382748),(1756,7600743172038122463310),(1758,131953945788528),(1760,12550455324),(1761,102813330579489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4048c4111b55 0x2f42038c75b0e9e 0x1d6c1bd40dd8b16 0x322a0dfc0710e9e) (w 0x25444cd4273814a 0x1bc24d427b86ce 0x1c62141c0710a8a 0x1d3c3ad86390672)) (q (w 0x841418747033e 0x2643a0825b0e06 0x1d2c00c8749014e 0x1c40df876104e6) (w 0x11fa038cd75010e 0x1d5424e81bf8892 0x1d44299871f0ebe 0x2f941aa42738ec2))) (q (q (w 0x1a441ef83f30916 0x124c34986850572 0x1b8c13b86b88507 0x112c226863485b3) (w 0xc4e02a828285cf 0x2643a2800f0505 0x10e42f287590e86 0x21430542838eae)) (q (w 0x10e41418753064b 0xcce19284388507 0xdb6226835f0855 0x2a7402985430e8d) (w 0xacc15d83d706da 0xdb62f287590e86 0xc041aa8489068d 0x122c5b286ba8603)))) (q (q (q (w 0xd7e1aa836106be 0xd7c17f853b0ebd 0x1a4c34f836d0602 0xbac24986a70d0a) (w 0x1d5c2f287590e86 0xccc3a982830eba 0xc06041860a8507 0x121c19283db0ea5)) (q (w 0x179424989430d26 0xa0e3ab84390506 0x192204ac0950041 0x1d7c3a3875d033e) (w 0x14f42a285410ec2 0x18c404d89a50a6e 0x17941418751091e 0x1d5c21c83010e92))) (q (q (w 0x1d5404e84388507 0x2dcc01043018506 0x220426e88da8667 0x2674442851d10fa) (w 0xdb62ee813486bf 0xe743aa83fd10ed 0xdea1cdc3dd07be 0x11741c140918122)) (q (w 0x11a21c1c53706f6 0xf5e618837b128a 0x75a1f4c2b1095d 0x161c01041d78ad6) (w 0x101629b881a8803 0x90a206c45d12b9 0x15c4200442b94a2 0x327221cc3930946))))) (q (q (q (q (w 0x117e010898f0c12 0xa5414e8413059d 0x130422e85ca88d3 0x246c010447f8986) (w 0x12260378a80890f 0xfac2098a3f002d 0x123e00c848e8917 0xaf433386e901b9)) (q (w 0x19e40a685ef0c4a 0x6438686bd05fe 0x156413c814a829b 0xbac37084e706c6) (w 0x30c3b942bd8032 0xd8e00c870a85d7 0x392248cc5b1145 0x64096449380ee))) (q (q (w 0x9140288c94825b 0xeb61d68020895f 0x82277c57f0041 0x160401045218afa) (w 0x12b625680208a47 0xa122a6c56b0b41 0x6413f42858032 0xece2b583b284ff)) (q (w 0x92a09ac0190269 0x164c010424b8032 0x15f62cc80208ae3 0x16b22bfc0190b61) (w 0x15ac1d845818032 0xed62b583b48763 0x15522abc0190aad 0x641ec45558032)))) (q (q (q (w 0x161e2ca802087b3 0x1562140c0190501 0x15ac48945598032 0x12c62b584b08b17) (w 0x10f22c9c56b13c9 0x2a6c010443d8032 0x166654080208b2b 0x8223cc01908f1)) (q (w 0x24ac010459f951e 0x16b62b58b508b43 0x12322d8c56b143d 0x64386448d8032) (w 0x135e00c84d68b6b 0x822e4c0190f65 0x2a9401045d39526 0x177652580208bb7))) (q (q (w 0x822f1c56b171d 0x15ac5b745e58e12 0x17e658b80208bdf 0x82a12ec01904b9) (w 0x15ac57c420b8ad6 0x18262b5879a8c0b 0x82305c9e30041 0x644b8460d9412)) (q (w 0x189e5bc80208c4b 0x17622d7c0190b5d 0x6430345d98032 0x18f64c780208c0f) (w 0x23da059c0b30041 0x15ac63346678032 0x19ee55980208cef 0x2852356cbe10041)))))) (q (q (q (q (q (w 0x327401046b38ad6 0x1b665c080208d9b 0x1982374cb470041 0x15ac5d046618032) (w 0x1a8e00c86a28dfb 0x82384c9470041 0x2c4c010470b91d2 0xc8619080208e1b)) (q (w 0x8239ecce50041 0x641e047479a36 0x1aa600c86a88783 0x2b5235cc0190d71) (w 0x6432647638032 0x1e1e00c8bc68c9b 0x1afa11dc0190475 0x6437146bf8032))) (q (q (w 0x69600c81a48dc7 0x1c0a3cdc01911a5 0x6434747038032 0x7662b581d88d1f) (w 0x23323d9ccf90041 0x15ac2a947bb8032 0x10b621680208aa7 0x42a0a5c0190295)) (q (w 0x642c2410b8ad6 0x1ef62b588d88b0b 0x2823ecc96b0041 0x15ac17240a18032) (w 0x1f762b5893285cb 0x1c5a037c06f0041 0x2bd401047178032 0x1fee65a80208fbf)))) (q (q (q (w 0x822efc5df0041 0x644aa433b8676 0xb562b582d4902b 0x8241dc019125d) (w 0x15ac5cf483d9a7a 0x48e00c812290a7 0x82317c62f0041 0x1e2c0104865923e)) (q (w 0x21d64cd80208f17 0xd5a441c90f0041 0x15ac58143578032 0x192e32580209113) (w 0x1eb22a8c0190aa1 0x6453447ad8032 0x1a4600c86909127 0xd4a33cc0190cf1))) (q (q (w 0xa401043538032 0x22562b58b7e8053 0x11da369c0190da5 0x6447344778032) (w 0x14c62b58530913f 0x8233fc0190cfd 0x15ac1d541d383a6 0xcde2b583368757)) (q (w 0x107a1e7c56b079d 0x260c010441f8ad6 0x1efe2b587be914b 0x22fa0e7c1cf0041) (w 0x61401048a98ad6 0x83600c820c830b 0x253209dc0190275 0x6d401048ad8032))))) (q (q (q (q (w 0x22ce52b8020836b 0x822cdc59b0041 0x6419347698ed2 0x157e00c855e864f) (w 0xd422d4c0190b51 0x6453b43518032 0x233600c89fe917f 0x8230ac0190c29)) (q (w 0x2c401041398272 0x642b340b18032 0x1f3e00c87ce8acf 0x821a5c34b0041) (w 0x640c643e587ca 0x1f163e28020831b 0x82469c019149d 0x6431b45c78b8e))) (q (q (w 0x1f5600c87d48c6f 0x15da2b0c0190ac1 0x1f422bbc56b0032 0x640ed47d18ad6) (w 0xd9e1b3802083b7 0x21aa46cc01914c9 0x1084010486b8032 0x236e56e80208843)) (q (w 0x82020c0410041 0x15ac11048dd983e 0x72e00c81ca8443 0x17a2b5c0190b85) (w 0x6406e405f8032 0x9ee13d802081bb 0xc4a16cc01905b1 0x122401040198032)))) (q (q (q (w 0x8667580208627 0x384276816b11fd 0xcc416f866b0d92 0x26e44a588d90ab2) (w 0x67c44b883f0f82 0xcc6485881282d7 0x10da244cda91109 0x2ec1a844ed9486)) (q (w 0x21c6ba8791042e 0x21405282551b82 0x56c48885c384a6 0x4b2470c0a5010a) (w 0x170c0db8d75042e 0x29404280870f22 0x1a7c4fd869c8b87 0x85c3d784d7025a))) (q (q (w 0x4f412884011aea 0x1abc4c4879f0b86 0xa5406f85450a7e 0x294043879111c2) (w 0x85c1a845c3810a 0x238604389728d3b 0x260d781ab0011 0x48a0d5c07b00e1)) (q (w 0x70c09641af865e 0x23a61a987e891cf 0x23de26b84a519ad 0x141a485c84d109e) (w 0x135c4fd8353193e 0x21a41fa887686a7 0x23a647487f6921f 0x203a489c6d10ca9))))))) (q (q (q (q (q (q (w 0x33ea48dc8110bb2 0x2e64397491f8ce2 0x2ec06288690ef2 0x1d54411886d1762) (w 0x24be07589909257 0xe74499c85b0f5d 0x203c69d87e2927b 0xfac49949439022)) (q (w 0x251e1b88cf09267 0xa0a4a6c4490879 0x253e65782838192 0x10f24a8c0851b15) (w 0x16424aac809179e 0x1784401495d8dee 0x23324b2c8131012 0x2144b9496b8386))) (q (q (w 0x260e04c8c4092e3 0x1624246498f8eda 0x8a4cdc5231323 0xbd24cec30d0a82) (w 0x2143c849a188d6 0x2e454f8722934f 0x1db42af87e29357 0x26be02589a7167a)) (q (w 0xaa415184130415 0x1aac491864c8417 0xb5429987e90ff2 0x27f42e8827102ee) (w 0x96c061852507d6 0x30c4a687e30eda 0x12c4d7820b0fde 0x1db41f587e70fe6)))) (q (q (q (w 0x1f743fc420b934e 0x113c22987ed128e 0x1b9c21e85af043e 0x1e3c3f887fd06a2) (w 0x1f8c12d83eb0fca 0x1fe216ac76d0186 0x16bc10e89470a72 0x1e3c3f883510dce)) (q (w 0x30c12d83eb0fca 0x1d243b687e308a6 0x10f44d382d50836 0x8763b683eb0186) (w 0x1c419789ab06a1 0x1fbc209846b082a 0x1db412d820b043a 0xd42105c9a70fc6))) (q (q (w 0x103c3f7832f0186 0x1f9c3f98a290e2a 0x269c3f1876d04b6 0x17843fc420b8416) (w 0xb561c98b18843b 0x178a207ca790bdd 0x14cc29b8c45078e 0x1124241820b05ea)) (q (w 0xbd63b6844f0fda 0x14d43fa852d17e5 0x5c3f885b50d7a 0x1fa42d187f90416) (w 0x1fa41b0866b0d92 0x11543f287f10a6e 0x1fe417a853308a6 0xbd63b683eb026a))))) (q (q (q (q (w 0x174420ac2550c51 0xbe428285170a9e 0xa942a085ef0a5a 0x15243f387f3168a) (w 0x135c4fd87f7112a 0x17cc13186288837 0x10c4111821f128e 0x2b4c29e841b0ffa)) (q (w 0xbd435583710fd2 0x1f943c787f1026a 0x114c224820b07d6 0xc443b6844f0fda) (w 0xbd6053897284c7 0x2f605e874900ee 0x1db422787ed04c6 0xfac05e843c84c7))) (q (q (w 0x10f205ec2630eda 0x28bc3f643118186 0x82c00b8263017a 0x98e1b78722817b) (w 0x6a40ce85630ff1 0x106e36886550e2e 0x5c1f5893d0fd9 0x2abc3a444538416)) (q (w 0x1ff4302837305ca 0x82c00b87e70fe6 0x114c05e87ef08ba 0x2abc3a4876d0176) (w 0x82c22e860505ca 0x1fcc05e87ef08a6 0x14c02542e58fce 0xacc1ed88b70a86)))) (q (q (q (w 0x19fc3fa86930576 0xc8c3f486910f5e 0x103c1728a2d1272 0x2f43f7845308ba) (w 0x1f9c3f9878f0fe2 0x2f6105801707d6 0x5a105c09d0fd9 0x25b42da42bb927a)) (q (w 0x188c04282ba85cb 0xfac05e809d0fda 0xaee05d876c817b 0x1d2406487ef08de) (w 0x2fc13187ee881f 0x98e3f387f30186 0x1ec00b4453881e 0x153e3e987f488ab))) (q (q (w 0x103e2078453131d 0x98e4c182630ed9 0xaee13182bb0e91 0x16843fc87b30a9d) (w 0x2f43fe832f078e 0x11f451b8a1b07d6 0x1fbc58d89ef1732 0x103c3f387f30192)) (q (w 0x98e15d82630e92 0x13743fa85430c3d 0x1fe43fe81a909f6 0x25fc316842706ba) (w 0x1fbc3a4849d13de 0x1f9c3f980cb018a 0xaee1318723081e 0x1c8c15d80bf0ed9)))))) (q (q (q (q (q (w 0x244c13f426384c6 0x7c60f882368577 0x148211bc1b70a45 0x232c1e8440f8726) (w 0x954306832f0502 0x2fbc3fc83e50b42 0x338c60b8263071e 0x338405e8a251732)) (q (w 0xf464f587f30fce 0xf4439182630835 0x106c03b86228837 0xf6c59383dc8837) (w 0x1fc43d78693009e 0x5c311800f0f1e 0x28b420e83230fae 0xf4439183eb0826))) (q (q (w 0x1f9c04e87ed0836 0x2f0a027c9ef0fe6 0x2b7a1e8c46d0f1a 0x1cfc0fb8987034a) (w 0x20fc44b87c10f12 0x1b4421e865507ea 0x205a1eec4831422 0x19143c4862b0152)) (q (w 0x11940cb81b11422 0x23b426b441b88ba 0x15a426d8ced083b 0x228442a8d73071a) (w 0x14dc0fd80170fc2 0x114e29585350a72 0x136c398838d0ad1 0x21f42da85df00a2)))) (q (q (q (w 0x148e0fd88470a3a 0x1af41ae8d8309a1 0x112415c85b5138e 0x14ac29c804b0202) (w 0xfd4164843c89a3 0x134418887808a9f 0x12c29183f50a9e 0x14dc29c853508a6)) (q (w 0x14ac0fd80170836 0x25e422e84650892 0x2a4374431181e2 0x2f7c188841b875a) (w 0x2a419d431183f6 0x1232188c1fb0622 0x66c58244538432 0x704029845b0372))) (q (q (w 0x147443e86a304fe 0x20144be887f108e 0x7ec00b845307ea 0x1af4247863f0cbe) (w 0x1542f344d18b6a 0x7040c38281058e 0x215465b881700a6 0x20fc44b87c10f12)) (q (w 0x18fc318865f03f6 0xfac603454f891e 0x3c42a7845309a2 0xeb429c804b02ca) (w 0x14dc2998bdf0dd2 0x162412a8bbf0bba 0x7ec4c6833b1552 0x14d429583110ba2))))) (q (q (q (q (w 0x13dc1f085688623 0x1e2c0be89f907c3 0x6142b886ad08c6 0xc4629580f10622) (w 0x14ac07883e112f1 0x20021f0cac902fa 0x9a41f084538e06 0xf861888ac904aa)) (q (w 0x1a243628c050749 0xb2c1dc829b0c36 0x1af44df89fb0c0e 0x135c252843d05b6) (w 0x20c406186670b6a 0x165c0a48773104e 0x168c2a482871056 0x1704108886a8773))) (q (q (w 0xd742b48d3902fe 0x3c407480ef0cce 0x5fe247865f09ee 0x14ac2b48b830f9d) (w 0x6b422144d189ee 0x12c108823a835b 0x191c39885390b82 0x13dc230817f09a2)) (q (w 0xf842c483b912f2 0x10cc224846508ba 0x123c32f852b01e2 0x85c3e7417f8622) (w 0x27b412585690eae 0x118c0bf83eb1176 0x16241dc897909ee 0x1124232845d07c2)))) (q (q (q (w 0x1a9c078852b0866 0x26d20bfc3110da2 0x28440bf438d871a 0xee44bc84f7071a) (w 0x10cc22483e10b12 0x119422e852b01e2 0x1c0c4a1417f8622 0x7ec26d85390096)) (q (w 0x14d429985b50d7a 0x263429585d104aa 0x13aa1dcc31102fe 0xf860e189870d46) (w 0xf84392819d0c51 0x296429c8a110096 0x114c1dc85690c8e 0x1674299848f0cbe))) (q (q (w 0x2634554825502fa 0x3c40bf85d1177e 0x20220bfc3110a56 0x1b5c1a880c30706) (w 0x226a1dcc8010ede 0x90c35189d91a6e 0x18fc2fd83b90386 0x14e4299804b091e)) (q (w 0x9a412a80f103f6 0xc440bf867704de 0x2014246417f8a6a 0xc4609681c3102e) (w 0xc421dcc26f0589 0x16b2188c0f106f6 0xa9429586770772 0x61e0c387888773)))))))) (q (q (q (q (q (q (q (w 0x158c4e389771011 0x2ff41ae8aa90892 0x28440c381b10a6e 0x5c29580e91822) (w 0x3c41bd817f03f6 0xdec1dc83110b12 0x19da188c17f01e2 0x5f433b43b984de)) (q (w 0x268415782f10ad2 0x14ac07888bb079a 0x3bc18885931552 0x3bc13486b285e3) (w 0xc4429982f08623 0x1a8c2b142f18a56 0x70c33b814904aa 0x14ac18882f11002))) (q (q (w 0xf361fa848c85e3 0xdfc1fa81ad0e61 0x5c1038537091a 0x14ac2e6858903f6) (w 0x14dc29a8522835b 0x17342be8827055e 0xdfe02580f10a56 0x6b429c8207079a)) (q (w 0x17342c481fb002e 0xbc429585d108e6 0x26c0b141ad9422 0x81e02481890132) (w 0x11d4162838717f9 0x14ac29c8206870f 0x6c41c381b10a66 0x17440bf80e9035a)))) (q (q (q (w 0xbc429585cd0afa 0x2ff45be8568835b 0x1c05f802c840f 0x29641c783878bae) (w 0xe1c15743898712 0xfac246438788d6 0x11bc0c38389093e 0x17342c4857d035a)) (q (w 0xbc429580f10ba2 0x2db41c48206835b 0x14ac07880e90b3e 0x60e0be8182879b) (w 0x15f42e583c90b8d 0xf3450881830c8e 0x9a4137817d0676 0x3c40fd82f1035a))) (q (q (w 0x9bc17141838a56 0xe3c05f800c835b 0x81c003800b0ee6 0x9bc0be81ad0122) (w 0x24629580f101d2 0x1ba0bec5d70ba9 0x14ac33b85d10a6e 0x2460bf81830122)) (q (w 0x14ac0d880450cd1 0x11404c8a10808b 0x27c44ea807701ca 0x27544f883d70122) (w 0x61a0c1c09101e2 0x60c048826f0432 0x1dbc06188088123 0x1df400c87808307))))) (q (q (q (q (w 0x6b647280c30ece 0x1dec43e8b910161 0x112400b81ad10d2 0x1af40fd81850626) (w 0x60c38182c90b6a 0x14ac29b85390096 0x9bc29a825502fe 0x24aa058c09104d2)) (q (w 0xe220d6c82307ae 0xf5c24f849b0542 0x2ec3a74207884e 0x119c1c442f18ee6) (w 0x81c1788d010cca 0x3c413780b1040f 0x2ac2e840b18122 0x290434d892b0af6))) (q (q (w 0x2ac02284928157 0x284429985370592 0x14ac0bf80910162 0x1141758826808b) (w 0x206c2978188808b 0x27ec0d885370092 0x32c25284d7005a 0x165c0a488271062)) (q (w 0x1ab42a480071046 0x13dc1c640498a56 0x2ac5b88bbe8157 0x124a055c52b01e2) (w 0x12405583a90132 0x5fc04880b1008a 0x20c412e8016808b 0xfac2098597080a)))) (q (q (q (w 0x81c237849b1a02 0x2c43568045035a 0x3c40fd85490122 0x258a022c17f0a56) (w 0x522024c26f0a56 0x13445b88823162a 0x1140788a410d36 0x13c45df844902fe)) (q (w 0xac42d880168123 0x21fc43e80dd0e0e 0x135c333868310d2 0x9bc29586ad0a66) (w 0x14d427884710892 0x5fc0fd809106ba 0x2465df8049008a 0x317a055c43d104d))) (q (q (w 0x1c542da843d12da 0x11cc04883eb0156 0x1ab40248bbf0892 0x1140bf852b01e2) (w 0x1924450404984de 0x1241dc4091902e 0xd741ec837e8157 0x16043e784db0ad2)) (q (w 0x1b4446486a70432 0x11bc22480450b6a 0x17342c485d108e6 0x14e4295826f0156) (w 0x136c67680168163 0x14dc1c6885500de 0x1924132414983f6 0x8ec0ce81a50426)))))) (q (q (q (q (q (w 0x1af40a488930e7e 0x123c2da865f0c62 0x210445388a10ca2 0x12c05888970f82) (w 0x59407881fb0a72 0x124057804502fe 0x14ac05585d107ca 0x133a024c53504de)) (q (w 0x14cc02440ab883a 0x15ac24487888093 0x96c50040b18cce 0x6263c188110f5a) (w 0x16420d2c25b0e05 0x17cc37b86cb09aa 0x6b610982150c32 0x200c025818f18c1))) (q (q (w 0x6b409185370a72 0x202c3c98811100e 0x1af402281650a92 0x135c4fd85b5137e) (w 0x66c518420782fe 0x4044cf810104df 0x152409185390096 0xb262da86bd02ca)) (q (w 0xb240d681fd133d 0x16242ba80d50376 0x152410382690b9a 0x1af4022852b02ca) (w 0x213a103c5b5137e 0xc744af42c98a6e 0x1ae427582eb8b66 0x22a4517813d002e)))) (q (q (q (w 0x12c08082c9069a 0x173429c84490b3a 0x140c43882690ba2 0x14ac0fd8207094a) (w 0x81e0bf85330b46 0xc4436b825506a1 0x5a164c52b0cee 0x191c517856905d6)) (q (w 0x1f3c2c287370a6e 0x1124437883101e2 0x14ac2e6859d0ba2 0x268c22a42eb84d2) (w 0x2132188c86f0b92 0x85c3ae83110a6e 0x14e4224804b05d6 0x203c44d82690ba2))) (q (q (w 0x7ec1648533040e 0x81e0bf80450a56 0x81a164c1a50f01 0x12943c141a5834a) (w 0x1624299803e85d7 0x6b201fc52b0b9a 0xd44299821905d6 0x1d9c3be803f04aa)) (q (w 0x1af44df82c9034a 0x152410381c30b6a 0xfe024804502ca 0xfa0d2c97d04f9) (w 0xfac210403f8a6a 0x15c4103cbdf087a 0xd42164c1850892 0x12c29988d313a6))))) (q (q (q (q (w 0x12a175c0450a72 0x81c43f831191a6 0x15c411f85330a72 0x7ec17581850892) (w 0x18a2103c03f008a 0x13fc23a8345032e 0xd4218ec2c50ba6 0x2f7c18e898d0dae)) (q (w 0x5fc07481fb0a6a 0x81c01f8049008a 0xd161ee8016863b 0x1ab413482c91011) (w 0x14ac0fd8207063a 0x612103c03f008a 0x81c17582699106 0xfac4b042c9807e))) (q (q (w 0x205c36b8589180e 0x3c44c685cb1002 0xbae134852b0b3e 0xd4418ec91d13a9) (w 0x167c078894514b2 0xb2417582690a56 0x7ec022803f040e 0xb244f883508593)) (q (w 0xfc022820704d2 0x123c68a804a840f 0x27c429a86730a72 0xfc35680070016) (w 0x9a6295820704aa 0x22840a485850e7d 0x15a20a4c5b50d7a 0x5242c084db0f9e)))) (q (q (q (w 0x1140bf85b51192 0x14d429c804b0b12 0xf4c1348a59128a 0x1ab407885d10b9a) (w 0xfc295820704aa 0x9a44a28a59063a 0xf4c01f86ad01e2 0x81c12a85d10b9a)) (q (w 0x1bc1a241498a56 0xc8c22481650a6e 0x6c40fd897d032e 0xf4c23a833f17fa) (w 0x52416280e90b9a 0x1ab402485d102fe 0xfc295820704aa 0xcfc5fe81970246))) (q (q (w 0xf4c0a482c508ea 0x9542e885cd0d5a 0x114024803f040e 0xfe074852b02fe) (w 0x317a022c3f50fa5 0x28bc43440498192 0x11942fe830107ee 0x1220a4c46f0892)) (q (w 0x1194180814905ca 0x3244a8404988de 0x12623780490602 0x5263ad80bb0efd) (w 0xbcc5f78c55150d 0x12cc17881490672 0x11ac0a4894500da 0x12417884b308ce))))))) (q (q (q (q (q (q (w 0x1d5c05c877a8093 0xe1c14e88ee8173 0x34320bfc46701da 0x5fa0d8cc63017e) (w 0x6c45088049014a 0x70c2ab881282ff 0x2874368812d0dc2 0x173429f85170096)) (q (w 0x9c41ae820797ce 0x8ac11982630a9a 0xac03a817f0422 0xe1c212891d1862) (w 0x119c02481b101da 0x7c4103402b9422 0x81a0bfc0eb0422 0x5fc01781f50432))) (q (q (w 0x7e4017417f81d6 0x61a017c0eb03e6 0x98c1ae8c3102fe 0x247403b802f00f2) (w 0x119c0798387084a 0x8c40248a110056 0x24741768077005e 0x119c0798387084a)) (q (w 0x2940248a110056 0xe1c14e807701ce 0x119c024802b01e6 0x55c249402b9422) (w 0xbe14e809f1152 0x204c07c883b06c5 0x80c22c87d10bd2 0x3540dd81c3038a)))) (q (q (q (w 0x18fc3708693137e 0x1ebc2da812d0cbe 0x3ae50e848f0da2 0x3ac02581550235) (w 0x98c46285a309fa 0x1dc072803300f2 0xbbc03a8211005e 0x2474618835d00f6)) (q (w 0xe1c14e82d3084a 0xac07780f102ca 0x284422e84670092 0x21f406187808057) (w 0x1f7c01e8970805f 0x46e2c4823681d7 0x1f9c3f9897901d5 0x1124131813a82ab))) (q (q (w 0x105c3f38a210fde 0x1fcc07581550832 0x2b32075c41b17be 0x3ae20d80eb0a82) (w 0x2ce07580b305e9 0x3ae1cb83c50c0d 0x98c3f4821d0fdd 0x55e4df85b482ab)) (q (w 0x211a0bfc2591a4d 0x1a0439841f1984a 0x7d60ce863883e7 0x1e7a103c2250b09) (w 0x8764d986af05fe 0x1eba115c2190501 0x26c3bf42318aca 0x8de49e886c8467))))) (q (q (q (q (w 0x11240438a2f0bd9 0x130c25e867b12d2 0x21b407880f301da 0x3c411b85ec84d3) (w 0x32fc1f580ed01e6 0x95412d817c846f 0x5f626084c3054e 0x10ba11bc2370cc5)) (q (w 0xab415389ef00f2 0xb1622485d4854f 0x130c1538271145e 0x198c2f6886d0982) (w 0x8dc07980ed01e2 0xe3c631423784d2 0x3cc0cb819d0ad2 0x130425f80f101da))) (q (q (w 0x8de043823684d3 0x9a60cf82691121 0x3cc10889b7139d 0x32fa153c0f101da) (w 0x1c0a164ca8b084e 0x5f611b87f302fa 0x17b43318a4712d1 0x21b407680f301e2)) (q (w 0x5f60be880c85d7 0x191403d809b011d 0x5f42e1804b04d2 0x8dc16488990fe6) (w 0x1ad4452408f85d6 0x23c175882d0132 0x5f612a87a2811f 0x8de11b82a706a2)))) (q (q (q (w 0x23c11b807b0291 0x28c3bf408f85d6 0x23e23f808e8147 0x14e429983111119) (w 0x29b4333414982fa 0x95426084bf0c52 0x1dfc06189690892 0x52440687a304d6)) (q (w 0x9c20a4c08f10f6 0x3cc2e587a3016a 0x2d626080f10986 0x5f610c83f50861) (w 0x8ca11bc44917e9 0x2d4047887b0186 0x9a62e180b48467 0x22644e78089012d))) (q (q (w 0xfac42585bf0a82 0x12fc261843d17ea 0x18ec108808f10f6 0x8cc07880f301da) (w 0x9a402586d10d4e 0x95416281491122 0x8cc134804b0e26 0x52444884c10986)) (q (w 0x25e22489688113 0x3cc1f58cbf1649 0x22404780f101da 0x25c047887b087a) (w 0x22406180a28113 0x22605a808f10f6 0xab4155847512d1 0x2d404d8089011e)))))) (q (q (q (q (q (w 0x224206836e8113 0x25e31d8812811f 0x1472051c2110c75 0x25ec1028cb707ea) (w 0x6dc349863f07b6 0x1b1c2ed87af091e 0x150429e85f70096 0x2d615280170a8a)) (q (w 0x12942da81c31801 0x3b635786730f2a 0xc7a078c5710bed 0x254a079c35b0e0a) (w 0x22414a814994aa 0x12745198bae8467 0xa54045891d093e 0x8cc583408b8112))) (q (q (w 0x125c21f80f284d3 0xc00f893306b6 0xe4c13480170116 0x8f2001c53d0466) (w 0xd6c04483171272 0x127c5d785410046 0xc0438083052a 0xe04482950292)) (q (w 0x291415483cb1431 0x21c29e80a7075e 0x22e1e585f68047 0x19f406480a31835) (w 0x12c0118c8d0f56 0x20c00182950a8a 0x28e1c982308047 0xc7a011c5370045)))) (q (q (q (w 0x4041ca40f3888a 0x15144b986730096 0x8c33e85411aea 0x52629b803d010a) (w 0x8c0a48bb901e5 0xaa418583ae81e7 0x8cc29e80f28467 0x39c41e40f38292)) (q (w 0xc641da80e501c6 0x1ec03b8295062a 0x1bca0a4c08901e6 0x524079807b0466) (w 0x15c459240f3888a 0x25ac2d7833309de 0x39407180e70d5e 0x24444b98d9d1686))) (q (q (w 0x15140258003052a 0xd6c1ae80a9014e 0x3cc2a0853d0d8e 0xd9c61041498046) (w 0x1ebc34983db07d6 0xa942fb42698726 0x308413483b10b16 0x1ebc34983db07d6)) (q (w 0x5240428077002e 0xc1c985370a82 0x5a0a4c4410046 0x9a615883e70462) (w 0x52601183930292 0xf9c00b82b10145 0x117c4be40a38046 0x80c1028211036e))))) (q (q (q (q (w 0x24b402587ef0a3a 0x29cc389426b8b6a 0x12c0cf85570a2e 0x199c22486d10dc2) (w 0x1ec5e4427186ba 0x11241b38271118e 0xf8c13586670b5e 0x14dc29e835b06ba)) (q (w 0x3cc05185450a82 0x28e00180230292 0x2d61d783cb0169 0x1efc29b853d1431) (w 0x28c1d983c90552 0x38c52640a38292 0x1ec0428b29018e 0xc7c151833d0466))) (q (q (w 0x28c0018295007a 0xa941d740c78a7a 0xd6c1f3801f05a2 0xd6a00fc541018e) (w 0x1114011839304d2 0xde4658401f803e 0x24443d580ed0bb6 0x98c0018393052a)) (q (w 0x27405385410d8e 0x28c00f853d0152 0xde2063c0890046 0x22414a837d0116) (w 0x30405c81f28117 0xf6c1f58c210116 0x1dc0428393002e 0x2743d78693018e)))) (q (q (q (w 0x14dc2a080230006 0xb8a00fc0a3003e 0x2d2045c0a30006 0x2d629b8393076a) (w 0x39407180e7129d 0x21404580991726 0x7c1f180b500f6 0xa5400180230146)) (q (w 0x1abc08085d88007 0x1ba00fc9730ce6 0x22451240238766 0x28e25786b88117) (w 0x250205ac089055d 0x22449d40b98112 0x31e04489448183 0x254a076c08912f1))) (q (q (w 0x22451440f38112 0x7ce0448a588293 0x12119c0891459 0x22455540058112) (w 0x9ae044871484d3 0x1792138c0891445 0x22433242a38112 0xa9e04489ec854b)) (q (w 0x27d2154c08916e1 0x2245f742ab8112 0x73604481cc855b 0x340a157c0890e19) (w 0x22423642b18112 0x3d604480f4858b 0x22ba164c0890dd5 0x22447e42d18112))))))))) (q (q (q (q (q (q (q (q (w 0xbd6044883c85d7 0x3382185c0890671 0x22423e43118112 0xc5e044837a862b) (w 0x192a18cc0890c59 0x2241b7431d8112 0xc8e0448378863f 0x147a199c089079d)) (q (w 0x22420f43398112 0xcfe04483a6867b 0x22ca0dac0890369 0x2243b443458112) (w 0xde60448b9886df 0x29aa1bdc0890f89 0x22405b437d8112 0xdfe04488da816f))) (q (q (w 0x34021c3c089120d 0x22413d43898112 0xe3604489da84f7 0x41a1c1c0890705) (w 0x22400441078112 0x22604483d08013 0x121a1cac46306f5 0x1a4c0db83db0726)) (q (w 0xd9a1cbc7af025a 0x721d3c3eb0892 0x51c33c401d8452 0x1ffc147828b0096) (w 0xa3414789f28753 0xa24118415782ae 0x134a1d7c81d051a 0xa241d8c101083a)))) (q (q (q (w 0xed641783b3851e 0x1f221dcc07b08b1 0x14d441785390762 0x277a1d8c28f0512) (w 0xaea1e4c28f0512 0x1bdc12a8619042a 0x20a42d18b190b9a 0x16240cf82990f2e)) (q (w 0x26fc2bc81bb0c0e 0xa3c1d888370b6a 0x31dc15d4299851a 0xa6614c883f0432) (w 0x281a0a8c16902a1 0x26c3a687710176 0x1b0432f86930772 0x14ec41783c90d86))) (q (q (w 0xee61d888370f92 0xf2e1ae871f1049 0xc5405484490ec5 0x14441287270b42) (w 0x206426b8683116a 0xa241d9882f0a82 0xec441b82870516 0x6dc28b8298850f)) (q (w 0x26fc4fd85790a0a 0x16d426b813d0282 0xee441982870cf2 0x67c146828f0516) (w 0xa1e1d888370f92 0x208214cc5410769 0xece146828b09da 0x1a1445a83cb06a9))))) (q (q (q (q (w 0x12b441783c90d82 0xa2c14483b30c4e 0xec441b87c903f6 0x55c14383a91066) (w 0x55e1d782870ffe 0x55c40c82990f91 0x1bd2143c54502af 0x13341aa854b0a7e)) (q (w 0x135c35e868313f6 0xa3c14582890b6a 0x20bc143881902ae 0x55c2a183b1106e) (w 0x55c04387e482af 0xd9c5ca826a82af 0x8c440e42878ae2 0x55e146828902ae))) (q (q (w 0xa2600e88f301e9 0xa1a145c2ad15c5 0x23cc002428780de 0xa3e54181d6851b) (w 0xa6621689950d99 0x5c40cf819b16f5 0x6640ef85f286ab 0x76c0968351031a)) (q (w 0x55c06482170cb2 0xea654f814883bf 0x8ea1d7c0bb0f59 0x113c48b423b818a) (w 0x29721d8c43d0b5e 0x18ea1d9c6d10caa 0x1fba1dac8511a16 0x1fd446f8365063e)))) (q (q (q (w 0xcbc0cf87e70ffa 0xf2618f832e8773 0xd945fa83bf02d5 0x8541e4897d0302) (w 0x282c1dc870f13e2 0x135c31d81e300a2 0xed41d987af1246 0x15402985e682d7)) (q (w 0x270c10143b982ae 0x24b40b587f9124e 0x20c6ce416b8b6a 0x7600e828c8793) (w 0x37402d805d0509 0x1ec202ec48f0cbe 0xa3606880d719ee 0xdb21e5c9e110bd))) (q (q (w 0xfdc09a436d87ea 0x140e68be8826b 0xf361988350800b 0xf3e44087b71159) (w 0x92a1e8c4a51145 0x8ea1e9c9031aba 0x85c1d7423b842e 0x22043db83d287af)) (q (w 0xf660ab89cc87a7 0x17c21eec15707dd 0x55c2b643e182ae 0xf9e0ab845687c7) (w 0x19aa14dc1570535 0x55c31a43ef82ae 0x10660ab866c882f 0x220dc1570bcd)))))) (q (q (q (q (q (w 0x55c2f4400182ae 0x10960ab84e2883f 0x2b4a216c15714a1 0x55c347443f82ae) (w 0x7760ab81dc8887 0x7da204c1570811 0x55c4a341f782ae 0x5be0ab816e888b)) (q (w 0x17a0edc15703b5 0x55c0a6405f82ae 0x10ae0ab842a829b 0x123a0abc15705cd) (w 0x12c49382e78fb6 0x2146de44538ff2 0x115e0db812c88ab 0x46e246811b0259))) (q (q (w 0xa0a1c1c40d0705 0x8c52242838906 0xcfe206833e8047 0x2332083c1070711) (w 0x9343c44389838e 0xa040d48a0a88b3 0x117e247865f0c52 0x1fe43f785f50e45)) (q (w 0x11ae1ae866688c3 0x312220dc41b082d 0x95c41d441d883a 0x48c31486e10252) (w 0x216a236c6d109f6 0x185409687af0ade 0x162420744718436 0x19f2207c8d7141a)))) (q (q (q (w 0x26fc0d6447380ee 0x48c252825911da 0x191431484d70b6a 0x11f63dc888f1146) (w 0x11fe2a1853b02c5 0x300a243c4051071 0x208a244c74507ee 0x11241a344938152)) (q (w 0xbfc0bb85d1095b 0x1ebc3cf815f0d3e 0x1abc5a085410a86 0xa7c3d385350a76) (w 0x11fe23f80a901b6 0xa5406f82510801 0x67c33e425181b6 0x17c47b44af8a66))) (q (q (w 0x12bc357801f00bf 0x1ae40fd8653019e 0x4f4339804b0202 0x1e9a00fc25108fe) (w 0x1e7c0548d7704be 0xbfc24944af8a7a 0x8bc24482f68927 0x1eac10784490b6e)) (q (w 0x245435981190ba2 0x3a40bd8177013e 0x94400f87e701de 0x57a077c0db08fe) (w 0x7c3f380ef095e 0x94406d87af0d26 0x19e200fc47f0ce6 0x1abc3cf84a50926))))) (q (q (q (q (w 0x94400f853f0a8a 0x11fc33980db027a 0x2fd46bc87e6803f 0x11942ba87ab0386) (w 0x208c2c4844908ba 0x26fc17f89150ba2 0x12942da86a70cf2 0x11fc339813d0da2)) (q (w 0x1abc2a2879f0f2a 0xa7c29c8b410cfa 0x14fc0b0817701b6 0x175c41340ef803e) (w 0x21942e8825b0da6 0xa7424785fb0486 0xcec14a8401036e 0x5845a0817701de))) (q (q (w 0x37c09e853f0a72 0x7c3ca80db053e 0x209c2af85d681df 0xcec43285d10142) (w 0x1e5414a829d01be 0x1ca403c80608233 0x25ca0b0c79f00a2 0x5d408c81610aa2)) (q (w 0x1444074817902ee 0x58c0ae85330a7a 0x7c3ca80ef0096 0x7e23f80db027a) (w 0x2102077c39d0461 0x1e4178411990ca 0x1d84507819282bb 0x58e56287f882c3)))) (q (q (q (w 0x1a2a0bac2110245 0xa1435581e305be 0x5de32a86a7130e 0x28d20bcc6710831) (w 0x5cc0bb42518892 0x347a16fc5590aae 0xea2200c63f0202 0x123a164c30b0592)) (q (w 0x86c3e943a98802 0xf5447d82f68437 0x147435c429f853e 0x1a9405d8d7485ef) (w 0x100604280a7013a 0x2e4a23fc95105c5 0x11fc200807b0506 0xc2141c2e30132))) (q (q (w 0xc603180670266 0x1b2031c0c50e49 0x3140d5406780f6 0x19c04c8085001a) (w 0x27ac35240678506 0x1ec03880850176 0x2ec1888d0c8267 0x21407380e501c6)) (q (w 0x28620d5c071199e 0x19cc30a85890a76 0x36c404387d304c6 0x102c24a88fb09b2) (w 0xe141c581ab07d6 0x1ec0388133071e 0x4ce0338283010a 0x2c1c281490615))))))) (q (q (q (q (q (q (w 0x6ae14180670266 0x10440a480470061 0x2c04284df093e 0xa0c03381330356) (w 0x1c0c13a88e68063 0x19e10b82e6808f 0x12c3398d750202 0x2144b985450a82)) (q (w 0x35d40ef87a68267 0x1e7c0678653013a 0x26404389730266 0x80a067c04b010a) (w 0x85c32c863f076e 0x33c03d8325091e 0x254404c8973003e 0x1d82067c087010a))) (q (q (w 0xfac50987510bc2 0x84401885c11232 0x52629285988267 0x90a0d5c0771a5d) (w 0x17ac163813f03fa 0x85410982750772 0x6ac3c142838c62 0x120c2bd80c30357)) (q (w 0x163c0f0812c858f 0x17620f0c3ef0df2 0x12a009c0110026 0x13cc076415382a6) (w 0x10e2076c36710ea 0x40422d8205036e 0x946128843c85c7 0x261a173c25912b5)))) (q (q (q (w 0x11943bd431184b2 0xe1610b8396864b 0x16d44b6893d0e59 0x21342f0889c8717) (w 0x229c17f8b00876f 0xfd45e4890f10aa 0x102e1b885ae8803 0x8c2208c97b02a9)) (q (w 0x110c3fe4439916e 0xd4223fc7f50fe2 0xd9423b448984b6 0x21dc45588a1114e) (w 0x11942cd449390aa 0x2fd444f8854892b 0x12ac1f086b6895f 0x12ae3c3889687c3))) (q (q (w 0xeba25ec34f0ccd 0x63c31443af844a 0x14ec05b44bf8abe 0x6a41ba843a8983) (w 0x10ee2378ae886eb 0x205c36b84311011 0xd940bb85588863 0x130e2a1804a82ef)) (q (w 0x1552268cb6317a1 0x1db2269c4b70972 0x191440b44898912 0xc44370817689ab) (w 0xac419741778caa 0x1fe412d845f06a2 0x12bc45542b18eda 0x12e44674311913e))))) (q (q (q (q (w 0x361446644af896e 0xe4c0a382ab05f2 0x1366250814a8557 0x1ee226fc4a309dd) (w 0x1c7a271c0d10de2 0x10341c183331572 0x18dc434433388ba 0x21a465089b289d7)) (q (w 0xd4e1a9890a89db 0x20443b819510a9 0x13f6276887e89e3 0xade227825b056d) (w 0x1b841ff840307c5 0x2aec1ff83e289ff 0x12bc1b285e117ea 0x70c10c820087c7))) (q (q (w 0x16d449687f50403 0x141c60586788a23 0x1b7437d85910482 0x26fc12b82590be6) (w 0x5c4283451f8b6a 0x47c20e41718286 0xd44091851f024e 0xc643ae411f894a)) (q (w 0x27ba093c8310f02 0x162432d441d867a 0x145c28c85d507ba 0x2fdc04980e108de) (w 0x1d643a1875d049a 0x141e3af876100e2 0x364216bc2d70831 0xc7c04582ad14de)))) (q (q (q (w 0x1174192408b88de 0x1a7c22784bc864b 0x1bec1e044bd8f5e 0xc7c39b45238be6) (w 0xf32295c87d0eba 0x28d2297c761044a 0xfac3e9453987d6 0x178427f86a08a87)) (q (w 0x97c43b44ff8da2 0xfe415e454b9142 0x1d2a15ec0310bfa 0xfe64008725063e) (w 0xd743e982790ab1 0x11bc4f7849d07d6 0x167405a427989ba 0xa160d382848a9b))) (q (q (w 0xa122a7ca171005 0x9ac1b34285842a 0xa8c07641498292 0x42e116810a84d7) (w 0x14fe432853f0d8d 0xeb42b882a306ed 0x15464af85b886ef 0xa8e1d685710546)) (q (w 0x84412a82af12cd 0x6b21d6c63b0e26 0x155e252811f02e2 0x1b4437082df0c51) (w 0x17dc1c98b3a85bf 0x136c09942cf859e 0x1ec44eb84cf042e 0x1af449680d101ae)))))) (q (q (q (q (q (w 0x155c23e40d18b6a 0x286459c85ca899f 0x15d42bc85890726 0x15660a387828aaf) (w 0x21522b2c5870e21 0x11c43a5456d9b72 0x127453783908adf 0xb1e163887e8af7)) (q (w 0x102a06bc0d707c1 0xafc1ec43e18806 0x13840e281bb00be 0x4044a182051236) (w 0x1f8c40787931016 0x16d435e892d1022 0x201c12f88028807 0xb96172840b901e))) (q (q (w 0x4043a58105102d 0x1d2c10d88168afb 0x180210dc80f1026 0x2532000c0570002) (w 0x1514025458187d6 0x161e03d8d548a8b 0x123c2fd81bd0491 0x9241c4841e8493)) (q (w 0x23dc285851b060a 0x290436787f10a5a 0x21447043058fea 0x4ee03d813a8713) (w 0x2fd415c84af0611 0xc261f983ed06ca 0x24a1f6c0770ce5 0xf8400a441f84be)))) (q (q (q (w 0x129426e844d0896 0x2124422885110aa 0x562da86bd109a 0xb562d182d50aa1) (w 0x162430384d10749 0xa6c34386f705aa 0x19bc16782d3082e 0x153c5fa83eb077e)) (q (w 0x202c409850312ca 0x26fc3d789230d0a 0xf5452086cf0b6a 0xc0c009843885ab) (w 0x2c045fa83f3098e 0x203c40989650572 0x1ebc49186851016 0xc0e2da86bd051a))) (q (q (w 0xe962f083a70ccd 0x18f21d3c3c302a9 0x132c0a543c383aa 0x123a082c193020a) (w 0xc7c5e644179a2a 0xff423844399002 0x11c650789de889b 0x18fc4b58cc11a3d)) (q (w 0xfac52444c7891e 0x13461ce83db0997 0x155a10dcc150435 0xfac1c545578386) (w 0x205c6a188028b17 0x28a2c9c813101e 0xafc6a480d7028a 0x13744d68ced0156))))) (q (q (q (q (w 0x4040e085b50d7a 0xba46b9848f0c7e 0x51628b8aee8157 0x205a2cbc6911005) (w 0x24c2b7cc150ade 0x57e0c5815e8b5b 0x12a2a3c18b0a8d 0x44c02545b18dbe)) (q (w 0x16ce0c58ae48227 0x12a0ecc18b03b1 0x62c57e45b798d2 0x436086804a8b73) (w 0x1f52193c18b064d 0x62c36a45bf8316 0x886110804a8b8f 0x12a0adc15b0095))) (q (q (w 0x170c02540098012 0x62e0c584528b87 0x12a085c10b0095 0xc42fe404b8a7e) (w 0x14fe656834688a7 0x204a2e6c0a707d9 0x1dc49b44038806 0x13cc2a685bc8ba7)) (q (w 0x9c603782708a9b 0x13fe022845309fd 0x202440780451025 0x70c10c812c8bab) (w 0x176e08082048baf 0x204c2a784ff1005 0x8644058809101e 0x13fe29e85010bae)))) (q (q (q (w 0x17760fd816b0d19 0x114c0c3809d0a95 0x21543d786930bba 0x13fe299853d09fe) (w 0x17543e98587002d 0x205c409880f1012 0x148a2eac1fb0dae 0x1bfc0d381a304ae)) (q (w 0x864368864506a2 0x62a0d3c8c10347 0x148e10c81fb0e1e 0x1bdc2c783bd07b5) (w 0x96412b858f8c32 0x11427483630f62 0x62c022c4b707ea 0x52c24686930caa))) (q (q (w 0x69a2eec7af0da2 0x5aa0d3c7a910f2 0x1a3429e85df83f6 0x7ec2ee85d48bc7) (w 0x178c22983f50432 0x28e22eec4ff0d1a 0x220442388c10572 0x114c10c85dd10fa)) (q (w 0x1776346853d0bc6 0x1af40e080d708b5 0x14c24785b50c7e 0x32dc2ef845300aa) (w 0x177440b88551142 0x14040fd853d0d1a 0xa0a06bc53309fe 0x33c6d342838382)))))))) (q (q (q (q (q (q (q (w 0x86420b880e89ff 0x105e10c84168bbb 0x14e64f7846f0a71 0x1c3c1e645df8432) (w 0x35c29985df0432 0x2ec29545df8d1a 0x2e42c9452b817e 0x1af40e185ad1002)) (q (w 0x150c3b045e38b6a 0x179605c80c10a87 0x2ac185831f0a85 0x1af40fd85e50b26) (w 0x123c31f81e50b6a 0x4040ff85e30676 0x114c018850103f6 0x864247863f0bbe))) (q (q (w 0x26422a1c0d70d1a 0x27bc23785cf07d6 0x14ac1b1878104aa 0x8642a18831113a) (w 0x177c24186d10caa 0x14ae299868d01ae 0x165a2a1c3eb0615 0x164e2298031182a)) (q (w 0x18fc3a8856d0209 0x4163d78693091e 0x27ac1f282ad0e7d 0x48c3c482550352) (w 0x195442087ad06a2 0x2e438b43e58da2 0x22c055459782d6 0x145c53a860501e6)))) (q (q (q (w 0x27ac237835d11b2 0x165c229818713de 0x14040fd868d033e 0x2284420881701ae) (w 0x1b4437086551156 0x257a055c5330a56 0x35e2e085bd1712 0x863fd80210689)) (q (w 0x3ce0a482a300dd 0x52622482550e11 0x203c47f803502a1 0x1ec469341518f26) (w 0x5440e182590bb6 0x1c4c142863b03c6 0x18c43688655033e 0x16d44df848f0c7e))) (q (q (w 0x8441bd87088547 0xd16389863b04aa 0xdee25d84b50ae9 0x54436d80d10c2d) (w 0x12e40b9832d1162 0x4cc26d84fb0aaa 0x18c436886e103f6 0x3460f1819f091e)) (q (w 0x12dc4438ced1091 0x18ec06880170546 0x7ec5038713050a 0x1af436886550b46) (w 0x58c10240d18b6a 0x18fc0fd80d1124e 0x149435640d1891e 0x4ce389834504aa))))) (q (q (q (q (w 0x4cc0b1c4711139 0xcec25180f3002e 0x7ec29e80d1012a 0x1a342da86bd0a02) (w 0x3e469340d18156 0x70c12c89d704ae 0xd8c669880f0f62 0x90c09f8d268267)) (q (w 0xfac108839682e7 0xd1622988750d9a 0x200c53e81451601 0x23fc09e8d1f1012) (w 0x5160cf84b10202 0x9d410a821302e5 0x1ec444381c30266 0x168c2808145101e))) (q (q (w 0x275a0a2c4530156 0x5ce49388510506 0x5143dc888f1026 0x1b44370865503f6) (w 0x123c2fd863f0c62 0x16d44df87af0d0a 0x51629e80d10d1a 0xd40e080cb0001)) (q (w 0x200c423879d057e 0x40422d89df11fe 0x1af4247863f0c62 0xaa2141c4530b6a) (w 0x145c01085990852 0x21340648a7d0602 0x67c141887d005e 0x128c19d86d10dc2)))) (q (q (q (w 0x58c05581fb012a 0x14f40a280950946 0x16d435e80d108a6 0x8605581fb0d1a) (w 0x1c4c142821302a1 0x202c4098097033e 0x123c31886d10caa 0x51620980d681a3)) (q (w 0x26fc1bd85a30545 0x249c10241518b6a 0x7ec06881c302a2 0x1a34247863f0a02) (w 0x8443e640d18156 0xa946698bcd055a 0x84400880f0672 0x2ac346848f0c7e))) (q (q (w 0x4fc2ed8d2682a3 0x854109824301a6 0x70c1bd813304ea 0x4cc3dc81728267) (w 0x5440e1837b0a7a 0x168c28081fb01a2 0x17ec31f86d10caa 0x1a342da89bf091e)) (q (w 0xbb415240d18156 0x255c11980f110ea 0x8406885710676 0x812010c0ab03f6) (w 0x2ae080848f0c7e 0x60a068c393088d 0x1c92078c9a50ba6 0x1dbc21380bf19ba)))))) (q (q (q (q (q (w 0x14cc010413f822e 0x96407e85f28043 0x85c34e862513ae 0x18fc368865503b6) (w 0x16d44df837b091e 0x116c40140fd8386 0xac24d4151901e 0x2f4a0b1c33d063e)) (q (w 0x14ec01041738062 0x76e39a87788043 0x13620b1c41d02c5 0x1ee45e4819904ae) (w 0x86431d864506a2 0x15ac16e814a840b 0x18ec10288811792 0x81610c81fb002e))) (q (q (w 0x170210ac1c10771 0xf32121c2a70a9a 0x67c2aa4283819e 0x8445a486068547) (w 0x204c403863b073a 0x153c0cf82de854f 0xafe3c988131006 0x1c4c142821302fd)) (q (w 0x22409f417f8c76 0xb5400b40899002 0x20440fd88030606 0x17542a288090042) (w 0x213c1f1889a827f 0x1a9c43f88a3114e 0x5a16ac6d10dc2 0x155a09dc13b0622)))) (q (q (q (w 0x228216ec5b5137e 0x4ec0d242ed8a22 0x129416e844908ca 0x19540fd82d505da) (w 0x4fc2a286d10d4e 0x2743c141a58042 0x5c06b82110f5a 0x226c35583eb0612)) (q (w 0x195443f88a3109e 0x1a1436886e10d4e 0x10cc2da89bf0f5e 0x16440f38c7e8607) (w 0xb2c16d83ef0df2 0xef42248667087a 0x18fc2bc857505ba 0xdec52086cf091e))) (q (q (w 0x168c2da89bf0386 0x85c2e6875c83cf 0x79e0f384a511ce 0x9f43158213123d) (w 0x10d416e8465064a 0xc0c0f387a91102 0x19540fd81a50b46 0x26fc0e1837b0da2)) (q (w 0x4fc2a280210b6a 0x102415a80dc834b 0x239c2d3821710ee 0x1a9c00a86ab06ca) (w 0x15e41de837b0da2 0x70c2da89bf0aea 0x129452086cf0cde 0x124a00ac1fb05da))))) (q (q (q (q (w 0x23aa00ac01502fa 0x13942c68abb02e2 0x54455847d10a2 0x1b44353813b0cde) (w 0xef452086cf0d7a 0xbb425285750af2 0x70c2da89bf03f6 0x544be88e6802b)) (q (w 0x1d7a00ac1fb05aa 0x21c407e81dd0356 0x1ed4451884f1136 0x26fc0e1837b10fe) (w 0x33c3ba40fd8b6a 0xeac3ce884503ba 0x5c62da89bf06f6 0x16441f983ef0df1))) (q (q (w 0x239c2a88213002e 0x1aac5fa83eb0cde 0xe4c1de858902e2 0x7ec25285790aea) (w 0x290436786d10d4e 0x16d44df81c306f6 0x112c16b41718b46 0x2fd4338881501ba)) (q (w 0x5dc437821306ca 0x1ec447383b7109a 0xdec36886a702e2 0x168c2da89bf0386) (w 0x133c44e417181fa 0x290436786bd0f72 0x16d44df81c306f6 0x239c509855082ef)))) (q (q (q (w 0x15d400b83930b12 0x21a421a89810af2 0x3f40bb817110fa 0x15140d280150b46) (w 0x842da89bf03f6 0x3c200ac13f0386 0xcca00ac015008e 0x227207ec0150042)) (q (w 0xf5c3c1413f87a2 0xd40a641718ebe 0x15e42ba83bd0746 0x146c2d585b5137e) (w 0x1b3c17f85050a32 0xd45d2414d9482 0x141428d814d0376 0x151440185ab05fe))) (q (q (w 0x203c4058a410d9e 0x3f440388110a06 0x1b4432a8813050a 0x104c2a840358042) (w 0x262c12a80b6829b 0x274c2b383510312 0x20d4368865503f6 0x8440c440b78042)) (q (w 0x8420980d713de 0x35c12f801681af 0x213c44d8871016e 0x70c3d7869303f6) (w 0x2de01085b5137e 0x186437b85d70b21 0x1b4432a828506f6 0x70c2da89bf094a))))))) (q (q (q (q (w 0x1e7206bc25904ae 0x62606987a50b56 0xbb40c480d70e05 0x35e52086cf03f6) (w 0x84452984db1251 0x260415c88e7099a 0x16240a680170756 0x12942bc85750726)) (q (w 0x16d44df86bd03f6 0x11242e4414d8386 0x5c213849b1346 0x84410b81450eba) (w 0x534473884d10de 0x26fc0fd80b701ae 0xd42a281c30b6a 0x2de010801501fa))) (q (q (w 0x2dc451820102ed 0xd4010848f0c7e 0x22405c856e806b 0x2de22980311002) (w 0xccc2a2804705c9 0xd422980150042 0x18640e2895c802b 0x5a4009803587b2)) (q (w 0x138449f82130de2 0x204c04b810109ba 0x203c28189431022 0x19540fd87931016) (w 0x1af424786310da2 0x5401085b5137e 0x70c055889a81af 0x25ac010801501ae)))) (q (q (w 0x100a055c01501ae 0x35e00a802103f6 0x226c099821919a5 0x18fc36886551146) (w 0x16d44df848f0bf6 0x114c06b80150042 0x114c06b896b0156 0x130c00ac0150156)) (w 0x157 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2877845207782699122694),(1,1728719),(2,6899906536868590977159),(4,810745249437671470),(6,79174099320848),(9,63229100089351),(10,1080990366889304119),(11,14362787926),(12,2089335806503787954654320777248801),(14,1121499123834781831),(15,11476746374),(16,15772106807),(17,995415378645115086),(18,131956093272176),(20,132503701987442),(21,995381289220464673),(22,107212048482320),(23,1035951070067343393),(24,1761313),(26,276877832720684736982283334288412518613609320615788550),(31,16174653495),(32,9187496483181703692402),(33,1032474637155697984122497769489),(34,31243165930259699290330250365347645772255172427823),(35,63225878470689),(36,121506236358689),(37,1121522765146243118),(39,123707273224246),(46,3948013102775342137361),(47,2332742054721878693805620354924578),(48,6494010602255776055430),(49,837748699420696601),(51,3691298841),(54,85772108693537),(55,995415378846400626),(56,123709487775768),(58,65289816507438526236926088),(63,1540279456911474758),(64,1035928528602734689),(68,9187491972435451265057),(69,9150598487037348913297),(71,123709756219537),(72,6125901788082387373775800200724527),(73,14362820694),(74,1121525514999611506),(75,8855274856800871374880),(79,123707608981677),(80,9150666050926625734753),(81,69520835506133846121111594),(85,1080966172868272174),(88,614085967374930066595136536608),(89,986406528108871734),(90,116561924391106),(91,68009715143102163333865505),(92,123708951249049),(94,119309226369078),(96,123709555335362),(99,123709890822338),(103,15034146973),(104,120960977551443),(108,106663836205190),(109,106664104640646),(110,481935193277063238),(111,15234842758),(112,14905419600110310195234),(113,106663970422918),(114,106664238858374),(115,106664775729286),(117,517967839459205205),(118,9187519000632299634802),(119,63228026216518),(120,123157785034785),(121,75264303276671435235934322),(122,98967590625448),(130,5030547658945445563152518718357559),(131,1121528813467484317),(132,411078048925814595148352666896638757109794),(133,9187316318854703898670),(134,792727004248072238),(137,873799495061684270),(138,1040438178900009098),(139,837755302798901281),(140,1017928977593860210),(141,7748177509190992330807),(143,492748808054210104164368166965532556541984),(144,1612345298024603689),(145,3758489632),(147,8892366595144202551320),(150,3758546994),(154,12986944724889504055321),(156,136903694557298),(157,871584749913088817503706775584),(159,8855491124144945102947),(164,136896848830525),(165,66527433523256),(167,2332724719933924086383570313297926),(168,7261672152791911627048988138987567),(169,102815948431406),(170,8855446074959027961910),(171,14315123814493904920648),(173,873801143523786798),(174,107214665908257),(175,1053936882281431087),(176,846823530906807084782120206423),(177,8670983131222544113697),(181,74962256289203565623631904),(183,386577386038335467288713041540026365902877),(184,96722699348041941914181687),(185,8043618185734083772449),(186,12415533088),(188,279804675123381625397363220514),(190,4464621025927757226016),(191,276896101546914127460986777041680348085014395391066144),(192,74962256262181963698995232),(193,1008908581581832225),(194,136903963025522),(195,136349911810081),(197,8855473083357954768943),(198,25841274978329),(200,1558308699163549783),(201,1540297598853234713),(202,12765664871794137030735),(209,2454453846526800965273302199451680),(211,41210733378174943756475840768017621024),(214,4126125166018348756271647798104106132606124066),(215,1116992773346951200),(216,6641602578040793202721),(218,1121495274805854322),(223,121503216263247),(224,1396148323769171987),(228,282280554095039643588122443794),(229,53332421509149),(230,842273747646120104),(231,9187496482082192269426),(232,856725237389638863760793460790),(233,12550856818),(234,102266796671155),(235,100067639189619),(236,569508639911113083534466506799),(237,981870490338148385),(238,34155844189827211689476125),(239,247617327665864945762736291865),(240,289712427268365160154757791799),(242,11437526317883374034969),(248,8265105228602035347534),(249,1085491219483205826),(250,32438747373585),(251,15052993577442018517068),(258,41210936202299088056690977463641432096),(259,544961395582771217),(261,100066094956598),(262,65894057930196371574030368),(263,1121499123901980838),(266,963211045229897293896406581282),(269,614090803521191640591881420855),(270,856725236946610734828823994455),(272,1013412732106334254),(277,1441218405239021600),(280,5839142982),(281,1121520016837673154),(283,12987503185538090393632),(284,1121514518809747513),(285,1441182120482643985),(286,1116999372497830022),(289,9187518992384485949593),(290,8486322008206566809616),(292,63225878454314),(293,1585320401323098144),(294,702645112874147868),(296,544988887131815968),(302,4243215057748501389391),(303,12618090917005437362255),(305,12214255649),(306,247606446115881701997610811420),(308,1099008066551611586),(309,9187519000632232525938),(310,103915124400186),(311,3991996744684384869592982791661288652735299618),(312,72846082648517507167043698),(313,8301971695151690416152),(316,111229477146510722905989153),(317,9187519003930834518130),(318,96722330548270654896406560),(319,175925887434800),(320,175925887434784),(321,72543814286598954344185888),(323,75264524583557124222107762),(324,9187320822454533054599),(325,75263934296753965173850257),(326,1612415116274950179),(327,120958494335091),(332,616564869989672049215032983666),(333,1805998431794724936),(335,123709488128120),(337,1657386792527921199),(338,136904298856642),(339,338961118999187083209317991987273816989728),(340,121509458231453),(341,7342774554712560525434155413495855),(342,1013426478418247825),(343,9187352350401508909170),(344,41210936204776784217576136015568355360),(347,3579078218551633723421),(349,4026990640),(350,544997682620997665),(351,4868288392392064768499037862486048),(352,9150593952648576835612),(353,98531328466168114862940166),(354,1121520016233611421),(355,128657893703713),(356,123709488119953),(358,15101141149),(359,61481845719324408449308839558192717922),(360,1085466478256726161),(364,265738219356995617),(367,2434168957718266375670545084858400),(368,1080987066341130273),(369,886458763679773548575596142639),(371,3367551376800415157656411500290138221190660130),(372,1080977169931173935),(373,1013431425616593053),(376,107212853936161),(378,8043744285425212391538),(379,69521499588894111385903146),(384,123155503128600),(386,2609500278247919831964112394942857018977108007),(387,2211005499581924213504224828604426),(389,123709555228817),(390,121509995208902),(391,1657386792259280913),(393,9187541518080613662834),(394,1013430876666085521),(395,132506252411074),(396,1085491218274820249),(397,995415378242396298),(398,9187397389696317464690),(399,123708078497937),(400,124257096343666),(401,954878033860771985),(403,1080943079433035808),(407,136351656902713),(408,1080966175620202557),(409,128657961738355),(410,34155991763778153507840032),(411,1058460825155879027),(412,136904298848450),(413,107214867447922),(415,8892344073855115616460),(418,1121523858214936609),(419,190221686366282),(421,9187496483181905231986),(423,1558296054712639567),(424,4026990624),(425,579425459663894030720105799722),(426,4021732510230953451554),(427,30789479899153),(428,1121520015294005401),(431,5030631862445970836595770831593519),(433,1441214007192518703),(435,136903963377778),(438,12987052816778589241376),(439,9187496483181502464114),(441,990858444313722905),(442,15200662114420499152913),(443,75264524588060723849478258),(444,1121520015293784209),(445,203417369485362),(446,1085491219952844953),(447,8634089651325086744690),(449,16175079643),(450,9186992007449227485209),(451,1121528813467689154),(452,14429536310),(453,8486484171882576412759),(454,136904298741905),(458,75263786718297224906211442),(461,103372308143979643743690822),(466,75259838637619561479397408),(467,74962256262181967859818550),(468,517970585956311087),(470,5050830081242560130144087566573600),(471,1441218405171699737),(472,72543592885088743304986653),(473,9150666024530091565088),(474,74962256181103973447884832),(476,1751943688910815250),(480,113652751966364216383176756),(481,9187496464489939107954),(484,120409006989370),(485,8486511197880870289497),(486,8855274910680699306016),(487,871582331471189790192002891855),(489,871582331471207838678326116464),(493,188022394642514),(494,14942407690241203429452),(495,188022327492678),(496,544997683828957216),(498,614086265990633989415222312992),(499,30226576990133590396829724),(500,114363101438023),(502,126454105981030),(503,1824012830304206920),(508,1013412174632255504),(512,3724562048144186147649983250289886297890431063),(514,16174833742),(516,297135835857889432578000748568),(517,846820508149536209131449016378),(518,15101288643),(519,62480652945560966867165760774480781391),(520,74962256262186367517638710),(522,12683968544),(523,66527366144047),(524,1837523629186318408),(525,247613398103517339262421909510),(527,103371053621247101647937615),(528,75264635300050911911919730),(530,299613227610234533879222730786),(533,52174227224088951577941800193437548550),(534,247605841542286926641138581510),(536,614085966194455548264196816928),(538,8634112177563386011744),(539,190221619183690),(540,8301962676957386063919),(541,123708950945937),(542,53332488683552),(543,15052993577442286829597),(545,299615948062349129859136684064),(546,279804675603033005058632851490),(550,544998782669348889),(553,704545),(554,131955825270896),(555,12012945463),(556,1116978479695863836),(559,9150404794864540024864),(560,871582331471045670604538036256),(564,9187514500331140137155),(565,114905475416096),(566,2434168957717639150332246824861728),(569,131951664119920),(571,3948067152569081397327),(572,66524144877593),(573,4868332964280395761704454691864623),(575,5030607089134016699139895255810080),(576,981870490875019297),(579,13087146062),(580,6715317436811498143776),(581,103372345069028727178813531),(582,66528238829624),(583,432),(584,9150666053128802877545),(585,5030631863655118179298559530901591),(586,120408671232114),(588,104580385368306145383096399),(592,277330306866150144393750085666),(595,194620672491619),(596,194621209362531),(597,206724829847640),(598,190230343409738),(599,1657386792058101839),(601,123155772538913),(606,436899196935864349),(607,270248416389627933),(608,72544072586056385699225745),(609,1892398),(611,8634112117636243841071),(612,702637417165496353),(613,1013373144184594519),(616,1540354775337099351),(617,202317723639856),(618,9150422761980157100064),(619,424),(623,134152364900451),(625,1360219032015683619),(629,8634085152673193787484),(630,856722215075089790353680367703),(631,134155586650226),(632,470992006551942178788814920042119070228567),(637,62129386946608),(638,856725237611053849034976133207),(639,9150593969141586796602),(641,8634112156672665083962),(643,18481258879818219182503794710919461638424821970204058009698328),(647,75264487699076176057335889),(649,4169432579003828789280),(654,8486511180284925698087),(655,492748808054210104164257477494990757494818),(656,134155586912370),(657,8855473049819024842784),(662,8634112154473641828406),(663,72542412068318283310170144),(664,72544293987523164351414387),(668,1013396235941773344),(671,856722215074864623018507460682),(673,123708078432345),(674,1695790),(675,1080992568866095151),(677,846825948758500339643409162319),(681,6973707030560253460595),(684,8633778820476687441948),(687,3959767069),(688,4464621025927287398432),(689,1974318),(690,1121513417552896114),(691,96723216208173269390852128),(693,544988887064903712),(694,9150512885652033036366),(696,16712114290),(699,70730646931578211273465906),(701,8855450586256848289936),(702,767597784620625276638343913519),(703,1693419987324829752),(704,121510598287392),(705,59487983428382150590640564383324520527),(706,30789479956497),(707,9150553436740913930298),(709,8486484177935997493335),(711,56826870144009336161653220792470929442),(713,74961001712418477654360097),(714,1017928977057505394),(716,136905037152370),(717,120958427046002),(719,129757473316978),(720,1080992568530608242),(724,62126433763345),(725,109412029908202684592807978),(726,74961296860323657812492343),(727,53332220182560),(728,1859630),(729,8486331036855090610223),(730,420),(731,56826413437437686773530670),(732,8633923006042299793455),(735,1080943079164600352),(737,14429937710),(739,70729835063185730029289519),(740,481935743771099215),(746,74962256289213461496807479),(748,517972787932479526),(750,8486340009961430900783),(752,508960090113040416),(757,14315123789751604543522),(759,8117553798412569755763),(761,15089887040847405711394),(764,9003029041347177382002),(765,3547451),(767,3186959),(769,3318031),(770,1117022464725688435),(772,1117025213504659571),(773,124259378307186),(775,3514653),(779,14647165183078376472610),(782,3187043),(784,75264635291046463315312792),(785,100066095317046),(786,1441184319908610073),(787,8338914727845095194738),(788,4026925088),(789,32438814507037),(791,9187496482084272898162),(792,3547439),(793,1396182408629731366),(797,62126165450784),(798,136904365719666),(799,3547447),(800,614054529363309102598229131288),(801,3350841),(802,66524144861216),(804,91277847448039477437923375),(807,9003020034147788226716),(809,9262121061),(811,1121528812863414441),(812,53330005327897),(815,3547457),(816,4027015218),(819,53332488618016),(823,1630361895557636173),(824,15089945614031377539106),(825,126453099315302),(828,58830449360938),(830,131950657454192),(834,3514703),(838,1925166),(840,56630755123279),(841,3514711),(843,11585037196439035723823),(844,100615784054812),(846,32989040082969),(847,3514715),(849,481918149437308975),(850,85771169087516),(852,517972787932512298),(853,12987016787981637378080),(854,136905036890226),(855,128652122570858),(860,26391433527334),(861,465522895143708307142464802077541291606022),(862,3449191),(863,53332421484576),(867,15705358563),(870,136904768422002),(871,3416427),(872,413),(875,1116994974383554617),(876,1121511768487010418),(881,4027015210),(882,34156139337725794039750688),(883,53330273763357),(886,1121528264315601077),(887,9150233609146070204432),(888,1360149213027319846),(894,1062978718233084019),(896,508960090381549647),(897,63225945612343),(900,136903963148402),(901,136903694680178),(903,544997681010171936),(905,62126433886240),(907,11807033199947459985440),(911,15101288656),(912,36574175471412439178207279),(926,1017933376915914866),(930,83572145831960),(931,1121525515335155826),(949,1072111691360620170398830813226),(968,102816552108086),(973,34760565381070958293868591),(975,113258959781966),(979,119856029548634),(981,123154564431968),(982,1441184320109936669),(983,428),(987,8855446079355061403737),(989,74962256289166179007397944),(990,103371644007129452095668311),(993,136348703965304),(995,123708951314577),(997,1099010266178748593),(998,136904298897592),(1000,1666451723256750181),(1001,544997684231733304),(1004,75264487744117670493724786),(1006,1117025213437550707),(1013,4543636121564092401994488598618144),(1065,6936818044912748806259),(1070,62126366629905),(1074,136904365981810),(1075,6174761042),(1089,1121528813467705458),(1092,134702389682291),(1103,12987052816778924843040),(1116,103371644061172647422779471),(1118,931005871798895180185370263648),(1119,4169450593402606714912),(1120,9150621011627119288416),(1121,136351992299640),(1123,9150666047626010296409),(1126,58827831918639),(1128,106664239014022),(1129,58827899101231),(1130,12483747926),(1132,1657386792527724591),(1134,8338910223695779127410),(1135,544997684231667760),(1136,118206762106934),(1137,113643491678320666228826199),(1139,63225878478903),(1140,70729761325728686972256298),(1142,3481959),(1144,14315123789751940145186),(1146,1121528264047395029),(1147,517973337956999210),(1148,100611823771676),(1151,11142297321521979711530),(1152,1441214006924009504),(1153,8855419025868775497821),(1154,1540287703248683087),(1156,1116978477548412987),(1158,113813011087441),(1160,106664641511558),(1162,16375980203),(1166,123709018415257),(1168,117657006293078),(1169,3514721),(1170,34155733468823775514845216),(1174,3449143),(1175,1121528264047124661),(1176,8855364982672240377944),(1178,12281151512),(1179,102265118572602),(1182,63228026224727),(1183,1441214007192444960),(1188,15200626076826045120544),(1189,3481903),(1194,67707889516590669651984416),(1195,134156191015117),(1196,9150688561780017922200),(1197,411078048925822023393198867443441444667426),(1203,927827290380279867),(1205,517972784979566639),(1206,3449175),(1207,3383639),(1210,106664977424541),(1213,9150593984536427307062),(1216,111829881547431942942285874),(1218,13429720619805338624043),(1219,175925887369248),(1220,12550455386),(1222,132505916629165),(1225,8302030243598126940214),(1227,9187564039927108223160),(1228,1099003118413635752),(1229,7748434218219788238904),(1230,121510599196879),(1233,8486484121853924925523),(1234,1008908581313396769),(1236,1035930179346415677),(1240,1116994972370288697),(1241,1558308699096408138),(1244,3481969),(1247,3449203),(1248,8486484158686758821927),(1249,1117024661197946937),(1250,109411956121223638827786285),(1252,1080947483117223969),(1253,109411734719758510718410799),(1255,9150404814659709632569),(1268,5030631862445306618670890688569376),(1269,15101198493),(1271,15101264029),(1272,136352528539703),(1277,3481963),(1281,109411771653779054783848495),(1283,11806425144171730042905),(1285,1116992772810154000),(1286,12618036865563303231567),(1287,8855473096552094556231),(1292,1099010266179010764),(1294,131951059410991),(1299,7626800098753644282063944331755574),(1303,63228093358167),(1306,990858444381028384),(1307,132506252443793),(1309,8634004010904221769771),(1310,136903694032953),(1312,416),(1314,121510666354899),(1321,981868287690743863),(1328,1080981022584717456),(1329,1117016417008984216),(1331,100617260679225),(1335,15101296841),(1338,15839469781),(1345,14765433011),(1350,111230030769542853118722102),(1358,2028466291749516060052333485178886),(1371,34156139337732942140399648),(1373,12987052816778052313120),(1375,282280555164959807612756787240),(1396,123709823770769),(1397,13208413754460270772294),(1398,36574175471422334782791712),(1403,9187577558973266985127),(1408,100949475365906288218857546),(1416,15235211402),(1418,1558304301117038671),(1420,112443752355270242096283730),(1431,136904298832025),(1433,1950117466550525999),(1438,8633913996085943459883),(1441,123160000249952),(1449,66498742345067553988214924),(1458,1540279456911450119),(1477,136349979033720),(1482,134156593627341),(1483,136348435415068),(1485,129207381745837),(1486,136903963140277),(1491,9187546023329575608521),(1495,119861331804371),(1497,12282052694),(1502,123154295685178),(1508,9150666047630171045977),(1510,927843787483856943),(1514,1013422628717961364),(1515,819734302320672815),(1516,981897978128842799),(1517,684626313499500568),(1519,1974499),(1523,1099010266178748588),(1526,14832812243),(1530,12987016787981905813536),(1535,136905036882101),(1543,13355929156955920621615),(1546,9150548933144977547322),(1547,9150548930945954291766),(1548,9150269683578593550423),(1549,873799495061684358),(1550,1117015863091470423),(1552,1117015867252736089),(1554,7896134288640320413774),(1557,8634085116382599127127),(1564,977395481838755980),(1565,8855364996965891448886),(1569,1008925627905581208),(1570,8634067138824709456076),(1576,981899631557959818),(1577,15100256337),(1578,114358941212808),(1584,13355924648408021327914),(1596,12618117945200271351833),(1598,136903225057464),(1606,12282052632),(1607,810742502202212376),(1609,927840490828922958),(1610,8486430115490425069607),(1611,927820697337643055),(1617,837748700830187567),(1622,8265123215511814979677),(1627,9150620988537844391975),(1638,6863017558368784269427),(1641,1396172513092231215),(1646,123709555335313),(1654,108202698242195238399959087),(1655,13872496536165609562167),(1659,13208332681419566997542),(1671,1121530463137374361),(1673,132506252411025),(1686,539769061058762446553242501160),(1693,108203104088588605979025455),(1698,9150639005135377129515),(1699,8855491099955487432747),(1701,75264635291042613279785112),(1702,75263897376229374704394392),(1703,1080947480969617441),(1706,9150422813660022513722),(1718,8634085150470546735193),(1719,7896044216647773003834),(1721,1117005966950203439),(1723,13087727702),(1726,1117015867252990041),(1727,15906685155),(1733,123155839500384),(1734,123154295685148),(1736,9150598488137800417432),(1737,614090803336724210853124178064),(1740,1040438178900009117),(1745,8486466127797655748697),(1746,136354140184696),(1747,9150593984536695742522),(1750,36574175471422334178689049),(1751,4868347803238745226942922807959584),(1754,131950724382748),(1758,131953945788528),(1760,12550455324),(1761,102813330579489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafa069c0d309c5 0x202206bc4c50a82 0x200412180d7165e 0x204c48086d70422) (w 0x281c3a586d10caa 0x540fd88130e1e 0x35e05586d10caa 0x3f6451819f0acd)) (q (w 0x1b4432a81fb12d6 0x19540bf88a28267 0x26fc0e1837b0da2 0x123c31880d30b6a) (w 0x131409985a312d6 0x35c01080ab002a 0x126c24585ac802b 0x17243928449063e))) (q (q (w 0x201c4018051073a 0x20440788333016e 0x1ebc34981fb1002 0x8400a84530062) (w 0x5600a80470156 0xb1408b8427093d 0x161c6d340ab9002 0x1bb205bc8090862)) (q (w 0x7ec31e83c303da 0x16c406bc0150042 0x7ec40980b70267 0x35c26186c6816f) (w 0x1c942a187d2828b 0x191426181a9101e 0x7ec40088170dae 0x5c1c2874a829b)))) (q (q (q (w 0x9ec1f58413084e 0x5340b4c0d70d8e 0x84400801503f6 0x135205bc0b71026) (w 0x53640980b7033e 0x1c242b284630c9d 0x9543a582af063a 0x18ec38986590422)) (q (w 0x15c4404819f1002 0x248c11b859882ef 0x24fc372865d0a2e 0x112428b8ab682ff) (w 0x5fc12a87090d5a 0x540bb814c82ff 0x205a0a6c0b71026 0x540fd870f02d2))) (q (q (w 0x2dc40980211002 0xc3c1fc40b7829a 0x1b8440b808d09ba 0x200c36880d70b26) (w 0x130c2a286c7101e 0x2dc07888130042 0x1b1c06b85d4811b 0x5945f3414d8042)) (q (w 0x16240f4825504ca 0x33bc15d848d09d2 0x7ec40b86d71b4e 0x67c018880b0f26) (w 0x1bfc0618813011a 0x114c01088090da2 0x13cc1a240c3816e 0x343c13687090552))))) (q (q (q (q (w 0x60c0a680c30ae2 0x2dc4008015134a 0x86c05c84388187 0x234018880101ae) (w 0x8436380b70186 0xc7c2608116829b 0x150440180510e4a 0x200436b82bb04aa)) (q (w 0x534409808d033e 0x53605b80c303f6 0x2ac40182ad1945 0x542d0814d0112) (w 0x23405b80211002 0x13740d1408d8186 0x12440d188a68157 0x2aa05bc88b0f6a))) (q (q (w 0x6a439b87330e3a 0x1df422140c38c8a 0x33c3c0877b0582 0x195410c87ad00f6) (w 0x33c3c4414d8da2 0x1f04442887703ba 0x5c313814d112e 0x5404681fb0d8e)) (q (w 0x5f40d3414d8042 0xbe4068823082d3 0x4ec15c8b010892 0x22140c088550802) (w 0xf542a281691142 0x5404681fb029a 0x1ebc34286d10d4e 0x270c14140d18042)))) (q (q (q (w 0x109209dc0d103f6 0x33bc246832b078a 0x5c5e4889f06da 0x8ac0b682570276) (w 0x220445589c30c8a 0x7ec06887b9113a 0x1bfc3538655011a 0x67c04840d18da2)) (q (w 0x23400a870f016e 0x344010848f0c62 0x2dc29188aa816f 0x238c45e40b781a2) (w 0x13bc04e8589005e 0x86409681b70e7a 0x1b4437f86c7002a 0x7ec01084530062))) (q (q (w 0x221404e8492805f 0x842a2802f030e 0x11ca017c0b708a6 0xb846a780d18132) (w 0x2dc017813b9102 0x864022848c805f 0xbdc0488cef07ea 0x195400a81fb033e)) (q (w 0x123c31886d10dfe 0x51c22987af0d26 0x2dc163808d005e 0x105c45540458042) (w 0xbe0178045113a 0x7f446640458986 0x18ec07e8d450de2 0x123c32a86310e1e)))))) (q (q (q (q (q (w 0x840fd80450da2 0xa0c10240b7811a 0x2dc45589c30986 0xbc262808d03f6) (w 0x185c25489c4816f 0x3f630886130c3a 0x280c28482fd07cd 0x14640f0414d828e)) (q (w 0x123427383c5029a 0x53652086cf0296 0xfd4255858f0919 0x1ebc34986d10dfe) (w 0x1aec18341698432 0xb0c28c803707ba 0xf04607850b09ce 0x1adc33a86fb0952))) (q (q (w 0x5a443c85f301c2 0x1b3c3d786930dfe 0x1bc407f80f91482 0x95c2478631028e) (w 0x195410c836304b2 0x53438041698da2 0x1b4437083f5095e 0x10b423c80cc829b)) (q (w 0x14c0a6887901fa 0x95c12c816900a2 0xd8c07c80ff04b6 0x131406982190de2) (w 0x18c4368865508a6 0x51c52086cf091e 0x318443b40cd858e 0x142c01b809d00ae)))) (q (q (q (w 0x17ac35b85ff0952 0x225c12b82590be6 0x7f434b40fd8f82 0x3e407f80fd06c6) (w 0x61c44286f10196 0x1b3c0228147019a 0x290432a86310bf6 0x131404686d1091e)) (q (w 0x2dc1638015005e 0xacc03f402f8042 0x6e44cd84a10726 0x9dc0cc8697036e) (w 0x123c2fd814b08a6 0x32e216812c808b 0xbe05b802f0275 0x150436340b78266))) (q (q (w 0x336010802f01ae 0x96c0bf82af0ef5 0x1c4c1d6821104aa 0xfac49840fd8c76) (w 0x1664076809d0892 0x303c630851710e6 0x228c4408d4710a2 0x33452086cf01fa)) (q (w 0x540fd833b011a 0xbc06b86c70946 0x1ae2066c021016e 0x6e41aa827f03fa) (w 0x1ab412a869701aa 0x1b3c60785170652 0x290433c86550bf6 0xb1c0a386d1091e))))) (q (q (q (q (w 0x35c25180b7019a 0x23400a8021005e 0x19f442e86a4805f 0x27404780a7001a) (w 0x30c3e1408f80ee 0x7544cd40b7863e 0x2dc14a89f11082 0x34404c859b07d6)) (q (w 0x1dc261846f13de 0x7ec046802f002a 0x30c484845e816f 0x2c05640c383f6) (w 0x270c1e640cd863e 0x23c05b80cd0186 0xbc0fd808d0986 0xf9445540b7802a))) (q (q (w 0x1df43b380aa8187 0x30c29c83cd1352 0x2dc19783510f5a 0x23426186d10caa) (w 0x51401781fb002a 0x14437740ab8042 0x2e418f83b5143a 0x1c3c42040b783f6)) (q (w 0x22c3c240c39072 0xcbc38b863b143a 0xecc12d80c3016e 0x7ec2d086d10caa) (w 0x2ac017808d002a 0x95419340b78042 0x108c0638709062a 0xcec36380cd84f6)))) (q (q (q (w 0x540fd85a101ae 0x8405580b7005e 0xab438f81728157 0x1f0a05bc31f0116) (w 0x1dc04c83ed04f2 0x1ce405f878281a3 0x1cdc23b872a81db 0x1dd423b878081ff)) (q (w 0x3fe22980ff017e 0xd7448e80c70939 0x3440ed80ed01fe 0x130c36886e1011e) (w 0x1b41668d9281a3 0x283c02e413b8062 0x270c43988510e76 0x4ec04780d11146))) (q (q (w 0x4cc2d0808d016e 0xbc261854508a6 0x7ec0558021002a 0x17600a81fb0676) (w 0x9542c487cb00d1 0xd8c179848d011f 0xcbc217818707d6 0xc7c04582ad0616)) (q (w 0x1b4432a803103f6 0x7ec00a833a816f 0x2de2d080b681a3 0x27ac2bd83410ba1) (w 0x1444b3413388de 0x95412d81330e36 0x4ce6b9821906c6 0x2e41bf89eb00d9))))))) (q (q (q (q (q (q (w 0x5404680b70266 0x2ac01786d10caa 0x23602e80d10042 0x2364211851704d1) (w 0xa94363835d04f6 0x34404680d70ae2 0xbc36886e1002a 0x1e12046c02100ba)) (q (w 0xc7c04587610176 0x2e4174408b9072 0x22a05bc8391392 0x20e405b82ad054a) (w 0x5401085a1011a 0x5602e80ab005e 0x11743ee833f1889 0x1762b18014805f))) (q (q (w 0x26a2046c5350029 0x942055c35119a6 0x5205bc80909fe 0xfd412840d18a6e) (w 0x211c10a88f081af 0x35c3d488790a3a 0x7ec06880cf002e 0x95c247863f0c8a)) (q (w 0x8641a8805d016e 0x2aa05bc0150a6a 0x2dc02e848f0c7e 0x2ae00a85350432) (w 0x15447882570855 0x70442a83b900a6 0x32dc3e088970a6e 0x2440cd819903f6)))) (q (q (q (w 0x351445388170123 0x17ec31f863100ba 0x8405580b7891e 0x542055c08d002a) (w 0x5447385030a6e 0x2132068c02108a6 0x86415d8417008a 0x21f2022c6a301aa)) (q (w 0x114c02283f5082e 0x3e40654045858e 0x221c426801100a6 0x9dc12c86490d72) (w 0x123c3188219008a 0x26a2022c2c7028e 0x112065c2770c92 0x1af406885dd0a6e))) (q (q (w 0x15243d785b50d26 0x17401080ab002a 0x137a022c08d0432 0x145c3518c0f036e) (w 0x2362e785cb04aa 0x17ec31f86310121 0x351440b8015091e 0xb1c02285350042)) (q (w 0x17400a80210156 0x203c0f283f8808b 0x10b2048c04500ba 0x5c082805500a6) (w 0xb2418f85370c66 0x1df43b9871b0202 0x2443d685391352 0x195410c83510b0a))))) (q (q (q (q (w 0x664247863f0da2 0x7ec02286450336 0x5429a805d002a 0x5401080b68157) (w 0x2ae00a80ab0a6a 0x16418c805b01fd 0x2442be88070a6e 0x1744008811101e)) (q (w 0x123c31f80ab0706 0x16600a8021008a 0x12342c4855d0b95 0x11bc4f589ef07d6) (w 0xc7c0b8405b8432 0x234a048c83501da 0x16402d80910196 0x1b4432a80ab00ba))) (q (q (w 0x84022848f0c62 0x18c3a54059802a 0x20042378319146e 0x2ec05f83f880b7) (w 0x16202dc05b0ede 0x23202cc0150a6a 0x11bc18c8a6f12b2 0x21040c3896b062e)) (q (w 0x290402c86cf114e 0x114055803100b6 0x11600a802100ba 0x99202cc4950785) (w 0x7fc0b6819b0376 0x123c31f83510246 0x5040cc88fe80c7 0x18c130826e811b)))) (q (q (q (w 0x140c0d683510246 0x1e4c2d180150a92 0x26fc35e81011016 0x123c318808d0b6a) (w 0x84408880f008a 0x10842c08a8280c7 0x18c2b8863d0786 0x11401081fb0d8e)) (q (w 0x2461bb8286811b 0x202402e85350119 0x84263408d802a 0x1b32046c05d011a) (w 0x7b40f586ad0ab6 0x1b1c046863d0786 0x11400a802103f6 0x172046c0150a6a))) (q (q (w 0x2ae473806380c6 0x226c093825b0d45 0x2ac10b805d0752 0x5401080630386) (w 0x2a0c1e1405d811a 0x174441834a80c7 0x5401081fb0d8e 0x5429a808d008a)) (q (w 0x172046c0f100bb 0x16a023c08d008e 0x17400a804711ce 0x23413a8702811b) (w 0x17400a804700b6 0x2a0c1ca862e808f 0xcec21083c703d6 0x15c4432863d0786)))))) (q (q (q (q (q (w 0x840fd86c7008e 0x14d402e8031008a 0x3143af4015802a 0xebc3bc40218e72) (w 0x11e04180a0808b 0x8f202dc0990479 0x1aa423f405d8106 0x106402b83ff006e)) (q (w 0x180c3f783e106ea 0x17cc07080b90a32 0x96419786e10546 0x137408180fb04ae) (w 0x67c31d86b90da2 0x1ff43fa87f70766 0x1f9c13187f9167a 0x543f1878f0fe2))) (q (q (w 0xde29e8545069a 0x51c354835d07d1 0x21fc0cf88df15d6 0x2204442887d086a) (w 0x16d435e853d1012 0x30646d740578a8a 0x2ae4d88096811b 0x96411182250a0d)) (q (w 0x18ec315825504ae 0x1b44370819f0e26 0x21cc63c8760816f 0x23405380ab016e) (w 0x1ebc349853d00f2 0x21c05080570126 0x2e5a02bc545006e 0x205c455819f0c56)))) (q (q (q (w 0xdc041854500ae 0x18ec03c89b080af 0x30843f540ab9026 0xf32065c88110fa) (w 0x1d841bf822513d6 0x23400580cb016e 0x2ac03c80870126 0x151402b853d0142)) (q (w 0x27ac3c4408d806e 0x22140cf862b06fe 0x2ac04688ab1082 0xdc050853d00ae) (w 0x15e01b80830a8a 0x1abc046c03d0f8d 0x8643f80790042 0x1eea055c937022d))) (q (q (w 0x2de5c5809907fa 0x2dc036808d0d31 0x9d412d89351b1a 0x114c03c80ab11a6) (w 0x15c2a280a10042 0xdc041853d006e 0x72c0b7824a806f 0x96c37387ad089e)) (q (w 0x19543d789230c1e 0x2e2c3c480578da2 0x20444b87c110ee 0xebc2c2871a811b) (w 0x2ae3688655044a 0xda05bc0830f55 0xcb44c240378a6e 0x15d42d282a309f6))))) (q (q (q (q (w 0x90435b86dd094e 0x18c44df81090be6 0x95c12c82230dc2 0x18ec368848f0b6a) (w 0xb9a068c19f0e26 0x1c4c31d863104ae 0x51c076c19f091e 0x1ea443f888101e3)) (q (w 0x36207cc01510f2 0x29c11e40fb8132 0x1e425940ff8106 0xde2a080368207) (w 0x13c3b6825b0e25 0x2ebc5228366820b 0xe00188648213 0x82a08bc5410d8e))) (q (q (w 0x18ac35c876d060a 0x1fe459e87f7033e 0x1aba093c545002a 0x333407b86f1028e) (w 0x29c33e863b0422 0x18c4093892f0106 0x4ce01b8545091e 0x1624120857711a9)) (q (w 0x333407b8af70de2 0x24bc31d87130422 0x15142478631024e 0x1daa099c133006e) (w 0x924108851f06aa 0x19e408f81210652 0x351c451813f11ee 0x34c099888f113a)))) (q (q (q (w 0x290431886bd0d9e 0x15142d1848f0b6a 0x2022099c53d024e 0x49c3f1413f81f2) (w 0x24a093c53d002a 0x29c0978087054e 0x84460d8ccd03b2 0x151440080970a06)) (q (w 0xdc09380830a7a 0xdc093892f0266 0x1f8c08287f8812f 0x45c01b4105802a) (w 0x25e29b80970a7a 0x49e12d855901d9 0x2da04bc541012d 0x40c057809911f2))) (q (q (w 0x2de1178358815f 0xcc352843b0019 0x24d400880c50002 0x233416c825b038e) (w 0x84069814711a6 0x20c1a6848f0c62 0x2bc044853d0906 0xdc04b801504c6)) (q (w 0xdc29e81170a8a 0x541d340018a6e 0x130c02340118002 0xe4c11c40118022) (w 0x1bdc3388b190246 0x102420c829b0c4a 0x14b433782cf05a6 0x1fe43f8878f0b46)))))))) (q (q (q (q (q (q (q (w 0xefc1ea87f7017a 0x26fc3f186d10caa 0x5452086cf0b6a 0x55433384c30002) (w 0x461d868d0022 0xbe42f74021802a 0x11dc58087ed0067 0x2f43fc87f511ea)) (q (w 0x199c34284490986 0x1fdc01080930f5e 0x543f48c3b0d1a 0x21c010c0110002) (w 0x16bc03c8c24806f 0x48407040898002 0x3ac22283ef0246 0x7c43a8843d0c4a))) (q (q (w 0x24bc649816500f2 0x1294044837106d6 0x213c3ce8849109a 0x84261810b1006) (w 0x16d435e86d10caa 0x434680370126 0xcc3aa40898022 0x35b41e584771602)) (q (w 0x1a1426188f500f2 0xfac1b280930f5e 0x17845fa81350892 0x1b44353808906ca) (w 0x4434680370126 0x1edc34840118042 0x214444e803380f2 0x4404380930002)))) (q (q (q (w 0x1fba008c4c30042 0x15fa010c015010e 0x1e460e8757044a 0x21a201bc8851182) (w 0x21f4041825f1686 0x1ebc3498001108e 0x24c26180150fde 0x13ea008c0110042)) (q (w 0x860cf863b147a 0x30ec2b087fd017a 0x543fc80010022 0x200a04bc0870113) (w 0x27a2062c0011476 0x284000801100ee 0x96432040e18112 0x4a40f18da707ee))) (q (q (w 0x1c4c2f0856109f6 0x5407083650c76 0x440cf80970126 0x3b40a380d081c3) (w 0x200c42a879d1092 0xb7a068c001002a 0xd940cf85610f82 0x4407084c501a2)) (q (w 0x333408780fa81a3 0x259c070c92f03b2 0x84400088031036 0x3ae00887130c76) (w 0x7dc2708643044d 0x178427d813505be 0x1c4c0f1894906ca 0x1b4437084d30c76))))) (q (q (q (q (w 0x3144ad40fb833e 0x3ac12c84c50a76 0x134c06980fb1006 0x248c370863103c6) (w 0x1b44247863b0e26 0x67c06885a30f5e 0x4400a80970126 0x9204bc0890002)) (q (w 0x25c04480258106 0x21cc02b8db481a3 0x204c041867d01a2 0x22404b87b9111e) (w 0x25e03c87568113 0x34631d87ef044a 0x543f7882701c1 0x131429d80f881c3))) (q (q (w 0x1dec068888501c2 0x18ec389821104b6 0x4404488091102 0x33c3b64011802a) (w 0x1fb40008c3b0396 0x21c00a80110166 0x15ac1d287fc8113 0x400a87e91876)) (q (w 0x34604480930022 0x3862618047808e 0x82414c862106dd 0x24bc36384ef00f2) (w 0x384075c68d0ae2 0x130c06880110112 0x1fa40bf816a8113 0x440438001002a)))) (q (q (q (w 0x206c07e40d18112 0x38600880011006 0x248c31880d301f5 0x38400a87af091e) (w 0x24c02380e18b46 0x1ff2023c08901a2 0x400a8c3b0ac2 0x3e6044808701a3)) (q (w 0x400a817f0fd1 0x21c008808901f2 0x346068808881f3 0x200c00a80c501d9) (w 0x3b600088490f3a 0x229a07dc4c50a76 0x256c0a3853b0ad6 0x24fc06981e304b2))) (q (q (w 0x1ac425b865f0c62 0x249435583351362 0x3ec1b28079183a 0x11c262801501a2) (w 0x2240cf80f90126 0x22407c809301c2 0x21c0198092808f 0x543fc8851113a)) (q (w 0x130c019c0470002 0x34600082e88113 0x11c00a80250ff1 0x21cc17f82b6804b) (w 0x351c04c8785004a 0x20c33e853b1146 0x204c42880890066 0x400a80470ff2)))))) (q (q (q (q (q (w 0x1bfc01b88d4804b 0xce00a87ef0da2 0x543f7801101d6 0x1fbc04380251102) (w 0x32a01bc015004a 0x1fbc442808700f2 0x11e01b8025002a 0x2024008800101f9)) (q (w 0xdc0128881104e 0xde2618011808e 0x442628025027d 0x46008853b006e) (w 0x1374370830b1519 0x2f43fa87fd0da2 0x4400a87e70ff2 0xdcc3a840258002))) (q (q (w 0x6a4315403790aa 0x1a42023c73f0f12 0x29c339879f1832 0x21c04980790106) (w 0x92044c0250002 0x15b43de40cb810e 0x368c45c40e1908a 0xe6c07082b90a96)) (q (w 0x1a4c065809300f2 0x9400080890f5e 0x226043841e804b 0x32e008868d0665) (w 0x18a40d4830b0e45 0x13c05e876d04b6 0x3ae00a87e30fce 0x3e63d3825f0f3d)))) (q (q (q (w 0xe4030892f0011 0x20c043809301f2 0x43d7869300f2 0x48a030c0250216) (w 0x6a418783eb147a 0x200c403872504ba 0x3ee36886e10002 0x16a207ec09901f1)) (q (w 0x42e000872b12ce 0x97c3bc885d0e5d 0x3ec04180fd0216 0x3ac03080870126) (w 0x9400087af0d26 0x1fd2030c0cb0022 0x5e2075c015010e 0xfc41fd862905f6))) (q (q (w 0x26a41ed84370c4a 0x1fd403c83790eba 0x1ec44078831002a 0x197c000884d110e) (w 0x1ebc34f8693091e 0x226c15980dc81f7 0x6a41b4868d08da 0x24c4d180fb0e6e)) (q (w 0x1ec440785a301d6 0x1844378001109a 0x9601280110196 0x19f412f80a710e5) (w 0x1ebc04180930d26 0x1fe4428889d010e 0x960008015004a 0xa2a030c45d0081))))) (q (q (q (q (w 0x18ba053c7d900de 0x117415840cb8b42 0x543f187e7009e 0x1c6206ec0ff0022) (w 0x103c18783fd00f2 0x1bfc349804709ba 0x1b443d7810b1372 0x372023c6c709ae)) (q (w 0x18a06ec011081a 0x18e008863d08ba 0x18c2d8809d00c1 0x9400880dd0b62) (w 0x1fdc0df82b080c3 0x13c3f4868d0fda 0x4400a87e30fce 0x172031c0610002))) (q (q (w 0x26c42bf40dd8132 0x137403c8087182a 0x1a2075c817101e 0x2d4004806985e6) (w 0x1684190830b055a 0x21c056800994c6 0x4406e868d00f2 0x3ee0438062815b)) (q (w 0x11c0db89a90cc1 0x1b1c07d80930e7a 0x1a3436886ff01d6 0x2b40318061004a) (w 0x9434680dd0d8e 0x2afa023c06300c2 0x87c21b86610286 0x261c09282ff0abe)))) (q (q (q (w 0x214443988ab1146 0x1e141e6888f1026 0x5406e80470662 0x1ebc34f848f0cbe) (w 0x18403180010d1a 0x1e46c84047804a 0x21c056c47706ba 0x206c4188823106a)) (q (w 0x1a34023829d1aee 0x18c03080010022 0x19840db863c808f 0x44027876d04b6) (w 0x1a3436380150fc6 0x27ba031c047004a 0x1cc12a8bd50466 0x2984108822f06a2))) (q (q (w 0xde404c82c50226 0x102075c0110002 0x1b1c02585a10046 0x1b1c0e780eb0d1a) (w 0x18401280110d1a 0x8e023800100c6 0x9401182950095 0x11dc0494023808e)) (q (w 0x21c3d3879f0ce6 0xb141ae80830d5e 0x8a012c0010132 0x42023c011020a) (w 0x45e6404b820a 0x26c460a8aec80c3 0x1162031c817101e 0x3ae389863b04b6))))))) (q (q (q (q (q (q (w 0x14bc455406380c6 0x21c04c807900c6 0x8c0238083047a 0x1c6c028810a80c7) (w 0xa943e682ac81f7 0x1e1207ec63b0422 0x3f44098331097e 0x18c011801106f2)) (q (w 0x2d4c0fc85ba820b 0xbac26d8bd50686 0x298463e84fb016a 0x42e162835906ba) (w 0x44030825b01f6 0x9542df8211143a 0x8c0318105064e 0x408282e90002))) (q (q (w 0x237c08c40638046 0x27ac1f5835d04ba 0x1c4c12d877313de 0x67c049840d1046) (w 0x20e440d8831010e 0x18c14b82951002 0x440008023008e 0x12c023c4c30047)) (q (w 0x26c46cc80ea8097 0x8c31d821100f2 0x1d82031c0470096 0x2643c28079075e) (w 0x1b4432a80830cfa 0x12c03188ab1026 0x134c09387128097 0x328c26b89b9033e)))) (q (q (q (w 0x3f4085853b01da 0x1c4c31d82550422 0x131400a819f01a6 0x135c4a580110046) (w 0x18e00080470096 0x1e142af853b1a8d 0x18c40980d106f2 0x8c00880470096)) (q (w 0x14ec07888348023 0x20ac40088390986 0x8c26280110f32 0x2840194011802a) (w 0x5400882630106 0xfac45c80e08047 0x1a4c229830b0666 0x1a3403c80010f5e))) (q (q (w 0x8c00a801104c6 0xcc03c80088067 0xc434686c7047a 0x4413180830046) (w 0xd7446c4009802a 0x124302849d0a2e 0x135c4dc830b063e 0xce00480230022)) (q (w 0x145430585c50629 0x10ba023c30b0a42 0x14342cf82ad1872 0x3fc1858baf008e) (w 0x1e401d8039007a 0xc40198083047a 0x8c00a801104c6 0xce03c82628047))))) (q (q (q (q (w 0x151a01cc0150022 0x2600080090046 0x8e03c80dd00d9 0x98a01dc07900d9) (w 0x8e00880150046 0x16c08140098012 0x4401ec2630106 0x14ec0044047802a)) (q (w 0x29bc4ac8a188013 0xc4185804914c6 0x98c023800900f2 0x8f2025c0150022) (w 0xab421782f318aa 0xe4041830b0b42 0xc402380090096 0x8c00a801104c6))) (q (q (w 0x1e405d87608013 0x24041805b0f0a 0x2600a801104c6 0x8e00a80af04c5) (w 0x11e24084cb1279 0x44004838d0045 0x98c34680248097 0x15ea012c023002a)) (q (w 0x9fc12a8bd50092 0x8a40398211143a 0x5413180b712ea 0x12c01182c514c2) (w 0x2400886d10caa 0x4404e80250002 0x234417a40258012 0x25d4114822d0062)))) (q (q (q (w 0x98c004809d004a 0x98c04180150022 0x325a012c0150022 0x9426180990106) (w 0x12c00a82630002 0x12c05b806d0022 0x4413180090046 0x1e41804009802a)) (q (w 0x27ba012c8270192 0xa740188039085e 0x98c00480250542 0x240ae8011002a) (w 0x96008801504c6 0x1a4c432825f08a5 0x206c14b88310f5e 0xe614a809d1046))) (q (q (w 0x1a7c29d81951069 0x208c01c88650f5e 0x206c14a8297013a 0x442298001004a) (w 0x2403c82f10012 0x2600a801104c6 0x22008c5f3087d 0x158c00440258a6a)) (q (w 0x12e04087aa8073 0x1b9c02dc21f06a9 0x1fb404e876d0f5a 0x303c28585ab0652) (w 0x14cc29687f7167a 0x1b4426b865513f6 0x1fbc3f487f50ffa 0x2400a87e30f1e)))))) (q (q (q (q (q (w 0x20c04040638002 0x286299800880e7 0x20443c183af0ebd 0x26c46aa825081a3) (w 0xbf41aa898681a7 0x634312850b0a3e 0x229c6a284a511ee 0x1f0442a88a10eca)) (q (w 0x15240398817112e 0x27ec36886550012 0x38603c800109ae 0x1dec13e805b0c55) (w 0xbf43d48809013a 0x21fc60781470a16 0x20244238885086a 0x135c4fd86d10caa))) (q (q (w 0x7d43c1405b8002 0x7d43ba40eb8e72 0x46b940ed8e56 0x284070805a81e3) (w 0x23202dc03900c6 0x13c4453408d8106 0x24c00485330102 0x43d7869f010e)) (q (w 0x21fa031c0630106 0x21a429984351396 0x27ec0048809108e 0x1caa040c00109ae) (w 0x202070c751040e 0x14d401c805b00c6 0x259c371405b8012 0x1722031c001018a)))) (q (q (q (w 0xc7c04980d1073a 0x28dc22482c90a66 0x200c40380818012 0x20402240d18002) (w 0x14cc18f806304e6 0xe3c2b185490002 0x24368865501a2 0x127c05e80ff01ba)) (q (w 0x16c00a8009071e 0x6441648092808b 0x1ebc34f804510ee 0x127c05e80ff0892) (w 0x2451b8015071e 0xcbc244404580b6 0x20600a87e3009e 0xbc049837317b5))) (q (q (w 0x114070845d0a66 0xe402d800906fa 0x3694040402f8002 0xbc02d800906fa) (w 0x126c4c9849e805f 0x242a48015017a 0x27bc1f588b88103 0x24000831901c2)) (q (w 0x24c3d78693008a 0xe402d8081010e 0x1e45ed402f805e 0xbc03080ed0156) (w 0x20401c80450002 0x374040402f80b6 0x157c38d405b80b6 0x14ec075408180a2))))) (q (q (q (q (w 0x1840768081028e 0x114000802f00b6 0x114078402f8072 0x98a017c039005e) (w 0x54017804581ba 0x54081826280b7 0xba055c05b005e 0x28da019c0150066)) (q (w 0xcc03680090092 0xbe055805b005e 0x1d72019c0150c45 0x1263a8875504be) (w 0xca02dc0cf0125 0x2741c5403380ee 0x1d2402d83f70a6a 0x400a87ef0066))) (q (q (w 0xce0178009020e 0x1d1433983f70d21 0x404c805b8f3e 0x14d40438d8b0126) (w 0xbc004810700f2 0xce01980830066 0x26601783870011 0x1ebc34980010815)) (q (w 0x34608f87828157 0x14b43fb82ab0ae5 0x17042c484f70a66 0x2402b87ed0b7a) (w 0x27ec05e87f10f1e 0x8442da89bf09ae 0xcc3b6825b06a2 0xe4131802f0fc6)))) (q (q (q (w 0x344c3f740e1802a 0x18a40ce872301c2 0x98c05e876d04b6 0xcc00480150fc6) (w 0x15c42240bd8072 0x200c423879d0eea 0x7bc0ec40e18002 0x2432b85bd0b66)) (q (w 0x3c604380bc81db 0x1aa419481bd06a9 0x1b9c2528c0f0d46 0x1dd44b3884f018a) (w 0x200c423879d109a 0x31600084d713f6 0x33342a980791a99 0x1df4068878081f7))) (q (q (w 0x27ec36886550f5a 0x222c20d40d189ae 0x17641d083bb00a6 0x17ca07ec2b9141a) (w 0x1a8c0cd8199037a 0x1e0444d843f0c52 0x2d9407e88871352 0x10f42d7832b06c2)) (q (w 0x23b414687af0d26 0x3f61f5809309ae 0x3f443e843519ed 0x84407680fb01ee) (w 0x31414683c901a2 0x135c47685a30a92 0x3c404980090142 0xbc0198039017a))))))))) (q (q (q (q (q (q (q (q (w 0x42c580ec818b 0x25546b7827c81e3 0x1524108822f01a2 0x1b4432a85a30012) (w 0x26fc3e880e1051a 0x24c26b88ed0b6a 0x314043809301e2 0xbc01c80330142)) (q (w 0x200a04cc099017a 0x24a031c00100c6 0x26405e80870b16 0x34405540c58002) (w 0xa3406280ed0422 0x242a4853300c6 0x24c26b88ed0b46 0xe404c80bd010e))) (q (q (w 0x11a04cc02f0066 0x114c01180b7070e 0x2401780bd0132 0x8e00485350066) (w 0x1fc0ab839f0771 0x24c4bd82b9113e 0x1a9c3498abb019e 0x1e3c3f686d10f5e)) (q (w 0x1ff400087e90fe2 0x1a42017c0150fde 0xbc059809312f6 0xe400087e90046) (w 0x87c008402f802a 0xd4421e819b0332 0xd84008c25b0dce 0x1e3c059897b0b5e)))) (q (q (q (w 0xe400087e90fe2 0xbc3b687fd0fde 0xce01180150fc6 0x1e3c3f180570fd9) (w 0x1db401980150fe2 0xbe00a87ef005e 0x241be832f06a1 0xbc027876d04b6)) (q (w 0xce00a87e30fea 0x9c403589050125 0x59c092821f0392 0x18a41a886610d26) (w 0x96c019855f0f5e 0x1fd4017804f0eda 0x1f8c3f887e90ffa 0x8c0048001002a))) (q (q (w 0x2cca019c087005f 0x44126404784b6 0x1bfc25580d304a2 0x96c12340118da2) (w 0x4440b8d450f12 0x1e401b828d06c2 0x35f421e85af0892 0x23b424785fb0126)) (q (w 0x242b1853309ae 0xbc000809d0066 0x1dec023887e8023 0x158c29980111012) (w 0x46247809d0012 0xce3bd83af012d 0x205a01bc073005d 0xbc0088037011a))))) (q (q (q (q (w 0xde06e802e8023 0x4444288090066 0x4601786d10caa 0x1a2019c0ff005d) (w 0xc2c39e80c705a2 0x240438a37071e 0x202023c0230642 0x18c03080eb028e)) (q (w 0xcc01b8039008e 0xbc00885330d8e 0x4600485350012 0x5400880ff04c5) (w 0x4400a8044805f 0x5401e80108067 0x2f7c023803a806f 0x4413180370066))) (q (q (w 0x460178009002a 0x8c0088bdf00b1 0x7b41e1402f8012 0x145c251863d0d5a) (w 0x8c00888e90cf2 0x43f487f705fe 0x5241254033802a 0x2cf401940378502)) (q (w 0xbc3f680390142 0x2cf42af402f802a 0x1f8c00480a10ac6 0xbe00a802f0eda) (w 0x2192019c06f092d 0x245ef80410882 0x2740118011005e 0xbe043802e8073)))) (q (q (q (w 0xbc01dc10910c9 0x4401c85330d8e 0x4601280230012 0x24c000807900b5) (w 0x1f9c003800b010e 0x444138011002a 0x3232011c0090a6a 0x1dcc3688655075e)) (q (w 0x1f9c0058801013a 0x2e0088841002a 0x208c05080ad1069 0x20c4011829d0016) (w 0x21c04980011036 0x2e00a80110fce 0x8e008840d0045 0x1a4c00a80890fcd))) (q (q (w 0x440d88310f5e 0x219400880231046 0x4414a82970016 0x8fc000c0090a6a) (w 0x2e13380008013 0x2008c1590001 0x29400040158152 0x9604d80008047)) (q (w 0x2017c2530001 0x93c000403982a6 0x1063c88000807b 0x2022c9890001) (w 0x2e6c00040478b2a 0x15e5ce8000809f 0x202cc0091779 0x734000405b97fe)))))) (q (q (q (q (q (w 0x18e36c800080c3 0x2004c00904c9 0x230c00040698b6e 0x1ce6e0800080d7) (w 0x203fcdbd0001 0x16e4000408190a6 0xa601480008113 0x2046c5310001)) (q (w 0x83c000409383a6 0x26604f8000812f 0x204dc9990001 0x2374000409d931a) (w 0x2861108000813f 0x2052cdc30001 0x170c00040a982b6 0x2b614480008157))) (q (q (w 0x200ec01d0001 0x11540004005800a 0x12e02587c28003 0x2f9a059c255005d) (w 0x21ca05bc02f1112 0x1dd205ec8450b06 0x2a2062c3b10bc2 0x28ba01cc039015a)) (q (w 0x158c20840a9889e 0x32b444f40ad8156 0x33e011802500d6 0x158c03b817d02c1) (w 0x2c52068c7af0d26 0x21543c480d3889e 0x33c0688877114e 0x1a9c34f80ad004a)))) (q (q (q (w 0x2ac00b86d10f5e 0x2b63468545002a 0x1640c980770ead 0x211c15c87af0d26) (w 0x5c056887d110a 0x162056c5450156 0x942598077014a 0x1dda056c0ad014b)) (q (w 0x218442b884301a6 0x21140548774819f 0x8c041804a8153 0xfdc1c5404b815a) (w 0x34607c8672815b 0x64206ec0ad0091 0x8c0128045195a 0x28bc1a9887081c3))) (q (q (w 0x15c02d84490a2e 0x1a4c03b80dc80af 0x15143d7869f01c2 0x16e0558017002a) (w 0xea06ec0770ea9 0x12c34686c700b6 0xea02dc0150156 0x21a201dc68d0d8e)) (q (w 0x21f442382b901de 0x5402d85450076 0xee02580ab002e 0x1a202dc0e11241) (w 0xd440918255032e 0x8c08980390422 0xec057804b0076 0x151426880bc8073))))) (q (q (q (q (w 0x23b43d78693002e 0xe4055868d09ae 0x1fe201dc563002a 0x314c23b404b944e) (w 0x1abc3cf8673162a 0x5c01c8077008a 0x1cf2034c0230156 0xcbc025812d036e)) (q (w 0x1a7c03486d10dfe 0x5401d80ab0f5e 0x158c2a2868d0d8e 0x112451780448077) (w 0x12e213849b00ee 0x1cbc17e85190085 0x34b44398871108a 0x11240b68a2f0012))) (q (q (w 0x1a7410b849b0246 0x1241f583fb07e2 0xa941c6835d0716 0x6ec3d786931482) (w 0x162408e857701aa 0xf402b8be701ea 0x1ebc34f81d1027a 0x542da89bf0fa2)) (q (w 0xec34685450096 0xe405080ab002e 0x1d140cb810c8013 0x2c34e8987191e) (w 0x123c32f80b704aa 0x74401180a10012 0x12c00a87af0d3e 0x5c01d868d0a8a)))) (q (q (q (w 0x262b180390156 0x5400485630195 0x1b1c01d80ab0072 0x122c24d40098d1a) (w 0x12c2408a2f0892 0x32c01280ab002e 0x1ebc34980090072 0x1a3401d86c7002a)) (q (w 0x53a004c5630156 0x219c16988430f42 0x11240638191068e 0x17201cc7af0d3e) (w 0x874490403b8046 0x2eca01ec083008a 0x1a4c021c08301a2 0x27c01185450f5e))) (q (q (w 0x2ac00a868d0d8e 0x7fa004c4c30012 0xf7a024c1bb0426 0x17c2ec404b85c6) (w 0x48c094803480af 0x26fc009818f0c8a 0x5042da86bd1a76 0x18fc080804900ae)) (q (w 0x44404b4013891e 0xc6c37e4035845a 0x74008804f0a4e 0x2e00586ec8093) (w 0x223a027c5290ad1 0x15e25b84b90546 0x10403f8a070e89 0x281c3ab405d8046))))))) (q (q (q (q (q (q (w 0x17e247865f018a 0x123c32f808500b9 0x1a6004801700f6 0xd942f083eb0041) (w 0x21c421886310b2 0x1ca010c00900d2 0x1a602c80450396 0x30ac3a080d30ead)) (q (w 0x17c5038a5303e2 0x38403b83d30c76 0x24012801503a2 0x1ebc491869f07aa) (w 0xf4a02fc48f0cbe 0x45403e82111202 0x24012801501c2 0x197c02f802307aa))) (q (q (w 0x1ebc247869f1246 0x1d0202fc0210a76 0x32544e080ad097a 0x123c31886f10a3a) (w 0x4f46a6808080fb 0x18ec12a821100fa 0x38403b83d3127e 0x123c34f89230cbe)) (q (w 0x2401280150f5e 0x1f602f802107aa 0x1ebc34f804901c1 0x1f42a38023002a) (w 0x86004802100be 0x10f41cc86590811 0x1afc0cf8371145e 0x1a43298cad10ce)))) (q (q (q (w 0x164020804500fe 0x12600a80250046 0x17442e3801b0619 0x2042ce817b0646) (w 0x9541088d4b0112 0x1dc1e987130c76 0x21401280230012 0x14f400581d7002a)) (q (w 0x15dc0fe84608037 0x17442c486b90892 0x2040bd8915027a 0xc9c2df82550112) (w 0x1ebc491801b143a 0x14f4005854103ae 0x168c0248085002e 0x6e01080150012))) (q (q (w 0x22044818a2f10e5 0x21c51789208043 0x540128045195a 0x6e00d80830046) (w 0x1ebc03b869f01c1 0x114c00a80250966 0x1fa00dc01b0093 0x10603580410e1e)) (q (w 0x1660cf8077035d 0x5c21e807b118d 0x16444080211206 0x2400a80250082) (w 0x12400d803b0036 0x1d743cd875e8037 0x14cc00d40218e92 0x1260ce84148077))))) (q (q (q (q (w 0x1a7c2998b150d5d 0x1143cf8cad0f5e 0x11600a80250046 0x6a025c2b90095) (w 0x129400940598a6a 0x1d643af875d0e86 0x17e04280448027 0x2a405680770041)) (q (w 0x1ebc34f801709fa 0x11401d805900be 0x54012801b0012 0x7ec01183888043) (w 0x8c02d40458042 0xfdc06e4059802a 0x13ac12580cf145e 0x16e3d789230d3e))) (q (q (w 0x83401381b300c9 0x33c058835d090a 0x2162013c7af0d3e 0x9a02fc87f09da) (w 0x57c0028609009a 0x112402f809d003a 0x1ebc34f805900b6 0x24010803b008a)) (q (w 0x5401280230036 0x1429b801a800b 0x14cc50e4005814a 0x914101401b8146) (w 0x7cc02782328043 0x1f344cb84f90256 0xd41168547012e 0x113443b40278012)))) (q (q (q (w 0x1201ac7ed0eaa 0x8f4020403b871a 0x11601180090a66 0xc2c1f5893d0069) (w 0x20c0428017002a 0xec022804d800a 0x1cc05d8744808b 0xec022804d0046)) (q (w 0x34024802e808b 0x8c004891101b6 0xe445d3857a8093 0x14cc19b86fd0466) (w 0x5400282a518a2 0x7400d404d8046 0x24026813d0022 0x9403680490a76))) (q (q (w 0x1b42df4011808a 0x14cc00dc32f004a 0x1b402480110106 0x460128009008a) (w 0x1744042803917b1 0x954044802f02f6 0x3c0eb8057064e 0x1b4002805d0016)) (q (w 0x123c32f80250076 0x4400a86d10dc2 0x85c010400f8012 0x5c0e880130476) (w 0x3c29a8c97010a 0x197c012803b00da 0x1ebc34f848f0c7e 0x2401180150022)))))) (q (q (q (q (q (w 0x345338356801f 0x18400e80d90e8a 0x8c00280270132 0x3c01d80090022) (w 0x28dc0468604801f 0x5c01a8a2f0892 0x1a7c01e801394c6 0x8c164830b0f5e)) (q (w 0x140078011002a 0x224224828e803b 0x1c8c12a8b15007e 0xd4439c872b0e5e) (w 0x1ebc34f801b0b0a 0x240088015065e 0x9400e806d001e 0x345338584801f))) (q (q (w 0x8c004891101b2 0x46041802500da 0x122007c01d001e 0x3c18f816300ee) (w 0x5d403a401b800a 0xac50e800b05de 0x126c18b8467018e 0x6c0128427054a)) (q (w 0x14007831f0012 0x273c0d885848037 0x39407180e7001a 0x3601280230012) (w 0xed409180511415 0x1dc006401d943a 0x3c00d8005063e 0x14f4006c00f00f2)))) (q (q (q (w 0x3419c8004801f 0x337416480128037 0x3c002800d002a 0x1b450e8716801f) (w 0x24247865f001e 0x32007c01b004a 0xe044ce40138a6e 0x4466e801b95d2)) (q (w 0x140068013001e 0x16002800d0172 0xd9c11a8bed00c5 0x8ca006c70b0272) (w 0x85c3f4400f92ae 0x12c3ae40118ea2 0x25b44968009042e 0x1c43a940138d7a))) (q (q (w 0xdba009c2170026 0x15c414c86210136 0x9e002826a8043 0xae002853b01e5) (w 0xd9a017c0250965 0x15c44418b950466 0x2c4404f4035800a 0x9400a84748073)) (q (w 0x35fc6218a750b32 0xee3a38095001a 0x21ca01ec0c90601 0xac01d404583be) (w 0x14ec0b5402b800a 0xac00480310077 0xf40b580088093 0x12400b853b06be))))) (q (q (q (q (w 0x192015c0090056 0x143c36681370262 0xd241a088bf09ea 0x61450c8255036a) (w 0xc4c03785170b9e 0xc42b8800b004e 0x240028001033e 0xac00485470056)) (q (w 0x248c31d83ce804f 0xa04224865d08f6 0xfac62182551432 0x8d4074813917ce) (w 0x15c400580210422 0x9c01780050012 0x54022400b8056 0x22043b0888f0f72))) (q (q (w 0xbc31d88510ff2 0x2e004800b065e 0x1d5c3f7851d00cd 0x242015c009004f) (w 0x1a9c01b403d800a 0xf6c34a896f0cbe 0x8d41c9813907d6 0x5c01088650422)) (q (w 0x14cc017802917be 0x9c0058005007a 0x8600580090a6a 0x222013c5350015) (w 0xa6004803f08ae 0xf61a8803784aa 0x101c51a403f8062 0x1bc01f87490ffa)))) (q (q (q (w 0x142998031002a 0xcbc00580270056 0x14cc00540278042 0x1fbc06b87fc8057) (w 0x5c015802f007a 0x2c010832f004e 0x15c4007800c8017 0x18ec0c5400d800a)) (q (w 0x3c0098010801f 0x2c299853b0b6a 0xc400640118012 0x2f5a008c00b0022) (w 0x1fa40028009014e 0x14cc00a8011001a 0x22006c00b0a76 0x4600685330076))) (q (q (w 0x1e043ba82b90e41 0x32dc01284530176 0x123c0c5863f0406 0x1af467640138012) (w 0x1d843ae85b509ba 0xcbc00987510eca 0x14ec299800908a6 0xca008c00d0022)) (q (w 0x144c1f58c1706ba 0x1400484dd1b5a 0x4e3fe874904c6 0x5400985330ff1) (w 0xcbc008853b0fea 0x2006c00b001a 0x168406640018c76 0x2c00280090a8e)))))))) (q (q (q (q (q (w 0x940364011801a 0xd4008800b071a 0x400440118016 0x22ac522811a8003) (w 0x4e00480050c76 0x4a010c63b0ff1 0x1d84455831507fa 0x5c010863b003a)) (q (w 0x1400485a10002 0xcbc00a800d0016 0x23c15d40018022 0xfac179819f091a) (w 0xc2c0458187016a 0x4ec0128a63055a 0x3400580050b42 0x4018832f0012))) (q (q (w 0xdc39140018022 0x1c4164835706a2 0x4008832f0012 0xd3a009c00d0016) (w 0x1fd41b984770892 0x1fdc3a487fd0fda 0x1a7c12a80290fd2 0x4c00b87af06a2)) (q (w 0x14d41978015001a 0x17e2009c0110002 0x123451b858908ce 0x941f5818700da) (w 0x441978015062e 0x400285350d8e 0x4c018800d0016 0x8c04380388003)))) (q (q (q (w 0x600a80050002 0x14f4000400b8a82 0x1b1c0028002801b 0xe000800b001a) (w 0xc197800f0011 0x14dc00280930016 0x6c03640038002 0xc01780250182)) (q (w 0x37c39e40018002 0x1ec00040039222 0x8c00a80028013 0x403b8009000a) (w 0x2001c2970003 0xa540004005800e 0x261488000800f 0x2005c2930001))) (q (q (w 0x20ac000400d8f32 0x8c002801e801f 0x207c387829e8023 0x8c000867d08a6) (w 0x946564013800a 0x19f441383650cce 0x1401180151036 0x9429f40178002)) (q (w 0x20d417f87af0d3e 0x54411881b0a76 0x6e00080050046 0x210402082bd1539) (w 0x10dc1a3886508a2 0x1dcc3d7869f1366 0x7ec00d8013004a 0x14ec41a82ff0cfa))))) (q (q (w 0x15402980151046 0x14006800f1036 0x8c00380030002 0x1ebc34f89b28027) (w 0x23843f3881f008e 0x14ec41a82ff0026 0xc00a88231036 0x8c0028001000e)) (w 0x138986 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,194),(1,227),(2,135),(3,211),(4,199),(5,203),(6,35),(7,101),(8,171),(9,16108019918),(10,219),(11,131956429406240),(12,2089335806503787954654320777248801),(17,139),(18,157),(22,107212048482320),(33,103371644061222681577603187),(35,124258908299378),(37,886468442723354571917809344559),(85,1761326),(89,11946770493),(97,9150666031676581601312),(101,616566683747390418371791732850),(335,123709488128120),(514,16174833742),(553,704545),(564,9187514500331140137155),(565,114905475416096),(571,3948067152569081397327),(579,13087146062),(583,432),(588,104580385368306145383096399),(598,190230343409738),(612,702637417165496353),(637,62129386946608),(674,1695790),(689,1974318),(730,420),(799,3547447),(830,131950657454192),(834,3514703),(838,1925166),(840,56630755123279),(841,3514711),(847,3514715),(862,3449191),(905,62126433886240),(983,428),(995,123708951314577),(1135,544997684231667760),(1158,113813011087441),(1216,111829881547431942942285874),(1247,3449203),(1307,132506252443793),(1408,100949475365906288218857546),(1418,1558304301117038671),(1611,927820697337643055),(1622,8265123215511814979677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577744 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x209c00b801908a5 0x208c00988311036 0x4007800d002a 0x207c23480c2801b) (w 0x4009800d08a6 0x1ebc349881b0096 0x16d435e848f0c7e 0x3600080131062)) (q (w 0x343f38043008d 0x5400987af0d26 0x400380030046 0x209c24c8690800f) (w 0x1a1434f8b0106ba 0x207c3d782ff08ee 0x1c34680ab106a 0x4c41880151046))) (q (q (w 0x4002881b0cfa 0x32b458a40078046 0x1a7c00a8823004a 0x1c29988350f5e) (w 0x400280231036 0x325c2568a36801b 0xbfc3d7869f001a 0x20d440d80151046)) (q (w 0x1401180070a66 0x1e00385630002 0x14f4003400d869a 0xd6c656846a801f) (w 0x8c4138015004a 0x2c0048007000a 0x243427d40138002 0x1f1c26e802d0342)))) (q (q (q (w 0x20c40098487053e 0x1c229881f0a82 0x14000800b0012 0x942644017801a) (w 0x8c00288270026 0x2cc38940138002 0x21040658981036e 0xd7441a883111be)) (q (w 0x208c1ad800f0a82 0x542da89bf07aa 0xb40d08405002e 0x4400984870f8e) (w 0x2400380030002 0xe002800d0016 0xc01280bf0ee5 0x400987c7005a))) (w 0x60058005000e 0x8545000d 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h7 h31 h32 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2577744 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4052,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2236,Z3384⟩,⟨⟨(R u75 Z548 75),Z4137,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u32 (R Z1629 u31 31) 32),(R u63 Z2399 63),Z3683⟩,⟨Z935,Z1867,Z2700,Z3860⟩,⟨(R u82 Z1115 82),Z2046,(R (R Z2961 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨Z146,Z4083,Z146,Z146⟩,(R u32 Z1411 32),Z2265,Z3498⟩,⟨⟨(R u77 Z653 77),Z4156,(R u77 Z653 77),(R u77 Z653 77)⟩,(R u98 Z1732 98),(R (R Z2487 u80 80) u128 128),Z3741⟩,⟨(R u18 Z972 18),Z1904,(R Z2779 u62 62),Z3900⟩,⟨Z1192,Z2080,Z3015,Z3995⟩⟩,⟨⟨⟨Z261,Z4100,Z261,Z261⟩,Z1452,(R u77 Z2309 77),Z3582⟩,⟨Z792,Z1768,(R u98 (R u82 Z2586 82) 98),Z3791⟩,⟨Z1027,(R u98 Z1943 98),(R u127 (R u119 Z2849 119) 127),Z3918⟩,⟨Z1247,(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R (R Z400 u71 71) u80 80),Z4119,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R u32 Z1512 32),(R u126 Z2361 126),Z3620⟩,⟨(R u18 (R Z900 u2 2) 18),Z1824,Z2654,Z3826⟩,⟨Z1074,Z2016,(R u119 Z2891 119),Z3936⟩,⟨(R u18 Z1297 18),Z2198,(R u63 Z3272 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u75 Z1370 75),Z2247,Z3437⟩,⟨⟨(R u75 Z558 75),Z4142,(R u75 Z558 75),(R u75 Z558 75)⟩,(R u34 (R u1 Z1663 1) 34),Z2450,Z3703⟩,⟨Z941,Z1877,(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨Z1126,Z2054,Z2965,Z3959⟩⟩,⟨⟨⟨Z185,Z4087,Z185,Z185⟩,Z1424,Z2269,Z3536⟩,⟨⟨(R u79 (R u77 Z660 77) 79),Z4162,(R u79 (R u77 Z660 77) 79),(R u79 (R u77 Z660 77) 79)⟩,(R u98 Z1739 98),Z2512,Z3760⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R u126 Z2793 126),Z3905⟩,⟨(R u32 Z1202 32),Z2093,Z3091,Z3999⟩⟩,⟨⟨⟨Z287,Z4106,Z287,Z287⟩,(R (R (R Z1473 u13 13) u31 31) u61 61),Z2329,Z3593⟩,⟨(R u32 Z796 32),Z1780,Z2598,Z3799⟩,⟨Z1039,(R u98 Z1950 98),Z2859,Z3923⟩,⟨Z1259,(R u98 Z2148 98),(R u126 Z3223 126),Z4020⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u80 80),Z4124,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,(R u126 Z1535 126),Z2368,Z3637⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2665,Z3831⟩,⟨(R u18 Z1081 18),Z2021,(R Z2911 u128 128),Z3942⟩,⟨(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),Z3318,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1394,Z2254,Z3469⟩,⟨⟨Z585,Z4146,Z585,Z585⟩,(R u98 (R u65 Z1689 65) 98),Z2459,Z3721⟩,⟨Z952,Z1886,(R u119 Z2730 119),Z3883⟩,⟨(R u7 Z1141 7),Z2060,(R Z2991 u62 62),Z3984⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4092,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1436,Z2275,Z3543⟩,⟨(R Z694 u13 13),Z1746,Z2538,Z3764⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2802,Z3909⟩,⟨Z1224,(R Z2114 u73 73),(R Z3096 u59 59),Z4005⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4110,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u77 Z1490 77),Z2338,Z3602⟩,⟨(R u18 (R u1 Z833 1) 18),Z1796,(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨Z1048,(R u7 Z1965 7),Z2878,Z3928⟩,⟨Z1268,(R u98 Z2158 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4024⟩⟩,⟨⟨⟨Z472,Z4128,Z472,Z472⟩,(R Z1547 u96 96),(R u126 Z2374 126),Z3644⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2678,Z3839⟩,⟨(R u18 Z1089 18),Z2028,Z2932,Z3947⟩,⟨(R u82 Z1325 82),Z2227,Z3327,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1401 32),Z2258,Z3491⟩,⟨⟨(R u79 (R u77 Z646 77) 79),Z4150,(R u79 (R u77 Z646 77) 79),(R u79 (R u77 Z646 77) 79)⟩,(R u34 Z1716 34),(R (R Z2483 u80 80) u111 111),Z3733⟩,⟨Z966,Z1894,Z2756,Z3895⟩,⟨(R u32 Z1184 32),Z2070,(R u126 Z2997 126),Z3990⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4096,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R Z1443 u96 96),(R (R Z2299 u13 13) u61 61),Z3574⟩,⟨Z788,Z1763,(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u127 (R u119 Z2841 119) 127),Z3913⟩,⟨Z1236,(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨Z353,Z4115,Z353,Z353⟩,(R u32 Z1502 32),Z2356,Z3616⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),(R Z2644 u123 123),Z3810⟩,⟨Z1058,(R u119 Z1996 119),(R Z2884 u55 55),Z3932⟩,⟨(R Z1286 u73 73),(R Z2191 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4028⟩⟩,⟨⟨⟨(R u79 (R u75 Z544 75) 79),Z4133,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,(R u32 Z1623 32),(R u63 Z2388 63),Z3661⟩,⟨Z922,Z1852,Z2691,Z3848⟩,⟨(R u82 Z1108 82),Z2041,(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨(R u82 Z1334 82),Z2231,Z3337,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4053,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2240,Z3388⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z4138,(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,(R u32 (R Z1630 u31 31) 32),Z2435,Z3684⟩,⟨Z936,Z1868,Z2707,Z3861⟩,⟨(R u82 Z1119 82),Z2051,(R Z2962 u123 123),Z3956⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R u32 Z1412 32),Z2266,Z3517⟩,⟨⟨(R u77 Z654 77),Z4158,(R u77 Z654 77),(R u77 Z654 77)⟩,(R u98 Z1735 98),Z2488,Z3745⟩,⟨(R u18 Z974 18),Z1905,(R u126 Z2781 126),Z3901⟩,⟨(R u32 Z1197 32),Z2083,Z3071,Z3996⟩⟩,⟨⟨⟨Z262,Z4103,Z262,Z262⟩,(R (R Z1469 u31 31) u61 61),(R u77 Z2311 77),Z3587⟩,⟨(R u32 Z793 32),Z1769,(R u98 (R u82 Z2587 82) 98),Z3792⟩,⟨Z1032,(R u98 Z1944 98),(R u127 (R u119 Z2850 119) 127),Z3920⟩,⟨Z1248,(R u34 Z2132 34),(R Z3123 u128 128),Z4014⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u80 80),Z4120,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R u32 Z1514 32),(R u126 Z2363 126),Z3632⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2655,Z3828⟩,⟨Z1075,Z2017,(R u119 Z2892 119),Z3937⟩,⟨(R u18 Z1299 18),(R u75 Z2200 75),(R u63 (R u32 Z3273 32) 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4057,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u75 Z1375 75),Z2250,Z3451⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4143,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,(R u34 (R u1 Z1666 1) 34),Z2453,Z3716⟩,⟨Z948,Z1880,(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z1129,Z2055,Z2968,Z3981⟩⟩,⟨⟨⟨Z187,Z4089,Z187,Z187⟩,Z1428,Z2270,Z3538⟩,⟨⟨(R u77 Z664 77),Z4163,(R u77 Z664 77),(R u77 Z664 77)⟩,(R u98 Z1740 98),Z2513,Z3761⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R u126 Z2794 126),Z3906⟩,⟨Z1211,Z2096,(R Z3092 u59 59),Z4000⟩⟩,⟨⟨⟨Z288,Z4107,Z288,Z288⟩,Z1478,Z2330,Z3594⟩,⟨(R u32 Z797 32),Z1782,Z2604,Z3800⟩,⟨Z1043,Z1955,Z2871,Z3924⟩,⟨Z1260,(R u98 Z2151 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4021⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4125,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u126 Z1536 126),(R u126 Z2369 126),Z3639⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2670,Z3832⟩,⟨(R u18 Z1083 18),Z2025,Z2912,Z3943⟩,⟨(R u82 Z1316 82),Z2223,Z3319,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4061,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1395 32),Z2255,Z3471⟩,⟨⟨(R Z588 u11 11),Z4147,(R Z588 u11 11),(R Z588 u11 11)⟩,(R u98 (R u65 Z1692 65) 98),Z2460,Z3722⟩,⟨Z960,Z1887,Z2733,Z3884⟩,⟨(R (R Z1151 u31 31) u55 55),Z2064,(R u126 Z2992 126),Z3985⟩⟩,⟨⟨⟨Z194,Z4093,Z194,Z194⟩,Z1440,Z2276,Z3553⟩,⟨(R Z695 u13 13),Z1751,Z2539,Z3765⟩,⟨(R u82 Z1008 82),(R u34 Z1923 34),(R u127 (R u119 Z2834 119) 127),Z3910⟩,⟨Z1227,(R Z2115 u73 73),Z3111,Z4006⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4111,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1495 u95 95) u125 125),Z2342,Z3613⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨Z1051,(R u7 Z1971 7),(R Z2880 u55 55),Z3929⟩,⟨Z1274,(R u98 Z2160 98),(R u126 (R Z3228 u125 125) 126),Z4025⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4129,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1617 32),(R u126 Z2375 126),Z3649⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2681,Z3840⟩,⟨(R u18 Z1094 18),Z2029,(R (R Z2933 u59 59) u61 61),Z3948⟩,⟨(R u82 Z1329 82),Z2228,Z3328,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1404,Z2259,Z3493⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z4153,(R u79 (R u77 Z647 77) 79),(R u79 (R u77 Z647 77) 79)⟩,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3735⟩,⟨Z967,Z1900,Z2757,Z3896⟩,⟨(R u32 Z1187 32),Z2074,(R u126 Z2998 126),Z3992⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4097,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R Z1445 u96 96),(R (R Z2300 u13 13) u61 61),Z3575⟩,⟨(R u32 Z789 32),Z1764,(R u34 (R u18 Z2561 18) 34),Z3786⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R u127 (R u119 Z2843 119) 127),Z3914⟩,⟨Z1239,(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128),Z4010⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4116,(R u7 Z362 7),(R u7 Z362 7)⟩,(R u32 Z1503 32),Z2357,Z3617⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2647,Z3813⟩,⟨Z1063,(R (R Z2006 u71 71) u111 111),(R u119 Z2886 119),Z3933⟩,⟨Z1288,(R (R Z2193 u11 11) u59 59),(R u63 Z3269 63),Z4029⟩⟩,⟨⟨⟨(R u79 (R u75 Z545 75) 79),Z4134,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R u32 Z1626 32),(R u63 Z2390 63),Z3665⟩,⟨Z924,Z1854,Z2693,Z3849⟩,⟨(R u82 Z1109 82),Z2042,Z2946,Z3952⟩,⟨Z1341,Z2232,Z3339,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2241,Z3397⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z4139,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,(R u32 (R Z1631 u31 31) 32),Z2446,Z3686⟩,⟨Z937,Z1872,(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨(R u82 Z1120 82),Z2052,(R Z2963 u125 125),Z3957⟩⟩,⟨⟨⟨Z159,Z4085,Z159,Z159⟩,(R u32 Z1413 32),Z2267,Z3521⟩,⟨⟨(R u79 (R u77 Z658 77) 79),Z4159,(R u79 (R u77 Z658 77) 79),(R u79 (R u77 Z658 77) 79)⟩,(R u98 Z1736 98),Z2499,Z3756⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R u126 Z2787 126),Z3902⟩,⟨(R u32 Z1199 32),Z2086,Z3086,Z3997⟩⟩,⟨⟨⟨Z276,Z4104,Z276,Z276⟩,(R (R (R Z1470 u13 13) u31 31) u61 61),(R u77 Z2320 77),Z3589⟩,⟨(R u32 Z794 32),Z1770,Z2594,Z3794⟩,⟨Z1037,(R u98 Z1948 98),(R u127 (R u119 Z2852 119) 127),Z3921⟩,⟨Z1251,(R u34 Z2134 34),(R u126 Z3220 126),Z4017⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4121,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1525 u62 62),(R u126 Z2365 126),Z3633⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2656,Z3829⟩,⟨Z1076,Z2019,Z2897,Z3938⟩,⟨(R u18 Z1302 18),(R u75 Z2205 75),(R u63 (R u32 Z3274 32) 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4058,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R u75 Z1381 75),Z2252,Z3452⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,(R u34 (R u1 Z1668 1) 34),Z2456,Z3718⟩,⟨Z949,Z1881,(R u119 Z2727 119),Z3881⟩,⟨Z1130,Z2056,Z2969,Z3982⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4090,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1429,Z2271,Z3539⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4165,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,(R u98 Z1742 98),Z2525,Z3762⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),Z2795,Z3907⟩,⟨Z1212,Z2102,(R Z3093 u59 59),Z4003⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4108,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u77 Z1479 77),Z2331,Z3595⟩,⟨(R Z799 u15 15),Z1789,(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨Z1044,Z1958,Z2872,Z3926⟩,⟨Z1262,(R u98 Z2154 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4022⟩⟩,⟨⟨⟨Z460,Z4126,Z460,Z460⟩,(R u126 Z1545 126),Z2370,Z3641⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2671,Z3835⟩,⟨(R u18 Z1087 18),Z2026,Z2920,Z3944⟩,⟨(R u82 Z1319 82),Z2224,Z3324,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1399 32),Z2256,Z3488⟩,⟨⟨(R Z590 u11 11),Z4148,(R Z590 u11 11),(R Z590 u11 11)⟩,(R u98 (R u65 Z1694 65) 98),Z2472,Z3724⟩,⟨Z963,Z1892,(R Z2751 u125 125),Z3885⟩,⟨(R (R Z1176 u71 71) u95 95),Z2065,Z2994,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4094,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1441 u96 96),Z2281,Z3559⟩,⟨(R u77 Z707 77),Z1752,(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R u82 Z1009 82),Z1929,(R u127 (R u119 Z2837 119) 127),Z3911⟩,⟨(R Z1230 u96 96),(R Z2116 u73 73),Z3112,Z4007⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4112,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1500,Z2344,Z3614⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R u119 Z2621 119),Z3808⟩,⟨Z1052,(R Z1979 u55 55),(R Z2881 u55 55),Z3930⟩,⟨(R Z1282 u73 73),Z2170,(R (R u126 Z3229 126) u128 128),Z4026⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z4130,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u32 Z1618 32),Z2377,Z3651⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z2682,Z3841⟩,⟨(R u82 Z1103 82),Z2031,(R (R Z2934 u59 59) u61 61),Z3949⟩,⟨(R u82 Z1331 82),Z2229,Z3333,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4081,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u32 Z1406 32),Z2261,Z3495⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z4154,(R u79 (R u77 Z648 77) 79),(R u79 (R u77 Z648 77) 79)⟩,(R u98 Z1730 98),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3738⟩,⟨Z970,Z1901,Z2769,Z3898⟩,⟨(R u32 Z1190 32),Z2076,(R u126 Z3003 126),Z3993⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4098,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R Z1446 u96 96),(R (R Z2302 u13 13) u61 61),Z3577⟩,⟨Z790,Z1765,(R u98 (R u82 Z2577 82) 98),Z3787⟩,⟨Z1023,(R u98 Z1938 98),(R u127 (R u119 Z2846 119) 127),Z3915⟩,⟨Z1242,(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4117,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1506,(R u126 Z2358 126),Z3618⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2652,Z3817⟩,⟨Z1070,Z2011,(R u119 Z2888 119),Z3934⟩,⟨(R u18 Z1290 18),(R (R Z2195 u11 11) u59 59),(R u63 Z3270 63),Z4030⟩⟩,⟨⟨⟨(R u75 Z546 75),Z4135,(R u75 Z546 75),(R u75 Z546 75)⟩,(R u32 (R Z1627 u31 31) 32),(R u63 Z2394 63),Z3672⟩,⟨Z926,Z1855,Z2696,Z3854⟩,⟨(R u82 Z1113 82),Z2044,(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨Z1343,Z2233,Z3341,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1369,Z2242,Z3434⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4141,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,Z1659,Z2448,Z3697⟩,⟨Z938,Z1874,(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨(R u82 Z1121 82),Z2053,(R (R Z2964 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨Z173,Z4086,Z173,Z173⟩,Z1418,Z2268,Z3524⟩,⟨⟨(R u79 (R u77 Z659 77) 79),Z4160,(R u79 (R u77 Z659 77) 79),(R u79 (R u77 Z659 77) 79)⟩,(R u98 Z1737 98),Z2511,Z3758⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R u126 Z2788 126),Z3904⟩,⟨(R u32 Z1200 32),Z2091,Z3087,Z3998⟩⟩,⟨⟨⟨Z277,Z4105,Z277,Z277⟩,(R (R (R Z1471 u13 13) u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z795,Z1777,Z2597,Z3795⟩,⟨Z1038,(R u98 Z1949 98),(R u119 Z2855 119),Z3922⟩,⟨Z1254,(R u98 Z2145 98),(R u126 Z3222 126),Z4018⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u80 80),Z4122,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,(R u126 Z1533 126),(R u126 Z2367 126),Z3635⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2664,Z3830⟩,⟨(R u18 Z1077 18),Z2020,Z2904,Z3941⟩,⟨(R u18 Z1303 18),(R u75 Z2211 75),Z3317,Z4037⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3456⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,(R u34 (R u1 Z1669 1) 34),Z2458,Z3719⟩,⟨Z951,Z1882,(R u119 Z2729 119),Z3882⟩,⟨(R u7 Z1132 7),Z2057,(R Z2990 u62 62),Z3983⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4091,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1430,Z2273,Z3540⟩,⟨Z671,(R u98 (R Z1745 u66 66) 98),Z2537,Z3763⟩,⟨(R u82 Z1000 82),(R u34 Z1918 34),(R u126 Z2799 126),Z3908⟩,⟨Z1214,(R Z2112 u73 73),(R Z3094 u59 59),Z4004⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4109,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u77 Z1481 77),Z2333,Z3596⟩,⟨Z830,Z1795,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨Z1046,(R u7 Z1962 7),Z2875,Z3927⟩,⟨Z1265,(R u98 Z2157 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4023⟩⟩,⟨⟨⟨Z471,Z4127,Z471,Z471⟩,(R u126 Z1546 126),(R u126 Z2371 126),Z3642⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2673,Z3837⟩,⟨(R u18 Z1088 18),Z2027,Z2922,Z3945⟩,⟨(R u82 Z1323 82),Z2226,Z3325,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4063,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u32 Z1400 32),Z2257,Z3489⟩,⟨⟨(R Z617 u80 80),Z4149,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2482 u111 111) u128 128),Z3726⟩,⟨Z964,Z1893,Z2753,Z3886⟩,⟨Z1182,Z2067,Z2995,Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4095,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1442 u96 96),(R Z2297 u61 61),Z3572⟩,⟨(R Z723 u80 80),Z1754,(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R u127 (R u119 Z2840 119) 127),Z3912⟩,⟨Z1235,Z2117,Z3113,Z4008⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4114,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,(R u32 Z1501 32),(R Z2354 u62 62),Z3615⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),Z2623,Z3809⟩,⟨Z1057,(R u119 Z1987 119),(R Z2883 u55 55),Z3931⟩,⟨(R Z1285 u73 73),Z2172,(R u63 Z3235 63),Z4027⟩⟩,⟨⟨⟨(R u79 (R u75 Z543 75) 79),Z4131,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,(R u32 Z1620 32),(R u63 Z2385 63),Z3652⟩,⟨Z917,Z1850,Z2690,Z3847⟩,⟨(R u82 Z1107 82),Z2039,(R (R Z2935 u59 59) u61 61),Z3950⟩,⟨(R u82 Z1332 82),Z2230,Z3335,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4082,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u32 Z1407 32),Z2262,Z3496⟩,⟨⟨(R u77 Z652 77),Z4155,(R u77 Z652 77),(R u77 Z652 77)⟩,(R u98 Z1731 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3739⟩,⟨(R u18 Z971 18),Z1903,(R Z2778 u62 62),Z3899⟩,⟨(R u32 Z1191 32),Z2077,(R u126 Z3004 126),Z3994⟩⟩,⟨⟨⟨Z249,Z4099,Z249,Z249⟩,Z1447,Z2307,Z3579⟩,⟨(R u32 Z791 32),Z1766,(R u98 (R u82 Z2583 82) 98),Z3789⟩,⟨Z1025,(R u98 Z1942 98),(R u127 (R u119 Z2847 119) 127),Z3916⟩,⟨Z1245,(R u34 Z2128 34),(R Z3121 u123 123),Z4012⟩⟩,⟨⟨⟨Z379,Z4118,Z379,Z379⟩,Z1508,Z2359,Z3619⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2653,Z3823⟩,⟨Z1072,Z2013,(R u119 Z2889 119),Z3935⟩,⟨(R u18 Z1293 18),(R (R Z2196 u11 11) u59 59),(R u63 (R u32 Z3271 32) 63),Z4031⟩⟩,⟨⟨⟨(R u75 Z547 75),Z4136,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u32 (R Z1628 u31 31) 32),(R u63 Z2396 63),Z3682⟩,⟨Z934,Z1866,Z2697,Z3858⟩,⟨(R u82 Z1114 82),Z2045,(R (R Z2960 u123 123) u125 125),Z3954⟩,⟨(R (R Z1363 u31 31) u59 59),Z2235,Z3382,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
