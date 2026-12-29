import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2523274 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133602945163411) (lf 1777753) (lf 3522871)) (node (lf 12013756563) (lf 1414163272302936090) (lf 6376087639) (lf 3244397)) (node (lf 1253521) (lf 8560262142083443769480) (lf 130307900137643) (lf 128653330300956)) (node (lf 129204361715851) (lf 123709085573321) (lf 13872528070709319761976) (lf 128658296356966))) (node (node (lf 13356032135) (lf 16443187381) (lf 119311441764505) (lf 3227973)) (node (lf 10268893319) (lf 103916332548252) (lf 194621209395299) (lf 3424633)) (node (lf 30239724199943) (lf 129206509461643) (lf 1974385) (lf 113261912113206)) (node (lf 15906218155) (lf 63227757764691) (lf 1794235) (lf 15906218155))) (node (node (lf 13624500363) (lf 101167352135830) (lf 12765570287955625001034) (lf 3424599)) (node (lf 12416393367) (lf 47834058006599) (lf 1908841) (lf 100065222246416)) (node (lf 1035923583082487942) (lf 14832771277) (lf 1666395641519685682) (lf 136351925076026)) (node (lf 11745444006) (lf 1744981) (lf 3482023) (lf 11745444006))) (node (node (lf 5436219409) (lf 101717107974297) (lf 53332555767837) (lf 3162467)) (node (lf 12550627467) (lf 963883583378350214) (lf 136905372803273) (lf 117657945423896)) (node (lf 15637881001) (lf 53331750412365) (lf 1675405039931916340) (lf 133055269191766)) (node (lf 132503030833297) (lf 1761367) (lf 3162407) (lf 132503030833297)))) (node (node (node (lf 9799024774) (lf 1089973376620322962) (lf 53332287348761) (lf 3506491)) (node (lf 29139004497941) (lf 102816351084699) (lf 12987084341976450695256) (lf 3375473)) (node (lf 15100780697) (lf 58829979639883) (lf 1062978719843958954) (lf 100067235512366)) (node (lf 1053944578930204810) (lf 123709085573265) (lf 136904835801273) (lf 1884262))) (node (node (lf 900812294652502150) (lf 31339772796967) (lf 136903762043081) (lf 3162439)) (node (lf 118209782161559) (lf 175925887434800) (lf 16242262243) (lf 3219847)) (node (lf 10846928735012546469894) (lf 1053962173263995018) (lf 13577380161131920359472) (lf 126456051843126)) (node (lf 15906349229) (lf 120410953392339) (lf 8658034801) (lf 15906349229))) (node (node (lf 112709673787531) (lf 1515577) (lf 121510733439179) (lf 3359067)) (node (lf 1269787) (lf 56630687883271) (lf 66527500755017) (lf 119856431841296)) (node (lf 3825541159) (lf 15906480269) (lf 16443662515) (lf 123159127523406)) (node (lf 3288719377) (lf 5973385237) (lf 3293455) (lf 3288719377))) (node (node (lf 14027202705) (lf 136901614297241) (lf 123709890977997) (lf 3408231)) (node (lf 1286173) (lf 7047028807) (lf 1080992019110232232) (lf 128653061865496)) (node (lf 58827831877675) (lf 62127843434513) (lf 136905641074869) (lf 126458467762266)) (node (lf 1466419) (lf 12617996333166656897046) (lf 3244331) (lf 1466419)))) (node (node (node (lf 581639) (lf 3825639445) (lf 53332287332377) (lf 3408193)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 15101305049) (lf 3391859)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 1639370194860736556) (lf 123156980039726)) (node (lf 4094009387) (lf 132506252353737) (lf 1121530463204868280) (lf 1917034))) (node (node (lf 614411) (lf 1396146674501730326) (lf 136903762026649) (lf 3293515)) (node (lf 12282159239) (lf 175930450837552) (lf 1612345848116068390) (lf 3408255)) (node (lf 127005338443943) (lf 7315497035) (lf 132506990739664) (lf 1490998)) (node (lf 3288719399) (lf 133604958691475) (lf 1056881) (lf 3288719399))) (node (node (lf 918828892453732493) (lf 8120639543) (lf 120410684874907) (lf 3490139)) (node (lf 10537361555) (lf 127007486189767) (lf 13282160193960348811304) (lf 131951059927056)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 16309313715) (lf 133054732320846)) (node (lf 3288670225) (lf 16443416787) (lf 3490077) (lf 3288670225))) (node (node (lf 3422740499) (lf 1116994424628740248) (lf 123709890863261) (lf 3539303)) (node (lf 10537361549) (lf 14027399367) (lf 1630362445917470794) (lf 1245208)) (node (lf 10994520702001000833034) (lf 62128917192777) (lf 2039929) (lf 136354072559706)) (node (lf 63225878437907) (lf 119311441748119) (lf 3522863) (lf 63225878437907)))) (node (node (node (lf 11208302727) (lf 12416622771) (lf 66526963769369) (lf 3522881)) (node (lf 47832447000599) (lf 4094124061) (lf 1859683) (lf 3309941)) (node (lf 12081004712) (lf 113813212455051) (lf 132507057627309) (lf 133052584837166)) (node (lf 7315267629) (lf 8855378520966094717072) (lf 1990875) (lf 136355683172466))) (node (node (lf 11476770955) (lf 101717107859607) (lf 8265118743802991411352) (lf 3490127)) (node (lf 7896026202252887867526) (lf 1745097) (lf 127558852821190) (lf 3539327)) (node (lf 127005875364007) (lf 7315628109) (lf 1085497268139327664) (lf 123157785346106)) (node (lf 96768768688294) (lf 981902380739747986) (lf 3293443) (lf 96768768688294))) (node (node (lf 5301985287) (lf 3825541145) (lf 1810525) (lf 3375457)) (node (lf 120407060603027) (lf 118211393151111) (lf 132506789404873) (lf 85772107743256)) (node (lf 12416589993) (lf 13960339658) (lf 2007157) (lf 123159664394326)) (node (lf 132503030849709) (lf 14564368533) (lf 3227941) (lf 132503030849709))) (node (node (lf 12013707411) (lf 33539064487979) (lf 995415378645057692) (lf 3391851)) (node (lf 1261718) (lf 14564335817) (lf 15906726115) (lf 117658213859356)) (node (lf 129204361732267) (lf 101553901283135817486237712) (lf 66527500640313) (lf 131956428636256)) (node (lf 133602945179827) (lf 118761685926038) (lf 3408183) (lf 133602945179827))))) (node (node (node (node (lf 1138823) (lf 837769598330101906) (lf 53332287348821) (lf 3211577)) (node (lf 14161240211) (lf 1414162721943142426) (lf 6376087631) (lf 3309933)) (node (lf 1843353) (lf 1663051) (lf 15772442827) (lf 131951865233436)) (node (lf 837765199746654346) (lf 132505178595529) (lf 136905641238745) (lf 131956831289446))) (node (node (lf 891803995751907463) (lf 16443220149) (lf 123709622509769) (lf 3260741)) (node (lf 12282175639) (lf 103916332482716) (lf 133606435250403) (lf 3449251)) (node (lf 56628540203047) (lf 1053962173398221003) (lf 62129454063665) (lf 117659958689846)) (node (lf 12685025453) (lf 63228026216531) (lf 133056612221114) (lf 12685025453))) (node (node (lf 909820593553113227) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3473751)) (node (lf 14563877015) (lf 56630687899719) (lf 66528037642343) (lf 102264245534736)) (node (lf 1035927981128999046) (lf 15906513101) (lf 1666395090623021106) (lf 1523770)) (node (lf 1450033) (lf 6241820755) (lf 3514795) (lf 1450033))) (node (node (lf 11879456909) (lf 136901614297269) (lf 53332555702301) (lf 3309923)) (node (lf 14698111115) (lf 1035941177416278150) (lf 136905372803241) (lf 119856968712216)) (node (lf 15637749897) (lf 53331750412361) (lf 136905641320661) (lf 136353804124246)) (node (lf 132503030800529) (lf 48934106587159) (lf 3211559) (lf 132503030800529)))) (node (node (node (lf 1105927) (lf 3825639475) (lf 48934106505241) (lf 3522875)) (node (lf 99516339658901) (lf 12550824107) (lf 12987084341976450695248) (lf 3457393)) (node (lf 15100780689) (lf 50033081278475) (lf 1941613) (lf 113261375242286)) (node (lf 1053944579064422538) (lf 132505178595473) (lf 136905574121688) (lf 131957099724906))) (node (node (lf 1138699) (lf 30239992635415) (lf 119311441666201) (lf 3211591)) (node (lf 12282159251) (lf 1441222253529727024) (lf 1892455) (lf 3416479)) (node (lf 10847144907794660253702) (lf 1679437) (lf 132507057856689) (lf 128655075131446)) (node (lf 15906218125) (lf 133605092925651) (lf 8658034785) (lf 15906218125))) (node (node (lf 95118293049483) (lf 3825655861) (lf 14832853203) (lf 3391835)) (node (lf 50031738724379) (lf 12027664488512367419398) (lf 66527500754985) (lf 123154966773776)) (node (lf 7046766631) (lf 8707854109071898132620) (lf 134706483716307) (lf 126457662455886)) (node (lf 7583703087) (lf 7852499029) (lf 3522841) (lf 7583703087))) (node (node (lf 936845489248239752) (lf 136901614280857) (lf 121510733455517) (lf 3424615)) (node (lf 51131384569883) (lf 5973352521) (lf 1117020816129196200) (lf 131951596797976)) (node (lf 32438747488267) (lf 62128917192781) (lf 136355885498580) (lf 128657491050586)) (node (lf 63225610018867) (lf 12617996333166656798742) (lf 3359023) (lf 63225610018867)))) (node (node (node (lf 2617434119) (lf 7852204085) (lf 66526426865689) (lf 3440961)) (node (lf 1237015) (lf 1548349) (lf 15101305041) (lf 3424627)) (node (lf 1417385) (lf 12175328519691929477130) (lf 1639371844329504812) (lf 126455514972206)) (node (lf 7315234859) (lf 132505178546321) (lf 136904768684216) (lf 133057014022256))) (node (node (lf 2885902347) (lf 1396146124410372118) (lf 136904298930377) (lf 3342667)) (node (lf 14429642887) (lf 630857) (lf 1612345298024710182) (lf 3441023)) (node (lf 100616656707719) (lf 6241787981) (lf 132506990739632) (lf 113262180548666)) (node (lf 1360113478899417126) (lf 133605361377491) (lf 1056865) (lf 1360113478899417126))) (node (node (lf 5301739527) (lf 66524279136281) (lf 14698569883) (lf 3539291)) (node (lf 10537361547) (lf 113812943986823) (lf 13282196222757367775272) (lf 133050571571216)) (node (lf 11879653543) (lf 114912858300615) (lf 16309182643) (lf 136353267253326)) (node (lf 7583703081) (lf 14295916693) (lf 3522845) (lf 7583703081))) (node (node (lf 5570224147) (lf 1116994424628641944) (lf 1008927827197329612) (lf 3211625)) (node (lf 14832345243) (lf 14564270279) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 10994736874783114616842) (lf 53331750363153) (lf 66528306077785) (lf 1785946)) (node (lf 11289920813158069854226) (lf 119311441649815) (lf 3162419) (lf 11289920813158069854226)))) (node (node (node (lf 13355786375) (lf 16443154611) (lf 66526426767385) (lf 3547567)) (node (lf 47832446984211) (lf 4094074909) (lf 63229100089443) (lf 3342709)) (node (lf 1368103) (lf 120410282221707) (lf 131957302050988) (lf 136351119769646)) (node (lf 7315365933) (lf 8855446076609772716176) (lf 1990843) (lf 1982578))) (node (node (lf 13624254603) (lf 100617327796375) (lf 9150562459341049888920) (lf 3244369)) (node (lf 1253401) (lf 1745101) (lf 127558852821158) (lf 83572547584016)) (node (lf 127005338427527) (lf 14027432139) (lf 1990771) (lf 126456320278586)) (node (lf 96768768688294) (lf 1089988771796639890) (lf 3326211) (lf 96768768688294))) (node (node (lf 1216014781417340934) (lf 8120639529) (lf 53332555817045) (lf 3490145)) (node (lf 120407060603019) (lf 127007486173319) (lf 132506789404841) (lf 100065759117336)) (node (lf 11879653513) (lf 13960339654) (lf 66528306159701) (lf 126458199326806)) (node (lf 97318524493969) (lf 16443482325) (lf 3260709) (lf 97318524493969))) (node (node (lf 10403111059) (lf 33539064422427) (lf 6510338139) (lf 3457387)) (node (lf 1286297) (lf 15638077641) (lf 130307900334251) (lf 119857237147676)) (node (lf 102815948431499) (lf 123709085573325) (lf 13872528070710125199448) (lf 133055940280416)) (node (lf 102816485367955) (lf 972895731106496662) (lf 3424567) (lf 102816485367955))))) (node (node (node (node (lf 1204359) (lf 1089971177462849682) (lf 53332287348809) (lf 3326265)) (node (lf 14161436819) (lf 12685107379) (lf 6376054863) (lf 3342701)) (node (lf 1843345) (lf 50033081294923) (lf 15772442795) (lf 136349911810076)) (node (lf 1053944579064430763) (lf 114912858284177) (lf 136905641238713) (lf 133056342933606))) (node (node (lf 84122371432583) (lf 9002857885867424759956) (lf 136904298930391) (lf 3293509)) (node (lf 14429659287) (lf 103915929829532) (lf 15705358563) (lf 3539321)) (node (lf 56628003266567) (lf 981897982156300426) (lf 13577380161132188991536) (lf 119858981978166)) (node (lf 11879686285) (lf 50033618214931) (lf 1056863) (lf 11879686285))) (node (node (lf 1155085) (lf 101167352037526) (lf 12765570287955624935450) (lf 3490135)) (node (lf 14564139161) (lf 56630687948871) (lf 62129454243913) (lf 113259361976336)) (node (lf 1035927981531652230) (lf 15906611405) (lf 16443662563) (lf 117661569302606)) (node (lf 3288719405) (lf 7852433491) (lf 3547567) (lf 3288719405))) (node (node (lf 114910844559501) (lf 101717107875993) (lf 12839352759550854397980) (lf 3342691)) (node (lf 14698373275) (lf 1035945575462789254) (lf 1117024664621465800) (lf 123155503644696)) (node (lf 1400875) (lf 62128917192783) (lf 136905641320629) (lf 1753174)) (node (lf 797232803100295312) (lf 12617996333166656897094) (lf 3326247) (lf 797232803100295312)))) (node (node (node (lf 188423) (lf 4094074931) (lf 66526426882073) (lf 3350935)) (node (lf 810733705035423890) (lf 12550824091) (lf 12987084341976450662480) (lf 3482023)) (node (lf 15100747921) (lf 58829174300683) (lf 62129722712141) (lf 117659421818926)) (node (lf 1417261) (lf 132506252353741) (lf 136905574121656) (lf 133056611369066))) (node (node (lf 221195) (lf 1396146674501828646) (lf 136903762043033) (lf 3342663)) (node (lf 14429642899) (lf 175930450870328) (lf 1612345848116297798) (lf 3359103)) (node (lf 10847144912192706764806) (lf 5436448843) (lf 132507057660081) (lf 131953610063926)) (node (lf 8707709976289488486540) (lf 118211795902611) (lf 1056889) (lf 8707709976289488486540))) (node (node (lf 112711552868493) (lf 3825655849) (lf 14832853195) (lf 3440987)) (node (lf 50031738707987) (lf 12027736546106405347334) (lf 66528037642313) (lf 126453501706256)) (node (lf 3825606697) (lf 1695823) (lf 134706483585203) (lf 128656685744206)) (node (lf 3288702993) (lf 14564368595) (lf 3375389) (lf 3288702993))) (node (node (lf 1204243) (lf 136901614182553) (lf 121510733389981) (lf 3457383)) (node (lf 10478164998020038606868) (lf 7047094345) (lf 1117024664621220008) (lf 133051108442136)) (node (lf 58827831894059) (lf 53331750395921) (lf 134706416484532) (lf 131956025983066)) (node (lf 32439284424723) (lf 12617996332616565440534) (lf 3440943) (lf 32439284424723)))) (node (node (node (lf 4764917767) (lf 7852236853) (lf 66526963769417) (lf 3473729)) (node (lf 47830433718291) (lf 4094124085) (lf 15101272273) (lf 3506547)) (node (lf 1482921) (lf 120410416455883) (lf 132507057873101) (lf 128654538260526)) (node (lf 4094042157) (lf 132506252353681) (lf 1121530463204868280) (lf 136355548954736))) (node (node (lf 5033385995) (lf 101717107957927) (lf 136904298930329) (lf 3359055)) (node (lf 14429905047) (lf 178126521466952) (lf 128108608643271) (lf 3473791)) (node (lf 127005875314855) (lf 7315529805) (lf 132506990543024) (lf 117660227125306)) (node (lf 97318524510375) (lf 120410953375891) (lf 3162371) (lf 97318524510375))) (node (node (lf 5301985297) (lf 3825639449) (lf 14698504347) (lf 3244381)) (node (lf 12550643867) (lf 127008023060679) (lf 13282196226605859799080) (lf 136349106503696)) (node (lf 12416524455) (lf 114363102478534) (lf 133605898215603) (lf 1687630)) (node (lf 7583703057) (lf 14832836821) (lf 3178789) (lf 7583703057))) (node (node (lf 3422773267) (lf 1116994424494424216) (lf 1008927827197329564) (lf 3309929)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 102816082665643) (lf 62127843385361) (lf 66528306077753) (lf 126458870415456)) (node (lf 102816619602099) (lf 118211661586583) (lf 3391797) (lf 102816619602099)))) (node (node (node (lf 11208417415) (lf 12685090997) (lf 123709622509781) (lf 3178821)) (node (lf 47832446984199) (lf 103916399599773) (lf 194620672491619) (lf 3252619)) (node (lf 56628003282983) (lf 129207314800843) (lf 130307833036972) (lf 1425454)) (node (lf 11879686315) (lf 1728595) (lf 1925339) (lf 2031736))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 9150593986187708924056) (lf 3359063)) (node (lf 48929945346069) (lf 14228750536) (lf 127558852591782) (lf 85771570872336)) (node (lf 127005875298439) (lf 14832738507) (lf 1666395641519816786) (lf 128655343566906)) (node (lf 11812593834) (lf 1089990970819895442) (lf 3350935) (lf 11812593834))) (node (node (lf 1187857) (lf 8120639513) (lf 53332555817037) (lf 3514795)) (node (lf 12550627475) (lf 127008023044231) (lf 136904835915977) (lf 102264782405656)) (node (lf 15637815465) (lf 13893189830) (lf 66528306159669) (lf 128657222615126)) (node (lf 132503030849705) (lf 16443416725) (lf 3309861) (lf 132503030849705))) (node (node (lf 12013723795) (lf 1414163272303001642) (lf 6510338135) (lf 3539307)) (node (lf 1286289) (lf 15638143177) (lf 15906726091) (lf 123155772080156)) (node (lf 102816082649227) (lf 132505178595533) (lf 13872528070710125199416) (lf 136354475212896)) (node (lf 102816619585683) (lf 118761685827734) (lf 3473719) (lf 102816619585683))))) (node (node (node (node (lf 1204363) (lf 1089973376486105234) (lf 66526963769431) (lf 3359035)) (node (lf 7748434236364146507923) (lf 12685107371) (lf 1843297) (lf 3285391)) (node (lf 10537345169) (lf 58829174317131) (lf 15772246187) (lf 1277980)) (node (lf 1053937981860438154) (lf 132506252353743) (lf 136905641107641) (lf 136354877866086))) (node (node (lf 756688309946753158) (lf 1499191) (lf 123709622509721) (lf 3342661)) (node (lf 100615582834823) (lf 4094107697) (lf 16242229475) (lf 3187075)) (node (lf 56628540137479) (lf 1053955576194228362) (lf 13577380161132188794928) (lf 123157516910646)) (node (lf 15906250925) (lf 63227757748243) (lf 25636634718) (lf 15906250925))) (node (node (lf 95117487743115) (lf 100617260679318) (lf 12765570287405265141786) (lf 3539287)) (node (lf 7969822186296669536392) (lf 47834057990151) (lf 62129454243881) (lf 117657408552976)) (node (lf 3288670247) (lf 14832738445) (lf 16443662547) (lf 119860592590926)) (node (lf 3288719401) (lf 6241853525) (lf 3383707) (lf 3288719401))) (node (node (lf 114910844559497) (lf 136901614297257) (lf 123709890978005) (lf 3359079)) (node (lf 8043618171440365453450) (lf 5436416071) (lf 1117024664621465768) (lf 126454038577176)) (node (lf 32438747504683) (lf 53331750412305) (lf 134706483601589) (lf 123159932829786)) (node (lf 1080961228892078224) (lf 103366625961301253300994070) (lf 3162411) (lf 1080961228892078224)))) (node (node (node (lf 319495) (lf 4094107701) (lf 66526963769429) (lf 3375425)) (node (lf 954848893111279762) (lf 12550758555) (lf 12987084341976316444752) (lf 3359091)) (node (lf 123155772539024) (lf 12175256455500821782538) (lf 62129722712109) (lf 119858445107246)) (node (lf 3288703019) (lf 132505178579089) (lf 136905573990584) (lf 136355146301546))) (node (node (lf 352267) (lf 1396146674501828630) (lf 136904298930389) (lf 3162443)) (node (lf 118209782145171) (lf 175930450870320) (lf 1612345848116297766) (lf 3383707)) (node (lf 100617059377319) (lf 6241755211) (lf 132506789224625) (lf 136351656640566)) (node (lf 1433647) (lf 133605361361107) (lf 8657969249) (lf 1433647))) (node (node (lf 774704907479523466) (lf 3825655833) (lf 14698569931) (lf 3473755)) (node (lf 50031738707979) (lf 118211393167559) (lf 66528037642281) (lf 128652524994576)) (node (lf 7046832169) (lf 5436465223) (lf 16309313747) (lf 131955220676686)) (node (lf 7583703085) (lf 14832804051) (lf 3391773) (lf 7583703085))) (node (node (lf 1812127763) (lf 833265998702641304) (lf 123709890928797) (lf 3506535)) (node (lf 10478164998020038606860) (lf 7047159881) (lf 1925227) (lf 136349643374616)) (node (lf 58827831861259) (lf 62127843418129) (lf 136355885252788) (lf 133055537627226)) (node (lf 63225878470707) (lf 119311441748167) (lf 3457327) (lf 63225878470707)))) (node (node (node (lf 4765048839) (lf 93091568025198314593337364) (lf 53332287234073) (lf 3506497)) (node (lf 47830433718279) (lf 4094124077) (lf 123709823844560) (lf 3277173)) (node (lf 1482925) (lf 129206509478091) (lf 132507057873069) (lf 131953073193006)) (node (lf 3288702989) (lf 8265082710607389065360) (lf 1990891) (lf 1966192))) (node (node (lf 10403029131) (lf 101717107957911) (lf 136903761928345) (lf 3457359)) (node (lf 118209782145159) (lf 1679561) (lf 128108608413863) (lf 3506559)) (node (lf 100617059360903) (lf 5436448781) (lf 132506722107568) (lf 119859250413626)) (node (lf 96768768688294) (lf 133605092909203) (lf 3187075) (lf 96768768688294))) (node (node (lf 5301985291) (lf 8120639541) (lf 990912328639266970) (lf 3318163)) (node (lf 14698127515) (lf 127008023109831) (lf 136905372803303) (lf 1179664)) (node (lf 15637749927) (lf 114363102478534) (lf 1099011914909499570) (lf 119861129461846)) (node (lf 97318524526737) (lf 16443449557) (lf 3195173) (lf 97318524526737))) (node (node (lf 10134659219) (lf 1531963) (lf 1008927827197264028) (lf 3342697)) (node (lf 1269911) (lf 13490512009) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 96218878664843) (lf 62128917192721) (lf 66528305946681) (lf 128657893703776)) (node (lf 100617462112403) (lf 118761685926086) (lf 3359031) (lf 100617462112403)))) (node (node (node (lf 13355901063) (lf 12416622741) (lf 136903762043093) (lf 3195205)) (node (lf 10268893331) (lf 103916332548268) (lf 194621209362531) (lf 3375481)) (node (lf 56628540153895) (lf 120410416439435) (lf 131957301805228) (lf 102266795671606)) (node (lf 12684992683) (lf 50033618231379) (lf 1925307) (lf 12684992683))) (node (node (lf 13624369291) (lf 101167352135846) (lf 1794139) (lf 3408215)) (node (lf 10330573028832560988168) (lf 1630279) (lf 127008761233574) (lf 95667175669776)) (node (lf 819750800968704134) (lf 15906480331) (lf 1666395641519816754) (lf 131953878499386)) (node (lf 11812593830) (lf 1089990970954113170) (lf 3449251) (lf 11812593830))) (node (node (lf 5435957257) (lf 94300641405253634983526424) (lf 53332555816989) (lf 3539297)) (node (lf 14698111123) (lf 1035945575865450695) (lf 136904835915945) (lf 113259898847256)) (node (lf 12416524425) (lf 1712209) (lf 1675403390463148084) (lf 131955757547606)) (node (lf 132503030849681) (lf 9003002018649834406036) (lf 3326245) (lf 132503030849681))) (node (node (lf 14161207443) (lf 1414163272303001626) (lf 6510338127) (lf 3178861)) (node (lf 1843357) (lf 15638012041) (lf 15906726059) (lf 126454307012636)) (node (lf 129205167055019) (lf 114912858316945) (lf 13872528070710125068344) (lf 1835104)) (node (lf 133603213631667) (lf 118211594469526) (lf 3506487) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1afa3cfc3b307ed 0xaf235fc1d50396 0xbc41ac47a185f2 0x1abc33347a386ba) (w 0x17b23d2c60f0ccf 0x1abc30745ed8d46 0x1de420c86ea8f4f 0x171430c47a98f2a)) (q (w 0x1a8635186a08c33 0x75415847ab8c26 0x1ebe17d835a8f5b 0x17aa215c42b0579) (w 0x130c2bd47b18d5e 0x171c35685a68f67 0x1ede35786ac8f6b 0x12343dcc5a70cb2))) (q (q (w 0x181e35786068f77 0x44431286570bb9 0x19b23dfc2b50f7b 0x1f0e25987c18b82) (w 0x169c3dbc7b70d3d 0x17aa3d9c7b30f8b 0xfd41ae45eb8f4e 0x1f2612482408f8f)) (q (w 0x1e823e5c15709d9 0x1f3e1ad87cd8676 0x1a223e8c33b06b5 0x14a435687d38d5e) (w 0xe1415e47d58b4e 0xc6415e437f86fe 0x1a0634e8680870b 0x1f5e08885110bb2)))) (q (q (q (w 0xad428886810c41 0x1f660bf81c08d03 0xac23edc1230365 0x117c38147dd8396) (w 0x1adc2d347df8eda 0x169c2e286b88fc3 0x1f9614c87028fc7 0x12323f3c2bf06b5)) (q (w 0x11f43ab47e986ee 0x12043b347eb88f6 0xd723f6c7eb0eb2 0x3ec37c47cf8f9e) (w 0x10643ab86e108be 0x1fbe246848b080e 0x12342bcc5790a51 0x183c32c86890562))) (q (q (w 0x1b1c16b86cc8fe3 0x175435385f28fe7 0x3e20f9c11103e6 0x94411645f3816a) (w 0xbd425b84ea8feb 0x15be110856e8fef 0x1fe629b83430a65 0x1fee17882f907f9)) (q (w 0xbc4171837d0579 0x1ffe0ec81bc8ffb 0x864101480182f2 0x200e303860e8407) (w 0x164a402c1390975 0x197432d4807885a 0x18da404c6170cb7 0x197431c46378d1a))))) (q (q (q (q (w 0x16fe2df85fa8c73 0x1822324c6af0c91 0x1d922e1c6510b86 0xaf2405c7730902) (w 0xb5c1aa480d8702 0x2036234880c901f 0x1802359c6b30b4d 0x108421547e38fc6)) (q (w 0x120c24287568857 0x17be2e085ee9023 0x204e23f84850eb1 0x2240ac37b0579) (w 0x1dca40bc0df01c6 0x17da40cc77f08f6 0x2076307881b8d5e 0x1a8c320481f8462))) (q (q (w 0x18f6357863c8c83 0x6f22f8c5c50be1 0x4e4123482182ee 0x1c8c203872e9047) (w 0x18f432c48258e4e 0x20a6216858e904f 0x20ae39382510ef9 0x44430186a90bad)) (q (w 0x20b613482408c07 0x177a417c61d0569 0x1ef22dec1110b7a 0x702108c2b50422) (w 0x202415745df82fa 0x20c607280f88f7b 0x20ce39c847d0e69 0xfe241ac17d0011)))) (q (q (q (w 0x3740044837876a 0x3e241dc0e11073 0x4e40df483d81c2 0x21063578634907f) (w 0x18fc325c6ab0c95 0x1e5a422c4431087 0xd6a423c78909ae 0xb3c1ad484985ae)) (q (w 0x21361c387969097 0x213e3af84d70eb5 0x214609884db0979 0x12c4429c7c10c85) (w 0x17b62f685fa90ab 0x12f22fdc2490b1d 0x4e40e048578272 0xd64172804110b3))) (q (q (w 0xe8c3b4485b86b6 0xa64383485d8f0a 0xabc3d386ac90bf 0x130c25846ad8b4e) (w 0x180e301825e8f4f 0x6f2430c49b0eed 0xbec275486382fa 0x1ada432c5350a66)) (q (w 0xcec1cd46b78cba 0x219e1ad835d05f2 0x147a434c5c10d15 0xaec1cd486b8686) (w 0x35c07c486d8572 0x9cc08a827090df 0x9ce0e482b084e3 0x1a4a438c1c3037d)))))) (q (q (q (q (q (w 0x1abc34746938d46 0x1abe16c835a8d1f 0xab2439c15903c9 0x200c13f48758c1e) (w 0x16d243cc2ad10ef 0x42ea887b8d4e 0x156c2bf487d8222 0x2206355869090ff)) (q (w 0x1a4634886ab0cd1 0x16d62db85b50001 0x123a2dbc2f105c9 0x7c1ad448f8832) (w 0xd742db83589107 0x622442c31f0b6f 0x9443774887833a 0x200c1404889849e))) (q (q (w 0x1d040b6871a9007 0x1d5423f877e9117 0x223e1c182bc911b 0x3e22e2c5c50c15) (w 0x24c07c460b815a 0x224e05580f89123 0xd7244ac5c10bf9 0xc741ae48978642)) (q (w 0x1d2423e87449133 0x1fb640987ed063a 0x1602409c2510561 0x1f4c31a489b8986) (w 0x17062e086148c6b 0x1f4e2d2829910f1 0x1f4a2e0c5c10d15 0x2074117468b83de)))) (q (q (q (w 0x1a3433d47d3855a 0x67c0d181bc8cf7 0x1a360a981bc833f 0x9fa336c8950cd9) (w 0x1aac33c481d83de 0xeea2fcc5f90cf3 0xe0c1ad487987a2 0x227624d84f6912b)) (q (w 0x1ce244fc5c504f9 0x1da2450c73708f6 0x1daa451c77508f6 0x12b2452c77708f6) (w 0x1a9c31748a78982 0x2036233880c8c5f 0x1eb2454c387092d 0x72436847ad8b4a))) (q (q (w 0x6bc0e587178e2e 0x1afe35f87169157 0x1a2238bc5a51135 0x7a4120489b8c7a) (w 0x22be168835a915b 0xaf2458c01d01f1 0xffc1fc82cf083a 0x22d604080f89167)) (q (w 0x22de21182cf07f9 0xf3c24b835307f9 0x22dc45982bd079a 0x19ae351866a9173) (w 0xaf2351c2d706b9 0x841ff48bb88d2 0xf5415e48bd803a 0x23060108356917f))))) (q (q (q (q (w 0x6f2461c2cf06a9 0x841fe48c5807a 0x37c07c48c7803a 0x232e08b81e69193) (w 0x14c429a815d09d5 0x107421182bc919b 0x234616c83fe919f 0x17b611885ed0365)) (q (w 0x91a469c4330579 0x44c13a48d583d2 0x236646783fc91af 0x15b246dc3cf0579) (w 0x23762c585930442 0x115a46fc4671175 0x11241ab47c78f8e 0x238618a83568893))) (q (q (w 0x8c2471c03f06b1 0x164a336c4b10cda 0x58427448e58982 0x164a473c58b0b1e) (w 0x5dc0f3815902ba 0x702474c1bf0382 0x19ec27a48eb8302 0x20561c0881491db)) (q (w 0x502477c38706a9 0x23c6123824102aa 0xad4000887b0c39 0x21ee1c882bc8c3b) (w 0x1d12479c1ff048d 0x23d640887470902 0x23de3a684850eb9 0x23e636384850d89)))) (q (q (q (w 0x1c2e38584850e19 0x23ee3af84850e9d 0x7bc3c281230e31 0x171c2fb822f0462) (w 0x171e2d282b10c1e 0x17de3ad84810ed1 0x23f637084810dc5 0x23fe3af84810ed9)) (q (w 0x1222480c2f305c1 0xaec23b47bd8f7a 0xecc1fc447588ea 0x162c0b0858e88ef) (w 0x169c3db857e9207 0x24163dc84888f6f 0x1104483c64b0d61 0xc2c30e49098b4e))) (q (q (w 0xbc425e490b860a 0x10941fc490d85f6 0x24461a2851c921f 0x6e00d82f70051) (w 0x135c29b42f782be 0xfac413848c9227 0xe941cf861c922b 0xe962608536873f)) (q (w 0x97415885810386 0x234e21788d28c3b 0x244243dc38d10f5 0x245e29b8531034e) (w 0x70248cc2d707fd 0x1834319468d8d1a 0xc4600083110b76 0x12ea319c7e3045d))))))) (q (q (q (q (q (q (w 0x12323f1c13509b6 0x1164482491b86c6 0x247e0a98140923b 0x1ade2d386b70c89) (w 0xad2358c6b10b4d 0xe1c1ac46278c4e 0x191632e86449243 0xa0c491c5c50d71)) (q (w 0x186c30042838b4e 0x24961c3835a8c03 0x249e1fb801f07f1 0x8ca494c2690b1d) (w 0xb8c1fb492b8c02 0xd942454927924e 0x8400f8244925b 0x24c61338592925f))) (q (q (w 0x125a499c42511cd 0x740a04935884a 0x125a49bc23f0482 0x12b249cc3450686) (w 0x564122493b8986 0x24fe03f8240927b 0x137c25d81550b25 0x250e09a84ba9283)) (q (w 0xb82310c6210569 0x251625c84bb0042 0x12fa4a3c2db097d 0x162a3e5c4b90f96) (w 0xc841ac494989ae 0x25360ab84e89297 0x189415a494f8b26 0x1ad635a85a68c4b)))) (q (q (q (w 0x254618b837d06b1 0x12b4259814b09a9 0x254e21289268297 0x19424aac9510579) (w 0x248c2d346518cba 0x122a4abc27f1247 0x241c22147b98f72 0xb141a849078b4e)) (q (w 0x256e16b83f692b3 0xff24aec4d70a61 0x93c158495f8166 0x90400e823e92c3) (w 0x1fa62d787e892c7 0x24523f5c7eb0fdd 0x16cc3de47ef88fa 0x1fc62d687f08f7b))) (q (q (w 0x22dcc5b90001 0x175408840018b76 0x17562eb81108b77 0x4422ebc5d90221) (w 0x177408845d98bb6 0x85e2fa82168223 0xad22edc61f0569 0x1ae42d342b58c46)) (q (w 0x173e35585ce8b4f 0x174210bc6ab042d 0x186c2e545d18cba 0x174e30d85d28b97) (w 0x18a22eec6a70cc1 0x1a9c2f045f58d4e 0x179e35385e68bc3 0x176a2eac6a90ba9))))) (q (q (q (q (w 0x1a742eb45db8d52 0x186e34e86208baf 0xad22ecc6870bb1 0x195c2e442b58d0e) (w 0x187e32b86308b93 0x18922dcc6570b71 0x18342f246218cae 0x181630686048bcb)) (q (w 0x1fda000c60d0001 0x16ac3f5460d82ae 0x1896001885a8c47 0x2562314c8530959) (w 0x13ac29b46318612 0x195e28e81a70226 0xc641ac465d919a 0x1a1e14c82ac8cc3))) (q (q (w 0x14d234ec3091211 0x132c3df46a7868a 0x2c448f44c98992 0x23c2265c241047e) (w 0x183a354c00500fe 0xc541ac46ab8f6a 0x1fae42184468d73 0x14c429b81a70a39)) (q (w 0x214e2b189488fef 0x216e24b833d06b1 0x912484c07f0771 0xac248ac0b1027a) (w 0x183c157491f8d56 0xac43d5858092b3 0x14c40e184c112cb 0x1407349678a6a)))) (q (q (q (w 0x804055824092d3 0x25b626b891692d7 0x214a4b7c1e90f91 0x19443374971885e) (w 0xc2416284ad0882 0x1aae35582ac92e7 0xc4bac2e506b5 0xfa24bcc32912ef)) (q (w 0x19cc268497b8132 0x19ec32144d18baa 0xb1424d83e509e2 0x2512339c3a30612) (w 0xe741fc497d89ae 0x9242ac858e92ff 0xac42e085289303 0x1aa604286a88b83))) (q (q (w 0x110415f839d07ed 0x261605283f89307 0xef24c3c5bd0d09 0x26261fe83f700fe) (w 0x136425c498b85aa 0xb5425c498d85aa 0x264605283fc931f 0xb1e163800d07d5)) (q (w 0x15ec2c082130abd 0x157e05483fc8427 0x264e199832f06a1 0xd44018800d0001) (w 0xc9e19f8326801b 0x119630d865508c9 0xc4a32ac3650f75 0x19da189c3510062)))))) (q (q (q (q (q (w 0xbd425d49958b7a 0xb741fe4997897e 0x266e30782b09333 0xf924cec0810481) (w 0xae44c5499f858a 0xadc26c87f69317 0x26860ff823e89b3 0x11ae236846b0579)) (q (w 0x11b612485590b19 0x5ce2eb85e902e5 0x20ba2ebc2f511b9 0x4fa189c3130c5e) (w 0x17a625d84b90042 0x91c1228219040d 0x268e058813d0c5f 0xaf23e6c3cd0f99))) (q (q (w 0x107c15e49a589c2 0x137425c49a78852 0x263e26e898e9353 0x26ae25c82f31289) (w 0x10de21b84310579 0x25244d6c3db11b9 0xd043d049af89ae 0x138446e47a187aa)) (q (w 0x145429849b18572 0xae417d88dc9367 0x16ec2f38170936b 0x1acc349853c82e3) (w 0x26de0fe82468bcf 0x24d24dcc2630b1d 0x15b24ddc33b067a 0x242a4dec4e9022a)))) (q (q (q (w 0xe8c4cf49bf8136 0x26ce43d89b2933f 0x26e235bc6b7133d 0xbe426c49b98aca) (w 0x2706251898e89b3 0x12e24e1c31d06b1 0xacc16649c585ae 0x1bc00083110c5a)) (q (w 0x11042218015006a 0x163a000c3e907ca 0xc0c1ae40358ad2 0xace1e882bc80df) (w 0xc4627184d70281 0x16f2316c40912f5 0x15642ca497b83a6 0xf9400a82cc8b2b))) (q (q (w 0xe8c000401587d2 0xae416789888003 0x176e2ed862a859b 0x7ca315c1cf12f5) (w 0xbd41ad41f38416 0x25ee17a83548417 0x271e1db80af07f1 0x203c4e4c33f0a61)) (q (w 0xd624e5c37d09ae 0xdf444749cd867e 0xe0c27087f6911f 0xe0c46149cf857a) (w 0x27461db83f89187 0x195a4e9c1590a6d 0x27243fb4657867e 0x195e32b88cc9393))))) (q (q (q (q (w 0x1fda4eac0a30481 0x165c4ebc35b05ea 0x236a4ecc383056e 0x192400048db867a) (w 0x624486590c7a 0x123234cc6210d31 0x5bc27b49db880e 0x4f416d84bc82df)) (q (w 0x277e16d835a93bb 0x225a4f0c3cd0779 0x1fc4ad49e385ae 0x1f2a4f2c2d707fa) (w 0x1a524f3c4b905fa 0x15642a046958c8a 0x137c136859293d3 0x26a616889a884db))) (q (q (w 0x12342c085230561 0x1ed432d86a10c1e 0xfa2291c7e10d66 0x10ac4c849eb8746) (w 0xe8c1f2442b85ae 0x1f163e285809323 0x27b6220884307d9 0xa024f7c2bf11dd)) (q (w 0x270c4e749f18b86 0x27d61ed82bc93e7 0x12e24fbc5c50501 0xf5c2b649f989ae) (w 0x914055820693f7 0x32c22149fd847e 0x280603f800893ff 0x2cc07c4a03803a)))) (q (q (q (w 0x281e16c83fc940b 0x842504c0fd0d81 0x5340cb83370792 0x1cba0cbc0ef01da) (w 0x83c088421184ba 0x1c2219bc19b04b6 0x5940de43c980aa 0xd72505c2810e13)) (q (w 0x114646882d908a2 0xff4506c3cd0f9d 0x16ea507c8d105b2 0xaf2508c1c5038e) (w 0xab2237c47108de 0x164a12ac29504aa 0xbde00d82f702c6 0x11c63da829912b1))) (q (q (w 0x6f24acc1df0379 0x27c07c452d8a5a 0xf341dc4a1381be 0x1a340a181c0942b) (w 0x26441d18844942f 0x22ee1ea88ba908b 0x28660df88870381 0x286e21789b311a5)) (q (w 0x12ea50ec1df037d 0xf344844a1f8262 0x288619d83289213 0x1fae1d187eb133d) (w 0x210e223884307c9 0x84a3d2c7a5095d 0x130c4b242138d32 0x55c0a146998396)))))))) (q (q (q (q (q (q (q (w 0x267e02a872092cb 0x93c415842d0dc9 0x289608d81c09447 0x162a513c2d906ad) (w 0x26f447349ad935a 0xfbc3e749bd91ba 0x28a61c1835487df 0x812348c6910a79)) (q (w 0x280c1fe4a2b8436 0x6840de4a2d87ee 0x28c605688c8945f 0xaba519c59d1431) (w 0x93c3e94a359006 0xac23e9c2990b4a 0x27841fe4a37903e 0x28ee16c88d11473))) (q (q (w 0x286251ec07d0011 0x7c00e835d0fda 0x28ca3f6c0030166 0x11541ae4a3f84ee) (w 0x28fe51f8a418042 0x28861ae8a2106b5 0x290e0e0803d1431 0xd6c3e6c7cd07f9)) (q (w 0x207e40f82ac948b 0x291e2d28299049e 0xffc1fc82f305c5 0x21f2525c3b51493) (w 0x4dc50c4a4d8322 0x294609c8244949f 0xe6c1dd834108ad 0x1a425d852f10da)))) (q (q (q (w 0x16742cc81bf0952 0xd6417882e50272 0x2c4004831f06ba 0x223407c80b50156) (w 0x295623e876494a7 0x11ac0874a578efe 0x295c05283f508ae 0xbc407c81bf00d2)) (q (w 0x223418f835d06b2 0x1694444881e94b3 0x296e42f8742903f 0x11ac4d68731103e) (w 0xfcc4b285a108ae 0x2942cc82d707ea 0xd6417880f90126 0x1d9408d831f06ba))) (q (q (w 0x22343bf847d14b2 0x28c4004481f94a6 0x1fb240fc81f14ae 0x223407c881f0b42) (w 0x2451f8832903f 0x207c07280e301be 0x243f68451111a 0x207c07280e301be)) (q (w 0x2cc5074451911a 0x114622888188fdb 0x55402086a30285 0x285a40fc1bf037a) (w 0xd6c1ac82d70082 0x28fe1278a369067 0x2cc529c0ad0011 0x12fc0ab813e94af))))) (q (q (q (q (w 0x27344664a598972 0x288e511872694bb 0xb6446883cd07f9 0x1de41c586ca94bf) (w 0x13da530c1cb0392 0xb5c25f406f80de 0x2996274858c94c7 0x902533c2d714b1)) (q (w 0x50408a8155040e 0x205c40c4a698c5e 0x29b651c83fe94d7 0x29ae07b8a0f14d5) (w 0x28da537c1ef0a81 0x129c2844a378b4a 0x176c1654a718b2e 0x48c0e58a3e8597))) (q (q (w 0x29ce1a0839a8bb7 0x169438e85db0de1 0x3e4052809308a2 0x29ac2f9873114d6) (w 0x29d644085408bb7 0x1b8a53bc5f10365 0x1c3a53cc6e508f6 0x8b2388c71108f6)) (q (w 0xc7c0044a7b83de 0x171a53fc6a314fb 0x168439d81cb049e 0x1b9c38987290126) (w 0x17cc53f8599014a 0x3e451880b308a2 0x25822e3ca6b0bb6 0x19f430c89618396)))) (q (q (q (w 0x166c450816d09ee 0x10ac53c83030b4a 0x229424c835b0676 0x2b400483210952) (w 0x29ac2f980b314b2 0x228c351845105ae 0x1c9219dc5db0b8e 0x1c42215c72708f6)) (q (w 0x1f3448c467d88a2 0xd6c215867d0676 0x171c45182d70d46 0xcee53585f30bb6) (w 0xb5c3518a451231 0xfbe1e683ee8857 0x8c22e3c5eb0365 0x291c38145db849e))) (q (q (w 0xcec375873f08d6 0x1f1c2d080a50126 0xd741678a6b1032 0x196c247877e8677) (w 0x169412982310bfe 0x12c43c4425388b2 0x130411885fd0f82 0x1e742c7858b0492)) (q (w 0xafc3fe83db04a6 0x24c19d86f106be 0x2b40598a7f014a 0x1f1c1ae835907e6) (w 0x17cc3988a6b1032 0x48c38e425394d6 0x94c39884510f12 0x17cc05680b314fe)))))) (q (q (q (q (q (w 0x2cc53e8a6b1032 0x29ac07c8819015a 0xbf417a83fc84a7 0x114602a86ca8677) (w 0x163c481821d04dd 0x17ae4c08540891f 0x212a129c2531119 0x2ac00445fd8ff6)) (q (w 0x1c05c467d8162 0x19f407c47118006 0x1dfc1298a548f8f 0x8fc0588a3c84a7) (w 0x48c3ba47cd848a 0x1ff616988948ff7 0x12ea40cc38313ad 0xd7c1d2488d89ae))) (q (q (w 0x22562408772874b 0x2ac450c8b50481 0x1f4e0f787d29147 0xca2452c11b11a9) (w 0xbd417248b5867a 0x125433088d291ab 0x260617982e48cc3 0x103415887ab0e2d)) (q (w 0x14fa4ebc5a504ba 0x13842984a458936 0x1d3c02a86d0948f 0x29ae1b4852894ab) (w 0x28223fdc7fb0e4d 0x4545324a0980aa 0x29e62d8879694cb 0x3ce24b80f308f1)))) (q (q (q (w 0x81244fc89f0b4d 0x702102c2910b36 0xd0c28e4a7f826e 0x2a0e29985371503) (w 0x27e04f80dd01f1 0x6fa542c28f0381 0x265c1704a8783b2 0x2a2e25184be9513)) (q (w 0x12fa546c28901f1 0xf3c1dc4a8f857e 0x7040bc8a189523 0x5640aa81be9527) (w 0xd9c1bb874e952b 0x2a6622f8706952f 0x6fa54dc83b0e71 0x109413a4a9d826e))) (q (q (w 0x106436c4a9f821e 0x10643714aa18e0a 0xcec2c54aa38ee2 0x21ec29b4aa59266) (w 0x2aa610c8246954f 0x1bd2555c0550e65 0xd4237ac73908be 0xedc5244aad8612)) (q (w 0x22f40108a38955f 0x2ac609b82469473 0x43a559c3ad0579 0x267c3604ab581ea) (w 0x28f651e80f8933f 0x1d1a55bca990ee5 0x1e2255cc6c900aa 0x1b5a55dc55d0992))))) (q (q (q (q (w 0x166c5364abd80aa 0xa4403e820494db 0xc2c182839e957f 0x2b0609d81c08617) (w 0x2b0e15b82b908f1 0x6fa562cab70efd 0x740df4ac78276 0x163c17e894c9593)) (q (w 0xae44a74acb8b1a 0x253e565856d07ae 0x14921cbc2bb072d 0x2b3e0e58acd8986) (w 0x125a568c4d70a65 0xc242224ad390f6 0xe4e1c982bc95ab 0xb8a348c6910959))) (q (q (w 0x2b5e1de8989000a 0x16240b082fd09d9 0x2b6e0b684f295b3 0x6fa56ec4df0975) (w 0x2b7e09884bb02ba 0xa8a570c38906b1 0x1dfa150c2a1022e 0x93c48f42a38b66)) (q (w 0x1f0c35a4ae38b66 0xe8c4f647c38936 0x2b9617d84ec93db 0x1b920d4c1a910c9) (w 0x1df2573c407081a 0x2b9e57386ef0812 0x2ba63ac84190dc1 0x86c2a68085040d)))) (q (q (q (w 0x13a429781bc8a9b 0x28bc2994aeb85f6 0x2ba43b1453383b2 0xc243c84a2f95ce) (w 0x1b7c204874495d3 0x2bbe10d823e95db 0x2bc6234831b08ad 0x2bce1fb82f5124d)) (q (w 0x6f257ac81506b1 0x1a542a14af78302 0x6fa34ac3a313d6 0x2bee0ae8af982ae) (w 0xd6a57ec83b0be5 0x2062575c8d515d6 0xca43d14819856e 0x138c5414aff856e))) (q (q (w 0xfdc17a85929603 0x24261f8890885eb 0x27aa1c1c383148d 0x2dc55849eb8902) (w 0x18c624186309563 0x2b3a496c5af1259 0x16cc1564acf8b52 0xbd621482f49607)) (q (w 0x1ada4d1c0051345 0xc40f46b78906 0x20ce0018832903f 0x1eca580c1131601) (w 0x121416347b38b52 0x1fae24187ea858f 0x2a7a421c4811085 0x156c55d4a9f818a))))))) (q (q (q (q (q (q (w 0x2aee2d989048ab7 0x259a4b9c48512e5 0x16b430e49678b5a 0x623d80008c3b) (w 0x2642316c47d0c59 0x10a416649918902 0x29b62d08a6c960b 0x2582496c47f1259)) (q (w 0x120c34e49618b62 0x211624088448d3b 0x19ca4f6c48113d9 0x16c434c4673890a) (w 0x2bae3468aea8d33 0x12ba583c1370c5d 0xc4b44b098936 0x1efa585c0f912d3))) (q (q (w 0x2592586c50f0a1a 0x1b5a4b2c021096e 0x1bda587c75506ce 0x1472588c6bd06ce) (w 0x4bc08c4b13856e 0x6240de4b15837e 0x2c6616284b0962f 0x3e258dc5070379)) (q (w 0x140a04b1d902e 0xb143c44b1f840e 0xb8c1fe4b218eaa 0x4e409788649647) (w 0x2c4c2754b25837e 0x2c9e09c8aca9627 0x91a594c0d101f1 0xb92595c0ab0402)))) (q (q (q (w 0x16da596ca2115fe 0x14142544b2f8082 0x12ec4cb84ec8a0b 0x1e24261879c89db) (w 0x2cce2838a209663 0x4a259ac8170be5 0x265426945e38bc6 0x2cde26b858c932b)) (q (w 0x2259cc2c3073d 0x1d2259dc7cd026e 0x90259ec6cb06d2 0x232259fc58d0436) (w 0x2a2425f48c98156 0x2676055899c9513 0x2d0600183210b6d 0x228659d867d1141))) (q (q (w 0x2d0e00488171125 0x1d625a2c0051675 0x1dec5a3c76713d6 0x2d2e29783589693) (w 0x13da5a6c4bb1512 0xd243fb4b4f8612 0x159c2ab4b518a62 0x2d4e2ac85568acf)) (q (w 0xa25aac1790371 0x18341ad42ff85fe 0x2a41204b57837e 0xb2e20982ca96b3) (w 0x15b25adc1f50231 0xda43a84b5d87a2 0x6440b84b5f8da6 0x2d86047822482e3))))) (q (q (q (q (w 0x2d8e1e983d10449 0x25ea5b2c3db1379 0x9024bdc4e905f6 0x26860ff89a1003a) (w 0x740998b5b0481 0x2da6315862696cf 0xfe41ff82f3117d 0x2dae20689ea917f)) (q (w 0x2db617d82f90b25 0x2dbe0ff81f50ad9 0x7f4148807b0481 0x2dce09781be96e3) (w 0x902589cb131505 0x4e411f4b75815e 0x91409a8b5a96ef 0xe1c29b4b798482))) (q (q (w 0x27ee4fd859296f7 0x2d45284b7d8b1a 0x28640208b4c96ff 0x268c09c8859037e) (w 0x7bc1174b4d8952 0x98c13381189703 0x1d2c09187209707 0x7de0fb823e970b)) (q (w 0x1b0a5c3c4d70bd1 0xc243b34aab9556 0x1543a84b898e92 0x48c3364b8b8da6) (w 0x1c7c0b6872a8cdb 0x2e3e05c80f8971b 0x2c5a5c8c5ab0f75 0x169a58bc1430006)))) (q (q (q (w 0x48c3c34a7794ee 0xbe43cf4b938e5e 0xbc526479f85e2 0x4dc3ec4a4d8366) (w 0x11462288748972b 0xaba5cbc3d70add 0x28407c4b998396 0x7b60f682329737)) (q (w 0x2cea1a4c3490a3d 0xe8c537451f8156 0xaae53c82aa94df 0x2e762d885ad0f29) (w 0x94a5cfc251123d 0x45c46b4ba18206 0x11164f8844491af 0x2c0a3fac6010fe9))) (q (q (w 0x105448d49f184ba 0x2c0e05382449237 0x251a5d1c53b13f9 0x3c0964ba58276) (w 0x4c095400f8366 0x12ec57d84ec8257 0x16ec2f0800e825b 0x1a0619c8680801f)) (q (w 0xd62501c31f1405 0xc744904ba7863e 0x2b760988adc9753 0x2eae56881a11505) (w 0x28824fbc9f70b4d 0x285c0018bad8042 0x7545354baf8382 0x248e4918a0a94d7)))))) (q (q (q (q (q (w 0x282a5d8c37b0d71 0xdac5b44a0b8b8a 0x282e505865e96d3 0x27fa5d9c815092d) (w 0xf142b04bb588be 0x17862f085ba878b 0x255a5dbc4e1154d 0x29cc1ac4bb983de)) (q (w 0x117c3dc4a738f46 0x12cc17484d49777 0xd1415e42e9895e 0x227e0b6889e89ab) (w 0xf1629f83c50a85 0x16f42ee869b093a 0x59c0d94bbd8b76 0x14dc28c89a4977f))) (q (q (w 0xe3c1c949a58a6a 0x2bdc59d438f934a 0x2bde0b6827c8727 0xa0413e807503e5) (w 0x2b2c10d894e80eb 0x2f0624d854283e7 0x144a4a1c1611285 0xcc42894987930e)) (q (w 0x2f0e34285128663 0x13da3eac4c30fa9 0x2f1624d86b10cf2 0x27f2491c1c31245) (w 0x9443794bc7825e 0x2f2e0df871c9793 0x2f360e1811b0362 0x2f3e12681d10561)))) (q (q (q (w 0x1fba5e8c1d70379 0xb06160840506c6 0x276e3ce8b0f13b5 0x2a5c36283650da1) (w 0x2a5e1b386cc8da3 0x12241bb84070f29 0xf6c5b74bd38916 0x1ed4307827297ab)) (q (w 0x2f661b3874697af 0x16341ea82fd0871 0x93c35d4bdb8b1e 0x78c29b4bdd8d82) (w 0x1b6a5efc38b09c6 0x1b22108c8890422 0x76c5b94be186ce 0x2f960e586ac97c7))) (q (q (w 0x78e0f081e30231 0x2f9e09182c50f85 0x2fa636a82510d81 0x2fae15782ad0392) (w 0xc9e0208501064d 0x189a280c5b50cfd 0x1bda230c46308c2 0x27f2231c7470196)) (q (w 0xa5c088467f826a 0x2fb6310825704b6 0x6b25f7c4d70b25 0x72436041ad8526) (w 0x186c31d837897e3 0x186e445878e86f3 0x2d6231dc2990d79 0x2e7a445c26103f2))))) (q (q (q (q (w 0x2f925f9c5ad0396 0x2dbc2c74be58b62 0x229e453859297eb 0x1c1255ecabd0ea9) (w 0x9443a94bc99792 0x92c2de4bf78e42 0x2fee28a895c97f3 0x2ff60f783a30a85)) (q (w 0x11c2537c55914dd 0x159459b44718b66 0x33406785b897ff 0xfa459c83ea8b73) (w 0x10dc4478bfa9673 0x9a426b85930862 0x30060ce811897f7 0xfea3dbc4070f6d))) (q (q (w 0x7a44ea43fb8802 0x1b7c20c875293ab 0x301620c87409807 0x301e37884190f39) (w 0x1232602cc050db9 0x10243b24c09961e 0x301c6044c0b8de2 0x303620486e69813)) (q (w 0x84a607c5690871 0xdc419986a10796 0x241435984c30f66 0x279c1fe42139722) (w 0x304e023806a9823 0x305605780b70011 0x1aa281c5030d45 0x36c22b4c178036)))) (q (q (q (w 0x304616b8c1081b7 0x30663a1816d0f21 0x256c4c58a03101d 0x27144f387cb15ca) (w 0x19fa3e5c4ed05ae 0xf444c4467f822a 0xff2407c2d712b6 0xbcc21e498985ae)) (q (w 0x1f12179c3f907fe 0xb5c3e7443d8986 0x1bd637a87369317 0x240239bc4db1505) (w 0x502501c01f07e6 0x2c7c4fe4c1b8042 0x100448e49fd926e 0x4d40ae84ba923b))) (q (q (w 0x1bac204875e826b 0x1b742048734963f 0x2409e87cc983b 0x308601f85b6983f) (w 0xfbe45e83ef118d 0x308e36a80550ea5 0xd220b1c16305fd 0x120c55641ab8356)) (q (w 0xd262d88a6a85ff 0x2cfa23dc47b1769 0x16c43ee4a6b84c6 0x11fe23f891a8fbb) (w 0x2eda48dc5a91599 0x11f45e94aad8572 0x2cfe2428be6959b 0x2ce223ec47d13b5))))))))) (q (q (q (q (q (q (q (q (w 0x16ac23f49db8902 0x2b562418ad488ff 0x1a5217cc2f91369 0x16b45cf44818902) (w 0xe3e0f0838e8d2b 0x1b5a1cbc2b9072d 0xe8c5c549b586ee 0x39451c8afc9673)) (q (w 0x68408c4a39816a 0x2e7e08d823c9717 0x12025dac0cb0e01 0x32c3834bb78936) (w 0x2f9e1e6845697a7 0x1da2612cb310f89 0x309e1f589eb058a 0x30a637f80cb0ed1))) (q (q (w 0x13b2615c1fd0011 0x101c39c4c2d8272 0x2c4c43247358e6a 0x2c4e612879690cb) (w 0x30963bf84070ec9 0x21920d4c1a910c9 0x90257cca8315f2 0x2a8437e4c2f816a)) (q (w 0x2f1e08a8bc69863 0x298c60881570f95 0x140e28187cb938a 0x24924bfc40112fd) (w 0x5b4141492585ae 0x1d7c20387789823 0x1cd43a04c338f2a 0x30d622f87708e6b)))) (q (q (q (w 0x12ca264c55d0991 0xe7415f8543114a 0x85a452c3f907fa 0x26d43dd40898112) (w 0x229624d88a4842f 0x2c4a61bc20116e9 0x2bc41b4c39980e 0x30ee12e8698906f)) (q (w 0x30e461ec25d0de1 0x30fe07e8ac49873 0x29c41ac81a710d5 0x21ae0c08321037a) (w 0x1e5c61c8101042d 0x31060208358842f 0x30943c880a91149 0x121c2cf87890f36))) (q (q (w 0x19ac35888810802 0x166c61c82170d66 0x18ac14b86ac842f 0xf2c31086270222) (w 0xdac1b887890f66 0x2e44482825b04ae 0x1e5c10b87431626 0x91c042862e8f67)) (q (w 0x19ac3d38788914b 0x46c1fe82bf0d66 0x2a420083f9114a 0x1ecc61c84070eca) (w 0x91a10bc797042e 0x19ac3d3811b0aa6 0xff415f87890d66 0x101c3b280a907f2))))) (q (q (q (q (w 0x30e410b87b30802 0x171c15742178f2e 0x1e9e29d8a688b8f 0x100420383f90ec9) (w 0x2c4e03d80088f67 0xac2505c1c31415 0x1841b986ad17da 0x1e72030c7b50c1e)) (q (w 0x17cc3b24217842e 0x24144bf844297db 0x155a4bfc7e10ca2 0x3840044b97972e) (w 0x310e051810e9873 0x1d42622c3dd01e9 0x76408c4c47858a 0xae41e68b229893))) (q (q (w 0xdf40284b23877a 0x2f061d18bc080a3 0x27ac1f58c470f09 0x1c05a8a68988f) (w 0x2c8e5918a489897 0x1b5c22d845d00c1 0x1864828b910e86 0xc841ac852d0a11)) (q (w 0x441cf45098302 0x1d941f583e905ce 0xe7e07d86f08023 0x2e4422e88910021) (w 0x101c3f08645120a 0x462f9802b0eca 0x1f1a296c1dd16e5 0x2e5c4e340118022)))) (q (q (q (w 0x2461b82010d52 0xafc1ad8b2096e7 0x19141af879b1322 0x313620387e10f76) (w 0x156c2de825b0b01 0x4bc0dc455b8aba 0x443b94c4f83ba 0x31461f487648023)) (q (w 0x1e42629c5a10021 0x1e243cd8c19113a 0x24c05a8c50913b 0x115c1ce86a914d2) (w 0x241422c87e10c8a 0x3144181889c98a3 0x442ce86b10cf2 0x301a44ecc530e3a))) (q (q (w 0x1d9441b8a690152 0x4444e8401080e 0xea4447489d98a6 0x24fa628c5b706b2) (w 0x6342ad493f810a 0xd8c0ef862715f2 0xf2c6288755161e 0x126c22b839d0bce)) (q (w 0x1ed434f87890f22 0x2f0a57cc33308b2 0x13040c9857b0ab6 0xc0c4e484f109ee) (w 0x19e41af833315f2 0x24143dd849b0d3e 0x1e6c3c887b50d62 0x2274290859d0f12)))))) (q (q (q (q (q (w 0x2fb22adc2170022 0xd6a2adc55b080e 0x2d41fc457b911e 0x442cc855a913b) (w 0xd5644783548023 0x4441c80e10021 0x2c8a41cc5a30ab7 0x30644fb4af9816a)) (q (w 0x1ab25e1c74310be 0x1c743a1885f1246 0x38c00480d91786 0x4441c80e50192) (w 0x1dca41cc59f01b3 0x312a491c765189a 0x2be241cc9231072 0x1c49188390a12))) (q (q (w 0x129e25380d9042e 0x121c48280d11589 0x142600884a70012 0x2c4c3d980830011) (w 0x167400884a70a12 0x2f6436440d981b2 0x240698ab6894f 0x1bd460887008a13)) (q (w 0x241241cc1e901a6 0x14263b284070a12 0x155c2ac87c90f6d 0x1424040807b0106) (w 0x3640088765094a 0x2dcc41c88f080f7 0x1c7425280c9016a 0x32405a897f08be)))) (q (q (q (w 0x1dcc243807b0022 0x1dca284c55b01b2 0x222c603406180c2 0x25643ff80610232) (w 0x44004803d0a5a 0x85c06c850900f6 0x2e5c5ba40618ab6 0x20404189c70a13)) (q (w 0x364008807b00c2 0x165c06c8599094a 0x126c5a7401181b2 0x1ee008879c80c3) (w 0x2e9a06cc249173d 0x1684519455b8716 0x3fc07347b78006 0x1ede09b87b68f93))) (q (q (w 0x20e60028a410c5d 0x23da491c5990162 0x7242e3816d0b3a 0x1bdc39986c50532) (w 0x1d9408d8485020a 0x1412985a50c5e 0x248c38580d70162 0x25fe08282529247)) (q (w 0x3943db85991245 0x109422983f88f6f 0x1ede12987b7016e 0xd741ad837b0651) (w 0x28ce3db880a9247 0x1400187c904a5 0xa3614682469483 0x10941fe80211482))))) (q (q (q (q (w 0x94c3db8a33016e 0x28ce05880f88f6f 0x7a457b47b78f6e 0x46c30782470c0e) (w 0x5b42d285c7055e 0x2c4e18a88d295f3 0x1bdc399829915f1 0x1d9407f81c9090a)) (q (w 0x18bc47b81370e16 0x1412985990b3a 0x20c44bf88f90162 0x166441c470b8162) (w 0x2c438580f901ca 0x20e60ac81e68e17 0x23de3ce89d70de1 0x17ca4a3c13d128d))) (q (q (w 0x18bc57cc8bd08a6 0x20c438580b7000a 0x1c2e2cc870b016e 0x1c725a7c4a9097d) (w 0xb2c2c04b73957a 0x184c33386a1095a 0x1eb41b783750c1e 0x169426181d50b82)) (q (w 0xe1c32b42cb84ba 0xb2c47f89210ffa 0x17dc2cd87610936 0x1edc3b188110016) (w 0x40c47e897f0d8e 0x29042cf875d04a6 0x225400188f50f8e 0x4f4146436f8e16)))) (q (q (q (w 0x19f43e38a4106de 0x29021b7c70b0006 0xdbc38585f30b36 0x1c2c52085f286eb) (w 0x1451d45f786de 0x17cc51c828c8e17 0x17dc1b780b7000a 0x120c3b9428d86ea)) (q (w 0x2b64121436f8eaa 0x90e5318555097a 0x3e21bac85f15ed 0x9742e0448381c6) (w 0x7e42b345558986 0x15562d285548acf 0x17de2cc80b51015 0x22ca3dbc09101e9))) (q (q (w 0x20461bd88150756 0x155c212841d0add 0x8041db89c7186e 0x2044471456f84a6) (w 0x12942b780090be6 0x17dc14682530b2e 0x1b0a2b7c5991016 0x18ee15687ad0c76)) (q (w 0x45c46b8a9f1549 0x34c01e81bd03ce 0x41407c8a950206 0x154c2a388f10482) (w 0x15bc52483b70012 0x94c2cc880b0bee 0x2acc459456f851a 0x108c16645f7916e))))))) (q (q (q (q (q (q (w 0x70c0de86be859b 0x23fe46d835891fb 0x12143a589d70dbd 0x275e242875292ff) (w 0xa3446488850011 0x28ee1468b35110b 0x28c3b281d512fd 0x275c3b2497f81f2)) (q (w 0x38c08288f912fe 0x23ec14682530012 0xa3459a88c91476 0x120c41b800891f3) (w 0x94c44280b5084a 0x1d5241bc8f9051a 0x20dc47dc765090a 0xea42eb82e292ff))) (q (q (w 0x2d42128a4907fa 0x94c47c883712fe 0x202c2ebc56f051a 0x62247cc5f3106f) (w 0x12540de83590a0e 0x41409788d703ce 0xfe44788247084e 0x3740418081133a)) (q (w 0xa34004825311f2 0x26f246bc837016a 0x10941fc88e707a2 0x175c16680b511ae) (w 0xb36129856f106e 0x79c0d38a710b45 0x29a4082868d037a 0x17cc57e803f007a)))) (q (q (q (w 0x20dc05a82cd000e 0x175c2b7828d04a6 0x18ee2d2863a859b 0x2c8c41bc0830be5) (w 0xb3447a80b51492 0xb36146856f0bae 0xb3c46683450cb9 0x26ec1ac456f86b6)) (q (w 0xd62466c2bd0baf 0x297446748d78cae 0x25fe0f08c1291f3 0xc7432b82fd1391) (w 0x221440549d786b2 0x28ee1468b34910b 0x22dc1c3842511f1 0xb344428253016a))) (q (q (w 0x290647f83f891f3 0x2d445b88f91152 0x94c1668387110a 0x22162488252859b) (w 0x94a45bc2cd11f5 0x2bc52548f9892a 0x112c57989169497 0x28ec45b4a5d8b3a)) (q (w 0x24fa166c2cd06de 0xf341dd843b018a 0xc7c4718456916f 0xb4616888b71686) (w 0x2c4c1ac48b793ce 0x94c24b88b7127f 0x16742cc84a9051a 0xb441ad48b7859a))))) (q (q (q (q (w 0xb342cc88a9051a 0x792168c253116e 0x257426b8537034e 0x2d3425487e305a2) (w 0x4142d085990b3a 0xb461668253116e 0x202c168844d06b1 0x279400442d191f6)) (q (w 0xb4442482cc916f 0xdbc51d82d093cb 0x12dc12342d193ca 0x27961fc83fd0aa6) (w 0x256a4f1c9e30951 0x279e40a88cf0756 0xb4251dca3b06dd 0xb5c46c48f991f2))) (q (q (w 0x94c05a8a3b06f6 0x23ec46cc2d1059a 0x19fe4a1867e9477 0x1d0c60c885f0b8d) (w 0x1c7416684ed0236 0xe241c386bf0b4a 0x1e5a276c2d104a6 0x163c26082490b82)) (q (w 0x169435f84ed0b16 0xb441c4838706be 0x28ec254867f04a6 0x23a461644ed859a) (w 0x115c43c84ed0272 0xe241c380e3063e 0x94c47c80ff05a2 0x1674254867f11b2)))) (q (q (q (w 0x241668a3b0b42 0xb4424988c9051a 0xa3646c880b04a6 0xa32166c23901f1) (w 0x2d440844ed8b32 0xb441298a3b0eca 0xa362768895051a 0x28da168c315119d)) (q (w 0x1ca2276c2510246 0xa3439686db0aaa 0x171e0ea85c08aab 0x94c1ac8317119d) (w 0x8c42fc84f090f3 0x262a2fcc11b0932 0x2d4a46cc253083a 0x1694117857d03d2))) (q (q (w 0x250e146873091f3 0x27ca51dc7d30e85 0x15ba4f9c467101a 0x2d94473456f9092) (w 0x2a7e40b845694d3 0x1c7412981051579 0x2445e8a18954b 0x3e451880e308a6)) (q (w 0x2cc1f88a9e88a7 0xf24360445388a6 0x3dc22b43c98e42 0x28c622a80f8917b) (w 0x114a18dc31b0011 0x114e55285a11462 0xfc407b831b08ad 0x233c22980ad0166)))))) (q (q (q (q (q (w 0x1eac31d431b84a6 0x41407f87970e2e 0x1a2c39f445384a6 0x94c07f87930e06) (w 0x1bfc345873a8e07 0x1a2e12980ff0f0a 0xdba01bc037009d 0x22141b7859d0636)) (q (w 0x149c2ae8b0c8637 0x133c266857f10fe 0x18542e086a110d2 0x7543d683690c26) (w 0x1e6c3c886d70eaa 0x94c08285a50f2e 0xc6c24b825286d3 0x23ec1b7825311be))) (q (q (w 0x133650b871c8637 0x32c14081651832 0x1abc3a1884910be 0x1c1c3b9828d0b36) (w 0x1b5c3d6860f0c0e 0x944129846f020a 0x15bc3cb828d0e62 0x259a3d5c79d0636)) (q (w 0x125c4678401139a 0x2364598487f84a6 0x1eb430986a10b02 0x169436b887f0f2e) (w 0x84408284010636 0x94c3d58497084e 0x12ba3d5c79d051a 0x183c1658667024e)))) (q (q (q (w 0x1e243d68b310936 0x1cc43c886d70f2e 0x15bc37887cb0f36 0x41425483e1069a) (w 0xa3412981030422 0x15be46b831a8597 0x1a9430c87ad0dad 0x1e242b787970e2e)) (q (w 0x125c200841d1316 0x40c08282110596 0x1eac18d828d04a6 0x2b44e842cb8f3a) (w 0x1abc52983f8883b 0x216c129456f9296 0x125c2b783cf08f2 0xc6c165825301fe))) (q (q (w 0x15be47f856e8ccf 0xb2c33388790635 0x94c05685f68597 0x1c5e46f84968ccf) (w 0xd623d5c2cb04a6 0xb2c18d825305a2 0xb4640582cb8f56 0x1eae129849711be)) (q (w 0x1b5a42dc59905a1 0x1a9438e861904e6 0x1304295858116ae 0x10042d289671392) (w 0xc6c168859d020a 0x94c08182110f56 0x8c439846a5851a 0x160426084bb0236))))) (q (q (q (q (w 0x184c049881b0d42 0x1e5c31d80f90c1e 0x16942d084550d4a 0xa34108810501fe) (w 0x277c54f859d0952 0x216c165843b079a 0xb4418d88df0206 0x10ee3d5840104a6)) (q (w 0x275c3c485a108a5 0x8443d584010876 0xb4418d828d0206 0x16843a0431b84a6) (w 0x1bbc38280990fa6 0xc6c3b1872f0f32 0x94c07f810310b6 0xb2e16882cb051a))) (q (q (w 0x125c168c0ff1585 0x94c16588f50846 0xc6e40582cb1096 0x1cbc38d8b93146d) (w 0x112c1fb443b851a 0xb56129842305aa 0x1e5c26183490ea9 0x1694158861510d2)) (q (w 0x1e4c3e9873e88a7 0x754229879c8d4b 0xa3412981030422 0x24c3c486a50dae) (w 0x297439888bf0e0e 0xadc2cc85a10896 0x1bc4146810501fe 0x108c24b82d50206)))) (q (q (q (w 0x23ec165831b04a6 0xc040ad802685ab 0x121437b40278a6e 0x12143a843018df2) (w 0x112424b44538ec2 0x94c211831b07ee 0x108e16582d5059e 0x112616a88af0595)) (q (w 0x1e243cb81d511ed 0xb5440c82ca8d4b 0x1b5c35287648597 0xb2c1298103020a) (w 0xb5418d84491386 0x121439042cb8846 0x1b8216ac28d0e46 0xdba18dc6df090a))) (q (q (w 0x80c2ab44238b32 0x80e2b183ab0b1e 0xa3410185d708f1 0x2124252841d01fe) (w 0x94c24882cb0846 0x257a211c59b0b2e 0x108c3b2444985b2 0x24d43b24423912a)) (q (w 0xb2c12988950846 0x112c57944238b32 0xdbc4d688df09ba 0x137647d82530922) (w 0x1c8436083490e59 0x108c26e82ca8baf 0x1a9626b89aa89bb 0x121404c87d30e65)))))))) (q (q (q (q (q (q (q (w 0x114c2d082d50eca 0x24d447a83010636 0x40c07f82cb09ba 0xca216ac42304a6) (w 0x94c1ac88331376 0x9ca180c2cb051a 0x1c7424d81230f4a 0x1b5c3cd87910f12)) (q (w 0x26bc26081050b4a 0x124421182cb135a 0xc6e146873104a6 0xc6c229c24f0e61) (w 0x40c16a86f10602 0x2c142b78253051a 0x124421182cb05aa 0x2124534430184a6))) (q (q (w 0xb542118b050602 0x1d9416582530922 0x82c46f4301912a 0xc042488423135a) (w 0x82e16582d504a6 0xb2c10589351015 0x54c580430184a6 0xc6e5c384d70976)) (q (w 0x82c24b893f05a9 0x82e18082530596 0x109442983ab12a5 0x15a413785928597) (w 0xb564a4894109ae 0xc061e783db0aad 0x82c129884d06dd 0x75459885c08847)))) (q (q (q (w 0x84421186d7090b 0xe241af828d0b4a 0x2ec105825306de 0x82c1bd89e689bb) (w 0x1694242456f84a6 0x2ec108820b06be 0x130c47c4485851a 0x121436086d50d9a)) (q (w 0x183c309881b0d42 0x3fc2cd87970c76 0x94c1b78389070e 0x2ec10884a50416) (w 0x20441d58093051a 0x15bc129820b102a 0x130c2e3448586de 0x1b9c35d86eb0422))) (q (q (w 0x169440880a50dde 0xe241c3835f051a 0x12142b7820b04a6 0x1f2c26e448586de) (w 0xdbc1c384850952 0x1bc2242c20b04a6 0x121412984dd8206 0x1cec065868a890b)) (q (w 0x94c07f87690dfe 0x1216242880a8b8f 0x130412481c30b81 0x299c25c858f103e) (w 0x15bc45b84a9101e 0xd7c14685a505ae 0x10941b7820b0892 0x15be211848504a6))))) (q (q (q (q (w 0x23a438e46138f12 0x1bc451f811b0246 0xe240ea85a50012 0x2e841bd86670892) (w 0xf441fc80930846 0xe1c1c0856f11ce 0x12141298425102a 0x1b5c309820b06de)) (q (w 0x94c105836f0712 0x12160be8a168847 0xd72211c4231285 0x108c3b2456f8652) (w 0x184e2cc8423912a 0x1bc42d080931475 0x3fc08183f90e0e 0x21ec3cd88cf0752))) (q (q (w 0x1cc43cb8613071a 0x108c105828d04a6 0x7ac14d80888c77 0x143c28686270b7a) (w 0x21a426785730a4e 0x104c30886150b82 0xda43d6841b03aa 0x41438386f10dae)) (q (w 0x94c2d280ff0206 0x1e44290820b06be 0xa3439882510f36 0x2263ce86130c76) (w 0x7ae105880d04a5 0xfe41fb83531179 0xdec15e88cf0752 0x7ac10582530702)))) (q (q (q (w 0x226044842303d7 0x82c46f879f05f1 0xb5415e429b84a6 0x3dc22b89bb0732) (w 0x82c146895307f2 0xa6c0828ba103d6 0x17020f5c253084a 0x1b5c37881d5049e)) (q (w 0x2374260863b0e62 0x169417c81eb0752 0x2e84105835f051a 0x108c08285990952) (w 0x2261298089084a 0x1e6c38380990fa5 0x3fc39886f10e86 0x166414680890eca))) (q (q (w 0x108c2d082530846 0x165c044c2530206 0xdbc2ce808883d7 0xda62cf80888537) (w 0x21a429387030e59 0x1afc28582b10c2a 0xc843518a1714e2 0x169406480e7007a)) (q (w 0xe241c3808906be 0xa3444a87650416 0x2221b7c25301fe 0x82c12983870a06) (w 0x155427685c68733 0x1c7435f80930876 0x2241af886b01f2 0x82c14d8389070e)))))) (q (q (q (q (q (w 0xa34129821103d6 0x7ac14d836f0012 0xe64333828d0422 0xa6c1bd84950892) (w 0x1d940f582530416 0x48c2e3436f912a 0x1ec414681b30e62 0xa362d282b10c1e)) (q (w 0x6ae02181ab14e1 0x250c1ccc24f0de1 0x3dc0d58165051a 0x1c7435f83d11166) (w 0xc84351886b1266 0x112433388150012 0x22543b2836f084a 0xe241c3837b0112))) (q (q (w 0x82c129829b0702 0xda4044859d03d6 0x1e72044c2530206 0x22429a81c30d2a) (w 0x2e7447e891e8357 0x6ae04488890356 0x27944b281c10791 0x7ae1fe8597122e)) (q (w 0x183c32484431571 0x1c7412482b10417 0x1cc447e88590482 0x11640d581eb173a) (w 0x2241fc8553073a 0x7ae044820a8357 0x7ac105c7dd0f2d 0x27944b288e90e3a)))) (q (q (q (w 0x25242c7858b0492 0xf449c82e30356 0x151c07384790006 0xff41ce83b7079e) (w 0x41407b8ac307f2 0x166c22c80ff0206 0x296c15441ab8192 0x94e04487b483d7)) (q (w 0x1e443aa8ad50ee5 0x6ae24981aa851b 0xa6e0d58a5701f1 0x70c0f581651005) (w 0xd1c19e85350086 0xda642f84931272 0x7a40e1887703d5 0x12d43068301037e))) (q (q (w 0xda423c83cf07ee 0x2b0c2cd8afb09d6 0x217c2498597122e 0xc062cd874316e6) (w 0xc8a1b4cbd30ee5 0xda43a1436f867a 0x166c10883010793 0x2e7442f86aa8603)) (q (w 0x84418087430112 0x40c082859b016a 0xda4140430181f2 0x217c154860f0c0e) (w 0x9240e181650e86 0xd1c2c785350086 0x249c23c85471272 0x165c1b7896d0596))))) (q (q (q (q (w 0xa6c18084931586 0x79a154c59b0356 0x10c0de868d034a 0x1824328828c868f) (w 0x5941b484138502 0x3ba1a3c85f068e 0x5b40218701008a 0xda442f841302ca)) (q (w 0x1afc15586110b9e 0x41442f83470e3a 0xaa439883990e86 0x165c1b7859b08b2) (w 0x1160d5829b0206 0x151c17189e50b15 0x11405a83f907fa 0xa6c00181ab0602))) (q (q (w 0x28b2022c0ff1586 0x260c17f40ef92ca 0x22418488410c92 0x224151848a8357) (w 0x116458781ab0cb2 0x1dcc3aa87910efe 0x11423a859701fa 0x6ae3bf8491008b)) (q (w 0x11404485b31239 0xd0435340458356 0xa6e27189308357 0x2d62154c0ff0e09) (w 0x2243dc42ab84d2 0xc060448aba85c7 0xd1e3a3847b0ded 0xac21b7c0891209)))) (q (q (q (w 0x22424444138422 0x108e04486ac8837 0x1b0221dc5ad0f39 0x1cda244c6cd0246) (w 0x40436144b58226 0xb7409d84be899f 0xf3c1ea892685bb 0x1e0c091872c87ab)) (q (w 0x140e04486b289db 0x241a287c0890d29 0x138c29845478112 0x169648482408aab) (w 0x11449383d515ad 0x2ac4057800887ab 0x2241f245ad848e 0x1236044848c87cb))) (q (q (w 0x110a2e3c0890fd1 0x22422044438112 0x122e044848a8883 0xfb21f5c08907d5) (w 0x2241f443ed8112 0x111e044844687d3 0x1fc21f3c08907cd 0x2241a845cf8112)) (q (w 0x182604487bc86a3 0x169a306c0890c65 0x22435845a78112 0x184e04487e08c23) (w 0x3230ac0890d69 0x224141400d8112 0x18ce04489928507 0x52189c0890625))))))) (q (q (q (q (q (q (w 0x2243dd40158112 0x199e04489fe8c77 0x179a345c0890f85 0x22457145e78112) (w 0x1a9e04489568d2b 0x2e42222c0890889 0x22444f46ab8112 0x1ac60448bba8d5b)) (q (w 0x29da359c0891789 0x2244fb46b58112 0x11c604484708e07 0x2f9238dc08917e5) (w 0x2245dc47238112 0x84e04482128e6f 0x309a21ec0890879 0x22460447998112))) (q (q (w 0x1e9604487c48f3f 0x2f5a008c0890021 0x22462347ab8112 0x85e04482168f5b) (w 0x148a32ac0890ca9 0x2243ea45238112 0x1ee044807a8f63 0x22659b84d713f5)) (q (w 0x14d41ac833f12f1 0x237c1ea47b5870e 0x1ee60de871c87ab 0x19141f547bb80aa) (w 0x1e2431483e48f7b 0xe1c49f46299642 0x69407880368f87 0xde29a834b00c6)))) (q (q (q (w 0x155a078c85507c9 0x24bc1ad45a58b4a 0x1f162d282010012 0x17c43e9c16d0fb5) (w 0xfac0e086470e3a 0xd6c15f82e50042 0x17e425e47d58132 0x3d41b445f98d4a)) (q (w 0xe7450a88430106 0x17e42528b210aae 0x87c13187310132 0x146408c821d0432) (w 0x5642988b510a16 0x1d9420082490b12 0x1d54184859b0e86 0x16643b985970f22))) (q (q (w 0x2fc02f86308107 0x77c2e586370dae 0xfac38e86470c86 0x17e04c824f0cda) (w 0x76436b80550e39 0x16940fc811903c6 0x1294590805f0e62 0x2cdc26084e3108e)) (q (w 0x100429080830b1a 0x16643b984250eca 0x1bc42cb879111a6 0x169202fc755086a) (w 0x2c5c0df408383f2 0x264127866d0e3a 0x129459080830e62 0x135c2c488470232))))) (q (q (q (q (w 0x14dc58089a50982 0x41443940838a42 0x2cdc4ae8a190a32 0x240416f80210006) (w 0x10943b2808300be 0x165c469887b0b32 0x10cc2cd84350de2 0x20e4e4835880bf)) (q (w 0x1cc205fc87b09ae 0x221c2c487c50faa 0x1ed44bb89c90386 0x2fc252878906b2) (w 0x1e44378874300be 0x165c2cd876510f6 0x10d421284010b32 0x93c2f6405f8866))) (q (q (w 0x1e2439881230132 0x1c7425d823f02da 0x146408c81dd02a6 0x234c55385310386) (w 0x1d94378874310f6 0x151421a84250f22 0x15942cb859b0a92 0x2b4c02f85870b06)) (q (w 0x17c217849680bf 0x155c03c808c817f 0x18c43c8407987be 0x242c1a8408d8c6e) (w 0x46c258866f0c72 0x25c04a840b048e 0x190c1f683e50126 0x1e41ce8553011a)))) (q (q (q (w 0xf044dc8597094a 0xb142b1858b0982 0x40c37880ff0f12 0x2343214079885e) (w 0xf7c1ce859707da 0x1cc41378099043e 0x240c08186f100f2 0x1e24162835f0b1e)) (q (w 0x2fc3b2875512e2 0xae445482cb0ac6 0x17e3cd805f085e 0x1e6c02f85990ee5) (w 0x14c42b184d480bf 0xc45a40798b16 0x12c2046c97506b2 0x30643e0871d144a))) (q (q (w 0xa34222864f02ca 0x1d0c1b483090532 0x1d5416287910e0e 0x25b42608789011a) (w 0x11bc2cb859b00f2 0x1dcc02f84590f36 0x124402f82d10eca 0xb3c013409780be)) (q (w 0x11bc085810909c2 0x236c1fb4027884a 0x129410140bf91de 0x107405a859b0b2e) (w 0xd644dd88b908f2 0x9c561807909ae 0x25c21280450d5e 0x17c249805f0f36)))))) (q (q (q (q (q (w 0x5640d38118804f 0x15941c88aad148e 0x10cc270858b0b26 0x17c3cd802711be) (w 0x1160dd871c804f 0x25245f7822116b9 0x104420b862680bf 0x25e110826e80f3)) (q (w 0x2b42084c8090919 0xb540ac84a909f2 0x2d4520410b84de 0x70c41f871c8377) (w 0x98c577858e8407 0x20fc0ce88588597 0xb6c2cf8b4e85a3 0xce429342d5827a))) (q (q (w 0xdac32c86890916 0x102e05b8a068783 0x164c2c784e10565 0xd8422e848a8567) (w 0x19603281e686c3 0x13a2208c18110b1 0x5645e3433b8676 0x98c5778b36886b)) (q (w 0x11e60a481b2888b 0x69e4ae81a71225 0x124600286a91491 0x2b42084c10904e5) (w 0x5b428844d58a2e 0x15260a889948a8b 0xfaa23cc479001d 0x70c2114553857e)))) (q (q (q (w 0x172e0b682828b07 0x122a2f6c9a11471 0x14402145f986ce 0x18f41f5405186b2) (w 0x1aa608281e68c9f 0x3e23dac139097d 0xe1c0d347c5950a 0xe6e034839a8fab)) (q (w 0x2cc06e85ed0489 0x151e1d185468bdb 0x25ca3f0c3a3088d 0x286c4a447e98936) (w 0x12a44d547f189ae 0x3fc15148099436 0x3e400f88d49017 0x257421780c90f9e))) (q (q (w 0xe3418b89c9067e 0x10ec53c842511a6 0x1f9c42147cf8546 0x2c4c3b983a30f9e) (w 0x1d9420080270606 0x10ec469838d084a 0xe341ac8a790546 0x29e4151843b11a6)) (q (w 0x1d0c2cf87908f9f 0x211431483690936 0xe8c3c48b210982 0xd143b9895d0a62) (w 0x100401384591176 0xe3421287650866 0xa8c53c843b11a6 0x3c21a2c7cf1016))))) (q (q (q (q (w 0x115c08d87730746 0x1c01c83bb0382 0x694031804f03ca 0x14d41a584c109c6) (w 0x9c29d8531006e 0x10943b2842f0802 0x29e421d88d3071a 0x5943dc40378546)) (q (w 0x19e4064828115b6 0x19c433484570b8a 0x14ac31484ad073a 0x1d0c14c849b0982) (w 0x1e4433987730b42 0x29e401388d30a2a 0x1d9459080370a16 0x1e24151843b084a))) (q (q (w 0x1f3c3aa8401068a 0x1c72027c80b0e0e 0x92439880639676 0x19e40f5881d15b6) (w 0x19c433486190b8a 0x3c638387430532 0x704011815b03c9 0x2407884b30236)) (q (w 0x38c07b80df0312 0x126c40580c9020a 0x1d943c886730ee6 0x10ec53c8027084a) (w 0x1f3c3aa84010546 0x11b429e40f18386 0x18fc30c888103d6 0x115c1ce83e50c8e)))) (q (q (q (w 0x13c3fc81c301e2 0x19cc24d87730b42 0x142c28a85190f22 0x1e2459082df006e) (w 0x1d942198401004e 0x1f3c3aa880b084a 0x29e421d88d3068a 0x135c40440378546)) (q (w 0x29e4013853b006e 0x1f3c151843b084a 0xbc2808512806f 0xb1c27884f70326) (w 0x19bc33486450cf2 0x130431484ad074e 0x9c3c8849b0a62 0x1d5419584010a42))) (q (q (w 0x257459087890606 0x234c1c68037067e 0x10ec212876514f2 0x1d0a017c7cf0546) (w 0x1fac1b4804f8b3e 0x1e24017859d0ee6 0xdc181833f12ba 0x9c40587cf0eaa)) (q (w 0xe3421287650802 0xa8c53c843b11a6 0xde1c6835a805f 0x14ec01789ad1151) (w 0xa8c21d8a79004e 0x1cc42cf862e81e3 0x7c08186f10132 0x23544f680050042)))))))))) (q (q (q (q (q (w 0xc0c3b98459057e 0x25dc46f833d0652 0x14ec45489af06b2 0xa8c1c3802f004e) (w 0x10ec3b280f109c2 0xa8c1c3835b14f2 0xcf419240f194f2 0xa8c04c84dc82b7)) (q (w 0x192c1e4844283d7 0x1cc40f583ed0c7e 0x4640c181b50596 0x15542cf8a71033a) (w 0x26bc22c89390356 0xe8c29d802f092e 0x10ec53c80270ee6 0x24a437841838546))) (q (q (w 0x20741f680bd0e62 0x174c2e2864101da 0x199c42286530c9a 0xbc42f870706d2) (w 0x29e401387730746 0x13c05ec2a30876 0x56c0c182bd07b6 0x26bc3c482c508b2)) (q (w 0x2b0c07887550a76 0x9c3b2802f092e 0x13e151843b14f2 0x167c3a18a6f0179) (w 0x7ac1f6863f1102 0x29e401387730746 0x132a076c2a30876 0xcf410d8a710302)))) (q (q (q (w 0xaf42b689390356 0x1d0c05e83db0b0a 0x3b4398859f135a 0xb1422c8ac3009e) (w 0x14ec24b89af0f12 0x29e401782a3004e 0x1d9407887550876 0x13c4d888de809f)) (q (w 0xa8c013853b092e 0x13e21d8a79005e 0x125c02789b108dd 0xbc15180270a76) (w 0x1e42027c43b14f2 0x237c3b983a30fd2 0x1d9448b84c109c2 0x1e2422c80f10eaa))) (q (q (w 0x9c29d8497135e 0x10ec53c802f0546 0x17ac5c0404f809e 0x191c31f86011102) (w 0x9c0f581ef07da 0xbc151843b14f2 0x3b64008118817b 0x2fbc2c7856913fa)) (q (w 0x2dca0adc29b0b3e 0x56c131818381da 0x14ec05e87310536 0x13c1ca887b01e2) (w 0xe8c2cf8743005e 0x9c3b2859d0ee6 0x2f6151843b14f2 0x12f42b481550305))))) (q (w 0x1e2426b894917de 0x10ec05e82bf058a 0x3c43aa8765005e 0x29e4027887b072a) (w 0xbd8546 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,21269980672137193424543189720009203790),(6,123624987840968476690931730),(7,6125540256393235927987932551790632),(8,74961887142613322904313953),(10,846849518089030855946956030024),(13,109412682498185),(19,136905372737650),(23,1777793),(26,1121515068766748853),(27,1085491219147628742),(34,96768433111086),(39,14363000961),(40,4888573282713417055802934101672075),(47,9187568552323835429075),(48,109412029908202684592807978),(49,828762946549137454),(50,8855378505021028368525),(55,13356375063347413663786),(58,6368958884011645846577117779017768),(60,1837521980254421017),(61,9150620989088540393569),(65,1085496168627699919),(68,9187568552323835166900),(70,579425459774628592790428836040),(75,1103483625746530456),(79,12550611091),(94,15772336257),(95,596755109167340391702982099142),(108,824256598410469415),(109,8117553796212875042955),(118,1085496714893582504),(119,8597155634077878247562),(120,14362992769),(121,68010121106633110146613403),(132,38689205292379184675807249),(133,41377130308686512619962435602451169432),(136,222104838832168),(149,10847144907794660253719),(150,9150666051479267565734),(154,1040455771018895529),(165,891425031574052344718489616454),(177,128103306305670),(183,13355924648406880313355),(184,18438258805648117498970122),(185,32038452888361113923944458),(203,47189460052425859839010432891090083866),(207,12685009069),(211,1121528813870252205),(212,74962293200719306162569384),(214,8707655931444491026493),(221,66801121495536387415933111),(241,132503232192657),(246,11437247068317056942099),(249,75264561576132708304052391),(251,828762948898177171),(257,127005874331694),(258,56826413423925238221193362),(261,175937967030319),(264,136351656902713),(265,38690090853206458142302296),(267,9150666050926625685601),(289,330794342172799683370721218246018749218966),(297,3383424),(298,1441222253462593561),(310,1121523315305160857),(312,136351858475160),(313,1441222253261217809),(321,576493191252230170),(326,12766200861180407021594),(333,1121528812863414441),(336,12685099164),(337,1835137),(340,136354542321692),(341,1121514516997619865),(345,9187564034978970435768),(346,220457719136328),(352,4722803379867558158358),(357,1121515066753458342),(358,101717107859610),(360,127005875364013),(362,8929264577001349898375),(366,1040455773166362759),(369,70375254491216),(372,891425031574052344718489354278),(377,74961665925842512922214550),(378,1121514518809747640),(379,1121515067826962569),(380,136905439715529),(383,12322906976431257542726),(384,6510313560),(389,27506272503543844001349638),(392,9187564044322335940742),(393,6774587278111916776881606179225670),(397,75264524655623515695136942),(403,130305953980587),(408,1639371844329496620),(411,1819520777226526777),(413,8855486620552029077654),(419,856720401243413320762238025787),(420,1657386792259280913),(424,1504246261309063238),(426,1085484072322023622),(432,12987084341976249262157),(436,119857236893723),(439,70375254491224),(442,11585257898659300130863),(444,33853022367048455967801360),(447,116562259992721),(449,1121528814205788361),(450,954876934080757899),(455,1121528812594897041),(457,8670798477592051966098),(459,1008923428546789520),(460,10201014327),(461,8855446076609772716209),(463,1286168),(466,132502963167313),(480,15200693639617891115056),(482,112443752355270242096021554),(490,69521536658088626178605256),(498,1540279456911474758),(499,12617969311018801217558),(500,1540279456911474710),(501,1540279456911376406),(502,1540278906820018198),(503,118211392888967),(509,968389381894357081),(517,972895730905047175),(520,1058472918307430539),(521,11807033199947460640816),(525,1585337444088905816),(526,133605160050835),(529,8590426160),(533,127008023109782),(538,8929061901823307538601),(539,136903761952921),(541,2031745),(542,4722911480553876947000),(544,1558296054712647754),(546,9187564043223428407462),(547,1558295504352788506),(548,118761685901447),(552,1008919575893114927),(553,12214280217),(560,1837521980522823709),(561,8043708243427744768027),(562,3431499767861029175324),(565,121510733349021),(568,53330273763357),(570,123160135155868),(571,1094495120471548054),(572,6125540257300004097690147737665578),(573,12765583798204147130397),(574,106394622638968623977996375),(575,1585333595798102089),(576,34760233285634986286137366),(577,14698070155),(578,8486344547104015343750),(580,8486322008206566809616),(581,1585337444088905808),(582,1585337444088873040),(583,9187577545776375971992),(584,69521167655635012883234963),(595,8043708236831950323793),(602,1085496168560328873),(612,299616854830509825973505589292),(614,1035927981262946350),(615,102264849514512),(616,33853797224871843798024232),(618,9187564045425672847533),(620,1085496168560664777),(622,1843224),(630,8855473083357954695207),(641,3440768),(642,16242204843),(644,5030639288877022623496438497558675),(647,8120623152),(655,828762948495401098),(657,4722911480553474293816),(662,132503433502889),(665,132506721837229),(674,110016271317445334008168491),(675,4722884447410435317786),(676,36271648864101102483046444),(678,134704335896755),(681,1540340479873966102),(685,1085487920612253835),(687,972895730301067417),(691,8966135550450710536373),(695,8634058125027982229642),(700,911162559004888571988586995760),(701,132505379922118),(705,11879317564),(714,1121523865061097589),(722,604188189753717388217981264050),(723,3539072),(726,7932924208295196278922),(730,213856219643910),(731,1035945575932575878),(732,1824007880823758854),(733,213308745809960),(734,224853617901608),(735,3449143),(736,4722875446807511892016),(737,2842939),(738,3547451),(739,1585329197751664657),(740,3318031),(741,4722848400468722704410),(743,15200662114420499546160),(744,3514653),(746,216057524879400),(747,111230030769542853118722102),(748,220455571390504),(749,1396146123604959254),(750,3187043),(751,102816082608267),(752,162181455118376),(753,14462490573459618586630),(754,3350823),(755,576524531696156754),(756,8560329705972183711912),(758,7932942225992777425031),(759,3481903),(760,3547439),(761,14429905050),(762,3187015),(763,8302003220902327795859),(764,12987084341976316370961),(765,136905573990457),(766,118211393167510),(768,3547447),(769,36269877760486248263516184),(770,3350841),(771,3383611),(772,436899747295887408),(773,14429667475),(774,576491542320398358),(776,3408000),(777,3506304),(778,3473536),(780,3547457),(781,9150639005139001606187),(782,113650834045464184061886489),(783,3318091),(784,222656742391880),(785,12987489730266156245072),(786,64685206127272410331078795),(787,224306009833544),(789,224857711607857),(790,12618009843415447429145),(791,8929061901822569136274),(792,100949254004974105169363023),(793,1504253408134668358),(794,3023183),(795,3481935),(796,3514703),(797,70375254458448),(798,3383639),(800,3449175),(802,3514711),(804,3383643),(805,3416411),(807,1860035030454681622),(808,3514715),(810,576522881220673615),(811,74962293200719307437859016),(813,3514721),(814,74962293200719307437867208),(816,1121520016837697675),(821,3449191),(822,31435871654542306642878486),(828,3416427),(829,3481963),(830,12282159242),(831,8929264587446643253417),(832,4021867640762111950892),(835,1441222253462618141),(837,4722884455657577693222),(838,11745444009),(839,3383667),(840,35063091988392191936053318),(841,3449203),(842,53330005327897),(844,4464621029226359226415),(846,4722848418613416312911),(848,3449209),(849,127008023109834),(850,75264524642109967430238414),(851,576493741612089370),(852,1080987617506721960),(853,66526963761232),(854,4722848401019082522671),(855,118211460325511),(856,576514084724932637),(857,4722884455657577725994),(858,576487143736950822),(859,38689869442725882091987023),(860,120410483581133),(863,131953073455153),(872,1080977169931051089),(890,8265123232005697019962),(897,576493741612023834),(900,11812593707),(901,8929206034605582499975),(904,963870386017198219),(907,1013430327178821832),(909,66528037232687),(913,7583793199),(922,9150593984536695742522),(923,4722884429816101527578),(972,846820508149126327687409426454),(975,106394622638973023098503265),(976,14832836817),(977,13893189833),(978,576527279736946744),(979,569508639874179046496250413171),(980,9150666047626010296409),(981,70372502659089),(982,846824135369716858559388114966),(983,128106997817542),(984,4722911480553876881456),(985,945838393240854617),(986,1040455772025577647),(987,4462655056206179551408873255616652),(988,11812552750),(989,96768432398353),(990,1932092624492609558),(991,3099395317540793450536),(992,3481959),(993,9187564039927309738191),(994,102816082608278),(995,12282183818),(996,8302016720153049448586),(997,74962330121229603585056975),(998,101167352037514),(1000,113813212455110),(1001,91277847448039477437923375),(1002,9187564043226247192749),(1003,4021867631414115401768),(1004,129205167055014),(1005,11142297321521979711530),(1006,175929444204591),(1007,8855419025868775497821),(1008,12765664862997775466522),(1009,1085494518957400233),(1010,1080949679992578107),(1014,14430101639),(1015,38689205292383034577305622),(1016,9187577559523358728417),(1017,7637848342013284106256),(1018,1950125162796302374),(1019,1085496168627699916),(1020,132506722082992),(1021,8486511180284925698087),(1022,132505044328583),(1023,132502896615594),(1025,1445688469694529562),(1026,1044962122311065775),(1027,1121523864993988761),(1032,8966131047950527881366),(1033,1441222257623359536),(1034,123709286916303),(1035,14698111110),(1036,132506856317129),(1038,11585073225236054728730),(1039,64987400589598832329089163),(1040,96768768712843),(1041,1040432131183337622),(1042,9150593984536427307062),(1043,2892119),(1044,1121530462063755417),(1045,1117015865104793657),(1046,1121496924475826326),(1047,213310893555784),(1048,14698373270),(1049,7933036814229268979851),(1050,842269349062525062),(1051,118211661455507),(1052,1080965627274166416),(1053,12550627462),(1054,12550586507),(1055,127005875372207),(1060,127008023118031),(1063,9187528005075795230806),(1064,1085494517078286505),(1065,9187573055923462799573),(1067,1044962120432017583),(1068,127005875364010),(1070,8929260079443331440723),(1071,10469482555),(1072,8634085096041432768608),(1073,102816149790859),(1074,74962293200719305290121384),(1075,8855446081008020537488),(1076,3481969),(1077,8855495627750747005067),(1078,1080987070167130256),(1079,14698127510),(1080,11745411121),(1081,833263249520951440),(1082,226507985748024),(1085,132506252378321),(1086,1918659564040838266886),(1088,3416435),(1089,114363102060679),(1092,136349642858551),(1093,1094492919233421465),(1094,1121528813870399654),(1095,132505379938511),(1096,1261591),(1097,12282183827),(1099,129206509420683),(1100,129207314800838),(1101,3023191),(1102,118761685926071),(1104,101167352111242),(1105,12349530259),(1106,8929174493463661822102),(1107,108208048306936699987705926),(1108,1085491220020134095),(1109,131951059410991),(1110,101167351906355),(1111,127007553347785),(1112,11208441991),(1116,8302003220902328230038),(1120,936862535503896711),(1121,1085485721589465289),(1122,96768768565387),(1123,118761685573767),(1124,14698340499),(1125,1080963428250878096),(1126,75263934274234317501227208),(1128,968389382498336903),(1129,136904298930380),(1130,1049465171377447046),(1131,74962293200719307437891784),(1134,1121529363693240532),(1135,123709890977992),(1136,986402681496641734),(1137,114363102093451),(1138,136903694680169),(1139,9187577558973267247304),(1141,129204361674891),(1142,1914089222441615402),(1144,8486326530506415587462),(1145,1094477526070509718),(1150,131952805019697),(1153,136905573990569),(1156,119861331779735),(1158,127007620407462),(1159,1121520016703504534),(1160,130307833176236),(1161,1121528813870252208),(1162,127005942538375),(1164,1040449725517127830),(1165,13577348635934797389872),(1168,132506252337354),(1169,8634089656272889102474),(1170,1085494518890553551),(1171,8486475169637500305608),(1173,1950088878576943126),(1174,1585329197751697487),(1175,109413756493959),(1178,1121520017039089872),(1179,8486331036855090659496),(1181,13208413754460270772294),(1182,824256049930616982),(1183,9187491979034602635471),(1184,1121523315976634537),(1186,8560329705974331457736),(1187,1040455772629557383),(1188,1121530463808970968),(1190,1080992019110232231),(1191,75264561576132708304060583),(1192,132506923425997),(1193,75264118786712700272099528),(1194,1085496717041328328),(1196,132502896590993),(1197,1040450275608510671),(1198,1121528814205984976),(1200,1441214006856900633),(1201,101167352135815),(1202,128106460790951),(1203,8892393607397393498168),(1204,981886983818403975),(1205,133603012305043),(1207,100615380738099),(1210,8486466158589753491590),(1211,8486466158589753491595),(1213,8855486620551492485288),(1214,75264524642109967228846280),(1215,8892267487367984668808),(1216,1035947225669755014),(1218,118761685926041),(1219,4132561606655254822952),(1220,1040450275608486038),(1222,1085494518957662409),(1223,1121523315976626377),(1224,12618090910408166268998),(1227,127008761258150),(1228,1040450275608019079),(1229,226507985715248),(1230,101167351947411),(1231,927841588460568623),(1232,1094477526137757831),(1233,1089998115900416135),(1234,9187564032779745624237),(1235,136903762043084),(1236,1121523315976560841),(1237,8560329705974532849870),(1238,1121529363693281496),(1239,9187568552323835470040),(1240,1121529364297220297),(1241,8892389116998885998797),(1242,79172421296209),(1243,842273746773524627),(1244,1121529912375042229),(1246,75264561576132710451806408),(1247,1845914700889494800027449255190534),(1248,9187573052624927908041),(1249,129207314809039),(1250,1044962122311327951),(1251,1094493471136735379),(1253,9187564043225576104141),(1254,130306088231117),(1255,9187564044874642219212),(1257,1085495067505270953),(1258,101167351930931),(1260,133606837706953),(1261,6936839127603273488371326264623110),(1262,1044962121035997319),(1263,127007553347719),(1264,1089990971155439762),(1265,8929264587998345420939),(1268,1666466560019677234),(1269,12618090910408166268950),(1270,34760011924705551143452694),(1271,1085491219147604039),(1272,1441218407722090521),(1273,75264524615085621021106380),(1274,134705007132872),(1276,1121528813870399686),(1278,599232499111769452597506064552),(1280,116008611299462),(1281,119310837670039),(1282,14429667463),(1284,819741449146253359),(1285,13024189478963041935386),(1286,119311173279942),(1287,118211392749703),(1288,213308745850927),(1289,14698094739),(1290,981904030141407378),(1291,1035927981598785670),(1292,1053944579131490442),(1293,9187564045425740357849),(1294,132502896558225),(1295,1044962122311000233),(1296,1053962173465280650),(1297,8265118744350733107257),(1299,968388282987135111),(1300,1085481323207401670),(1301,1103514961828012178),(1303,1117015867252736089),(1305,12282183815),(1306,4722636731286102032410),(1310,98416626581638),(1313,1053944579131490459),(1314,13651113095330943262770),(1316,8486470663288824971398),(1317,69521315270132644193656966),(1318,6125438744705404038538038238920710),(1319,8633913996643820191879),(1320,1040432681274695830),(1322,1080977169931173935),(1323,14429642890),(1324,8523413684433464967302),(1325,12483526717),(1327,968391031765778567),(1328,8265082711149895884847),(1329,1040455773166624934),(1330,75264635363109004216041653),(1331,69823804979453883109982342),(1333,1121523862846480534),(1334,968382784086392978),(1337,8855446083207043825808),(1338,1878064824006098994),(1340,1966209),(1341,11437499272096421175334),(1342,986402131471908998),(1343,100617059385479),(1344,130307833077932),(1345,1085496168627437740),(1346,102816082608283),(1347,132502896615590),(1348,8523413693231168536710),(1349,1094503917571063974),(1350,102816351084694),(1351,127008760971335),(1352,995415378779332754),(1353,837765749569536138),(1354,12416573609),(1355,8486150848334338334799),(1356,85768417288283),(1357,1008891537675518010),(1358,100617126535303),(1360,9150287705671201398812),(1361,9150566928848098377817),(1364,833266548525547670),(1365,927843787483856943),(1366,1121528813467541680),(1367,73450730012249808406995078),(1368,968374537145409671),(1370,554663635456598577389639958668),(1371,119857237205085),(1374,13825605679),(1375,56826413423925238221193367),(1376,127005338452103),(1377,121510666248348),(1378,123159933321309),(1379,127005405601927),(1380,96768768532615),(1381,9187577558973266985127),(1382,871584749912737490003192111121),(1383,13577348635934797389871),(1384,1121528814205984944),(1385,1085491220020134100),(1386,12765628834750780792858),(1389,13355929156955920621615),(1390,1121523315976298665),(1391,127008761045161),(1392,123708951314577),(1394,1117024664621293736),(1395,1117015863091470423),(1396,128648968003659),(1397,70428415458710187276583046),(1398,7896134288640320413774),(1400,8302021236950171861131),(1402,123709286899914),(1403,11585037196439035723823),(1404,986406528176414855),(1405,15637799081),(1406,118210050842758),(1407,1053962173465305226),(1409,828762947891437703),(1410,9187568539678377894089),(1411,73146875099735434166681735),(1412,13208386729564038815782),(1413,981886983818363015),(1415,113259362132049),(1416,7600761199081552486428),(1417,9187491979034602627275),(1418,824257699667894444),(1420,13208337187767973437478),(1421,129206240805039),(1422,14698070150),(1423,8855401009271242760281),(1424,126457662332999),(1425,599232500292500697545736077446),(1426,9150670557824788332719),(1427,75264635363083714307678375),(1428,10537320595),(1429,133602945056915),(1430,70730646931632093517660294),(1431,8486466158037581258886),(1432,136354877808745),(1433,8043712772873949372554),(1434,120410953146502),(1435,1121530463808970936),(1436,73147612793811813364555823),(1437,828762948495360138),(1438,8265069165717538734161),(1439,316947410622438421332469669935),(1440,1058472370632253579),(1441,120408805294214),(1442,828762948495294599),(1443,846818694760842776950768074774),(1444,846824135148410040490903928854),(1445,1085495617194115249),(1450,1058442681200779430),(1453,842273747646120104),(1454,134706416476340),(1455,8929151952371149840465),(1456,4949432886693967323635782427803794),(1457,7859263338288086687922),(1459,6899911046515666509959),(1460,34155733450810477590773809),(1461,103367622207080622914215958),(1462,136903225057464),(1463,1103498469489172659),(1464,6936818046012461760659),(1467,1040432681274720431),(1468,8523238036351483216022),(1469,1085495068646301872),(1470,1121529363692978356),(1471,1040449723772100783),(1472,11437499272096421175318),(1473,136901614297260),(1474,8486430115490425069607),(1476,8265123242997524987979),(1477,130304208887976),(1478,8633913996085943459883),(1479,7896026203352466604166),(1482,1058448729051619463),(1484,1441222257086529583),(1485,10336018567),(1486,16644964481),(1489,6863017558368784269427),(1490,1040455772629491847),(1491,120410483581067),(1492,1085496717913841871),(1493,75264524655624065786445995),(1494,8634058125025498710151),(1495,70730646931628243549544618),(1496,123709756661965),(1497,1013430876934668495),(1498,8633778846318163615771),(1499,284758551601751309691830812694),(1502,7504788693721075031186426613301288),(1503,11142099159290017587238),(1504,111829881547431942942285874),(1507,8929061902373466005673),(1508,1116992773615460380),(1509,11812519982),(1510,401447),(1511,1441222253194059793),(1512,96218878656657),(1514,1103503417291497651),(1517,75264635291046463315312792),(1518,819738704729284624),(1519,1121528812259319953),(1520,8043428987816060264527),(1521,100617059377297),(1523,8117553800061904306330),(1524,1116992772810154000),(1525,96723215973965199523151919),(1527,1121528813870317752),(1528,819734300642910255),(1530,75263602219316446341030067),(1531,1117005969499996217),(1532,1842003587367272488),(1533,75264524660127114047447193),(1534,111829881506892948957519927),(1535,9187573055923462537397),(1536,98967926169768),(1537,9150512885652569923662),(1538,9150422813660022513722),(1539,136349643186265),(1541,117657945514073),(1542,8486186877131357364311),(1543,616568194535689516738900566168),(1546,118209782145162),(1547,62871485216827957081940108),(1548,128655343083563),(1549,1035937327380496551),(1550,7896044216647773003834),(1551,1040432681274458250),(1552,8486466158036507517062),(1553,1117005966950203439),(1554,123159664599129),(1556,8486484144393913065499),(1557,842273747645841542),(1558,74962256293718160435437736),(1559,118209849516210),(1560,9150593952648576835612),(1561,9150666047630171045977),(1562,9150566911255912357917),(1563,1094492919300546707),(1564,102814740267142),(1565,4464621029226359152665),(1566,10201538617),(1567,123159933231197),(1568,114363102224523),(1569,1008906932315152528),(1570,74054823978158554413744268),(1572,1085466478122492072),(1575,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523274,get4 s2523274 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523274 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc16289f90f11 0x1d543b2843b14f2 0xe5455e415b81e2 0x13c07882a314f2) (w 0x2a5429981188307 0x162c2b481830e3a 0x13c43d843b005e 0x2c720cec2a314f2)) (q (w 0x29ec39881370472 0x16840df87430236 0x180431c82ff0ee6 0x14bc25686710cde) (w 0x60c38e819d0982 0x56c1af87550492 0x12a44be87890936 0x3c402783910a76))) (q (q (w 0x29e401380bd0f22 0x1cc20c1c2a30876 0x7bc0bb80df1676 0x1d0c38e811908ae) (w 0x168455e87bb0606 0x22043b983510a7e 0x19bc33483a30c72 0xf6c2b484ad0d22)) (q (w 0x1304271852f0ab2 0x60c2c982b30b1e 0x56c4be87890936 0x3c43aa8765005e) (w 0x21ec1c8838d06be 0x12a402783950dae 0x10ec53c80270a76 0x13e05e87910546)))) (q (q (q (w 0x1eec46388350b45 0x14ec55e871d037e 0x1d541ca86d7004e 0x14bc1d683a9070e) (w 0xa8c43d83d10b16 0x29e4017843b009e 0x14ec4d8895309de 0xa8c53c8387004e)) (q (w 0x2f6017843b009e 0x3fc07387c701dd 0x1eec38e8181037e 0x1d541ca86d7157a) (w 0x167c2c5852f075a 0x21ec4a983d10752 0x9c29d89b1070e 0x29e421d802f009e))) (q (q (w 0x2f605e87910546 0xfe406080b50215 0x252402f8bef0ad2 0x13c013853b017a) (w 0x29e443d843b005e 0x20cc38e40bd8546 0x1cc4336800901cf 0x13043c481bb015a)) (q (w 0x2fc15f86af135a 0x14ec4d889af07aa 0xfe40498a79004e 0xf6c2c78249079e) (w 0x13c15180bd092e 0xf54466802f0876 0x26c405e8497135e 0x9c29d802f009e))))) (q (q (q (q (w 0x9e1518a790876 0xbe0c48003165d 0x10a027c38312a9 0x2bdc5da40bd9882) (w 0x94c4cd40bf8ed6 0x3e2078c24901df 0xe8c1f6410b91c6 0x1ce434386fc82b7)) (q (w 0x94c43a4183804e 0xab20d5c027033b 0xa4c0d541bb804e 0x84001856e83d7) (w 0x2c431742818622 0x94c34442a3800a 0x97436f42c78a52 0x251417884b885bf))) (q (q (w 0x3bc4348578864b 0x5e45e8433d8c2a 0xd1632283ec82f3 0x18421a5c1cb01dd) (w 0xe2c29a439194ea 0xe9e4768614872b 0x25e2c580970b25 0x122a1d6c67b0c29)) (q (w 0x16c41a543c986ee 0xf6e1b2848c8697 0x1342219c02704a5 0x8a4174443b829e) (w 0xe9e18483a68887 0x111a236c5830379 0x1c8439583a30612 0xcb4187446f8e4a)))) (q (q (q (w 0x100c2028626861f 0x183c34f861c865b 0x32c14c8702897b 0x134601384228997) (w 0x1ef430944f18532 0xdcc4174501858a 0x10941ea436d86da 0x4dc41d43d5926a)) (q (w 0x14ce0e0851381f2 0x14cc29eca8d048d 0x22289c5130a67 0x144c05580b110c6) (w 0x8e42ef867c8aab 0x20ec14845798a26 0x144c53f81c10476 0x15540d186a88b0b))) (q (q (w 0x4e409780110ef2 0x2e742c28285047e 0xa163ca857914fe 0x144c142817d0cf9) (w 0x19ac20088a6850b 0xb1424d85030a02 0x15e428f85128aab 0x253c1118b268a3f)) (q (w 0x15e4289823b0522 0xc41d859b050a 0x70428f817d10b2 0x13da111c51f02fa) (w 0x1040de4285875a 0x144e49585a6875b 0x147e0c182991005 0x6ca2bcc1ef0505)))))) (q (q (q (q (q (w 0xbf427441b38396 0x13e28a804e8b0b 0x2fd22e9c82707d1 0x2df427482b905fa) (w 0x6e217ec1f503fe 0x17ae0fa8c4f1892 0x7d408c82d105f9 0x8ec0be82370bd6)) (q (w 0x1d2c5e0874485a3 0xbf63a387510e9a 0x2f6a30ec8610ee9 0x12043b3462997aa) (w 0x163a240c77b0eb2 0x18e65ae83bb079a 0x56a31fc4090d75 0x5f42f5415b858a))) (q (q (w 0x1dbc522876a8c9b 0x2f546228b6e8ca7 0x18a41ec80f48ccf 0xa7402580ff0872) (w 0x19f407080a3016a 0x2df4271811909c2 0xf660fa823703fe 0x78c035838b0645)) (q (w 0x7d42d0810f0086 0xaec21780e10146 0x167c00180a302c6 0x138c08c867d02f6) (w 0x7fc11b81f516fa 0x2edc387462987b2 0x1c6438687150e26 0x1b3428086c68cd3)))) (q (q (q (w 0x140442e83e88cdb 0x1a4c17e87650cdf 0x2bc401b85030c82 0x100401382bd0872) (w 0x18a4023810e806f 0x7a41ec8037085e 0x18e407080a30126 0xc46a84e103fa)) (q (w 0x46433e859f016a 0x7d40448b7d09c6 0x150201bc1ff046e 0x12c33341fd90ba) (w 0x1684191404b853a 0x11c03580430716 0x28c0b180e103c6 0x7d408c817b0006))) (q (q (w 0x194c59c83ec808f 0x7f43c24163858a 0x29143ae416382c6 0xbf40b1884f0ec2) (w 0x168428186410d26 0x11c62188a90e3a 0x2f545b782bb0096 0x167c01b858f0ab2)) (q (w 0x2242718119004e 0x7d40ff81e916fa 0x8dc32685210126 0x19f407080b50476) (w 0x2d2455b836e806f 0x140c32080fd020a 0x12544334047804e 0x12e200804706b6))))) (q (q (q (q (w 0x2263bd861d0901 0x7fc01b80930095 0x2d433e80031302 0x58e46a85928097) (w 0x13040fec5290f2d 0x11c1af88ab0b26 0x94c344816306b6 0xdc0018237004e)) (q (w 0x177c05a86690096 0x7fc049823b0cfa 0x9c309404783d2 0x58e605877e8097) (w 0x7f2191cb1f0ef1 0x130446a835b06be 0x58c08285931156 0x8dc01382530d12))) (q (q (w 0xdc33e80a30006 0x1c740238401016a 0x11e11d867d0bbe 0x9c129868903f9) (w 0x1c7424b88ab06be 0xdc11b858f17aa 0x177c08286610982 0x11c0ff84a90976)) (q (w 0x12a0fec67d0476 0x58c3b283d98f7a 0x11c25f82bf03fa 0x28c05a823b0126) (w 0x1d7a023c1ff0952 0x1a4c17e866f0caa 0x22402585030c8a 0x12a45448163004e)))) (q (q (q (w 0x28c05a80030126 0x8ec33e8037008e 0xd22044c1e903fe 0x1b344f581fd9136) (w 0x12063c287690e96 0xd24256849b0d9d 0xb1432188690f82 0x2edc3a646298f32)) (q (w 0x1eb2314c6290e8e 0x1d443b786d303fa 0x194a0fec4810c52 0x1d1a314c5410746) (w 0x1a3c4f446398f32 0xd2420086890b1e 0x1d2c366885d0902 0xb42240c7830f0a))) (q (q (w 0x8ec0be81b702ba 0x220430841b78cfa 0x7a401385590c52 0x10040fe42d183fe) (w 0x130424082d10b1e 0x22408281f516fa 0x24c11b8037008e 0x1d3a0fec1e903fe)) (q (w 0x9c0fe878b0aaa 0x7d45be84c10902 0xdc0238089020a 0x7a40ff8093046e) (w 0xd2431a863083fb 0x1dbc3c986d316be 0x12040fe878d0ea2 0x2245be84c1020a))))))) (q (q (q (q (q (q (w 0x24c11b8037008e 0x2a240f481ff03ea 0x2d402384a90006 0xde0ff823b0cfa) (w 0x1b1c02a81b70e19 0x4145be80370e8a 0x7d40ff80470112 0x16842cf80b5046e)) (q (w 0x11e1e883bc806f 0x163a044c1cb0f2d 0x1de20dbc9e1008e 0x298a0fec6d1167a) (w 0x70c07742d193c6 0xc8c1b28aec8693 0x2cdc218826e8903 0x45c1c7856310a6))) (q (q (w 0x98c5ff438f8226 0x15942d289b88aab 0x28822d2c26303f2 0xa1c0de46318b42) (w 0x190e46082448c6b 0x260417282b901e5 0x19f42088b4081e7 0x234c2c94411816a)) (q (w 0x194e0018c208c9b 0x1986462806911c5 0xd72333c3f31301 0x19be15e86698fa2) (w 0x25344bd82b70651 0x19ce60d835a8ce3 0xf92347c0370489 0x2bc1ff43e5873a)))) (q (q (q (w 0x28ca348c2d7076e 0x101c20d46a981ca 0x1a3e347823e8d5f 0x283a29bc4e30a6d) (w 0x99c34746d1816e 0xaec4d946d38266 0x1c3e1c088ae8e1b 0x2e62389c0051495)) (q (w 0x5dc3ff47158b62 0xf262d783c88e33 0x421edc5af07b5 0x16bc1e040118b56) (w 0x21604283f88783 0x1ec22d5c5b10b81 0x16cc29145b18b52 0x90e12189188a47))) (q (q (w 0xaba2a2c1930a89 0x7c33342af804e 0x462b880108b67 0x21221ec5a90879) (w 0x16bc32a407d80fa 0x12460578490810b 0x2a02121c2d70485 0xe3e5688913071e)) (q (w 0x1f742d4c1c30f71 0x152c1fb45af8562 0x170606586fc8a97 0x163232ac505097d) (w 0x153456545858b0a 0x1d46605863a8ccf 0x21723b0cb0f0c75 0x18a61c888810c52))))) (q (q (q (q (w 0x1dbe1f08c0b0919 0x1e1636e825d0e81 0x12d609f81530969 0x1dca0a9c1531279) (w 0x9443ca478d95d2 0x2143ca47998e5a 0x1d4c6018c3a8f63 0x1ef63a5874f0dbe)) (q (w 0x1d523e7c1dd1891 0x1f9e29487d186ca 0x6e03581070035 0x277a083c3871881) (w 0x168450c47e986be 0x1c3c4fa84968fd7 0xe1c38687f11436 0x30c07c470d89ae))) (q (q (w 0x1fc61b2873e8e1f 0x108a29bc1dd0a6d 0x63c0b948018d7e 0xce13f827d0066) (w 0x65a0c7c249185d 0xb3c2bd419785d6 0xbae3e1871684ff 0x80461b85870aad)) (q (w 0x1a442528509138e 0xede4e38201076e 0x1e3a284c5c31039 0x3ba2bdc72b1026) (w 0x9c2f34587804e 0x151e01385468b87 0x1bda2f3c0270c29 0x5b43a646918532)))) (q (q (q (w 0x1d3620684bc8e2f 0x1b8a401c16d0e05 0x1c543cc4809849e 0x1e0a405c027055a) (w 0x1e4c3b6878b1782 0x72c293480d8ebe 0x1d4c3d8877c901f 0x204e0028aae8f63)) (q (w 0x18ec588845f094d 0x97436c44a786de 0x207629d89b09037 0x9345088bbf0b75) (w 0x26c0f648338496 0x5440a484ae8137 0x2b441a189128293 0x13e15d804e83db))) (q (q (w 0x22aa420c4070c75 0x27ca421c389070e 0x9a4581446988d2 0x57c0fa8274908b) (w 0x8c1238245004a 0x1de461986aa82bf 0x7c32148478f2a 0x166c16a435786ae)) (q (w 0x190e16987ae85ab 0x23445447af89d2 0x167c3d7838709c2 0xb540b086a90b12) (w 0x212e2cf8328811b 0x139c2758921056e 0xb543548003011a 0x212c514408d82c2)))))) (q (q (q (q (q (w 0xb4e00182b705a6 0xd6429a85190651 0x1dbc36344e78006 0x3bc3d5865b14c2) (w 0x1c7228cc35f0c26 0x139c28c884d953a 0x98c2cf81190692 0x9c16984eb04d2)) (q (w 0xb540b082490d52 0xb540b087af011a 0x1a3c2cf8670811b 0x13920b0c0030da6) (w 0xa020b0c1610c86 0x167c09b80210cd2 0xc3e642818d1e 0xa0457f84eb02ae))) (q (q (w 0x23400182d502c2 0x1f843b9408d8d52 0x2362cf808c82af 0x58601388ab01dd) (w 0x5d441c42818492 0x1c7409b81c1037e 0x18a430842818502 0x2e544978a2085a7)) (q (w 0x139614086a90006 0xd7c2d8858d0f39 0x55c3c4830306ae 0xb4c2ac8a330192) (w 0x1afc140808d0eca 0x220440686130ca2 0xb5401384e50c22 0x166c3cd859b0d52)))) (q (q (q (w 0xd5c0f4896286af 0xd72140c59f0502 0x7c33483579096 0xd5a272c6a90006) (w 0x1d9c3bd8991057e 0xdf41af80030c76 0xa041c386130c8a 0xd5e354859b004e)) (q (w 0x15dc12488ad0721 0x1dec3be87ab0746 0x13ae01386cb0ece 0x117c38280d51465) (w 0x13ac17184070ee2 0xe1c1af84e506ae 0x1aa42cd80270502 0x1d8c311875886af))) (q (q (w 0x9c309865b06ae 0xa041c3835f0d52 0x924134851886af 0xe1c1ab8a6b16fa) (w 0xa04046859b004e 0xcfc425435789ca 0x1c741ab83590a62 0xa0404686a90006)) (q (w 0x288400f8532811b 0xc0468137172a 0x1afc077408d8d52 0x1df434c87788503) (w 0x139661d86e486af 0x18ec42387750efa 0xd7c1c58389145e 0x13ae38e808d004e))))) (q (q (q (q (w 0x1df4372825d06ad 0x6541e584c886af 0x27c4077857f0f26 0x186412e85811876) (w 0xccc129869f0b4e 0x1c120cac63b06de 0x1dc41e5c45f01fa 0x9c1b7808d032a)) (q (w 0x188419b41958d52 0x1c8c567852306e2 0x1b8c37786eb08b6 0x18ec1b78333032a) (w 0x9c129868906ae 0x148a0caca2f0d52 0x1e0c3ba86e704ba 0x41451781950f0e))) (q (q (w 0x6562cd871d011a 0xde219bc1050119 0xdbc161833308b6 0x28bc37289910c76) (w 0x1bb40258645066e 0xd3437186e10dce 0x1aa4046805d004e 0x94c25e42c38a42)) (q (w 0xb0e1618027145e 0x1dc43be83cb06dd 0x65419b8a2f0586 0x1aa4046802709d6) (w 0x65604681010b36 0x4f416d80b102bd 0x2cea0afc08d032a 0xc00280ef0492)))) (q (q (q (w 0x4dc01381bf0386 0x98411e415f82be 0x139a0cacc0116b6 0x78e1c5859f03c6) (w 0x24dc5b381f503e6 0x23435489a10d1e 0x203211ec15f0da6 0x18640f487dd0b3e)) (q (w 0x9c30888810b4e 0x1aa40f1871d03fe 0x98c08c8249011a 0x78e0af86d3047a) (w 0x7841ca851709cd 0x2c412341ff8716 0x19dc174811b0587 0x1e2c106849b0b7a))) (q (q (w 0x18543e0819d101a 0x1e0c3088881038e 0x9c07781cb0f26 0x78c0ff859b0b3e) (w 0x9241318119031a 0x1b4c2b886a9047a 0xb54046815f0e3a 0x1a3c0e180f0811b)) (q (w 0x57c0468137037e 0x2a4c08c408d804e 0x3c609b8003011a 0x1407881591675) (w 0x3c609b81bf0006 0xc07882631689 0x163c1ee82bc81e3 0x19a421b80c716da)))))))) (q (q (q (q (q (q (q (w 0x3c413480a70ce6 0x640108133027a 0x3f43f24019908a 0x67407781cb0e7e) (w 0x92438e80270502 0xd6c1af8750818f 0x1dfc0138019125e 0x31e04680f1018e)) (q (w 0x12a2099c4d713b9 0x251c16d85991132 0x2664121870a82bf 0x67609e8003182a) (w 0x9c3bc83230c75 0x4cc0af819d0032 0x245412485aa83c7 0x1c740e589dd0982))) (q (q (w 0x4cc0af819d01e2 0x1fa40f141ff8fd2 0x4f4545892303fe 0x268c0af800305b6) (w 0x4cc0af819d011a 0x57e0028b068267 0x28ca0cec4250815 0x78e00280030f92)) (q (w 0x2340f18495127d 0x2a7435f41ff833a 0x296c211423d8386 0x3fc0828027047a) (w 0x22a211ec19d011a 0x78c0ff823d08d2 0x28ca0cec19d011a 0x139a0ffc35908aa)))) (q (q (q (w 0x99c2cb81190692 0x24bc151824904c6 0x234013835b0042 0x102a0ffc6d103fe) (w 0x8f60ff837d134e 0x90e01382530cb1 0x640b1863b0efd 0x9c0ff835f047a)) (q (w 0x6744334019833a 0x31c20582d90032 0xaf20b1c019033a 0x10a431d835f11c2) (w 0xb6452f870b0802 0x31c013840b016e 0x31a0ffc019033a 0x6b211ec019033a))) (q (q (w 0x6b615882ad0386 0x185c32d8c3f0835 0x134513833f035a 0x62c08c89a706fe) (w 0x166c20083b30b2e 0x102c05b88d114be 0x98c13381ff047a 0x67401380030492)) (q (w 0x902026c163035e 0x2dc46882450cce 0x31e06380190266 0x23449780b714d9) (w 0x67402680c7000a 0x19c1ad404d8032 0x2dc16c88670046 0x4dc0df80f10816))))) (q (q (q (q (w 0x1dfa00cc019033a 0x67400c871d009a 0x13601385a68033 0x1212033c003149d) (w 0xc641aa40c78006 0x3c61fb82b307a2 0x4dc0ba81d90371 0xc6402480bc8267)) (q (w 0x454465404991c6 0x72c19e86aa817b 0x62e053815e82c7 0xaf4178854b1319) (w 0x252415e89c10fee 0x135c0f689a710a6 0x298c1f78a66833b 0x138c4e98592835b))) (q (q (w 0x7fe06980f88373 0x19ba11ec1d50dad 0x14f4317425385ae 0x19545448005003e) (w 0x30343ba42818a0a 0x7c3e289a2855b 0xb5609c87b51512 0x91c0a982191801)) (q (w 0x1b0a0a9c1b51676 0x40c08087390bf2 0x9ec2c1870885b3 0x9ee013861b0e82) (w 0x81a123c67d048d 0x50403e821b0d1e 0x1f65f789370b1e 0x189a174c6190099)))) (q (q (q (w 0xdbc31d845b06c6 0x184c32d836100f2 0x71c12c80ee85e3 0x97420c8108838f) (w 0x96619a87d68213 0xf7a19bc1b51505 0x135c192433d8ad2 0x864411433f834e)) (q (w 0xd860518a5086af 0xd8e1ae80411441 0xb942db804115fd 0xde626b8baa86df) (w 0x26da176c2ed0875 0x29407c43958272 0xf2e03480bc8767 0xbfc1efc6370bcd))) (q (q (w 0x244c5bd832485ff 0x7e43e743ef89ae 0x1aea205cb77107e 0x16643cd4469820a) (w 0x12562cd879a890b 0x1e6a13fc2b904fd 0x9242c344c98b2e 0x13ae0ea86ba89cf)) (q (w 0x20ba282ca8b0f35 0x1fba28bc45b08ba 0x1dc228cc2c506ce 0xfb41d186e3081a) (w 0x15341fc453187d6 0x14f629d85a28a67 0x28822a5cac11075 0xa4c236456981ca)))))) (q (q (q (q (q (w 0x5c4037446d804e 0x1a2c24d82bf0292 0x24015859f0f1e 0x83c3e0867b16e2) (w 0x3bc21186150492 0x70c08d81370f0e 0x9dc0de81c110b2 0x11b42cd879b035e)) (q (w 0x46c289406f804e 0x7a4037872f0382 0x3be013846d0522 0x1320a4cbad0381) (w 0x11b611984238c02 0x84001859f0ad1 0x1bc2a58a1701de 0x24c037c1c101de))) (q (q (w 0x22077c0dd01f2 0x14bc57241498292 0x20f2289c4b906b6 0x3bc0a4806f0126) (w 0x1e6a037c5a10b3e 0x9c16340ef9026 0x7bc12580328293 0x7645aa4033829a)) (q (w 0xc7c23580da858f 0x122402a8b8481b7 0x81e29d82068a97 0x1e6a0fcc1f90f35) (w 0x155c3cd45658aca 0x128e251879a8aaf 0x15b22b4c53b0ad5 0x14ec254456b8a76)))) (q (q (q (w 0x153e2a7879a8953 0xac22a8c5510f35 0x14ec1de42b1804e 0x1236013848c877b) (w 0x15fa20dc0270835 0x9c2c0456d804e 0x15f6013857c8aef 0x1e6a1d5c3ab0f35)) (q (w 0xec43cd43af875e 0xeee29d83ba8763 0x149a1dfc53b077d 0x9c2924527804e) (w 0x122e013848a8a4b 0x1e6a104c53b0411 0x8043cd45638ac6 0x14a601385288403))) (q (q (w 0x18322bfc53b11b9 0x23cc3cd4581804e 0x165e429879a8b07 0x1842281c0270a05) (w 0x9c34e4599804e 0x168e4b5879a8b37 0x268a141c0270505 0x14ec17c45a78a76)) (q (w 0x16ae01386b685f3 0x9522fcc53b1609 0x27643cd4255804e 0x601380008c1b) (w 0x18ea308c53b0c5d 0x14ec4de4613804e 0x186e29d89ac8c2b 0x253a311c0270d15))))) (q (q (q (q (w 0x9c17146298a76 0x18be01386a685c7 0x7ca31bc0270d59 0x9c35841f38a76) (w 0x190e01386b28c77 0x1e6a32ac0270d69 0x9c13946679116 0x19be013870284e7)) (q (w 0x2b32338c027179d 0x9c1604673804e 0x11f6013847c8583 0x1cda345c027167d) (w 0x9c1094699804e 0x1a7629d87ca8427 0x1e7a353c53b13f9 0x9c3d246a9804e))) (q (q (w 0x1ac629d8bc68d5b 0x1eb2359c0270f55 0x9c10b46b58a76 0x1ade29d88a4842f) (w 0x1e6a376c53b0e15 0x14ec59147039022 0x1ee013807a8e13 0x1e6a33fc53b0cfd)) (q (w 0x9c20945678ace 0x107620e879a8827 0xa8a02fc53b00bd 0x14ec21a42a38a76) (w 0x1c2e29d8a2a886b 0x15e239bc53b16b9 0x9c3434579804e 0x1dee0138bea8d0f)))) (q (q (q (w 0xa12280c0270a01 0x9c1d34285804e 0x1abe01386ae874f 0x1dba336c0270cd9) (w 0x15543cd476f804e 0xe3e1c7879a8aab 0x6da3c9c53b16f9 0x14ec17e41b78a76)) (q (w 0x1d46013875085fb 0x27822d7c0270b5d 0x9c3b0479f8a76 0xe4601383908ec3) (w 0x11a168c53b05a1 0x16943cd40478a76 0x129e01384a68b4b 0x132a3d2c0271001))) (q (q (w 0x9c2e544cb804e 0xede1db879a8b97 0x15ea3d5c0270fcd 0x9c1a4457b804e) (w 0xb6601382d88693 0x200a0e3c027038d 0x9c08447ad804e 0x58e01381628213)) (q (w 0xb4e29d802705a5 0x57a178c02705e1 0x14ec16a415f8a76 0x62e29d818a85ab) (w 0x1e6a03ec53b00f9 0x9c407447788ee 0x6760ce879a8f5f 0x1e6a140c53b0501))))))) (q (q (q (q (q (q (w 0x9c51a453b9656 0x102e205879a8f93 0x14623cdc0271081 0x64c3ed4027804e) (w 0x188433a811109a6 0x1ebc294833905de 0x64e0e588690bde 0x14ca19cc7e50e7d)) (q (w 0x20a415580a9085a 0x139c4ce44d384d2 0x1bf228cc0ab01f2 0x3440b282490a3e) (w 0x32406e899d1536 0x14640e180f9037a 0x6aa28cc0ab000a 0x84536451f8532))) (q (q (w 0x14ce05980050f8a 0x4622f7cc350ef9 0x1dfa3d7c3bd16c6 0xb8c3bf47c5980e) (w 0x3742998c388f97 0x1f5e12781aa8f9b 0x1f3430585330011 0x1f6e0e184d08a67)) (q (w 0x1cc23eec53310c6 0x7a423687cd0be6 0x46c3ee82930522 0x5f441e80930382) (w 0x462299c7cd0a66 0x2fba0ebc1db03ae 0x76e124882b1446 0x1f363048a0b0835)))) (q (q (q (w 0xeb635183ad0011 0x24c3eec4230461 0x161c0e188c501f2 0xd240df47e58236) (w 0x8442c343498fca 0x13c407e86f28fcb 0x17cc299871f0bae 0x10cc2c386890732)) (q (w 0x1f9e26080f9014a 0x29436e81ef08d9 0x11c4372446d8126 0x1bea3f4c6dd0db2) (w 0x1a4414c817305fe 0x1bd416c41738af2 0x134432d81730e66 0x7f40f3818d0096))) (q (q (w 0x14cc0d787e90202 0x1ebc1fc41738386 0x134425382930802 0x5cc38c895903b6) (w 0x38c01e88c50386 0x3e40ff84dd0192 0x93415f811b08da 0x2714124824f0496)) (q (w 0xd2425c8a1f0976 0x1c11382090056 0xf43f341738a66 0x6fc0e08a630386) (w 0x135c21182330236 0x2436e817303de 0x24c16e824f0422 0x14cc05a80a5015a))))) (q (q (q (q (w 0x5cc1a4800882e7 0xa020b9c0ad05ba 0x126c3c4418d8272 0x142c2f3867b09e6) (w 0x76e27f879102ca 0x147422b82bb0775 0x1c0d084ff1222 0xb2c6164209807a)) (q (w 0x18441f98b8b0a56 0x20143da867f037e 0x61400384a90272 0x1e42140c4ff0342) (w 0x16b40c642cb89fe 0x6d41bc418d8272 0xcdc25d42d9911a 0x7bc3fa804c85bb))) (q (q (w 0x46c3a187310f3a 0xb6416e852b037e 0x14f428d82090502 0x6140ed84a9064e) (w 0x3e20c2c4ff0342 0x3fc5c442099406 0x22c00d82818d52 0x109c24b401b81ea)) (q (w 0x261460b810e85ff 0x9c45b042098412 0x15a41de820905fe 0x12c32d85a10036) (w 0x2e2c2f3867b09ea 0x12ec54484db0a56 0x142c18d84b514b2 0xb2c0ed84a902ca)))) (q (q (q (w 0xe401e80070006 0x24440be828b050e 0x146c28e83430576 0x6e0d084ff030a) (w 0x2e2c13080a316f1 0x76c254801b0fc6 0x68427f81850a36 0x12a41668a888413)) (q (w 0x9862b4822515fa 0x98c03e8a0314d5 0x1f8c26b89f912fa 0x824047826080fb) (w 0xaec1458287007a 0x1f8c5c5807d000e 0x146c28e82b70036 0xc0c2817d0342))) (q (q (w 0x23e27f84a903b6 0x19ec035828109e9 0x196c32a85e70386 0x168438e811b0096) (w 0x22c10f8029047e 0x2e2c03e808f01ea 0xadc1a1801b0fc6 0x5f4488851d0a36)) (q (w 0xe40c282870516 0x5942858003007a 0x76c27f84a90342 0x1dc07c401b8596) (w 0xa1c1458271044a 0xaec2b4809f051e 0x24145818d05b2 0x136c5c5852b158e)))))) (q (q (q (q (q (w 0x76c254818705ba 0x6c0c4851d0a36 0x1d5200dc1a109fe 0x5942858791074e) (w 0x6c242877309fe 0x155425285a48037 0x14741be89cc8053 0x1ae00d81a109fe)) (q (w 0x1f638086230dfd 0x13fc0d0806b0a35 0x1df423d870480d7 0x23e2618b088117) (w 0x61638e811b10e1 0x2da20c3c6450095 0x1bd4180418d86e2 0x21439641a18e72))) (q (q (w 0x8260c389ea83b7 0xa7a11fc6590919 0x135c2eb41a38346 0xa4c15742618982) (w 0x9ee13d827c8503 0x9ca143c7c10bcd 0x18dc05f428b8492 0xa3e14384ae817f)) (q (w 0x1c12045c08b0ee1 0xa7e171879b0bde 0x1a5c33b84430789 0x92c12685d90b7a) (w 0xb2e0e18ad0856f 0x1d9a166c82b0305 0xd7c17142d98b82 0x8bc095822c85ff)))) (q (q (q (w 0xc9e1d180148257 0x150431782150ac1 0x15e2066c1f1019a 0x2bec08c40cf819e) (w 0xb8c240830083e3 0x1c840ed8726842b 0x264104877283b7 0xd0e1358118866f)) (q (w 0xfaa0bfc17f0951 0x1f6425443498126 0xe9e14b8bbc86f3 0x1d221dec50908f5) (w 0x18fc36543eb95da 0x108e0e484f087e7 0x1aca213c25d0d65 0x1b9439386cb049e))) (q (q (w 0x11b61a789908887 0x2fbc4a482210231 0x1dfa110c1dd03b2 0x18b210acac5042a) (w 0xd3c309447b8746 0x120612881ba869f 0x39441d82db1441 0x191c30c8412895f)) (q (w 0xe8c41a83ed013e 0x28843b882bf05b6 0x104e25780f90126 0x288415f81870a61) (w 0x27b44048730830f 0xc0c2d08ac50b0e 0x41407e806906b2 0x104a257c1c303ce))))) (q (q (q (q (w 0x24c25784d70b42 0xafc06e809f01f2 0x12fc00481c302ba 0x177c0e081bf0976) (w 0x14c20aec4a9174a 0x8c42ff86450b42 0x3e404f80930422 0x1cbc037883b106a)) (q (w 0x25c20083d880df 0xd1402540978262 0x3e404980968263 0x12dc15f80dd013e) (w 0x1c3c0608592812f 0x2441e80e10e22 0xafc25b806f012e 0x57408d84a9174a))) (q (q (w 0x218c29783ca80df 0x12e40f8863106b6 0x1be2cf84a900de 0x177c33e83951069) (w 0x25e09c808d10b2 0x15c404f85a1030d 0x3e4003859f0126 0x25c3b2806f01ba)) (q (w 0x2b040bf8ba482bb 0xd4c25b87f682ff 0x79c02885130632 0x167c08080fb0952) (w 0x20f4070868d0e22 0x2441a85df10c6 0x1bc2b8815d02fe 0x3e2037c0970eca)))) (q (q (q (w 0x27c00440979076 0x1f6c31a415d8422 0x8c4397417f8526 0x140c35085bf0afa) (w 0x15a415c89450982 0x1dc13882250ab2 0x24c004809f03f6 0x167c254809702ba)) (q (w 0x1c9a03bc13b0236 0x16fc32c823308fa 0x4040f485030866 0x1c4414880930206) (w 0x1dc0be883d01c2 0x2203bc7650236 0xf620aec09f0142 0x1d940ae8a2f151e))) (q (q (w 0x7040be859f0952 0x1684547853082bb 0x40c3b285030c82 0x5762cf84a902ba) (w 0x55c3aa83090ee1 0x394237857b0a1e 0x166432580f90192 0x5720c3c04d0c32)) (q (w 0x167c3b281870126 0x1de03b81bf0386 0x12a403b8adf0231 0x1de037817f0b3e) (w 0x41407c80e50429 0x79c00f810101fa 0x6fc4468a89097e 0x5762548add00de))))))))) (q (q (q (q (q (q (q (q (w 0x1bc204bc13b012d 0x79a0bfc7310bb6 0x9ac08080c317de 0x20720c3c8630e22) (w 0x5fa0f8c97d0d4a 0x140c2df8009013e 0x25c04981870236 0x2b7408c815d0276)) (q (w 0x1de03b859f0952 0x1dc09c837905a9 0x18ba037c71d00de 0x2dc0af407783d2) (w 0x4ee05b86ec812f 0x5761bb81d50a4d 0x57e24a85a1077d 0x61e13f838506a9))) (q (q (w 0x12a448683af0579 0x12fc44c88830cd2 0x85635f82ae83f7 0x1dea112cc250f39) (w 0x9ae38e84330c1e 0x14f2138c3630381 0xfd41d48009112e 0x205403f80b30a66)) (q (w 0x167400e87ea84ff 0xefc08180b90e22 0xd7213fc07f04fe 0x7400f81c11666) (w 0xebc08180b90e22 0x205403f827f0756 0x1c44264856e84ff 0xebc1d5837b0206)))) (q (q (q (w 0x40c05c801f102a 0xd1640a83ab00fe 0x299c1a9c8e70fc9 0xd56254807f0172) (w 0xfd41ae83210011 0x1fc2ce83bf0166 0x7ec1a94379868a 0x1fc1df801f003a)) (q (w 0x40c1bc83550166 0x210c1e883870702 0x9fc38e8815079a 0x40c05c41fb868a) (w 0xfd41ad427f80fe 0x7ee0fd888304fe 0x1fc24b844b1521 0x121213fc1fb016a))) (q (q (w 0x28541e683458776 0x7ec05a807f04fe 0x1e940af8a5a84ff 0x2d43b2435381fe) (w 0x13242ce83be86ab 0xe1c1c4835286f3 0x208409c802e86a7 0x70c47e802f837e)) (q (w 0x3fc52d84d086f7 0x240af837b02be 0xe241c3837906a6 0x7ec05880b504fe) (w 0xbc0de41fb80fe 0x9fe1a283b8805f 0xae415d839b0c49 0x10440af802f04fe))))) (q (q (q (q (w 0x2c40fd807f0012 0x1d443bf4345816a 0x28c0fd80b506be 0x8fe31e823e86a7) (w 0xde6246882707cd 0x3f407a88ab0501 0x186432c841b158a 0x302c1f386470c7a)) (q (w 0xee4548803b07a6 0x2e9c4718359057e 0x7ec1ce809306b6 0x2d438e83550146) (w 0x1dfc1a2835300fe 0x2c403f800903f6 0xd7c605848c8503 0xafc60583e6868b))) (q (q (w 0x18f432d834506b6 0xd4e1ce860f0c2e 0x2a4401d83d31569 0x2e9c47183590772) (w 0xdec121834486f7 0x7241a982af0526 0x174c246405d80ba 0xe741af838b07e6)) (q (w 0xd4e07e86d6868b 0x18f432c841b158a 0x25dc4a48ae707ce 0xee415f82b907a2) (w 0xd145d3835b1212 0x7ec03f839d0126 0xa041aa80b50146 0xefc2d243458cfa)))) (q (q (q (w 0x215c18f84a500f6 0x2524517437b86ba 0xdec15f82e506f2 0xf44312835f0a5e) (w 0x46413f82b9079a 0x10442968719005e 0xe74049805d0e3a 0xd5405880a303f6)) (q (w 0x2d433e815f0502 0x4c2017c34500fe 0x1dfa02ec39d0126 0xca2017c1fb005e) (w 0xefc1dc82bb0992 0x1fc1f08711089e 0xba42d7415f805e 0x1acc40f871c8503))) (q (q (w 0x1b2c159858b0a5e 0x7440b842e98716 0x6ac2c082790aba 0x1acc14285c30fca) (w 0x1ddc372824f0c3a 0x29620b8c77d0e4e 0x1b2c174817102e6 0xf441d5838b0952)) (q (w 0xa043bc818706b6 0xac19083190082 0x2cc1f883f514ae 0x1b94127815f0eca) (w 0x7ec1ce80930e4e 0x8fa0afc303005e 0x28bc44183e906be 0xe7404987650172)))))) (q (q (q (q (q (w 0x5c601781fb00fe 0x2a8c22f80f51541 0x6ec246848b0526 0xec219860f0cb2) (w 0xf3c1d48329007e 0xd7c447837d07a6 0x5ce0b883f506b6 0x87407a8ac505c5)) (q (w 0xca4137803f0076 0xf3c1d482b31206 0x223c1be83d307a2 0xfc41fa835b06be) (w 0x57c0b9802f03f6 0x5ce2278328807f 0x2e4388801f0cd2 0xbc03f803f030f))) (q (q (w 0xbc03f8186807f 0x163c0788008830f 0x61c05983f107ea 0x1fc01f82490422) (w 0xefc264403f805e 0xfc078c31d00fe 0xfe01f832114ae 0x5fa0c3c0b31401)) (q (w 0x2584373417f8126 0x1cc40bf812309da 0x10cc30785030b7e 0x5fe059802f099a) (w 0x299c17d839b0759 0x12a42a7421d938a 0x1fc0bf8849043a 0x104059802f03f6)))) (q (q (q (w 0xfc0c383210632 0x5fc388817282ff 0xc541dc4173805e 0x239c0b841878576) (w 0xee428282b907a2 0x5cc18e8a0d077e 0x2e400e801f030e 0x1fc0af803f02fe)) (q (w 0x22c3a0401d805e 0x1bcc22f83c8807f 0x1c9c39686c10e4a 0x7405280f08117) (w 0x1104075844681e3 0x12c0e4865109a2 0x3ae3b386cb0dfa 0x2b14220858f0ee1))) (q (q (w 0x191432883e9080e 0x285c38e80eb0096 0xca402087650606 0xd6c56282fe82bf) (w 0x3ae09880eb057e 0x21b4297854f0971 0xafc38e835b037a 0x57c1ce813101d6)) (q (w 0x24c08080fb0182 0x28418181fb073a 0xefc484802f0eca 0xca402083b907a2) (w 0x1fc00e80a5030e 0x1fc0508a7d01e2 0xafc02e401d803a 0x741ae83f50eca))))) (q (q (q (q (w 0x13242528556803b 0x1761128576805f 0x1cc203fc54b0ca9 0x19ba075c6f1066e) (w 0x2d9c34740f182ca 0x26220afc11704c6 0x269c0b8c95b003a 0x19a44d341739396)) (q (w 0x61e0b882d702ff 0x10aa0dec4c9076d 0x1b4c08c41fb816a 0x167c254421d82be) (w 0x157421d423f892a 0x1e5a140c5770ada 0x10cc32c848d136a 0xc8c1bb83f285d3))) (q (q (w 0x10cc32c82e90ede 0xbee0558b2885d3 0x71c0e2820d0b79 0x1a5417885810356) (w 0x183c4054315849e 0x2fdc1a5431d8866 0x43439343218e9e 0x1cbc39485b106ca)) (q (w 0x842191c2110396 0xf1c0c9410d821a 0x20ac3d88365125a 0xc8c38d824d021a) (w 0xd2c107805517d2 0xc74025865b0bce 0x15c2da410d8642 0x1c41068a1100b2)))) (q (q (q (w 0x1e64118822d0a1e 0x43439684ed0f2a 0xc7428185bf0642 0xbc40e385bc80af) (w 0x1c608286c280b3 0x131c00989bf0251 0x128425684b30296 0x18842f286630cea)) (q (w 0xc1418482c50c4e 0x436156875a8027 0x1d443b0836707e5 0x52e3cd87528253) (w 0x60a0c9c4090919 0x7dc5d1420d84ba 0x8b619c81aa83ef 0xf62156c1af11e1))) (q (q (w 0x8ac1f64309869e 0x4e429d422b8c46 0xca63ef841a8647 0x18ba19bc24f04e5) (w 0xce6065868712de 0x1f7202cc25500b1 0xd16396871d09da 0x1de20a2c4b50289)) (q (w 0x115c37584930326 0x2e9c07180a306be 0x10cc32c8483003a 0x36a1a7c31f0ebe) (w 0xd5624187a3003a 0x4e44028b4b037d 0xafc1f280da86f3 0x22344908765044a))))))) (q (q (q (q (q (q (w 0x46c16884bf132e 0x72427886550e0e 0x12140b6804b0c8a 0x1e4418f83790e3a) (w 0x1b5c3a184850952 0x16da168c5a10ab6 0xde618f800307c2 0x12343be820d0dc9)) (q (w 0x227420089a70842 0x12c026865b0c32 0xdf41d480db0752 0x24841ac835f111e) (w 0xb441bc87651186 0x8362ce85a1063e 0xd3a168c43503cd 0x296c18f86a30e46))) (q (q (w 0x16da106c20d0e3a 0x17cc1a7c31f0006 0x836071820d06f3 0xde409c87db037d) (w 0x83652d80e3041a 0xd521bcc01d0905 0x8362d0820d063e 0x285a089c1130285)) (q (w 0xc7c3518003007a 0x11643e5403d841a 0xd7c44783a908ae 0xd5618f803d06b2) (w 0xc7c1ac806914e5 0xe0600e80f886f7 0xd541bd838588ae 0x115a1aac31f007a)))) (q (q (q (w 0x1e8c46f88150752 0xb321bdc31f06b2 0x36c22b845905c6 0xd641af87a30752) (w 0x50c08a81550c52 0x2594541804d0c32 0x285c0bb835d037e 0x16741bd83550006)) (q (w 0x1a8c063803d090a 0xe120a1c20d063e 0xf40a182bd0682 0xf618f83590f46) (w 0x21b4539827f08ad 0xf418f8359000e 0x2594541414381c6 0xe0406d4155837e))) (q (q (w 0x55429782dd00a2 0x1214254820d06ba 0xf42db83590b3a 0x38c2ad80030f46) (w 0x10a028c719063e 0x19206dc177034a 0x10e06d80430d1a 0x79a032c7a117cd)) (q (w 0x12ec09684df00d2 0xd6406d8043036a 0x12a401e80030b6e 0x38c2ce831f090a) (w 0x404108403d80a2 0x296c0d582490b26 0xd641bf806501fa 0xd7410689650b42))))) (q (q (q (q (w 0xc7c071803d037e 0x50c46f8384807b 0x1e8c0718051007a 0xde422b403d863e) (w 0x2bd418f84670087 0xf243604051863e 0x115a06dc72d0e4e 0xc7c241801d14e6)) (q (w 0x2fbc135412d80a2 0x43c05280c1069e 0x14401e820d0906 0x296c1ac888f00ca) (w 0x4b42d087a308d6 0xf618f8043063e 0x11641ac82ff0efd 0x120c082801d08ae))) (q (q (w 0x1b3201ec03d063e 0x10e36784890c46 0xc2201ec0e30079 0x286438e40519816) (w 0x132c07e870680cb 0x4e422240c18ee6 0x50e1438b08825b 0x5563b28c0b004d)) (q (w 0x6963b286f10132 0x3ec383863b0ee5 0x2fe419641b586ce 0x6ac30981cd03a2) (w 0xd9c3c884f1060e 0xcbc3e541cd8e86 0x121c20284030626 0x184c3b282c506a2)))) (q (q (q (w 0x168452d81cd09de 0xb141a881b5087e 0xd9c0d280fb0e0e 0x1e320d2c3df0eca) (w 0xf7c1a888310b3e 0x6d63b282c506ce 0x9a450980e31675 0x184c3ce8c0b01f2)) (q (w 0x7363b2878d0f36 0x296c09b80f10381 0x37c07180d70012 0x38e3a180f90192) (w 0xad400986970199 0x101420183e3001a 0x184c19687c10d26 0xc142f385030f36))) (q (q (w 0xd4438e80e30ee6 0x6d43a183df00aa 0x1d9416283670126 0x732006c1a50e62) (w 0xc2c38e831309de 0x15402983510c66 0x100c1ef82e30262 0x55416080270146)) (q (w 0xb140d28731001a 0x296a006c3670eca 0x1344009c0e101a6 0x3ba013c8c50386) (w 0x462029c0ab037a 0x3360df824502b2 0x4dc0018a931552 0x2c409b87d9048a)))))) (q (q (q (q (q (w 0x3c6186816e81c7 0x44e0c481131431 0x15220aac4010c25 0xac41ed820f05de) (w 0x5be3078659055e 0x6260f689a71291 0x5ba0d2c35714a1 0x6d629485270336)) (q (w 0x8ca0e6c0930461 0x1e7c1ff41d18236 0x564600420d87fa 0x1a620acc1bf0382) (w 0x10040b841bf94b6 0x9fe4ac871c84d7 0xba143ca1d0e39 0xb061d582b58ac6))) (q (q (w 0x1620efc1df0e39 0xfe202cc4330c1e 0x1ab2166c3b5015a 0x8ba16ec613074a) (w 0x76438e422f8c02 0x5d60ba871c83b3 0x1dd2099c1330e39 0x16ac39442ef8b56)) (q (w 0x11e217fc7210e4a 0xa5c1574305852e 0x2cdc6078bee860f 0xc9c2fa85168613) (w 0x184c322899105ce 0x244a173c04b0602 0x1c72185c35f0386 0x82431c430d8726)))) (q (q (q (w 0x140c04c86410627 0x1ffc38e42ff85fe 0xcbe29b871c864f 0x4e452881a502b1) (w 0xce15380328683 0x1d9a1a7c67f1859 0x16ac5f042ef85de 0x1d2c042878286a3)) (q (w 0xd5e5e6862286ab 0x1cba1b8c3710c25 0xa32109c7290426 0x9a41b0437986d2) (w 0x24b4357875286c3 0x4ae2f0812a86f7 0x6aa1bfc25d0d0d 0xe06205824914b6))) (q (q (w 0xe1605486b70f65 0x300a135c26b0ec9 0x21621c2c753070a 0x173a16bc2d706c6) (w 0x1d921c4c1d506ee 0xe4e200840702e2 0x14a21a0c3410e39 0x18820b7c36502de)) (q (w 0x148a1cac11108b6 0x1bca1cdc727104a 0x143c39843a58a3e 0x5be344816e875b) (w 0x7dc004818b0dbd 0x1d920c5c24904ba 0xe163a98407070a 0xe1429188eb0315))))) (q (q (q (q (w 0x62e3a9874f0272 0x5ba1a7c34f0e39 0x1ada183c60f060e 0x10450c438587ea) (w 0x5a413e43af90b2 0x4e40fb80088773 0xeee592871c83ef 0x421dfc2510f39)) (q (w 0x139c12243cb8da2 0x9c6138871c879b 0x1f121e7c00d0dad 0xf4620082250abe) (w 0x1bc401280a70045 0x441e8857704ba 0xfea011cb310f3a 0x148c02e8093073a))) (q (q (w 0x7bc12885810a86 0x46c15f80230e62 0xe24047893b0dae 0x1e443cb849b1662) (w 0x10cc34f87890f3a 0x8e28186930cd6 0x9e427983310509 0x16f4342869b078a)) (q (w 0x140c3498295052e 0x5a40cc84f2804b 0x53c0a3814280bb 0x126c0d58587004a) (w 0x14a40cd8258814f 0x95c12d82a71236 0x1bac373814f8986 0x5c2f1416984ba)))) (q (q (q (w 0x1740e585d51276 0x1bac373849b011e 0x188434140178dd2 0x1c8c0a7834a80bb) (w 0x9140fc81588333 0x2de05b81371562 0x2482033c0670e39 0x7e61c388190cae)) (q (w 0x244c5f7822110e5 0x135c192833f0d4a 0x18240b383948443 0x74c15841678f92) (w 0x9663f8873283a7 0x3ba0e9c24d03a5 0x2f8c08c40ef815e 0x1ac29a417982f2))) (q (q (w 0x269c39b83f8850b 0x12fa0c4c1ed0312 0x10a440e4325870a 0xcfe13386b08663) (w 0x10cc34481b509a1 0x5c420f8252836b 0xdc21cac5f904a7 0x1abc1354371882a)) (q (w 0x9ae025865b0602 0x7f21e2c1230f11 0x24b43cb43d18202 0xf4e025865b156e) (w 0x1dca1efcc050341 0x1d821f0c6f108f6 0x4bc38e43e3980e 0x4fe0d7813e825f)))))))) (q (q (q (q (q (q (q (w 0x1c720c0c1810e39 0x77438e4137826e 0x7960d781e483bb 0x1c720e0c1c10e39) (w 0x4e438e417d82fa 0x5de0bb871c8273 0x1c720a0c1af0281 0x67c38e43e58c4a)) (q (w 0xf9e475871c833f 0x1c721f6c1af0bd1 0x6bc3d343f190a2 0xffe0d78a5887f7) (w 0x1c72209c1af14cd 0x2a4c38e4415950a 0x1086543871c883f 0x1c72214c7d90e39))) (q (q (w 0x228438e442b952a 0xc460d78310886b 0x1c7221dcac90e39 0x216438e443f90c6) (w 0x1116575871c8883 0x1c72223c8050e39 0x6bc49b444b96fe 0x119e0d786a688b3)) (q (w 0x1c72235cc4f0e39 0x2c6c38e446f90d6 0x11ee296871c88f3 0x1c7218dc1af0635) (w 0x6bc60d40ed81da 0x12260d784908907 0x1c72248c7190e39 0x198438e42238446)))) (q (q (q (w 0x128658a871c8927 0x1c72257cb770e39 0x104438e44b58bd6 0x12de0d787a48823) (w 0x1c720a2c1af0289 0x6bc0d644b98f9e 0x12ee5d7871c835b 0x1c720a9c1530e39)) (q (w 0x31c38e42d585aa 0x102e205871c818f 0x1c72163c2c70e39 0x1f3438e44ed906a) (w 0x8560d7821489e7 0x1c7227acba50e39 0x208438e41d783ae 0x1416560871c89ff))) (q (q (w 0x1c72284c5190e39 0x290c38e450b8a66 0xc8e191871c8a27 0x1c72168c2d10e39) (w 0x6bc1a24027804e 0x4b6096871c835f 0x1c721a2c3610e39 0x56438e40cd819a)) (q (w 0x44e089871c82b3 0x1c720d2c1a50e39 0xe0438e40e381c6 0x5e60bc871c86c3) (w 0x1c7219fc33f0e39 0x7dc38e4381875e 0xb5e16b871c83ef 0x1c720c5c18b0e39))))) (q (q (q (q (w 0x2dc38e4097812e 0xebe02a83f2816f 0x128e24c8bfd0945 0x161a28bc1c30f75) (w 0x1343008a7b030a 0x66e0cd8680830b 0x217c562840109e5 0x32406880df083a)) (q (w 0x295c3f680f90012 0x1076128818481bf 0x296a28cc7430992 0x146435981ab06a6) (w 0x25a4502451984a2 0x147607d87048a37 0x1c228cc5190f39 0x3fc52d451f83aa))) (q (q (w 0x48c14745278356 0xe442608594851f 0xfe415f839d0962 0x1804119809307fa) (w 0xe46281866b009a 0x1bc426880fb14b5 0x6160c28033049e 0x1d0c02685c509de)) (q (w 0xe4621683908963 0x185405682bb0bed 0x109422485f90012 0x296c3eb86f08577) (w 0x1b72224c0ff0206 0x1372294c24f0206 0x1541a9452b849e 0x1342e281848a5b)))) (q (q (q (w 0x16d40b580ce830b 0xe443b2809b013a 0x20cc124824f0de2 0x1dcc0918a7b0466) (w 0x13430085f10f12 0x1d0c0c2859d03de 0x26e264851909de 0x191c1278099045d)) (q (w 0xef204cc3e10de2 0x3ec52d870706d2 0x1dfc3b983a30132 0x2c2a04ec74303de) (w 0x47c2de40cf9106 0x1f5c12a8a7b052e 0x10cc30782f1049e 0x1bc208fc04d0c02))) (q (q (w 0x1acc36b416b8d2a 0x8be20382e6830b 0x4aa178c1d50b0d 0x29ec14b8295028e) (w 0x13430081ab0b0e 0x3fc116412b83de 0x8b61c5835a828f 0xe4607c81010e21)) (q (w 0xef626f89ab1281 0x6d226fc1cb0a49 0x1cfc39982590396 0x26604c877e84b3) (w 0x14641ca809d0ec9 0x1e5a04ec09b0b3a 0x1714019877f060e 0x10cc02687550256)))))) (q (q (q (q (q (w 0x26c25584ef0e86 0x18ba019c5190ae2 0x27401943958192 0x74c12583a68067) (w 0x7bc3cb834b0e46 0x10cc281860f0d26 0x15c425584ef074f 0xcc28c809b0e86)) (q (w 0x2fbc13683428067 0x1d940f78099086e 0x16740b9804f0e86 0x26604d85190066) (w 0x10b4052805f07f1 0x5ac0e2805880bf 0x128c0f840598de2 0x1a4c02c805f0eca))) (q (q (w 0x1dfc3aa87730a06 0x167428c809b0e86 0x16604c84b10066 0xe5c2b584e7166d) (w 0x69c26a81c303c2 0x26c28c809d0066 0x161a019c059022e 0x1cfc01985290a3e)) (q (w 0x17e295812a80b3 0x12ac2778059074e 0x1464019809b0ae2 0x266124852680b3) (w 0x16426b8a1b17de 0x132428c80330136 0x73c14a887c8067 0x161c0d5812700e6)))) (q (q (q (w 0x1343008a7b1702 0x166219860f03a6 0x1ce06480d7037d 0x3e4032809303a1) (w 0x8a04dc033007a 0x17ec02c40238066 0x19641ed80f10802 0x150c2cc86790866)) (q (w 0x1a4c24d853f0ab2 0x1e243aa81ef0a06 0x26c01187970f22 0x7bc039804d0c02) (w 0x8e3bf87430066 0x29cc07a80bd0121 0x10401c8bcb10da 0x44c08d80ad01ce))) (q (q (w 0x24c00f823306de 0x296c07c80fb01fa 0x15e413e80c90526 0x89c25d816506c6) (w 0xcc02685c50c02 0x166011874303de 0x1dcc1e9811f073d 0x8c02c87890eaa)) (q (w 0x26a011c77f0e86 0x7bc026860100e6 0x8e224802280b3 0x183c240827b0d31) (w 0xcc02685c50866 0xa9c53d407383de 0x7bc31b81230fa6 0x27601987908137))))) (q (q (q (q (w 0x27404dc09b0f11 0x17c430080230e86 0xa6428e4023809a 0x4ac12880731112) (w 0x263c12940738956 0x1b9408086ca813b 0xc1c080823c81e3 0x10cc3bf87550de2)) (q (w 0x1e5c095824f04a2 0x27625484ab013a 0x16601980590a79 0x101431584610e0d) (w 0xf6c496830701f6 0x19643bf87550de2 0x92c128843300b2 0x1d943cb812b049e))) (q (q (w 0x8c2558073013a 0x1d0c02f87430066 0x5aa011c0230956 0x17141ba877f01f6) (w 0x1d0c3c881ef0112 0x13740118033009a 0x10cc307879712c2 0x106429140238046)) (q (w 0x3ec07e86cb0d76 0x17e216817080b3 0x6ac0ea805914b5 0x1e5c1df879d0b0e) (w 0x95420b87be80b3 0x1bc41e3845d039e 0x294171861302d6 0x39c07c877306be)))) (q (q (q (w 0x89c06f8485004e 0x1e5c0e987430046 0xaba013c4330c1e 0x40452d86d703aa) (w 0xf0c0c6407381f6 0xc0412a862d0326 0x1cc0b586f11816 0x183c3a180270eca)) (q (w 0x12c32284330cb2 0x8f40b540278f2e 0x12141e980fb01fa 0x9c3aa87970046) (w 0x1f4c3c440278efe 0x17c43cb81cb0f22 0xcc0138743009a 0x16e4187861280e7))) (q (q (w 0xa0c19684f7005a 0x4841148765093e 0x6cc02f861f0bba 0x1d5408885bb0b7a) (w 0xa5c12687911832 0x17c433c8307052a 0x1c8c1a5816b0782 0x8c219804d0b32)) (q (w 0xcc02c85710e86 0x9c0e580730956 0x8e224877f0f2e 0x22013c51301f1) (w 0xb601e8a1309ea 0x166309830b0b0d 0x126c01283b9056d 0x19e4335804d0b8a))))))) (q (q (q (q (q (w 0x140c34981ef0b32 0x10743ce4025849a 0x26c3a1405f8e86 0x18042f8879100be) (w 0x1e2202fc033009a 0x29c0954025804a 0x1e4401285990cf2 0xcc01185210e86)) (q (w 0x1e42012c05f0ae2 0x180401287430136 0x96019804d0be2 0x1ee202fc1d91349) (w 0x19c436b4073850a 0x117403c80fd0b7a 0x1bc41af82e30c26 0xa540e180fb00e6))) (q (q (w 0x6ec2c3829714b6 0x1dfc3a184330c1e 0x8c01284850ee6 0x18ec0cb830080e7) (w 0x1c1c54c836909a2 0x93c37880fb14b6 0x17343bf877300e6 0x9424287430866)) (q (w 0x9424240738892 0x1f4c0e486d70182 0x17c43c88c190f12 0x1cc3a18033009a) (w 0x1ce0818468804b 0x301c35582ed0d59 0xa5c52d829501f6 0x1e741288481075a)))) (q (q (q (w 0x12ac29082270efe 0x8c219860f004a 0x14f203cc4490e86 0x184c0f8835f0d72) (w 0x1bc42008807086e 0x1dfc124824f17de 0x135c25587430256 0x9401180330952)) (q (w 0x3ec605409b80f2 0x1dfc0e18059033a 0x8c0d5858714b6 0x16604d8079004a) (w 0x159415e84b903d9 0x2fbc59b84d90ac6 0x1e401980590492 0x16604d80250046))) (q (q (w 0x9cc0e1838f0dad 0x183c18d84a90b0e 0x261c56d409b8866 0x70c2688791052e) (w 0x158c15e832b03da 0x9345f78b3709b2 0x1d0c04d82490496 0x126429085990cf2)) (q (w 0x8c02c831b0952 0xcc03c8227004a 0x10c42cb40238892 0x961af888f0ede) (w 0x332019c0230e61 0x4dc426841f017a 0x3e407e80d10012 0xcc10b877e80b3))))) (q (q (q (w 0xd7418f827080f3 0x54c0e0409b80ca 0xc0028137109a 0x1660ff8058813b) (w 0xcc060c4110681 0x1c9206fc079019b 0xe6c1738211005a 0x1c9c3978765104a)) (q (w 0x12a41a7869d0e5a 0x12ac1a6802301be 0x123439c402d80f2 0x185c303865b04fa) (w 0x7a414982af0c1e 0x56404884af01ea 0x43c53980bd10da 0x70c517835f00d2))) (q (w 0x28c0b280391882 0x144c1c08bcb016a 0xc8c1a0844100ca 0xb426480330272) (w 0x2d80f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2332739578539458082276755523690574),(6,963826951616323601),(7,6125540256393235927987932551790632),(8,1035928528602734689),(9,10403012669),(10,846849518089030855946956030024),(11,270913263245002115761839449161521399401897226311893016),(12,136903090692231),(13,15906488491),(14,14161666199),(17,1523767),(18,7140024747471256077515923030548567),(19,1053944578527379502),(20,75264524655616365983866994),(22,9150666047629701890094),(23,1099004767009914994),(25,1523894),(26,1121515068766748853),(27,1121499123834839191),(30,14698537099),(31,856729468851422489244722987090),(33,579425458335449234233570484240),(34,96768433111086),(35,1103501769634365555),(36,936862535705043083),(37,428),(38,432),(39,1121528814138679501),(40,7895891064023201472534),(41,1035946124077326450),(43,9150666050928169631791),(44,8855274925527126949934),(46,200666509836360),(47,9187564032779745599534),(48,109412029908202684592807978),(49,828762946549137454),(50,1053944578527281198),(51,1053944579668107310),(53,1941675),(55,8523359635189950996526),(56,123707540848656),(57,15099691024),(58,6368958884011645846577117779017768),(59,98410317701146),(61,1117019163707097185),(62,70730646652354481600380956),(63,69520835506133846121111594),(65,1085496168627699919),(66,62128917250127),(68,16106528815),(69,871582331471207821086140006454),(70,963884132261617799),(71,108203325485551235583762470),(75,7932937721840172687406),(76,15101018297),(77,8634008580483070607406),(78,100615381377070),(79,12550611091),(83,896304860460459356844454273080),(91,968374534259228718),(94,131953543487632),(95,6369256037377222894484793686614043),(96,1058472919918108718),(99,1035930730847363118),(102,1058472919918133294),(103,8043717278671794569351),(108,824256598410469415),(109,106394327572149129712468022),(113,129204898291758),(117,8043600154840147886167),(118,1085496714893525038),(119,8486470661088258187378),(120,123151744958480),(121,4665511347751915930953296146292870),(131,1085491219147350155),(132,4464548958985185861649),(133,114363102052491),(134,8486511197880870289497),(136,222104838832168),(148,554661822731942930498697486415),(150,9187564043223428407342),(151,100616656707630),(152,47834259308566),(153,8892172917275247042606),(154,1040455771018895529),(155,100616522227758),(156,127005875298350),(157,8043748803868984664179),(159,819747502366441519),(160,1035920284480225327),(161,517972787999858726),(162,8892384585907574980655),(163,1080987618110210104),(164,62129386946608),(165,9150512855415328997454),(167,111225640025576760706310201),(170,14563418192),(171,12766128746953534160922),(172,101716906524718),(173,103367400792108542871592982),(174,1657386792527863825),(175,1121499123834855559),(176,131951059468335),(177,544997683829014575),(179,1081710019533344039010636854813641643728896026),(180,911196412949403647653559377977),(183,1020098864315165366544085942316),(185,1121528813870309583),(186,102815948431406),(187,95119232557102),(188,1058446529826791470),(190,102815813951534),(191,1121515618656968902),(192,129204093018158),(193,11806925115755695177784),(194,9664135215),(195,136904701567183),(196,616566985868115293249096302707),(197,337599989592382750654689843269512611872814),(199,118209782366265),(201,1585320400987488281),(202,3793263735438554786575352534868118),(203,5760432135305891039584357900853274),(204,13577348635934663172143),(205,4021867640762111950909),(207,12684992558),(208,8265123232005696979002),(209,103916332548273),(210,1040432131384459310),(212,74962293200719306162569384),(213,491576),(214,8523413693780991590447),(215,72544035498868365467181078),(217,1360149213027319846),(218,36271944012020027274944560),(219,9187460449436949430387),(220,1121528812863619241),(222,968387731620257906),(224,11409866798),(227,3154452505),(230,1396198901371297830),(233,175929444196393),(235,98967925956654),(236,132503030833198),(237,8855446074959027961910),(238,132503030800430),(239,132503030603822),(241,1013429775409537159),(242,797231703320035375),(245,1548344),(248,75264524642109967228846195),(249,75264487744095128089059443),(251,571984519989683820992238870574),(252,9150670556728431222991),(253,127008023109815),(254,1080987069696835665),(255,10537320587),(256,100617327632498),(257,127005874331694),(258,56826413423925238221193362),(259,837768498751094899),(260,517963990832963606),(261,175937967030319),(262,8043748798918967836787),(264,136351656902713),(265,614087779435304772844225495094),(266,1441283831818059823),(267,1117024664419754081),(270,1121499123834781831),(272,75264524642109967228846224),(273,1080966727187955758),(274,136354475982937),(277,6936868843000473018281953585455155),(278,132505044304017),(279,36574249253899980145090638),(286,9664602161),(287,1859771),(289,353),(291,100617260679306),(298,175925820301337),(300,594273485399421968810917707823),(304,911199133143534076116367179830),(309,1040445321497026652),(319,132502560841774),(320,62476170258213150600719049684406378540),(323,132502292406318),(325,175934275969041),(326,12766200861180407021594),(327,468430992672481327),(333,1121528812863414441),(335,74961665939322517894914128),(336,12685099164),(337,837770147146031219),(340,136354542321692),(341,1121514516997619865),(342,8486326530504804843567),(343,21475328048),(344,21475295280),(345,9187564034978970435768),(346,9187514493733734596722),(349,5050914272049659562672094153097331),(352,9187514494833447551090),(353,100617260679303),(355,1085496714423746606),(357,1121528814205984817),(358,120411020517523),(360,594267440659900174887608541230),(361,70730646931578211273465906),(362,69823804974949733793423406),(363,70730683825120790692945966),(364,8265123215508995792923),(366,8892123343589384847416),(367,927825094242844729),(369,6510313552),(371,34760380886610823061626958),(372,72543814282076665166962775),(373,75264524615084520771281096),(375,569520125960471728564357226575),(376,7583760401),(377,74961665925842512922214550),(378,1121514518809747640),(379,1121515067826962569),(380,136903225057395),(381,12282208403),(382,7505070978810781986970028349177906),(383,569518312129322200471960215577),(384,6510313560),(386,50180425797706665224329715836525076522),(388,5050916748231932676825507436077208),(390,8670798477592051728430),(392,9187564044321865908271),(393,846820508149536170096974290966),(394,29319808788890782911373334),(397,75264524655623515695136815),(398,1117024661197520943),(400,9150666037732418633775),(401,1040432129102463022),(402,571996610391704227035112325235),(403,132502762373166),(404,106394327545113236149641304),(406,1837521980254511180),(407,1121528812326428718),(408,1121528812796452979),(411,1441182120482643985),(412,96720817753091287584038941),(413,8855486620552029077654),(414,75263749811297729922900116),(415,9187316318854703898670),(416,127005875159086),(418,1121523313090437166),(419,856720401243413320762238025787),(420,1540314091594899526),(421,7583760431),(424,4421921855087796122036992874258511),(425,1286160),(426,8855473096551423549528),(427,517972787932479537),(432,72846303865313608063664174),(438,1747449987371507729),(440,66528037576777),(444,104580717454789898616406075),(445,106394622638951579467350103),(447,1441218405171699737),(448,70730683757550851753033774),(449,1121528814205788361),(450,64987548226604016281632883),(452,1855549574514221073),(456,963870386151366795),(457,1040445321497026649),(458,85216178167858),(459,1008923428546789520),(460,10201014327),(466,819740898048278582),(469,118211795902578),(471,67705454357184921935142959),(472,117112149532786),(473,14429667481),(475,8634044614227690414194),(477,9150670557824788332590),(478,9187519004480456212649),(480,1855545175393804336),(482,126447528566823),(484,1585329197751697425),(485,8486470661638013788257),(486,100616455241776),(487,963849492007493711),(488,1080987069696909393),(490,75264118786712700137881800),(492,48384350666774),(495,614085967375065207023912886330),(496,103371201042077303591067703),(497,1117005967487271009),(498,64685206127272410330783790),(499,129203757473838),(500,1540279456911474710),(501,8265105228602035347534),(502,8560329705972183662639),(503,75264524642109967967109296),(504,1085494517078237230),(505,8264825971336050040848),(509,569508639874070957905364803631),(511,8523413684433464639535),(517,8892371076209278074926),(520,1058459724167700526),(521,69823804979453883109654575),(522,102815478538286),(525,193520556802136),(528,132502762340398),(529,32438747373585),(531,66523607801873),(532,129205166981166),(533,12416524334),(537,413),(538,101167351808046),(541,96767157788718),(542,544997684231733304),(543,102816149495854),(544,127005875322926),(545,8264961083726608728111),(546,70428415458710186940743726),(547,1044962122311065646),(549,1040449723772100654),(552,1008919575893114927),(553,12214280217),(556,8486331036855090610223),(561,8043708243427744768027),(562,3431499767861029175324),(563,569508639911113083534466506799),(565,1085468126920122414),(566,103367400738063698075721807),(567,8855495627750746710062),(568,53330273763357),(570,123160135155868),(571,986407080079573106),(572,129206240804910),(573,132503433453614),(574,12987624833858474352727),(575,1585333595798102089),(577,1035937326977835055),(578,1794162),(580,8486470661088258187311),(581,193520556802128),(583,9187577545776375971992),(584,132502762119214),(585,932330344748769326),(586,1532018),(592,824257699667869742),(595,8043708243432174264408),(596,15705333875),(599,1040432681274720302),(602,72844680538322124657705006),(603,131951059501103),(604,132503232192558),(606,15201202598604197003289),(612,1925234),(613,50031738830877),(614,1035927981262946350),(615,102264849514512),(616,491568),(617,1121514517198987417),(623,1657386792527921199),(626,554643081245616748290342846511),(629,684626315781218328),(630,842267148361449518),(632,3959816221),(633,29319845722914076561358874),(639,96768634216494),(640,463919145969901590),(641,420),(642,127005002620974),(644,1008906931710722094),(645,14429937710),(647,8120623152),(649,1053944578527420462),(651,93463790362641),(653,981902928750280839),(654,136349710483484),(662,10536738863),(670,128657491705971),(674,13429720619805338624043),(675,517964540790104090),(678,134704335896755),(680,15235178610),(681,1540340479873966102),(689,136905641074802),(691,8338887703498350567538),(703,1121523865061326963),(705,842273746773524594),(706,75264635363109005356892328),(707,458800),(716,416),(717,481935743771099215),(721,101167351881842),(722,9187496482082192269426),(723,1040433780785995891),(724,11408908334),(725,4243215057748501389391),(729,126458401448087),(731,1035945575932575878),(734,224853617901608),(737,63779392733266),(738,3547451),(739,1585329197751664657),(740,3318031),(741,481917599077490714),(744,3514653),(749,1396146123604959254),(755,424),(758,7932942225992777425031),(759,9150593986731289845789),(760,3547439),(761,14429905050),(762,3187015),(764,9187460451637516640371),(766,118211393167510),(768,3547447),(769,36269877760486248263516184),(770,3350841),(772,436899747295887408),(773,14429667475),(774,132505044328562),(776,6863013045421294633075),(777,6510280784),(780,3547457),(781,1121523865396904051),(782,8634112177563386011744),(785,517972787932479526),(787,224306009833544),(791,32989308665882),(797,53332421509149),(798,3383639),(800,3449175),(801,517972787932512298),(802,3514711),(804,3383643),(806,1121523865665241272),(807,1860035030454681622),(808,3514715),(809,1035945575932190859),(810,26391433527334),(811,74962293200719307437859016),(813,3514721),(814,74962293200719307437867208),(819,968374537346556018),(821,3449191),(822,69521130482871455388450832),(823,32989308600346),(825,106394622792065170369339409),(828,3416427),(829,3481963),(830,12282159242),(835,175925820325917),(837,34760565381070958293868591),(839,1121499123901980838),(840,927827290380279867),(841,3449203),(852,12987624833859011608673),(855,1585333595798208599),(857,3758481425),(858,846820507706404471567714803734),(859,7785363769252576936051),(872,118211393020039),(886,8043748803866770071667),(897,8302003222002040750194),(900,569518312461471699435135221875),(901,1103481976277581939),(902,9187564045425673248975),(904,963870386017198219),(905,8486488680436113793171),(906,175929444237359),(907,8634004010904221769771),(909,66528037232687),(913,7583793199),(922,9150593984536695742522),(934,15201202598604196995097),(936,117657945514064),(951,1585350638228398160),(957,11807033199946923212847),(962,1116994972370288697),(969,1121523862913581171),(972,1117024661197946937),(973,66526963753040),(980,9150666047626010296409),(981,13577731441902855397424),(982,481918149437284378),(984,9150666047629634240600),(987,4462655056206179551408873255616652),(988,11812552750),(990,614090803521155593099473961007),(992,3481959),(993,9187564039927309738191),(994,136354475475033),(995,12282183818),(1000,113257281757265),(1002,9187564043226247192749),(1005,1450044),(1007,8855419025868775497821),(1008,12765664862997775466522),(1009,1085494518957400233),(1010,136351656902704),(1014,14430101639),(1017,7637848342013284106256),(1020,132506722082992),(1021,8486511180284925698087),(1022,132505044328583),(1028,981868287690743863),(1035,14698111110),(1036,132506856317129),(1037,702645112874147868),(1038,1121528812863561843),(1045,1117015865104793657),(1046,1121496924475826326),(1051,118211661455507),(1053,12550627462),(1054,12550586507),(1060,127008023118031),(1074,74962293200719305290121384),(1078,1080987070167130256),(1079,14698127510),(1085,132506252378321),(1094,1121528813870399654),(1095,132505379938511),(1096,1261591),(1097,12282183827),(1105,12349530259),(1109,131951059410991),(1112,11208441991),(1116,8302003220902328230038),(1124,14698340499),(1129,136904298930380),(1131,74962293200719307437891784),(1135,123709890977992),(1138,136903694680169),(1139,9187577558973267247304),(1158,127007620407462),(1159,1121520016703504534),(1168,132506252337354),(1170,1085494518890553551),(1171,8486475169637500305608),(1174,1585329197751697487),(1190,1080992019110232231),(1192,132506923425997),(1198,1121528814205984976),(1203,8892393607397393498168),(1204,981886983818403975),(1207,100615380738099),(1210,8486466158589753491590),(1211,8486466158589753491595),(1215,8892267487367984668808),(1216,1035947225669755014),(1224,12618090910408166268998),(1227,127008761258150),(1230,101167351947411),(1231,927841588460568623),(1235,136903762043084),(1236,1121523315976560841),(1249,129207314809039),(1255,9187564044874642219212),(1258,101167351930931),(1261,6936839127603273488371326264623110),(1263,127007553347719),(1269,12618090910408166268950),(1271,1085491219147604039),(1282,14429667463),(1284,819741449146253359),(1296,1053962173465280650),(1297,8265118744350733107257),(1303,1117015867252736089),(1305,12282183815),(1310,98416626581638),(1316,8486470663288824971398),(1318,6125438744705404038538038238920710),(1322,1080977169931173935),(1325,12483526717),(1329,1040455773166624934),(1330,75264635363109004216041653),(1333,1121523862846480534),(1337,8855446083207043825808),(1348,8523413693231168536710),(1355,8486150848334338334799),(1356,85768417288283),(1357,1008891537675518010),(1361,9150566928848098377817),(1365,927843787483856943),(1366,1121528813467541680),(1371,119857237205085),(1374,13825605679),(1375,56826413423925238221193367),(1377,121510666248348),(1378,123159933321309),(1385,1085491220020134100),(1386,12765628834750780792858),(1392,123708951314577),(1395,1117015863091470423),(1396,128648968003659),(1404,986406528176414855),(1415,113259362132049),(1417,9187491979034602627275),(1420,13208337187767973437478),(1422,14698070150),(1424,126457662332999),(1428,10537320595),(1430,70730646931632093517660294),(1434,120410953146502),(1435,1121530463808970936),(1440,1058472370632253579),(1441,120408805294214),(1443,846818694760842776950768074774),(1457,7859263338288086687922),(1461,103367622207080622914215958),(1473,136901614297260),(1474,8486430115490425069607),(1478,8633913996085943459883),(1479,7896026203352466604166),(1485,10336018567),(1492,1085496717913841871),(1496,123709756661965),(1497,1013430876934668495),(1504,111829881547431942942285874),(1508,1116992773615460380),(1509,11812519982),(1518,819738704729284624),(1519,1121528812259319953),(1524,1116992772810154000),(1528,819734300642910255),(1533,75264524660127114047447193),(1536,98967926169768),(1541,117657945514073),(1550,7896044216647773003834),(1551,1040432681274458250),(1553,1117005966950203439),(1556,8486484144393913065499),(1557,842273747645841542),(1560,9150593952648576835612),(1561,9150666047630171045977),(1566,10201538617),(1567,123159933231197),(1568,114363102224523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523274 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a41318179021d 0x104402c846f086a 0x2d0a03cc02d0066 0x39e29e80df807a) (w 0xb403c80330032 0x44e27f84a080f3 0xfe44a6854d0b21 0x9a4054842d048a)) (q (w 0x17f4249810f0556 0x2d42f9800900b2 0x1eda02cc019037a 0xbc087856308e6) (w 0x70400e80a30476 0xc6407c81a303ae 0x194c08980410076 0x1642db8b2d000e))) (q (q (w 0x37c26484a50b4a 0xb403c80330032 0x300413181f6805f 0xcfc2208bcb0302) (w 0x1a4168403b8272 0x2f2c03281771882 0x6409c84410076 0x166016802f0066)) (q (w 0x43c04881a301e9 0x1a443680bd14e6 0x1941c08c410072 0xc8c28981c11796) (w 0xcc09c84c9068a 0xb6016802f00b2 0x1cfc361878505e1 0x1c1c1bf879c805f)))) (q (q (q (w 0x3fc02686190de2 0xb40818105005e 0x16dc3ed84788073 0xe42378a5b0576) (w 0xb407f80e301be 0x243a01cc4c90066 0x21a02cc0af076a 0x19341ee82350472)) (q (w 0x2ecc17c84e911ce 0x1154227844d092e 0x1642db8bb11626 0x14f401e80650012) (w 0xb419f803900ce 0x974081801680b3 0x1e74268814d04ae 0x19e452d87430356))) (q (q (w 0x16428185990cd6 0xcc016802301fe 0x1c0c08540178072 0x1660de80b50012) (w 0x2cb402087db0f71 0x37c52d80590b6e 0xcc033801701fe 0x30400bc039005a)) (q (w 0x154425740398066 0x79c09a842b00b3 0xe040bb8ae105a2 0xe40e080651796) (w 0x5c01680330272 0x269c01a82bc802f 0xf5c15e402d8662 0x11141c1858d0b26))))) (q (q (q (q (w 0xb42db850709fa 0x254400c80ed04c6 0xe603d877e806b 0xcc208809d0066) (w 0xc5c45c80f280d3 0xe1c071892106b6 0x104407c859d00d2 0x39a034c033002e)) (q (w 0x1a6019806900ce 0xcfc06f80350a79 0xcc00b80690032 0x4640ec8112806b) (w 0x1e600b806988f6 0x21e59683b70011 0x462048c3b10569 0x244447805f065e))) (q (q (w 0x132424280290402 0x7fc249810e80bf 0x24605a85f30cce 0x183400e85670579) (w 0x194c2db80f90632 0x37c04380790122 0x132403384a503f2 0xa403c4067802e)) (q (w 0x17c26484850012 0x5c01a80670032 0x17e06680358066 0x1945e5852f07c9) (w 0x12a42238a63132e 0xd409c801700be 0x193c307405f8066 0x70c15f8a2f0562)))) (q (q (q (w 0x19408380930146 0x7040138bcb0136 0x132424282d70eca 0x17c20582490272) (w 0x9e0198017006a 0x102c013812d02b1 0xcc01a813900be 0x1a240a74017802e)) (q (w 0x1ca418e834b0866 0x5c011872d0e5e 0x3f44b4402789de 0x1dd201ac0b101f2) (w 0x10cc34487790332 0x9c00b84ef042e 0x17c10b877c80bf 0x2041fd405f804e))) (q (q (w 0x19e05a85f3055a 0x40c39181690695 0x5c21986890f2e 0x1f84064889280f3) (w 0xc0c03c87710012 0x19c3b28b410b6e 0x17c02586510b3a 0x78c00b84ef004e)) (q (w 0x9e02f859d004e 0x17e05582010559 0x84a013c0270991 0x16c20780310c86) (w 0x1c9c1b883890c4e 0x444081850d0b92 0x84434484df0b7a 0x49408e8295052e)))))) (q (q (q (q (q (w 0xd2c32a84330986 0x1ca4395831d0396 0x1c7c3968b8d0e5e 0x9c00b834d0046) (w 0x1e2c0cc87808063 0x206a02dc4330d12 0xbc455816109e2 0xbe07f8103020a)) (q (w 0xaa203ccc3d0695 0x6ca043c1cb09e2 0x172a048c34b01b2 0x26e15680c903d2) (w 0x3e204ec0b50be6 0x16c3c7409b8136 0x1d04017873880b7 0x1dd451784e4805f))) (q (q (w 0x9740a340a98ef2 0x27405480790dd6 0x85c017809b0146 0xc400b802700b6) (w 0x1e54043877c80f3 0xc410b802f00f2 0x133c3c24079802e 0x1d04017834b0712)) (q (w 0x1e5a017c4330e7e 0x5b42e581e90122 0x16c02685f1005e 0x2c407c80c90162) (w 0xc4013801700f2 0x1b0410886b2804f 0xbe01180fd01f6 0x32c31d81970835)))) (q (q (q (w 0xa64238868708be 0x183c025865b0ba2 0x40436d40318866 0xa641bf877b00b7) (w 0x1cbc38f802f0de6 0x5c219860f0046 0x1e60188704805f 0x2b4a01cc039005d)) (q (w 0xb944c082b91586 0x13241ad80ff00ce 0x5c2ce8039070e 0x9a01cc02f004e) (w 0x7e43bf408783f2 0xe403d80270123 0x2ea44b44039805e 0x13c428e40a981fe))) (q (q (w 0x64c36a86ef0392 0x196c1af838b0f36 0x109c37840af8096 0x3ec060c79d0dae) (w 0x5c4e180cf01fa 0x2bc3bf40cd8072 0x1b443b28017019a 0x2c407c80a90e86)) (q (w 0x2a60138039005e 0x1d943cd835f11ad 0x1d0404387390796 0x2a401c80270ffa) (w 0x1ff432b4087805e 0x2a43b280af06b2 0x9c3688087002e 0x2a40488039005e))))) (q (q (q (q (w 0xcd42a24027804e 0x14fc2ba84df0292 0x9e43328685093a 0x17c4349800f0b7a) (w 0xa5414b825b0d12 0xd2c219804d0a06 0xc12007c1cb0e46 0x1c8c1a585f1052a)) (q (w 0x9a01cc1cb009a 0x18f400a408783f6 0xdcc1b6860f0bea 0x72412e81090562) (w 0x3f407d86d70de2 0x41d1845b158a 0x12ac00b834d0ee6 0x21c3b2859d09de))) (q (q (w 0x1dfc01980270726 0x2d0a000c4c90f3a 0xf401980270b4e 0x54000853c802b) (w 0xe200ac4850003 0x24c2a9408782da 0x612048c10b06b6 0x168c07e80a98492)) (q (w 0x21243b280910012 0x1914562835f13be 0xe4c025826b0c26 0x40198027002e) (w 0x63bf879d002a 0x8c3a1800f0f2d 0x9c27784ab002e 0x1dcc4f78990802b)))) (q (q (q (w 0x1d344b3863d09fa 0x40c378825d081a 0x16741c389250eca 0x13240138001002a) (w 0xd2c0818784802b 0x21c3c840af8e7e 0x5c01180af0f2e 0x401380150956)) (q (w 0x1d340e48072802b 0x3fc52d843309a2 0x7ec3b28015070e 0x40138017005e) (w 0x8dc1fc40018f3a 0x158c2c782c10756 0xbaa00ac9cf134e 0x9e1c387c3103a))) (q (q (w 0x144422d84c500b9 0xddc0ae83c90292 0xa5c52d80fd0dae 0x1dcc3c487150782) (w 0x12c32d87970112 0x5c21986890c1e 0x167427787430efe 0x302c09289da805f)) (q (w 0x6cc01c836b0ee6 0x1dbc02685f10c8a 0xf43cb804b0cb6 0x2ac05180090056) (w 0x27404d87650126 0x8c3bf879102da 0xbc0198019002e 0x228a015c0010e86))))))) (q (q (q (q (q (q (w 0xba2017c34b0492 0x1c8c52d80fd01f6 0xac0c3805d8eca 0x1e5c00b877f0002) (w 0x5c0b980668057 0x19e00084c90032 0x2ac15680811125 0x19c5a080190012)) (q (w 0x5c000802b0066 0x1dcc60582e680e7 0x1cc5fd84ab069a 0x132403387650b3a) (w 0x1dfc000802b0066 0xf400c800880e7 0xcc03980010a7a 0x1cc019853d1192))) (q (q (w 0x541be810a810f 0x6405a81bd0012 0xd7c07d876e802b 0x2401889770e0e) (w 0x543b287430ee6 0x6404384850c1a 0x12c32d802b0066 0x5c02f80730002)) (q (w 0x21c00080330032 0x2cdc30c828a80bf 0x9436b85630cbe 0x5c041838b111e) (w 0x1d9426b808700e6 0x4015805f02e6 0x41410a40258efe 0x10cc30780ff14b6)))) (q (q (q (w 0x2fc2015c025002e 0x1bcc14c84d1020a 0x3fc00b80230e3e 0x20744ba4017804a) (w 0xe1c033804f11a6 0xac00080170032 0x4013853d004a 0x25d2013c0250056)) (q (w 0x64264860d002a 0xac1c38027002e 0x20a00ac001004a 0xac1c384d70e1a) (w 0x60008025002a 0xe2420c805b0d81 0x1cb4397843303b6 0xd0200ac0010046))) (q (q (w 0xb7a00bc217016a 0x1d2c0fe843d0202 0x1d4c0c5814b080e 0x5400b87650002) (w 0x5740cd84d0804b 0x101408086d503aa 0x2143cd8a2f0806 0x1a241bd802506ca)) (q (w 0x1d9400084330cb2 0x962778015002e 0x1409b80b10c21 0x12a416a8216804f) (w 0x943cb402b8002 0x5600a80170056 0x161c52d81d506a5 0x10042c982490356))))) (q (q (q (q (w 0x5419f833b0c26 0x5401d8033016a 0x43e88033012e 0x3408086d6802f) (w 0x1d54006c7890de2 0x9621986590326 0x302a015c0010fa1 0xac3098025068a)) (q (w 0x5400b87650002 0x20dc38440178066 0x25c0008a49166a 0x13e019803b816a) (w 0x111c192858907f1 0x2d402781390896 0x5c25480150066 0x13e0008754802b))) (q (q (w 0x9602783650049 0x12a400a876505aa 0x560198001002e 0x184409c8b350e11) (w 0x5e0008097016a 0x16e0e182490619 0x563bf80150f2d 0x1ec41aa808f029d)) (q (w 0x1c8c24183fd0802 0x10cc34485030cd6 0xd2c12482450236 0x4c60f405f816a) (w 0x2674103811500be 0x1c8c124818f0be6 0x5401980010696 0x83406b8a5a8027)))) (q (q (q (w 0x17e08a80b50906 0x9640b780d30d21 0x64402f84ab183e 0x46c04081b3040e) (w 0x92412282410be6 0x17c40e5834b0e46 0x400a8433009a 0x4c2b88033016a)) (q (w 0x438b87328027 0xe741a3873280bf 0x192432d83f9125a 0x182430786170802) (w 0x45628a5b0e2a 0xf443de40678396 0x1d9400080150296 0xa5c30140738026))) (q (q (w 0x54410787350812 0x1c8c04281630292 0x8c03983650696 0x540e580130eca) (w 0xe40b6800e80e7 0x401187330ea6 0x72c0b181b4801f 0x12ac007803986ca)) (q (w 0x97a007c01500e6 0x6d419684c70c0a 0xd9404281490326 0xd2c391820f0782) (w 0x196c02781cb0866 0x1d9400785710096 0x3e00a80230026 0x1e5a009c2170065)))))) (q (q (q (q (q (w 0x552007c77f001e 0xcc05a84770056 0x2dc0044015801e 0xac1718ac503fe) (w 0xcc02980b5002a 0xcc05a8341001e 0x1ec404282de802b 0x2b9c5e581c30b0e)) (q (w 0x4c09c83410146 0xcc00a87650002 0x401287648027 0x2e0c02c4025802a) (w 0x2a24032844102ee 0x4e426483410162 0x540198013004a 0x13a009c00f0002))) (q (q (w 0x19c07e86d700aa 0x3c01980b5090a 0x1e5c009805d0026 0x1c4c00b400f8efe) (w 0x70c1e640138002 0x296c11e84d0802b 0x3e007810501fe 0x5c05a8837121d)) (q (w 0x1af414c8338804b 0x3c3cb402b8d92 0x14e5028008801f 0x184202cc0011555) (w 0x122410687090042 0x267a02ec001016a 0x1342032c0010046 0x2c6439d40678406)))) (q (q (q (w 0x186a039c0010e66 0x21ec56983d509c2 0x109400780010752 0x20e3fc864c8103) (w 0xcfc25482c70231 0xcc223812d0272 0xb72043c00f09ae 0x1cbc10886db0832)) (q (w 0x22600780230e4e 0x1ae007806b0775 0x1aa047c49110c9 0x224007827f03be) (w 0x1ae007810103be 0x10cc32c847d0efd 0x25c03d40898002 0xcc044877f0eca))) (q (q (w 0x1964354877e8113 0x1ac04440978002 0x1c041bf86e880d7 0x1d0c06487ad0e7a) (w 0x2c407e80f914b6 0x1e74219860f0022 0x108c38040898202 0x108c37b409b8d9e)) (q (w 0x25bc13e409d8d8a 0x15435e82990d0e 0x183c04d816d013a 0x402685c50866) (w 0x2de0008c22815f 0x2c43a1886f015d 0x1dfc04480b70022 0x22603580330b3a))))) (q (q (q (q (w 0x1d943ce8c3f0d5d 0xcc025865b00ba 0x1b7c21386c4819b 0x3661a88a96819f) (w 0x129c06c80fb019d 0x33405b84070f36 0x22402e87650efe 0x1ae000806b0066)) (q (w 0xb34044c0c504e9 0x2d400b844b034a 0x167425487e305aa 0x3c03580010066) (w 0x117c06584f2818b 0x1b6c37984190532 0x1c7c393872f0e4a 0x40407e82870272))) (q (q (w 0xb82065c00f0046 0x14e41cb890d05e6 0x136c13287e309f6 0x46425c846b07e2) (w 0x2405581a50d6e 0x416383e703ee 0x33609c85a7001e 0xe141fc81a50111)) (q (w 0x12fc16a80b50896 0x4e406684a90fc6 0x406280cb0066 0x1bc2044c00f00d6) (w 0x1e740d5825d0202 0x2c72062c0fd14b6 0x19400083e30146 0x22406280650b4e)))) (q (q (q (w 0xf7a032c77f00d6 0x1a4433740c58202 0x17e000805f08c6 0x32e55180311861) (w 0x12f437180310db1 0x404065861306be 0x3f40628433001e 0x1e43b840cd80ca)) (q (w 0x19407e80c5019a 0x12f435d40798efe 0x28bc3cd835f06ce 0x2dc2f980cf0eca) (w 0xbec00480d301f6 0x169c044800f0002 0x10cc03c806b0066 0x28c02a802a80d7))) (q (q (w 0x274219860f0196 0xae00084a700b2 0xcc032808900d6 0x22403c845100f2) (w 0x1ae08280658002 0x1c7c07f82110749 0x30f40d540798046 0x19408180ff14b6)) (q (w 0x16741ab878e8113 0x4c3c38765058a 0x43a984f100ce 0x1e407f87050532) (w 0x2243a080650206 0x2243a986d500aa 0x192033c06b0002 0x59428b406581fe)))))))) (q (q (q (q (q (q (q (w 0x19438284cb09e2 0x1dc400087530e82 0x1ac04486d500ce 0x1b2426586bc80cb) (w 0x3436f406780aa 0x64a035c0010dca 0x10cc32c8001161e 0x4c3b2806b0efe)) (q (w 0x3fc01980fb010e 0x1f1a009c0fd00ca 0x2d400b81ff01a2 0x2ca400440178066) (w 0x1ae01980270cfa 0x1b7c371815b0dcd 0x12c322831280f3 0x10240ad87668113))) (q (q (w 0x1e404483eb021a 0x191403581ff0126 0x4c00b87650096 0x3fc043800101f6) (w 0x2824390401380ca 0x5e00980230002 0xbec05a81ff0011 0xccc1d0846480d7)) (q (w 0x184c35a83e906e6 0x19141f586c50602 0x2763b280010096 0x27402a83f30cd9) (w 0x2de3b280e901fa 0x1dd428080fd075d 0xfec04980b70e92 0x1ac3b2800105f6)))) (q (q (q (w 0xe5c21c857e816f 0x12a427c895d05f2 0x2dc26b80fd0442 0x3c07f80fb00d6) (w 0x4c000801700ca 0x1174526816680d7 0x9540e48373012a 0x1d1c1808613038e)) (q (w 0xfac36f86c5013a 0x1342f8860f0e66 0x25600087650866 0x1b341f985ab0d91) (w 0x2543a4409d80aa 0x35c02e8765013a 0x46c07c80fb0192 0x169c05880fd0546))) (q (q (w 0x4c00b806b0016 0x2e00080e901fe 0x134c02780bb0019 0x360328033068a) (w 0x1bf414c839501f1 0x20b40f4800d0e72 0x2c01980a30206 0x9c40b400d80ca)) (q (w 0x6c29a40138066 0x4a41af827f03be 0x121c00780010ea2 0xcc01d804f0eca) (w 0x1874259400d801a 0x2f2c3dc811b0302 0x179c26887c10386 0x1d940048299058a))))) (q (q (q (q (w 0x1ce43a486fd0eea 0x9c000803b0a12 0x36006800b0066 0x5e03280250065) (w 0x21ea009c01301f1 0x10429a845716c6 0x1ee411d88df0036 0x13440e18bcb155a)) (q (w 0x3dc248811904c6 0xa8452d80130cfa 0xcc19f800f0002 0x4e00680650016) (w 0x1cc3178b191851 0x90408d84c103d2 0x70c1248bcb0106 0xcc52d84d10356))) (q (q (w 0x1f043b2800f0016 0x3400b80650bce 0x1c02006c013009e 0x16c0d54017814e) (w 0x340558a5b09a2 0x4c29e800b0066 0x1d1a006c065010e 0x1ccc3a486f70062)) (q (w 0x86c23340138002 0x3c14d858f08b2 0x100418082ee8037 0x6ac12480130036) (w 0x2b1452d805d0eca 0x2be430840258b3a 0xcc05a848907f6 0x1bfa013c001001a)))) (q (q (q (w 0x10cc3078687002e 0x1e2200bc5e70cf6 0x92412280930a02 0x1e4459086228063) (w 0xb1403e403b8f12 0x46c01d404f8dfe 0x6c20087550062 0x1d9452d81ab0492)) (q (w 0xcc0128001004e 0x9e032800b001a 0x91420080930111 0x60a018c0010036) (w 0x9a400b81a1183a 0x15c400785210492 0x18ba00bc4330c1e 0xa6412081e9017e))) (q (q (w 0x684044804f0126 0x6c01884010236 0x5c000804d0b8a 0x9c02e87650026) (w 0x194006800b004a 0x20448740138066 0x5e0198065016a 0xb1405784010691)) (q (w 0x1b3436286c30036 0x13440d581c90492 0x167400b876514b6 0x4c019800b020a) (w 0x34032804b0c8a 0x17c39940178002 0x145429a40258002 0x1cc01a80ae804f)))))) (q (q (q (q (q (w 0x15642c684c10622 0x9040f4802705a6 0x46c044887b0126 0xc4200842f11a6) (w 0x6ac0e182490036 0x1743b28a5b09a2 0x3c2f387c1002e 0x194000800d0016)) (q (w 0x7c2006c0130066 0x42ce84a9166a 0x3c00680650b4e 0x296c3ed81888027) (w 0x3c26b80b514d6 0x194005800d0066 0x134427c82ca802f 0x452d853d03e2))) (q (q (w 0xcc0098017001e 0x2e032800b001a 0x3ec04b400d890a 0x1ea009c0fd0866) (w 0x146c0084017806a 0x10041fc839d007e 0x19440008017094e 0x63a008c0b50096)) (q (w 0x60c16c829900ee 0x4c00887390dfa 0xcc219860f001a 0x3400b847c8023) (w 0x401984330cb2 0x1b92008c0110eca 0xdfc124862f13aa 0x1bf40c182d90532)))) (q (q (q (w 0x443be87390026 0x3401984330c1e 0x23a00bc0ff0023 0x2f2c2d18063025e) (w 0x13440d581c30492 0x5c00784c914b6 0x19a00dc00b0066 0x9402c809b02da)) (q (w 0x5c00d8025820a 0x2c00884c9001a 0x4400583608023 0x5e0098033001e) (w 0xc0406281010195 0x4c562877f0056 0x4e00b800d0066 0x2c1b0801781fe))) (q (q (w 0x94019800f0022 0x4c24284c9002e 0xf3c3c440118016 0x14c09b85128027) (w 0x2c01984c90012 0x5c19180ee802f 0x2c00080b503fe 0x3f400940178066)) (q (w 0x5c00087550efe 0x4e42108b82802f 0x2c00780170816 0x1d5200bc0330022) (w 0x5e00080170a5a 0x4025865106f1 0x3400b8ac50992 0x18a000c00b0e86))))) (q (q (q (q (w 0xa403480990b46 0xcc24280010992 0x3600780110016 0x7142e2816d00e9) (w 0x1344026809b029a 0x724038400f8356 0x3fc52d800d09a2 0x41400740118002)) (q (w 0x3426480230022 0x407f8a5b0016 0x2005c2770003 0x7d4000400d8b3e) (w 0x460728000801f 0x200bc0e10001 0x354000401b8512 0x9606e80008047))) (q (q (w 0x2013c2910001 0x125400040298b42 0xc60ba80008057 0x2019c17d0001) (w 0xa74000403582f6 0xfe41d80008077 0x2a6a027c5830001 0x1054000400b8016)) (q (w 0x16604f800080a7 0x202dcabf0001 0x10a4000405d840a 0x18e21f800080bf) (w 0x2032c83d0001 0x88c00040678bda 0x1c6347800080d7 0x201bc0370001)))) (q (q (q (w 0x31c0004073896a 0x1de0ca800080eb 0x203ec08d0001 0x13b400040818266) (w 0x21e28580008107 0x2037c06f0001 0x30ac000408982be 0x23e10e8000811b)) (q (w 0x1d52000c23f0001 0x1b4403e4085810a 0x99c0978070812b 0x2660f98070812f) (w 0x4e3bf80130ea9 0x1ca439280610e41 0x27604a807a8137 0x20e018808f0105))) (q (q (w 0x3e2047c45f0a8d 0x2cb4010801f00a6 0xa400680751442 0x3ec1f04021810e) (w 0x1cc43c8859b158a 0x1d943aa87730746 0x21c00685030c82 0x2f041d1822a80a7)) (q (w 0x1d9c3bb8749058a 0x1a4c02987270eea 0x1d9401085030c82 0xac0438029001a) (w 0x27e22f8ad480a7 0x822053ca2f0601 0x3e404980a3145e 0x2743b387590016))))))) (q (q (q (q (q (q (w 0x2e04380950056 0x1be203dca3300f5 0x1d743ab8745013e 0x1d1c04786f6812b) (w 0x43c0ee8076811f 0x20414381c11796 0xa7c047836500d6 0x17c0258651012a)) (q (w 0x240588137009e 0x3240118017004a 0x13e005808700f6 0x16ac25685730b85) (w 0xac24d87c10746 0xb143b387770bce 0x1d2400687590eea 0xa4005804f0efa))) (q (q (w 0x2cb2005c053010e 0x3e40068a21003e 0xbfa027c08700ea 0x28403c805f8812) (w 0x19404640758126 0xcc3e34077806e 0x9c14984d08067 0x19403180370386)) (q (w 0x14c01987c700c7 0x16a42c3407b8016 0x9421a80830492 0x14c03d8081802e) (w 0x26c395400b8016 0x1ee12782b080a7 0x192027c029009d 0x1cc2041c0870e22)))) (q (q (q (w 0x10ec03c81c300f6 0x1d9407c80090126 0x13430c804b0c8a 0x20c043804f0052) (w 0x1ee00581030056 0x1e243aa80610ee5 0x19ec26681650f22 0xac03d80050bce)) (q (w 0x13e006804f0052 0x1dcc03dcae90fc1 0x1d9402586510eaa 0x13c00880210192) (w 0x860158087001a 0x6a2027c1370011 0x20e14984d10386 0x13aa047c0330041))) (q (q (w 0xa4c0d582af04ba 0x414081806b004e 0x8402686190016 0x702035c08f0f3a) (w 0x1ac04680650476 0x1960108a33011e 0x94027801b048d 0x84032801b802e)) (q (w 0x2c400a804480d7 0x94027806b007e 0x560108065002e 0x11ac0068083004d) (w 0x1160108015011e 0x11400780690119 0x3e00a80211466 0xfa00dc0210036))))) (q (q (q (q (w 0x13c00d80730586 0x540078017004a 0x2f408c400f8042 0x41401387b9033e) (w 0x3c00580970066 0x1dc01040158042 0xc9c152401b801e 0x3fc013843504c6)) (q (w 0x28cc019801b002a 0x18c005800f0042 0x204010800f0066 0x16a005c021001e) (w 0x22007c0f9033e 0x5c00580310a0a 0x45c018800f004a 0xac005808700de))) (q (q (w 0x1bc0188440801f 0xac005800f010e 0x74c0e58a4c8017 0x17c4219860f0e46) (w 0x8944f5400f809a 0x2dac37840158ee6 0x25fa00dc7730f3a 0x4543c940218716)) (q (w 0xc603883110282 0x1d5412783650dd5 0x82c3bf873105c6 0x18640808029158a) (w 0xce07e800b009a 0x11654483bd027d 0x110c52a81b50ea9 0x15c405281fd1156)))) (q (q (q (w 0xcc00584ab01f2 0x13c2548044809f 0x1baa02dc00b001a 0x93c050877f0f56) (w 0x161c07c84c104c2 0x1a2402d83bd07da 0x34254804f0866 0xce00580331156)) (q (w 0x100451180850651 0x182c0db82f5124e 0x196c07e820b0492 0x13e02686190096) (w 0x1d9432283e10e61 0x18e345877680b7 0x1e2402d87490e4e 0xa402787650202))) (q (q (w 0x2c019800d0096 0x4542c2858e809f 0x1c02dc05d0e16 0xa4c1248027147a) (w 0x1fc25b816102ca 0x2c02788ab0066 0x92402d802680cb 0x12dc0b081650526)) (q (w 0x22ac032800500fe 0x160058033009e 0x196c3aa892d0efd 0x8c562804b0f2e) (w 0x1600280338022 0x1d543bf80510ec9 0x2af407c81010126 0xcc00580050be6)))))) (q (q (q (q (q (w 0x1d9c1e486c8800b 0xafc3cb81310746 0x3ec1ff865b158a 0x24c38884a90096) (w 0x3e4006803d0722 0x2c0c387650012 0x302c1ec404f800a 0x41ff82bf0efe)) (q (w 0x1d9408080f90126 0x164174876480a3 0x61c028877f00b7 0x13e002800b009e) (w 0xb6c4588001097d 0x82a000c005009e 0xf1432a404f8732 0x196027873080a3))) (q (q (w 0x1c2c53240698202 0x1cc202ec02700ba 0x92402e816500a2 0x22ac25b81610526) (w 0x186401485f900d2 0x4002800b009a 0x1761c8800880a3 0x126c06d88e5051d)) (q (w 0x3ec3c48791158a 0x3401e87110186 0x584124800901f2 0x144025865b00ba) (w 0x14600080050016 0x1ddc31182c9001d 0x1a402d87fb0e4e 0xd2c107800d0f12)))) (q (q (q (w 0x1d9402686190e46 0x1b4000800b0c16 0x2882000c0510f2e 0x7c007c00d0052) (w 0x146001801f81f2 0x1bb2000c0050002 0x151c3b9405d8166 0x174034c765158a)) (q (w 0x4401180c9000a 0x9a000c001007e 0x46c11d81b302ca 0xa4c124807101f2) (w 0x17c400587230696 0xfc0008797009a 0x600280010032 0xc841a580391055))) (q (q (w 0x1ea2002c0570956 0x714140805d8202 0x1e5423f85871156 0x12ac00287790f32) (w 0x12c32d80570642 0x2c00084330d3e 0x104c1a581ae800b 0x24c05284a90422)) (q (w 0x2c02bc0f9001a 0x19ca035c0050002 0x20ac5f4871b0bde 0x161c0458bc90f32) (w 0xe4438888ab01f6 0x12c32d876501f2 0x20ac080805a80db 0x1e5c0e5834b0fca))))) (q (q (q (q (w 0x1ac014806d0012 0x1402880010016 0x122c0b185ee800b 0x196c1a5882b1792) (w 0x1f7c245405b8096 0x12c32d805b0ef2 0x4041bb8be880b7 0x72c1a587e51056)) (q (w 0x58402e830080d7 0x1ac3bc87990fbe 0x14008802300b6 0x1d12002c0010016) (w 0xe43a98747045e 0x3c201cc2170956 0x1d243be825d00aa 0x2c2f9834b0072))) (q (q (w 0xe601480050002 0x1d7c619846d0f35 0x1db402586450be6 0xe43a787790f2a) (w 0xe600280010052 0xbe005802f0011 0x1fcc3ab80fd1531 0xd7c255835b0122)) (q (w 0x184c18085c7042e 0x24c0518a2f168e 0x196c2f9802f01f2 0xa4000804b0c8a) (w 0x8ba017c0050072 0x1db43af82170956 0xbc2f987790f2a 0x401c834d0052)))) (q (q (q (w 0x60028a33000a 0x4ec03e402f8066 0x94004802f0067 0x1400080170022) (w 0x1618d800a8003 0xbe3b483150dcd 0xe65c285db0dbd 0x202412780610dd1)) (q (w 0xe401781230462 0x19e4026860100a6 0x864013402f8b32 0x11c0db848f04de) (w 0x10041af89270372 0xe6198830105c6 0xe43aa852d156d 0xbe006802f02ca))) (q (q (w 0x1c9c37287fb0bb5 0x2940268601005e 0x12a400287090126 0xa4000800b001a) (w 0x12a41108012805f 0xbc004800d0722 0x17c37840138002 0x1c9c0318774805f)) (q (w 0x12a4002802f0e92 0x182c3b28029001a 0x4005801300b2 0x2b143e283008027) (w 0x12c32d86a901fa 0xbe00980290766 0x143c0d881cd01f1 0xbc3be882b0e4e))))))))) (q (q (q (q (q (q (w 0x4c02686010016 0xbe0a28a888027 0x1e44398868b0f11 0x4c3b2802f0eaa) (w 0x4005800d0952 0x191403a80f88027 0x28bc07540398096 0x40423e40478eca)) (q (w 0xe2029c765008e 0xa42548001000a 0x4c0068a050eca 0xe412180528073) (w 0xe60098029140a 0x1dd40f88b9b008d 0xa450287650d16 0x1c9c00684a90eee))) (q (q (w 0x2c00980390e92 0xe62f980138002 0x3f40808ac5014d 0xd40f58026808f) (w 0x3e401b867d0232 0xc4124826304ce 0x34254800b03e2 0x14e01c80010026)) (q (w 0x28bc5a380470d51 0x196c32280930146 0xe402980f90096 0x4c51980130052) (w 0xb410f833c8027 0x2f7c17b80210232 0x12423a82bd0cba 0xfd40568009007a)))) (q (q (q (w 0x8b407c82cf0b66 0x104c07e81010716 0xb2010c00b0952 0xd4620811906fa) (w 0x164c38584e3004e 0x134412482930b1e 0x2402181c90d66 0x12a420982bf0b66)) (q (w 0xfda004c0ad0016 0x4010800902fe 0xb6009801d001a 0xb401ac2110309) (w 0x40058021014a 0x8607c8013001a 0xd6c1af848b0efd 0x206407d82e5158a))) (q (q (w 0xb605c804b0cb6 0x3e40c82e5001d 0x12a4002802d000e 0x3401480010042) (w 0x24c01480150026 0x843b2804b0c8a 0x16009805101f2 0x135c11c83090f25)) (q (w 0x1d9200ac88d1352 0x2d1c309835f0122 0x86517804b0c8a 0x9c08c803b021d) (w 0x10413182670716 0x20642db803112ee 0x19f40108037002a 0x2c04980b50146))))) (q (q (q (q (w 0x3401484a90002 0x28cc07c80050026 0x2b141464001800a 0x324006804b0ca2) (w 0x1600080110046 0x143f6803f0001 0x8c0648068800b 0x600280010022)) (q (w 0x18640274005820a 0x2c009c04d0e62 0xe3405482b2802b 0x223440e83d5124e) (w 0x42128015028a 0x14005800d0952 0x2e3c0058005006a 0x1e42298184802b))) (q (q (w 0x863b2804b0c8a 0xbc02282110415 0x1407c80930042 0xa4305804d0c32) (w 0x2c00684a9002a 0x1b1c21386e0802b 0xdc01340238ec6 0x46c32a816501f2)) (q (w 0x161c149824900e2 0xc2013c8ab096e 0x9c0f8802d8152 0x414060800b0952) (w 0x400680150be6 0x2400940158016 0x4082842507ee 0x5400e800d0016)))) (q (q (q (w 0x240fc80568013 0x12a400581ad01f2 0x260008015001a 0xc6c007401d971e) (w 0x54254800b00ca 0x13430c801d000e 0x2c01a8009001a 0x792003c001020a)) (q (w 0xb41f787d50fc6 0x2c08284a9004e 0x6c01140098002 0x3e4049804b0c8a) (w 0x1c2f980090052 0x340008015020a 0x2650280078016 0x4c11088910041))) (q (q (w 0x34014801f0952 0x1c08280030016 0x612001c0090002 0x2c0018211020a) (w 0xe0038a330002 0xe00181030001 0x1bc2003c0990481 0x6145ee8731066e)) (q (w 0x14005804d0c32 0x5c60f80068013 0x2c40548003004a 0x1e0058003007e) (w 0x2232007c03f0005 0x50c3ad4015827a 0x50c3b440178eba 0xbf400b807b0ed6)))))) (q (q (q (w 0x1e4c08d81e90982 0x92403880670482 0x140c0c286510d26 0x32404480b10096) (w 0x1c00780150022 0x12a400180050012 0x302003c00b001a 0x40c0058007000a)) (q (w 0xcc00740058002 0x4c00c803e800f 0x2600180050016 0x1d94025865102ad) (w 0xfc49087ed0606 0x2400180110192 0x4a004c0050002 0xc008800b000e))) (q (w 0x277c0fc4007800a 0x1c006803f070e 0x2400280030002 0x1580010206) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h7 h31 h32 h55 h59 h61 h62 h79 h80 h95 h96 h111 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2523274 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1277,Z2223,Z3579⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3813⟩,⟨(R u80 (R u79 Z808 79) 80),Z1850,Z2736,Z3956⟩,⟨Z1065,Z2042,(R Z3096 u59 59),Z4153⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),Z2253,Z3635⟩,⟨(R u79 Z543 79),(R (R Z1549 u96 96) u126 126),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3860⟩,⟨Z934,Z1894,Z2859,Z4038⟩,⟨(R u82 Z1109 82),Z2067,(R u127 (R u125 Z3166 125) 127),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3719⟩,⟨(R u80 Z597 80),Z1751,Z2647,Z3901⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),Z4063⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2117,Z3335,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z363 7),Z1423,Z2342,Z3765⟩,⟨(R u79 Z658 79),(R Z1794 u97 97),Z2690,Z3929⟩,⟨(R u82 Z1011 82),Z2013,(R (R Z2991 u50 50) u62 62),Z4121⟩,⟨Z1224,Z2170,Z3498,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1287 u81 81),Z2230,Z3595⟩,⟨Z471,Z1490,(R Z2458 u16 16),Z3826⟩,⟨(R u80 Z816 80),Z1866,(R Z2749 u119 119),Z4017⟩,⟨(R Z1074 u81 81),Z2046,Z3117,(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1343,Z2257,Z3642⟩,⟨Z548,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3868⟩,⟨(R Z938 u17 17),(R Z1903 u97 97),(R Z2884 u55 55),Z4044⟩,⟨(R u82 Z1120 82),Z2091,(R u63 Z3269 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z277,Z1394,Z2307,Z3733⟩,⟨Z618,Z1766,Z2655,Z3908⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),(R u125 Z2945 125),Z4105⟩,⟨(R u32 Z1190 32),(R u34 Z2132 34),Z3388,(R u32 Z1190 32)⟩⟩,⟨⟨(R u80 Z399 80),Z1430,Z2357,Z3786⟩,⟨Z671,(R u34 Z1802 34),(R Z2696 u114 114),Z3935⟩,⟨Z1032,Z2021,Z3007,Z4127⟩,⟨Z1235,(R Z2193 u59 59),Z3521,Z1235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u18 Z1302 18),Z2236,Z3615⟩,⟨(R Z509 u66 66),(R Z1494 u95 95),(R u80 Z2474 80),Z3835⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),(R (R Z2778 u50 50) u62 62),Z4025⟩,⟨(R u18 Z1081 18),Z2054,(R Z3121 u123 123),(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1366 u31 31) u59 59),Z2265,Z3668⟩,⟨(R u79 Z555 79),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨Z950,(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),(R (R Z4049 u62 62) u126 126)⟩,⟨(R u7 Z1135 7),Z2100,(R u63 (R u32 Z3273 32) 63),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z299 u66 66),(R u32 Z1401 32),Z2320,Z3739⟩,⟨(R u79 Z645 79),Z1778,(R Z2670 u50 50),Z3914⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),(R u125 Z2956 125),Z4111⟩,⟨(R u32 Z1199 32),(R u98 Z2151 98),Z3456,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1443 u96 96),Z2370,Z3792⟩,⟨(R u80 Z699 80),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),(R (R Z3939 u62 62) u126 126)⟩,⟨(R Z1044 u17 17),Z2028,Z3071,Z4131⟩,⟨Z1254,Z2200,Z3543,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1316 82),Z2242,Z3619⟩,⟨Z522,(R u32 Z1503 32),Z2488,Z3848⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1882,Z2795,Z4031⟩,⟨(R u18 Z1089 18),Z2060,(R u127 (R u125 Z3162 125) 127),Z4165⟩⟩,⟨⟨(R u65 Z226 65),Z1375,Z2271,Z3686⟩,⟨Z562,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨Z961,(R u34 Z1922 34),(R Z2911 u128 128),Z4056⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),Z3325,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z319 7),(R u32 Z1411 32),Z2329,Z3758⟩,⟨Z651,Z1790,Z2679,Z3918⟩,⟨(R u82 Z1007 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2965,Z4115⟩,⟨Z1212,(R u98 Z2158 98),Z3491,Z1212⟩⟩,⟨⟨(R u65 Z440 65),Z1452,(R Z2380 u126 126),Z3803⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u98 Z1836 98),(R u125 Z2731 125),Z3950⟩,⟨Z1053,Z2034,Z3091,Z4137⟩,⟨Z1265,(R (R Z2219 u111 111) u123 123),Z3574,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u81 81),Z2224,Z3582⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3816⟩,⟨(R u80 (R u79 Z810 79) 80),Z1852,(R u125 Z2743 125),Z3957⟩,⟨(R Z1070 u81 81),Z2043,Z3111,Z4154⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1332 82),Z2254,Z3637⟩,⟨(R u79 Z544 79),(R (R Z1550 u96 96) u126 126),Z2525,Z3861⟩,⟨Z935,(R Z1899 u97 97),Z2878,Z4039⟩,⟨(R u82 Z1113 82),Z2076,(R (R u125 Z3175 125) u126 126),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z244 u71 71),(R Z1391 u123 123),(R Z2299 u61 61),Z3721⟩,⟨(R u80 Z598 80),Z1754,Z2652,Z3902⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),(R (R Z4064 u62 62) u126 126)⟩,⟨Z1182,(R u34 Z2122 34),Z3337,Z1182⟩⟩,⟨⟨(R u80 Z393 80),Z1424,Z2344,Z3773⟩,⟨(R u79 Z659 79),(R Z1795 u97 97),Z2691,Z3930⟩,⟨(R u82 Z1012 82),Z2016,Z2994,Z4122⟩,⟨Z1227,Z2174,Z3500,Z1227⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1290 18),Z2232,Z3596⟩,⟨Z497,(R u125 Z1491 125),(R Z2459 u16 16),Z3829⟩,⟨(R u80 Z818 80),Z1867,Z2753,Z4022⟩,⟨(R Z1075 u81 81),Z2047,(R (R Z3118 u123 123) u128 128),Z4158⟩⟩,⟨⟨Z194,Z1355,Z2258,Z3644⟩,⟨(R u79 Z550 79),(R u32 (R Z1628 u31 31) 32),Z2594,Z3875⟩,⟨(R Z940 u17 17),Z1905,Z2898,Z4045⟩,⟨(R u82 Z1121 82),Z2093,(R u63 Z3270 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z281,(R u32 Z1395 32),(R u125 Z2308 125),Z3735⟩,⟨Z628,(R Z1768 u33 33),Z2656,Z3909⟩,⟨(R u18 Z974 18),Z1955,Z2946,Z4108⟩,⟨(R u32 Z1191 32),(R u34 Z2134 34),Z3439,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z402 u71 71),Z1436,Z2362,Z3787⟩,⟨Z681,(R u34 Z1810 34),(R Z2697 u114 114),Z3936⟩,⟨Z1037,Z2025,(R (R Z3012 u114 114) u126 126),Z4128⟩,⟨Z1239,(R Z2195 u59 59),Z3536,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1303 18),Z2239,Z3616⟩,⟨Z512,Z1500,(R u80 Z2476 80),Z3837⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),(R (R Z2779 u50 50) u62 62),Z4028⟩,⟨(R u18 Z1083 18),Z2056,(R (R Z3122 u123 123) u128 128),Z4162⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1367 u31 31) u59 59),Z2266,Z3670⟩,⟨(R u79 Z556 79),(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z951,(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z4053⟩,⟨(R (R Z1151 u31 31) u55 55),Z2102,(R u63 (R u32 Z3274 32) 63),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z307 7),Z1404,(R u125 Z2321 125),Z3741⟩,⟨(R u79 Z646 79),Z1779,(R Z2671 u50 50),Z3915⟩,⟨(R u82 Z997 82),Z1985,(R u125 Z2957 125),Z4112⟩,⟨(R u32 Z1200 32),(R u98 Z2152 98),Z3458,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1445 u96 96),(R Z2376 u126 126),Z3794⟩,⟨(R u80 Z701 80),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨(R Z1046 u17 17),Z2029,Z3085,(R (R Z4132 u62 62) u126 126)⟩,⟨(R Z1259 u17 17),Z2205,Z3553,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1323 82),Z2243,Z3620⟩,⟨Z528,(R u32 Z1512 32),Z2499,Z3849⟩,⟨Z917,Z1887,(R (R Z2801 u114 114) u126 126),Z4032⟩,⟨(R u18 Z1094 18),Z2063,(R u127 (R u125 Z3163 125) 127),(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z1381,Z2273,Z3691⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3895⟩,⟨Z962,(R u98 Z1932 98),Z2912,Z4059⟩,⟨(R (R Z1178 u71 71) u119 119),(R Z2114 u97 97),Z3327,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),(R u32 Z1412 32),Z2330,Z3762⟩,⟨Z653,Z1791,Z2680,Z3923⟩,⟨(R u82 Z1008 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2968,Z4118⟩,⟨Z1214,(R u98 Z2160 98),Z3493,Z1214⟩⟩,⟨⟨(R u65 Z443 65),Z1455,(R u63 Z2385 63),Z3806⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1837 98),Z2733,Z3951⟩,⟨Z1057,Z2039,(R Z3092 u59 59),Z4138⟩,⟨Z1267,(R Z2220 u123 123),Z3575,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1285 u81 81),Z2228,Z3587⟩,⟨(R u65 Z452 65),(R u125 Z1480 125),(R u63 Z2399 63),Z3817⟩,⟨(R u80 (R u79 Z812 79) 80),Z1854,(R u125 Z2744 125),Z3959⟩,⟨(R Z1071 u81 81),Z2044,Z3112,Z4155⟩⟩,⟨⟨Z172,Z1337,Z2255,Z3639⟩,⟨(R u79 Z545 79),(R (R Z1552 u96 96) u126 126),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3864⟩,⟨Z936,(R Z1900 u97 97),(R Z2881 u55 55),Z4040⟩,⟨(R u82 Z1114 82),Z2077,(R u63 Z3235 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z247,(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3722⟩,⟨(R u80 Z610 80),Z1763,Z2653,Z3906⟩,⟨(R Z969 u81 81),(R u98 Z1948 98),(R u125 Z2943 125),Z4103⟩,⟨(R u32 Z1184 32),(R u34 Z2125 34),Z3339,(R u32 Z1184 32)⟩⟩,⟨⟨Z395,Z1428,(R Z2354 u62 62),Z3774⟩,⟨(R u79 Z660 79),(R Z1796 u97 97),(R Z2694 u114 114),Z3931⟩,⟨Z1023,Z2019,Z2995,(R (R Z4123 u62 62) u126 126)⟩,⟨(R Z1229 u96 96),(R Z2191 u59 59),Z3506,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u18 Z1293 18),Z2233,Z3613⟩,⟨(R Z506 u66 66),(R u125 Z1492 125),(R Z2460 u16 16),Z3830⟩,⟨(R u80 Z821 80),Z1868,Z2756,Z4023⟩,⟨Z1076,Z2051,(R (R Z3119 u123 123) u128 128),Z4159⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1363 u31 31) u59 59),Z2259,Z3651⟩,⟨(R u79 Z551 79),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R Z941 u17 17),(R u34 Z1906 34),Z2901,Z4046⟩,⟨Z1126,Z2094,(R u63 (R u32 Z3271 32) 63),Z1126⟩⟩,⟨⟨Z289,(R u32 Z1399 32),(R u125 Z2310 125),Z3737⟩,⟨Z637,(R Z1769 u33 33),Z2664,Z3912⟩,⟨(R u18 Z981 18),Z1958,Z2948,Z4109⟩,⟨(R u32 Z1196 32),(R u98 Z2145 98),Z3451,(R u32 Z1196 32)⟩⟩,⟨⟨Z406,Z1440,Z2364,Z3789⟩,⟨(R Z694 u16 16),(R u34 Z1811 34),(R Z2699 u114 114),Z3937⟩,⟨Z1038,Z2026,(R (R Z3016 u114 114) u126 126),Z4129⟩,⟨Z1247,(R Z2196 u59 59),Z3539,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1306 18),Z2240,Z3617⟩,⟨Z516,(R u32 Z1501 32),(R u80 Z2479 80),Z3840⟩,⟨(R u82 Z907 82),Z1880,Z2782,Z4029⟩,⟨(R u18 Z1087 18),Z2057,(R Z3123 u128 128),Z4163⟩⟩,⟨⟨(R u1 Z212 1),Z1369,Z2268,Z3680⟩,⟨(R u79 Z557 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z3884⟩,⟨Z952,(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z4054⟩,⟨Z1156,Z2103,Z3317,Z1156⟩⟩,⟨⟨(R u7 Z310 7),(R u32 Z1406 32),(R u125 Z2322 125),Z3745⟩,⟨(R u79 Z647 79),Z1780,(R Z2673 u50 50),Z3916⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z2958,(R (R Z4113 u62 62) u126 126)⟩,⟨(R u32 Z1202 32),(R u98 Z2154 98),Z3488,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1446 u96 96),(R Z2378 u126 126),Z3799⟩,⟨Z722,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨Z1051,Z2030,Z3086,Z4135⟩,⟨Z1262,Z2211,Z3564,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1325 82),Z2250,Z3632⟩,⟨Z532,Z1534,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3854⟩,⟨Z924,Z1892,(R (R Z2804 u114 114) u126 126),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u82 Z1103 82),Z2064,(R u127 (R u125 Z3164 125) 127),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1388 u95 95),Z2275,Z3716⟩,⟨Z569,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨Z963,(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),Z4060⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2115 u97 97),Z3328,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z353,(R u32 Z1413 32),Z2331,Z3763⟩,⟨(R u79 Z656 79),Z1792,Z2681,Z3924⟩,⟨(R u82 Z1009 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2969,Z4119⟩,⟨Z1215,(R u98 Z2163 98),Z3495,Z1215⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),(R u63 Z2388 63),Z3809⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1839 98),(R u125 Z2734 125),Z3952⟩,⟨Z1063,Z2040,(R Z3093 u59 59),Z4139⟩,⟨Z1273,(R (R Z2221 u111 111) u123 123),Z3577,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1286 u81 81),Z2229,Z3589⟩,⟨Z455,(R u125 Z1482 125),Z2435,Z3823⟩,⟨(R u80 Z814 80),Z1855,(R u125 Z2746 125),(R (R Z3960 u62 62) u126 126)⟩,⟨(R Z1072 u81 81),Z2045,Z3113,Z4156⟩⟩,⟨⟨(R Z188 u66 66),Z1341,Z2256,Z3641⟩,⟨Z546,(R u32 Z1617 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3866⟩,⟨Z937,(R Z1901 u97 97),(R Z2883 u55 55),Z4041⟩,⟨(R u82 Z1115 82),Z2080,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z276,(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3724⟩,⟨Z615,Z1764,Z2654,Z3907⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),(R u125 Z2944 125),Z4104⟩,⟨(R u32 Z1187 32),(R u34 Z2128 34),Z3341,(R u32 Z1187 32)⟩⟩,⟨⟨Z398,Z1429,Z2356,Z3784⟩,⟨Z669,(R u34 Z1800 34),(R Z2695 u114 114),Z3934⟩,⟨Z1025,Z2020,Z3001,Z4124⟩,⟨(R Z1234 u96 96),Z2192,Z3517,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u18 Z1299 18),Z2235,Z3614⟩,⟨(R Z507 u66 66),(R u125 Z1493 125),(R Z2461 u16 16),Z3833⟩,⟨(R (R u80 Z829 80) u96 96),(R Z1874 u33 33),Z2757,Z4024⟩,⟨(R u18 Z1077 18),Z2053,(R (R Z3120 u123 123) u128 128),Z4160⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1364 u31 31) u59 59),Z2261,Z3661⟩,⟨Z554,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z948,(R u34 Z1910 34),Z2904,Z4048⟩,⟨Z1129,Z2096,(R u63 Z3272 63),Z1129⟩⟩,⟨⟨(R Z294 u66 66),(R u32 Z1400 32),(R u125 Z2319 125),Z3738⟩,⟨Z638,Z1777,Z2665,Z3913⟩,⟨(R u18 Z983 18),(R u7 Z1965 7),(R u125 Z2955 125),Z4110⟩,⟨(R u32 Z1197 32),(R u98 Z2148 98),Z3452,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1441 u96 96),Z2368,Z3791⟩,⟨(R Z695 u16 16),(R u34 Z1813 34),Z2700,Z3938⟩,⟨Z1043,Z2027,(R (R Z3017 u114 114) u126 126),Z4130⟩,⟨Z1248,Z2198,Z3540,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1311,Z2241,Z3618⟩,⟨Z521,(R u32 Z1502 32),(R (R Z2482 u111 111) u128 128),Z3847⟩,⟨(R u82 Z910 82),Z1881,Z2783,Z4030⟩,⟨(R u18 Z1088 18),Z2059,(R u127 (R u125 Z3161 125) 127),(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z1370,Z2269,Z3684⟩,⟨Z558,(R u98 Z1735 98),Z2630,Z3885⟩,⟨Z960,(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128),Z4055⟩,⟨(R (R Z1176 u71 71) u95 95),Z2106,Z3318,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u7 Z316 7),(R u32 Z1407 32),(R Z2324 u111 111),Z3756⟩,⟨(R u79 Z648 79),Z1789,Z2678,(R (R Z3917 u62 62) u126 126)⟩,⟨(R u82 Z1000 82),(R (R Z2006 u71 71) u111 111),(R Z2962 u123 123),Z4114⟩,⟨Z1211,(R u98 Z2157 98),Z3489,Z1211⟩⟩,⟨⟨(R u65 Z434 65),Z1447,(R Z2379 u126 126),Z3800⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨Z1052,Z2031,Z3087,Z4136⟩,⟨Z1264,(R (R Z2217 u111 111) u123 123),Z3572,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1328 82),Z2252,Z3633⟩,⟨(R u79 Z539 79),(R (R Z1548 u96 96) u126 126),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3858⟩,⟨Z926,Z1893,(R (R Z2805 u114 114) u126 126),Z4034⟩,⟨(R u82 Z1107 82),Z2065,(R u127 (R u125 Z3165 125) 127),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1389 u95 95) u123 123),Z2276,Z3718⟩,⟨(R Z590 u16 16),Z1746,(R (R Z2646 u119 119) u123 123),Z3900⟩,⟨(R Z964 u81 81),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z4061⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2116 u97 97),Z3333,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z360 7),Z1418,Z2333,Z3764⟩,⟨(R u79 Z657 79),(R Z1793 u97 97),Z2682,Z3928⟩,⟨(R u82 Z1010 82),Z2011,(R (R Z2990 u50 50) u62 62),Z4120⟩,⟨Z1218,Z2166,Z3496,Z1218⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),(R u63 Z2390 63),Z3810⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1841 98),(R u125 Z2735 125),Z3955⟩,⟨Z1064,Z2041,(R Z3094 u59 59),(R (R Z4140 u62 62) u126 126)⟩,⟨Z1274,(R (R Z2222 u111 111) u123 123),Z3578,Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
