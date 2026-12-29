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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1335363) (lf 90119) (lf 90119)) (lf 11879686315) (lf 132505178595529) (lf 13872528070710125068344)) (node (node (lf 44533509398541) (lf 13825065027) (lf 44533509398541) (lf 44533509398541)) (lf 7852204085) (lf 119311441748119) (lf 3391789)) (node (node (lf 48932092846103) (lf 16643981413) (lf 48932092846103) (lf 48932092846103)) (lf 11658617006051033448476) (lf 14832738461) (lf 3473755)) (node (lf 30239724216359) (lf 15638012103) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 319495) (lf 16107044899) (lf 319495) (lf 319495)) (lf 11812593834) (lf 50033618231379) (lf 1810621)) (node (node (lf 14161191059) (lf 16107044931) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828630) (lf 53332287332377) (lf 3522871)) (node (lf 32437539397643) (lf 1663171) (lf 15101305041) (lf 3424615)) (node (lf 127005338427527) (lf 112163810721930) (lf 62129722466349) (lf 131951059927056))) (node (node (node (lf 900812294652502150) (lf 126455514972206) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849709) (lf 6241820755) (lf 3326211)) (node (node (lf 117110136348821) (lf 14362034262) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 123709622493337) (lf 3522881)) (node (lf 1286297) (lf 47834058006599) (lf 2007269) (lf 3309933)) (node (lf 15637749927) (lf 15906513101) (lf 13577380161131920359472) (lf 15369175064))) (node (node (node (lf 42333143965709) (lf 131953610063926) (lf 42333143965709) (lf 42333143965709)) (lf 32439284424723) (lf 9003002018649834406036) (lf 3424537)) (node (node (lf 118207768879251) (lf 16643981402) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628740248) (lf 12765570287405265141786) (lf 3539279)) (node (lf 1400995) (lf 127007486173319) (lf 66528037642343) (lf 3342709)) (node (lf 90068884478223274941366282) (lf 53331750412361) (lf 2007157) (lf 123155772080156)))) (node (node (node (node (lf 1138823) (lf 14362001443) (lf 1138823) (lf 1138823)) (lf 11879686285) (lf 132505178595473) (lf 136905641107641)) (node (node (lf 1204243) (lf 737347) (lf 1204243) (lf 1204243)) (lf 12685058227) (lf 118761685926038) (lf 3506479)) (node (node (lf 10330428896601853558792) (lf 15435972710) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4094107697) (lf 6510338127) (lf 3277149)) (node (lf 56628540203047) (lf 15638143177) (lf 9150634525732254580904) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 3288719405) (lf 63228026216531) (lf 1056863)) (node (node (lf 12013756563) (lf 16643981379) (lf 12013756563) (lf 12013756563)) (lf 101717107859607) (lf 66526963769369) (lf 3391803)) (node (lf 50031738707979) (lf 630857) (lf 63229100089443) (lf 3211625)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 16175177901) (lf 10200834072))) (node (node (node (lf 614411) (lf 136351119769646) (lf 614411) (lf 614411)) (lf 132503030833297) (lf 5973385237) (lf 3514795)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 8120639529) (lf 136904298930329) (lf 3227973)) (node (lf 1843353) (lf 47834057990151) (lf 56631493189671) (lf 3457393)) (node (lf 15637881001) (lf 44535523139655) (lf 132506789224625) (lf 10201481240))) (node (node (node (lf 112711552966797) (lf 1597498) (lf 112711552966797) (lf 112711552966797)) (lf 92484965266054652776169490) (lf 48934106587159) (lf 3522845)) (node (node (lf 118207768879239) (lf 15033253984) (lf 118207768879239) (lf 118207768879239)) (lf 33539064422427) (lf 53332555816989) (lf 3342675)) (node (lf 10773348927599370633250) (lf 8486466154191170060422) (lf 66527500754985) (lf 3449251)) (node (lf 94569476931722) (lf 62127843434513) (lf 13724904574675183108148) (lf 10469851164)))) (node (node (node (node (lf 1204363) (lf 15033172003) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 132506252353737) (lf 136905573990584)) (node (node (lf 3422740499) (lf 827459) (lf 3422740499) (lf 3422740499)) (lf 12416622741) (lf 53332287348821) (lf 3195187)) (node (node (lf 10268893333) (lf 16643981418) (lf 10268893333) (lf 10268893333)) (lf 175930450870320) (lf 1843297) (lf 3473761)) (node (lf 88859811084653856798556166) (lf 50033081294923) (lf 58830516477995) (lf 113259361976336))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 1056889)) (node (node (lf 15944596496403) (lf 123159127523406) (lf 15944596496403) (lf 15944596496403)) (lf 101167352037526) (lf 119311441764505) (lf 3522875)) (node (lf 1286173) (lf 1745091) (lf 1876069) (lf 3359083)) (node (lf 7046766631) (lf 5436448781) (lf 1974385) (lf 10201022488))) (node (node (node (lf 10403029131) (lf 113261912113206) (lf 10403029131) (lf 10403029131)) (lf 1080961229026295952) (lf 14832804051) (lf 3293455)) (node (node (lf 47830433718279) (lf 136353804124246) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974297) (lf 9150593986187708924056) (lf 3162439)) (node (lf 15100780689) (lf 98531217785703672605851654) (lf 1612345298024710182) (lf 3359091)) (node (lf 32438747504683) (lf 114363102478534) (lf 132506722107568) (lf 95667980976156))) (node (node (node (lf 5301739531) (lf 15033172026) (lf 5301739531) (lf 5301739531)) (lf 100067571941522) (lf 52232641470487) (lf 3260709)) (node (node (lf 118209782145171) (lf 15435874405) (lf 118209782145171) (lf 118209782145171)) (lf 1414163272302936090) (lf 53332555702301) (lf 3424599)) (node (lf 1417385) (lf 5973286983) (lf 108807456308923179341512744) (lf 3359103)) (node (lf 4094009387) (lf 62128917192777) (lf 1117027413064843444) (lf 11677319203)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 1360113478899417126) (lf 8265082710607389065360) (lf 2007261)) (node (node (lf 5570453523) (lf 15435874371) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 53332287348761) (lf 3408183)) (node (lf 7969822186296669536392) (lf 614467) (lf 12987084341976450695256) (lf 3162467)) (node (lf 100616656707719) (lf 58829174300683) (lf 1630361895557480490) (lf 9664503824))) (node (node (node (lf 40133852274697) (lf 11677679662) (lf 40133852274697) (lf 40133852274697)) (lf 7583703081) (lf 116562394103954) (lf 3162371)) (node (node (lf 10182981059645284720658) (lf 13825294414) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825655849) (lf 136903762043081) (lf 3408193)) (node (lf 10478164998020038557708) (lf 1745101) (lf 958565) (lf 3506539)) (node (lf 7046766601) (lf 14832738507) (lf 62129454063665) (lf 117657945423896))) (node (node (node (lf 13624369291) (lf 12214640694) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 16443449557) (lf 3277077)) (node (node (lf 10256632912558071889926) (lf 15435874394) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 136901614280857) (lf 50033349713947) (lf 3408207)) (node (lf 352291) (lf 113812943986823) (lf 1044962122311188646) (lf 3178869)) (node (lf 58827831894059) (lf 13893189830) (lf 1666395641519816786) (lf 13087506460))) (node (node (node (lf 1215997189231296518) (lf 868410) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 3557187605) (lf 12617996333166656897046) (lf 3211559)) (node (node (lf 118209782145159) (lf 16107044965) (lf 118209782145159) (lf 118209782145159)) (lf 4094124077) (lf 123709890928797) (lf 3211609)) (node (lf 1876141) (lf 7047159881) (lf 132506789404873) (lf 3473791)) (node (lf 3288702989) (lf 123709085573325) (lf 66528305946681) (lf 475171))))) (node (node (node (node (node (lf 548871) (lf 1597603) (lf 548871) (lf 548871)) (lf 12684992683) (lf 114912858284177) (lf 13872528070709319761976)) (node (node (lf 10035389090457605734408) (lf 13826023502) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7852236853) (lf 119311441649815) (lf 3359023)) (node (node (lf 48929945329673) (lf 16644874360) (lf 48929945329673) (lf 48929945329673)) (lf 12685058205) (lf 1008927826794610844) (lf 3490139)) (node (lf 56628003282983) (lf 13490512009) (lf 136905372803241) (lf 9663963152))) (node (node (node (lf 581639) (lf 16107462768) (lf 581639) (lf 581639)) (lf 11812593830) (lf 63227757764691) (lf 16443613405)) (node (node (lf 10403111059) (lf 16107724912) (lf 10403111059) (lf 10403111059)) (lf 1396146674501730326) (lf 66526426865689) (lf 3211577)) (node (lf 50029725442059) (lf 1728707) (lf 15101272273) (lf 3457383)) (node (lf 127005875298439) (lf 113263322349706) (lf 13429720636300764741676) (lf 9664610320))) (node (node (node (lf 1138699) (lf 11677810734) (lf 1138699) (lf 1138699)) (lf 97318524493969) (lf 7852433491) (lf 3350935)) (node (node (lf 810733705035423890) (lf 123159664394326) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825639449) (lf 136903762026649) (lf 3547567)) (node (lf 1286289) (lf 56630151028807) (lf 1892455) (lf 3342701)) (node (lf 12416589993) (lf 15906611405) (lf 132507057856721) (lf 126454038577176))) (node (node (node (lf 95118293049483) (lf 12214747190) (lf 95118293049483) (lf 95118293049483)) (lf 63225878470707) (lf 1761367) (lf 3375389)) (node (node (lf 12282175639) (lf 15033213024) (lf 12282175639) (lf 12282175639)) (lf 1116994424628641944) (lf 1810525) (lf 3162451)) (node (lf 1466531) (lf 127008023044231) (lf 62129454243913) (lf 3252619)) (node (lf 90068884532266470469812234) (lf 44535523123217) (lf 66528306159701) (lf 10469810204)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 132506252353741) (lf 136904835801273)) (node (node (lf 3422724115) (lf 1597530) (lf 3422724115) (lf 3422724115)) (lf 12148170901) (lf 118761685827734) (lf 3522863)) (node (node (lf 10330573028832560988180) (lf 136354877866086) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 175925887434800) (lf 6376087639) (lf 3318163)) (node (lf 56628003266567) (lf 15638012041) (lf 9150666052578913616040) (lf 9664151568))) (node (node (node (lf 11208302727) (lf 16644333688) (lf 11208302727) (lf 11208302727)) (lf 3288719401) (lf 50033618214931) (lf 25636634718)) (node (node (lf 14161240211) (lf 16644595832) (lf 14161240211) (lf 14161240211)) (lf 828762948696850582) (lf 103972048106303450790821912) (lf 3440955)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3228009)) (node (lf 1384489) (lf 7315497035) (lf 132507057627309) (lf 10939990040))) (node (node (node (lf 2885902347) (lf 12214288438) (lf 2885902347) (lf 2885902347)) (lf 132503030800529) (lf 7852499029) (lf 3547567)) (node (node (lf 30238247673875) (lf 14362165334) (lf 30238247673875) (lf 30238247673875)) (lf 8120639513) (lf 136903761928345) (lf 3260741)) (node (lf 1843345) (lf 56630151012359) (lf 1612345848116297798) (lf 3482023)) (node (lf 15637749897) (lf 5436465223) (lf 132506990739664) (lf 136349643374616))) (node (node (node (lf 774704907479523466) (lf 13825065018) (lf 774704907479523466) (lf 774704907479523466)) (lf 92487031301390908245950482) (lf 52232775721031) (lf 3178789)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 32439015923739) (lf 51133398294557) (lf 3391829)) (node (lf 1384611) (lf 8486466157489704943750) (lf 66528037642313) (lf 3187075)) (node (lf 95668988559498) (lf 62128917192781) (lf 13724918087123332661300) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 123709085524113) (lf 136904768684216)) (node (node (lf 5570224147) (lf 1876035) (lf 5570224147) (lf 5570224147)) (lf 16443187381) (lf 48934106603545) (lf 3326259)) (node (node (lf 101715094462613) (lf 16107061360) (lf 101715094462613) (lf 101715094462613)) (lf 175930450837552) (lf 53332555800657) (lf 3490145)) (node (lf 88859811120682653817520134) (lf 58829979623499) (lf 1630362445917470794) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 118211795902611) (lf 8657969249)) (node (node (lf 46732801122323) (lf 13825253454) (lf 46732801122323) (lf 46732801122323)) (lf 100617260679318) (lf 123709622509769) (lf 3277117)) (node (lf 10478020865789331144716) (lf 1679561) (lf 827491) (lf 3391851)) (node (lf 3825606697) (lf 7315628109) (lf 62129722695761) (lf 10201096216))) (node (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (lf 1080961228892078224) (lf 16443416787) (lf 3326223)) (node (node (lf 47832447000599) (lf 15033172058) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 51133398278219) (lf 3211591)) (node (lf 15100747921) (lf 98531217821732469624815622) (lf 128108608413863) (lf 3391859)) (node (lf 58827026571307) (lf 114363102478534) (lf 1085497268139327664) (lf 100066027552796))) (node (node (node (lf 3154255879) (lf 827450) (lf 3154255879) (lf 3154255879)) (lf 1482805) (lf 47834326425623) (lf 3309861)) (node (node (lf 12282159239) (lf 15436914790) (lf 12282159239) (lf 12282159239)) (lf 1414162721943142426) (lf 12839352759550854397980) (lf 3473751)) (node (lf 1482921) (lf 7047028807) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 3020251149) (lf 53331750363153) (lf 2039929) (lf 11678277678)))) (node (node (node (node (lf 873787397950750854) (lf 15436374118) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524510375) (lf 8855378520966094717072) (lf 2007229)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 31339772698647) (lf 48934106505241) (lf 3424567)) (node (lf 1269787) (lf 680003) (lf 12987084341976450695248) (lf 3342691)) (node (lf 127005875314855) (lf 58829979607051) (lf 1941613) (lf 15369109520))) (node (node (node (lf 92918464454791) (lf 123156980039726) (lf 92918464454791) (lf 92918464454791)) (lf 7583703057) (lf 117661905731730) (lf 3187075)) (node (node (lf 99516339658901) (lf 131955220676686) (lf 99516339658901) (lf 99516339658901)) (lf 3825655833) (lf 119311441666201) (lf 3440961)) (node (lf 8117414155484147122316) (lf 1876181) (lf 1876195) (lf 3539307)) (node (lf 11879653543) (lf 15906480331) (lf 13577380161132188991568) (lf 10201284632))) (node (node (node (lf 13624500363) (lf 15369420854) (lf 13624500363) (lf 13624500363)) (lf 32439150206995) (lf 14564368533) (lf 3162391)) (node (node (lf 10256777027746147745798) (lf 868442) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 136901614182553) (lf 12765570287955625001034) (lf 3440975)) (node (lf 417827) (lf 127008023060679) (lf 127558852591782) (lf 3228021)) (node (lf 58827026554891) (lf 1712209) (lf 1666395641519816754) (lf 113260167282716))) (node (node (node (lf 1216014781417340934) (lf 16107044922) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 7852171315) (lf 12617996333166656798742) (lf 3162411)) (node (node (lf 7896026202252887867526) (lf 16108003440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094124061) (lf 15101305037) (lf 3359067)) (node (lf 1876149) (lf 7047028745) (lf 132506789404841) (lf 3506559)) (node (lf 7315267629) (lf 132505178595533) (lf 66527500640313) (lf 1335354))))) (node (node (node (node (node (lf 548883) (lf 13825064995) (lf 548883) (lf 548883)) (lf 15906218155) (lf 132506252353743) (lf 136905641238745)) (node (node (lf 14027202705) (lf 14362001475) (lf 14027202705) (lf 14027202705)) (lf 93091568025198314593337364) (lf 118211661586583) (lf 3440943)) (node (node (lf 48932092846101) (lf 15435907174) (lf 48932092846101) (lf 48932092846101)) (lf 12684992669) (lf 6510338139) (lf 3539291)) (node (lf 56628540153895) (lf 14564335817) (lf 136904835670185) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 933923) (lf 2617434119) (lf 2617434119)) (lf 11745444006) (lf 63228026200147) (lf 16443482301)) (node (node (lf 12013723795) (lf 933955) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 66526963769417) (lf 3326265)) (node (lf 50031738724379) (lf 1859779) (lf 123709823844560) (lf 3506535)) (node (lf 6715398561535624495238) (lf 1679437) (lf 13429734148748914294828) (lf 136349106503696))) (node (node (node (lf 221195) (lf 131953073193006) (lf 221195) (lf 221195)) (lf 132503030849705) (lf 6241853525) (lf 3449251)) (node (node (lf 954862087250813074) (lf 14362124374) (lf 954862087250813074) (lf 954862087250813074)) (lf 8120639541) (lf 136904298930377) (lf 3178821)) (node (lf 1843357) (lf 56630687899719) (lf 57731273482279) (lf 3285391)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 132507057856689) (lf 10201415704))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 63225610002451) (lf 52232775721043) (lf 3391773)) (node (node (lf 14429659287) (lf 15369764960) (lf 14429659287) (lf 14429659287)) (lf 1116994424494424216) (lf 53332555817045) (lf 3277139)) (node (lf 1859747) (lf 7896134315035445444742) (lf 62129454243881) (lf 3375481)) (node (lf 96218878664843) (lf 62128917192783) (lf 66528306159669) (lf 15369207836)))) (node (node (node (node (lf 1335431) (lf 737315) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 123709085556881) (lf 136905574121688)) (node (node (lf 5570207763) (lf 15033172035) (lf 5570207763) (lf 5570207763)) (lf 16443154611) (lf 118211594469526) (lf 3211569)) (node (node (lf 10330573028832560988168) (lf 16107044970) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1441222253529727024) (lf 6376087631) (lf 3375457)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 59930565173323) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 100067235512366) (lf 13355786375) (lf 13355786375)) (lf 3288719377) (lf 63227757748243) (lf 8658034801)) (node (node (lf 14161436819) (lf 117661569302606) (lf 14161436819) (lf 14161436819)) (lf 101167352135846) (lf 123709622509781) (lf 3473723)) (node (lf 10537361547) (lf 1646787) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 3288670247) (lf 6241787981) (lf 15906480301) (lf 95667712540696))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 797232803100295312) (lf 102762974726248130400632852) (lf 3383707)) (node (node (lf 47830433718291) (lf 131955757547606) (lf 47830433718291) (lf 47830433718291)) (lf 66524279021593) (lf 8265118743802991411352) (lf 3293509)) (node (lf 10537345169) (lf 56630687883271) (lf 1612345848116297766) (lf 3506545)) (node (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 132506990739632) (lf 10469269532))) (node (node (node (lf 918828891648401546) (lf 14362001466) (lf 918828891648401546) (lf 918828891648401546)) (lf 100617462112403) (lf 52232775720983) (lf 3195173)) (node (node (lf 12282159251) (lf 15033319520) (lf 12282159251) (lf 12282159251)) (lf 1414163272303001642) (lf 51133398229021) (lf 3359063)) (node (lf 1417379) (lf 1646665) (lf 66528037642281) (lf 3219847)) (node (lf 1417261) (lf 53331750395921) (lf 16712114389) (lf 10469916700)))) (node (node (node (node (lf 1597579) (lf 1876003) (lf 1597579) (lf 1597579)) (lf 26941189349415) (lf 132505178546321) (lf 1121530463204868280)) (node (node (lf 3422773267) (lf 1597541) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 53332287348809) (lf 3391797)) (node (node (lf 12416393367) (lf 136355548954736) (lf 12416393367) (lf 12416393367)) (lf 1597507) (lf 70925010313297) (lf 3514795)) (node (lf 100617059377319) (lf 58829979639883) (lf 1630362445917470762) (lf 9664413712))) (node (node (node (lf 13745036271623) (lf 113261375242286) (lf 13745036271623) (lf 13745036271623)) (lf 7583703085) (lf 117661972979906) (lf 1056881)) (node (node (lf 29139004497941) (lf 15369617486) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 136904298930391) (lf 3350935)) (node (lf 10478164998020038606868) (lf 1745097) (lf 860261) (lf 3441003)) (node (lf 7046832169) (lf 6241755149) (lf 62129722695729) (lf 13087473688))) (node (node (node (lf 13624254603) (lf 12214550582) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 14295916693) (lf 3457297)) (node (node (lf 47832446984211) (lf 827482) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 51133398278171) (lf 3342663)) (node (lf 123155772539024) (lf 118211393167559) (lf 127558852821190) (lf 3424627)) (node (lf 58827831877675) (lf 13960339658) (lf 64329148555347) (lf 10469457948))) (node (node (node (lf 5301739527) (lf 1876026) (lf 5301739527) (lf 5301739527)) (lf 3825639475) (lf 52232641372183) (lf 3326245)) (node (node (lf 14429642887) (lf 868453) (lf 14429642887) (lf 14429642887)) (lf 1548349) (lf 12839366271999003951132) (lf 3490135)) (node (lf 1876137) (lf 5973352521) (lf 108807751488355205353373736) (lf 3408255)) (node (lf 7315234859) (lf 62127843385361) (lf 66528306077785) (lf 12214255651)))) (node (node (node (node (lf 1105927) (lf 868387) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 8855446076609772716176) (lf 1941725)) (node (node (lf 10403094675) (lf 868419) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 66526426882073) (lf 3473719)) (node (lf 32437539397651) (lf 811075) (lf 12987084341976450662480) (lf 3359079)) (node (lf 100617059360903) (lf 99740291179273090748661770) (lf 62129722712141) (lf 126453501706256))) (node (node (node (lf 756688309946753158) (lf 11677769774) (lf 756688309946753158) (lf 756688309946753158)) (lf 91882494582086001678942224) (lf 1744981) (lf 3195139)) (node (node (lf 117108525703317) (lf 13825359950) (lf 117108525703317) (lf 117108525703317)) (lf 8120639543) (lf 136903762043033) (lf 3473729)) (node (lf 1269911) (lf 1026937276964864194) (lf 1908965) (lf 3178861)) (node (lf 12416524455) (lf 13758980237) (lf 13577380161132188991536) (lf 123155503644696))) (node (node (node (lf 15944059559947) (lf 126456051843126) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 16443482325) (lf 3293463)) (node (node (lf 10268893331) (lf 16107044954) (lf 10268893331) (lf 10268893331)) (lf 833265998702641304) (lf 12765570287955625000986) (lf 3457359)) (node (lf 811043) (lf 127008023109831) (lf 127008761233574) (lf 3277173)) (node (lf 58827831861259) (lf 53331750412365) (lf 1666395641519685682) (lf 117658213859356))) (node (node (node (lf 5435957261) (lf 933946) (lf 5435957261) (lf 5435957261)) (lf 4094107701) (lf 12617996332616565440534) (lf 3244331)) (node (node (lf 1253401) (lf 933989) (lf 1253401) (lf 1253401)) (lf 4094074909) (lf 15101304989) (lf 3391835)) (node (lf 1026919682631073954) (lf 14027399367) (lf 136904835915977) (lf 3539327)) (node (lf 7315365933) (lf 114912858316945) (lf 13872528070710125199448) (lf 548899))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825761358) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 123709085573265) (lf 136905641238713)) (node (node (lf 936845489248239752) (lf 14362894422) (lf 936845489248239752) (lf 936845489248239752)) (lf 12416622771) (lf 118761685926086) (lf 3457327)) (node (node (lf 48932092846089) (lf 131956831289446) (lf 48932092846089) (lf 48932092846089)) (lf 103915929829532) (lf 6510338135) (lf 3244381)) (node (lf 30239724199943) (lf 15638077641) (lf 8855486620552901755048) (lf 95667175669776))) (node (node (node (lf 4764917767) (lf 1335410) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 63227623530515) (lf 134156258083004)) (node (node (lf 14161207443) (lf 1597554) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 53332287234073) (lf 3359035)) (node (lf 50031738707987) (lf 598083) (lf 1859683) (lf 3539303)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 16175177933) (lf 85772107743256))) (node (node (node (lf 352267) (lf 11677876270) (lf 352267) (lf 352267)) (lf 132503030849681) (lf 7852466261) (lf 3482023)) (node (node (lf 954862087519248530) (lf 15369683030) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825541145) (lf 123709622395033) (lf 3195205)) (node (lf 1253521) (lf 56630687948871) (lf 57731273252903) (lf 3375473)) (node (lf 12416524425) (lf 1695823) (lf 132507057660081) (lf 131951596797976))) (node (node (node (lf 112711552868493) (lf 548922) (lf 112711552868493) (lf 112711552868493)) (lf 63225878437907) (lf 48934106587207) (lf 3490077)) (node (node (lf 100615582834823) (lf 126458870415456) (lf 100615582834823) (lf 100615582834823)) (lf 33539064487979) (lf 53332555817037) (lf 3293523)) (node (lf 368681) (lf 8486430125394151096454) (lf 66527500755017) (lf 3424633)) (node (lf 95669055742114) (lf 53331750412305) (lf 66528305913909) (lf 126454307012636)))) (node (node (node (node (lf 1597575) (lf 1335386) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 1812127763) (lf 15033983072) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 1777753) (lf 3162419)) (node (node (lf 10330573028832560971784) (lf 933994) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 175930450870328) (lf 6376054863) (lf 3440993)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 59930565173291) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 11677417518) (lf 11208417415) (lf 11208417415)) (lf 7583703087) (lf 63228026183699) (lf 8658034785)) (node (node (lf 1220629) (lf 13825163342) (lf 1220629) (lf 1220629)) (lf 101167352135830) (lf 136903762043093) (lf 3506491)) (node (lf 85772310036618) (lf 1679555) (lf 125359560868002) (lf 3342697)) (node (lf 3825541159) (lf 7315529805) (lf 1080994217999302828) (lf 100065759117336))) (node (node (node (lf 5033517067) (lf 13087719478) (lf 5033517067) (lf 5033517067)) (lf 1080961229026328720) (lf 14564368595) (lf 3211535)) (node (node (lf 30238247673863) (lf 14362230870) (lf 30238247673863) (lf 30238247673863)) (lf 94300641405253634983526424) (lf 9150562459341049888920) (lf 3342661)) (node (lf 15100780697) (lf 98530627489893313900199942) (lf 1612345848116068390) (lf 3539313)) (node (lf 1400875) (lf 114912858300615) (lf 132506990543024) (lf 10940022812))) (node (node (node (lf 3154255883) (lf 737338) (lf 3154255883) (lf 3154255883)) (lf 98968060313746) (lf 48934106488855) (lf 3227941)) (node (node (lf 14429642899) (lf 136354475212896) (lf 14429642899) (lf 14429642899)) (lf 1414163272303001626) (lf 53332555767837) (lf 3408215)) (node (lf 1482915) (lf 5436416071) (lf 62129453998121) (lf 3416479)) (node (lf 3288703019) (lf 62127843418129) (lf 16712114357) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 1876131) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 132506252353681) (lf 2007277)) (node (node (lf 5570256915) (lf 1876163) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 66526963769431) (lf 3359031)) (node (node (lf 14564139161) (lf 16643981426) (lf 14564139161) (lf 14564139161)) (lf 581699) (lf 106390194929471084095537232) (lf 3539297)) (node (lf 127005338443943) (lf 50033081278475) (lf 1630362445917274154) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 117659421818926) (lf 22541666230281) (lf 22541666230281)) (lf 3288670225) (lf 963886882651390098) (lf 1056865)) (node (node (lf 46731190542357) (lf 126457662455886) (lf 46731190542357) (lf 46731190542357)) (lf 3825655861) (lf 123709622509721) (lf 3375425)) (node (lf 10478164998020038606860) (lf 1876169) (lf 893029) (lf 3457387)) (node (lf 7046897705) (lf 14027432139) (lf 62129722499121) (lf 113259898847256))) (node (node (node (lf 11476885643) (lf 123157516910646) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 14832836821) (lf 3490065)) (node (node (lf 47832446984199) (lf 1876058) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297241) (lf 51133398212635) (lf 3342667)) (node (lf 319523) (lf 127007486189767) (lf 127558852821158) (lf 3506547)) (node (lf 32438747488267) (lf 13960339654) (lf 64329148555315) (lf 10469531676))) (node (node (node (lf 5301985297) (lf 15435874362) (lf 5301985297) (lf 5301985297)) (lf 4094074931) (lf 12617996333166656897094) (lf 3162407)) (node (node (lf 14429905047) (lf 1876074) (lf 14429905047) (lf 14429905047)) (lf 4094124085) (lf 15101305045) (lf 3539287)) (node (lf 1482925) (lf 7047094345) (lf 136905372803303) (lf 3441023)) (node (lf 4094042157) (lf 62128917192721) (lf 66528306077753) (lf 12215148598)))) (node (node (node (node (lf 188423) (lf 1335402) (lf 188423) (lf 188423)) (lf 96768768688294) (lf 1728595) (lf 1941693)) (node (node (lf 12013707411) (lf 1597546) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 66526963769429) (lf 3506487)) (node (lf 50029725442067) (lf 1630403) (lf 15101305049) (lf 3408231)) (node (lf 127005875364007) (lf 113813212455051) (lf 62129722712109) (lf 9664544784))) (node (node (node (lf 900812294115631238) (lf 15369355310) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524526737) (lf 5973385299) (lf 3293443)) (node (node (lf 117110136316053) (lf 136353267253326) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136297) (lf 136904298930389) (lf 3506497)) (node (lf 1261718) (lf 1630279) (lf 1941733) (lf 3244397)) (node (lf 11342766217) (lf 14832771277) (lf 13577380161132188794928) (lf 10201374744))) (node (node (node (lf 24740957921293) (lf 12214681654) (lf 24740957921293) (lf 24740957921293)) (lf 63225475784723) (lf 16443416725) (lf 3375385)) (node (node (lf 100615582834835) (lf 933978) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424628740264) (lf 12765570287955624935450) (lf 3490127)) (node (lf 1368227) (lf 118211393151111) (lf 1908841) (lf 3309941)) (node (lf 90067113590792198824411146) (lf 44535523155985) (lf 1666395090623021106) (lf 10469720092))) (node (node (node (lf 5436219409) (lf 16643981370) (lf 5436219409) (lf 5436219409)) (lf 3825639445) (lf 119311441748167) (lf 3309867)) (node (node (lf 31337759301653) (lf 1876082) (lf 31337759301653) (lf 31337759301653)) (lf 4094009373) (lf 14832803997) (lf 3440987)) (node (lf 1368103) (lf 14564270279) (lf 136904835915945) (lf 83572547584016)) (node (lf 90673421238059478307651596) (lf 123709085573321) (lf 13872528070710125199416) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1a48cc5370b45 0xf3248dc23b045e 0x152a48ec3e50a12 0x153248fc317063a) (w 0xcf2490c15702ba 0xdf41ea4923870a 0x8ec3d2492587b2 0x24a648d85c0924f)) (q (w 0x1a12495c7730e39 0x158447746858ed2 0x12a43e1492d91ce 0x24c63b986b6925f) (w 0x245447584a90f8d 0x24d61fe83d49267 0xc4c360c64b0d81 0x242c49788e6926f))) (q (q (w 0x24e63b48766925f 0xc4c2ff893b8d76 0x24fe11d8312927b 0x1a0a25dc4bb0679) (w 0x1da438749418ee6 0x1c3e300851d0ece 0x18aa3b3c5610bf9 0x1c324a1c64d0ee2)) (q (w 0x1dcc3b849458ee6 0x2526315870d128f 0x24ac3b2494b8a3a 0x253e3b986a6929b) (w 0x254648383f70f39 0x5a4366870b0ce5 0x1c8a4aac32b12a7 0x25662a889578c8e)))) (q (q (q (w 0x18ac4a3c9470ec9 0x1a0a4aec76712b7 0xcfc1ec46839262 0x258615a82ae92bf) (w 0x248a4b1c1c10b15 0x259e1eb8965876e 0x1d1a4b4c3b707ad 0x17043b8896b8ee6)) (q (w 0x100c19e496d8c56 0xe7c19e43fd87fa 0x25be3b1873e8807 0x25c60b485a30cde) (w 0xcac2d1896f0d91 0x195e38a86568b47 0xf5a4b7c1890431 0x8bc189497387b6))) (q (q (w 0x237427487ea92eb 0x25e63bd862a92ef 0x25ee315864b0ef9 0xf5a4bec2fb0fd5) (w 0x260623b897f867e 0xaca4c1c0c9055d 0xfdc28e498582fe 0x141428388c0930f)) (q (w 0x230c28588d29313 0x259c1ec49899312 0x24a62b0892892cf 0x21c443f84971295) (w 0x17ec2e0498b90da 0x1d1c189851d0bf7 0x23624c6c6b70e1a 0xf5a4c7c8c106ba))))) (q (q (q (q (w 0x1dac3474991880e 0x9ae0b4826b0cd6 0xa7a347c0f7027d 0xe7c1e84993857a) (w 0xf042e6499587f6 0xe1424549978ba2 0x25ac38e499986fa 0xd9c1fd833c8e3b)) (q (w 0x904110496b86fa 0x26764a786b69337 0x184a4cfc19f0aad 0x202c00d49a1897a) (w 0x1c5438949a3910e 0x1b724d3c6bf134b 0x132430a46dd8e96 0x1b7e38a86de9353))) (q (q (w 0x1bea322c6450d35 0x26ae38686fb8ee6 0x1aa2357c6490d5d 0x1abc38146a98ede) (w 0x26b631b88708d5f 0x6a4d7c63711a5 0x6a407c88b101e 0x6a409c813111e)) (q (w 0x19c23fdc8690ff6 0x2e40b486590e8a 0x19661ae83d08173 0x1a823bbc7770c55) (w 0x13dc19e497b92f6 0x12ea4d9c4fb1363 0x143c46044bb8962 0x191c34349b58a1a)))) (q (q (q (w 0x26e61fc833c936f 0x26ee429850b10a9 0x26f6463850b11ad 0x205e19e88170035) (w 0x26fe472850511ad 0x180234bc7730d2d 0x1a5c35b49c19276 0x1a7a4e2c2a31387)) (q (w 0x1da437846498c92 0x1bb63b986ec8de3 0x1fdc00d49c78eca 0x1d2c3bc47f7909e) (w 0x1a1e31586871393 0x1b6a345c64b0d15 0x79411049cb8de2 0x214c15e88d0939b))) (q (q (w 0x27460cf82b2939f 0x215c429849710c9 0x2756376870c93a7 0x23ba4ebc4bd0c21) (w 0x276e42b89d9857a 0x5a4351876d0cd9 0x277616b82ae8d47 0x202e463880b02f9)) (q (w 0x19d24efc6c50655 0x254a321c1690c86 0x203a33ac32b04fe 0xc424a9c8130a0a) (w 0x141c43649e1934e 0x58c15949e390e2 0xc8c24649e582be 0x1aa434c49e7863e)))))) (q (q (q (q (q (w 0x27ae0cf822293d3 0x1bbc4f6c76f0df9 0xcf4205852493df 0x184c2f685811366) (w 0xd741eb49f18c22 0x27d61aa83d693e7 0x18c446849f79366 0x220c45a89b293f3)) (q (w 0x23ba4fdc4050822 0x173a4fec62d0c66 0x18c447749ff8b4e 0x255c3794a018c6e) (w 0x1a6a502c54f1407 0xc7c1b446858d0a 0x281e0cf82248d37 0xf5c1ea836900b6))) (q (q (w 0x282621488d886d3 0x24c43b84a0b9212 0x1f9a498c62b0622 0x21f2506c87705f6) (w 0x1572507c7ed05f6 0x153a508c31f064a 0x1a8c1674a138ac2 0x20cc00d46a39202)) (q (w 0x279400d4a158fe6 0x6a50bc9e713cb 0x23a2403c883100e 0x25ac2e84a198a52) (w 0x1404182813a9437 0x287e2198488943b 0x16220d3c15f034d 0x28862e785cd070e)))) (q (q (q (w 0x1dea511c28d04dd 0x18bc48a477b8e2a 0x183a4fec9fd11d6 0x1742512c53d0a82) (w 0x1d22513c3850712 0x125c4244a298c8e 0x1dcc3984a2b906e 0x193435382f08e63)) (q (w 0xb8c0b982e0945b 0xb8e116831285c3 0x1d52517c2270445 0x1dcc3a84a318ed2) (w 0x1dce1af83d68ea3 0x2362519c1c30499 0x1a6251ac8550312 0x3bc00d4a378ede))) (q (q (w 0xe3c4af4a3981ea 0x28ee35b830e92bf 0x28f6187899d05dd 0x28fe458850d11a5) (w 0x19ac520c76b0c71 0x76c521c169000e 0x178c3004a4583a6 0x29262548600948f)) (q (w 0x173a525c76f0ea5 0x1dbc38f4a4d844e 0xaf448847538ea6 0x18ec31c8006949f) (w 0x18ee1be869a8c73 0xf5a528c6a90e3d 0x18ec1ea4a538062 0x8040f4463b87b2))))) (q (q (q (q (w 0xaec15e87ca94ab 0x29664ce82f094af 0x296e43f81d91091 0x28fc2828509115d) (w 0x2976200833c947f 0x1ac252fc26305e5 0xb04524464b8c96 0x2926064813e8d63)) (q (w 0x1a72530c0ed027d 0x73c1784a638c8e 0x193632682250d4e 0x180a353c2bd0625) (w 0x191c35e4a658ac2 0x299e0e782248c8f 0xbec51e4a6982fe 0x191c3a44a3d8c52))) (q (q (w 0xa7a535c3130c8f 0x98c51e49e993d2 0x29be15e88aa94db 0x17c2538c2630bbd) (w 0x270c1504a7388b2 0x1d2c39b4a75861e 0x166453cc6ad14ef 0x80c103822094f7)) (q (w 0x29fe0dd822094fb 0x297a531ca630e45 0x6240ec855114a2 0x98c1774a518a52) (w 0x2a060ec859694bf 0x1a64399c76f0e65 0xbc453c85949507 0x2a16204815494f3)))) (q (q (q (w 0x16ba543c40107ad 0x1da439a4a898b8e 0x17642c987558eaa 0x2a3632582ec9517) (w 0x164a547c5790b95 0x14144384a918b36 0x166c2e54a9390de 0x239c28288d8952b)) (q (w 0x2a6628288da952f 0x1dac3714a9b91d2 0x2a7620285248dc7 0x1e8249fc629127d) (w 0x180a54fc845045a 0x8bc54f4aa1893a 0x246c54f4aa38426 0x29963148a64953f))) (q (q (w 0xf5a552c55f0c19 0xbc09f4aa786ae 0x2aae054813e9553 0x2ab625983550915) (w 0xf62390c7690e41 0xcc2464aaf86ba 0x115c19e4ab1805e 0x2ad629485509567)) (q (w 0x122a55bc0570441 0x94a55cc02f0066 0x7142c44abb82ee 0xcf255ec5cb0b9e) (w 0xc1a55fc4ad0966 0xd7c2464ac1840e 0x2b16262833c9587 0x293237eca370df9))))))) (q (q (q (q (q (q (w 0x9541594a378b36 0x2b1e0b882e4949b 0xcf2564cabf0915 0x5c41274acb88a2) (w 0x70c16e424f84a2 0x2b3602c83d484a3 0x184a567c5e10c19 0x2b4e15a8ad18abe)) (q (w 0x183430881c90b0d 0x170438e854e95ab 0x714309471d8c52 0x8940f282530386) (w 0x29dc2cb4ad78446 0x2b6e1bf83d695b3 0xf624dcc3ff1371 0x142c4d14add863e))) (q (q (w 0x6f40d34adf901e 0x6a570c2b3055e 0x2b723d5c7b50f56 0x143446b4add8642) (w 0x29043624ae3916a 0xd4362c32b000e 0x43405b80b10072 0x143447040398216)) (q (w 0x5ac00d4a41917e 0x203c286880682d7 0x2b9e208833c95cb 0x2ba642a850d10a1) (w 0x2bae3db850d0f75 0x26d4457850b1159 0x21b4285886e936b 0x230409287dc95db)))) (q (q (q (w 0x232428588d895df 0x20dc285883895e3 0x1ee428587ba95e7 0x233428588dc95eb) (w 0x2be61bf836495ef 0xf624f0c9e10a31 0x1c543a64afb80b2 0x18340e486108e9b)) (q (w 0xa844e1831295fb 0x2bfe13682ae9387 0x251e31589470c01 0x1dd2580c9490a31) (w 0x18ac26d8b0393da 0xdc166810c960b 0x137437e82a0806f 0x1b12166c42904c6))) (q (q (w 0x156a1c8c391072e 0x12221cbc38706fa 0x270418746fd896a 0x54420d49c18c62) (w 0x2c1e19c83350a4a 0x2c262cc82eb0bbd 0x2c2e242848308c1 0xb601683830081)) (q (w 0x15dc2e84383838e 0x11ec4ea851c961b 0x10ac21086c4961f 0x131c260833c8843) (w 0x2c4e2af85d09623 0xb2c1898603044e 0x2b1625f8ac4962b 0x1c02573c40b15cd))))) (q (q (q (q (w 0x136c39bc7370e96 0x5f258bc3950b32 0x6840cb801b03ca 0x17342d5833c9633) (w 0xd742464b1b944e 0x29fe53f8224963b 0x146258fc38f07a9 0x1d5a4d5c4dd1356)) (q (w 0x2c8638185d90e2a 0xe7432086b50dad 0xb2c301439d800e 0x1d3438946d78f5a) (w 0x1d364bd82a08e27 0xa84324c6490de9 0x2c8e1f285ba92f7 0x2c960cd857b0aad))) (q (q (w 0x69a593c3e10a39 0x1dec37a4b298376 0x1dd4315477b8c56 0x1b3e367832a8eeb) (w 0x152c31589c90e45 0x1492391c8450ac2 0x10141ea49c987b6 0x2cb62e1860c9657)) (q (w 0x145a597c0d3161d 0x1bd23b8c771128a 0xf6c1e646f58e2a 0x2cc6325877c928b) (w 0x1a82599c62b05e6 0x10141eb46a18d86 0x121c0188488966b 0x2ce61ea8834966f)))) (q (q (q (w 0x121a59dc14b0499 0x146a59bcb3706ce 0xb543094b3d87ca 0x2d0625a8524967f) (w 0x69a5a1c1450fa1 0x2d1615682af005e 0x1d243a587110a39 0xf0429247118b76)) (q (w 0x2cb429247498786 0xb2c0a987ac968f 0x1d942de86031236 0x15842a54b498e8e) (w 0x2d3605382ae9697 0x15fc2ab81bd0c25 0x2d460cd8556969f 0x1b241954b538afe))) (q (q (w 0x155c01983648d93 0xd842ae4b558aaa 0x15544b1855c86c3 0x2d5e2bb860c92c7) (w 0x1fce41987f31471 0x134251cc1c10b0d 0x2d66243848d01d6 0x133a366c6cd0655)) (q (w 0x7ec2d14b5b8292 0x1de63bc862a8b47 0x152c2a881b10ae9 0x2d7e25a8b3696bb) (w 0x1c0a3b8c7710c55 0x2cc431547038e2a 0x2d864ae88449663 0x2102391c7231081)))))) (q (q (q (q (q (w 0x25cc28b4b6196c2 0x2d9608d813e96c7 0x146a5b3cb3105dd 0xf6c2e04b699292) (w 0x18ac58184dc96d7 0x2db61a383cc9607 0x121a5b7c3471239 0x15dc2e54b7186ba)) (q (w 0x2dd607a848a96e7 0x29c5bbc0ab027d 0x2dee01982b296f3 0x24a25bec2bb0625) (w 0x9ba494c3db080e 0x57c0d2426f82c6 0x10de1918436834b 0x14ba2f8c5410be1))) (q (q (w 0xc7c1b5452f82ca 0xd9618f836486d7 0x79a21cc3230871 0x5840f441e782c2) (w 0x10d6191843483d3 0x6a221dc3230875 0x58c13841a982be 0xd9e18f836684e3)) (q (w 0xe820f5c16103d5 0x14fc2d743a18642 0xe8e19083a28b5f 0x161a4b2c32112c9) (w 0x14f42c545878a7a 0x162629e85888b17 0x29ca511c1631445 0x58452a4a738a82)))) (q (q (q (w 0x2be618f8af894ab 0x1d9a0f0c15903c1 0x14d42b847678c5a 0x17a629c85e88ae3) (w 0x78a1a9c31706a5 0x14d42b941e382b2 0x15d629a85748ae7 0x9a22f5c5390bd5)) (q (w 0x55c0c7426982b6 0x169629b85a4831f 0x77a218c31b0861 0x55c0c941df82b2) (w 0x6460ab81908327 0xd3a1a8c31706a1 0x574296434f862e 0x14ae0ae852a8a5b))) (q (q (w 0x1ac2034c0691439 0x14fc54446b18c5e 0x261e3198986943b 0x9aa4b5c31f12d5) (w 0x20a4351426b82b6 0x13e627c8b068d47 0xe72544c1611631 0x541b4439d8632)) (q (w 0x29160ac8a4486d3 0xe42583c507161d 0x18dc4f043918632 0x108618d842093c3) (w 0x27c24d5c5051355 0xc7c50d49f1944a 0x2c3e24c8b2e9437 0x1a4c6c6311319))))) (q (q (q (q (w 0x1904003463f8c7e 0x1e31e80068c83 0x5a231ec66b02d1 0x19bc0b4466b8cda) (w 0x19be33881688cdb 0x7fa0b4c67302d1 0x1a5414241ff8d02 0x19c6363832a850b)) (q (w 0x1132195c6cb0655 0x1df4315444d8dd6 0x19963b786648c57 0xa120ffc76f03fd) (w 0x1dbc22642858ede 0x19863b48660889b 0x199a32ac74b0ca9 0x1b0c33446678e2a))) (q (q (w 0x19ce3b587188cd3 0x196a340c76b0da1 0x1dac33b465b8ed6 0x19ee3b5867a8cef) (w 0x1a348c76d0d21 0x1db433540078eda 0x19c63b686708cd7 0x1d6a34ac7630e55)) (q (w 0x1d8c33646c38ec6 0x1b1e3b186c88cdb 0xcaa337c7450cdd 0x1c2c328432b8e8a) (w 0x1976385865c8ca3 0x18fa364c70b0dcd 0x1c2c366463f8e16 0x194e35a86528d97)))) (q (q (q (w 0x1a92349c6b50d25 0x1ad432046a58d6a 0x57e0af801a8c83 0x6a0b7c16f0035) (w 0x58400d416582ca 0x58e0b1801a82c3 0x6a0b6c16d0035 0x206c00d46b59002)) (q (w 0x1b46413801a8d9b 0x6a373c8230035 0x20ac00d46eb8f9e 0x1c5640f801a8e17) (w 0x5f200dc7850035 0x4c0be400d801a 0x5e00b817c8027 0x14b20bec80302f9))) (q (q (w 0xc74295452d863a 0x14b6299852c8a57 0x14ba295c5330a55 0xc940b2452f8a76) (w 0x1ad618a86b482cb 0x28720bec89702f9 0x226c36647198782 0x1b4645386d08d9b)) (q (w 0x1baa373c8a30dcd 0x22ac38546eb8fb2 0x1c5644f87148e17 0xda200dc78f0035) (w 0x142c16643698012 0x1cae4f1898a859b 0x1b5a3a2ca030a95 0xf4236bc48f096e)))))))) (q (q (q (q (q (q (q (w 0xe545b6474b867e 0x1d8e4f686d88eb7 0xc3a3b4c39f07a9 0xe54582476b85f6) (w 0x1dbe1e185ce8edb 0x246c3bec2cb0625 0x25523c2c7ad0296 0x2ca23c7c5670ad2)) (q (w 0x1f3e15782ad01e6 0x200600580a715c1 0x2122401c9430d6d 0x271c23c481b8c62) (w 0x169c55e481f8c02 0x209e4f784e09047 0xf6c203891b0b7d 0x225e11383109057))) (q (q (w 0x28ca4c5c3b907a9 0x6d432149c78416 0x28763b184e093c7 0xc42582c8030625) (w 0x6cc1354b198d6e 0xc4c49d8602965f 0x172c113855f16db 0x7541354b7f8b9e)) (q (w 0x5c0068a149703 0x3dc2454b838026 0x2e1e005812e970b 0x164a4b0c25512c1) (w 0x2a7c4984b898e66 0x2d6e19c8b5a9717 0x2e362ec8a310db5 0x207a5c7c33f0799)))) (q (q (q (w 0x1c0c392481f81a6 0xd1c2a584db1723 0x200c1874b93872a 0x2e5634d83d69007) (w 0x2e661d08b978012 0x20fc4d84b9b87aa 0x34c23c49b19066 0x207e160881e973b)) (q (w 0x1cb25cfc5e10bb1 0x19043974ba18d96 0x1ca42b84ba38ae2 0x29dc37945718cd6) (w 0xd1c29484770b26 0x11ea5d2c429072a 0x4625d3c6f112fe 0xbec4014ba9807e))) (q (q (w 0x29aa5d6c82f1757 0x1eb4494891b0596 0x211429281490296 0x24a62868835153a) (w 0x2d0e1658bad1685 0x1f443d682cb1759 0x2eb642481450292 0x258a5d5cbab0fa1)) (q (w 0x2a74420835d0a5e 0x143425688351252 0x20fc19e883915e6 0x2eb442489b11066) (w 0x271e4e385ca9253 0x2eaa5d6c41f0911 0x184415a882f09f2 0x20fc19e84bf0bda))))) (q (q (q (q (w 0x200a27cc9291066 0x13e4596862705ea 0x14942f68611056a 0x20cc41f833d097e) (w 0x170227cc9291362 0x200e18986478c8e 0x183415a855f1236 0x101c42285ed0c22)) (q (w 0x14941ed84f9153a 0x20fc19e84bf1362 0x20e227cc9291066 0xc425d5c8350a1a) (w 0x183417d855f0c8e 0x1f4448d85ed105e 0x149420383db028a 0x2eac25f8a9d108a))) (q (q (w 0xcf44d8892909f2 0x200227cc833107e 0x1df43d64647815a 0x2e2a3bec14f1236) (w 0x1b043be87d105f6 0x103420588450c56 0x13e427d8525105e 0x28c437f477d9092)) (q (w 0x24a659084da9003 0x121a4d8c55f0b95 0x2e2e19f8b21883e 0x7d42d24baf89b6) (w 0x2e0a5d8c5990b26 0x8c1a94b83907e 0x1dc25dac91d1767 0x190436a477187ca)))) (q (q (q (w 0x2ed421780450046 0x2ed626d84df123a 0x107c5dbc0e50911 0x140419e4bb98bb2) (w 0x190c3a14bbb89fe 0x2efe58484e0977b 0x1eb40a6891b1319 0x147427484a90fa2)) (q (w 0x2ebc48e4bc18a36 0x2f0e0d68168975f 0x25e44a189a51781 0x10e25e0c84907ca) (w 0x2f162458487014e 0x51c3c34bc786b6 0x15525e4c51b07ce 0x2f243d64bcb8af2))) (q (q (w 0x21244bc89a50952 0x3ac0d24bc99602 0x13a40a087d0979b 0x2f2442484a90f5a) (w 0x53458a87ac979f 0x14741ed83e70f0e 0x24e44248979134a 0x1f4431587770d82)) (q (w 0x2f044228bc909d2 0xd6c2aa4787979e 0x2f26072848a9783 0x172a5e7c723067e) (w 0x17325e8c38106fa 0xf325e9c5cf070e 0x7c23d4bb39766 0xa042f44bd58692)))))) (q (q (q (q (q (w 0xf325ebc5fd0c06 0x19025ecc3ad0752 0x2f6e1e68049003e 0x15525eec2c902d1) (w 0xf843654bdf867e 0x1b1c38384f297c3 0x1c1e1f2894a89e7 0x176c2ec80990861)) (q (w 0x17041d985a297c7 0x122a2d1c5610b76 0xea42c94be5867e 0x1a5439f43a98766) (w 0x2f9e321872e8d2b 0x2fa618789a70a31 0x155a3c3c7871071 0x152a5f5c55d0702))) (q (q (w 0xd8c24549b19362 0x2fbe35b831297db 0x38607480e11429 0x11da50ac0a9055d) (w 0x8d40b44bf1868e 0x104420584f897e7 0xdf45e24bf58a4a 0xcd45e34bf7866a)) (q (w 0x2eb60648bac978f 0x2fca5fcc41f0bb9 0x251c18986cb0bca 0xb2c2b6856b148e) (w 0x1fc4418883d1692 0x1b043bb89391286 0x2d6c27c4b498c56 0x1b5a5adc7871076)))) (q (q (q (w 0x172c2af87771272 0x20ec29188490b4e 0x16d41894bf38f0e 0x123c5a482cb0dae) (w 0x1ddc49c84b70f5a 0x211436bc62b0d82 0xe943be8b5b17e6 0x211c3c3883b09f2)) (q (w 0x2d0c3d6477d9092 0x20ec4248bf5098e 0x5243c244c78f0e 0x131c422862b0d82) (w 0x1df442487871076 0x137c092882e898f 0x138c1ca89790e06 0x131c41c84fd0fa2))) (q (q (w 0x131e42187871076 0xc3a3bec6430ec1 0x17843074785856a 0x19b433e81e08f0f) (w 0x19b607a8bec83c3 0x1f4233ecba10ae5 0xcc0d24b438286 0x9ba5a4c5570aaa)) (q (w 0x2d6e15982b1050e 0x18425f9c0f30346 0xc4a5fac2b5091e 0x113c4b24bfb856a) (w 0x2ffe2c0833c97fb 0x300625c84af0679 0x2f02601c57d0aa9 0xdfc5aa4bc18afa))))) (q (q (q (q (w 0x1b045fd4c058aaa 0x132c261833c97f7 0x115c1df89228997 0x19f60da867c9247) (w 0x301e2dd85bf06f2 0xbc0de82a90349 0x183a604c48b0ab2 0x1b3a605c5ef05a6)) (q (w 0x19ec0ef4c0d8882 0x28c42ec4c0f8c7a 0x157c2aa4c118eee 0x30565a78b829827) (w 0x305e19a833909f1 0x2d0260cc0c916c9 0x190260dc3b70772 0x1b3c60ec045024e))) (q (q (w 0x8c214834109c2 0xc0c1828b82983f 0x189c2f68bc49843 0x20bc60f88371842) (w 0x138c27284e90fa2 0x211c3f88831107a 0xdc45da4c1f867e 0x307c3b687710852)) (q (w 0x24742dd859b0b3a 0x15dc2bf884507ca 0x131c3f888310a86 0x1d1c2af883b072a) (w 0x25e438186df1286 0x2ed642388391086 0x2efc0ee842f0c81 0x139c27286cf105e)))) (q (q (q (w 0x16643f88831107a 0x2efc590876c977f 0xd1c1a58343106e 0x2104294854b067e) (w 0x1c845188733176a 0x25e43bb87750e06 0x20e44218395108e 0x30525dac55f1076)) (q (w 0xdcc33e4c158b52 0xf9448e85bf0b76 0x20f42cd8c15108a 0x19f62a185f31062) (w 0x172c2aa83db171d 0x307c0de8558971f 0x2e3c422891d067e 0x183430985ef0cfa))) (q (q (w 0xc3a2acc4e509ce 0x178415a85db05ce 0x1664417860d0c26 0x1ccc2ac88410a52) (w 0x1d1c36f87031462 0x25e43bb87750d6e 0x20cc29788471286 0x20ec41c8843072a)) (q (w 0x21122accbb5098e 0x19f45d78b8f971e 0x20dc5e3833d074a 0x1b7c3818429084a) (w 0x250c4bc876d0e8e 0x20cc2978847107e 0x20ec41c8843072a 0x18342f785ed0ab2))))))) (q (q (q (q (q (q (w 0x20ba33ec4c7176a 0x18342f085db05d6 0x28c439984df0b32 0x25e43bb87750e06) (w 0x156433e88410a52 0xe5442384c7176a 0x20da2acc8391086 0x19f619f8347178a)) (q (w 0x1704292840d1235 0x20fc4d984f91392 0x250c3a385591066 0x157c2bb857d108a) (w 0x2f7c1e64baf898e 0x10a43b684e31392 0x2ebc42389790dbe 0x210c41c83950ab2))) (q (q (w 0x2d025dac8330a5e 0x30244d9833f128a 0x1b7c5da8837178e 0x20cc297883f12f2) (w 0x184c41c8843072a 0x25162638559175e 0x7d45ae86950b49 0x16641bb83af0b66)) (q (w 0x1ccc1e6854b0b26 0x1ddc3ba86df0e42 0x2104294867d12f2 0xe542ac8c17128a) (w 0x131c2f9883d1086 0x189a2acc8471072 0x166c3e8867d9842 0x1dc42dd84e309d2)))) (q (q (q (w 0x250c422874707ca 0x157c30285770afe 0x131c2ac848f1072 0x24742d68b8e8d2b) (w 0x15545a9833f1706 0x20fc4198c011816 0x1b7c34a8559098e 0xf1c602477192f2)) (q (w 0x20cc29786950ab2 0x2e3e1ed85d0928b 0x6ec48e83cd108a 0x15542ab8b49067e) (w 0x25e436f89450ee2 0x1a5634a88330a5e 0x20e434a83951085 0x10a45f846959076))) (q (q (w 0x1c3428c883a8ee3 0x156448ec48f1286 0xd2c1a18bbe928b 0x2efa5d7c529072a) (w 0xf342a883e10042 0xe542948945175e 0x1c8451887331086 0x1ddc3ba86df0e06)) (q (w 0x20ec34a884112f2 0x1dc234ac8471072 0x13ac36249458ef6 0xd040a287d10246) (w 0x11e423b84e1019a 0x25e437a870317aa 0x10a442183950eda 0x13241d288370f5a))))) (q (q (q (q (w 0x123c34a8ac5096a 0x20cc42388390ab2 0x1fc4418883d107e 0x2d3c5a444c7898e) (w 0x1a563c282ae8ab3 0x2d0a5d7c38f0e95 0x1bc44c04b43824a 0x1da419e49818dfe)) (q (w 0x2ce62638b38976b 0xd425eac35d0aa9 0x19041ce86d50652 0x1374013804d011e) (w 0xe7623c847709b6 0x21045efc5290a95 0xf4432c8bf1867e 0x2dc45f884869813))) (q (q (w 0x19ac3464bf1883e 0x17b456a423d847a 0xe3c5f884da8d1b 0x7b43214bf19812) (w 0x158c16a86cf1706 0x9741318845105a 0x20f430b882f0b96 0x17bc2af87f11062)) (q (w 0xcf40d88425074a 0xd542a885d90bb6 0x21045e28529067e 0x184c5ea85e10bda) (w 0x14bc5f8855f0c1a 0x20d441f88331086 0x1c844bc8703098e 0x2e0e42387771462)))) (q (q (q (w 0x20b2346c3350d19 0xe3c1ec4bf1831a 0x3056229833c9813 0x24745c183db16d1) (w 0xd342a54b839076 0x25430686390abe 0x14a42ec85df0bc2 0x177c13d85ea983f)) (q (w 0x17b419e4c238bb2 0xfec5ab8401184b 0x308c2c68c07108a 0x2ce41ed8c1f1082) (w 0xe4c4ef832b0eba 0x20f441f88331086 0x131c41a87f11062 0x1d1c24884950be6))) (q (q (w 0x1ddc51887211286 0x1374026838f1602 0x10a44bc870309b6 0x20ec5c18837108e) (w 0x12645ce491d923a 0x184c16b85589673 0x2e7611c86429707 0x190248ec91d1071)) (q (w 0x177c416804304ca 0x107c07587f30daa 0xa4243848b069e 0x152c2a6833f06e2) (w 0x1b5641b87f11062 0x290a3f9c97f0a95 0x178430a482d808a 0x11dc0138350980f)))))) (q (q (q (q (q (w 0x10a41ce435188f2 0xcd41aa8bc4873b 0x122c07087ac983f 0x20d2070c48f0952) (w 0x2c72613c4c713e6 0x107c0d28c2981ee 0xe3c1d084db0012 0x145c38686fb07b2)) (q (w 0x20e42ae81c11076 0xd744b183fb07b6 0x2f546138387123a 0x20fc26388350a5e) (w 0x245e64c279066 0x12a4070848b0f5a 0x70461380e1891e 0x20ec1ae8bd50aba))) (q (q (w 0x20cc297891d1092 0x136a5e6c4c7106a 0xf54214838f1302 0x260641c84c7106a) (w 0x1bec23b895f09b5 0xf6c28b870d0dda 0x20d441c84291302 0x28ac4238837098e)) (q (w 0x257e48e883b179a 0x19c401486d3069d 0xfc41f585e30a9a 0x21143918b610ac2) (w 0x21042638831107a 0x164a4c0c7770e42 0x2af45e6c59b163e 0x309e41f83d706aa)))) (q (q (q (w 0x131c41a85171302 0x1ccc4a1870d0a52 0x118c42488410eea 0x21042948bce9303) (w 0x12a43d6848f108e 0x131c41a8981184e 0x21043ba87330a52 0x2ee24c0c8471092)) (q (w 0x12a43d686d50bea 0x26041ed8517091e 0x1c3429484c708c6 0x1ddc51887211286) (w 0x1b5642388491082 0x167c2de81ef0b29 0x153436581af02d2 0xfac2f185e50c06))) (q (q (w 0x21145b0856107e2 0x14a43f88831107a 0x1c844a187650e8e 0x21043ba87330eee) (w 0xe9c02786c49303 0x172c2cd85930b2a 0x10b4012855f0ace 0x11dc23d854b0846)) (q (w 0x26045b1833f0aa2 0x20dc515851707b6 0x1fc4418883d0daa 0x1c3429484c7106a) (w 0x1c844bc86f51286 0x21043ba87330eee 0x145e42388431092 0x145a369c6710da5))))) (q (q (q (q (w 0x145e48e883b12be 0x2e72281c3350a05 0x6142a646d5846a 0x9d413547f18ad2) (w 0x24761c083d684d7 0x172a4afc3b91565 0xfec2bb86590776 0x2ace1dd83d48cb3)) (q (w 0x17425b0c3fb14b9 0xee45654b638386 0x1bb437d839c9597 0x1d7a1cec5190e1a) (w 0x125c28e4b9d8d96 0x2f3e2bb8bd49773 0x2f542ae857b01c1 0xcfc4b940e186ba))) (q (q (w 0x2f3c0708848984f 0x2f3e0ee859881c3 0x250c38689730a39 0x10e2615c4c7106a) (w 0xd746154c2d889e 0x30ae26388351076 0xd7424580a716e1 0x30ae6158836985f)) (q (w 0x30c605580a31639 0x16cc2a680290a95 0x308c2698593177e 0x1c0c42085291302) (w 0x1dd4525873312f2 0x1b2c3af87770e42 0x20c441e884507e2 0x145c41d84e709ca)))) (q (q (q (w 0x250c386851d1086 0x2f342e549819076 0xf5c19f854b0abe 0x1ccc390851d07b6) (w 0x250c3ba87770e1a 0x21044c088430a52 0x20ec41c88471856 0x18424c0c4c7106a)) (q (w 0x70401781a50552 0x2f14245845312c6 0x2f1c2ae855501c2 0x123c41f835d16e2) (w 0x2efc07b8bf081c3 0x176420f84d30912 0x157c1bc860d0bc2 0x1c8c2a585511092))) (q (q (w 0x14a424785171076 0x292c39989790e06 0x21043bb87210eea 0x15845908c228e47) (w 0x1d7c1a780290a9a 0xdc44ef86cb0d02 0x20f44228723067e 0x145c27284e71062)) (q (w 0x123c26388371076 0x1c843ba8a4b0a52 0x19f2391c8410eee 0x19f62f68afd165a) (w 0x21242548bc90f59 0xfec200833d0cfa 0x138c41f883307ae 0x123c41c84e90fa2))))))))) (q (q (q (q (q (q (q (q (w 0x17642698bb08cfb 0x1cb43a08b5d0bea 0xcfc2a583790d96 0x1c8439185b10cfa) (w 0x1dd43bb87331496 0x14bc07088410a52 0x20cc41b89811086 0x131c41a8831107a)) (q (w 0x20e442384e509ce 0x258a070c83b0a2e 0x11da269c5550712 0x1bd428e867d984e) (w 0x20d44a189790e1a 0x384214883b098e 0x184a391c839108e 0x246a16dc57f05b6))) (q (q (w 0x1634270882f1686 0x292c2dd85c11846 0x25e43ba87470e06 0x145c27288451286) (w 0x15dc2af88431076 0x211c419852f1706 0x1dd45258c228b1b 0x163442088430a52)) (q (w 0x126436587ad0ebe 0x144c24b8a2b092a 0x118c2148723091e 0x20e427384e501c2) (w 0x145c41d8831107a 0xd5c60140e1908e 0x16361ed894a8a2f 0xc4a391c3c10679)))) (q (q (q (w 0x1adc28e86030b72 0x1ddc4a189a51272 0x1c4c2e047ad92f2 0x11e2389c3f7130e) (w 0x10a423b491b8852 0x256e4ad86029303 0x28ae26d89ef08f9 0xf5c19f877b1301)) (q (w 0x1abc1784b21906e 0x305c4dc8b208d5f 0x131c41a8833107e 0x123c07084b501c2) (w 0x52436b84ce9643 0x305c27c83a51092 0x2b6c590884501c2 0x20d40708c171372))) (q (q (w 0x20e4419883f098e 0x95415646d7908e 0x2d0e17a89309643 0x172c11386050c4e) (w 0x2b144d985a70b9e 0x20fc60b89b9098a 0x131c41a80e11066 0x305c4dc89f296bb)) (q (w 0x189a5c1c833107e 0x9340bb82070be2 0x7145c184cf02a6 0x169c2e785cb157a) (w 0x305c4dc84f91366 0x20d40708833107e 0x1b5c56d8b5d098e 0x20d40708c171372))))) (q (q (q (q (w 0x13e6419883f098e 0x9ec13486930d9d 0x177c2a88447053a 0x14a409283930bb2) (w 0x210426e84db011e 0x1c84518898108fa 0xcfc1ab86f50e06 0x210c1eb89790eee)) (q (w 0x20f460f88370852 0xdb427188391062 0x13f43e888471366 0x305c4dc84f90a4a) (w 0x131c41a8833107e 0x188c30640e181c2 0x131e2c085cb053b 0x183227cc5251366))) (q (q (w 0x17bc3084693923a 0x20f622c860e8daf 0xb3248ec6371075 0x382166c0d3024a) (w 0x1d125aec8450c6a 0x210c1a387710a52 0x172c2af85771082 0x12d42d38837108e)) (q (w 0x20fc419848f158a 0x20e441f883309f2 0x38440d891d106a 0x2dec1b344f996ba) (w 0x3dc219848b04de 0x28743ad4745966e 0xb743a288370852 0xa3c1ca81250292)))) (q (q (q (w 0x1f444f88843105e 0x170c2c186271842 0x104442383db106a 0x17b45ab884109ee) (w 0x183441f883315ce 0x20fc4198ae70bda 0x2d7427c85231036 0x13e6070891d1072)) (q (w 0x172a3a2c64b05e1 0x152a1e1c33d0786 0x18dc07047d194c6 0x189c1038b3a905f) (w 0x173c2e581c50c0a 0xfe431a88450b4e 0x20cc2628ac51366 0x20ec27c80e1107e))) (q (q (w 0x2476070881b105e 0x26cc31a84c71089 0x24742928833107e 0x206c417883b01c2) (w 0x18d442244c781c2 0x13e407084c7080a 0x1552070c82f1076 0x99c31c44c78aee)) (q (w 0x206e31f875e89f3 0x9ba417c6050b95 0x20ce15682b101da 0x20fe1c481c50b15) (w 0x1372036c3bd00d9 0x29c0af4845824a 0x3d409f491d805e 0x298e1af848a943b)))))) (q (q (q (q (q (w 0x19ee31e867b03c5 0x2e259dc1430f11 0x414224827f011a 0x4d426e81b303f2) (w 0x1bec1878311026e 0x1c5c38686c10cd2 0x112433a408d85f6 0x4d40d981f90762)) (q (w 0x4ac3fb40b9826e 0x7e61658864820b 0x274c25480e50f5d 0x88213fc51110ca) (w 0x112617883b1839e 0xd7c245844f12cd 0x4b408246759586 0x12a41658be8820b))) (q (q (w 0x8a4115863c8df7 0x2dee1d785a496bb 0x2e0e17b82c3061d 0x2ec6114822b02d1) (w 0x2c664a182fb1631 0x216c00b80130fed 0x2f261648642977f 0x2efa5e6c4e91355)) (q (w 0x91c1104bbf801a 0x37606e813e97d3 0x2fc653f81a90449 0x300e1118a550449) (w 0x88a610c3a107a9 0x65c2ab4c27848e 0xede1db83a09857 0x209e21488270ee1)))) (q (q (q (w 0x27be27089ef08ed 0x2efa5cecb9d17ad 0x15845b64bbf90b6 0x25342a74b6d845e) (w 0x253616585610c06 0x8725ebc1c10351 0x81c2e74c33832e 0x276c25e87bc986b)) (q (w 0x255c4d84c378576 0x1cd4390854c9363 0x30ee13185da9873 0x176223fc47f12cd) (w 0x25ac5da47538ea6 0x121c48e848a976b 0x5c41208a20923b 0x30e60bf8c38987b))) (q (q (w 0x29d261fca590621 0x29d617d86290576 0xc4a4e1c2bb1385 0x30b42454c41938a) (w 0x31161af8ac31887 0x58a623c0f51025 0xbc6014c49814a 0x5c40f4402f8012)) (q (w 0x312e6018bf10352 0xf5a626cbf100ae 0x313e1ec83b7876e 0x314608b893502a9) (w 0x1d945328a8511d5 0x23b429485511256 0xf3c6288c0111de 0xcfc0bf888f11ca))))) (q (q (q (q (w 0x262451f835d152e 0x314e2478117056a 0x55400b823f010d 0xce41de84d105a6) (w 0xb462983d50742 0x6541578489022e 0x313409580a90156 0xd7c1ae835502be)) (q (w 0x28fc44788e5189e 0xb6474813f1312 0x183a268c2d702a9 0x24b426882af1446) (w 0x89c47585870e3a 0x2fc168811898a7 0x55400984b118ab 0xfc629896b0482))) (q (q (w 0xd7404281a9152e 0xf641108a7f067e 0x16402b83db1332 0x24008812d159a) (w 0x28fc472817f005a 0x300a016c13f1312 0xb4258c22500ae 0x2ff4245402d827e)) (q (w 0xf645fec3d712d7 0x23b2561c35f1586 0x1adc34b82a104c6 0x88c11382bb0626) (w 0x3943de80c90c52 0xb44c480f710ae 0x2ad44764c5390e2 0xf6419f835d152e)))) (q (q (q (w 0x89c110805b11d2 0x1a5c4ab86b70626 0x18a415d82a30d3a 0x215c07287bd0192) (w 0x2624077881301ee 0x5fc51f802d005e 0x2714187402d98a6 0x18a4017c2fb0576)) (q (w 0x12241bf8366938b 0x7c45214ab5891a 0x270e31489c298a7 0x89262bc19f0561) (w 0x2b0a62cc16102be 0x21c0aa4ac381ea 0xabc1de81170706 0xf3c62583a114aa))) (q (q (w 0x253416988e08707 0x91c11f88dd002e 0xabc08b81550f76 0x29fc5f8822102fe) (w 0xcfc2478383044a 0x2ac54b848d0912 0x203c618812b0152 0x2b0c09f862900b2)) (q (w 0x141446b85071182 0x23721c1ca3f005a 0x18a40aa894d0812 0xf644c7833f07aa) (w 0x1224247812b0706 0x230451f813f0156 0xb428287bb0a0e 0x45c6288c0111c2))))))) (q (q (q (q (q (q (w 0x2b7415982af02fe 0x4ac05480ab0912 0x2b0c1c1880f027e 0x141446b85071182) (w 0xd746268a3f005a 0x235c561838307b2 0x14144608a3f027e 0x5521dec02d0a0e)) (q (w 0x158438e43cf810a 0x12f41fd88e111ba 0xcfc56e83cf0976 0xf6409683db131e) (w 0x141446b85071182 0x89c112817f005a 0x4fc1de80570442 0xf3e51f838307aa))) (q (q (w 0x9bc145811902a9 0x8940968011054e 0x21401f835d17e2 0xf641aa83d50442) (w 0x29fc46b8ac30706 0x28fc09f83bd00ae 0x141c28288c1079e 0x158446e43cf805a)) (q (w 0x4c49582410a9e 0x238418982d10d6e 0xabc15a84d102aa 0x5fc1138085079e) (w 0x89453f8bf10442 0xd741de812d00ae 0xf641ea833f131e 0x2b0c314813f0706)))) (q (q (q (w 0x141446b85071182 0x6a21c1ca3f005a 0x8840de805b155e 0x16c5f843bd8446) (w 0xf3e1eb83d506ba 0x237a268c5c90c19 0x1eec06489c304c6 0x3dc437885501ca)) (q (w 0x141c28288c10706 0x310238ec227005a 0x14a446f4c418576 0xa8c34e89570aa2) (w 0x3943dd80c90576 0xcfc46d817f10aa 0x88402d83d9131e 0x2b0c407871d0446))) (q (q (w 0x3dc0778a3f11ae 0x141c28288c10706 0x7040d2402d805a 0x2af20d2c5550aba) (w 0x76410c43839566 0x312e17d83108e3b 0x1e5a61bcc3710ad 0x8bc11688eb0812)) (q (w 0x3026604859898a3 0xbba4e2c0d31389 0x3bc3d549e993d2 0xd742ae4c5b8f72) (w 0x317e1ae81a498bb 0x141441c8a5111b5 0x9bc1574c61805a 0x2d6c0d38173037a))))) (q (q (q (q (w 0xd74630885518c7 0x118c1ec833f131e 0x141443780590236 0x237c016813d12a6) (w 0x294442b4c618a0a 0x4f408d88ed18c6 0x3196438802d1076 0x319e0c581831485)) (q (w 0xf6419f8c6511d1 0x1646308aaf152e 0x29444764c6192a6 0x23a4016883b152e) (w 0xb4570811b10ae 0x319609e848d067e 0x215454c8a5111bd 0xcfc63285051072))) (q (q (w 0x2ac54b8ae1091a 0x31846188a930152 0x294609e811b005a 0x29444f389bf0ce9) (w 0x14a42ec4675827a 0x2a6613185dc94a3 0x240a618c675027d 0x1b4c1a74c61944a)) (q (w 0x8bc62046d3862e 0x1072634c18918cb 0x141442a4c6b877e 0x19d43478c6d90ae) (w 0x31c652585dc98df 0x31a2639c68b0431 0x31a63148c6f0192 0x31be3de85050f75)))) (q (q (q (w 0x20e641d85051071 0x3940168c6f18d2 0x31a6131829e9077 0x20ee33a883b027d) (w 0x14ec29e8bd511e5 0x2df61178b7c98eb 0x1a3c07a852f0349 0xc84016835d0cea)) (q (w 0x31de41d8a97155e 0x2c7241cc02d1071 0x2abc1eb8c7712d6 0x20ec63a8a9706ba) (w 0x2abc5fe8b1c9077 0x113c23f496b86ba 0x23ac28288dc88ff 0x1a0e341821897fb))) (q (q (w 0x31de476850511bd 0x27664ec850511c1 0x541eb899514b9 0xd741aa8bb4932b) (w 0x290a4cac015132a 0xa8a52ec31d0a66 0x153c39386a10576 0xcfc1ae8a970312)) (q (w 0x20e433a868f18da 0x30c40728c6f0192 0x14a453d4bb58abe 0x98c54b82f505da) (w 0x31dc0ec81a50c4e 0x114c2288a9b0a5e 0xf5c243838f0b86 0x31b40168bb507b2)))))) (q (q (q (q (q (w 0x5441c86750d1e 0x3d40778953132a 0x26fc41d8bfd1862 0x184c4ec4a7b9526) (w 0x23ba4ecc2b50582 0x30225dac8e10a0a 0x1544549833f03b2 0x31dc5ea8a970a52)) (q (w 0x254c00a88390a5e 0x2a6c61880f501de 0x2a5c1ae855a9527 0x2a6e41c817f0312) (w 0x2a4a604c52f18bd 0xa8c34e8a7712ae 0x29ec4ec80c91536 0x30c463680e518de))) (q (q (w 0x2a4a4ecc6750d1e 0x29dc3b286030abe 0xa8c34e869712ae 0x32441c86290312) (w 0x12bc5da82c1091e 0x39463789bf132a 0x254c33a868f18da 0x30c44ec80f501de)) (q (w 0x2a5a160c83b17fa 0x1a3c01682c11812 0x3bc4a980150cea 0x23ea016cc3101ea) (w 0xb0629e853f0b96 0x172c5e883890915 0xe241c0848a8ceb 0x20ee0a087da9073)))) (q (q (q (w 0x28fa4a9c0770f2d 0xa3c16e402d805a 0x2f924cac61115fa 0x26644fa49bf891e) (w 0x3cc07689a29333 0x2400880fa93b3 0x29ee4ec813e947f 0x864176817f1641)) (q (w 0x2a5e345864b1527 0xac415680f31891 0x2c8605a810e9537 0x155a1acc359150d) (w 0x5fc10c4a878aee 0xf64200869a976b 0xb44c44bfd87aa 0x26261ed8b12805b))) (q (q (w 0x2c4e31480d31881 0x142c46f826315d9 0x52457a80d31386 0x52c3ca822d005a) (w 0xaba4e1c50b005a 0x30c60768c099556 0x2aa4636c145025d 0x215454d8c31101e)) (q (w 0x142c445802d1386 0x76429485949387 0x3cc0768ade9553 0x29d61318a7498df) (w 0x5fc5264c7791be 0x31ee2f6860c98f3 0x101457b85c10abe 0xad418986bd1452))))) (q (q (q (q (w 0x1e5411683db1386 0x222c4dc86290296 0x26f44da802d0a16 0x31fe1dc83a098fb) (w 0x26d463e852507aa 0x7645764c7d805a 0x32060bf821911b6 0xaca641c1d911b5)) (q (w 0x215409f80a91902 0x1bc01c80c901a6 0x1f7c444880d11aa 0x25040a48af5028a) (w 0xc4c35d86610d6e 0x18a40a58795045a 0xe9424789c3056a 0x26f40168c7d158a))) (q (q (w 0x4fa640c50b1116 0x235401c80c9025e 0x142c3ef8889101a 0x2b141d28c8100de) (w 0x222c4de8c7d091e 0x19840a48af5028a 0x1e5411683130d76 0xad4314850b0296)) (q (w 0x174263ec02d1386 0x155a4e3c405138e 0x2bb2640c88b0a5e 0x9cc31c863d03a2) (w 0xb94044806f00e6 0x5fc0de8adf0432 0x2bc4640856d0346 0x157c4e38af716da)))) (q (q (q (w 0x2384170849d0c06 0x1aec4a0893918fa 0x2bd411683130d6e 0xad40a581490f2a) (w 0x26d401686291386 0x142c444880d11aa 0x320c17842e18426 0x168431e49c38236)) (q (w 0x2d405885bf0c72 0x43408583ef006a 0x270a56fc6290072 0x32409f8aed05f6) (w 0x238424e856d15be 0x10c444880d11aa 0x2bd40a287df05c2 0x198435b894f0292))) (q (q (w 0xc4c35e8a290d76 0x1e541168629056a 0x270e016850b0296 0x7b41bd8b2102d1) (w 0xb5439780130ae6 0x2154320863f05a6 0x2b7c06980cd01a2 0x142c444880d11aa)) (q (w 0xdee2f982b50086 0x1b3c03083ef0105 0x2c40688b218c82 0x15bc087810d016e) (w 0x203446a837b0372 0xad4021850b1112 0x2c40398b20821f 0x4e2084c1b90212)))))))) (q (q (q (q (q (q (q (w 0x1684081866b05fa 0xfbc2df80830766 0x15cc394867100c2 0x124c24d846d0212) (w 0x150c4e185f3021e 0x222440688d5137a 0x5143ef82e10086 0x1ae4332814915ea)) (q (w 0x195451486bb0cc2 0x18a415a83130d7a 0x142c0a58795045a 0xffc34d4061805a) (w 0x40e01683d507b2 0x74c02f859f03fd 0x43e116810985fe 0x13141cf869b07a5))) (q (q (w 0x244de802d158a 0x1f409c41b9936a 0x199432180b505fa 0x8b431483130d72) (w 0x11342388ade80fb 0x1f436780b70926 0x183429285e109c6 0x16fc41583ef0372)) (q (w 0x222c444880d11aa 0x52457a80430426 0x1af451486bb0cc2 0x26d417088db021e) (w 0x8b431483130d72 0x5143ef814b0f2a 0xe203ec50b005a 0x6e205bc47108ca)))) (q (q (q (w 0x29442f0860d0a46 0x1f42ce80b711be 0x15942b188e111b6 0x23540308af10ac2) (w 0x10c4458889101a 0x2bd40a287df05c2 0x198435b87510292 0x18a415a83130d76)) (q (w 0x2bdc2858795045a 0x26d4109814b138e 0x11ac01c4061805a 0x14a446d407d88ea) (w 0x180c47040b78a96 0x26cc292848f158a 0xf5c1ea8357073e 0x222c4de802d0c52))) (q (q (w 0x2dc46f410f936a 0x1f40878af1016f 0x1842e083db07de 0x203446a89c715ee) (w 0xb8402182131112 0x2bd40a287df136a 0x24e435b892b0292 0x1af451486bb0cc2)) (q (w 0x8b431482b50626 0xb4285814b0f2a 0x167403e80b680c3 0x203446a807d8b7a) (w 0x5143ef80431112 0x1adc495814915ea 0x1af451486bb0cc2 0x8b431482b50626))))) (q (q (q (q (w 0x157c016814b0f2a 0xb8428588db00c2 0xf5c1c08b96816f 0x150c05b8af7080a) (w 0x1844da82e1005a 0x4e63148aa0816f 0x15dc57b8b6b021d 0x2bc409c88e1021f)) (q (w 0x28a4030855f016e 0xc4c35d86bd1272 0x2bd41708629056a 0x52c3ca822d0292) (w 0x43a030c02d0a16 0x1f205bc55f0c52 0x222440688d50c52 0x2e5203ec0430a16))) (q (q (w 0x2bdc087c4050b02 0x2dc57888db00fa 0x1984514813911c2 0x1aec35e892b1272) (w 0x2431483130d6e 0x5143ef89b505c2 0x1e54116814915ea 0x157c016850b0296)) (q (w 0x2de087802c80fb 0x4a087c3810d35 0x188c31285ef0422 0x16c02a833d0b0a) (w 0x184422e83d3073e 0x26d44de81b90a4a 0x6e6004810f005a 0x7fe4dc85230d19)))) (q (q (q (w 0x26f405b824f0372 0x52c4da80091116 0x17b430840b7805a 0x222c4dc85230373) (w 0x11742924211805a 0xe7c19e8ac50c22 0x2dc2be821107aa 0x26f403e82cb11c2)) (q (w 0x26d417082131116 0xb4285814915ea 0x1da4562407d80c2 0x26f401686130a46) (w 0x26d4170850b1116 0x2e8a05bc07d00c2 0x2b7c19480b1006a 0xdc01c810b021a))) (q (q (w 0x23542a18acd1492 0x10c2858889101a 0x74c52e4037893a 0xd454a85970b26) (w 0x42c08680b50162 0x40c566838f1492 0x15842b488db15ee 0x24406803715e2)) (q (w 0x1f7c4da82e10086 0x1cc424e807d028a 0x1af451486610d6e 0xc4c35d89390272) (w 0x52c3ca822d0c52 0x142c05b88e10596 0xd6016814915ea 0x189c157828904dd)))))) (q (q (q (q (q (w 0x166c06480d310aa 0x2bdc2b6882b15be 0x178401a84050a42 0x198451481390c02) (w 0xc4c35d86bd1272 0x2dc470849d0596 0x1e5457a822d00c2 0x5140a581490fbe)) (q (w 0x203446a802d0c52 0x44109850b1112 0xd64da82e10086 0x2bb201bc37f0d35) (w 0x142c0a287df18ee 0x26ec016814915ea 0x1ada030c0c918de 0x2714187817f0c9a))) (q (q (w 0x2bb415d862905f6 0x52457a81450fbe 0x18409f811b005a 0x1f601a8af30a16) (w 0x2bb417d86290d29 0x215409780a90fbe 0x4fc016814500fa 0xe82058c50b00c2)) (q (w 0x8940cf869b0666 0x1adc4a782f1039e 0x4bc17d800b0162 0x46c03e885515da) (w 0x5143ef8061027e 0x2bcc1eb83d5005a 0x1862858035136a 0x2f4424e894d15ed)))) (q (q (q (w 0x1494309861d11c2 0xda4578810f06fe 0x28fc0bf82a9033e 0x16402d813f044a) (w 0xf5c19f80610012 0xd4579862907aa 0x52457a850b136a 0x24ec5324061805a)) (q (w 0x18a4165849d0626 0x1f434688e080fb 0x2c4c42a819f15e2 0x2bd401a8af302fe) (w 0x222c4dc85230292 0x101457b823b137a 0x52c3ca89b500c2 0x184a03ec02d0a16))) (q (q (w 0x94c0e281c30a46 0x10140a582250402 0x1f4111802d00c2 0x2c601a89b515e6) (w 0x17842cd83070c4d 0x24e451486010b7e 0x127418986bb0d7a 0x5cc05888e10596)) (q (w 0x894111820104a6 0x148457b823b00fa 0x2bd403083db080a 0x5140a581490f2a) (w 0x18a4285803515e6 0x290a01ac9b5005a 0x176a02ec05d00be 0x16042e5405f8a52))))) (q (q (q (q (w 0x1f603b87a080c3 0xfa42e040b19176 0x18cc1f28710816b 0x40e03b8b3a816f) (w 0x18aa086c6331645 0x18fc33f4139951a 0x3436841df83be 0x1fea108c8ff0026)) (q (w 0xb8643a8013001a 0x340b0815f0439 0xb82194c17d0026 0x5c19442e1802e) (w 0xdee22884388653 0x1572226cbeb06c9 0x16a461e445d867e 0x70c0de822288cb))) (q (q (w 0xf9c1fb88ba88d7 0x1fbc25487a688db 0x238425487ba88e3 0x15be57385d088eb) (w 0x1f522c2c07710d5 0xe22d0c87109d2 0xe541e64039819e 0x193657e82dc8c4b)) (q (w 0x55232ac0f7142d 0x1dc45746658276 0x14a442e46958f2a 0x1cc60d082228e23) (w 0x103620684130679 0x183c30883891471 0x1da619c84188827 0x8bc415c5610b79)))) (q (q (q (w 0x11dc4e583cc9277 0x26ee2bb85cc929b 0x14924dec2030441 0xa3c30749c395ce) (w 0x137a4e2c5ef0c4e 0x105419e49c7872a 0x24de1138936882b 0xd9a3a9c7530a95)) (q (w 0x272e21c8bc50016 0x724521c3890b15 0x7642ca4a5d8c16 0x2a562bf8556951b) (w 0xf5240fc49d103d 0xc143134aa1880e 0x26cc54e4adf9776 0x18dc15d8b0495db))) (q (q (w 0x14a44ac877895e3 0x28ae2148a2a92b3 0x2a6a579c3870b15 0x12743de4af582be) (w 0x12644774af7892e 0x1ee257bcaf70f96 0x9ba589c8c30952 0x2c8e1468b21815a)) (q (w 0xe1c2c385c90441 0xcd419c841a9677 0x2bdc58988d096d7 0x1edc24c88ac95ef) (w 0x2e8e14682ac9627 0x2cda637ca171345 0x1f1263bc4870702 0x23b263ec8e90932))))))) (q (q (q (q (q (q (w 0x189a640c7c90932 0x320e19c84f70b5e 0x714642c1c10445 0x43c59d83d6990f) (w 0xccc1d089249677 0x121c1c086129913 0x123c3098af69917 0x14f4266860c991b)) (q (w 0x323e19b85410676 0x32460af8add100d 0x324e43083e510a1 0x325619983390999) (w 0xd2297c3250a5d 0x82c38c403588c6 0xdee055837a8e33 0x28e2036c05500d9))) (q (q (w 0x3dc4ec4a398a7a 0x257e190895e93b3 0x182565c3231595 0x142c48d4c978802) (w 0x11960bc84649237 0x2fda3adc50d0eb5 0x14343b84bf7870a 0x2b6e1c28ada8ee3)) (q (w 0x29ea05bc509016d 0x18cc59e4a7b8d1e 0x24ee316893a967b 0x322a64cc637061d) (w 0x141c5874c8b8972 0x1a3619d868c961f 0x25125f9c00b17e5 0x241de49458a1a)))) (q (q (q (w 0xf3e00483ce877b 0x11fa0efc15903bd 0x2894209447f8646 0x2b7e0bc8ade8827) (w 0x2c5a4aec62d12b9 0x5e458d4b178a1a 0x209e28688269637 0x27ba37dc62f0df5)) (q (w 0x55c63349ef8a16 0x1e3e29a878e98cf 0x2c024a6c50f1299 0x27f43954c9b8c6e) (w 0x27f62878b928e57 0x2c525bfc63116fd 0x14141ce4b158c62 0x141e2838b38873b))) (q (q (w 0x307a4c0c50b1301 0x142459e4b398972 0x2c3e31b8b0e967b 0x2df25c9c1791879) (w 0x14343b64b7d8c6a 0x142e2858a2a8edb 0x3192287c50f1749 0x18d45b64a2b8c6a)) (q (w 0x2cee53f8b3a96db 0x2322d1c62d0b45 0x8142d7408d824a 0xb8643a82e0974b) (w 0x255261ec19d16b5 0x14a42a64c6583fa 0x2e1e0048b86993b 0x2f5a64fc59d12a9))))) (q (q (q (q (w 0x63a5ebc0330aa6 0xf9c3ed4ca18052 0x8140f44ca38f02 0x6541944ca580b6) (w 0x7a411043298446 0x32a61a3854e994f 0x88a655c0ed15fd 0x2a41374cad82fe)) (q (w 0x9bc00581a6995f 0x14f429f85cc9963 0x32d61b3848a9967 0x32de0cf81951441) (w 0x4ac09f4cb98446 0xabc1468cae9977 0x322434d4caf827e 0x18ea65fcc4f197b))) (q (q (w 0x2fac2c54cc180b6 0x106c2924cc38aae 0x331619a833908a2 0x15ca663c679031d) (w 0x15dc3074cc997ce 0x2a6c0ce815e9997 0x3b40798c58999b 0x1e5c1f488b0999f)) (q (w 0x24242b0891699a3 0x4c00b8c5899a7 0x4c00b870a99ab 0x157266bc903001a) (w 0x3b450a444d889a 0x33346678c08942b 0x27644f34c0995ba 0x230a4ecc00f1346)))) (q (q (q (w 0x23b466cc8d31236 0x11342e483d499b7 0xe542cc4cdd8aae 0x3386229848899bf) (w 0xaba671c2a90445 0x10a42ec4ce581d6 0x128e25186d299cf 0x34009801702c9)) (q (w 0x5c0af4ce98a76 0x1e8c1f488bc99d7 0x33be0f88c0e99db 0xa52359c66f0d65) (w 0x17fa678c45508a6 0x1b543674cf38ac2 0xe1c1c2861299eb 0x331e3358cc699ef))) (q (q (w 0x27f267cc1c51985 0x6541114cfb8852 0x33fe07882ae99fb 0x246a680c19f0559) (w 0x3dc62b477b8ef6 0x300c02d8cdc9a07 0x2fcc0cf8a070446 0x98c1504cdd8a5e)) (q (w 0x341e290802c9a0b 0x316e23180f518b5 0x5c009800d0e29 0x340b04d0991ee) (w 0x344034d0b802e 0x343645a80170026 0x343e45b818910a1 0x33ea688c077100d)))))) (q (q (q (q (q (w 0x1d542ed4cfb8a52 0x1d561318529151a 0x1e2a689c5771691 0x14a446c45858b0a) (w 0x345e2f68ae69a2b 0x18342f686231385 0x2a34541829e9a33 0x2a0e13185290312)) (q (w 0x15d41d584431741 0x177c2ed8373036a 0x8642a685510b32 0x26dc29481d91506) (w 0x292c34e8a7712ae 0x624131829f0d32 0x2a0e0d482228d33 0x2e863d180771179))) (q (q (w 0x346e42581d910bd 0x2c0268ec62f16d1 0x23b43e4862f0952 0x344094d1f805a) (w 0x252a409c013002e 0x246534d218c5e 0x349630f85cc9a47 0x204a693c0130035)) (q (w 0x34366481391ca 0x34a64798013002e 0x62410c868518d1 0x21c447488e703b2) (w 0x842342c8ed10ae 0x31cc3154211802e 0x21940c4890a98e7 0x34b604b85de9a57)))) (q (q (q (w 0x314a697c4090ba1 0x24ea629c219008e 0x22c2535c22f14d6 0x8bc1884d3192a6) (w 0x34d613082a49a67 0xa040b44d37811e 0x280269cc539035e 0x10a454c4d3b8bde)) (q (w 0x150429e860c9533 0x18d431889149a7b 0x2c1615e8b049a7f 0x2b1a6a0c1490059) (w 0xf544564ac782ee 0x35163608c989a87 0x31926a3c2cb1931 0x35262e085bd07d6))) (q (q (w 0x17a46a5c6d50ec1 0x180c2ff849f0506 0x90c4054d4d861e 0x12945934243847e) (w 0x353e07382b0964f 0x1b3a1b0c1a106c1 0x67c67c4d518ad6 0x840c94cf9933e)) (q (w 0x940c841938432 0x127c2f185fc9aa7 0xbdc5e44d499a92 0x8bc188897505f2) (w 0x155c6438cc29793 0x18f433b81929aab 0x64c22587669aaf 0x1a2c24f86771602))))) (q (q (q (q (w 0xbe431586cf0c7a 0xb1418881d91792 0x16620c9c9750592 0xf5c4564767963e) (w 0x2d2c650854c9793 0x16d42ca4ca18ac2 0x29dc2ca4d5985ce 0x357620585ce9ab7)) (q (w 0x184456284c50b0e 0x13243084d5f8c1e 0x65e0cb8a949ac3 0x18aa54ac4170b9d) (w 0x90440547458e8a 0x2f441eb4d63848a 0x177a6b3cabd1acb 0x1a846344d698862))) (q (q (w 0x35b60a28aee9ad7 0x2fc40048033189d 0x8ec05a4d6f844a 0x2cc659884489ae3) (w 0x34826b9c64b0891 0x230c01688d115ee 0x35de1f58cf49aeb 0x21126b9cd730e2d)) (q (w 0x110c2f54d7989d2 0x35f633b863c9af7 0x2fe26bfc5a91015 0x16042b74bf98bc2) (w 0x360e01689429b03 0x361631581450059 0x361e31b81451185 0x89c18986c11b09)))) (q (w 0x36163dc82bb1b0e 0x18ac3508cad18d1 0x362615d8145005a 0x233a6c5c1291665) (w 0x5043dc8d851b12 0x36164368d8710a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(22,1835103),(23,38687803191187703490355222),(26,778327),(27,1035947225669755014),(28,25577393810342749760629556947743772732714110763015),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(48,1121528814205796553),(52,923333041904107668),(54,111611974123661),(62,1080943082922958895),(70,58654781710055101314142536609340604445),(88,1080977169931173935),(90,111225898279992691517685777),(91,4169450606599229603919),(92,25942769225122153660684405521167855167062856146970),(110,10336018579),(112,11677712430),(129,819741449146253359),(130,819741454247182390),(132,1032476148866230692937556271121),(134,13577312604388730871887),(135,1049465171377447046),(156,4722789854223926706218),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(190,107214464712872),(199,10846928735012546469894),(200,10847144907794660253702),(201,154693498553364228061142082005065404388682309201446312896950034466),(203,1121523315976298665),(210,8523413684433464967302),(211,1035923583082487942),(212,1035927981128999046),(220,136903694917816),(239,163425616307353245215308726278),(240,2150183021712667094620374800023562),(241,10994736881380184383498),(243,11678351531),(244,11544125578),(245,11678343306),(252,1116992766971658265),(255,616566683599825472980766023874),(264,1026919682631073906),(286,2271877479334687806636249575604240),(289,7896017208799139078230),(295,131953275027600),(296,833265998702715032),(308,11289668611578937106450),(309,282280554205729115229634494482),(311,12081062034),(312,12215279762),(319,9150404798711757217846),(322,126034796609696959604080660),(334,1121526614914212056),(352,15369633904),(358,2332704912893443004169322554957849),(365,1121523315305160857),(368,98967590600762),(369,1441222253261217809),(404,8412539555311223431340),(405,14794739153262386675778),(423,12027664488512367419398),(424,6937391252185562137352696987500616),(425,12027736550504451858438),(428,132505044328583),(432,1040455772629491847),(434,963883583378350214),(435,1035941177416278150),(436,64685206127272410331078795),(437,1035945575865442438),(445,14832787611),(449,614091105752709606742278381768),(456,2028466290842674116885172300431366),(459,127007620407462),(462,1427404240209083502869363181046295735891935266),(464,13691871370),(465,13826089098),(468,1630361895557636173),(472,11812593707),(475,113813078196362),(478,64987400589598832329089163),(481,596757225045801650684908077250),(487,7933036814229268979851),(510,8412670175645416308881),(513,68916594069877852527411339),(518,8412728724089973784721),(521,9187577558973266985127),(522,72846193301957052991029393),(528,2028466291749516060052333485178886),(536,12470404365078758055954),(538,14363033811),(539,117661972979858),(540,14228807826),(541,14363025554),(548,11585348008035310067738),(550,8523413693231168536710),(558,127008760971335),(562,1117025214175502509),(565,12416573609),(566,1080977166776803345),(568,9150287705671201398812),(570,1116976276981891161),(575,1026940026482221263),(593,20106601897586539520666268628722851846),(600,11745411227),(605,8412692696941886718105),(611,1121528813870399686),(613,9187505488733100589209),(616,9187577559522083479729),(617,74962256293719262833090758),(633,247616118703174372530829410332),(636,963152109616575732607795412998),(641,1008927826257715356),(643,12618009843415447429145),(645,34760011924705551143452694),(647,284758853980834210783664201807),(651,1121523315976560841),(661,194620672491619),(662,194621209362531),(663,227),(684,75264192600716640590938286),(695,72846340947976033335263408),(696,2271889873848535090615370251567138),(697,13282196222757367775272),(698,13282196226605859799080),(706,113259361812527),(707,1080992019110232232),(708,1117020816129196200),(709,1117024664621220008),(710,941322697374941272),(720,1008892084679827514),(721,500915750973232424705161973518060919259202),(722,1639371844329504812),(727,131957301805228),(756,1675403390463148084),(757,1675405039931916340),(760,136355885252788),(765,911162559004888571988586995760),(786,100949253964441708053258310),(789,28992077918),(796,14351864145614343323654),(797,1035945575932575878),(798,14315123789751604543522),(799,14942159955973048975366),(800,15089733908562725388294),(801,15089887040847405711394),(802,3449143),(803,1035943925054292115),(804,2810167),(805,3547451),(806,75264635254997872939532440),(808,3318031),(809,3350799),(810,968374534997622918),(811,3514641),(812,9187564043225576104141),(813,3186967),(814,3318039),(816,3449113),(818,554663635456598577389639958668),(819,3514653),(820,3547421),(821,14499591230488700059682),(822,127008090284167),(823,14794739135668052885538),(824,14499591248083033849922),(825,3187043),(826,8892393611251523592342),(827,3186983),(829,2150183023526277184971203076702218),(830,103370794952484059515338833),(832,3187015),(833,1445681871819456550),(834,69521499588894111922782255),(835,20335034462),(837,3547439),(838,1121528264047395029),(839,14429905050),(840,3219763),(841,9187577545777651245257),(842,113259362074671),(843,3383607),(844,163354646046384696539016463816118745096239),(845,1035945575462789254),(848,3547447),(849,614054529363309102598229131288),(850,3350841),(851,1441222257623359536),(852,3416379),(855,1562782060006162458),(856,13872496542762679066649),(857,11695686131284848214050),(858,80273610948675),(864,3547457),(865,3252597),(866,2028448957264014187361744988487686),(867,14647165200672710262850),(868,3318099),(869,14942313105852063088706),(870,1035908187906162790),(871,15052993570294320398402),(872,80273610948722),(873,247614002861602096447494873094),(874,15089945614031377539106),(875,136903694680245),(878,3481935),(879,3514703),(881,3187027),(883,1080944184179867760),(885,702641815480746012),(886,3383639),(888,3449175),(890,3514711),(893,4464548966684787441689),(894,1121520016703504534),(897,3514715),(899,4722875442960160981071),(901,1116972981198831736),(903,316949224343182218854134317112),(904,8486321992267675230262),(905,316946806048821131826755403793),(906,80273610948714),(908,15906513073),(910,11142315338119512449062),(912,3449191),(913,8744783628215627874498),(917,9150666047630170783802),(920,127005405601927),(921,3416427),(923,2974043),(930,4722789854223926640666),(932,130307229155533),(933,114363102478407),(934,4722789852024635015190),(936,3383667),(937,35063091988392191936053318),(938,287236849716500806075570118703),(941,100949254004974105169363023),(945,2842959),(947,13356379571894843359274),(948,8265100726655300206736),(949,1441222253462618141),(950,4722848418613416312911),(951,1085489020191482032),(952,103367400792108542938767439),(953,118211460325511),(954,27918336094),(955,28186771550),(956,28455207006),(957,38689869402193485445652502),(958,13761721467540317995042),(962,175934276632636),(963,136904768422005),(967,2454431560583041301546289728946210),(981,684627416971264024),(982,38690090848694061817856056),(999,8486331036855090684078),(1000,1400676665629884486),(1016,13208413748962376736809),(1017,13208805619304965660770),(1019,819735405792378934),(1021,80273610948666),(1024,3039579),(1025,4722875446807511892016),(1027,927821796849270862),(1029,963869287847886934),(1031,80273610948698),(1033,1008905284121591904),(1035,64080595611984007657504902),(1037,13761568335255637671942),(1039,316949224343168704206558650393),(1041,74962293182703809416765640),(1043,284757342233196325944452268058),(1045,111225898316026438285582384),(1046,2028404384168011861222356129300486),(1047,9187582063123053093072),(1049,101167352152230),(1052,128107534688406),(1053,113259965956124),(1054,1121523865128444088),(1055,1117024664621359281),(1058,104575551798932480008347677),(1099,175933739761724),(1164,1639370194860736556),(1165,12618090910408166268950),(1166,7969961822627082592394),(1167,196819561537603),(1168,196819561537571),(1169,1026942225639678146),(1170,13893189833),(1171,1116971880479072305),(1172,287236849347507371761057022026),(1173,3383655),(1174,9150621011627119288416),(1175,9150621011629736509529),(1176,70375052902448),(1177,9150666047626010296409),(1178,113813212446865),(1179,238056146731064),(1180,3449209),(1181,13577348635934797389871),(1182,4722911482203211235376),(1183,1441214009541328913),(1184,3383599),(1185,27717009502),(1186,38689869442725882091987023),(1187,4722911482202540408888),(1188,23690477662),(1189,576514084926324816),(1190,26599578134329822517215302),(1191,3383611),(1192,8855473062466563088465),(1193,1008885487811289135),(1194,2028448957264014187371642338213922),(1195,3481959),(1196,38689869460746878073749542),(1197,4722911475605470642232),(1198,4464634545523806421080),(1199,1026942225639629000),(1200,100615380738099),(1201,74962256293719262832951494),(1202,1026940026280878283),(1203,8412692695292820635842),(1204,113813212455110),(1205,1040456872678252694),(1206,4722875446808451612720),(1207,11142297321521979711530),(1208,269902968788123804504984715298),(1209,13893156945),(1210,1441222257086496815),(1211,1080949679992873053),(1212,28723642462),(1213,1544765462205054998),(1214,1080949679992578107),(1215,13960339527),(1216,12618090910408166268998),(1217,101167352135703),(1218,100617260548135),(1219,12987016787982040104977),(1220,132502963167313),(1221,121509995208909),(1222,124523824041332733221929008),(1223,932354531118497878),(1224,123708951281809),(1225,1396182408629731366),(1226,9187577545776375971992),(1227,132506722082992),(1228,118211393167510),(1229,132502896615594),(1230,2629947),(1231,1044962122311065775),(1232,1121523864993988761),(1233,963850593868234838),(1234,3514721),(1235,2892097),(1236,9187577554574884929689),(1237,38689205310399632647012378),(1238,15033442362),(1239,15033442394),(1240,128457260727661745998151750),(1241,1026944424931295426),(1242,14362984543),(1243,3481903),(1244,8412728724089973891266),(1245,1121528814205984944),(1246,103915661418669),(1247,118207567044679),(1248,544999332492312632),(1249,72846193360509896266252482),(1250,1121526065158389941),(1251,104576031423286146071388186),(1252,123709823844433),(1253,69521204589671502350762184),(1254,96768768712843),(1255,1117010367546572857),(1256,1040432131183337622),(1257,9150593984536427307062),(1258,2892119),(1259,1121530462063755417),(1260,878302542450212950),(1261,1117015865104793657),(1262,1121496924475826326),(1263,14315123807345938333762),(1264,3579091739248066789424),(1265,123616539322239865447612450),(1266,7158160941804285935750),(1267,14430003350),(1268,18136064262251954405949466),(1269,127005875372207),(1270,3416411),(1271,27506309415048039130251290),(1272,9187564039927108223160),(1273,127008023118031),(1274,118211460325577),(1275,68917073748280761365684418),(1276,136353804197974),(1277,1085491220087185486),(1278,2170475350252355925755882562535503),(1279,132505111470256),(1280,16644833409),(1281,2941271),(1282,1544791853705510950),(1283,127005875364010),(1284,1035891143059628115),(1285,126450683011155),(1286,126454307012669),(1287,10469916733),(1288,15503745190),(1289,13208413754460270542886),(1290,101167351947411),(1291,7932924192900087103622),(1292,1008869545362612320),(1293,596757225119620152176533700742),(1294,14429667463),(1295,972895731307430035),(1296,74962293209726508034556072),(1297,16443138194),(1298,16711983288),(1299,132505715417264),(1300,3481969),(1301,4169211884478937636886),(1302,1860019635412615194),(1303,11745411121),(1304,3449203),(1305,833263249520951440),(1306,1035927975893524519),(1307,132505110683697),(1308,1080992019110232231),(1309,226507985748024),(1310,3505147117172510924826),(1311,963870386017198219),(1312,136353267253343),(1313,1117024664621359272),(1314,2170465435547780508135207559380998),(1315,113643749955256794804297784),(1316,1261591),(1317,3416435),(1318,100616455241779),(1319,136346555850807),(1320,13651113095330943262802),(1321,114363102060679),(1322,11879669898),(1323,136349642858551),(1324,1445688469694529562),(1325,1116988373153439787),(1326,131957033476281),(1327,11585073225236054728730),(1328,12282183827),(1329,972895730904776839),(1330,113643491664804369251631160),(1331,11745411115),(1332,11744403495),(1333,38690090848700109735526447),(1334,34760122461037761619271706),(1335,136352528539703),(1336,13651108582383788974135),(1337,136355885293748),(1338,34760122461037210118594582),(1339,3481963),(1340,32644945174212514352021530),(1341,100615649837142),(1342,12685009069),(1343,11745444009),(1344,13355929156954310008879),(1345,8486322025807343845510),(1346,8892339564757392785560),(1347,1121528813870399654),(1348,571997214079711165617330774162),(1349,35063092006408789468790858),(1350,13355929156955920621615),(1351,1085497268072218825),(1352,1630433364417462346),(1353,6369424386947692363657812164075562),(1354,1085497267669303441),(1355,1072111691360620170398830813226),(1356,111829918476942290041921591),(1357,873799495061913738),(1358,1085491220020134095),(1359,131953073455153),(1360,123708951314577),(1361,131951059410991),(1362,136905573990505),(1363,127007553347785),(1364,109412029912708484048576559),(1365,12013715603),(1366,1013428127551529110),(1367,127008023109834),(1368,118211594215559),(1369,130306088231117),(1370,8486470663288824971398),(1371,96768768565387),(1372,118761685573767),(1373,1080963428250878096),(1374,74962293209726508034818248),(1375,8412728726839155589314),(1376,103915929870492),(1377,125358755668103),(1378,9187505493132019597506),(1379,136351858401432),(1380,68917073721253115616313494),(1381,1026942225236975816),(1382,114363102093451),(1383,136904768684149),(1384,136903694680169),(1385,136903694032953),(1386,75264635363109006095352008),(1387,75264487681039784630943883),(1388,1914089222441615402),(1389,14564319433),(1390,1695939),(1391,9003074067446503940253),(1392,8486326530506415587462),(1393,15369617503),(1394,927821796849270879),(1395,8892357587952331268290),(1396,113261912252470),(1397,113259898986520),(1398,72846193360507696638918850),(1399,963856087936098331),(1400,436900844592824345),(1401,1117024664621293736),(1402,7158165463545855164550),(1403,1117015867252736089),(1404,977398780709625990),(1405,113812742299787),(1406,136905573990569),(1407,828762948898046099),(1408,576514084926357592),(1409,4722789871818260496410),(1410,576527279065587760),(1411,38689205292383034577305622),(1412,7505387856700126030729720984199195),(1413,73752592532275843088703636),(1414,1121528813870252208),(1415,3579060207452397428761),(1416,8412728726838417309849),(1417,7896134288640320413774),(1418,113650834045464184061886489),(1419,32342381650910976496230442),(1420,576512433309745181),(1421,72846340898429289400500397),(1422,1040449725517127830),(1423,13960339531),(1424,14161445043),(1425,16443400371),(1426,1085494518957400233),(1427,106390195037559124554014793),(1428,1035925232752582790),(1429,132506252337354),(1430,9187577559523492823249),(1431,2312442300053332916468614301057042),(1432,53199192999981915407081498),(1433,4722789853673566847002),(1434,132506252337350),(1435,69521204589670402503540930),(1436,136903627759817),(1437,70428415458710187276583046),(1438,1585329197751697487),(1439,1121523865061089449),(1440,1121520017039089872),(1441,103912439529520),(1442,8486331036855090659496),(1443,75264635367616453812125912),(1444,8560329705972183711912),(1445,13208413754460270772294),(1446,950360688727310483),(1447,1121523315976634537),(1448,1044962122311065769),(1449,1121523315976364201),(1450,70126220951341723301773506),(1451,1121530463808970968),(1452,614085967264501865862003212471),(1453,100616455241874),(1454,14315123789751940145186),(1455,616563661100750440629039333570),(1456,8892357580805304344770),(1457,1085495067505270953),(1458,1228827),(1459,4722789854223926706202),(1460,576514084926357584),(1461,1080981022584717456),(1462,4464621029226359226415),(1463,100949475365906288218857546),(1464,1040450275608510671),(1465,1121528814205984976),(1466,118761685827719),(1467,14161199251),(1468,1728659),(1469,1639371844329545772),(1470,1441214006856900633),(1471,8892393607397393498168),(1472,18943669405368483423012558906721632274),(1473,1441222253462593561),(1474,118761685827767),(1475,10470252679),(1476,1878060425422848074),(1477,118761684885575),(1478,1508769654561849426),(1479,132506721845329),(1480,2941275),(1481,9150670557827942441133),(1482,8486466158589753491590),(1483,8486466158589753491595),(1484,69521130771167260872106184),(1485,8486466158589753524424),(1486,511805949951477851509452113648690531991618),(1487,1666466560019808338),(1488,113259362271279),(1489,1103483076057931942),(1490,131957301805227),(1491,127247117292271189629788182),(1492,4381495706021261461097490666356870),(1493,113261375381550),(1494,118761684885527),(1495,114363101438023),(1496,14905419600110645796898),(1497,6775131975356348764950071230414920),(1498,1360178899908419626),(1499,118761685926041),(1500,106390195037559124554080336),(1501,1026942224498704541),(1502,13466573562360965169186),(1503,819754099772031030),(1504,1121523315976626377),(1505,122105197364106410166902818),(1506,118761685942470),(1507,127008090284233),(1508,963884682754834510),(1509,1085494518957547718),(1510,38689205305894383349112858),(1511,13355924648406880313355),(1512,132506990485703),(1513,132506990485680),(1514,1044962122311327951),(1515,128106460790951),(1516,12322848430735546228806),(1517,67963555842068352477073370509482319890),(1518,122105972343534686665277474),(1519,13208386729564038815814),(1520,1002761658545695085601533558850),(1521,916177787583101432530488442964),(1522,118761685434439),(1523,13318999609771288756258),(1524,132502896590993),(1525,127008761258150),(1526,1040450275608019079),(1527,226507985715248),(1528,1035927981598785670),(1529,15503646855),(1530,136905572950073),(1531,14430118089),(1532,1666466566462398514),(1533,238056683601968),(1534,8892366589103936454790),(1535,75264524651118265860980930),(1536,9187505488733838868674),(1537,11745411210),(1538,70126220951343373106135234),(1539,1121523865061097589),(1540,932346290217803914),(1541,136904768413877),(1542,123314123368387317909225538),(1543,2028384577127457100133599765872650),(1544,4722888963654916227154),(1545,127008761233513),(1546,9039931532844889342146),(1547,1013427025824710702),(1548,221207),(1549,1121520016703463627),(1550,123616022660287261533495302),(1551,118761685901513),(1552,114363102494858),(1553,112443752355270242096283730),(1554,9187582055974079889602),(1555,132502896558225),(1556,1040449725517127863),(1557,1044962122311000233),(1558,14564352146),(1559,1040450275608486035),(1560,12349530259),(1561,1040428282691272873),(1562,1085497266528559277),(1563,8265118744350733107257),(1564,1634898480936575074),(1565,13651113095330338922551),(1566,824254949143756935),(1567,4722636731286102032410),(1568,4722614207239979999254),(1569,968389931650171026),(1570,968387729405657223),(1571,8265109701964690702432),(1572,873796744135131270),(1573,1441222253462552605),(1574,1035927981598662790),(1575,13893157002),(1576,8265082711149895884847),(1577,3367548648892260790728930442054176270729756678),(1578,65289853396423623583121544),(1579,1040432681274695830),(1580,873794544776331398),(1581,968357492902936600),(1582,1040455773166624934),(1583,69823804979453883109982342),(1584,15369437304),(1585,8486326528305781686406),(1586,18112759891526742782501747786997104674),(1587,2089335797133173826439968242941962),(1588,11437499272096421175334),(1589,8855446083207178027152),(1590,123705461194890),(1591,6752183951195412414550),(1592,1878064824006098994),(1593,4722789847626051567654),(1594,125908511481958),(1595,70428415467721786926940354),(1596,100615380688935),(1597,136904768684245),(1598,1008889886528970839),(1599,14832722058),(1600,1008889887065841751),(1601,9003092095590183960748),(1602,128104917229737),(1603,15637799081),(1604,13893181578),(1605,1121514518809747640),(1606,8560298174177856389209),(1607,1121522216330772632),(1608,752181411381821518),(1609,8855364996965891448886),(1610,1008925627905581208),(1611,1121528814205788361),(1612,175928370495544),(1613,53332622934104),(1614,13208386729564038815782),(1615,153825742750172195952898288667683769876514),(1616,7261830583424573286802588852142120),(1617,7600761199081552486428),(1618,15906463915),(1619,96768768704650),(1620,13208337187767973437478),(1621,101167352160403),(1622,11812593703),(1623,134702523932822),(1624,8486313020257289437351),(1625,16175112368),(1626,69521204589668203077222534),(1627,614091105974070521880817033383),(1628,74962293209725405503029423),(1629,10537320595),(1630,8486466158039460298886),(1631,1035945575932051590),(1632,8486466158037581258886),(1633,9150666051479267508390),(1634,72543851184605551442641040),(1635,2028374673607142817089751238328326),(1636,2434149150677748454006948261855266),(1637,1121530463808970936),(1638,7158165463547801387146),(1639,873798944769106058),(1640,8265069165717538734161),(1641,1117019159076413545),(1642,68915929865478614002499718),(1643,1116991675178483832),(1644,103371422682229364935557142),(1645,12618581870388051640342),(1646,1085494518152093871),(1647,13355924648408021327914),(1648,1103500670391722134),(1649,833266548190077079),(1650,968375087236792473),(1651,13651113095330339184727),(1652,124806650757288),(1653,564559297457987292910505246854),(1654,927820695726858321),(1655,2028392006581302911773276692037642),(1656,7859263338288086687922),(1657,113643749955257346237980728),(1658,2292159898610742275262896285294626),(1659,136903225057464),(1660,74962256293718160435454127),(1661,284758551638698843234070356047),(1662,100617126535337),(1663,968375087236792467),(1664,1040432681274720431),(1665,1040449723772100783),(1666,11437499272096421175318),(1667,14832771167),(1668,98967590600810),(1669,68915929865476964667949194),(1670,927840490828922958),(1671,8486430115490425069607),(1672,7600716159789226647569),(1673,75264524642109965081100456),(1674,1035891143395270746),(1675,75264672261099653428814018),(1676,616566986089552809718844162242),(1677,100059182391339),(1678,544988887534764112),(1679,1008889887535808604),(1680,544988887534731344),(1681,96768768704647),(1682,132506721951920),(1683,564555065922452710034360025104),(1684,1035926881885814886),(1685,9150620988537844391975),(1686,13651108582381641228307),(1687,1085495067438088337),(1688,1008919575893114927),(1689,1441222257086529583),(1690,11437247068317056942099),(1691,11437247068317056983059),(1692,14905496164052754554914),(1693,134705208270977),(1694,16711983320),(1695,16644964481),(1696,1253471),(1697,963884683023269966),(1698,238050777464888),(1699,1441218407722090521),(1700,18883777949271315518714600499899751568387394980972020831158306),(1701,13761780040724289822754),(1702,4192975680023518338247128922181611783908106274),(1703,828762947891437703),(1704,1010195646232350740450671951938),(1705,10847144907794660253719),(1706,9150666051479267565734),(1707,411078048925814595148352666896638757109794),(1708,7342512083313423121744144143638577),(1709,1914089222441812010),(1710,1085497267669541040),(1711,41377170861126017741770483003163017384),(1712,1121530462734844057),(1713,8892294512816187367510),(1714,1085497266528706761),(1715,74962293209726508034818255),(1716,7505328435577908255056601729613842),(1717,15975398314228970872870),(1718,1013427569674379291),(1719,1035941725963935914),(1720,13577380161131920351249),(1721,13024194045784655093786),(1722,9150593984534414016592),(1723,18777373921608059924081185396179214370),(1724,104575662488404121520398365),(1725,1675405039931908148),(1726,10884029392041627942946),(1727,8892398114299515830358),(1728,616566985757479882396976824496),(1729,27717795968),(1730,963870387560751190),(1731,117658281320534),(1733,38689094625413996025823243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c6258d830d6d 0x21b40a488c30c6e 0x34126c1cd850fba 0x1a5c4678a5f1832) (w 0xc2c6c4c6b7129e 0x360c3dc88530576 0x21b46c287dd05f6 0x2bbc5b34d83844e)) (q (w 0x52401688cf04c6 0x36143ee82fb10a6 0x36241874d8d90da 0x214c6c687b90576) (w 0x21b46c287dd05f6 0x88410183069b13 0x26ec2c18d5f051e 0x186e30f861b0b9a))) (q (q (w 0x345e3138d170b9d 0x185c2d38ac5168d 0x2344466861b1a2e 0x18dc31886351186) (w 0x360c6c28887118e 0x98c5b3461b9b12 0x1adc4a78a5e968f 0x360e30e85ca9abf)) (q (w 0x26cc27b8ae70b02 0x230c46888cd1b0b 0x362431b86310c6a 0x186e30d8887118e) (w 0x31ae4928c6b07a9 0x297a6bfc46b1afd 0x363638b8d898c96 0x2da2679c62d19e5)))) (q (q (q (w 0x116458d4d8f89d2 0x196c00f80da9b23 0xa8c12b826116ba 0x15d212bc189053e) (w 0x364e2a6855106e6 0x1a841308d3716cd 0x157c69742618c56 0x8b40a587929a6f)) (q (w 0xaec0a487b89b2b 0xafc0c0829e9b2f 0x36660ec88ca857f 0x18fa09cc1d90271) (w 0x75c0e88169003e 0x233c13182ed054a 0x1a8464c82b9056e 0x18ac13086a90d82))) (q (q (w 0x202446288850eea 0x6244618637005a 0x186c41b886d10a6 0xb46a2862a84c3) (w 0xc326a2c8c30c6e 0x273c6a24d9b842a 0x36762d3833c9a8b 0x177a6cfc5ed16c1)) (q (w 0x14ac6bdc5db1af6 0x18f432186730ec2 0x368e15c82b71b43 0x7446d18d9b053d) (w 0x292c36086a105da 0x4e43ba862b0d52 0x202446288cf04c6 0x186c41b885310da))))) (q (q (q (q (w 0x17cc4618637005a 0x17a2130c2611a8a 0x12a43588c9b0896 0x8ac321876104ae) (w 0x264c63482e70432 0x1ddc34586a11272 0xbe431b81890c56 0x75c6c5425785ee)) (q (w 0x178c04984310c7e 0x1dd452585db0bbe 0x2dec2cb46b18d92 0x3f40268d7516fa) (w 0x2ccc04780db0c7e 0x1d0c358852b03b2 0x18f4321865d0ce6 0x31a415f818702d2))) (q (q (w 0x1d3439986c10d42 0x233c13187750c56 0x2024462888504ae 0xb430d883710a6) (w 0xbdc17c88c30c6e 0x273c468886d04c2 0x111c22589aa809b 0x24c2ee85eb1182)) (q (w 0x75c174801f0c7e 0x5a432182190ec2 0x31a415282b90612 0x1a2c35088cf04c6) (w 0x6243ba862b1496 0xb440488c5110a 0xbdc17c88c30c6e 0x1c746d141d78be6)))) (q (q (q (w 0x98c17c829f0612 0xafe09488c084af 0xafc31f81271181 0x35ec29581d91666) (w 0x18f432186730ec2 0x95c0c3818102d2 0x18ac525868b0d42 0x75c46782630eea)) (q (w 0xb440488c5110a 0xbdc17c88c30c6e 0x21b4130804d0be6 0x13630d883710a6) (w 0x15ca0ebc1d10431 0x7f42df85bd06ee 0x5143ee425783ee 0x3664176426185f6))) (q (q (w 0x365418586b7129e 0x9844298263106e 0x214c43688cf1b2e 0x202a026c04d0c36) (w 0x12aa15fc2d305aa 0x2ffa255c6710df2 0x15ce2e785d10b56 0x15cc20ac40f0829)) (q (w 0x186e0ec82ec8b57 0xbc4176809504d5 0x19762af899e84d7 0x2bdc2c6c58d1629) (w 0x1d9435b88d10f72 0xb446186371286 0x1be629485de8d63 0xb4466e84651015)))))) (q (q (q (q (q (w 0x1c76026846b0d62 0xc4c4a58227171d 0x176c2af85f70bea 0x5fc46485290a9a) (w 0xabc1588c5704aa 0x1adc525872101c6 0x250c3ba87770d62 0x18dc01688cb119e)) (q (w 0x1c74468804d1186 0x13a4460471d919a 0xc3c35f89a50a36 0xf6c56f87dd05f6) (w 0x17342e78bd30c0e 0xb4c15f8d631afe 0x18dc4368887056a 0xbd431346bf809a))) (q (q (w 0x24c44d5c4e310a7 0x1714308848f1602 0x89c6b18c0b0bde 0x273e02688cd0c6e) (w 0x184c3078d911015 0x1c842a6855f1816 0x65446785290eee 0x27ac11188c902fe)) (q (w 0x1c7435f88cb139e 0xb40268887119a 0xc4a35fc8c30c6e 0x18dc35b87651a9a) (w 0x273e06f89a28e3b 0x8d417b8d7d1941 0xc4c18785290472 0x1ddc35b871d0e42)))) (q (q (q (w 0x231446485611286 0x18dc02682971012 0x233a38ec86d11a2 0x24c44c683f11a92) (w 0x23144428227171f 0x250c3b287471012 0xec41354bff8c6e 0x19ac33c8ca10a52)) (q (w 0x202446282350612 0xb240268837052e 0x1c84315864b058a 0x18dc436802d0eee) (w 0x1d945ff8b8f1186 0x250c16482c50e8e 0x2214464871d0ac2 0x18dc0168809118a))) (q (q (w 0x33e2135c8d11186 0x1342d889eb0a5e 0x20dc35f88cb04d6 0x152c014863e84d7) (w 0x16642da839b0a9a 0x35ec13382e70b2a 0x8e436a81690ec2 0x1c84189830f1706)) (q (w 0x1ddc35b87331496 0x230429489430eea 0x231444288c9119e 0x21b42f986371012) (w 0xb5c3dc82b51196 0x1c7602682bf03da 0x14bc514865d0b81 0xc4c3c986bd07ee))))) (q (q (q (q (w 0x13431b82270486 0xb4c38e819f0446 0x1842121c04d056a 0x302c2f785870712) (w 0x2c041f58c0c8cbb 0x97424786431296 0x7b42ed8c110c26 0x17842af85630aca)) (q (w 0x654209854d1016 0x2314442883302fe 0x233c02685b11012 0x1ddc39087751496) (w 0x197238ec86d1192 0x233c294871d02e6 0x230c016804d1192 0x2141b4471d8b62))) (q (q (w 0xc41b282531892 0x2d4c5f5855d02ee 0x27ac156852f1066 0x90c38e819f18ae) (w 0x1afc2d8826b1196 0xb40268887106e 0x2d42121c8c30c6e 0x111c2f4426b8392)) (q (w 0x1692223c5ff0c06 0xbdc16485e9977a 0x1adc498831305f2 0xd0c36346bf9286) (w 0x1cfc2a588ad087a 0x157c204840f067a 0x173c5e987930b4a 0x89c11682290b9a)))) (q (q (q (w 0x16642cd83ab0d7e 0x16c44678529151a 0x202446388c5110a 0x23240ec88d1110e) (w 0x1ddc39087750e66 0x230c31b886d005a 0xfac1f88192881f 0x23341178193931a)) (q (w 0x250c35b8765081e 0xa5c40488c5110a 0x230c31b802d009a 0x103e465886d11a2) (w 0x166435fc3ab0b49 0x355a38ec733151a 0xbe417b83130592 0x18ac49886b70d16))) (q (q (w 0xa5c40488c51286 0x230c31b802d009a 0x150c43681d911a2 0x734360878496a3) (w 0x149c546803b0e76 0x156c2cd839706ca 0x17342e88d2f0aae 0x1ac201dc57b0336)) (q (w 0x2d441168793028e 0x64a0e6c40f1196 0x18dc4a186b70eca 0x232c0e688cd045e) (w 0x2024462888511a2 0xb4026829710da 0x17a20c9c2431186 0x166410c83ab0306))))))) (q (q (q (q (q (q (w 0x1de439989b7151a 0xbdc46785290eea 0x2024462893105f2 0x73643681d90b62) (w 0x190c1d587430b49 0x1ccc12e8a8d0b32 0x233c29487750272 0x7642d88809118a)) (q (w 0x734114822b10da 0x14a438e877486cb 0xbdc3218743119e 0x734115822906ca) (w 0x231446488cb03b2 0x16c431b886d1012 0x16a401d880a839b 0x89c11689bb0f26))) (q (q (w 0x15dc605886d1262 0x2b7a01dc8cb009a 0x2dcc5e88b551b3e 0x2d4c2aa880b0b52) (w 0xec17d87dd0a5e 0x231c0e685771816 0x18dc016886d110e 0x24c20e6c04d1186)) (q (w 0x18dc5a143978c6e 0x1d846bd440f845e 0x319c32182670a4f 0x166410c81af0092) (w 0x1ccc52589b70626 0x250c3ba87790d6e 0x231444288cf0a52 0xbe417b81d91012)))) (q (q (q (w 0x8bc2f988c91262 0x2a4a358c8cb119a 0xc4435b8941129e 0x232c0ec822f0c6e) (w 0x1c7602682bf10da 0x2dc1e083bb1a85 0x123c313859b0b5e 0x157c2be86111776)) (q (w 0x2d4c4058c0b0bde 0x1c7417d87dd0a5e 0x1ac444388c7057e 0x1340e688cd081e) (w 0x21b401688c30c6e 0xe5e1178396816f 0x13344c3814d0f25 0x184c2f6848f06fe))) (q (q (w 0x1adc18982b50c1e 0x8643448941134a 0xb42ab855502fe 0x233411788c30c6e) (w 0xf945e4414d839a 0x25043a385c107b6 0x20cc0bf85530432 0x157c2be8adf0c0e)) (q (w 0x230c31b8887029a 0x734466822f009a 0x18dc343414d82ee 0x1d3c5fd883286ff) (w 0x5fc2ab855f0b7a 0x5342cd837f0432 0xe5c17d87dd0a5e 0x76435880b702ee))))) (q (q (q (q (w 0x734466822f1196 0x13443682430326 0x2de4618637005a 0x16620a6c56112d9) (w 0x64e29487750e66 0x736321872f1b25 0xab2121c14f0f71 0x21b21bfc289051e)) (q (w 0x89c59843979ada 0x1a1e2028d66881f 0xbec16582430fb9 0x1ee2121c3110626) (w 0x2c6416587dd0282 0x1122344c6310626 0x1aa4344822704c2 0x250c35b86310eea))) (q (q (w 0x234431880b7072e 0x18c44a1444990da 0x2dc121886c8d13 0x1a2435b8d950c62) (w 0x112441b88d1016e 0x9846b682f08487 0x202c2d485cc8893 0x15342af8c0b1ac6)) (q (w 0x67c0ca88c90a52 0x299c178468982fe 0x233c3448261072e 0x21b4495894f009a) (w 0x1122358c0b71196 0x2334358883703b2 0x21b446589430c6a 0x11264a78243016e)))) (q (q (q (w 0x9841cb840f0621 0x112435b886d016e 0x164c0ea85e8881f 0x1c7c1ca87330b32) (w 0xdfc1b48689115a 0x18146558627199a 0x102c2e785cb1ac6 0x2b1426283a50b4e)) (q (w 0xad416182c713e2 0x233c4368809118a 0x233402681490f72 0x1a264638887016e) (w 0xafc6bf8a7d1a2d 0x13444388c705a6 0x2b142d38d5c8d63 0xc2c11386b113e2))) (q (q (w 0x98444388c70d12 0x3374464852910da 0x1adc46588cd016e 0x13446782430892) (w 0x103c31a88cd1b0a 0x90c05b8887118e 0xec464440f9182 0xc4411788cd06ca)) (q (w 0x20dc05b82611196 0x112435b886d081e 0x5dc419403b8486 0x52c0bf8583049a) (w 0x102c10c85cf0b96 0x27c43568ac5136e 0xc2c57782b505e2 0x221c4638d951b0e)))))) (q (q (q (q (q (w 0x21b441b81d9016e 0x13431a88cd1196 0x2b1415f89f086cb 0x221c46385a70b52) (w 0x18d44668365057f 0xec130804d016e 0x1adc05b886d081e 0x2a0201dc2430892)) (q (w 0x6544194243872a 0x26d466e868686cb 0x103e05b804d118e 0x24ac1788a690a99) (w 0x14a418786b7129e 0x73c50388c90ac2 0xc3c35b894f05e2 0xe5c3dc82cb04c2))) (q (q (w 0x2dc43688cb0292 0x13446788d10c52 0x103e01d840f119a 0xc4435b8d6d1459) (w 0x232c224c1d90c52 0x10142e782270d0f 0x9844da840f106e 0x1a2643680b70076)) (q (w 0x1a24466822f0d0d 0xec05b886d04c2 0x2e62207c40f106e 0x101454e83d515b6) (w 0x1a1e30e8cdd0b4e 0x281c113882b1191 0x28a417881cf0442 0xc3c35b86bd129e)))) (q (q (q (w 0x2334130804d10da 0x166c314886d0d0e 0x1ee4165804d081e 0x2dc1cb88d10292) (w 0x29e21cbc03b136a 0xbec51e89c10bae 0x2a743ee8aef091e 0x11222ebc9b5028a)) (q (w 0xe0417d8a1b044e 0x13dc3ee835906ae 0x7642eb84fd1366 0x231c20288cb07ae) (w 0xb2c4da859b110e 0x155a1abc1490f72 0x157c2ebc1d9176a 0x28a42de88cb0a5e))) (q (q (w 0x232435b86bd1282 0x23341178a6b12ea 0xb2c1cb883706ae 0x21b40a487b9119e) (w 0x234401d8629016e 0x165a1abc40f0b36 0x302441b4397963e 0xf54113839f0892)) (q (w 0x173c2e58ac50c16 0xafc64b840515da 0x21b41308887118e 0x26d402683571196) (w 0x26e215fc0b70076 0xe7c1eb8ac50d1a 0x154465f863b067e 0x23240bf819d0a52))))) (q (q (q (q (w 0xbc40e78a07044a 0x20dc35b894f1256 0x233411d84490622 0x233c4658793057e) (w 0x9840a2814b15de 0x21b444388c7136a 0xd5c01d8629016e 0xaf43e9403b809a)) (q (w 0x9861208912816f 0x146c24b83e7117d 0xc6c23e42bf8a32 0x88c0704357862e) (w 0x103e113817f042e 0xc02224c2370625 0x81c4dd43018d66 0x125c3d2420d841a))) (q (q (w 0x2ee215fc2bf0a32 0xfa343c7ef1946 0xf943d046898716 0x1e72236c46d0f22) (w 0x1adc17146ad87ce 0xf9c45746b19286 0x160c12585d08d67 0x7e43d7471d8812)) (q (w 0xf9c3ca41f994ae 0x1e1611789308e9f 0x1ee60be80131a15 0x20262f782d90c21) (w 0x260241bc1bb1691 0x23fc108496d867e 0xafc27486868423 0x1e9415e8788857f)))) (q (q (q (w 0xc44187822d0d0f 0x286e31c873c9383 0x13be27884ef0d9d 0xc6c444876d1139) (w 0x227631b88c289e3 0x230e45781250fb5 0x17f20cdc19b1065 0x184a516c5390a6a)) (q (w 0xc7c2aa4a3d8aee 0xe9c26f4a67864a 0x139c3ba8b6913da 0x3400b8d2694d3) (w 0x29e62f78cca94d7 0x2442540c22d0f11 0x241b34a5b94b6 0x18c41178b049527))) (q (q (w 0x1e1631a878495db 0x1542577c1891951 0x643664b31868e 0x2dc3f74b43802a) (w 0x214415e88be816f 0x2efc15e8cd696a3 0x2ed60ec8cde971f 0x4c00680170dcd)) (q (w 0x98c21485de9773 0x2c6631b8b18977b 0x2354406888912a9 0x23e445089549793) (w 0x4a431f4bfb9042 0x304c0864bff824e 0x5fc22e4c0d867e 0x304e21186c488bb)))))))) (q (q (q (q (q (q (q (w 0x2dca4b6c48f12d9 0x8043dc4c498b4e 0x32ae0c48c9c9943 0x333643f81d91221) (w 0x243267cc8c310d5 0x203a685c87b03b2 0x345e00b8013001a 0x241a5dcc8fb1771)) (q (w 0x12a445f4d27868e 0x235c68b4d2f8f6e 0x350e254887e9a2f 0x29aa6a2c2d30dad) (w 0x350c3d84a6b8f36 0x34bc1f289329a87 0x252428885190a36 0x252624c87c29267))) (q (q (w 0x252c1ed8ba70eed 0x24e42258b9c974f 0x15844ae83f1075a 0x2e766908b010eee) (w 0xac424680331569 0xaa4242855c9a93 0x22f41f387a29a9b 0x122c2278b609abb)) (q (w 0x2c741ae8c7507ae 0x258a58ec9e70a86 0xd7463a84d3178e 0x68c63744d38a86) (w 0xcc6314d6396b6 0x66a6b3c64716b6 0x114c5e2419b82e6 0x122a6b6c35d16e2)))) (q (q (q (w 0x346754d7586ba 0x1f6a675c01302fa 0x256a6bfc8af09d2 0xc844b34d858ac2) (w 0x362e1ae8aaf1b0f 0x17c22d0c5a110dd 0x189a670ca7319c2 0x120c57c4d918bc2)) (q (w 0x361c1ec4af98062 0x2bfe06f8afe9b0f 0x20ca0d3c033034d 0x1c4a658cb451962) (w 0x115408c42318462 0x1f1c24c88cc8e27 0x31f663e88ca9b2b 0x365e3d8849910d9))) (q (q (w 0x366657a81a31535 0x358a6cdc0590c75 0x3dc244846316ee 0x1e9403b88be9ac7) (w 0x316e0728c5a9b47 0x276269cc1571a71 0x143431249d9802a 0x35c631a8d708c4b)) (q (w 0x25d2282c5051af1 0x142459349758c6a 0x20ae316882a8a13 0x3322510ccb31441) (w 0x113c6624b278a6a 0x303e0ac8c0e998b 0x3602664c15919dd 0x14dc2f44cef866a))))) (q (q (q (q (w 0x1c3e317870e8bd3 0x15ca0b3c16704ad 0x5e42d5425782f2 0x16ae0b88a828ae7) (w 0x14224ecc01913b1 0x14344e345098c5e 0x2a0e1968cee938f 0x15ca582c6311609)) (q (w 0xcd43b445738492 0x22944c088848ed3 0x20ac46e4cef862e 0x2f360928bcc9af3) (w 0xaaa6c0c5a90b9d 0x2c846a44da582fe 0x4943f44b21855e 0x272627189c89a93))) (q (q (w 0x11ec48d834711b1 0xd5e1ab88849b4f 0x36a6465849d0f89 0x36ae3f3812511b1) (w 0x21c26d6c19f1985 0x1b4a436c86d092e 0x2d626d7c54d0052 0xaba198c31f0662)) (q (w 0x13c6074b5981ee 0x36c623887e0981f 0x2cd21b2c17306c9 0x35e44704b3586ba) (w 0x125c4754d7991b2 0x21fa6d9c915119a 0x13a44704db590da 0xcfc0bf8a129b6f)))) (q (q (q (w 0x177c63c85509b73 0x1224245841f067e 0xcb4191833098f3 0x36ee1658b6c8663) (w 0x25d26dec2cb0f55 0x36fe28e87170d82 0x361265eccbd07ad 0x370646c87bb0596)) (q (w 0x31ba6e1c05b07a9 0x2b45ad4dc581d6 0x2b7462c4dc78566 0x8c4165877e9b93) (w 0x36fa118c56116da 0x8c43e189510596 0x273e07589ce8463 0x283a341c6830621))) (q (q (w 0x1e146e086f51236 0x2bdc118814312f2 0x38428880f70076 0x3192118c0e30192) (w 0x248416482c50a6e 0x25d449d83eb123e 0x1adc3a3898d0e42 0x8bc4a187770f0a)) (q (w 0x8c409f4b6d8ac2 0x2e742f1895c8463 0x247c5b68537093e 0x1d1c39083f11276) (w 0x8bc4a18777029a 0x122401d493b8ac2 0x25d25b6c48f092e 0x13941f886cb17ba)))))) (q (q (q (q (q (w 0x29a435b82f905ee 0x250c3c28b011a42 0x206408d88d917bb 0x24ec43b88f11132) (w 0x318a632c0e10462 0x125c497803b01d6 0x384288893b18ca 0x20645ee4c658022)) (q (w 0x24ec43b88f11132 0x2ac5b688d901c2 0x46c49d86cd0146 0x8c663280e10462) (w 0x24ee05189cf0f55 0x1e843e382cb05c5 0x1f1a4e7c1430282 0x2c646a38aa3028e))) (q (q (w 0x1adc4e787eb05f6 0x25da4e7c87b1286 0x2f765b68b010256 0x8c611889cf01c1) (w 0xcfc5ce83d7116d 0x28b41ab847b1236 0x1c1c3b286f507b6 0x37044a189791a42)) (q (w 0x3240718af70076 0x273e288813f0d1e 0x31963838d7f1601 0x89c5098b190fcd) (w 0xcfc112822102fe 0x16841ea83d700b6 0x1ddc390851118ca 0x319669083db1602)))) (q (q (q (w 0x190c49881fd1055 0xb1422586cf0daa 0x24846c2895d0592 0x1c843a38561123e) (w 0x250c3b28a2d0eee 0x352e6a584469aff 0x1c84509817f16b5 0x23428d4a138eee)) (q (w 0x23640a384e912a2 0x23c443b892f0fce 0x122c19f8a131032 0x123c24b803b01ee) (w 0x44288812d18ca 0xfac1f88d7e92a3 0x8c2509cd211602 0x371a118c9cf12a2))) (q (q (w 0x3c45b6848b1b72 0x31966e287aa92a3 0x125c254803b12a2 0x1ddc3908a13091e) (w 0x5bc07e82e492a3 0xcc46328af502d6 0x24ec637433188c6 0x1b3450984970952)) (q (w 0xf6c65e88b69277 0x28c5b68d210e0e 0x25444e7893b0156 0xad43d649518462) (w 0x2ac5b6895119fe 0x8c449d80a90146 0xf5c45d4231939e 0x348419f834707b6))))) (q (q (q (q (w 0x3244668db308f6 0x25e409f868f0dea 0x24ee11889070a22 0x363c3318081026d) (w 0x1e8417d89431632 0xbec37d87c7028e 0x21ec3f588dd12ee 0x35ca040c11b025a)) (q (w 0x2ac5ee46fb844e 0x24ec04086e70146 0xbe43c740818462 0xb2c6a38b8312b6) (w 0x1e92118c9430d6e 0x9d467a493b8286 0x29a45b383f1087e 0x363c282830f1602))) (q (q (w 0xbec2748b19024a 0x25e438189430d6e 0x1e9457b898684eb 0x1c3428881430282) (w 0x238413a87ef1286 0x20a4454890110fe 0x10fe04089150d1e 0x1fba4a8c68f0075)) (q (w 0x20a44708275025a 0x10fc43f89011152 0x1fba4e7c081122a 0x22a441482750256) (w 0x2454470887f1202 0x20421f89cf0e16 0x10fe4bf89808103 0x251437a83db0fb6)))) (q (q (q (w 0x1fb424b89791a42 0x1f7627487e70fba 0x32d24e7c3471179 0x284e21c8335089e) (w 0x2f760ad815d0bbd 0x242237cc4290df1 0x273e48d847b139e 0x318a632c1410f91)) (q (w 0x284c55a4c6f81ee 0x112616484489427 0x90408c82d10025 0x32d65f48221007e) (w 0x5640ad8b330ff1 0x56c011842082b7 0x11ec23c836f09aa 0x28b42738a490076))) (q (q (w 0x2c0469087771272 0xec24b89790dea 0xcf20adc68f0086 0x91467e48239046) (w 0x33f62478c7899eb 0x277c32d8b1501b1 0x246c4c0802706de 0x351e67783db145a)) (q (w 0x25144c0897f100d 0x25e437a86cd0da2 0x298424b894b07b6 0xcc26b9c15b0076) (w 0x56c6b9851114c2 0xce41fd882282b7 0xa34144862694c3 0xd1c4574d7384de))))))) (q (q (q (q (q (q (w 0x157c087854b07a2 0xe3c2cd88d90b96 0x76429481930b2a 0x236c390873307b6) (w 0x23643bb87751296 0x35fe24b88df10de 0x15341f986cb1a71 0x2fa43c7879512b6)) (q (w 0x108c2ca81cf03aa 0x35cc2ef85db0b36 0x203446a888904aa 0x1ddc5188721092e) (w 0x14a443787750e66 0x2e9c4574d3991be 0x25e437a80c91b4e 0xd1c1eb88ae974f))) (q (q (w 0xaac0bf8959067e 0x9cc1688d39174e 0x2c5468b88db0f76 0x138c1d683db08ca) (w 0x2c044a586b70eca 0x125c46f88d91286 0xec6bf80e119ea 0x65410e42ab8102)) (q (w 0xb441574ba7848a 0x37c5d3801704da 0x119458a81e90f76 0x252c35b876507b6) (w 0xec24b88d71286 0x35fc07082ab0022 0x37e0ad80810076 0x31e455a8adb1579)))) (q (q (q (w 0x252c1ed80f10c8e 0x2043bb8a310e42 0x166c63780f119fa 0x236c0ec85290b2a) (w 0x1dd43908a310e66 0x236446b80e10eee 0x12ea637c8df10de 0x284c63c899914c2)) (q (w 0x11d42c64cfd81d6 0x236c2948cfd0f76 0x1adc3b287211462 0x222c04089430eee) (w 0x163646f88d911ae 0xea452382310f75 0xabc58082b505a2 0x345c63c826d091e))) (q (q (w 0x7a446d8ba70a52 0x1c84518873308ca 0x250c3bb87750eca 0x21bc46c880d1112) (w 0x31bc2c680f10022 0x56c04088df01be 0x2b60568b4c81bf 0x12220adcb6107ad)) (q (w 0x2d841e8423181ee 0xcc619889a28b1b 0x284a155c7dd0555 0xf6c15580f7159a) (w 0x37c0978b011296 0x201c37a867c8557 0x25144bc894b0852 0x203c36886cd0662))))) (q (q (q (q (w 0x37c28882ab025a 0x115465a81548557 0x6544928be90676 0x16402b812d0872) (w 0x2db45ad8a1318c6 0x123c28880f70662 0x37c15584970076 0x351c3f642ab8102)) (q (w 0xec6bf84e909ca 0x1acc3ca4331875a 0x7a45f482bf0cfb 0x32f419880e108ca) (w 0x1c343b286f507b6 0x25e4580894b0d6e 0x55215fc03b1286 0x119408b81e917d2))) (q (q (w 0x4467f8ae10912 0x4ac05580a30152 0x144414b812b057e 0x2db404480110102) (w 0x37c15580a30156 0x28e49b87168113 0x245a06fc52919bd 0x3240718af70ef6)) (q (w 0x1444347813f11a2 0x3692155c08911c2 0x10b460942bf856a 0x10b64b082ee8663) (w 0x2c0048c6d0059 0x1c5e079813e8d67 0xacc4a782550c35 0x1a0c188817f0d6e)))) (q (q (q (w 0x1a0e17d81d90c52 0x24e42a584a30c05 0xfd435b86bb1256 0x8ec401893f07de) (w 0xfbe16586290ac2 0x2401a86b314f5 0x236428688b68947 0x1dee0058c448d67)) (q (w 0x1f7646e850d1175 0x200a468c50d0f29 0x24de31485610596 0xb44a7c9b30a49) (w 0x2d3601e838c9347 0x307a528c41f14a1 0x26e44d14ba78966 0xf42609c02d0d1a))) (q (q (w 0x121a1e8c31f0642 0xf52622c323063e 0x38c1724acb9596 0x57c0b18af50566) (w 0xea0afc16f02d6 0x5ae3478163806a 0x6545638253194d 0x2b8415984b70296)) (q (w 0x2ac0548a150912 0x128c50b802d02d6 0x304a0b5c16301ee 0x27640b584b51a7a) (w 0xb40b18ba7006a 0x82c229862682d7 0x122412982070872 0x29fc29185210442)))))) (q (q (q (q (q (w 0x15c631814b07aa 0x5ac008868f00b2 0x128c016816301ee 0x29fe055868e82d7) (w 0x3dc637cab51426 0x5ae251816b136a 0x31e625684b31045 0x2afa653c405096a)) (q (w 0x14fc2e543838706 0x329c4d14cb58a7a 0x329e0168405196a 0x101465a84b50705) (w 0x276401680f7155a 0xe0e0b5816308c6 0xe0c54e8acb0911 0x58c07b8aad196a))) (q (q (w 0xe0e016816b080a 0xb2556c51f0059 0xe0c4da4acb8a46 0x21ac286886e997b) (w 0x2b8c256882299fb 0x12cc23189d91682 0xb465e816b0a4a 0x187433a4d398706)) (q (w 0x34e433ac02d1366 0x5ac07b89d915c6 0x34e665e84630706 0x27642458ae3157d) (w 0x1044205836701ee 0xe0c65e84631a72 0x5ae251802d02d6 0x30bc48e816518b9)))) (q (q (q (w 0x27cc0b5436786ba 0x74c0b4438382c6 0x128e44088b90d96 0x30be28683e90f29) (w 0x143452385e50945 0x86434a8ba102b2 0x15ac2b68a2d0c02 0x128e3ee86290c06)) (q (w 0x155c54f817f1756 0x24e4301855f133e 0x18a435b86bb1282 0x1e425d0c52f02d6) (w 0x2e8449f48d191a2 0x2bac1d282cb11a2 0x123c25b8abf0296 0x276457187dd0a4a))) (q (q (w 0xb45a08a4108c6 0x1a3a5d0c38302c6 0xb428f848906f6 0x2e865d0816301ee) (w 0x32f63ed850d0fbd 0xb2c69cc5a716fd 0x2d041c18a4115d6 0x149455f848f0292)) (q (w 0x32d40b1846313b2 0x276433a802d1742 0x32d40b1846301ee 0x353430843839742) (w 0xe0a33acb7109a6 0x1a0c45c4acb9596 0x305c116807710d6 0x67c6b180110872))))) (q (q (q (q (w 0x51465e86291b8e 0x2b2c244814b11a2 0x1a0e01680f702d6 0xfe463a835d1591) (w 0x118c07b89d90d06 0xe0c0b58543005a 0x66e135819a82d7 0xcf20b5c16b02c5)) (q (w 0x12d425989031156 0xe0e1aa89b284d7 0x21ea341cd110035 0x51448987eb14da) (w 0x29b443b4ac9805a 0xb40a289090fce 0x5400c8ae49597 0x29b44354ae5801e))) (q (q (w 0x5ac5748ced185e 0x146028806a9743 0x1441e280590745 0x16fc2cd862714fa) (w 0x32f4314811b1742 0x1af4514823b028a 0xb40a588d1127e 0x5fc2518bab027e)) (q (w 0xe944b185570906 0x1adc4a0823b0a5e 0x180c2af8a650d66 0x1aec49c86010bc2) (w 0x2afc69c87dd127e 0x52c4688ae315ca 0x295c5208629091e 0xb425b816b15d2)))) (q (q (q (w 0x6000803880a3 0x14201cc50d11b5 0xe445c4051955a 0x1ae0a481f88073) (w 0x268a1d1c16b005a 0x26d40288ae315ca 0x21ec0928ac880a3 0x5ac43087eb11ba)) (q (w 0x5a21e2c02d028a 0x291c2f286cb0212 0x2424420856b0ada 0x1f9c44c88190f3a) (w 0x18045328a2d0c06 0xc4c35c86bb1272 0x4fa084c629153e 0xd7c251c483189a))) (q (q (w 0x210a2b5c16b07ae 0x4243e289051b76 0x9642b28a448213 0x86414f854d0196) (w 0x34ac00085291882 0x1f2c3f787a51216 0x22a44808911122e 0x24ac33088651052)) (q (w 0x42442489410d2e 0x2a7c18986b70d76 0x329c0fc83c50ad6 0x5140a58d8b074a) (w 0x123c25b84ad157e 0x5ac01686291346 0x3102000c05115ba 0x8ec1f7818d019e))))))))) (q (q (q (q (q (q (q (q (w 0x5240a587c10f36 0x216c298802d0c52 0x23cc47d852902d6 0x23dc47f89f3194e) (w 0x118c1e380011206 0x60b1805115ba 0x1461ea80090741 0x24dc4958bdf19d9)) (q (w 0x24fc11d85610d6e 0x1acc19f8bd10fba 0x18745e38bc50072 0xb44da84b3066a) (w 0x143446f410991a2 0x52c08443c5917a 0xe8c0a4852515d6 0x44da84b31482))) (q (q (w 0x58c00089f5005a 0x244c53a887a8003 0xe8e11d89368213 0xfbe0048ab91805) (w 0x2892286c35f16e9 0x15ae0bd817505ba 0xe042b6c6190c19 0x13dc4d98601978a)) (q (w 0x147c5718ae5136a 0x35c43cf4661805a 0x1e246b888608d73 0x198400046bb90a2) (w 0x1af62bb8c048cc3 0x43308b411369 0x2ce44d14661805a 0x15ac28f866115ba)))) (q (q (q (w 0x5ac000802d0292 0x15ae0b58035009a 0x42b58b4102c5 0x15ae6838001805a) (w 0xe8e00083db0745 0x33f453a8c1914d9 0x295c1e2816b15d2 0x5140a48cbd15d6)) (q (w 0x19860b58ae9005a 0x1adc37487511ad1 0xc3c444880d0c82 0x32c06781250242) (w 0x98c53a8a6d05f6 0x189a090c0350c52 0x17b44ca86e9965a 0xb4000816b15ce))) (q (q (w 0x210e2978b4e9083 0x106c1e089c505ba 0x8ec401855f0c26 0x41ed814b11a2) (w 0x1f745748aeb0576 0x18a45718ae51082 0x19844da84b51a82 0x21260b5802d0ad6)) (q (w 0x21243598a5116bd 0x157c3a8860d0bc2 0x8ec49f88030d6e 0xaec1e288410fba) (w 0x3504575814b11a2 0xb43148661096a 0xe44da800107b6 0x5ac5748ae515c6))))) (q (q (q (q (w 0x2fdc4da40398ad6 0x48201cc0010072 0x1fac43d81218a52 0x244c430890d120e) (w 0x401c840502d6 0x2b2a1e2c02d028a 0x23643f38877024a 0x21fa2b5c02d028a)) (q (w 0x158448887ef0242 0xf14016814519a6 0x4843c546618ad6 0x8ec3cf87a30f02) (w 0x18a42b586611006 0x401c840707b6 0x4861e2802d028a 0x219442e83a30f11))) (q (q (w 0x101c0b583c50242 0x486000802d0072 0x1f243d3812514d9 0x4843d887bb0f5e) (w 0x101429784d3087a 0x5ac6a081f90072 0x4860168001028a 0x23ec3cd83a30f81)) (q (w 0x4844dc890318ea 0x2b740008407080a 0x58c0168d410072 0x25ac06481088243) (w 0x21843e387eb1826 0x34f40a28d4102d6 0x420283ff15ba 0xb409084b50072)))) (q (q (q (w 0xad411388028213 0x155430883bd0abe 0xd9c2978d6d18be 0xf6c0b5862906ba) (w 0xe40008add0a1a 0x424090802d096a 0x2b7469e89b90d1a 0x401c8405096a)) (q (w 0xd4026802d0242 0x228c19e400182d6 0x44a1402d91f6 0xe60a1878a806b) (w 0x2cfa084c3bf0edd 0x5143f741218b06 0x5ae16b8ce482c7 0x2da21d1cd3d15a9))) (q (q (w 0x464d43bf8002 0x14362b08d70878b 0x23822b5c631117d 0x2a4c24546298c62) (w 0x198634780f7025e 0x28ea359c2271965 0xccc281475185f6 0x1dbe162863c8a07)) (q (w 0x2c02186c22f0619 0x7e4189479b8002 0x146600085188fbb 0x1e2a420c0011261) (w 0x1a041a94849828e 0x23460068cd486a7 0x6861b181a10ab9 0xd8e483818910c1)))))) (q (q (q (q (q (w 0x368a3bbc0010eed 0x52c3c448f38c62 0x24c60008b049257 0x2c0a499c0011265) (w 0x423b49378002 0x1476000851c88ef 0x137a49fc001130d 0x426e44df8002)) (q (w 0x136e00084da89bb 0x11ea28dc0010a35 0x423e447b8002 0x11e6000847888fb) (w 0x2632270c00109c1 0x41e649438002 0x261e00089e0879b 0x251a3a6c0010e99))) (q (q (w 0x431549478002 0x1dd600087748c57 0x1de24bcc00112f1 0x449447798002) (w 0x26360008bb29253 0x2f6a40fc001103d 0x459949a38002 0x27860008bd8936b)) (q (w 0x382046c0010119 0x41a840e18002 0x252e000894a86a3 0x2562422c0011089) (w 0x460849598002 0x1c3e000870e93eb 0x2572520c00115e1 0x45b3495d8002)))) (q (q (q (w 0x29460008d20948f 0x4e2532c0011a39 0x46c741398002 0x64e000819294db) (w 0x103a53ac00118e5 0x4534440f8002 0x1d16000874494d3 0x2bb253ec0011631)) (q (w 0x43c24a938002 0x2ab60008b468f0b 0x361255cc0011739 0x46d34ac98002) (w 0x256e000895a9597 0x2221abc00106ad 0x435840898002 0x273e00089ce8d63))) (q (q (w 0x1c1a040c0010101 0x43d647078002 0x536000814c8f5b 0xaaa13ac00104e9) (w 0x16a44dd40018002 0x1c403a84208557 0x26ca56ac75b07be 0x2aca571c8ff114e)) (q (w 0x2f5c1124ab3880a 0x9346278ae59812 0x189c1038a550296 0x160c302860b172e) (w 0x2acc2e585cf16e6 0x2b8c54e8b41158a 0x2ace20288a711fe 0x1842c0829d1539))))) (q (q (q (q (w 0x2ace2028ab3098a 0x184c2f781c30421 0x1842c0820b0c1a 0x131647f84c51506) (w 0x253e47f88a7129d 0x153c15d81af1701 0x255c18582ef05e2 0x1bdc37986c10c96)) (q (w 0x34c15788629507 0x10ac54189cf0192 0xa243f6812513de 0x81c10882730606) (w 0xe54313834705ea 0x181430582271212 0x243c43e855f0b06 0x172c2e78b7311be))) (q (q (w 0x2b1426485a70f92 0x2d04467894f091e 0x229c47f84c51366 0x10ae55988bd11fa) (w 0x1dc262c22101c1 0x844541c203129f 0x2cb42e48627051e 0x17b43068afd0c22)) (q (w 0x104455988bd1366 0x2b9c25f84170f46 0x10ae21588a711fe 0x11e2559c6f508f5) (w 0x281423b497b92f6 0x131c18f86bc940b 0x2b8e0ec896e8d7b 0x174a574c22301c1)))) (q (q (q (w 0x2463f425184a2 0x2d32575cb9507aa 0xdae07b80f306d6 0x23644608aef10a9) (w 0x16fc0fe8b2695db 0x87c0704aef8b82 0x128425386ce843f 0x2c0614982dc95e3)) (q (w 0x31224d3c9a70a39 0x2e8c3084b038816 0x9b467f4b0585a6 0x287e0788a1e9633) (w 0x1d1c28d83b30b7d 0x298a599c3eb0e1a 0x160460a4a6381f2 0x146a5a3c6130c22))) (q (q (w 0x161a5a6c3dd09ce 0x8ec48948399072 0x2d7e0e18364969f 0x8621e9c3d31179) (w 0x16a461a4b67835e 0x2dd62f68b5696d3 0x2e065b9820b1619 0x191e00586471569)) (q (w 0x24624d3c9a705c5 0x6dc5934b9583b2 0x2e765b38d56964f 0x21025d0c59b0c4d) (w 0x7644da4bab844e 0xf9429288ec9767 0x50c3f64bd987b6 0x2a9e55389b297b7))))))) (q (q (q (q (q (q (w 0x145c0de883d0679 0x146a2bfc57f0aae 0x2004270483d87ce 0x67c2ae48018bbe) (w 0x30462028b8097bf 0x24da609c0850839 0x1dc0704c158852 0x30be21484e0982f)) (q (w 0x27f239bc7370b25 0x286c2d24c358a52 0xd2c63381de9437 0x14dc0fa809504f6) (w 0x247c2a68b090096 0x164c2ec85df0a96 0x292c39084e119be 0x1b6436d89ed0e66))) (q (q (w 0x38204ac3950a52 0x28406341df879e 0x5545db80e50232 0x1a40508488818f) (w 0x3126095801701de 0x4f403488d10499 0x312406284390912 0x31e62280c70282)) (q (w 0x31a09ec6371025 0x1dcc19e803f1a76 0x18445b085810b06 0x31144f88d3d0c26) (w 0x2a7465a89f6818f 0x27de6228a01080a 0x34f454e8ba71365 0x183469d813c974f)))) (q (q (q (w 0x325c2c08c498b52 0xc2c17d87e098e7 0xf3c6014c7f8c6e 0x4f416981a91937) (w 0xcf432c87731466 0x2d845d381c318e6 0x27dc0638c451a7a 0x2da44c58626994f)) (q (w 0x172c3038ca71317 0x70c639833d0b4e 0x311469e8b61174e 0x3672063c9f7018e) (w 0x31c2e885cf0b02 0x31144fb8d3d16c2 0x18dc31a88ea818f 0x34f44dc83d6994f))) (q (q (w 0xe0c6538c451a7e 0x34f465389b90a4a 0x31e62280c71a7e 0xb744ca81771905) (w 0x2bf429786750707 0x329c2f68611022a 0x19d669f868d1aea 0x1184089809b0185)) (q (w 0x314434241138912 0x12146b386858c6e 0x3824cac22101c2 0xb7407485ab0d0a) (w 0x122c07b813d056a 0x80c3108113132a 0x16a456f8b69040e 0x2e9c19a828f027a))))) (q (q (q (q (w 0x184415a8afd188a 0x19d44fb8b750bda 0x1a6442b40e9818e 0x223447388e911da) (w 0x16ae31b811391c6 0x6a4111862181c2 0x4f43b989ad05a6 0x189c2d485c50b86)) (q (w 0x2e9c2f985b108a2 0xad457e860d188a 0x27dc5ba85ed0c22 0x1f4468246858cea) (w 0x23a447688570a52 0x157c4d6863711ce 0x32430882b50c1a 0x1224243833f01ee))) (q (q (w 0x17b45ba80e90d0a 0x31c33a89f7174e 0x2c6409e40c7988a 0x3a6653862716d2) (w 0x19d62a5833f12cd 0x35ca3e8cb690499 0xabc0aa850101d2 0x172c302860b0b06)) (q (w 0x12f42578c0116c2 0x3a625a8ca701ee 0x5ec0ba81790279 0x2b0c25183d6932b) (w 0x128c4c5824c8947 0x172c302858301d2 0x2d842d386590b9e 0x265465384af1802)))) (q (q (q (w 0x223a074c0c7096a 0x12d407484a38c6e 0x29cc31340e9818e 0x1966126817716d2) (w 0x32d41e88d8b1045 0x34fc20284ad0966 0x31e06380e91402 0x26ca074c63110fd)) (q (w 0x32d41e8898b9aca 0x280469f8a9d080a 0x320e318891693ef 0x280454e861d13ed) (w 0x370c61049f79a7e 0x335631a802c997b 0x33f62e48c7b16c1 0x80467fcdc303d1))) (q (q (w 0x26542518cfc9a0f 0x17b466a4cfd880a 0xfe464381c30c2a 0x329c127825307fe) (w 0x27dc1008d0719fa 0x2bf410187b88403 0x2e943138611051e 0x335419d85ed09ee)) (q (w 0x185665383ff07f2 0xbec09286af1089 0x18dc47687e10852 0x138c0e789ad0d5f) (w 0x7a40048cc08f73 0x10045dd87b8908b 0x128c4d780c7113a 0x18541008cb3080a)))))) (q (q (q (q (q (w 0x18dc47347b993ee 0x16a410186269983 0x2dd43dc88450407 0x32cc2518b610bda) (w 0x27dc0638615080a 0x169c61046158402 0x244a3dcc5cf1b86 0x10a446e4cfd8c6a)) (q (w 0x32f2683c635119a 0x1ee4653852509f6 0x2a9a100c2010c2a 0x10144ca461587a2) (w 0x18dc47447b9996a 0xbc44ce8c7e954f 0x88407081d918a2 0x2b7c31b87e1024a))) (q (q (w 0x184415a828f027a 0x8042e68583135a 0xcf42f684d1135e 0x1ee420084a307f6) (w 0xbd42028aa713ee 0xfec19e85ed165a 0x27dc25187b90802 0x7643574c7f880a)) (q (w 0x189c4d684e31776 0xfec19e85ed165a 0x2a9c3dc84010946 0x31fc11080e1080a) (w 0x31c44e820109a2 0xfec19e85ed135e 0x101425187b90802 0x160c5b1420193ee)))) (q (q (q (w 0x169c2c08b9a89a3 0x1abe2e78b0d0ba2 0x2d8e5b4828f0279 0x17143038aeb0c4d) (w 0x2e6e35785810aee 0x2d8c5cd8c490b95 0x27dc10084d1018e 0x325c2c0829c9893)) (q (w 0x1ee46248a9d1366 0x31264fb820107a2 0x14a463fc63711d9 0x2a9c0ec8cc10b2a) (w 0x17143094cbd935a 0xadc2f487549a23 0x204447688570572 0x38465885ab0c6e))) (q (q (w 0x17bc09e81ed0482 0x330430889ad0bc2 0xe941dc8525154e 0xf542c18b970742) (w 0x344464b8b730b96 0x16c410086af1892 0x8064fb85f3018e 0x27da1dcc6351771)) (q (w 0x52416e46938d26 0x18d4349802c8eab 0x329c29284f709f6 0x329c29286190402) (w 0xe0c308402d8402 0xe0e2f68ca715fa 0x1a4e1008145194d 0xe0e65381490705))))) (q (q (q (q (w 0x4fa5dcc42919f9 0x2de421d409d813a 0x26c04e4b79818e 0xb5c5bc84610186) (w 0x1a4c27b838305a6 0x33544fb85ed0c22 0x329c01683f907fe 0x11ac310402d8402)) (q (w 0x244204dc2b5135a 0x18c466b409d8c62 0x28042688b628403 0x134656d802c8707) (w 0x1c2a310cb2b1401 0x14bc2aa46938c62 0x215a5bcc57713ef 0xb4c4d68c690c6e))) (q (q (w 0x8343134c49856a 0x1a84624813d0b52 0x155c4c0817f0dee 0xcfc2978c7f0afe) (w 0x123c2bb8ccb16f2 0x248c4d780c7113a 0x1ee45b0845907f6 0x215a2bfc02d0946)) (q (w 0x32c42d58b798576 0x18dc3de822101c2 0x81c4d685cd0c16 0x5c42d482030c4e) (w 0x11642f985b102ee 0x9c40d4c49805a 0x2d145bc8112992f 0x18dc3de822101c2)))) (q (q (q (w 0x189c14489ad108a 0x160c2e185c9027a 0x44e2f985b10c1e 0xa3c09e81c31a49) (w 0xb54169813c96f3 0x211411080e10b56 0x2de431385c7135a 0x312408982b50c16)) (q (w 0x132c49185f30b62 0x128c5b0845907f6 0x1ee459583d50afe 0x188631080c7005a) (w 0x329c422c3f919a9 0x329c26884bf07aa 0x18863108d3f005a 0x18142c187d10c4d))) (q (q (w 0xfec2d386af0b96 0x2d923e8c02d018e 0xcfc01b89ef0062 0x3356214848f07ae) (w 0x335463f4cd799fa 0x10145308b9899ab 0x31c5008d3f1206 0x18c4310832109a2)) (q (w 0x295457283d69733 0x1abc3e885cb0c16 0x13444af80c7172e 0x2e640168ac50776) (w 0x23721ddc6210642 0x31c1dd88cd19ae 0xb431a8621071e 0x2112160c6350582)))))))) (q (q (q (q (q (q (w 0x12fc16083bb880a 0xb065cc84d1005a 0x260461180cd192d 0x10a43788a311236) (w 0x44c3058b788fa3 0x1cd42c9859b0c4e 0x31fc62485290fa2 0x130c1d087bd0086)) (q (w 0x25941fd843d08b2 0x2e64318838f091e 0x26bc063889d194e 0x257c408888d1982) (w 0x23a4268802d0c42 0x33541608637132a 0x31c160889d135e 0x44e310838f005a))) (q (q (w 0x116c66583830cc9 0xcf4265805908b2 0x257c2d3806d0742 0x26542bf8b731702) (w 0x13440168a01194e 0x1b608986210642 0x4940a286310fdd 0x3a421489ef0583)) (q (w 0xf5c19f8c830076 0x12fc69f8629080a 0xe3c016848f018e 0x173a261c06d0c42) (w 0x34fc2e5857b0cb2 0x27bc19f8c4e8aff 0x3a464184290582 0x1ee4588839f0076)))) (q (q (q (w 0x31c69f8629099e 0xe3c268802d091e 0x130c03686210642 0x196630d8d48899f) (w 0x236a332c63510f5 0x18d43f546598cb2 0x10a409289ee8fa3 0x257e31a88dc908b)) (q (w 0x257c42281450fa1 0x33f43328967067e 0xb42478ac51606 0x44c3108321071e) (w 0x31c01d84cf0986 0x32d41dc402d80da 0xb40bd817502f2 0x1b426883ba805b))) (q (q (w 0x1f1a016c02d0986 0x18d4466406d8c6a 0x44e0a5802c818f 0xb42048407194d) (w 0x44e0898ca68643 0x184416982b50b55 0x26b409e85f316e6 0x91c070898b1402)) (q (w 0x173c2e581c50492 0xf44016861d0c32 0x44c3dc85b10642 0x18441c186268773) (w 0x173c124813d1a76 0xee42928a010e3a 0x926089802d0642 0x2e6c148868508c1))))) (q (q (q (q (w 0x4f419e860d0c22 0x16a42d3861f0c2e 0x280438e8c730492 0xf4401683b90a4a) (w 0x92608987b90642 0x302c5a48a771979 0x91c2e286f301c2 0xcfc44e86af1302)) (q (w 0x169c09e83d71802 0xc841e8859b0b52 0x92424787b90a5e 0x280438e8c7f135e) (w 0xda1c1c113005a 0xf441eb8c0100a2 0x1cd4390867480a3 0x76402883390ece))) (q (q (w 0x157c66080e10a52 0x173c2e58b73048e 0x26b45538c7f0706 0xc841e8802d1402) (w 0x52c12481130f72 0x18dc458402d805a 0x26c43794113805a 0xd1c28787710b36)) (q (w 0xf8c3cb42498a52 0x110428a831b0d8e 0x35ec17589c709c2 0x904361813d04e6) (w 0x1694070873f048e 0x189466f81d503b2 0x1b7c38187331496 0x17cc2a587250e3e)))) (q (q (q (w 0xe5465385b11402 0xbae29b85290226 0x18e45ff842f09c1 0x7542d2873d0e82) (w 0x1ccc66f815903ba 0xe54392871f0e06 0x10bc13388008643 0x7740ea8a1a8707)) (q (w 0xbc44d589c68773 0x1ce432587030777 0xe0c1dc8cdf0e76 0x112c2ec44c3872a) (w 0x109439a8b171462 0x18e41dc89df19be 0x24842618129024e 0xc5c1a1834b0642))) (q (q (w 0x329c2d8853705d6 0x2a2a190c5290226 0x28c426a8c230896 0x238a1dcc5930e6a) (w 0x7741dd44c38c6e 0x49c1c143bb8252 0x13841dc84da8707 0x19043b086cf084a)) (q (w 0xa41a183bb0706 0x247c490854d0a96 0x1ce432587210e06 0xc842c9873b0e6a) (w 0x172c2af86050b06 0x30041d285a70b9e 0x123c2948249113a 0x17cc2518995194e)))))) (q (q (q (q (w 0x44c1ca84c31402 0x330455389af18fe 0x14bc6024321935a 0x15dc5b985a71802) (w 0x329c500802d0642 0x1e5a190c4a3132a 0xe0e08980770c6e 0xee63138605132d)) (q (w 0xcfc1a384c71981 0x123c63f8429129a 0x2804257889d07b6 0x2a9c20a89af072a) (w 0x329c25189950642 0xe0c1ddc52f0226 0x2714120813c884b 0x28042bb89bb032e))) (q (q (w 0x271409e44c3994e 0x28042e48241048a 0x30e411144c7994e 0x8840e784cf99be) (w 0x157c5538529135e 0x130c66084c70b9a 0x10641e08c7f0a5e 0xe1421280e10776)) (q (w 0x128c08983211246 0xc860168ca7132a 0x2721ddc529099d 0x1066190889f158a) (w 0xb44418ac50ad5 0xec41dd44258642 0x133e2158c828777 0x18c4485889b1589)))) (q (q (q (w 0x6434944d18642 0xc82287c00f002a 0x15dc53345158a46 0x1f2c06988648c43) (w 0xb0407446418c62 0x1bbc4f684e10ceb 0x10a420c8425072a 0x18a425689f9099e)) (q (w 0xc8425f83390676 0x86451b82428d0b 0x1c14380868b14ee 0x3a416081d909c2) (w 0x15740bf819f01c2 0x26042688641067e 0x10a434287711236 0x18a41ca84cf0a5e))) (w 0x130421289f90832 0xcec19c84ad097e 0x130628a8321091e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961887142624318423302241),(3,14499438098204019736582),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(22,1695873),(23,38687803191187703490355222),(26,3383424),(27,1035947225669755014),(28,10536566800),(29,1753174),(38,14362787926),(40,75264118800224598531629260),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(48,1121528814205796553),(52,923333041904107668),(53,136354542829625),(54,131951596937240),(62,1080943082922958895),(64,74962256289190918019350625),(68,74961887142613322904313953),(70,7160007532965636818155544122769437),(74,829454586886590367537233018959),(77,569520124743288401009486790768),(78,16644055146),(81,194075681620024),(86,116010826260627),(88,1080977169931173935),(90,111225898279992691517685777),(91,1116992773615460380),(92,25942769225122153660684405521167855167062856146970),(99,131955757686870),(110,10336018579),(111,109412029908202684592807978),(112,1425454),(116,16644055098),(129,819741449146253359),(130,819741454247182390),(132,132505983885488),(134,13577312604388730871887),(135,1049465171377447046),(137,15033442382),(144,1121528812863414441),(156,4722848401019082522671),(158,1008905284121591937),(166,4722911480553876881456),(173,8892357580805170053314),(175,9150458859502760444038),(176,873792345753075846),(177,136354542321692),(178,124804368777350),(179,911232676960712175905661231149),(180,14905419600110310195234),(181,1121514516997619865),(182,873793445264703622),(183,873797843311214726),(190,107214464712872),(199,10846928735012546469894),(200,10847144907794660253702),(201,4722884455657577725994),(203,1121523315976298665),(205,127008761110697),(208,1040455773166362759),(210,8523413684433464967302),(211,1035937327380496551),(212,1035927981128999046),(220,136903694917816),(230,487304290122605574901487157182466651111458),(235,11142099159290017587238),(239,7933036814229268684846),(240,2150183021712667094620374800023562),(241,10994736881380184383498),(243,11678351531),(244,11544125578),(245,11678343306),(252,136351656902713),(255,616566683599825472980766023874),(256,1116991675178483841),(257,1099010814994915499),(262,1121528813870096557),(264,98967590600818),(271,96768433111086),(280,118761685926071),(286,2271877479334687806636249575604240),(289,109411771653779054783848495),(292,4888575732296960671438803516973135),(295,131953275027600),(296,596758434119136656263451410584),(299,75264524556531677361733805),(304,797233352922775664),(308,11289668611578937106450),(309,8302012232500166361208),(311,12081062034),(312,12215279762),(314,2596428233943016878787258321485853),(319,9150404798711757217846),(322,126034796609696959604080660),(334,1121526614914212056),(341,1121528813869990061),(351,824256598410469415),(352,9150598441400703344667),(358,2332704912893443004169322554957849),(365,1121523315305160857),(368,98967590600762),(369,1441222253261217809),(373,20462996767273897520049300476042774771490009694267),(384,247606446115881701997610811420),(390,11806492730052850417711),(400,15034163329),(404,8412539555311223431340),(405,14794739153262386675778),(408,19109680895795185690677187267669344262),(423,12027664488512367419398),(424,846849518089030855946956030024),(425,14352026303791855362054),(427,188030850195478),(428,132505044328583),(432,1040455772629491847),(433,8855473083357954695207),(434,101167352111273),(435,69823436044572409723961478),(436,64685206127272410331078795),(437,315820256189025230137557275438762998030480),(445,14832787611),(447,103916131229862),(449,123154967044143),(456,2028466290842674116885172300431366),(459,13356379571894910541866),(462,1427404240209083502869363181046295735891935266),(464,13691871370),(465,9187577558973267247304),(468,1630361895557636173),(472,11812593707),(475,113813078196362),(476,616566986052605272327240253616),(477,435807788576295076085728239695),(478,64987400589598832329089163),(479,70375254491216),(481,596757225045801650684908077250),(482,6510313560),(486,1504246261309063238),(487,7933036814229268979851),(488,13960339651),(489,936859786455957582),(503,118761685639303),(510,8412670175645416308881),(513,68916594069877852527411339),(518,8412728724089973784721),(519,401447),(521,9187577558973266985127),(522,8892357580805304238225),(524,1026940025743351914),(528,2028466291749516060052333485178886),(530,1026940025743351886),(533,136905372737650),(534,94907429023652301324623898),(536,12470404365078758055954),(538,14363033811),(539,117661972979858),(540,14228807826),(541,14363025554),(543,103370832354893808502767703),(547,931043344366741608341088698420),(548,1441222257623244817),(550,8523413693231168536710),(558,127008760193063),(562,1117025214175502509),(565,12416573609),(566,1080977169931051089),(568,9150287705671201398812),(570,1116976276981891161),(571,1540279456911474758),(572,1540279456911474710),(573,1540279456911376406),(574,1540278906820018198),(575,1026940026482221263),(593,15033983105),(597,2434136767347830231678982132613144),(600,11745411227),(605,8412692696941886718105),(608,132505715515521),(609,71335146770961850973937793),(610,11812552750),(611,71334888489514972053102721),(613,9187505488733100589209),(615,132506251698290),(616,8486529213932137095270),(617,9150666051479267893455),(621,1558296054712647754),(622,1558296054712647706),(623,1558296054712582170),(624,1558295504352788506),(631,123314123386407213708361757),(632,70374918840387),(633,247616118703174372530829410332),(636,963152109616575732607795412998),(641,123160135016604),(642,12765583798204147130397),(643,12618009843415447429145),(644,1585333595798102089),(645,34760011924705551143452694),(646,13577348635934461648913),(647,16644595841),(650,14564335745),(651,1121523315976560841),(652,1585337444088905816),(653,1585337444088905808),(654,1585337444088873040),(659,123324084731801904668377138),(661,194620672491619),(662,194621209362531),(663,227),(684,75264192600716640590938286),(693,136353267327054),(694,136904768725208),(695,72846340947976033335263408),(696,2271889873848535090615370251567138),(697,9187564032778806075537),(698,13282196226605859799080),(703,5030621959227740592161417774366849),(706,113259361812527),(707,1080992019110232232),(708,1117020816129196200),(709,1117024664621220008),(710,72846193301955953345216706),(720,123155772055610),(721,500915750973232424705161973518060919259202),(722,1639371844329504812),(725,4665508860988368640801199012380719),(727,131957301805228),(747,747785909949320968928634470447),(756,33853944681719847509622818),(757,1675405039931916340),(760,136355885252788),(765,911162559004888571988586995760),(768,9187473962986691526857),(778,8523422706478744207567),(781,11585037196439035723823),(784,136905372786883),(786,12322906976431257542726),(788,16644055130),(789,3539072),(796,14351864145614343323654),(797,1035945575932575878),(798,14315123789751604543522),(799,14942159955973048975366),(800,9150404799263660498967),(801,15089887040847405711394),(802,3449143),(803,69521167655635012883234963),(804,2810167),(805,3547451),(806,75264635254997872939532440),(808,3318031),(809,3350799),(810,968374534997622918),(811,3514641),(812,777473496689163775217479573531),(813,3186967),(814,75264487744095128357609640),(816,569517707998561919610821771410),(818,16107184186),(819,3514653),(820,3547421),(821,14499591230488700059682),(822,127008090284167),(823,14794739135668052885538),(824,14499591248083033849922),(825,3187043),(826,1117016411303796763),(827,3186983),(829,2150183023526277184971203076702218),(830,927820694585819217),(832,3187015),(833,7600716163088030679087),(835,1116992772810154000),(836,1049431081818857606),(837,3547439),(838,1121528264047395029),(839,14429905050),(840,3219763),(842,113259362074671),(843,3383607),(844,163354646046384696539016463816118745096239),(845,1035945575462789254),(848,3547447),(849,614054529363309102598229131288),(850,3350841),(851,1441222257623359536),(852,3416379),(854,8486150848334338334799),(855,9187564033879257505968),(856,70372502659089),(857,16175112241),(858,80273610948675),(860,13577452218726092701775),(861,111230030769542853118722102),(862,75264524642109967430238414),(863,1639371844329496620),(864,3547457),(866,2028448957264014187361744988487686),(867,14647165200672710262850),(868,3318099),(869,14942313105852063088706),(870,1035908187906162790),(871,15052993570294320398402),(872,80273610948722),(873,247614002861602096447494873094),(874,15089945614031377539106),(875,136903694680245),(878,3481935),(879,3514703),(881,3187027),(883,1080944184179867760),(884,75264635367607107359219900),(885,702641815480746012),(886,3383639),(888,3449175),(890,3514711),(892,111829881547431942942285874),(893,13024189478963041935386),(894,1121520016703504534),(897,3514715),(899,576522881220673615),(901,1116972981198831736),(903,4464634536726706651192),(904,8486321992267675230262),(905,65289853522526062416937096),(906,80273610948714),(907,12282183815),(908,15906513073),(912,3449191),(913,8744783628215627874498),(917,9150666047630170783802),(920,127005405601927),(921,3416427),(923,1562808451506913354),(930,576493741612023834),(932,130307229155533),(933,114363102478407),(934,576491542320398358),(935,648571678695759951),(936,1855553419180703773),(937,35063091988392191936053318),(938,1013411633199218856),(941,100949254004974105169363023),(945,2842959),(948,1008923428546789520),(949,1441222253462618141),(950,4722848418613416312911),(951,117270269065076169429549090),(952,103367400792108542938767439),(953,118211460325511),(954,3408000),(955,3440768),(956,3473536),(957,118211392749703),(958,13761721467540317995042),(962,7583793199),(963,136904768422005),(967,2454431560583041301546289728946210),(973,70375254491224),(981,684627416971264024),(982,4722911480553474293816),(999,8486331036855090684078),(1000,131951865372700),(1006,11807033199947460640816),(1016,13208413748962376736809),(1017,13208805619304965660770),(1019,819735405792378934),(1021,80273610948666),(1025,4722875446807511892016),(1027,927821796849270862),(1028,136903694655641),(1029,963869287847886934),(1031,80273610948698),(1033,1008905284121591904),(1035,64080595611984007657504902),(1037,13761568335255637671942),(1039,38690090862199362336251929),(1041,614091105752709608941368705218),(1043,284757342233196325944452268058),(1045,13577348635934797389872),(1046,2028404384168011861222356129300486),(1047,9187582063123053093072),(1049,101167352152230),(1051,70126220951324129169359015),(1052,8855486620552029077654),(1053,113259965956124),(1054,12987084341976316370961),(1055,1117024664621359281),(1056,8590426160),(1057,136904701575337),(1060,10268131344),(1065,134156258082877),(1078,1008923972396064826),(1099,175933739761724),(1102,123159664664662),(1121,927827290380263451),(1128,8412589094907057373352),(1145,1117005966950277167),(1164,1639370194860736556),(1165,12618090910408166268950),(1166,7969961822627082592394),(1167,196819561537603),(1168,196819561537571),(1169,1026942225639678146),(1170,13893189833),(1171,1116971880479072305),(1172,35063091961364546388115530),(1173,123707272380432),(1174,9150621011627119288416),(1175,9150621011629736509529),(1176,8120623152),(1177,74962256181087484129321052),(1178,113813212446865),(1179,576511335945879578),(1180,3449209),(1181,136349978918928),(1182,4722911482203211235376),(1183,1585329197751664657),(1184,3383599),(1185,15200662114420499546160),(1186,38689869442725882091987023),(1187,576527280542253112),(1188,8486186877131357364311),(1189,70375254458448),(1191,96768432398353),(1192,12282183766),(1193,1008885487811289135),(1194,2028448957264014187371642338213922),(1195,3481959),(1196,4722884455657577693222),(1197,576527279736946744),(1198,544999334170386520),(1199,16107184218),(1200,100615380738099),(1201,74962256293719262832951494),(1204,113813212455110),(1205,1040456872678252694),(1206,12618550336945597931607),(1207,11142297321521979711530),(1208,269902968788123804504984715298),(1209,13893156945),(1210,175929444204591),(1211,1080949679992873053),(1212,3506304),(1213,26599578134316626766872598),(1214,1080949679992578107),(1215,13960339527),(1216,12618090910408166268998),(1217,101167352135703),(1218,100617260548135),(1219,436899747295887408),(1220,132502963167313),(1222,827042477460455760500823244872),(1223,932354531118497878),(1224,123708951281809),(1225,1396182408629731366),(1226,15369764993),(1227,132506722082992),(1228,118211393167510),(1229,132502896615594),(1230,2629947),(1231,1044962122311065775),(1232,1121523864993988761),(1233,8296332496021207130562548075782162),(1234,3514721),(1235,38689205292379184675807249),(1236,9187577554574884929689),(1238,15033442362),(1239,15033442394),(1241,1026944424931295426),(1242,576493191252230170),(1243,3481903),(1244,8412728724089973891266),(1245,1121528814205984944),(1246,103915661418669),(1247,118207567044679),(1248,96723215973965199523151919),(1249,72846193360509896266252482),(1250,1121526065158389941),(1251,12765628834750780792858),(1252,123709554401361),(1253,69521204589671502350762184),(1254,96768768712843),(1255,103371644007116257754800150),(1256,1040432131183337622),(1257,9150593984536427307062),(1258,2892119),(1259,1121530462063755417),(1260,13087727702),(1261,1117015865104793657),(1262,1121496924475826326),(1263,14315123807345938333762),(1264,1504253408134668358),(1265,123616539322239865447612450),(1266,7158160941804285935750),(1267,14430003350),(1268,18136064262251954405949466),(1269,127005875372207),(1270,3416411),(1272,9187564039927108223160),(1273,127008023118031),(1274,576524531696156754),(1275,15571148998),(1276,136353804197974),(1277,1085491220087185486),(1278,2170475350252355925755882562535503),(1279,132505111470256),(1280,16644833409),(1281,2941271),(1282,31435871735624144177905702),(1283,127005875364010),(1284,1035891143059628115),(1285,126450683011155),(1286,126454307012669),(1287,10469916733),(1288,15503745190),(1289,8486470661086043586694),(1290,101167351947411),(1291,7932924192900087103622),(1292,1008869545362612320),(1294,14429667463),(1295,972895731307700371),(1296,9150670557827942449320),(1297,16443138194),(1298,16711983288),(1299,132505715417264),(1300,3481969),(1301,4169211884478937636886),(1302,1693423836756484184),(1303,11745411121),(1304,3449203),(1305,833263249520951440),(1306,1035927975893524519),(1308,1080992019110232231),(1309,226507985748024),(1310,1121528813870317752),(1311,963870386017198219),(1312,53330005327897),(1313,1117024664621359272),(1314,2170465435547780508135207559380998),(1315,576493741612089370),(1316,1261591),(1317,3416435),(1318,100616455241779),(1319,136346555850807),(1320,66526963761232),(1321,114363102060679),(1323,136349642858551),(1324,1445688469694529562),(1325,136351119769643),(1326,131957033476281),(1327,11585073225236054728730),(1328,614091105752709606192388309186),(1329,972895730905047175),(1330,66526963794000),(1331,15571148995),(1332,576514084724908058),(1333,810742502202146832),(1334,576514084724932637),(1335,136352528539703),(1336,13651108582383788974135),(1337,136355885293748),(1338,576487143736950822),(1339,3481963),(1340,1121528813870055605),(1341,100615649837142),(1342,53330273763357),(1343,118211661455507),(1344,819734300642910255),(1345,851277098206748689),(1346,8892339564757392785560),(1347,1121528813870399654),(1348,571997214079711165617330774162),(1349,35063092006408789468790858),(1350,13355929156955920621615),(1351,1085497268072218825),(1352,1630433364417462346),(1353,66528037232687),(1354,1085497267669303441),(1355,1072111691360620170398830813226),(1356,111829918476942290041921591),(1357,873799495061913738),(1358,1085491220020134095),(1359,131953073455153),(1360,123708951314577),(1361,131951059410991),(1362,136905573990505),(1363,15033442410),(1364,109412029912708484048576559),(1365,12013715603),(1366,4722884429816101527578),(1367,127008023109834),(1368,118211594215559),(1369,1932092624492609558),(1370,8486470663288824971398),(1371,96768768565387),(1372,2596448045215476163395107301294146),(1373,1080963428250878096),(1374,74962293209726508034818248),(1375,8412728726839155589314),(1376,103915929870492),(1377,125358755668103),(1378,9187505493132019597506),(1379,136351858401432),(1380,4722911480553876947000),(1381,103371643597287042329468950),(1382,114363102093451),(1383,136904768684149),(1384,136903694680169),(1385,136903694032953),(1386,454635022720153215127120197213664087130129),(1387,75264487681039784630943883),(1388,1914089222441615402),(1389,14564319433),(1390,1695939),(1391,9003074067446503940253),(1392,8486326530506415587462),(1393,91277847448039477437923375),(1395,8892357587952331268290),(1396,11812519982),(1397,8486497687085747134664),(1398,886434589258986293865833160751),(1399,4103511361042210280158765329497078970909524002),(1400,123314123386405014953541657),(1401,1117024664621293736),(1402,7158165463545855164550),(1403,1117015867252736089),(1404,119310837670039),(1405,113812742299787),(1406,136905573990569),(1407,828762948898070675),(1408,1103483625746530456),(1409,1121528813870391501),(1410,1121515066753458342),(1411,38689205292383034577305622),(1412,7505387856700126030729720984199195),(1413,73752592532275843088703636),(1414,1121528813870252208),(1415,3579060207452397428761),(1416,8412728726838417309849),(1417,7896134288640320413774),(1418,113650834045464184061886489),(1420,968375087236817043),(1421,72846340898429289400500397),(1422,1085494518219399318),(1423,13960339531),(1424,69521167655635563243274390),(1425,16443400371),(1426,1085494518957400233),(1427,297137347494716231541116469282),(1428,1035925232752582790),(1429,132506252337354),(1430,9187577559523492823249),(1431,2312442300053332916468614301057042),(1432,13208332681419566997542),(1433,15200693639617891115056),(1434,1085494518890553551),(1435,69521204589670402503540930),(1436,136903627759817),(1437,70428415458710187276583046),(1438,1585329197751697487),(1439,1121523865061089449),(1440,1121520017039089872),(1441,126456924520550),(1442,8486331036855090659496),(1443,616566985757439349450776002744),(1444,8560329705972183711912),(1445,13208413754460270772294),(1446,12987084341976249262157),(1447,131949046145041),(1448,1117005969499996217),(1449,1121523315976364201),(1450,70126220951341723301773506),(1451,1121530463808970968),(1452,118209849516210),(1453,100616455241874),(1454,14315123789751940145186),(1455,100617193644201),(1456,8892357580805304344770),(1457,72846045709979068413575297),(1458,1228827),(1459,11142090152090762821673),(1460,132505111339181),(1461,1080981022584717456),(1462,945838393240854617),(1463,100949475365906288218857546),(1464,1040450275608510671),(1465,1121528814205984976),(1466,1121528813870317781),(1467,14161199251),(1469,1639371844329545772),(1470,1441214006856900633),(1471,8892393607397393498168),(1472,1121528813870252205),(1473,1441222253462593561),(1474,118761685827767),(1475,10470252679),(1476,1878060425422848074),(1477,118761684885575),(1478,1508769654561849426),(1479,9150404814659709632569),(1480,2941275),(1481,9150670557827942441133),(1482,110016271317445334008168491),(1483,8486466158589753491595),(1485,616566985941897781339550613689),(1486,411078048925822023393198867443441444667426),(1487,1666466560019808338),(1488,134155184078957),(1489,1103483076057931942),(1490,131957301805227),(1491,75264524615082871973601474),(1492,4381495706021261461097490666356870),(1493,11879317564),(1494,118761684885527),(1495,114363101438023),(1496,14905419600110645796898),(1497,4722848400468722704410),(1498,109411734719758510718410799),(1499,118761685926041),(1500,1080934835176530003),(1501,1026942224498704541),(1502,111829881506892948957519927),(1503,819754099772031030),(1504,1121523315976626377),(1505,122105197364106410166902818),(1506,118761685942470),(1507,127008090284233),(1508,27203930336646697224339496),(1509,1085494518957547718),(1510,38689205305894383349358621),(1511,13355924648406880313355),(1512,132506990485703),(1513,132506990485680),(1514,1044962122311327951),(1515,128106460790951),(1516,8117540232631461486671),(1517,9731719196),(1518,203417369329699),(1519,1040455772025577647),(1520,1002761658545695085601533558850),(1521,916177787583101432530488442964),(1522,118761685434439),(1523,13318999609771288756258),(1524,132502896590993),(1525,127008761258150),(1526,1040450275608019079),(1527,226507985715248),(1528,1035927981598785670),(1529,15503646855),(1530,136905572950073),(1531,14430118089),(1532,1666466566462398514),(1533,594245071879327059109264850984),(1534,8892366589103936454790),(1535,122407096840672632358789126),(1536,9187505488733838868674),(1537,11745411210),(1538,70126220951343373106135234),(1539,1121523865061097589),(1540,932346290217803914),(1541,136904768413877),(1542,911193692718559914615343013959),(1543,247610677356250354299502420008),(1544,9187564043226247192749),(1545,8855446076609772716209),(1546,4722884447410435317786),(1547,11677589521),(1548,221207),(1549,1121520016703463627),(1550,123616022660287261533495302),(1551,118761685901513),(1552,114363102494858),(1553,112443752355270242096283730),(1554,9187582055974079889602),(1555,132502896558225),(1556,1040449725517127863),(1557,1044962122311000233),(1558,14564352146),(1559,12765664862997775466522),(1560,12349530259),(1561,1040428282691272873),(1562,2332742055024220923773504356761679),(1563,8265118744350733107257),(1565,13651113095330338922551),(1566,824254949143756935),(1567,4722636731286102032410),(1568,4722614207239979999254),(1569,968389931650171026),(1570,14497276099),(1571,8265109701964690702432),(1573,1441222253462552605),(1574,1035927981598662790),(1575,13893157002),(1576,8265082711149895884847),(1577,3367548648892260790728930442054176270729756678),(1578,65289853396423623583121544),(1579,1040432681274695830),(1580,873794544776331398),(1581,118207634554904),(1582,1040455773166624934),(1583,69823804979453883109982342),(1584,15369437304),(1585,8486326528305781686406),(1586,10537025560),(1587,2089335797133173826439968242941962),(1588,11437499272096421175334),(1589,8855446083207043825808),(1590,123705461194890),(1591,8486470661088258211974),(1592,1878064824006098994),(1594,125908511481958),(1595,70428415467721786926940354),(1596,5030634338326197174999436398035138),(1597,136904768684245),(1598,1008923974476578905),(1599,15033442418),(1600,1008889887065841751),(1601,16644055154),(1602,128104917229737),(1603,15637799081),(1604,13893181578),(1605,1121514518809747640),(1606,8560298174177856389209),(1607,1121522216330772632),(1608,752181411381821518),(1609,8855364996965891448886),(1610,1008925627905581208),(1612,175928370495544),(1613,7933036814229268979878),(1614,13208386729564038815782),(1615,153825742750172195952898288667683769876514),(1616,1026919682966642856),(1617,7600761199081552486428),(1618,15906463915),(1619,16107962497),(1620,13208337187767973437478),(1621,108203104088588605979025455),(1622,11812593703),(1623,134702523932822),(1624,8486331036855224877224),(1625,16175112368),(1626,16175112400),(1627,614091105974070521880817033383),(1628,74962293209725405503029423),(1629,10537320595),(1631,1035945575932051590),(1632,126458870636646),(1633,9150666051479267508390),(1634,8855450582408893153424),(1635,2028374673607142817089751238328326),(1636,247606446115881703097323814922),(1637,1121530463808970936),(1638,136347495292971),(1639,873798944769106058),(1640,8265069165717538734161),(1641,1117019159076413545),(1644,103371422682229364935557142),(1645,12618581870388051640342),(1646,1085494518152093871),(1647,13355924648408021327914),(1648,1117027412192166038),(1649,833266548190077079),(1650,968375087236792473),(1651,13651113095330339184727),(1652,124806650757288),(1653,1026919682631073959),(1654,927820695726858321),(1655,1540348726412509251),(1656,7859263338288086687922),(1657,13872496542763753201720),(1658,132503433502889),(1659,136903225057464),(1660,113260167282715),(1661,284758551638698843234070356047),(1662,16107184242),(1663,114363102232747),(1664,1040432681274720431),(1665,1040449723772100783),(1666,11437499272096421175318),(1667,1080981566971076691),(1668,98967590600810),(1669,131948911910955),(1670,927840490828922958),(1671,8486430115490425069607),(1673,75264524642109965081100456),(1674,1035891143395270746),(1675,98967590600794),(1676,616566986089552809718844162242),(1677,100059182391339),(1679,1008889887535808604),(1681,96768768704647),(1683,8855473044873370263623),(1684,1035926881885814886),(1686,13651108582381641228307),(1687,9150512885652569923662),(1688,1008919575893114927),(1689,1441222257086529583),(1690,11437247068317056942099),(1691,1085481321462112361),(1694,16711983320),(1695,16644964481),(1697,1116976276981882938),(1698,136903694672053),(1701,511805949951477854229682835761996606349346),(1703,828762947891437703),(1704,1010195646232350740450671951938),(1705,10847144907794660253719),(1706,9150666051479267565734),(1707,411078048925814595148352666896638757109794),(1708,7342512083313423121744144143638577),(1709,1914089222441812010),(1710,927820695726727249),(1711,11843327642267988451354),(1712,1121530462734844057),(1717,15975398314228970872870),(1719,1035941725963935914),(1720,1657386792259280913),(1722,1040450275608486038),(1723,18777373921608059924081185396179214370),(1724,111230326070596805665177648),(1725,112443752355270242096021554),(1726,10884029392041627942946),(1728,132505111232685),(1729,132506722214096),(1731,1026940026280861894),(1732,15975398314778928013338),(1733,8523422702080295076047),(1734,13023919262985399754778),(1736,129757137567861),(1737,891425031574052344718489354278),(1738,8855401009271242760281),(1739,963853889651286074),(1740,8523269561548874596490),(1741,8486466158036507517062),(1743,75264672261099652355055810),(1744,503637843795665278203456558679590902759458),(1745,1117005966950203439),(1748,963853891262038105),(1749,1035913683047768091),(1750,74962256293718160435437736),(1751,487301631484064890391735115939970007236679),(1752,9150593952648576835612),(1754,1117015867252219962),(1755,1116958684795871261),(1757,4464621029226359152665),(1758,5608467799828595679289),(1761,114363102224523),(1763,116010759012502),(1764,932341339932147846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc84109814b0afd 0xa4c5d1457f8a2a 0x1a160cf837f0c4e 0xbec52f899d0615) (w 0x7e431887ef10ca 0x89c07481450292 0x80434285150b9e 0x7142bf80e10482)) (q (w 0xc8428a85cf0b96 0x2afc1c48c048aff 0xb042bf4685867a 0xb434284fb0b4e) (w 0x32d428784c10642 0x15fe31480e90a2a 0x12cc268824913f1 0x18a42bf88230666))) (q (q (w 0x123c65a809d0a5e 0xc8426784c10a2a 0x1306287802d0ad6 0x5ec0ba81790401) (w 0x134631888648403 0x188444582491685 0x2b1420c800f110e 0x133c28a848f084a)) (q (w 0x106619084c1096a 0x1f0c42e82bb0615 0x10944c189ce884b 0x1c1437f86c10de2) (w 0xc0c1448dab09c2 0x241443b8a0b072a 0xb445b8d2911b2 0x297c42f442585ea)))) (q (q (q (w 0x4940bf864b06fe 0x21e43f48a050dee 0xbd412484290ee2 0xabc42a457f868e) (w 0xc2c23d82bb0192 0x1c9c39286c10dea 0x236c3dd85290a96 0xc0c17a83470afe)) (q (w 0x280c4e7457f8512 0xabc0bf80c90a9a 0x25ea144c28906fe 0x214406982bb04c6) (w 0x21ac21485290512 0x15fc45788b90f6e 0x92468b4289805a 0x10941448d0d1a12))) (q (q (w 0x1814305862716d2 0x172c113855f038a 0x1af427d85a70b9e 0x32d401d852f0832) (w 0x133c26084b50992 0x1454190848f005a 0xa26318890a8493 0x218462b860b133d)) (q (w 0x4943324419920e 0xc840a287d1084b 0x18d448344c18492 0x27b426084e08a2b) (w 0x10a424784790dde 0x12d4063839519fa 0x130612483211a7e 0x10622bfcb65104d))))) (q (q (q (q (w 0x324069857f0c6a 0x123c67e852f0982 0x132403684b5018e 0xe5412483211a7e) (w 0x18d40a5807c8833 0x106407083210492 0xc8613189e880fb 0x1f6124807d12bd)) (q (w 0x106601686351175 0x106403e86351219 0x14a45c6407d8492 0x136a124c4290eb6) (w 0xd1c21483cd0ec6 0x13060a48ca6879b 0x18d42bfc3951219 0x3624430468592be))) (q (q (w 0x1574270819f0e0a 0x33f429782fb0852 0x1a1460b86350cca 0xd1c28a833f12be) (w 0x5143e886350f42 0x5143e88425194e 0x329c0a5895f194e 0x1a160a58ca6884b)) (q (w 0x257a349c6251219 0x13b436246c39772 0xe4427084db0246 0x334068849b0926) (w 0x1bc4361847d08ee 0x1a4c36c86db13da 0x208421281450fa2 0xf6c31a88f91142)))) (q (q (q (w 0x257c653807d0a4a 0x1382091c4c100da 0x27b433281250afe 0x51434987d10db2) (w 0x1f4653852507b6 0x122420f863512be 0x1f431a8123119a 0x33f468286648937)) (q (w 0x1b8443086a10576 0x126c064869301ee 0x329c03e852507b6 0x2334260806d12be) (w 0x2f1224dc6350246 0x1a145b5849b067e 0x18d40168123119a 0x48e653807d0a4a))) (q (q (w 0x1bc423e8d0719f9 0x1b406986930db6 0x329c063895f0292 0x15f44fb449b8c6a) (w 0x126c19f83470a2a 0x48c4d98d3f10c2 0x329c47d88a3018e 0x1094063449b8c6a)) (q (w 0x3460688390884b 0x136c23e84930122 0x341c4c0806d0bba 0x183467e82d70bc2) (w 0x23e4410807d0c26 0x228c4d9836d09c6 0x48c4af863511f6 0xe4669f80c7194e)))))) (q (q (q (q (q (w 0x11f4249811f01a1 0x341c4c083cd09ba 0xdb427188f91042 0x18d447d88a31366) (w 0x48c27e87d112be 0x1b467e80c7194e 0xe442be81490a2a 0x1b6c4f68a4b0de2)) (q (w 0x126c21286930db2 0x48c4af89b31a7e 0x18d465388fb1146 0x157c61a890c81a3) (w 0x48c4af84e30c6a 0x341c2b6851519fa 0x1f469f80c719fa 0x267c60b411f8246))) (q (q (w 0xe5428580d310c2 0x47c2be890d0a5e 0x257c2718d3f19fa 0x1b40a587a1018e) (w 0x228c09189b30292 0x1b6653863511f6 0x156c0e3802b0079 0x14542be8613071a)) (q (w 0x524036833f068e 0x1f40a580d107b6 0x329c09189b31a7e 0x31c31a88fb1146) (w 0x48c4d984f70c02 0x329c31a88a311f6 0x94201ec07d1a7e 0xad4645406d8c46)))) (q (q (q (w 0x3466228886818f 0x47e5ab8c770c19 0x2cdc2bb84c30ab1 0x185c30c8bd11386) (w 0xb469e811f0bda 0x271a091c07d090e 0x1b7438186251392 0x7e4682869d0d3e)) (q (w 0x280426880e9013a 0xcfc06480f70246 0x14bc2438bb70912 0xf403e80d10076) (w 0x28020e3c429083e 0x181c03642518cea 0x34f44f88ae71386 0x19342f685ef00fa))) (q (q (w 0x47a036c07d13e2 0x1f4622802d0c32 0x31142978122871b 0xec24480f700fa) (w 0x1f421481c704a2 0x31fa091c41f007a 0x48c64181c78856 0x2a0c68b4123807a)) (q (w 0x2bf414886270b92 0x17b42308b2d0c1a 0x27c469e89c30a4a 0x26cc2c0856c84a3) (w 0x52c3ca82510723 0x48c314807d1a7a 0x48c445803d083e 0x9041c180e084a3))))) (q (q (q (q (w 0x9444d743cd827a 0x1f42b641238246 0x10541c142519402 0x131c070860d0bda) (w 0x1f412885cb0b9a 0x128c4ca8a01007a 0x10964e5843484a3 0x22742d584330cc1)) (q (w 0xeec3ad830501c2 0xa3c1ed85c9027a 0x2d1c31382b516c6 0x25421283390bda) (w 0x1f401689ad154e 0x128c4ca81230b62 0x16042af89af0be6 0x9442bb8cc10b06))) (q (q (w 0xeee5008c7f007a 0x1092249c5ed0849 0x16042bb83bb08a2 0xf403e802d04a2) (w 0xd2c5ff42519402 0x152c490891f09c2 0x17ac39087030ebe 0x164c54587350e72)) (q (w 0x9cc4d68c7f0a52 0xcf409e8cc1087a 0x157c2c085830aee 0x17cc2518995007a) (w 0xeee55383951402 0xe542948acf1515 0x280403e8c7f0937 0xcf41ad84348983)))) (q (q (q (w 0x13046608b750aaa 0x169c55383bb0a5e 0x1f4128859b0b52 0x26545008123007a) (w 0x2d5a128c9af0946 0x70c1e643bb8c2e 0x2d5c2f785770c26 0xeec5b984151376)) (q (w 0x1f45008b750946 0x1c7a1e6c995007a 0xeb42a582eb1712 0x22743ad834713fa) (w 0x26b42af8c77012a 0x1f401685cb0b9e 0x26bc1ca84a30246 0xf346608aa70a52))) (q (q (w 0xf45008251038e 0x2543ad889c85d7 0x1f4016855f18ee 0xe0a04accc10946) (w 0x4f42f680e10ae6 0x17344e2860d098e 0x280401e807d012a 0x48c17583db0946)) (q (w 0x71c1e68aa7135e 0x25601e8a0104a2 0x17cc03e809b0c25 0x2542c181211402) (w 0x28041e685b100fa 0x2a9461a4095807a 0xe34494889d0bc2 0xe54294809509c6))))))) (q (q (q (q (q (q (w 0x26bc091807d154e 0x9440e383cd1982 0x227204ac03d1402 0x1c842a58347023e) (w 0x164c2af85e10e6a 0xe5429484c11516 0x330404a859b154e 0x26bc12881c7079a)) (q (w 0x1f40168a010946 0x136a04ac123007a 0x2d0c1ca85290e6e 0x26cc007889f1116) (w 0x16042e1852509c6 0x21da04dc59b0a7e 0xe5438184e11b56 0x171c4a7413d828a))) (q (q (w 0xeec0a585250f3a 0x1ce42cb81cf053a 0x166c1ca849b027a 0x25421583bb0136) (w 0x4f603e803d0246 0x48c04d829d1385 0x14fc445842b0776 0x4f404a807d007a)) (q (w 0x10ac1dd809b18f6 0x1f401e8123012a 0x4f444f8d18827b 0x10ac1dd809b0a7e) (w 0x1f401e8123012a 0x222c124889e8137 0x15044e1889b01a2 0x14941ed860d0bc2)))) (q (q (q (w 0x25430c8c7b0856 0x1f4306807d007a 0x2dcc2a08ae6827b 0x4f45ab8a67038f) (w 0x25401e807d18f6 0x14a444f413d8136 0x226c06883470ea6 0x157c2f0860713e2)) (q (w 0x2e4427042498aee 0x49429483950a96 0xd1c434889f1116 0x6444d80d10dd6) (w 0x1182128c00f002a 0x30e33080c30876 0x1b7c3ad894f0f29 0x14a41a3854b0e4a))) (q (q (w 0xa744a7879c853b 0xa744a7879e853b 0x80c0618a1f0076 0x1724147806d060e) (w 0x270c313814907b6 0x9440a589b30a4a 0x157c0a2802d0c22 0x9242bb85810a7a)) (q (w 0x254215809b027a 0x1b603e803d0246 0x2f142af8c3513f1 0x2a3c5e885cb0512) (w 0x13dc30e89b30a42 0x804287812309c6 0x1b4314809d00fa 0x26e04a803d099e))))) (q (q (q (q (w 0x13440fc86410545 0x337447980e0827b 0xa242ae817f027a 0x52c01689f9068e) (w 0x1c14350852f0292 0x14941ed8625067e 0x138438086dd0136 0x18a407482c1072a)) (q (w 0x48c04a807d007a 0x341209ec06d013a 0x32407b84d103f2 0x189419f813d0916) (w 0x1b7404d852507b6 0x138438287010d42 0x18a426782c1072a 0x1b40a480e9013a))) (q (q (w 0xf403e8123012a 0x1b60298220807b 0x6a04aca6716a9 0x174200dc0150032) (w 0x2dd40e3409b8b02 0xa3c4f8409d96ae 0x3a62f785250dd2 0x884091c69901c1)) (q (w 0x22dc44088b310a2 0x2c5558ae0827b 0x9743be41c781da 0xc2c1778c23046e) (w 0x1c7c360864b1496 0x8740bf854d0e4e 0x287c01d8429038e 0x230c09e82d70186)))) (q (q (q (w 0x7b456f8203056a 0x22bc68689f110d6 0x31ec2af85830b92 0x18d431888051166) (w 0x1e4421e841101d2 0x149437482f5082e 0x22dc2f688b90a52 0x22d444189c316ea)) (q (w 0x15ac089842b00fa 0x2cb401e8419005a 0x15ac29289c30bda 0x44c0168883116a) (w 0xe4403e803d0832 0x44c45a807d1106 0xf420c802d0ad6 0x14bc2eb88b8805b))) (q (q (w 0xb8c35b894110d6 0x1e441138241106a 0x34342d485731376 0x15dc5338b75005a) (w 0xad45ab85ef1086 0x145c40b403d947a 0x5c009800d0b4e 0x2d845c08b7319d2)) (q (w 0x210c2a085ef007a 0x2d5c5ba857714ce 0x1f601a8bee807b 0x30e2e586170c19) (w 0x1ccc2a58baf0b25 0x14a43bb87750e42 0x16a46848d290422 0x160c2af802d0b36)))))) (q (q (q (q (q (w 0x1c843f940e98186 0x14a42af802d0eee 0x5c00687150422 0x3665a85830026) (w 0x34a2009c2b500f9 0x360618583001a 0x189c16e8451176d 0x1a3c19e85ed0c22)) (q (w 0x2b341ea8b97073e 0x160c2c08cb502da 0x3a40068b690186 0x3bc5bb84888227) (w 0x30c08983d7021e 0x62429488628227 0x1f0a09ec54f0a96 0x5b6473885d1482))) (q (q (w 0x153c0c4813d10bd 0x4bc0a0816d038f 0x2a7419f8031027e 0x1ddc3908aeb07ae) (w 0x16042af802d01c2 0x173c12082270186 0x44c3b9800b0012 0x1f3a097c0e9001a)) (q (w 0x1dcc1208b691736 0x2c097826f0b9e 0x30c074800d0226 0x3a6566813e801b) (w 0x1184585843302de 0xa4430e86af07ae 0x16042d3833d0b8a 0x342f78611196a)))) (q (q (q (w 0x1c840e341138186 0xf5c3bb816d067e 0x173c1138c9b01c2 0x2e9c3b981a90226) (w 0x160c2af802d1736 0x184414782d31012 0x36061800d0bde 0x32061c42908f9)) (q (w 0x1f82006c3d1007a 0x44e01688710ed6 0x17b4374412f877e 0x5b62008b611776) (w 0xb40b7c0351475 0x8062a08d9e838f 0x71a101c02d061d 0x4ba124c2b505ea))) (q (q (w 0x924374816d09c6 0x80435b8611056a 0xf6c0168add006a 0x2d6a097cd3d080a) (w 0x320b6c00b01e6 0x8c4456400d825e 0x1d42097c41f0852 0x2b7c3ed886b006a)) (q (w 0x18343088581056a 0x351468685a91106 0x4bc4fa42318242 0x22f445c88af0a52) (w 0x22dc01682310bc2 0x22b2097c03d001a 0x2ef42f0841f023e 0x1ddc51885db0bbe))))) (q (q (q (q (w 0x22bc45e82630a52 0x22dc441886b1172 0x3401e812f10a2 0xd43a3403d805a) (w 0xb2c3db411f8b82 0x2d541be85548463 0x9461a2854a8493 0x1de403e8a290bf5)) (q (w 0xa4637a847c8513 0x1f214ec6a10c55 0x31c43ba42c1845e 0xbae20485ce85bb) (w 0x1de2185c22d1081 0x1adc4ba434595b2 0xe0e2bd85d086fb 0xe363068b010c25))) (q (q (w 0x146a1c8ca770ef1 0x18d416043bb87ee 0x62414e829e879b 0x10661f2851c853b) (w 0x155a215c02d0069 0x15ba219c2230b8a 0x10d64d984f70af2 0x882230c1b50ae1)) (q (w 0xa646c9449b8b8a 0x128e36f89788533 0x172c113855f1279 0xe541a244c18b9e) (w 0x130e1ca84e0868b 0x214442f84c78852 0x125436744cf90aa 0x128c3ad44d18922)))) (q (q (q (w 0x1adc3b28b1489bb 0x14744ea891a8a17 0xbec3a2450f8932 0x8ec4204515824a) (w 0x156601688408a43 0x2acc4bc455b85f6 0x8dc3b7456b868e 0x15be188830f0466)) (q (w 0x277a210c42108ed 0x16622b8c3ed07e6 0xaf443f43918722 0x15e602d82208ae7) (w 0xf3c5ea8aaf0b92 0x16a4510457f81ee 0xbec52c45ab82e2 0x98c4da45c78226))) (q (q (w 0x86611782188baf 0x143a2fdcbd707ad 0x21c43d8887d01a6 0x132c51e450f90de) (w 0xaec15e87c9122e 0x180645388ff056a 0x22b2311ca310bb5 0x22f445c88b70df2)) (q (w 0x28644734629915e 0x193624c877e8c83 0xe82061c3470185 0x17c46d466189f6) (w 0x1e4a332c8df00bf 0x25e233ac79d0ad6 0x36544754685805a 0x1a6655986848d27)))))))) (q (q (q (q (q (q (q (w 0x19962ee84290cc9 0x10e234ecacb115d 0x30b4308869f88a6 0x6e625f81b88d87) (w 0x1b162368cd111d5 0x323a36cc22700f9 0x2c9a36dca2505ae 0x7b417046e186ee)) (q (w 0x1bbe0048c028dd7 0x228a379c19f089a 0x2b9c26646ff8c42 0x28f45868459144e) (w 0x11ea22cccb31996 0x161a382c49901a6 0x2b143094715990e 0x1c7e0048d9a8e3b))) (q (q (w 0x1c9655b80851599 0xf62393c483006d 0x1cde19e873592d2 0x28e239cc1a707ad) (w 0x52456345538aa6 0x1d4624b88ec8e77 0x14723a9c4970a31 0x30040064763892e)) (q (w 0x12b4135400d878e 0x1d9e1688afe84d7 0x266a3b7c6351a65 0x18cc1dd477383ca) (w 0x106631984188777 0x2223becc451239 0x12fc63d40898c5e 0x1ee63198b328f27)))) (q (q (q (w 0x112204ec6210139 0x32d455e44498c62 0x1f466228b368f9f 0x9223f9cc4518ed) (w 0x5f4468424994ce 0x7860ac81e09003 0x118240bc323168d 0x18d440144618a6a)) (q (w 0x536316814c9007 0xcc21dcc5a70771 0x18dc3d643318636 0x208e0fa8b948f5b) (w 0xdaa249c6050925 0x18c4260436b81c6 0x18c601683108983 0x222393c0310e4d))) (q (q (w 0x18b456440898be6 0x1976169865c904f 0x2982319c6330e0d 0x3c43234707865e) (w 0x9d631b827481e3 0xc4c4ba82270989 0x191e11484608c6f 0xd740048d8b0ef9)) (q (w 0xf523becc5f18ba 0x1f82391c9250e46 0x13ac3654835824a 0xe042a944eb89da) (w 0x2116297855c8aa7 0xb7452586651415 0x1ec4165887e8ccb 0x30ac0e28c32910f))))) (q (q (q (q (w 0x22b66008b3e913b 0x212a468c23b0511 0xaf448a45738ae6 0xa743d748f390c2) (w 0x18cc48a429d8f86 0x22fc6978dba923b 0x249645b88bb0f6e 0x11da3c7c78f08c1)) (q (w 0xb1c1894929868e 0x1b2c36781690daa 0x10146e1493d8956 0x257e69388ba929b) (w 0xf0e22b89230785 0x11e442e80d30f85 0xf9443d44579252 0xe2e1c5811892cb))) (q (q (w 0x7824b3ca9f1081 0xbbc176804b03de 0x25a615a8b5883df 0x56a05cc3750171) (w 0xbe454b435586aa 0x207a4bdc22903a2 0xb5c6b0481f8852 0x2604080847c9307)) (q (w 0x17242c3498b8852 0x1d242d74995870e 0x34415a82cc8b5f 0x1b5c42788690f6a) (w 0x1f643688d451012 0x5400c888b02fa 0x138c27e89b3001e 0x94c0a88306859b)))) (q (q (q (w 0x7143038627051e 0x5f42068252851f 0x6e429281c50a7a 0x14f4166828f0dae) (w 0x5f62be8577038a 0x17043f5855b10f5 0x157c01687791452 0x340c379428f871a)) (q (w 0xb360b889950c0e 0xa3c16680130c25 0xb412781450292 0xf6c2978171044e) (w 0x189c19c85f1010a 0x82c29283f902ee 0x3094579428f840e 0xb360bc8171070e))) (q (q (w 0x1b0401681490fb9 0x1e4c113802d0c56 0x1494313828f059a 0x2442183c2070416) (w 0x1c721fcc85f0d4e 0x5dc18385f10eaa 0xa3c166817902e2 0x81c10586270a4a)) (q (w 0x17c4009871c860f 0x4e016817902ee 0x2442303c02d00f9 0x158c41488a9193e) (w 0x16fc29a85610aca 0x53c3e346a78b82 0x21ec2ad82cb0fd6 0x16746a846d1922a)))))) (q (q (q (q (q (w 0x2064482890b0c86 0x1a9c29a81b71132 0x9f436885c10b7e 0x1de451486071082) (w 0x267c009843d0f26 0xb34183802d049e 0x189c0f68227051e 0x149404283db0a5e)) (q (w 0x1f72009c2070416 0x1b040a482e51962 0xb40b881770c56 0x2d2407b8ce0849f) (w 0x10143c9824f012a 0x270c2e482410822 0x5c40bb82270026 0x1494297862702f2))) (q (q (w 0x27d2009c2070416 0x226c294824f805a 0x106a147c89f14ce 0x10a414785c915ba) (w 0xcbc44588a701a2 0x14940428013065a 0x81c10586270bc2 0x89c2ad88688027)) (q (w 0x5e419e84fd0fb2 0x15f400984f709f6 0x161c67d803c8417 0x229c44f80d11136) (w 0xa3e2af832d1116 0xb460a83d719f1 0xb3600984fd09c6 0x89c05a814b0f39)))) (q (q (q (w 0x1c045148907005a 0xb341ca8cfb09b6 0xe042c089950abe 0x138c105828f1366) (w 0x10a40bc801302e2 0xc1e0928878859b 0xc1c208c02d1829 0x138c27e82cd0fd2)) (q (w 0x2d445742cd8026 0xb401a83d70e8e 0x157c113814b0f2a 0x160446e8381132a) (w 0x5c4271828f1366 0x4c166820b02f2 0x137c092887c816b 0x52c67642cd8e02))) (q (q (w 0xb3436e875b060f 0x244c27183c7072a 0x4c27e87ed11be 0xb341eb88bc859b) (w 0x265405a8909121e 0xa3c4d983810b02 0x4c0b884e30416 0x2f1446740b582f2)) (q (w 0x2d45e2803a859b 0x82c14789b30702 0x13dc271817902e2 0xb43bc40b58026) (w 0x4c05a856c8417 0x2c82147c73b016b 0x52c0a487dd06d6 0x307c1c0862b0d82))))) (q (q (q (q (w 0x89c5e28bf7178e 0x31144d9828f02e2 0x13dc05a802d02f2 0x1fa2009c1770026) (w 0x14a45a5428f85f6 0x26ca20dc34706d7 0x1b4627e87e50fb2 0x22e2380c2fb0fb5)) (q (w 0x1274285473b83b2 0x1d561d2832a8e93 0x3823c9c2bb0f75 0x35c43d147d9990e) (w 0x1dbc47949959226 0x241a479c02d061e 0x244c46e890d0df2 0x106c46c48cd919a))) (q (q (w 0x230647088db1182 0x23ba4cecdaf0a95 0x2cba48ec8bf123a 0xc440f9808b04f2) (w 0x1b0409b8135061e 0x13a433e408b8cd2 0x4d63cd894b1946 0x1e9a09bc93b0fdd)) (q (w 0x75c31e41f38596 0x75e15b82b916ba 0x164a13cc0d51a69 0x15321d3c3a7075e) (w 0x2c32334c1b7035e 0x26a33ec9bb0782 0x21da04dc33d16c2 0x217a49dc8790a52)))) (q (q (q (w 0x125c4a547118e22 0x26b624b8ab89357 0x344a4d7c1f90545 0x6ee54389bb0376) (w 0x26c620384051545 0x353a0e5c1cb0d11 0xf9c4a5468985ae 0x271e1658826938b)) (q (w 0x235447e8ce71189 0x1f2462c5390a66 0x1dd24e4c02d1546 0x1d8c47346658cca) (w 0x1f23b1c8c91216 0x67437749cb953e 0x184422f833c8ddf 0x1b6c265811919ee))) (q (q (w 0x39c00787390e6a 0x6640d186ef05ae 0xae344802b0066 0x8bc43d814312f9) (w 0xb44e5816f00fa 0x104a0ccc2b501c2 0x664079816d195e 0x2c61e41998dde)) (q (w 0x2463687168347 0x8ec2ad445f8016 0xf5c019816c8d13 0x147415a80a28e2f) (w 0x30044728a251966 0xb40078a63091e 0x1c5c1fd83db08be 0x1ce635887968147))))))) (q (q (q (q (q (q (w 0x272e01680350e19 0x147424c86b10efd 0xf6c01687391396 0x38401d87170812) (w 0x117c051802b0dde 0xf1c247812e9397 0x189c2e1860e93d3 0x1f8417a8bbb0402)) (q (w 0x21c4628855b1082 0xad44f4894b0802 0xac64780e11396 0x1c5c1ed80a30dde) (w 0x66422f802d001e 0x3e43bd402b97e6 0x666016862a8147 0x205c229839f0b19))) (q (q (w 0x100600a8a25090e 0x294222fc1731575 0x315a38bc22f0512 0x724661477b81d6) (w 0x39c0d141c98aae 0xe540928c2e9397 0x1eec3e487b113d3 0x4b4095870a93df)) (q (w 0x27d611d879e8e17 0x27de6758ce9150d 0x4fa4fcc4bd176d 0x31d439b49fd825a) (w 0xc45ad473786ba 0x14bc422844d0016 0x25264a488e6908b 0x51c438883d0f15)))) (q (q (q (w 0x337c40e483d8292 0x4ea500c15902ba 0xec2036cab700da 0x296c43f82e91756) (w 0x5243e442e9805a 0xddc1ee878e8763 0x252c14181f70896 0x347c03e894712b6)) (q (w 0xb4452882502de 0x1f2425482cb0a22 0x2bc41f0894a8f1f 0xbdc5d886430d96) (w 0x29040b782290456 0x29dc1cb4a038576 0x166c48781d90ef2 0xb04489840905d6))) (q (q (w 0xbae01688470576 0x22f417582271481 0x1394273887d1406 0x211c47e88a5104a) (w 0x9dc14f42eb805a 0x1b3c48486430312 0x89c114822b161a 0x129c32283db07ba)) (q (w 0x29040b789170942 0x1e3c3cd8777077e 0x244c47e88a5104a 0x1f2442382bb0582) (w 0x123c01e4397805a 0x144468f879b122e 0x211c15d82c11226 0x237c1758397005a))))) (q (q (q (q (w 0x13a45ed42eb8f92 0xe5e46f802d0f36 0x24f4501c2f910f9 0xd416186b70f72) (w 0x209411782c10f0a 0xb442388fd114a 0xb0625484a70942 0x244a502c6c10331)) (q (w 0x12a448b82c1025e 0xf1c1cb848f1902 0xbac43187c90a22 0x138c24786e8825f) (w 0x10541df894b0bda 0x89c17a8d8107b6 0xb541898c990422 0x229c47f82b505a6))) (q (q (w 0xe5e01680350d6e 0xe5c10882ab1961 0x22f42d8878f122e 0xaae1758863025e) (w 0x233c2ba82151951 0x166c4568729068a 0x24242e983b90ce2 0x105427184e507c2)) (q (w 0x17b43cd894b164a 0x183c247852f121e 0x23f445285830242 0x1ddc39088a711fe) (w 0xb44bc89a5169a 0x8ac11389170b62 0x90c18043b9908e 0x123c3cd890f09d2)))) (q (q (q (w 0xaac1398d450bd2 0x23f441282f50772 0x245c1cb877914ee 0x26945a685b10f1e) (w 0x4bc45e802d12f2 0x89c46f82eb10c6 0xaae423822b0452 0x1e6c4a584e517c1)) (q (w 0xb0c5d8864315e2 0x8a411582ab061e 0x1adc47e88a5104a 0x25e44d28b4d006a) (w 0x22f446f87c9108e 0x1b3a155c02d025e 0x1e6c4a584e507c2 0x25e44d28b4d15e2))) (q (q (w 0x8a4501884085d7 0xc4a1cbc02d108e 0x209432182c30556 0x23f417580350d6e) (w 0x237c0168397114a 0xaae3e4812f117a 0xee611582c700f9 0x244c3198c810581)) (q (w 0x4bc45e83b90556 0x1f24288802d108e 0x2bc41da8082825f 0x195c1df894b020e) (w 0x139446f408392f2 0xfcc57886cb0f36 0x190c0b4808307da 0x209435882c3072e)))))) (q (q (q (q (q (w 0x8b401688fd114a 0x269a083c8470f46 0x1f22155c2cb0952 0x1e8a083c12f020e) (w 0x4bc08382c70d62 0x41e01688470f92 0x283a097c14b0f45 0xb0e42082c1828a)) (q (w 0x23b40a587a3045a 0x41e423802d020e 0xe5e27481410fd9 0x1e8a1dac147020d) (w 0xb442383b50616 0x41c0a08a0e8617 0xc246a541078616 0x25c2185c8fd104a))) (q (q (w 0x50c3d143b5875e 0x174e0a288ec8b07 0x22946048ced0106 0x20e3d1810711fa) (w 0x18c06286190275 0x17b40418011025a 0x197410888330826 0xb1c431864306ca)) (q (w 0x23f441287c90576 0x8ec18985b1020e 0x18e01a86b70f46 0xb2c43180e70f91) (w 0x27ac4314083857a 0x18f40da8446818b 0x5bc49c81f705ee 0x23f441287771262)))) (q (q (q (w 0xa52073c759005a 0x3404431444785b2 0x180615a81070c02 0x195e48b82cb18c9) (w 0x1e3e43187299816 0x1f242f780bb088d 0x211e15e82bb122e 0x84442385c50f1d)) (q (w 0x95408382450482 0x17f40a787508f1f 0x233c2f085ef122e 0x157c05d8ce5052a) (w 0x16045dd86268177 0x1f2416589170bde 0xad445388ff0176 0x1ca405dc84710c6))) (q (q (w 0x1f442388630f1e 0x9041228211141e 0x24e417a8107044e 0x174a2c0c2550eee) (w 0x190c302803d05d6 0x1f2416582c7122e 0x23f445288250282 0x1fcc3ad88ce8e53)) (q (w 0x1814249803d1212 0x17fc48b85770402 0x189c2f088df0e52 0x157c5dd83db121e) (w 0x23fc2e68bd30b9e 0x24e44bc86df114e 0x2bc43e444938eee 0x147411b80bd0c86))))) (q (q (q (q (w 0x14c47687a30276 0xf6c2028409156e 0x1c8c11083d503d2 0x237c1a28393117a) (w 0x23f445288250c3a 0x166c08388a711fe 0x26941c7890f0b52 0x166c487859712f2)) (q (w 0x160417c8a0f0926 0x26d43a282f504ee 0x245a1c9c77914ee 0x2ff43e4800d0596) (w 0x237c1a288bd0282 0xe3c1c9807d0c02 0x169c4878d230b2e 0x283c249859b0b52))) (q (q (w 0x41c45388ff05f2 0x9543bc8a7705ea 0x1d144da858104ee 0x6a42a1852c84ef) (w 0x16a411185951a46 0xe4e48781070b36 0x233a13bc02d04ed 0x54c67288ed135a)) (q (w 0x242448b82cb0f92 0x211c4318d010cba 0x26d403e8255056a 0x84461f82f5141e) (w 0x41c47e88a504a6 0xb411382771226 0x123c56889168927 0xfdc49f89430b82)))) (q (q (q (w 0x1f415a87470e1a 0x30fc50785d3005a 0x89c13b8913006a 0x41c11f87a3005a) (w 0xaec63244938926 0x283c03e836510c6 0xb424981c3187e 0x1702249c227020e)) (q (w 0x7fc3d1823b19a6 0x1d12296c3db080e 0x12a455c45818582 0x160a2e9c8fd114a) (w 0xd438688ed127e 0x24f453488de8b07 0x160c64084a1094e 0x23b447e88a5104a))) (q (q (w 0x244c01a86b7141e 0x242447685d301fa 0xbdc5078c651226 0x160413b874505f2) (w 0x8ec09740fd805a 0x41a097c63500fa 0x15dc12444a18442 0xa1c4e845819702)) (q (w 0xf6402d8c4e850f 0x18ec02d8c888b07 0x1a345e245d38d36 0x18944c6833f0a86) (w 0x1a3c0d44601872a 0x184c07e846b0236 0x160c111855306ba 0x73c30088bd1586))))))))) (q (q (q (q (q (q (q (q (w 0x277c340887d0942 0x12a425388cf122e 0x243c0a087c91902 0x229427384e90fda) (w 0x144408388ff11fa 0x111424787790dba 0x16c4016894b077e 0xb9c4c940fd91be)) (q (w 0x1f241cb88de8aa7 0xefc4a589170952 0x307413b4397805a 0x8c25086cf039e) (w 0x139c312887d06e2 0x23f4452882511be 0x1b741cb803d088a 0xefc4a5848f0ef2))) (q (q (w 0x243c07e8913005a 0x1704130821081fb 0x1b5c309855f038a 0x1f415a8227020e) (w 0x123c07e8227072e 0xb401a87471296 0x165c58f88bc81fb 0x9863bc8a77068a)) (q (w 0x17b449f809b1225 0x19431387a31aba 0x1a409d8209041e 0x5dc13780a9013e) (w 0x2bd2032c8a711fe 0x9b431385c500da 0x17bc605865d0516 0x68c15780650422)))) (q (q (q (w 0x41c1b288a718ae 0x244c0e7849a80db 0x166c46f85bd04c2 0x17bc60586270abe) (w 0x138c01a87470422 0x244a04dc107121e 0x3b40318af50ee6 0x67445381410286)) (q (w 0x18e08381771066 0x1b404d80651a02 0xd4386810706ca 0x9f417a80fd07b6) (w 0x1e6c271807d056a 0x210443e82f9141e 0x29046324065805a 0x283c032806d90c6))) (q (q (w 0x283c32b802d1082 0x196016807d1082 0x347c24b80eb119d 0x26e07e85130a22) (w 0x20cc108819f00c5 0x26c48b8d4506ca 0xad413e82f5020e 0x283c032848f00fa)) (q (w 0xb4420887d05f2 0xf2c1d083d280c7 0x2a404f833f00d2 0x5fc511854f0022) (w 0x20cc157855f0422 0x3514309861106ca 0xf6c01687770e42 0x315c484848f01fa))))) (q (q (q (q (w 0x272c0444069820e 0x315c03489171a3e 0xad4288810700c6 0x3f4032851300fa) (w 0x1b40168841141e 0x18e0168841141e 0x27ac158819d0111 0x1eb41bb846080cb)) (q (w 0x67c6e38b6d0c06 0x1a60d180890a86 0x157c036c5d11225 0x1a404d86030f5a) (w 0x209418781f705ee 0x1adc3bb8939020e 0x3f41ed802d006a 0x1a643e8063044e))) (q (q (w 0x27ac03280830111 0x89c0838069056a 0xc2a032c91700c6 0x154c1c940698b72) (w 0x17441118c8502fe 0x19cc03489130b9e 0x41c43e80e705ee 0x29dc3bb86451272)) (q (w 0xc3c11383db0ef2 0xd435b8863057a 0x18c07e802d00ca 0xf241e94065922e) (w 0x1a61c783db067e 0xdd424f828312a9 0xc3c4ad85ff03ee 0xd435b87771272)))) (q (q (q (w 0x1a4207854e8107 0x242411081cf0b2e 0x173c586859b121e 0x29dc3bb8721020e) (w 0x3f41ed802d0ef2 0x165c4874069844e 0x8841ea81cf071e 0x244c1f285b7117a)) (q (w 0x1de453b810700d2 0x89c07e83db005a 0x157c2dc806c80d3 0x3f41ed806500d2) (w 0x88a031c063044e 0x1dec3e440658bf6 0x41c15e82cb10c6 0x12d451e4069856a))) (q (q (w 0x23b415a8069122e 0x233c016807d00c6 0x1c640be4069844e 0x134c25a83d7016a) (w 0x1b6297835d17aa 0x2f1c2d7817d0b15 0x12d441f409b8026 0x24c448b409b8136)) (q (w 0x39e03188ed096a 0x1494108808508bd 0xd6c4d980e70026 0x26c4cf855510c6) (w 0x49424981cf113a 0x21f446f81450fda 0x23fc11380690a5e 0x41c03188ed114e)))))) (q (q (q (q (q (w 0x1b741054013919e 0x26e5ec80698c4a 0x1de436e83070c49 0x26c25a89170c5a) (w 0x22f419f835b1366 0x229c47f8bd50aaa 0x244c46788df0a5e 0x39e03188ed121e)) (q (w 0x331207ec4b51485 0xcfc2438bc50296 0x237c48788bd0136 0x229c5e389b31226) (w 0x4c64280fd11fe 0x23b446780e7020e 0x16c1ec409b80c6 0x26c1ae83670442))) (q (q (w 0x229c0738c8501fa 0x18c4768731119e 0x1fb204dc013020e 0x2a2413b8303024a) (w 0x41c45388ff039e 0x29c34f86270442 0x157424584870b86 0x237c43e852f0aaa)) (q (w 0x10d42928107119e 0x26c47f88a70026 0x1a2073c06311da 0xf6c07380fd867e) (w 0x243c54e8525117a 0x23b4009843511be 0x26c47f88a700c6 0x2afc29189fe81cf)))) (q (q (q (w 0x229c47f809b01ce 0x4c467806311da 0x34c5a78c408027 0x46c3d187c904ee) (w 0x23b409f814b0292 0x1f2204dc02d00c6 0x5140a487ed005e 0x73c43e809b0192)) (q (w 0xb4009806311da 0x88c083822102fe 0x4e08380c5020e 0xbe03182c311d9) (w 0x4e0168013044e 0x1f2415d82c102dd 0xb40a4806311da 0xb3204dc06311da))) (q (q (w 0x4c48488df0eb6 0x189c1368a22818b 0xbd450784fd0176 0x90444b807d0422) (w 0x173c2e58227048a 0x101401a87650d6e 0xb4083806311da 0xda03ec09b10c6)) (q (w 0xf5c3778a9d157e 0x2ee2d384050c3a 0x123c588850b0f91 0x18c47688a711fe) (w 0x23fc05d807c81cf 0x18c4768013114e 0x1f604d8863020e 0x2c4448b89c70f91))))) (q (q (q (q (w 0x23b445388ff158a 0x123c009890900c6 0x209c16583b08177 0x123c0098909122e) (w 0x244c03188ed0a4a 0x1a6c627417d80fa 0x5f45a0802b06d2 0x23b429280bb0666)) (q (w 0x26c431810700c6 0x41e009807d1226 0x2ce41eb810f0ad9 0x164426f410f8056) (w 0x21f45a581250a2a 0x1c0c48783d7067e 0x24243bb872112f2 0x237c3f684e3005a))) (q (q (w 0x244c05d810f122e 0x26cc27d84fd00fa 0x23b408388ff114e 0x4c04d886300c6) (w 0x145404582ee8177 0x23f443e8a0f024a 0x26c016862b0c96 0x14b405d408b8fda)) (q (w 0x1f448980350e8e 0x18c47688a711fe 0xba03ec02d0026 0x12fc346402f805a) (w 0xbc11d87a3081a 0x18c47688a711fe 0x4ba017c5b10026 0x26540a987c90596)))) (q (q (q (w 0x16c4017891719a6 0x18c47680350e8e 0x4c03e88bd005a 0xcfc55f8b84805f) (w 0x237c3ad8625119e 0x1b7c01789130816 0x229c47f890f12f2 0x23b404d8863005a)) (q (w 0x242403e88bd00c6 0x23b2017c3db0026 0x1f2204dc063025e 0x1584165899502a6) (w 0x4c484806311da 0x2ee2d8807d117a 0x12d4467875b11bd 0x4c484807d117a))) (q (q (w 0x41e03188ed121e 0x184c4d983810189 0x6e448781070a4a 0x26c15a80bb122e) (w 0x18c47688a711fe 0x1b7c01a8747005e 0x1f445e802d12f2 0x138c27e808a8137)) (q (w 0x41c045c52511be 0x1b7c017806311da 0x1f3a05dc02d12f2 0x22a062c3330b4e) (w 0x2ec48b80c501ce 0x18c476809b1226 0x4c0168035005e 0x18c04588ec8137))))))) (q (q (q (q (q (q (w 0xc1c476408b805e 0x1f604d807d00c6 0x172c44b860510a5 0x23fc56285a70b9e) (w 0xbc03188ed114e 0x22c01680350d6e 0x39a04dc07d1226 0xd40178917018a)) (q (w 0x244c0458013005a 0x147c04d401380fa 0x18c476808b0026 0xb42fb816e8027) (w 0x97c21385de805f 0x1cf439f86390d8e 0x16d4031c5a50bd2 0x12401181fb036a))) (q (q (w 0x255c64e8a7506e6 0xeac3ba8a4b0ef2 0x2d2a03ec5290722 0x18b43bc89570e96) (w 0x1f043da87b71372 0x22e25a87cb095a 0x87a04dc7c10e0d 0xdbc3538227042a)) (q (w 0x164c0e781f502fe 0x26741c8854d1696 0xe3c3a3895714ee 0xd43bc85e50bc6) (w 0x18b42b0895d0116 0x4c294809b0f8e 0x123c23187bf0f86 0xe9425a87cb0966)))) (q (q (q (w 0x1f043da87b7157e 0x1edc2568d8b0f8a 0x52c3bf408b8f82 0xcfc36e86248137) (w 0x18b41f489630ef2 0xbd46c840bb8b62 0x89c2af83110bfa 0x2b9c2d385cf0b96)) (q (w 0x1f1c05d809a81cf 0xd4360876501ce 0x2afc247852f0c56 0x1eec25a87cb095a) (w 0x1ed44d987c50116 0xd601684b30f82 0x190c2cf81d50b29 0x29dc5a583430d9e))) (q (q (w 0x1c8414086690bc6 0x1ddc4ad895d0ef2 0x158400985290f62 0x1ecc3d487c70c5a) (w 0x2afc1d2848f0f7e 0x22c3e287c10f6a 0x12d43e580350f86 0x12d401a8c788117)) (q (w 0x1ed4256808b15ce 0xcd41aa40358f82 0x26e25186248117 0x26cc5e283811b05) (w 0x1f0401a89c315ce 0xcd43e840bb8f6a 0xd405d84f7153a 0x164c0fa806281cf))))) (q (q (q (q (w 0xd2c27680470892 0x1b045188a770686 0x1ddc3bc809b0eda 0xe5429483910c56) (w 0x13ac3af8c2280c7 0x1db40318a310686 0x39c20f87770136 0xb43dd87c50a52)) (q (w 0x105c3bf81450f4e 0x2a7429287b707b6 0x1f0c05d843d09ee 0x16c43df87b30f52) (w 0x1eba031c013006a 0x32407b817f135e 0xcfc350848b0aba 0xb404d852f0c56))) (q (q (w 0x26cc4e18b750f8a 0x2cd43db87c1178e 0x1eec3da803500c6 0x2f1c4d9852507b6) (w 0x18c01a87b50f82 0x18e15a8606806b 0x5143bf86890f4d 0x1ec401a87c70296)) (q (w 0xb40fc816e806b 0x139427389de8137 0x39e1178ae28177 0x2382083c62f0a39) (w 0x11f421487bb093a 0x34c66d410f88f6 0x1a5c32f412f8f7a 0x5f652482a482df)))) (q (q (q (w 0x12220fac4730099 0xe040ad42099646 0x155a0adc589066a 0x1a840cc420f906e) (w 0x245212fc2a50423 0xb41864261924e 0x47e016811e84db 0x6cc13182b703dd)) (q (w 0x9de2978b4883df 0x1472140c02d0625 0xb428c428b805a 0xb0e01686028583) (w 0x16fa166c02d0bfd 0xb42dd4303805a 0xc2e01685bc860f 0x1702186c02d0a35))) (q (q (w 0xb4583430f805a 0xc4e016874c8623 0x1dda19ac02d128d 0xb43ba434b805a) (w 0xd6e016876c86ab 0x2321c0c02d1289 0xb45c1408d805a 0xe5e016839c8727)) (q (w 0x312a1cec02d1295 0xb44ac43b1805a 0xefe01683be8793 0x4e21e9c02d148d) (w 0xb45364139805a 0x59e0168166881b 0x29d20c9c02d0325 0xb42784417805a)))))) (q (q (q (q (q (w 0x10d60168a2c884f 0x1d12171c02d05c5 0xb4556445f805a 0x11ee0168ab888c3) (w 0x256a249c02d1799 0xb4358449b805a 0x20601680808943 0x1f72000c02d0001)) (q (w 0xb449b44a3805a 0x12ce0168b4c895b 0x175a26fc02d15dd 0xb428744eb805a) (w 0x13c6016876a89db 0xa2227dc02d1381 0xb42b74289805a 0x1466016856a8a1f))) (q (q (w 0xd121c8c02d0721 0xb426e4345805a 0x146e016875289bb 0x18da28ec02d0ce9) (w 0xb416e451f805a 0x4d6016813485bb 0x259a296c02d1265 0xb428a4553805a)) (q (w 0x148601685208a2b 0xa722b5c02d11a1 0xb45d9429d805a 0x15be016881e8adb) (w 0x1b621fcc02d07f1 0xb441e4589805a 0xee601683b88b17 0x1ce2155c02d0555)))) (q (q (q (w 0xb43b145a5805a 0x16de01687168b5f 0xbaa2ddc02d0cc9 0xb44e242eb805a) (w 0x16fe0168c3e8b7b 0x26aa041c02d0105 0xb403e45c1805a 0x1f64be887a805b)) (q (w 0x4640df8147007d 0xa9c052809f0016 0x236c0ec82188017 0x22e2052c86f11ba) (w 0x47c2c783cb1b0e 0x28a411782190616 0x6fe19f820b136e 0x5ac07584bd0411))) (q (q (w 0xe2a075c2d713ae 0x184c137800b013e 0x2852005c2d71a8a 0x27e076813f00c6) (w 0x73c15a85c70fc1 0x46c50a88710256 0x27c113813f0442 0xbec0e3409f81da)) (q (w 0x826662843882d7 0x33aa153cdb711dd 0xe2e21c833b19e2 0x15621e5c2bb038d) (w 0x52401a45c3844e 0x276c61b8a3c8b8b 0x1bec16045c7856a 0x84463445d7930e))))) (q (q (q (q (w 0x2abc2bc8dc88bf7 0x32410882a28af3 0x181c1138ab7027e 0x1b420e45fd82fe) (w 0x15e42bf8bf7010a 0xd744b583d70e6a 0x44004854318ea 0x17f42c4822280db)) (q (w 0x15fe0fc8606883b 0x1aec2ad81430fa5 0x47a2fec68f1096 0xd43e387bd07ca) (w 0x181c3a385fd0576 0x1edc09f80e50856 0x3942af841d0576 0x98c12f45fd827e))) (q (q (w 0x97e06480e50f62 0x1ec43d38a7d0f79 0x78403487de8bff 0x786275870105f6) (w 0x78443585a10b15 0x1d1c03e830f0a6a 0x1a142158559134a 0x51c362825303da)) (q (w 0x78611382130bfe 0xbd4247838b0911 0x2fa42e38559026a 0x2adc11381e10ee6) (w 0x27f42e2811b00ae 0xcfc0bf825f027e 0xad415d82b70572 0x1554615855717aa)))) (q (q (q (w 0xa5c1388043083a 0x15c2fe41e18022 0x88c1128c5d044e 0x15dc10882a502fe) (w 0x1eac3d881e104c6 0x3240d082bb03f2 0x78607b80e501de 0x10743fd82630625)) (q (w 0x3bc06481a103c2 0x7861a288508343 0x1c641e74211955e 0x6a41a2822310a2) (w 0x242cd81730422 0x13a442b421190be 0xd1442884111656 0x217c0928211009a))) (q (q (w 0x166c42588550fa6 0x97e0cf88448423 0xe2e10585291ab5 0x16521e7c8b71172) (w 0x82c53b83451a2a 0x234c24b88e0883b 0x73c2cd841c8b17 0x10762cd81cf079e)) (q (w 0x30a212c4250fa1 0x15c01d88db1492 0x1a1437a820503d2 0x1f1415d8d048b8f) (w 0x32434780e510be 0x66435085c71426 0x21e4004801100ae 0xf3c20e890503d2)))))))) (q (q (q (q (q (q (w 0xf3e10281cf0b36 0x4fc34781a110bd 0x79c02b83cf0a5e 0x45414a441d840a) (w 0x2a2409f8a3f0222 0x107412f844d04e2 0x227c1e7852f0a7e 0x187c02b80110012)) (q (w 0x7a410281e70c2e 0xaf46344111840a 0x238442a86a1022b 0xa561a2825f8332) (w 0x17ea060c0c10275 0xa5614a885116a2 0xd16435834510dd 0x73c2cd8295852a))) (q (q (w 0x10cc0cf817f0222 0xf3c10281e70a5e 0x2d5c6008248883b 0x86c20e8577161a) (w 0x14bc29f85a70866 0x8140f38015079e 0x98c0be421b8c2e 0x10740f08854883b)) (q (w 0x67c1a281990d42 0xf3c0e7859b02fe 0x8140f380570222 0x120c031861083c3) (w 0x15742268227027e 0xf3c29781e10446 0x8140f380570012 0x67c14a41e18c2e)))) (q (q (q (w 0x86c0f08d5502fe 0xf3c29781cf0b36 0x7a410281e70222 0x122c01d4111840a) (w 0x446088801283c3 0x1914223899311c1 0xbb43dd86ab017e 0x215417d8263161e)) (q (w 0x2fe43787df11a6 0x13a4249808d0619 0x240441488ef0fde 0x27544c0408d90fe) (w 0x86e27484970a36 0x215c09282fb0641 0x86e10d887113b6 0x125c4c986491301))) (q (q (w 0x1f543e987e104c6 0x236214808d0436 0x84437b8d6b09d9 0x123c26582b51302) (w 0x2fc046803d1996 0x2a2401d82710182 0xf1c0e78aaf033e 0x185c30e861f0026)) (q (w 0x14c02b80110b4e 0x5429f8723129a 0x32941ec833f07b6 0x370c38c822302fe) (w 0x8140f381e90222 0x21c428a87e0811b 0x1fa41e487e6817f 0x2fe05f840d0423))))) (q (q (q (q (w 0x86e43c83c910ed 0x12a4085c16f0215 0x217c47487c50546 0x42c151416f9222) (w 0xf2442e87c3125e 0x12240fc80c902de 0x2bc22d8455017a 0x2be060813b0652)) (q (w 0x2fc46d83c9131d 0x18ec231800d015e 0xcfc111817f011a 0xf6439183db0e32) (w 0x15c0298dc3129a 0x79c6528009002a 0x187c30e85a703d2 0x8140e7853f0026))) (q (q (w 0xf0467f40538222 0x8140888053174a 0x186c14182dc80a7 0x15e0cc864b04ba) (w 0x23647785050fdd 0x2be13182bd0625 0x21bc00988e110aa 0x119c243803a817b)) (q (w 0x2f2416482c3091e 0x17c2ef85e3083e 0x20cc156827304aa 0xcfc46d80130a52) (w 0xc3c1b7817f00c6 0x167c2ce8b4b193a 0x23646bc85290ac2 0x14bc1138b5f1b5a)))) (q (q (q (w 0x255c51488dd11b6 0x24e41aa8a4b0416 0x18e00988e10696 0x23642b08cad1939) (w 0x237446d806313d6 0x4c470820b12ae 0x319a031c0c9017a 0x236402285291a5a)) (q (w 0x5cc12a8cc30ada 0x2a5c41982ad05ee 0x2354444852f12f6 0x2940bf83551496) (w 0x237406480bd045e 0x236c03180e103b2 0x21bc00981990d16 0xdbc2f18bc8817f))) (q (q (w 0x60c679859d1696 0xbe417b8529029a 0x72413688d91af2 0x8bc0bf80bf056a) (w 0x14bc03180e1014a 0x1a2c36088dd11b6 0x82c4ab8a290332 0x4c470834b1272)) (q (w 0x293405e406390de 0xec233846f0bbe 0x2d2c247833f0916 0x72446c8529104e) (w 0x255c46e88db0a5e 0x23841aa8a4b0416 0x2fe15a80630026 0x2364060c5611939)))))) (q (w 0x215405280e11b5a 0x2fc0bf81bd18d2 0x237446d852f056a 0x255c0cc86a10d16) (w 0x21bc00988e10416 0x17f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150620989089882620001),(3,14499438098204019736582),(5,75263602088707657959678102),(6,75264524628593120563003586),(9,114),(11,1026919682631073939),(13,107212048482320),(21,136903090692231),(22,156548001685547136136507382776407676731426),(23,66528306077756),(26,123709487775768),(27,1035947225669755014),(28,10536566800),(29,1753174),(30,136905372663886),(38,14362787926),(40,75264118800224598531629260),(41,1941675),(43,4243233067197262110767),(46,16616688715103144019930474951534026758),(47,13651113095330674720818),(48,1121528814205796553),(49,136355549208666),(50,8597119600882812846255),(52,481935193277063238),(53,136354542829625),(54,8523413693780991533195),(62,131951865233469),(64,9150666050926625734753),(65,164713947582160565438961515220624677863458),(68,1035928528602734689),(69,8892357582454437519554),(70,856729468851143229779579912251),(74,8560329705974331457736),(77,136351656902716),(78,9187564045975429062872),(79,1008906933590188128),(81,118211393020039),(82,1360219034901405734),(86,116010826260627),(87,544998780790300694),(88,1080977169931173935),(90,1121520016770343085),(91,1116992773615460380),(92,3166841946426044148030950735741819418986127386),(93,117269494288334069109948482),(94,136351656394774),(95,136355549487194),(96,108203325485551235583762470),(97,103367400792108542871592982),(98,1117025214175772877),(99,1121514518809747513),(104,14497112150),(110,10336018579),(111,109412029908202684592807978),(112,1425454),(115,91278068827006949986328623),(116,114363102052491),(117,136903627563161),(120,8486470661088258408595),(126,896275155826376783),(129,819741449146253359),(130,819741454247182390),(131,1585333595798175824),(132,132505983885488),(134,13577312604388730871887),(135,103372307846721725492936726),(136,15906488491),(137,1441275036530638904),(138,11437526324480712302630),(143,62129386946608),(144,1121528812863414441),(145,236856468129664379639910462180691353731127),(151,846818694612989590738297348151),(154,927827294809759832),(155,136347495137296),(156,481918149437308975),(158,108205575952294483059064879),(166,544997684231667760),(173,614091105863399089378906620072),(175,9150458859502760444038),(176,873792345753075846),(177,136354542321692),(178,124804368777350),(179,111234457600773039487164461),(180,14905419600110310195234),(181,3959881757),(182,12282282119),(190,1396200550571589670),(199,10846928735012546469894),(200,10847144907794660253702),(201,517972787932512298),(203,1121523315976298665),(204,432),(205,127008761110697),(208,69823804979436288843079735),(209,100617059221639),(210,8523413684433464967302),(211,1035937327380496551),(212,1035927981128999046),(220,136904298897592),(221,75264524664630714949877934),(223,4624926719686868583864075968438310),(227,491576),(229,128102769434758),(230,487304290122605574901487157182466651111458),(235,7870322672225898957079418149060642),(239,7933036814229268684846),(240,118760544583766),(241,10994736881380184383498),(244,11544125578),(245,11678343306),(247,52174531574135881641439197620817240110),(249,702645112874147868),(250,963870381386031127),(252,136351656902713),(255,616566683599825472980766023874),(256,9187582063121241071810),(257,21475328056),(260,8855450581309045489808),(261,424),(262,1121528813870096557),(263,8560329705972183736494),(264,8486204898674880069660),(268,1360149213027319846),(269,1035891140911906854),(271,96768433111086),(280,927825094242844729),(286,2271877479334687806636249575604240),(289,109411771653779054783848495),(292,8560329705974331482318),(295,63779392733266),(296,13208337187768711700553),(299,75264524556531677361733805),(303,9150404778920077910054),(304,1117024658647875633),(308,11289668611578937106450),(309,1013429227600052344),(310,1441214007192518703),(311,12081062034),(314,279804675603064522010156875805),(315,1044962119358202024),(316,11437373171306787553299),(319,9150404798711757217846),(320,21475295280),(322,126034796609696959604080660),(323,8523229028602338467990),(324,544997683292143664),(325,193520556769360),(327,85769021005883),(328,1932092074401251350),(332,59822521210098784730594229708680224808),(334,69519949927261940864114712),(339,1117015860944019485),(341,4464548958985185861649),(351,824256598410469415),(352,193520556802136),(358,1693419988130267192),(365,1121523315305160857),(366,63779392602162),(368,98967590600762),(369,175925618925585),(372,136347495260187),(373,123314123386406114666496025),(384,247606446115881701997610811420),(385,1657386792527724592),(387,1657386792527921232),(389,1657386792527921200),(390,193520556802128),(391,1657386792259289136),(392,3579064714900986707990),(393,30790016974870),(404,8412539555311223431340),(405,14794739153262386675778),(408,2332724718724998253256490438705158),(410,66528238829624),(421,420),(423,12027664488512367419398),(424,846849518089030855946956030024),(425,14352026303791855362054),(426,416),(427,188030850195478),(428,132505044328583),(429,481935743771099215),(432,1040455772629491847),(433,8855473083357954695207),(434,101167352111273),(435,69823436044572409723961478),(436,64685206127272410331078795),(437,108203325485551235583762502),(445,14832787611),(446,226506979082287),(447,103916131229862),(448,4243215057748501389391),(449,1085494517749383337),(453,517973337956999210),(454,9187523502580377649304),(456,58830449360938),(457,175925820301337),(459,156547503123621811077211596800599509188642),(462,6510280784),(464,13691871370),(465,9187577558973267247304),(467,1630361895557537869),(468,1630361895557636173),(472,175925820260381),(474,269902968788146322503121567778),(475,113813078196362),(476,3154452505),(477,1585329197751697425),(478,64987400589598832329089163),(479,6510313552),(481,72846340947973834647601346),(482,6510313560),(484,517972787932479526),(485,4026982425),(486,7583760431),(488,13960339651),(489,32989308665882),(503,118761685639303),(508,1441288232415084592),(510,8412670175645416308881),(512,5050926654774266365506549070626955),(513,68916594069877852527411339),(518,53332421509149),(519,401447),(520,517964540790104090),(521,9187577558973266985127),(522,8892357580805304238225),(523,26391433527334),(524,1585329197751664719),(525,886401642377635721902182555727),(528,465522895143708307142464802077541291606022),(530,8486475169637634523336),(531,6174662723),(533,413),(534,94907429023652301324623898),(536,12470404365078758055954),(537,8892398123648451731622),(538,206716307021912),(539,117661972979858),(540,14228807826),(541,14363025554),(543,103370832354893808502767703),(548,175929980952593),(555,846820506821127387566534443087),(556,616566985868110797346587410584),(558,127008760193063),(559,32989308600346),(560,517946946456313882),(562,1117025214175502509),(565,12416573609),(566,1080977169931051089),(568,9150287705671201398812),(570,1116976276981891161),(571,1540279456911474758),(572,1540279456911474710),(573,299615948062349129859136684098),(574,1540278906820018198),(575,1026940026482221263),(585,3579078226249758760989),(589,66527433523256),(592,3758481425),(593,1441288232415461424),(597,2434136767347830231678982132613144),(598,50583642456090),(600,11745411227),(601,1585320401255915597),(605,8412692696941886718105),(608,8892393607397393727544),(609,12765628834200420999194),(610,11812552750),(611,104576326629737570555781146),(613,9187505488733100589209),(615,104579684274942151886290970),(616,123314123386405015691821122),(617,9150666051479267893455),(621,1558296054712647754),(622,3948067152569081397327),(623,500915584819723041118006952914951292125218),(624,1558295504352788506),(629,517946396431958042),(631,123314123386407213708361757),(632,175925820325917),(633,247616118703174372530829410332),(636,963152109616575732607795412998),(637,11807033199946923212847),(641,123160135016604),(643,12618009843415447429145),(644,1585333595798102089),(645,15201202598604197003289),(646,13577348635934461648913),(647,117277610963816738579562513),(650,50031738830877),(651,1121523315976560841),(652,463919145969901590),(653,1585333595798208599),(654,69521130482871455388450832),(655,175933269876792),(656,7583793169),(659,123324084731801904668377138),(661,194620672491619),(662,9150666037730405523548),(663,227),(681,131953073455164),(684,491568),(685,3959816221),(693,544997683292143633),(694,481917599077490714),(695,36574286205931623916429337),(696,117269494288329120636485649),(697,136351656132665),(698,13282196226605859799080),(700,69823399115038421580660870),(703,136351656902704),(704,75264524642109967228846253),(705,13893157035),(706,113259361812527),(707,1080992019110232232),(708,1450040),(709,1117015858930720855),(710,72846193301955953345216706),(720,123155772055610),(721,500915750973232424705161973518060919259202),(722,1008885487811100719),(725,1117025214175510701),(727,106394622747099001271402576),(731,544997683829014575),(733,1035891693687857202),(734,53332220174353),(735,270248416456818714),(736,66526963753040),(737,1450044),(738,15101255704),(745,8486466158039460569222),(747,52894083690869874303131674),(756,33853944681719847509622818),(757,1675405039931916340),(760,136355885252788),(771,458800),(778,8523422706478744207567),(781,11585037196439035723823),(784,136905372786883),(785,1896079222515712050),(786,12322906976431257542726),(788,13651626560120932646962),(792,21475328048),(793,62128917250127),(796,14351864145614343323654),(797,1035945575932575878),(798,14315123789751604543522),(799,14942159955973048975366),(800,1035951067315855456),(801,15089887040847405711394),(802,3449143),(803,277330306866150144393750110242),(805,3547451),(806,5608458770086332391440),(808,3318031),(809,3350799),(810,968374534997622918),(812,777473496689163775217479573531),(813,3186967),(814,9187559539074045223080),(816,123709890846858),(819,3514653),(820,1612345298024603689),(821,14499591230488700059682),(822,127008090284167),(823,14794739135668052885538),(824,14499591248083033849922),(827,3186983),(829,2150183023526277184971203076702218),(830,1121528813870227632),(832,3187015),(833,7600716163088030679087),(834,428),(835,1116992772810154000),(836,62126366629905),(837,3547439),(838,1121528264047395029),(839,14429905050),(840,3219763),(841,8855446079355061403737),(842,113259362074671),(844,48384350666774),(845,1035945575462789254),(846,846820507706404471017958989846),(848,3547447),(849,614054529363309102598229131288),(850,3350841),(852,3416379),(854,8486150848334338334799),(855,9187564033879257505968),(857,16175112241),(858,80273610948675),(860,13577452218726092701775),(862,75264524642109967430238414),(863,1639371844329496620),(864,3547457),(865,136903359135890),(866,1080987069696835665),(868,3318099),(869,14942313105852063088706),(870,1035908187906162790),(871,15052993570294320398402),(872,123709890822172),(873,247614002861602096447494873094),(874,15089945614031377539106),(877,1121522216330772663),(878,3481935),(879,3514703),(880,297137347494756763937762803746),(881,3187027),(883,1080944184179867760),(884,75264635367607107359219900),(885,98967321264173),(886,3383639),(887,12282355847),(888,3449175),(889,8523413693231168676015),(890,3514711),(892,111829881547431942942285874),(894,1121520016703504534),(895,136904701403248),(896,927827290380279867),(897,3514715),(898,12618009843414642122777),(899,74962293182703809349656776),(901,1116979029653635192),(903,4464634536726706651192),(904,1035927977571672118),(905,65289853522526062416937096),(906,1080992019110232239),(910,75264192587205291147804856),(911,1035945575932190859),(912,3449191),(914,932341340536184971),(915,126458401448087),(917,9150666047630170783802),(921,3416427),(922,13893214406),(923,69823399137573463825858662),(925,927784408151613483),(932,15201202598604196995097),(935,648571678695759951),(938,14795212040019890470978),(941,100949254004974105169363023),(947,100617461899411),(948,1008923428546789520),(951,175929444237359),(952,103367400792108542938767439),(958,571997215260460432665081200814),(962,7583793199),(963,136904768422005),(969,83568923975735),(981,684627416971264024),(982,544997683829080120),(988,1855545175393804336),(999,9150670557827942711496),(1000,8486475169637500305608),(1004,15637749806),(1016,13208413748962376736809),(1017,8597218685024632193230),(1019,819735405792378934),(1021,80273610948666),(1024,1026919682832433320),(1025,508963937866678320),(1027,927821796849270862),(1028,136903694655641),(1029,963869287847886934),(1031,80273610948698),(1033,1008905284121591904),(1035,75264524628593670587252920),(1037,13761568335255637671942),(1041,13429720619805338624043),(1043,544997684231733304),(1045,13577348635934797389872),(1046,2028404384168011861222356129300486),(1047,9187582063123053093072),(1049,101167352152230),(1050,8264843959346414444571),(1052,8855486620552029077654),(1053,113259965956124),(1057,136904701575337),(1060,10268131344),(1078,1008923972396064826),(1091,136349642866745),(1120,886440030015614491292758392911),(1121,927827290380263451),(1122,24832032869),(1126,13651671604913836523570),(1145,11807033231835310555183),(1164,1639370194860736556),(1165,12618090910408166268950),(1166,9150666047629634240600),(1167,196819561537603),(1168,196819561537571),(1169,1026942225639678146),(1170,614090803521155593099473961007),(1172,12618036865563303231567),(1173,123707272380432),(1174,9150621011627119288416),(1175,9150621011629736509529),(1176,8120623152),(1178,113813212446865),(1180,3449209),(1181,126451555524666),(1183,1585329197751664657),(1184,3383599),(1185,15200662114420499546160),(1188,8486511163792654278743),(1191,96768432398353),(1192,12282183766),(1193,1008885487811289135),(1195,3481959),(1199,8855473096552094556231),(1200,100615380738099),(1201,74962256293719262832951494),(1202,1080917242319331386),(1204,118209782366265),(1205,1040456872678252694),(1206,12618550336945597931607),(1207,11142297321521979711530),(1209,13893156945),(1210,175929444204591),(1211,1080949679992873053),(1214,1080949679992578107),(1215,13960339527),(1216,12618090910408166268998),(1217,1121530462734835865),(1218,100617260548135),(1219,436899747295887408),(1220,132502963167313),(1221,103367400738063147178860569),(1223,932354531118497878),(1224,123708951281809),(1225,1396182408629731366),(1227,132506722082992),(1228,118211393167510),(1229,132502896615594),(1230,59485062437019639940397353020015870024),(1231,1044962122311065775),(1232,1121523864993988761),(1233,8296332496021207130562548075782162),(1234,3514721),(1236,9187577554574884929689),(1240,1013424829015400495),(1241,1026944424931295426),(1243,3481903),(1244,8412728724089973891266),(1245,1121528814205984944),(1246,103915661418669),(1247,118207567044679),(1249,72846193360509896266252482),(1252,131951059468335),(1254,96768768712843),(1255,103371644007116257754800150),(1256,1040432131183337622),(1257,9150593984536427307062),(1260,13087727702),(1261,1117015865104793657),(1262,1121496924475826326),(1263,14315123807345938333762),(1264,1504253408134668358),(1265,123616539322239865447612450),(1266,7158160941804285935750),(1267,14430003350),(1268,856689267750810177992959418397),(1270,3416411),(1271,104577691688796825502064664),(1272,9187564039927108223160),(1273,127008023118031),(1274,79172421369905),(1275,75264524642111064458494120),(1276,136903627784345),(1277,1085491220087185486),(1278,10537320587),(1280,199017712181283),(1282,321),(1283,127005875364010),(1284,1035891143059628115),(1286,126454307012669),(1288,15503745190),(1289,8486470661086043586694),(1290,101167351947411),(1291,7932924192900087103622),(1294,14429667463),(1295,972895731307700371),(1298,16711983288),(1300,3481969),(1301,4169211884478937636886),(1303,11745411121),(1304,3449203),(1305,833263249520951440),(1306,1035927975893524519),(1310,1121528813870317752),(1311,963870386017198219),(1312,53330005327897),(1314,2170465435547780508135207559380998),(1317,3416435),(1319,136346555850807),(1320,66526963761232),(1321,114363102060679),(1323,136349642858551),(1326,131957033476281),(1327,11585073225236054728730),(1330,66526963794000),(1333,810742502202146832),(1335,136352528539703),(1336,13651108582383788974135),(1337,136355885293748),(1339,3481963),(1340,1121528813870055605),(1341,100615649837142),(1342,53330273763357),(1343,118211661455507),(1344,819734300642910255),(1346,8892339564757392785560),(1347,1121528813870399654),(1350,13355929156955920621615),(1352,1630433364417462346),(1353,66528037232687),(1354,1085497267669303441),(1355,1072111691360620170398830813226),(1356,111829918476942290041921591),(1357,873799495061913738),(1358,1085491220020134095),(1360,123708951314577),(1361,131951059410991),(1364,109412029912708484048576559),(1368,118211594215559),(1370,8486470663288824971398),(1376,103915929870492),(1377,125358755668103),(1378,9187505493132019597506),(1381,103371643597287042329468950),(1385,136903694032953),(1386,454635022720153215127120197213664087130129),(1387,75264487681039784630943883),(1389,14564319433),(1390,1695939),(1391,9003074067446503940253),(1392,8486326530506415587462),(1393,91277847448039477437923375),(1395,8892357587952331268290),(1396,11812519982),(1398,886434589258986293865833160751),(1400,123314123386405014953541657),(1403,1117015867252736089),(1404,119310837670039),(1405,113812742299787),(1409,1121528813870391501),(1410,1121515066753458342),(1412,7505387856700126030729720984199195),(1414,1121528813870252208),(1417,7896134288640320413774),(1418,113650834045464184061886489),(1420,968375087236817043),(1421,72846340898429289400500397),(1422,1085494518219399318),(1426,1085494518957400233),(1427,297137347494716231541116469282),(1428,1035925232752582790),(1429,132506252337354),(1432,13208332681419566997542),(1434,1085494518890553551),(1436,136903627759817),(1437,70428415458710187276583046),(1438,1585329197751697487),(1439,1121523865061089449),(1442,8486331036855090659496),(1445,13208413754460270772294),(1449,1121523315976364201),(1451,1121530463808970968),(1453,100616455241874),(1455,100617193644201),(1456,8892357580805304344770),(1458,1228827),(1459,11142090152090762821673),(1463,100949475365906288218857546),(1464,1040450275608510671),(1466,1121528813870317781),(1469,1639371844329545772),(1470,1441214006856900633),(1471,8892393607397393498168),(1472,1121528813870252205),(1475,10470252679),(1477,118761684885575),(1479,9150404814659709632569),(1481,9150670557827942441133),(1483,8486466158589753491595),(1486,411078048925822023393198867443441444667426),(1487,1666466560019808338),(1488,134155184078957),(1492,4381495706021261461097490666356870),(1494,118761684885527),(1495,114363101438023),(1498,109411734719758510718410799),(1499,118761685926041),(1501,1026942224498704541),(1502,111829881506892948957519927),(1503,819754099772031030),(1504,1121523315976626377),(1505,122105197364106410166902818),(1506,118761685942470),(1509,1085494518957547718),(1511,13355924648406880313355),(1512,132506990485703),(1513,132506990485680),(1514,1044962122311327951),(1518,203417369329699),(1519,1040455772025577647),(1521,916177787583101432530488442964),(1522,118761685434439),(1523,13318999609771288756258),(1524,132502896590993),(1525,127008761258150),(1526,1040450275608019079),(1528,1035927981598785670),(1529,15503646855),(1530,136905572950073),(1531,14430118089),(1532,1666466566462398514),(1533,594245071879327059109264850984),(1535,122407096840672632358789126),(1536,9187505488733838868674),(1537,11745411210),(1539,1121523865061097589),(1540,932346290217803914),(1541,136904768413877),(1542,911193692718559914615343013959),(1543,247610677356250354299502420008),(1544,9187564043226247192749),(1545,8855446076609772716209),(1548,221207),(1549,1121520016703463627),(1552,114363102494858),(1553,112443752355270242096283730),(1555,132502896558225),(1556,1040449725517127863),(1557,1044962122311000233),(1558,14564352146),(1559,12765664862997775466522),(1560,12349530259),(1563,8265118744350733107257),(1565,13651113095330338922551),(1569,968389931650171026),(1571,8265109701964690702432),(1574,1035927981598662790),(1575,13893157002),(1576,8265082711149895884847),(1577,3367548648892260790728930442054176270729756678),(1578,65289853396423623583121544),(1579,1040432681274695830),(1580,873794544776331398),(1581,118207634554904),(1582,1040455773166624934),(1583,69823804979453883109982342),(1584,15369437304),(1585,8486326528305781686406),(1587,2089335797133173826439968242941962),(1588,11437499272096421175334),(1589,8855446083207043825808),(1591,8486470661088258211974),(1594,125908511481958),(1598,1008923974476578905),(1602,128104917229737),(1606,8560298174177856389209),(1608,752181411381821518),(1609,8855364996965891448886),(1610,1008925627905581208),(1614,13208386729564038815782),(1616,1026919682966642856),(1621,108203104088588605979025455),(1623,134702523932822),(1624,8486331036855224877224),(1625,16175112368),(1627,614091105974070521880817033383),(1628,74962293209725405503029423),(1629,10537320595),(1631,1035945575932051590),(1633,9150666051479267508390),(1635,2028374673607142817089751238328326),(1636,247606446115881703097323814922),(1637,1121530463808970936),(1638,136347495292971),(1639,873798944769106058),(1640,8265069165717538734161),(1644,103371422682229364935557142),(1646,1085494518152093871),(1647,13355924648408021327914),(1648,1117027412192166038),(1649,833266548190077079),(1653,1026919682631073959),(1655,1540348726412509251),(1658,132503433502889),(1664,1040432681274720431),(1665,1040449723772100783),(1666,11437499272096421175318),(1669,131948911910955),(1670,927840490828922958),(1671,8486430115490425069607),(1673,75264524642109965081100456),(1675,98967590600794),(1677,100059182391339),(1681,96768768704647),(1684,1035926881885814886),(1688,1008919575893114927),(1691,1085481321462112361),(1694,16711983320),(1697,1116976276981882938),(1698,136903694672053),(1705,10847144907794660253719),(1707,411078048925814595148352666896638757109794),(1708,7342512083313423121744144143638577),(1711,11843327642267988451354),(1712,1121530462734844057),(1719,1035941725963935914),(1720,1657386792259280913),(1722,1040450275608486038),(1723,18777373921608059924081185396179214370),(1725,112443752355270242096021554),(1726,10884029392041627942946),(1729,132506722214096),(1731,1026940026280861894),(1734,13023919262985399754778),(1739,963853889651286074),(1740,8523269561548874596490),(1744,503637843795665278203456558679590902759458),(1745,1117005966950203439),(1748,963853891262038105),(1749,1035913683047768091),(1750,74962256293718160435437736),(1752,9150593952648576835612),(1754,1117015867252219962),(1758,5608467799828595679289),(1761,114363102224523),(1763,116010759012502),(1764,932341339932147846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc0cf80a501c1 0x42c08a88548217 0x236c0bf80c111b2 0x664350868b11ba) (w 0x4c470820b12ae 0xac412f411590de 0x4c05f8063022a 0xcfc0f0416f90de)) (q (w 0x2d2c2ef848f08d2 0x7260098529104e 0x186c04782f91059 0xb3407085e50ada) (w 0x6ac2af81c5190a 0x72446c8cc30aae 0x98c0b780250536 0x4541588855017a))) (q (q (w 0x292c49c8063017e 0xd541a5864b12ae 0x14bc47081990416 0x235440688890026) (w 0x18e43788dd11b6 0x28ba05ecc190ad9 0x17aa05fc0e102fe 0x110c14180931036)) (q (w 0x163c0ee85db0bbe 0xc2c60c84eb08c2 0x155c2af80bd017e 0x31a4150817f004a) (w 0x236c40688890a5e 0x98c03185f311ba 0x82c51481990d42 0x21bc00983551496)))) (q (q (q (w 0x35ec049881a817b 0x1b8418541158bbe 0x1b8c218416f8606 0x110c049875901ae) (w 0x176c2ef8d7b022a 0x75413e816f0b1e 0x98c275846103ba 0xd54525820b1452)) (q (w 0x236c40688891832 0x4c2a1886f0be6 0x8ec0a38794822b 0x1a5208ac1150f26) (w 0x1f7c23e8143131e 0x18f431c811d012e 0x103c022830b0b3e 0x1bd446a880d1112))) (q (q (w 0xcfc1058a290d0a 0x61c2b6861b04fa 0x1a8415281af0c96 0xc2417640978332) (w 0x21bc113821d039e 0x19dc010819082df 0x5bc185859f0c7a 0x157c04b80e1056e)) (q (w 0x5fc0d785570aba 0x150c05e8115054a 0x236c46a880d0a5e 0x1a84131806311ba) (w 0x82c51481990c96 0x161a04bc86f0026 0x157c1c48cab0fb2 0x18c46d860f0c22))))) (q (q (q (q (w 0x17c2f0820b12ae 0x292c131809711b2 0x2f6009886f06aa 0x20e42a584730075) (w 0xea08ac0c90abe 0x107c19f8473091a 0x1d54372416f8192 0x64601d84311802)) (q (w 0x13243ca893f11a5 0x64406987bb028e 0x123c0b7854b0ac6 0x38423581150c1a) (w 0x31a41508a350126 0x178422180bd056a 0x2364294805f0bbe 0x26944ab8a4b012e))) (q (q (w 0x1a1410583550d42 0x4c14b82630332 0x222c46a888911ae 0x18c43788dd11b6) (w 0xe4c36a8526812f 0xb5c3dd80bd8502 0x17c2f0860f056a 0x17cc43788d5101a)) (q (w 0x17e46d80130a52 0x29dc1408d59038d 0x108c36541158416 0x1c7425a83a50076) (w 0x110427784f282df 0x234c1e2839d075a 0x7b40b4864302de 0x29407083651a2e)))) (q (q (q (w 0x123c2f0817f049e 0xad4309860f1066 0x302c02f825d022a 0x235c2af85650ac6) (w 0x222c46a880d1112 0x25c42a806311ba 0x10ac35b88db0a52 0xd5452581990d16)) (q (w 0x197202fc86f0026 0x6b466340a582e6 0x7b41c98281079a 0xb5416b8d170f76) (w 0xa40528833056a 0x17c64e854b02fe 0x14a410586b712ae 0x203400985430856))) (q (q (w 0x21bc46e88db11aa 0x17e04b885500c6 0xf3408ac22715d1 0x5be15a88dd0c0e) (w 0x67c4a0837d01c1 0x237415a816f0216 0x17c46c809710aa 0x42c4db820a82df)) (q (w 0x17c46c809710aa 0x120c34c803a8323 0xcfc0648b05091e 0x6442ae82b11066) (w 0x215402f88d902de 0x17e2978063012e 0x2604031c6f50d09 0x123c297855d067e)))))) (q (q (q (q (q (w 0x25e02f803b0026 0x93a0b7c3890e29 0x1c420c8c4291276 0x20cc12785bb04c6) (w 0x10a42f085ef0322 0x106432041918026 0x10a44d284570992 0x71624786850dea)) (q (w 0x8bc0e4c973023d 0x98c46681c50c52 0xcfc1a58a310e22 0x17c34286f51302) (w 0x71601d848f0026 0x167c0eec39b18cd 0x97464e8a8d0326 0x218442e8d1b04ce))) (q (q (w 0x7145de85df10be 0x82c53b87210852 0x17c34286f519de 0xd2c51888c5091e) (w 0x212a0e2c0130076 0x78643c88771956 0x20cc1a58721038a 0x5bc2c380e102e6)) (q (w 0x644307855f0712 0x4c01d805f012e 0x34c08b829c812f 0x1bd423c82b504c6) (w 0x38424780130d0a 0x167c13381dc8323 0x327454686f90326 0x21743888d1b00ae)))) (q (q (q (w 0x7840c8885f10c2 0x82c53b87210852 0x17c34286f519de 0xd2c51888c5091e) (w 0x71607080130076 0x346c54685470059 0x217c3fa885d0e22 0x4c1058a770322)) (q (w 0xb41c5419181c2 0x159406a8259148a 0x21dc42586f90312 0x64443c87f910f6) (w 0x231467780e1038a 0x2604013834b1462 0x10a434286f508f2 0xec247801300be))) (q (q (w 0x4fc57d8c4e805b 0xcfc43b838110d6 0x10a423c80c91302 0x152408b87c28323) (w 0xad45de80d318d2 0x26041a58a310c8a 0x10a434286f508f2 0x71601d848f0026)) (q (w 0xe0442885831add 0x1bd44c0833f10ba 0x6440e280130d0a 0x17c34286f5005a) (w 0xb6009803b091e 0x3245ad80111805 0x646009842908f2 0x23340c883cd01c1))))) (q (q (q (q (w 0x32401682b304aa 0xd2c37a8a3108f2 0xec214848f0d0a 0x29742ab82b500be) (w 0xb6009852f012e 0x21dc13a81430fcd 0x25e44c88f11032 0x13940c8c3f11aed)) (q (w 0xf14520839d0726 0x1e720e2c1990d82 0x241c473893f012e 0x269425a848f00be) (w 0x44a04bc02d0d0a 0x2b7a0eec1990d82 0x39c42b41e78b5a 0x21c423582d501c2))) (q (q (w 0x98c05e40e791d2 0x39c409865d10ae 0x1ef419e81dd03ce 0x23ac40888e30c82) (w 0x4c44788e510e2 0xd2c51882b50be6 0x2f60cc868b0d82 0xf3443d8aa91219)) (q (w 0x189c2cd822301c2 0xf1411382f509c6 0x25c05e8607038e 0x123c009820b14ee) (w 0x12bc25a84bd0972 0x25e0168609056a 0x1f0c48381c510b9 0x2f640c88f11132)))) (q (q (q (w 0x39e43885a10789 0x1f4c3f187d70389 0x13a44bb87a70f9a 0x8163ae8d7a83cf) (w 0x71210ec0a51065 0x1dfc3cc87830f1a 0x1a144d2893f0f12 0x21842948c3a838b)) (q (w 0x79c0a181c5121a 0xd2c51883c5017a 0x190461d8856838b 0x7161a58a31038a) (w 0x21c4073893f0071 0x1a144d281c510f6 0x12f4247805f0bc2 0x25c10e802d096a))) (q (q (w 0x6fc2a741c58026 0x32ac0c4890d0a9a 0x6fe1a587210026 0x343a05ec0bd11cd) (w 0x18cc117833f0392 0x218442b813d193a 0x78405e81bf10be 0x183c2af816f01c2)) (q (w 0x17c1a58721038a 0x12bc25a84bd091e 0x87401685f318c2 0x21aa04bc013012e) (w 0x2f643d88710c66 0x1a40ee814319a1 0x23ac4748c371162 0x50c0f3413d80be))))))) (q (q (q (q (q (q (w 0x17c1ce83c508da 0x2be415880bd027a 0x157462e8a5d067e 0x12f425a80970aae) (w 0xb6297848f005a 0x104204bc2630ad9 0x13a442a413d824a 0x5be3e9848f078a)) (q (w 0x215c25a84b70135 0x212c3e982fb02de 0x6fe31988608137 0xf4c617804f09f1) (w 0xbec09285150a1e 0x1a14381842b0d6e 0x54c43287891096 0x21343fa88590992))) (q (q (w 0x1bd44c0891b004e 0x2154026848f0d0a 0x1f4c04d816f10ae 0x3fc02e8132809f) (w 0x4942788393058e 0x1fd442c884b05f6 0x10ac33186b7109a 0x3343e98981004e)) (q (w 0x1bd448d804f0f5e 0x13424788550d0a 0x5bc42b892b0136 0x176031891a809f) (w 0x181a04dc145009d 0x17dc36782f913c6 0xbe2f185e5005e 0xa2a07fc82f0c4d)))) (q (q (q (w 0x16841df41338e1a 0xba4176416f90e2 0x7264ab820a838b 0x189a0eec26305b9) (w 0xc141c483851b06 0x5dc53985a915be 0x876368862683cf 0x188a12fc1390cb1)) (q (w 0x21a4294834b04c6 0x16c437f889f1136 0x2b9c07f89c284e3 0x189c2f085ed04e2) (w 0x16a4009817909fa 0x2b8c4734283860a 0xe74345887111d2 0x90407082770332))) (q (q (w 0x3fc58d83db044e 0x5c414b848f0c0a 0x189c2f082710bda 0x109207fc5a90026) (w 0x137443b427197ee 0x16ec131887910de 0xf1c14b8271009a 0x904689427187b6)) (q (w 0x78213bc1711376 0x1340708aed1532 0x28c421282410abe 0x1842e785cb0e42) (w 0xf1c13b82710696 0x17b429780ff007a 0x4c14b86270bc2 0xa5614183050b52))))) (q (q (q (q (w 0x227c44d812310d1 0x2eec12082b5112a 0x186403085cf0c22 0x109c2f981790b62) (w 0xf42d480131702 0x132030c29509c6 0x1a43ad833f178a 0x1b7446988e911ce)) (q (w 0x13fc271820b077e 0x18645ab4123807a 0xa5c03083db0246 0x223a030c2950506) (w 0x138c1ed8923077e 0xa6e1e2888e8247 0xd2c1e286f1025d 0xa6c60084cb009a))) (q (q (w 0x138c2808061091e 0x5e414b8283052a 0x138c27e829a80c3 0x123c0f38a730c4e) (w 0x18418285a902ee 0x10a41ad8c90825f 0x222c44f80d11422 0x79e00780150032)) (q (w 0x2eea141cbd11795 0x4bc0bc84e303ce 0x79e2d4852f0506 0xa0e1898bb714ad) (w 0x1a214ac0c904c6 0x21e443584c107b6 0x2dc414b82950ae6 0xa54057886e852b)))) (q (q (q (w 0x1c3a057c4890192 0x53c1ed88711b6a 0x7742b987b10982 0x178414b84290ade) (w 0xc140f3862700c2 0x1c3a0eec4630b52 0xf6c0a288d3092e 0x17840ee82bd0982)) (q (w 0x16a418281e70c4e 0x121c19f80ae83bb 0x4bc14b81dd009a 0x5dc2f884530bc2) (w 0xc140f3862700c2 0x32414140af8b52 0x10a416e41dd8912 0x21fc13181dd009a))) (q (q (w 0x17c422980af11c2 0xa5c0f386270bc2 0x18418285a902ee 0x2b8c48540af825e) (w 0x1a2c1fc893110fe 0x38411381990d82 0xa5c05784650b56 0xadc180406180c2)) (q (w 0x1860308012815f 0x17c419e81090c4d 0x16a45e9817902ee 0x72c3898488825f) (w 0x72c08c41dd97da 0x19b40ee84390142 0x44a08cc0e5176e 0x123c0cc86c1073a)))))) (q (q (q (q (q (w 0x173c2e683db0232 0xb7c03085a90b56 0x72e0bb8171052e 0x66436081350225) (w 0x123c49187cf13e6 0x28745d441dd8a06 0x114421c80a106f6 0x189c28181dd176e)) (q (w 0x33844f381cb040e 0x5e40a4814701ca 0x5dc16f80610b52 0x39a050c171052e) (w 0x1fba0e5c87f10da 0xe741ed84f116fe 0x23820eec1990d82 0x125c234808d811a))) (q (q (w 0x44c0e58d0503ba 0xd5436086a113da 0x72e14b804d0332 0x4c03085a90292) (w 0x363414540a18142 0x464097848f05ea 0x173c2e6876907b6 0x5e41208b9312d6)) (q (w 0x5dc16f80130b52 0x4660728171052e 0x4c08c809701c1 0x29bc0a380e516ca) (w 0xa5c0a489db0ae6 0x1f7a08cc0a1149e 0x5a431c8bff023a 0xa940ab81af0c7a)))) (q (q (q (w 0x1cc09f80c906ae 0x28c434388c5008a 0x9f40a386a10de2 0x4e408d81990696) (w 0x11613182970ada 0xefc2e082a70fdd 0x38412085cf07b6 0x293c08c804d008a)) (q (w 0x2842b9814913b6 0x1842d481ed052e 0x5ac43540458026 0x89c2bf40738fb6) (w 0x27bc3d340a1852e 0x43c22e82a28233 0x1014039811901a6 0x27b405085ab0b9e))) (q (q (w 0xd540e586a10de2 0x16a402681990696 0x7e4009852f00c2 0x181a08cc297008a) (w 0x66435082a3081e 0x4be207857e823b 0x5bc034852317c9 0x3240978c6910de)) (q (w 0x1a8414b81f9023a 0x2a1208ec3db0332 0x173c08e8073080a 0x4c03085a90142) (w 0x46414b804503f2 0x13c417d8d5e8143 0x236c3f48879024a 0x1140fc80a10233))))) (q (q (q (q (w 0x1160098061052e 0x21e409282fb08c1 0x4c03088db0fd2 0xf42f082708143) (w 0x102c08480ff0c4e 0x14bc02282770672 0x16a42e782970026 0xbec66f87de81ff)) (q (w 0x29dc6d582ed0a52 0x66410584eb0c96 0x27ec091410984c6 0x42401e86050c4e) (w 0x5e411089bd039e 0x14bc022827700c2 0x173c05082970026 0x32aa084c5a90b9a))) (q (q (w 0x25c1a58dab0e42 0x17342af810901c2 0x14bc022827700c2 0x28414b85a90026) (w 0x36ac0c484168213 0x904070809703b2 0x9dc0308109044e 0x16a4009852f008a)) (q (w 0x35ea050c0a1052e 0x190c3ae872f0532 0x42615b82b90cde 0x17b427b8ac50dd1) (w 0x3fc206833d10e2 0x2f4c2e782f507b6 0x28c40848589038e 0x21dc49d834b0e42)))) (q (q (q (w 0x1f5443987f910de 0x17cc13b80a110d2 0x16c4009852f008a 0x16a40f68179052e) (w 0x8ac0e6404580c2 0x28641a88d280c3 0x3fe3f7812511c1 0xa7a08ec3db077d)) (q (w 0x1e52091c2a11aa6 0x269466c891b127e 0x3bc623412f8dea 0x123c1ed839c81df) (w 0x13ca0b7c09b10ae 0x217422b87710846 0x14bc35e884d10b2 0xf1c1f283e110c2))) (q (q (w 0x215c0278131091e 0x13426583ad0136 0x5de42d884f1802 0xa045df82b514f1) (w 0x14bc113820f1856 0x5bc5868b810aee 0x17a0d7c42b0d6e 0x1340b781af087e)) (q (w 0x2144427885b1802 0xe741a586f102ee 0x123c04d8857078a 0x72e42d8050835f) (w 0x736211844b049d 0x72a0eec37704a1 0x5bc0bb8851035e 0x215c247839d078a)))))))) (q (q (q (q (q (q (q (w 0x5be1a586f10136 0xbca0bbc42906a1 0x3640ea8267024e 0x2ec365865b02d2) (w 0x2604013836f10be 0xb1425d804d00ba 0x21640fc82cb0592 0x216c427884d0fea)) (q (w 0x1bc427384e5073a 0x21941aa86a90696 0x215c1e2816f1096 0x36642a848f0136) (w 0x126c19a8377005d 0x21343fa885901b2 0x212c43284e7073a 0x26c42b83c502de))) (q (q (w 0x1e22017c855091e 0x2b0c42881430b7a 0x26c42b885b091e 0x120c1eb40d9809e) (w 0x16f41ed8851027e 0x123c0a18789073a 0x364082809b10ae 0x50426640d9809e)) (q (w 0xccc04d804f01b2 0x215a017c02f0672 0x4f2027c851037e 0x1ef43dd87b109d2) (w 0x28c41a5409b8f4e 0x49e17c8da081b3 0x1e5a09ecb131161 0x8b42ad416f8c9a)))) (q (q (q (w 0x6fe16584a0835f 0x28f45ab829313ed 0xe320e5c2450482 0xaf410141e79086) (w 0x8861488684840f 0xcdc17a82fb0439 0x32ca10ec53f0a82 0x8742ac42458b86)) (q (w 0x52c535421d90ea 0x87435988fb0476 0x8760bc817b02ea 0x360a128c1410f81) (w 0xbd431384e3023a 0x14fc29e8541048a 0x1eb208ec21d11ca 0x68a122c2bd092e))) (q (q (w 0x68e04080f981f2 0x239429e853b133e 0xefa138c11d043a 0xcfc1b542778322) (w 0x34f45e28c751206 0xf1459e848f116a 0x1c8410e88e50676 0xa0e08e88fb0696)) (q (w 0x22d41c7814318d5 0x202c214835b09b6 0x10ac38684e30506 0x9d43f2835513da) (w 0x5ec0ba8893102a 0x14c408e88fb02f2 0x202141c21d11ca 0x14ec4cf86db0dde))))) (q (q (q (q (w 0x47410e88e50a7a 0x216c28382508523 0x1f941a586f10522 0x23ec449881504ea) (w 0x21d410e88e50a62 0x17c009842908c6 0x9c45c7421d823a 0x231c10182b5144a)) (q (w 0xa0c31382f5043a 0x14fc2a0842b0d6e 0x21d40bc817b02ea 0x47447b805f0026) (w 0x2ffc21784ac843b 0x18f40b4839b0c72 0x34a429481830722 0x189c2ab84e30042))) (q (q (w 0xbd417b82f902fe 0x8bc0ec8559082e 0x17c47b821d01c2 0x14c42a0853b0026) (w 0x224c40a853f0a7a 0x23ec0bc817b02ea 0x163208ec875023a 0x22e08e808b0806)) (q (w 0x8920bac3cd10f5 0x1b45f841798b06 0x31641ec805b0a5e 0xc8c05380f5090a) (w 0x15fa036c0a70876 0x29c07d8c5f0746 0x29c21d417b8a5e 0xffc0a4817b01ea)))) (q (q (q (w 0x113c4d88453080a 0x1b407083231372 0x52407d406d823a 0x12141eb417b814e) (w 0x1b60368a5302f6 0x10ea0bdcb5f04a5 0x29c036821d81ee 0x876053821c80db)) (q (w 0x882099c6ed0265 0xe82128c41f0192 0x118c51f84370672 0x147a129c21d014e) (w 0xef40704271940a 0x205c30685c90942 0xa0e08e84090f2e 0xb9c2f282371991))) (q (q (w 0x93c2bf81c70626 0x238c32084a10722 0x215c47487bd0576 0x6840d2429191de) (w 0x14bc3cb82830522 0xf5c22980130812 0x16c13888eb0116 0x12140778043073e)) (q (w 0x94c02680f50902 0x32442b87bd0576 0x874036841f0646 0xf6c099408b871e) (w 0x3ec57b8a5308f2 0x29c20f80c9009a 0x11c2077c21d00da 0xbd423a84e90276)))))) (q (q (q (q (q (w 0x1c34101828b061a 0x16402a842b0d6e 0xfec22a84510742 0x47419183db16c2) (w 0x156077848507ae 0x1541e384810079 0xc41db40558116 0x15402cc0fb147e)) (q (w 0x16202ac21d014e 0x1eaa02cc21d014e 0x184420087f70576 0x16407a8481090a) (w 0x29c02a82b503f2 0x6245154055843a 0x37243fb86cd01c2 0x324373836718b6))) (q (q (w 0x3d410e80a70646 0x29c36140598902 0xa8c045c2b503f2 0x2df43e140ef8192) (w 0x3be077818906c6 0x3bc430808b0799 0x10ac35b834b0c8a 0x3be5f880e08117)) (q (w 0x22e07a821d0116 0x317c1c38c130af1 0x22c4f9852f17aa 0x3d410e806d014e) (w 0x15402c839f00b6 0x15451f83a080ab 0xce421b4059843a 0x156053805500b2)))) (q (q (q (w 0x10ea02cc08d10fd 0x156053805501ca 0x1214026833f04a1 0x15602a83d9043a) (w 0x26ca036c11d0679 0x47425d408b823a 0x29e08e89b8811b 0x2b9a07ac11d12c5)) (q (w 0x4746c340fb823a 0x4ee08e8ac48267 0x300200bc11d002d 0x47426541a5823a) (w 0x94608e896a843b 0x32da129c11d08fd 0x4743834271823a 0xa4608e84148507))) (q (q (w 0x14214ac11d1001 0x4746504051823a 0xa6e08e83fc8533 0x33aa14ec11d0651) (w 0x4740ff42a7823a 0xab608e877c83ff 0xf0a006c11d0019 0x47438e42c3823a)) (q (w 0xb7e08e89f6858f 0x56a174c11d1971 0x47430a415b823a 0x47608e81ca860b) (w 0x1565b880551ae9 0x36418d831d14e1 0xc6c18b82208397 0xc8e5e887ce8643))))) (q (q (q (q (w 0x1e32194c1f10cf5 0x12d402a43358296 0xd7439a81a4866f 0x3642ef433b80aa) (w 0x72e0e5886681b3 0x138409281450fad 0x4a18cc31b0632 0x18c23b41cb8396)) (q (w 0x1492031c31b062e 0xcc6214305860a 0x4ac5ad86b51562 0x72c42680f7025a) (w 0xcf60e5884d0d1e 0x1ecc37a849908ed 0xc6c18b81410d0a 0x1e3219ec33d110a))) (q (q (w 0xcf444643458286 0xc6c18e80d8867b 0xd8e12a80d98026 0x22a43d980e313ba) (w 0x213403184970932 0xbec43340638396 0xabc15a8367838e 0x18c44280f706c6)) (q (w 0x72c426833d0fae 0x1dc19a4063911a 0xd143eb433580c6 0x1eca19ec3670942) (w 0x17e408088a91306 0x1bd42f08477067a 0xc5c1908685049e 0x18c009831b063a)))) (q (q (q (w 0x191a190c1cb109a 0x181c1e6849b04f6 0x1ecc16580d9049e 0x123c25a84b71152) (w 0x2204190888500aa 0xc6c3fe831d066a 0x150c0318013064e 0x3dc4c243219062)) (q (w 0xd2c12a87210aa2 0x226418e831701b2 0xc9e0e5884d0642 0x17d42af860d1151) (w 0x1c8423b891f091e 0x93c1a586f50bc2 0xc6c18e83170d0a 0x221419088990026))) (q (q (w 0xbe40e34321864e 0x19e4348866b04d2 0x247c0d8818f0bee 0xd2c13d87210aa2) (w 0xc7418b80d9049e 0x1400187fd1122 0xc8410981cb0636 0xe45488990026)) (q (w 0x22243ab87030631 0x53c560400580c6 0x34041bf8ce305ca 0x178412a862713a2) (w 0x10cc00285d90bbe 0x2fac0cd808b1b5a 0xc0cf88670a5e 0x4c18d831d062a))))))) (q (q (q (q (q (q (w 0x72c426832100c6 0xad451788028007 0x149458283db1066 0x157c04588a1005a) (w 0x14bc4cf8beb150e 0x21340cf8063062a 0x1600183210396 0x183406484b506ad)) (q (w 0x247c0bf855f0566 0x9542f087210aa2 0x364127834b0dea 0xc5c00288990d0a) (w 0x18c009831b063a 0xe0e5884d0006 0xc4c02e85e117e9 0xf74186400585ba))) (q (q (w 0x366001827680c7 0x7ec117822b0bd1 0x72e0768cba8363 0x9a621586b711e5) (w 0x190a13bc15303f1 0x23e400182eb0772 0x9ee47587c71042 0x21ea159c2f910f5)) (q (w 0x1444159827b05ee 0xace0a5878a84f7 0x1b04034807f0501 0x2cc440c430d8332) (w 0x23220aec15702ba 0x125c08343159292 0xc5e2e088be820f 0x1a2145c4990515)))) (q (q (q (w 0xc28980bb06e2 0xc6e03e81c68633 0x243218ec21315c1 0x198c05c43218a52) (w 0x25dc0a488ea864f 0x103219ac0dd0256 0x10ac18d8a7d064e 0x524475807d078a)) (q (w 0x4ac43d87eb066a 0x23e441080dd0236 0xb8a06ec00311ba 0x25841e943278576) (w 0x1f419ac12509e2 0x32ec21586b70fd6 0xaec278433d91ba 0x10ac35b87eb068b))) (q (q (w 0x3743e3833d10c2 0x454140433d9976 0x5fc0a187a1064e 0xaec1a282a30fd6) (w 0x1adc06480dd0f8e 0x21840cc86a10856 0x37643d833d01da 0x18fa076c0031489)) (q (w 0xc2d141158006 0xcf600184f2864f 0x1b2a195c0030655 0xc4ef43458006) (w 0xd8e00186ce86af 0x18e21b3c0030ce1 0xc003436b8006 0xdde00189a2800f))))) (q (q (q (q (w 0x319a1bdc003072d 0xc629437d8006 0xe1600184ee86ff 0x11ea1c3c00317fd) (w 0xc13a43898006 0xe5e0018af084eb 0x13421dbc0030955 0xc2b843bd8006)) (q (w 0x64600181908783 0xbaa05cc0030171 0xc04142eb8006 0xe00180ba8107) (w 0x7fa05dc1430d89 0x99c2b641ff880a 0x5c60b881a88787 0x1564101823b0d0d))) (q (q (w 0x382101c1990d82 0x72464e43cf9806 0xf8615a81c68393 0x11bc1bb89e10779) (w 0xbdc26f40d581aa 0x181c2ac8747036e 0x2f3a1bbc42b023e 0x96c14243fd8732)) (q (w 0xbdc16285e70166 0x19e400383670cd6 0x5043e340b3831e 0x18f41b580cb031f) (w 0x23e443d807d05ee 0x12c177407d9042 0x28c4084404b85da 0x181c29482f912ae)))) (q (q (q (w 0x24c42ac820b0696 0x32e41088f9121a 0x5f212dc36b0c79 0x13ac1a5811b0c8a) (w 0x5fc3fd8263039e 0x5940b0831f0aba 0x213c5ef81ea82fb 0x58418f816502fa)) (q (w 0x2b7444141658026 0x5c4601417d82c2 0x37c44f417183d2 0x73c009820b14ee) (w 0x203c0b286cd02fa 0x2c9a0b0c01902c2 0xa0420c827d06f2 0x59635b870d0c62))) (q (q (w 0x5f633e81a516ad 0x188433e81a51479 0x1884149817c83d7 0xa1c62b417d83d6) (w 0x92e125838283d7 0xc3c18181fd02c9 0x118c13580d0850b 0x30b424640d1865e)) (q (w 0x70c14c426b8916 0x3820e1c223044a 0x309c070428797d2 0xa6612380e08527) (w 0x30dc3db86330f8d 0xad430989a1091e 0x122c129848c85df 0xe744c4849a84a7)))))) (q (q (q (q (q (w 0x31a41a28bc28607 0x179446d887909ce 0x66435088f5103a 0x14aa197c49f094a) (w 0xc045f18c690a8a 0xd1438d838509ce 0xd9e0b486430d92 0x9641508bad0bb9)) (q (w 0xcbc16681b506ce 0x10ac3b288f5103a 0x66435083551496 0x232c24f84a5091e) (w 0x2432150c1f7092e 0xb342af85b90ba2 0x21e2166c3db044e 0xcbe0cc86a118d2))) (q (q (w 0x22e40c480551209 0x20c1f683dd047a 0x179406c832f035a 0xa841df82cd0bea) (w 0xfe446581c703ee 0x23d440e8497093e 0x10ac3b286b7052e 0xf22041c48f0be6)) (q (w 0x2d9a010c0210046 0x90407040d98366 0x8f617c8b9c8367 0x142a120c2f90c61) (w 0xa8618886ed07b6 0xa166c19f0385 0x26041b781770d02 0x1a141e2839d0dea)))) (q (q (q (w 0x5de02e869c8007 0x70a188c99b01c1 0xcbe0cf8c5703d6 0x36b20f7c30903dd) (w 0xe043a743678336 0x22dc319890686df 0xe0e1f8839c86f3 0x2192110c3310441)) (q (w 0xcc642e88590712 0x242c48883e509b9 0xe2645f88e1122a 0x2402091cd7d0245) (w 0xb2c27843dd886a 0x1e2c0a987b08803 0x8ec1fb894282a7 0x125c02a803a8807))) (q (q (w 0x1eb4438440b891e 0x382207c87f0ae6 0x594187432f865e 0x13941a2416587ca) (w 0x2e2c312441182d2 0x14d429b830a882b 0x5140b587d2883b 0x45608a867e82d7)) (q (w 0x3820b2c74702c9 0x8e4091436786ce 0x592212c2f905ee 0x71a120c6b70482) (w 0x218417d820304ee 0x382101c1450fa6 0x12146e3427797be 0x281c02d8c02884f))))) (q (q (q (q (w 0x21ec1f285b6885f 0x2782218c86b10e2 0x4321d9c3b3181a 0x81a086c5350a6e) (w 0x7541764425884a 0x55c10c88208867 0xba617480e0886f 0x2ad400080ab1425)) (q (w 0x238426388be8873 0x10ee00080890236 0x190c1a2838500c5 0xea031c2fd02d2) (w 0xf641ed835f0b82 0xd6414183a107aa 0xf66044835f8012 0xc9a21fc0a30111))) (q (q (w 0x18cc59e8509093e 0xdf2086c10d07ca 0x5e4070426784ce 0xaf4549842482f3) (w 0x206442e82631262 0x10ac35b890711e2 0x1b4a193c34b0c8a 0x299421e84a50752)) (q (w 0xf6c14d839d0b82 0x1afc1c84425878e 0x1d846bd82e70b2a 0xbdc17c86430e86) (w 0x165221ec34b1462 0x7220eac1d503f6 0x181c21e81b5035a 0x1f0a0dac529038e)))) (q (q (q (w 0x164a0e4c7e7029e 0x166c2b4838b181e 0x88c0bf8271193a 0x9cc109887910e6) (w 0x7f41da41fb853a 0xb24184882b061e 0xc1a111c561058a 0xd8a139c3a70b3a)) (q (w 0xd143a0430786e2 0xdd45bd849f076b 0xdd61df83c5074e 0xe9e3c282230799) (w 0x41c1ac83db0f9d 0x130c42841078112 0x382220c85510be 0xcac38444478dde))) (q (q (w 0x474519444b89ea 0x160435e8b0d147a 0x344a226c5770492 0x92c16f82471816) (w 0x91e2bb8b81161a 0xa4412484af16e9 0x91e3108577048e 0xb32124c5ed00d9)) (q (w 0x14bc4cf424b9a8a 0x67c12588328523 0x744208424b9a8a 0xa020e8c5bf130e) (w 0x259443542398472 0x8e615c82388503 0x1132166c2d31631 0x1572169c52f048e))))))))) (q (q (q (q (q (q (q (q (w 0xb541b24411884e 0xd963f9860c85ab 0x2efa123c52f048d 0xe3416c89bb0b52) (w 0xbc4218a3d023a 0x754084411d8aee 0x15621c6c529036a 0xa162158747050a)) (q (w 0x1f441d1841f173d 0xe361c680ca8747 0x1cda227c1d90fd1 0x2b742a18055095e) (w 0xe5e321839688a3 0x21aa1c1c4a50705 0x114e43b886f0186 0x1e03d80070c9d))) (q (q (w 0xb742cb85e11741 0x1ccc27184d509ae 0xfdc395445586aa 0xbca1fbc78b10f6) (w 0x192c12e805709b2 0xe1c1e140578332 0xe6c02b816906fa 0x1c441c585990b3e)) (q (w 0xd5439987f510b2 0x97642e818b0306 0xefc179c1470d89 0x350c05e437d8a5a) (w 0x13941c1899c8787 0x22fc294856109ce 0x22dc45988af1176 0x308a22bc34b0e42)))) (q (q (q (w 0x116e2f98365083e 0x1784127841517c5 0xcac371875d08b6 0xea41d1836d06ae) (w 0xa0459e848f088a 0x21cc43d893b017a 0x28c434289a50dbe 0x118c1aa87330696)) (q (w 0xe64010822086af 0x2cf424a80d513c2 0x2f4140834716de 0x1b7c439887710f6) (w 0x1c840ae8685134a 0x350c07340d58696 0x123c02a892e8443 0x16841dd878a8733))) (q (q (w 0x350c2de43bb90f6 0x2bda20ac78b10d6 0x2b543d243998732 0x6560ca80e088b7) (w 0x9320cec19d01c1 0x894070424d8426 0x67e0cf80e0844b 0x38211fc23f01c1)) (q (w 0xda407041e583ca 0x117656b80e086d3 0x382233c21318c5 0x11940704469989a) (w 0x11ae66780e088cb 0x382236cc0901c1 0x281c070427184e2 0x11c659d80e088df))))) (q (q (q (q (w 0x38223bccdd01c1 0x340c070447b933e 0x120669180e088ff 0x344a241c2131689) (w 0x84c65844858426 0x123667a80e0890f 0x382255c2131651 0x84c0d34197832e)) (q (w 0x3c610980f0834f 0x38214ac29501c1 0xa7407044ad8e4a 0xab610982ac853b) (w 0x6ea25bc2130aa5 0x35bc07041bb8426 0x12ee37980e08973 0x382107c213041d))) (q (q (w 0x175c070406580ca 0xd861b080e08427 0x3820d0c1a101c1 0x27c07044c1939a) (w 0x131e6e480e0813f 0x382258c4b101c1 0x70c070417b82f6 0x5c60b880e08387)) (q (w 0x3820f5c1eb01c1 0x68c07043ef87de 0xa4614880e08347 0x38216ac2d501c1) (w 0x7ec070424b8496 0x10be21780e083f7 0x38207cc0f901c1 0x540b040e1823a)))) (q (q (q (w 0x10a4002411d801e 0x15f41248610800b 0x92603b816e82c3 0x123c24c80550099) (w 0x1336113894e8997 0x1a8463480bf0c0d 0x50452b44d18332 0x100c4248d4289ab)) (q (w 0x21dc438842b104e 0xa5c2b9887f10f6 0x13660a087ee89af 0x1fca26fc23b0565) (w 0x1386309861117f2 0xa8c06981470f61 0x8ec574878b02fe 0x6643508607044e))) (q (q (w 0x56406b837e89c7 0x6244b782a504f2 0x1b2277c2e709db 0x13ce59c81a50d1a) (w 0x21dc4b780470651 0x20646d043298ff2 0xca413182f909da 0x1e1411c83cd04fa)) (q (w 0x1a2c21586b7045e 0xd2c51881990d42 0x14e429985da8653 0x78c048811489db) (w 0x11c00f815903e2 0x25bc634829f0546 0x6046d0401f8312 0x98c17c8c6905ee)))))) (q (q (q (q (q (w 0x9b400f88771032 0x5243e3401f845e 0xb742af8c06808f 0x122419f841f0a9e) (w 0x1a8415280c90916 0x12f41a587210332 0x1ec20c0c04d022b 0x138c0f1c2bb0292)) (q (w 0xae4277426d809a 0x1564303896f04fa 0xb760cc86a10d16 0x31a417c81850c85) (w 0xbac15d83cb0726 0x664350842b0d6e 0x98c1a58a3109da 0xbae51f89fc830b))) (q (q (w 0x103c1e1856b1091 0x21c4140887b10fe 0xf2e11d86068787 0xbdc0d681570245) (w 0x71c3038c6905f2 0x28c427681990d42 0xc6a091c2630696 0x58430941ad828a)) (q (w 0x50c3d04161843a 0xc2e117830a8637 0x10a415a8787049d 0x93e43d886f079a) (w 0xa12045c08b0a49 0x21ec4358281045e 0x46c1e9440f8ff2 0x8e415b8126897b)))) (q (q (q (w 0xb7a093c3cd0f0a 0x87451e82db05b2 0x137c303421d8c42 0xd5c02641e383c6) (w 0x21e414b886b01aa 0x103405740d590e2 0x16d42d985590c0e 0xe2c19f859f0a96)) (q (w 0x21bc25c81cf0b06 0xd2c390829701aa 0x24ec43b88730ff2 0x8e443884d710f2) (w 0x2be21586b710f6 0x2ba40fc808508b9 0x5c40bf80e503be 0xc468282a50ba6))) (q (q (w 0x46c09f80c90e4e 0x12e40e7858309d6 0x98c0cc86a1052e 0x22e408689048063) (w 0x1c34474890d1222 0x242a06ac42b0e8e 0xbdc12d40e5864e 0x55c0c68093046a)) (q (w 0x31a46828607038e 0x98c27681990d42 0x1adc11c834b1462 0xd0c03440938856) (w 0x17e415d88e1076e 0x10641f283fd0126 0x13b4215870d08ae 0x28c42ed85df0886))))) (q (q (q (q (w 0x1ccc1d482630696 0xa5c072852906aa 0x4341228388821b 0x14240ea8bfa821b) (w 0x32c45d87f10bca 0xdf41d4810d122a 0x1ccc390842b0e1a 0x176c2ef844306aa)) (q (w 0x28c414b80e50a52 0x24a086c2630696 0x276c47588b107fa 0x39429485df021a) (w 0xd2c518829701aa 0x35613183550e66 0x1f14086c1410fd1 0x241446d818504ea))) (q (q (w 0x23a440e890d1172 0xd2c518826309da 0x1f6c05d839c830b 0x22bc1b28275091e) (w 0x28c42768629100a 0xd143af40bb8696 0xadc0268d7b092a 0x123c1d4809306ca)) (q (w 0x2ec20c8b3d07fa 0x176c20f84430bc2 0x1c3414b85290bbe 0x13b41aa87330856) (w 0x17cc1a58a3104c6 0x1a427283068177 0xf9459e86d50966 0x22dc12088d9056e)))) (q (q (q (w 0x2ec40c812306f2 0x98c276842b0e1a 0x6142f9834b1462 0x20841c689068177) (w 0x13b41aa87330e42 0x77e1a58a3104c6 0x17840498c3706c9 0x176c1fe804d083e)) (q (w 0x234c32086f90bbe 0x77c05d88e71162 0xc406a85f3030a 0x1ccc1a58a31052e) (w 0x2be057826306aa 0x241a05dc87b03c6 0xc405d40d58642 0x61625a83648063))) (q (q (w 0xfe408c815113e9 0x10ac35b8297149e 0x51415a811883c7 0x1f1208cc4b509c2) (w 0x13406180d30292 0x241446d81e30232 0x1a1437a82971172 0x34e1a58a3104c6)) (q (w 0x6341b883fd069d 0x3045a588270126 0x1a043ae8d7b057a 0x1ccc390863d0cde) (w 0x1adc11c84ed06aa 0x28c429485df0856 0xbe417b82630696 0x203406f88048233))))))) (q (q (q (q (q (q (w 0x71423041e382b2 0x192c21586b7040e 0x18a20e2c2630332 0x46423186f91182) (w 0xa5c07281e3038a 0x1ccc1a58a310e42 0x26a2072c26306aa 0x152c15a87930abe)) (q (w 0x1be41fe83470126 0x17840c2804d0c52 0x14a42ef85db083e 0xd2c5188721052e) (w 0x24e13183550e66 0x48c15d81490f85 0xc406980e50126 0x1f2049c0af0176))) (q (q (w 0x264c1fe8d05031a 0x7543f882bd040e 0x32c45d81df01aa 0x1adc0498907121a) (w 0x1c840cc86a10856 0x98c1aa87330696 0x812018c0310176 0x84076866f04ca)) (q (w 0x1dbc15b821903e2 0x5d40c485610aca 0x24ec0f0887910f6 0xa5c3fc887310ee) (w 0x664345842b0d6e 0xc41a58a310e42 0x62415a81808043 0x241400f87c50652)))) (q (q (q (w 0x10ac35b8297121a 0x28c413184ed0d42 0x1a2c1a580310042 0x2df448885f30332) (w 0x10ac35b890d1526 0xc24634401f8062 0x98c09c818915c6 0x61c1c3805e80fb)) (q (w 0x24e11c821902d2 0xbdc17c807d120e 0x76404b8139086e 0x8413184ed003e) (w 0x1a84345842b0d6e 0xc41a58a310332 0x134c0a583c2803f 0x138c11d804d0f16))) (q (q (w 0xa5c43f85731262 0x8643d801f0a5e 0x21ac14089bf00d1 0x684128805f017a) (w 0x21c400f88790a5e 0x136c1c789348063 0x21c40a085a10776 0xef436a8284815f)) (q (w 0x2bc05e886b0502 0x1ec42148161074a 0xad415b82bb00be 0x21c4018804d09c6) (w 0x1c3400f8543052e 0x1fe434287030856 0x17cc43d886910e6 0x2ac10440318042))))) (q (q (q (q (w 0x6840a586fd027e 0x8400f852f066e 0x21ec018826d0062 0xbec26c4021852e) (w 0x48c15e81c514ae 0x2f0422840318a86 0x30bc2c888e8815f 0x123c08d800309d6)) (q (w 0x17840648611027e 0x1345de8a99000a 0x14bc14b83c7015e 0x98c27686850e06) (w 0x48c15a834b1462 0x9d441d40058a86 0x2be40288b10f6e 0x123c0f780fd0915))) (q (q (w 0x1c341f284190482 0x51c3cb40bb857a 0x35c405d80bd8f7a 0x10ac3a380af1402) (w 0xd5439981990c96 0xd2c518826309da 0x2be2af81230576 0x3743e386c313f1)) (q (w 0xa5c0d082ef015e 0x48c15d82b50a5e 0x22c2057c0050a86 0x106405e40bb8006) (w 0xbcc1ce40bd9ae2 0x2ec05e88eb0f8e 0x183c308855f091e 0x2bc0268a990bc2)))) (q (q (q (w 0x1c3414b805f000a 0x98c276842b0e8e 0xaec15a834b1462 0x8401885430246) (w 0x25b41824005803e 0x29c036804d0e6a 0x14bc28b833715ba 0x1edc6b8877e815f)) (q (w 0x35840a5855f0f8e 0x13454c85e10c1e 0x6e402f80af0b8a 0xad415d8031000a) (w 0x1bd451880210246 0x10ac342834b0e8e 0x1600f8543052e 0x10da010c14105d5))) (q (q (w 0x1bac32140af82b2 0x123c1de880905b6 0xab4026886f0006 0x1fe42a1840f078e) (w 0x5841d2833910e6 0x25d42b98869056a 0x2ee21586b710f6 0x1ec405d814910e1)) (q (w 0x25d45498b7d056e 0x14bc14b887b0472 0x1421586b7003e 0x243411783f88177) (w 0x128c0a080b6817b 0x10ac35b822f12ea 0x2de14b826905f6 0x245449881431545)))))) (q (q (q (q (q (w 0x9a417d80b70fd6 0x49c48640b7852e 0x98c276842b0d6e 0x1a2c057834b1462) (w 0x1adc04940cb8332 0xd2c51884ed0856 0x7640cc868b015e 0x4e417c82f7012e)) (q (w 0x132c0c7409384c6 0x34e46e8455078a 0x34c45d80770635 0xbec04988eb0fd6) (w 0x76404b813905ea 0xa5c05b85f30196 0x24c205bc2630a86 0x1fac48a81511546))) (q (q (w 0x9a405e82fb0126 0x2f621586b7052e 0x24c17d81450fd5 0x2f42f980cb0272) (w 0x1400f8543016e 0x1600980bb04c6 0x1541ae84af0265 0x24e258813e803f)) (q (w 0xe141b183ed077d 0x1e2c3ea84490c86 0x264c0a3814104b2 0x5fc6a1849f094a) (w 0x89c0fb8ae90606 0x24c40e386b70d42 0x1fe4002842b0332 0xa5c2b9887f10e6)))) (q (q (q (w 0x7a426240b790e2 0x1ec4067836b0086 0x1e2c11b863d0292 0xa8c13282590296) (w 0x7dc574817f053e 0x24c40e386a1044e 0x1fe400280450332 0xa5c2b9887f10e6)) (q (w 0x125c06d4043816e 0x89c31e83030cb6 0x940e2893105f2 0xc4c0cc86a11326) (w 0x24c2012c00504c6 0x6d205bc993017e 0x20a448585290212 0x71417c80b71222))) (q (q (w 0x1c840cc86a10b62 0x28c427683550e66 0x1402182630696 0xc600980430062) (w 0x13ac1c381430f29 0x55c0c3821502d2 0xbdc1318c6909da 0x66435084a10072)) (q (w 0x8ac114834b1462 0xaf40e380311262 0x3b41ba838a8073 0x190c2b38027070a) (w 0x78410d809104b2 0x21cc43c893b0faa 0x31a415189930ff2 0x16c414b8a0d0312))))) (q (q (q (q (w 0x1a8415e81c7000a 0x1ccc1a587210332 0x24c4115822906aa 0x21cc03187d4804f) (w 0x23c01240438ff2 0x341404b87e30f9a 0x1cc02182fb05ee 0x12a424f84a50816)) (q (w 0x44c01383030106 0x269415e81c70072 0x1a8421586b70d0a 0x8a411380050332) (w 0x4c01889310456 0x13542508136804b 0x9e09880250062 0x1fbc17d81c50025))) (q (q (w 0x96012887f004e 0x52c3c040278566 0x128401384f1028a 0x9421586b7057a) (w 0xbec0b140278062 0x9c43f8025038a 0x96418040258026 0x6a414f81ab004f)) (q (w 0x7dc574848102fe 0xa5c0e38607044e 0x1443987f9008a 0x4c018c1990d42) (w 0x4c40a087b10576 0x5f4382804c8073 0x89c37a82e1067e 0x290434281970aaa)))) (q (q (q (w 0x15dc0a087b10a5e 0x9402282970072 0x15d201cc00510e2 0x32740d5837317ce) (w 0x12040bf81a90436 0xbfc17e822715d2 0x1142d881c70c0e 0x21e443987f90be6)) (q (w 0x4c1a5872110ee 0x10e14b8005004a 0x51c2ac82330f15 0xaec08487b105fe) (w 0x28c4009893b0086 0x16c443b834b0e42 0x21cc3fc80250be6 0x18e01c87d5000a))) (q (q (w 0x123c17085ef16ad 0x18c29780e7032e 0x9400280450072 0x7dc11580268073) (w 0x1a840e38607053e 0x8a44b740278332 0xbf4030406383a6 0x4240e38607004e)) (q (w 0x17cc00285b11276 0x1c840c488730ff2 0x1a2c031834b1462 0x21e443b80250332) (w 0x1162030c013004f 0x210c0de8161034a 0x6ec242820f0b4e 0x18e29785770aae)))))))) (q (q (q (q (q (w 0xa5c434803900c2 0x42201cc025000a 0x29f408640618866 0x192c47481ef0f8a) (w 0x28c413184ed0332 0x182041c2bb0696 0x6643258529087a 0x13b41aa87330e42)) (q (w 0xae41a58a3104c6 0x28346d58a5e80c3 0x16c403087c30282 0x940cc864b0be6) (w 0x18626882bb000a 0xf24152811503e9 0x55c5ee88190f52 0xad415d808300c2))) (q (q (w 0x1a8414b826309a2 0xe41a58a310332 0x332a041c013004a 0x5fc2f78c69056a) (w 0x14bc0cb855705be 0x20c0098577008a 0x1401c81990d42 0x85c3034083804a)) (q (w 0x20c0cc86a118d2 0xc24025408f8072 0x35c13c82dd06d6 0x1f140eb8115009a) (w 0x62403e82a5103a 0x192c350868b052e 0x28c413184ed0332 0x12e15d82b50696)))) (q (q (q (w 0x1f0c09c81411419 0x23c15d804b120a 0x20c012803904c6 0x1bfc03140398026) (w 0x16c414b80830072 0xc201cc025000a 0x1f52013c0270086 0x8cc0a7855905fe)) (q (w 0xaec08481530f62 0x21cc49d8877004e 0x17cc00285b10ff2 0xd2c51887210072) (w 0xc62688027804a 0x71c3ce81511419 0x31a401882e30312 0x1a8421586b70072))) (q (q (w 0x27c2018c0270332 0x53c1474043896a 0x192c0f787c50ab2 0x28c413184ed0332) (w 0xa92031c2bb0696 0x2f7440c83c908e6 0x134031806102ae 0xe400282970086)) (q (w 0xd2c51881990d42 0x9c1318031056a 0x18444f4043804a 0x10e01380430ffe) (w 0x24140e482fb0271 0xc415d80430096 0xe4012802704c6 0x8740f340278026))))) (q (q (q (q (w 0x1bfc2bb8b030276 0x16c414b8039004e 0x160128005008a 0xf3a012c1b304ad) (w 0x4fc09584c7033a 0xcfc21283d6804f 0x15842a587890052 0x217c38884030182)) (q (w 0x218442b886510ba 0x1c84215800510b2 0x2b741aa87330696 0x5fc19f81788053) (w 0x23a449680c10a96 0x23ac47388ef0c82 0x1c8401484470102 0x27f401340298696))) (q (q (w 0xa60148012804f 0x274c018c00310a9 0x134c42c8857009a 0xf1c002852f06ce) (w 0xa600980290a86 0xe5a01cc17101dd 0x152c1c9893f0aca 0x1ebc3c4859d0b3e)) (q (w 0x5040a1838b067e 0x12e43e981cf0b06 0x21643fa805f04ea 0x2694388885f10c2) (w 0x217421586b70d0a 0x212c42b834b0e42 0x2c246174043800a 0xd2c51886850e06)))) (q (q (q (w 0x11621483550e66 0x8fc14d8067010d 0x9c19c804102aa 0x3dc27980eb1672) (w 0x29414a8add0056 0x323402e402785aa 0x11c406480e30552 0x1c7c02d813f044a)) (q (w 0x9c01d8cbf0c76 0xa4021802b00be 0x106260829c804f 0x1eba013c0270025) (w 0xc3e984cb0282 0x1fd42a183c704ea 0x218442b885510b2 0x7c01d80051096))) (w 0x5ea00fc0270052 0xf3c0f28dc3010a 0x7c0cf846f15d2 0xfc013004e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150620989089882620001),(1,284757040333823350210204196942),(2,55),(3,2877845207782699122694),(5,75263602088707657959678102),(6,9187564034428946186434),(9,114),(11,98967590600851),(13,107212048482320),(15,131956429414446),(16,117659959271563),(18,75264524556531677361709102),(21,136903090692231),(22,136905305563302),(23,119309226369078),(24,3691683304904937840506960603627574),(26,123709487775768),(27,1035947225669755014),(28,1035927979115462702),(29,1753174),(30,136905372663886),(32,824257699667599406),(34,34760565358555159717298235),(35,131956495745048),(39,8855446074959027961910),(40,9187514495932623872204),(41,1941675),(42,127008090284239),(43,284758551158957378383563317290),(44,12766263914870369878098),(46,517963990832963606),(47,1966170),(50,8597119600882812846126),(52,481935193277063238),(53,136354542829625),(54,116561924391106),(57,113260167282744),(64,9150666050926625734753),(68,1035928528602734689),(69,1013428677374443714),(70,977399330331181209),(73,11141300270),(74,8560329705974331457736),(77,8264843990134350864408),(78,9187564045975429062872),(79,1008906931710722094),(80,1008892084880891931),(81,118211393020039),(82,1121528264047124661),(83,1013426478418354370),(86,116010826260627),(87,166042362306595),(88,1080977169931173935),(89,312047499297970129331802322202770304161591971738107910),(90,1121520016770343085),(92,386577386038335467288713041540026365878298),(96,108203325485551235583762470),(97,103367400792108542871592982),(98,1117025214175772877),(99,1121514518809747513),(104,123709488128120),(106,1080990362124550243),(108,1360118426701742121),(110,16107331696),(111,109412029908202684592807978),(112,75264524642085771328012334),(115,123155772014650),(116,114363102052491),(117,136903627563161),(119,1035927981262946350),(120,8486470661088258187311),(122,9150666051479267770566),(124,118209782013998),(125,1085491219483205826),(127,1116978477548396571),(129,819741449146253359),(130,819741454247182390),(131,58491062448876438067377824836033978455),(133,11142914411437013393498),(135,103372307846721725492936726),(136,15906488491),(137,1441275036530638904),(142,1597611),(143,62129386946608),(144,1121528812863414441),(151,8701708381787010991888500267868182),(153,119311240388806),(154,927827294809759832),(157,1121520016837673154),(158,8265105228602035347534),(166,544997684231667760),(173,74962293196215707743305896),(174,1612415116274950179),(175,9150458859502760444038),(177,136354542321692),(178,8356649896469834682729152039452706),(179,111234457600773039487164461),(180,14905419600110310195234),(181,1013409975676370998),(182,12282282119),(183,8264825971336050040848),(186,131945288106031),(187,103371644007129451894333462),(188,113812742389806),(189,8855261411430716538926),(200,279804675603033005058632851490),(201,517972787932512298),(202,100616656707630),(204,432),(205,127008761110697),(206,100616522227758),(207,127005875298350),(209,74962256289208513493475374),(211,1035937326977835055),(214,131956495745080),(215,32438747373585),(216,4021732510230953451554),(218,60150000983179944356001973506534735906),(220,136904298897592),(223,66523607801873),(225,101716906524718),(227,491576),(229,12282208403),(230,517967839459205205),(232,74837745199822246566396238572188323958729173316681754),(238,13208332681419567013961),(242,95119232557102),(244,11544125578),(245,1040432131384459310),(249,702645112874147868),(252,136351656902713),(253,270913263334214616653508156870447595856054926784708652),(255,9187514500330737492162),(256,9187582063121241071810),(257,9150666048177778942006),(261,424),(262,1121528813870096557),(264,8486204898674880069660),(265,29319845722914076561358874),(268,1360149213027319846),(271,96768433111086),(272,9150593952648576901178),(273,7464226349789387355821755966365730),(274,11409866798),(280,927825094242844729),(286,3367551376800415157656411500290138221190660130),(289,109411771653779054783848495),(291,1121528813870235793),(292,67705454357184921935142959),(293,1121523315305275438),(294,797231703320035375),(295,616566683673103472690534498351),(297,118211393142934),(302,313090019836924404433357042998722777399335),(303,94906432494147804185616411),(304,1117024658647875633),(307,19109741775203183226652356906829799434),(308,1117024661197520943),(309,118210788769938),(311,12081062034),(312,74962293209700666021568558),(313,111234531356220838533414989),(315,1040455772025577518),(317,594257162170635459568094126127),(319,9150404798711757217846),(321,9150670554527864299720),(322,297139765346468063436345835554),(323,132502560841774),(324,544997683292143664),(325,1585320400987488281),(328,127558852468782),(329,132502292406318),(330,98967590600750),(332,132503030603822),(336,6957463217725043616763841419091990),(339,98967590600871),(341,4464548958985185861649),(351,824256598410469415),(352,193520556802136),(353,8892375600152152965314),(355,9187523507529656582328),(358,1121514516997644435),(361,1121528813870301390),(362,136901479964718),(367,9187564043223227007144),(372,9150670557824788332590),(377,1080987069696909393),(385,8892123343589384847416),(386,1040455223477928143),(389,1657386792527921199),(390,3948013102775342137361),(391,1657386792259289136),(392,132502762373166),(394,8486511197880870289497),(395,9150512855415328997454),(396,960673812940915499691307376719),(398,8486326530504804843567),(401,9150670557827942711495),(405,1805998431794724936),(407,127005875159086),(408,614087779435304772844225495094),(410,96720817753091287584038941),(411,1121523315909517519),(413,1121523315238363330),(414,30226576990133590396829724),(418,1824012830304206920),(421,420),(424,846849518089030855946956030024),(425,14352026303791855362054),(426,416),(428,132505044328583),(429,481935743771099215),(431,74962293182692259645038689),(432,1040455772629164078),(433,1837523629186318408),(435,9150666051479267631150),(436,64685206127272410330783790),(439,356561491731969616492093907023),(443,297139765346391497843291848738),(444,8855473096551423549528),(445,19109802627395240610011181250073182242),(447,411077715827796721407849408258558233034758),(448,4243215057748501389391),(449,66528037576777),(453,517973337956999210),(456,58830449360938),(457,175925820301337),(460,9150593980686123450457),(462,6510280784),(464,13691871370),(465,61481845719324408449308839558192717922),(467,911160443089524823708710330402),(468,1630361895557636173),(472,175925820260381),(473,7464753747913861870062463093432397),(474,1643868845209387080),(475,297135835857889432578000748568),(476,3154452505),(478,15052993577442018517068),(479,6510313552),(480,14315123814493300858897),(482,6510313560),(484,517972787932479526),(485,7583760401),(486,7583760431),(487,11141201966),(488,13960339651),(489,32989308665882),(492,74962293182692262866264161),(494,206724829847640),(496,1515580),(503,118761685311534),(507,74962256262186363356192826),(512,1441218405171699737),(513,1855549574514221073),(517,1040445321497026649),(518,53332421509149),(519,72543149775924155705147439),(520,8523413693781260034214),(521,9187577558973266985127),(522,9150512885655724105786),(523,26391433527334),(525,886401642377635721902182555727),(526,202317723639856),(528,465522895143708307142464802077541291606022),(531,968389931717550246),(533,413),(534,94907429023652301324623898),(535,1040443126635085870),(536,8855446074954934075439),(538,206716307021912),(540,614087780653204251361238106209),(541,57494141424794001620451750688401924183),(542,492748808054210104164257477494990757494818),(543,8486470661638013788257),(544,12766074740591309537306),(547,12282028078),(548,175929980952593),(549,30226687684108831536250908),(550,75264524642109967228846224),(551,702593980617285660),(553,103371644007129451826987030),(557,30511612167709800151641673470340260763679257591842),(559,32989308600346),(562,1117025214175485998),(563,8486326515111373619247),(564,1035927980256313390),(565,873798943158386734),(566,932346290217500718),(568,70428415458710186940743726),(570,1116976276981891161),(571,1085494518152093742),(572,1540279456911474710),(573,1044962122311065646),(574,1540278906820018198),(575,1040449723772100654),(577,8486331036855090610223),(579,8486331036855224827951),(582,132503433453614),(585,3579078226249758760989),(589,66527433523256),(592,3758481425),(597,1035925232282550319),(598,932330344748769326),(603,131951059501103),(604,1035941725963894830),(605,8523413693231168675886),(606,85216178167858),(609,12765628834200420999194),(610,11812552750),(611,932325396476641326),(614,93463790362641),(615,104579684274942151886290970),(617,9150666051479267893455),(620,136349710483484),(622,3948067152569081397327),(632,175925820325917),(637,11807033199946923212847),(645,15201202598604197003289),(646,13577348635934461648913),(650,50031738830877),(652,463919145969901590),(653,1585333595798208599),(654,69521130482871455388450832),(656,7583793169),(661,194620672491619),(663,227),(684,491568),(685,3959816221),(694,481917599077490714),(706,113259361812527),(709,1117015858930720855),(722,1008885487811100719),(727,106394622747099001271402576),(731,544997683829014575),(733,1035891693687857202),(736,66526963753040),(771,458800),(784,136905372786883),(793,62128917250127),(797,1035945575932575878),(800,1035951067315855456),(801,15089887040847405711394),(805,3547451),(808,3318031),(809,3350799),(810,968374534997622918),(816,123709890846858),(819,3514653),(820,1612345298024603689),(832,3187015),(833,7600716163088030679087),(834,428),(836,62126366629905),(837,3547439),(839,14429905050),(841,8855446079355061403737),(844,48384350666774),(845,1035945575462789254),(849,614054529363309102598229131288),(850,3350841),(854,8486150848334338334799),(855,9187564033879257505968),(860,13577452218726092701775),(864,3547457),(865,136903359135890),(866,1080987069696835665),(870,1035908187906162790),(874,15089945614031377539106),(878,3481935),(879,3514703),(886,3383639),(890,3514711),(894,1121520016703504534),(896,927827290380279867),(897,3514715),(901,1116979029653635192),(904,1035927977571672118),(911,1035945575932190859),(912,3449191),(915,126458401448087),(921,3416427),(922,13893214406),(925,927784408151613483),(932,15201202598604196995097),(947,100617461899411),(962,7583793199),(981,684627416971264024),(988,1855545175393804336),(999,9150670557827942711496),(1027,927821796849270862),(1031,80273610948698),(1041,13429720619805338624043),(1045,13577348635934797389872),(1049,101167352152230),(1091,136349642866745),(1121,927827290380263451),(1122,24832032869),(1164,1639370194860736556),(1166,9150666047629634240600),(1168,196819561537571),(1170,614090803521155593099473961007),(1172,12618036865563303231567),(1173,123707272380432),(1181,126451555524666),(1183,1585329197751664657),(1192,12282183766),(1193,1008885487811289135),(1195,3481959),(1199,8855473096552094556231),(1200,100615380738099),(1204,118209782366265),(1214,1080949679992578107),(1215,13960339527),(1216,12618090910408166268998),(1221,103367400738063147178860569),(1224,123708951281809),(1227,132506722082992),(1228,118211393167510),(1234,3514721),(1252,131951059468335),(1255,103371644007116257754800150),(1257,9150593984536427307062),(1260,13087727702),(1262,1121496924475826326),(1266,7158160941804285935750),(1268,856689267750810177992959418397),(1272,9187564039927108223160),(1278,10537320587),(1284,1035891143059628115),(1286,126454307012669),(1289,8486470661086043586694),(1290,101167351947411),(1291,7932924192900087103622),(1295,972895731307700371),(1300,3481969),(1304,3449203),(1310,1121528813870317752),(1320,66526963761232),(1339,3481963),(1341,100615649837142),(1342,53330273763357),(1343,118211661455507),(1344,819734300642910255),(1347,1121528813870399654),(1352,1630433364417462346),(1354,1085497267669303441),(1355,1072111691360620170398830813226),(1357,873799495061913738),(1358,1085491220020134095),(1360,123708951314577),(1361,131951059410991),(1370,8486470663288824971398),(1381,103371643597287042329468950),(1385,136903694032953),(1386,454635022720153215127120197213664087130129),(1389,14564319433),(1390,1695939),(1396,11812519982),(1403,1117015867252736089),(1409,1121528813870391501),(1414,1121528813870252208),(1417,7896134288640320413774),(1418,113650834045464184061886489),(1422,1085494518219399318),(1426,1085494518957400233),(1429,132506252337354),(1434,1085494518890553551),(1436,136903627759817),(1439,1121523865061089449),(1445,13208413754460270772294),(1449,1121523315976364201),(1453,100616455241874),(1469,1639371844329545772),(1471,8892393607397393498168),(1472,1121528813870252205),(1475,10470252679),(1483,8486466158589753491595),(1486,411078048925822023393198867443441444667426),(1495,114363101438023),(1498,109411734719758510718410799),(1518,203417369329699),(1525,127008761258150),(1529,15503646855),(1541,136904768413877),(1544,9187564043226247192749),(1549,1121520016703463627),(1552,114363102494858),(1553,112443752355270242096283730),(1556,1040449725517127863),(1559,12765664862997775466522),(1560,12349530259),(1575,13893157002),(1576,8265082711149895884847),(1578,65289853396423623583121544),(1582,1040455773166624934),(1591,8486470661088258211974),(1598,1008923974476578905),(1606,8560298174177856389209),(1609,8855364996965891448886),(1610,1008925627905581208),(1614,13208386729564038815782),(1623,134702523932822),(1629,10537320595),(1631,1035945575932051590),(1633,9150666051479267508390),(1638,136347495292971),(1647,13355924648408021327914),(1669,131948911910955),(1670,927840490828922958),(1675,98967590600794),(1677,100059182391339),(1688,1008919575893114927),(1691,1085481321462112361),(1698,136903694672053),(1707,411078048925814595148352666896638757109794),(1720,1657386792259280913),(1739,963853889651286074),(1740,8523269561548874596490),(1745,1117005966950203439),(1748,963853891262038105),(1749,1035913683047768091),(1752,9150593952648576835612),(1754,1117015867252219962),(1758,5608467799828595679289),(1761,114363102224523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21ec3c588870795 0x164c2da854a804f 0x2a844c8838f067e 0x1c84399823b0f12) (w 0x14a41a583550ab6 0x4c0a287d310ba 0x14425886110be 0x2d40204029803e)) (q (w 0x1a6a020c13b0742 0xf5402083331836 0x2940ff829507ae 0xb5456e8447003e) (w 0x2ce40ff808a8083 0x10e2f980d1096a 0xbec20082610ab1 0x9c0bf833f0422))) (q (q (w 0x52c01a809304a6 0x664360814501ee 0x7c0a480290082 0x3fc144897c806b) (w 0x30bc02e83db0ab2 0x43c19f805f07ae 0x131401380c9044e 0x1c7c02d814b027e)) (q (w 0xec31d8cbf071e 0x7c0a28149006a 0x1a1438186f5088e 0xa600980290082) (w 0x14425806b02d5 0x192020c01f006b 0x8ec3098789080e 0x5ac2ac82b5044e)))) (q (q (q (w 0x1f4c17d8861005e 0x14425801f028a 0xd9a020c0130082 0x2a840bd404b8a5e) (w 0xf3c574842f03ca 0x7c020819f044a 0x9fc528401f8052 0x11a46e1813f07b6)) (q (w 0x7c1af84b90072 0x1f4a014c00510ca 0x215c0a2806b09e2 0x212c21586b70052) (w 0xf1c017803d000a 0xa60098005003e 0x11f201cc02f0079 0x4fc19f80c90542))) (q (q (w 0x8408287af189e 0x10a424987d30282 0xec42b89d310aa 0xd84432802f00aa) (w 0xf1c00f884b0072 0x862978029000a 0xbc01084050609 0x4c0148005003e)) (q (w 0x164c2cd83228043 0x101459583d7071e 0x11c460582a68053 0xdc02d81790622) (w 0x7c223863b197e 0xe7c1668a168083 0x941ea8727052a 0x3425783fb0e6a))))) (q (q (q (q (w 0x36223801f0082 0xfc0aa808d18a9 0x3dc34784ad025a 0x55201fcadd00da) (w 0x7a4168812b050e 0xa9c01f846d098e 0x1a3c4cc8093032a 0xfe223801f01ee)) (q (w 0x1904469804511d1 0xe3c38f800110e2 0x111c01d863b197e 0x2664141803e8083) (w 0x7c232804101ee 0x172c30e8a9c807f 0x1234074815b0e4e 0x2cac1eb80c50742))) (q (q (w 0x8400f803f080a 0x3401e403f95ba 0xf1c56e803f05aa 0x360098021003e) (w 0xf3c57485c906d1 0x14bc23d8c5d17d6 0x84006819f003e 0x4fc0a18b86801b)) (q (w 0x2a4233401f81e6 0x8607b868f063a 0x127c02481930661 0xe0c201836300f6) (w 0x5242ce865110ae 0x1d1c185864302d2 0x60c17b82f903f2 0x105c21585610316)))) (q (q (q (w 0x217c134822f079a 0x218468d886510ba 0x1442587f510b2 0x2eba01fc00d078e) (w 0x2d2c0ec819307b6 0x1904474822f029a 0x21c447588ef11ce 0x106006834b0e42)) (q (w 0x23d448683a71209 0x1a2c057842b0e8e 0x156c0f940498332 0x52c0138aa31392) (w 0x104026c1450292 0x16e006803f0102 0x8bc02ec55b02c5 0x10402d887f122a))) (q (q (w 0x16e01f8081001a 0x5d4443814707ed 0xf3415f821880c3 0x7741da8b7a80c7) (w 0x241c06a838b039a 0x15b417c825500c6 0xeb403081d905e2 0x125c28d85c107ba)) (q (w 0x134051803b0082 0x1d9434289a50092 0x664325868b0856 0x46c006834b0e42) (w 0x16c01f80f3027e 0x15b412a80628083 0x21fc48a8ccd1222 0x3cc09f811b0082)))))) (q (q (q (q (q (w 0x340cc868b00b6 0x9542b6403f807e 0x3dc347831d0236 0xfe01f80128083) (w 0xe3c2cb859b0f9d 0x7e4250404987aa 0x140a181410f12 0x103405c82c0809b)) (q (w 0x29f427884e9024a 0x1a144d2866705f6 0x1eba02dc42b0d6e 0x100427d8061828e) (w 0x212c02687d305f6 0x10ac35b800510ca 0x16c3f7404d801a 0x20a4470870b00c7))) (q (q (w 0x604480011202 0x21e4014893b0025 0x2244388029807e 0x1341aa873310fe) (w 0xe3c0c9801280cb 0x239c0ec80410c76 0x324074404191d2 0xdc54e8661021e)) (q (w 0x52419f80210076 0x101459583d70026 0x1a1437a803f0082 0x3402680650002) (w 0x8b42ad84d880cb 0x170414587a50f96 0x1a144d283db0812 0x41c49d8a9080cf)))) (q (q (q (w 0x21e434289a50026 0x17041ed83d5071e 0x21c443f843f0076 0x1341aa87330052) (w 0xf6401f4029807e 0x124488406b809a 0xd64033806b199a 0x19401f80a30076)) (q (w 0x13400683550e66 0x99c20b40678052 0x15b403782c505f2 0x1e5c2d2855903b2) (w 0x31442d788e911c6 0x46c1ed84050812 0xfc05180f3027e 0x13434289a500ca))) (q (q (w 0x30840338029001a 0xfc1ac80130506 0x122014c0650012 0x333448888ef080a) (w 0xd5439980670052 0x19401f800d06b2 0x47c1d788228053 0x14ac2ed85f70616)) (q (w 0x190c173871b0e86 0x1d1c3458a311aae 0xd2c17b82f90592 0x1e141e6842b0332) (w 0xbdc11e403f845e 0x6643c283cd0d16 0x1bb41a84049845e 0xc401d40658d02))))) (q (q (q (q (w 0x150c1e3802f00aa 0x2194014840b10b2 0x1442b8013000a 0x42c1ee80028063) (w 0x10ac01d868b0eca 0xf1c2698cc30332 0xc4297819b0a86 0x2c7202ac0290816)) (q (w 0x194285406781ee 0xaac1ed83c107e6 0x50c0a0879f0f8a 0x10a427484e50fd2) (w 0xf1c033803b06f6 0x1542058543001a 0x207447a80290062 0xb145ce406591b6))) (q (q (w 0x16a42e78b7f044e 0x203c3b38d1703da 0x1eec0ec80e301d2 0xec001886f101a) (w 0xf1c0028067162a 0x14bc0cd8bf30a86 0x66434586c100aa 0x1d941ee839d07b6)) (q (w 0xc400680650856 0x254202ac0290816 0x1c2c0a083990006 0x20a4470805b0fde) (w 0xf1c02a887f1202 0xc40148bf30a86 0x1e5c1138d368063 0xb2c25086070936)))) (q (q (q (w 0x1f840a083990f7a 0x12447588d30a2a 0x238c40888e903b2 0x14018887111de) (w 0xc60148543001a 0x23a447581d90091 0x15600288e31022 0x221a018c0310025)) (q (w 0x19643d83cd0292 0x12740ec8049008d 0xffc1eb40679b52 0x524033406b81ea) (w 0x194035833f1302 0x42c462842917ba 0xec37a868b1462 0x330c34281990696))) (q (q (w 0x150c006800509a6 0xa4297819b0062 0x26043dd404d809a 0x1a1421586f50e92) (w 0x2cd401d83d7067e 0x10140a48305091e 0x4c0148031009a 0x1fbc28a88e08053)) (q (w 0xa443f8ccd028a 0x189a014c031001a 0x16a45c0820d0402 0x2640034031854e) (w 0x8c2ec85db127e 0x15442f0848f03b6 0x7042098b3f0432 0x294419848702fe))))))) (q (q (q (q (q (q (w 0x1a2c34289a5078e 0xd2c51887210332 0x21e449d800d0052 0x21dc4388175056a) (w 0x143fc884b10f6 0x97442a4007801a 0x346c42f822f082e 0x136006800510c2)) (q (w 0xb9c2dd80210075 0x5fc20982190bc2 0xf343c282b51066 0x1a2c02680a50056) (w 0x196014800d0332 0xad421e81b1152d 0x6d433483ab00ae 0x243406a838b0722))) (q (q (w 0x23e448388dd1a16 0x1c8439980af00ca 0x6641a583550d16 0x1c026800d0be6) (w 0x30c2003c0130052 0x12202bc3cd056a 0x1fd442c88611a36 0x1c2a180051096)) (q (w 0x163c48c4067801a 0xc2c2ec816701b2 0x17843968741059e 0x18441a286a50abe) (w 0x124424c83bd0c26 0x10a4001848f092a 0x9f43618c290076 0x1e143dc841d056a)))) (q (q (q (w 0xf1c002822f079a 0x1d1c2a185f3001a 0x28c40cc868b0856 0xa035c0290696) (w 0xcec0a0803b0d26 0x21ec68585150fd6 0xf1c03588f91146 0x19c02f80130a86)) (q (w 0xe014800d000e 0x34001805510e1 0x32001c0070a86 0xc06e806700ae) (w 0xf401780128007 0xc0028029078e 0xac010800c800f 0xb5c54d40218052))) (q (q (w 0x1445cb84ab192a 0xe741ed83d10d5e 0x123c015800d0042 0x1c1e3803d15b6) (w 0xc2010c0030052 0x2a1c5a98c0b0586 0x14bc01085770c42 0xc1e3803d15b6)) (q (w 0x102010c029000e 0x21c401480070056 0x2c32003c00d0042 0x105a018c22718a2) (w 0xc42978a8702fe 0x21c447481d9000e 0xa400680030042 0x14026884a8007))))) (q (q (q (q (w 0x3dc127803a800f 0x20cc24384670382 0x5d449d82b500ae 0x1c015800d10f6) (w 0x14543f540218052 0x19446e8d0b028a 0x2940108003001a 0x1e0098029000e)) (q (w 0xbec2ac814b1501 0x34002884b0fa6 0x4ca010c003028a 0xf402184bf006e) (w 0xa401083c70056 0x25fa003c003000e 0x1ec40dc898b014e 0xf340a4805f056a))) (q (q (w 0x1a1437a886910f6 0x1c19b803b001a 0x122010c0290006 0x12dc4be82fb089e) (w 0x150c00281450296 0x840cc868b015e 0x341a58a31118a 0xa40018007066e)) (q (w 0x52c12640218026 0x14297803916a6 0x2c341e38c11001a 0xa40038003080a) (w 0x1e22001c0130042 0x13c20184a900c2 0x1443088650856 0x3dc19740078006)))) (q (q (q (w 0x111c040400d8346 0x34001852f0976 0x107c0634007800e 0x1d7436a8c230c0e) (w 0xedc1b1832b0726 0x1c441d483a306da 0x218442c87f50be6 0x1114231885f005e)) (q (w 0x28c4425842b0d6e 0x141aa87330696 0xdc41a9400d8006 0x17c03483190046) (w 0x13c1df800d0a86 0x217c4288859000e 0x118c00280031926 0x217426e8854801b))) (q (q (w 0xd2409480788043 0x8ec03484cf0ca6 0xecc142805f077a 0x1b7c38180210a86) (w 0x13c34283bf0e8e 0x217c006803b0856 0x21844288c930a5e 0x1442587f510b2)) (q (w 0x3600385f30006 0x3dc07c800318dd 0x1222011c00d0043 0x11fc23d84110c16) (w 0x3407b8023033e 0x20ca011c52f000e 0xb5c07189dd0016 0x123c5898d450053)))))) (q (q (q (q (q (w 0x5a2015c003073a 0x6441a286070cd2 0x1edc1e28393039a 0x34340f68147027a) (w 0x1b141f883eb014a 0x22cc45b85290056 0xb5443588b9100a 0x1adc297800d0976)) (q (w 0xec1a587210856 0xae00380030046 0x31f418a84dd0f75 0x14bc25d80a50052) (w 0x123c1f280030076 0xac1f286330516 0x8c01d842b0e1a 0x284a003c00d000e))) (q (q (w 0x3e407b8b5b033e 0x1a4c28c40238006 0x5fc5ad80c901c6 0x241c4af890d0792) (w 0x8c01d80031176 0xa6006800701ba 0xa4015c52f0975 0x3400380dd0046)) (q (w 0x27c01140078006 0x234a006c00510ae 0x2d6c06480298186 0x239c1a383c902fe) (w 0x1a1437a80031162 0xac474800510ae 0x215c006803b013e 0x1e0018005000e)))) (q (q (q (w 0x8bc1e68ad3023d 0x324c2db8865005e 0x144308003000e 0xde40608222801b) (w 0x69c245848f123a 0x10741a587210f0a 0x2bc117842b0e8e 0xac40bf81990d16)) (q (w 0xae07b83cd056a 0x16dc21883e50e01 0xac6cc812d199a 0x86450a826f02e6) (w 0x1a2c158817f0d1e 0x1e140cc82b512d2 0x276407b8003079a 0xae003800d08c6))) (q (q (w 0x103c0b2812d0e01 0x7c405285431b32 0x5fc054821904de 0xad415882af0d1e) (w 0x8bc1e68785015e 0x1c21581990d16 0x118c4ec80f70006 0xae01585f3001a)) (q (w 0xc6001873b10d5 0x1c18b82f31249 0xde015803b0006 0x36d424c82f90d45) (w 0x16dc08f81b704fa 0xf941e687850c66 0xac01d8005006e 0xfa01bc007045e))))) (q (q (q (q (w 0x2014459804903b2 0xc002886b117e 0x16dc41482848073 0x150c01c83e5045e) (w 0x4ba01bc007006e 0x3240718143191a 0x121c41982af0382 0x1c0405281cb04de)) (q (w 0xad4001868510d6 0xec0038785079a 0x159435282ce8073 0x47c1458285077a) (w 0x9f43dc83e50c66 0x1d1c20e83cd0f0a 0x2e7201ec22f0856 0xe417c85430062))) (q (q (w 0x1074057803d10d6 0x26943a3868b04fa 0x10ac0cc83cd0f0a 0x8bc01b85f30d0a) (w 0x1c002802b0076 0x12da006c00d0006 0x1fac0a1814104f6 0x21ec45d88dd00b6)) (q (w 0x1c006882111f2 0x50c4a9400d8006 0xbec3f080031162 0x3443888eb0f0a) (w 0x2c2003c013000e 0x80c425400d8006 0x1e02015c007000a 0x9c30384f10476)))) (q (q (q (w 0x2b40a282b50292 0x3dc55a814b1426 0x1b04015800701f2 0x1e2a013c0030332) (w 0x21fc43588770a1a 0xd3405940378006 0x9cc0fe83f50736 0x156418780451696)) (q (w 0x112429480c11056 0x1e4445c88af0476 0x28a41aa8003000a 0x24840cc86c114ee) (w 0xe610589570ac2 0x158401c841b0d71 0xe610589571452 0xe43d2823b00b9))) (q (q (w 0x5043e140398296 0x181c2ac82cb141a 0xe4485879d0476 0x82c514814b006e) (w 0x28c4013803b118a 0x2d6a013c0070696 0x1274023403781ba 0x2374011803b0702)) (q (w 0x37445d8907122a 0xc003802b004e 0x8ec5068558804f 0x156411d892a8073) (w 0xf60a287d305f6 0x1a01fc0051096 0x29fc37e40418296 0x181a021c02301ee)))))))) (q (q (q (q (q (q (q (w 0x8ec6b8848f15a6 0x21ac437878b0702 0x11621587470006 0xc3c887010a41) (w 0x1e0417d8334808f 0x32bc30740498f2a 0x35c4303855f056a 0x1d1c35b80490476)) (q (w 0x13602280470856 0x30c3ef86890f29 0x514023804d0192 0x104021803b008a) (w 0x9c34286f5007e 0xe4024403f800e 0x217407b81450296 0x6643608877000a))) (q (q (w 0x24141a080688073 0x1e7411d83e906ee 0x17cc01c803b0296 0xc45b881910ee) (w 0x9c003803f11b2 0x184c15a81ac8073 0xdc0648699091e 0xf242a5817f0abe)) (q (w 0x255c4af890d01aa 0x241c011820b0076 0x9c01c886101ba 0x4c0018007000a) (w 0xde0018584804f 0x9ac509803316b5 0xce00180f701e2 0x5143c08077008d)))) (q (q (q (w 0x12dc003803705f6 0x2c401380398082 0x9e01380030082 0x92a015c02b0096) (w 0x9e013819f005a 0x14425803d10c1 0x9c015402d800e 0x52c0064027805a)) (q (w 0x3401c8026801b 0x29ea003c007004e 0xb1a006c0110156 0xa440704011932e) (w 0x9e0038577000a 0x48404e85a905bd 0x15dc6058b030276 0x1ebc25483028057))) (q (q (w 0x1442b886503f2 0x14c174402d800e 0x1c1438299000e 0x1c0a38299005a) (w 0x46c20f8440805b 0xec13f813f0912 0xf9c38185c114a2 0x219401787890d0a)) (q (w 0xc002885710a2 0xf607c84388073 0x22e43cf83e70b81 0xc01e403f9222) (w 0x242c22d8058807b 0x12542c58829117e 0xec462803f092e 0x82c36e8135007a))))) (q (q (q (q (w 0xd2c51886850e06 0xbec216403d8006 0x21c43f081130142 0xe40718141007a) (w 0x664325842b0d6e 0x6740f48224807b 0x420a40098012 0x166c13840018006)) (q (w 0x73c2c98227043e 0xb2c06f83950c0e 0x19043de88d311d2 0x445888ef11ce) (w 0x1c232803d0012 0x82c53b802d0072 0x37c42a40018006 0x82c53b885f1a36))) (q (q (w 0xc002885110ba 0x1fa420087c4805b 0x6bc3f4403d90f2 0x6bc3ed403f8f3e) (w 0x258417640418f22 0x1dc3c082fb09e2 0x1adc01f81d90082 0xc0cc864b0856)) (q (w 0x1160018da28087 0xec044843b1221 0xc34287030066 0x23a200fc02d003e) (w 0x22c44698641176a 0xc1058a7710e2 0x1edc0df8790808f 0x1361b786ac8097)))) (q (q (q (w 0x4d402681410095 0x7c02284970b82 0xb4019803b008e 0xb92000c0030002) (w 0x494109401f822e 0x1f4c25482fb09d2 0x215c43288550f5e 0x50c149819f1096)) (q (w 0xb60038005028e 0x109c24481eb003d 0x157425d80f708fe 0xe40cf852f164a) (w 0x1c0008003005a 0x16c08187d2803f 0x216442b885110aa 0xc002884b0fea))) (q (q (w 0x51c110402d803e 0x230c380845e8073 0x16a018c0030062 0x11d46d887a90f7e) (w 0x16c3d340478952 0xf6c28587a90f76 0x51c023839d086a 0xe42158765000e)) (q (w 0x18c470404d8286 0x134027c9011052 0x23a201cc1430072 0x234c3f0851503b2) (w 0x7c0a1803910e2 0xf9c285877e8073 0xec57b85c107b6 0x504022868f0096)))))) (q (q (q (q (q (w 0xc0e5815f025a 0xb45f9801f000e 0x621580390002 0x11c07180770091) (w 0xdc020842b0d6e 0xdc0278003026a 0xe4016801f0002 0xc00f80391a62)) (q (w 0x200fc14b0003 0x8cc0fd402d828a 0x21dc49d8607044e 0x255c003878b110e) (w 0x2ad201cc20b14ee 0x118c07b8023001a 0x8c4039400d8006 0x12741c040458006))) (q (q (w 0x13c450687a70fbe 0x11421586b7038e 0x7cc4f487ba808f 0x3401d80470596) (w 0xf423280090072 0x7c0a480450d6e 0x1c21586850e06 0x260008035005a)) (q (w 0x3dc23f81eb05c9 0x52414884770af6 0x401a80070012 0x156c0e784cc8003) (w 0x21fc01687ef0a2a 0x1e944708003117e 0x1e02000c01f0002 0x2603b87950a2a)))) (q (q (q (w 0x10400481d9007d 0x7c001802d006e 0x337c19e40018002 0x1c4442f81cf0752) (w 0x5043d784a701de 0xf9c1ce83bf088a 0x216409881430f12 0x29dc002800310a2)) (q (w 0xfbc01d400d8416 0x50c3c483e70516 0x1c3400681410f5e 0x215c428802f0856) (w 0x360138003000a 0x8c4fe812b14f5 0x514006846301ee 0x32ec4f2401f8002))) (q (q (w 0x514006844708d6 0x30c3e1400d8002 0x5da016c7b70f76 0xa201ac6850dea) (w 0xd409e83150932 0x344fe80c9005a 0x7c01d86850dea 0x51401380030282)) (q (w 0x40c428400d8002 0x7e00680050006 0x72c07b89fd0ca9 0x1b3424c85188053) (w 0xcf2016c8070f56 0x11e41f983ad0846 0x1e441e2839d139e 0x1a1437a88b3027a))))) (q (q (q (q (w 0x147201bc03b0006 0x50c01b807702de 0x92201cc03b0262 0x22c447385190286) (w 0x72c23380c90072 0xe6014803b0006 0xe40a1852f0899 0x1c0a281410052)) (q (w 0x34001801f0002 0x139c1bf81d08053 0xe4c11683f3019a 0x22bc1e2839d0772) (w 0x4f43db8791006e 0x1a2c35b886b100a 0x231401d842b0332 0xde001834b1462))) (q (q (w 0x1e740b783810f29 0xdc458403980ee 0x46c019803b0072 0x5b40bf813f0282) (w 0x745f980f30286 0x514006801f0052 0x2152006c0030262 0x89c26281cf0a2a)) (q (w 0x212c3e982fb0ab2 0x16c457401d800a 0x4d4247800a803f 0x277415881470006) (w 0x3400e82d701c6 0x12f409f400b8002 0x2c43887e105f6 0x38c0a489dd04aa)))) (q (q (q (w 0x2e000800d003a 0xa1c14c81110b9d 0x1264145813507b6 0x144400380030136) (w 0x8401d842b0e1a 0xa6005800d003a 0x2ba40bf86410aa1 0x82c2ac8957044e)) (q (w 0x239c01d82fb068e 0x8443888b10fc2 0xa4006801d0006 0x5c07d80248043) (w 0x8c25a82cd143e 0x3400e82d5000e 0x327445c40178002 0x2ba4008817f0abe))) (q (q (w 0x1cc2ac82b5044e 0xc43588b70e02 0x82c4ab8007001a 0xc32008c0210002) (w 0x21e41c083470202 0x21bc43b84530f62 0x1a1437a80030f16 0x960da87e88047)) (q (w 0x29dc21586b709e2 0x175449440298416 0x95424785510b76 0xac415789f102fe) (w 0x16c41a38029056a 0x57434286f50be6 0x2412014c20b12ae 0x23646d58a090986))))))) (q (q (q (q (q (w 0x1c0a580230052 0xec005800d003a 0x231400886850e06 0x5c000834b1462) (w 0xaa40e1400b8042 0x2b2c2478d4513e2 0x1bd4008800b0192 0x1c006801d0d0a)) (q (w 0x8400b803b0002 0x2152005c001004e 0x1f4c42c87f500b6 0x46002884b001a) (w 0x1e24008814b10ad 0x1f4c17d8559045a 0x2c00680051096 0x201400f87da8023))) (q (q (w 0x5e001886b1162 0x1844241828d090d 0x1f9a00ec0070242 0x1adc27887e3004a) (w 0x7e1058a770856 0x863f383470421 0xac424780c90069 0x44a012c003003a)) (q (w 0xb5c00f80e71b2e 0x17cc00385b1056a 0x5c0ae842b0d6e 0x255c1a58a31118a) (w 0xf4a013c03b0416 0xbec157825504be 0x39c01a80210192 0x74012848f02fe)))) (q (q (q (w 0x9c00181990c96 0xcc462803b002e 0x2c006834b1462 0x21aa00bc0110002) (w 0x8a010c0030062 0xd4064814b0086 0xec00b848f0992 0xc01080110066)) (q (w 0x96000800d0016 0xad416b801f0045 0x574012801d0296 0x17cc00385b10042) (w 0xec1058957002e 0x3400580110066 0xf8451e400b8002 0x212c01787d305f6))) (q (q (w 0x552008c007000a 0x1c00180eb048e 0x4006800b0022 0x1c00182d2802f) (w 0x740158016803b 0x340058011000e 0xb2000c0130002 0xec00180c901c6)) (q (w 0x3c00a80190caa 0x2e0008005109e 0x6c1f38069113d 0xd1c445811d050e) (w 0xec00188831136 0x1c00a80190caa 0x4427888f001e 0x223c0058467000a))))) (q (q (q (q (w 0x44278019001e 0x51c004400b800a 0x36f444f81d90282 0x22ac2af84970936) (w 0x2c3108277012a 0x1c44786550076 0xc7c196800f064a 0x144278019002a)) (q (w 0xc000888310d2 0xd6c222844a8013 0x1d456a84210762 0xf7c1f1807f00e2) (w 0x6c445889f09ba 0x22543ff8007050e 0xd1c2888869023a 0x1442786550076))) (q (q (w 0x82c36e842b0d6e 0x6400486850dea 0x220c44d8015001e 0x119a005c0030002) (w 0x195401d80c30192 0x1a1437a8005109e 0x226c00a800f0032 0x222c00580031106)) (q (w 0x2a52005c0130002 0x105c2cd8683044e 0x222c44f81d90486 0x15740bf820b14ee) (w 0x220c004800b04ee 0x5400c884f10d2 0x4192800f063e 0x28003000e)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3991,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),Z2043,(R Z3094 u59 59)⟩,⟨⟨Z369,Z4079,Z369,Z369⟩,(R u18 Z1303 18),Z2200,Z3528⟩,⟨⟨Z575,Z4149,Z575,Z575⟩,(R Z1525 u62 62),(R u126 Z2375 126),Z3738⟩,⟨Z922,(R u98 Z1828 98),Z2690,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2065,(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨(R u65 Z441 65),Z4095,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u31 31) u59 59),Z2236,Z3579⟩,⟨Z626,(R u98 (R u65 Z1692 65) 98),(R u80 Z2476 80),Z3787⟩,⟨Z962,(R (R Z1903 u109 109) u117 117),Z2769,Z3914⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4028,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1212,(R u34 Z2122 34),Z3327⟩,⟨⟨Z504,(R Z4114 u109 109),Z504,Z504⟩,Z1404,Z2262,Z3619⟩,⟨(R u80 (R u79 Z804 79) 80),Z1751,(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R Z2884 u55 55),Z3933⟩⟩,⟨⟨⟨Z262,Z4046,Z262,Z262⟩,Z1247,Z2166,Z3434⟩,⟨⟨Z542,(R Z4131 u109 109),Z542,Z542⟩,(R Z1443 u96 96),(R Z2302 u61 61),Z3688⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,Z2652,Z3849⟩,⟨Z1046,Z2016,Z2965,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3995,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1114 82),Z2047,Z3113⟩,⟨⟨Z406,(R Z4083 u109 109),Z406,Z406⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3542⟩,⟨⟨(R Z586 u16 16),(R Z4155 u121 121),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u32 Z1617 32),(R u63 Z2390 63),Z3746⟩,⟨Z935,(R u98 Z1839 98),Z2697,Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1184 32),Z2076,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z449 65),Z4099,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1375,Z2242,Z3591⟩,⟨Z638,(R u34 Z1719 34),Z2499,Z3794⟩,⟨Z967,(R u34 Z1910 34),(R u126 Z2794 126),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4032,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1224,(R u34 Z2132 34),Z3337⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,(R u32 Z1412 32),Z2268,Z3635⟩,⟨(R u80 (R u79 Z810 79) 80),Z1764,Z2610,Z3829⟩,⟨(R u82 Z1011 82),Z1959,Z2904,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z293,(R Z4052 u93 93),Z293,Z293⟩,Z1256,Z2174,Z3458⟩,⟨⟨Z547,(R Z4136 u117 117),Z547,Z547⟩,Z1455,Z2333,Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),Z1796,Z2656,Z3861⟩,⟨(R (R Z1074 u93 93) u117 117),Z2021,(R Z2990 u62 62),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3999,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,Z2054,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4087,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1328 82),Z2224,Z3555⟩,⟨⟨(R u80 Z592 80),(R Z4160 u117 117),(R u80 Z592 80),(R u80 Z592 80)⟩,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2435,Z3761⟩,⟨Z940,Z1854,Z2719,Z3906⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,Z2086,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z460,Z4105,Z460,Z460⟩,(R (R Z1392 u95 95) u123 123),Z2253,Z3596⟩,⟨Z671,(R u98 Z1732 98),Z2541,Z3801⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),Z2859,(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4038,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1233 u96 96),(R u98 Z2148 98),Z3388⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,Z1423,Z2275,Z3642⟩,⟨(R u80 Z818 80),Z1769,(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨Z1025,(R (R Z2005 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),Z3943⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4056 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1287 u93 93) u121 121),Z2183,Z3493⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3719⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2670,Z3880⟩,⟨(R u18 Z1081 18),Z2028,(R Z3015 u121 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1151 u31 31) u55 55),Z2059,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R u1 Z426 1),Z4091,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,Z2230,Z3574⟩,⟨Z615,(R u34 (R u1 Z1666 1) 34),(R Z2458 u16 16),Z3765⟩,⟨Z951,Z1868,(R (R Z2726 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨Z159,(R Z4024 u109 109),Z159,Z159⟩,(R u32 Z1200 32),(R (R Z2115 u109 109) u121 121),Z3317⟩,⟨⟨(R Z483 u2 2),(R Z4109 u117 117),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1399 32),Z2257,Z3615⟩,⟨(R Z697 u16 16),(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨(R u18 Z986 18),(R u98 Z1936 98),Z2878,Z3929⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4042,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,(R u98 Z2157 98),Z3417⟩,⟨⟨(R Z533 u15 15),(R Z4127 u109 109),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1436,Z2294,Z3682⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,(R Z2644 u123 123),Z3842⟩,⟨Z1038,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3948⟩⟩,⟨⟨⟨(R (R u7 Z321 7) u15 15),(R (R Z4060 u93 93) u117 117),(R (R u7 Z321 7) u15 15),(R (R u7 Z321 7) u15 15)⟩,(R u18 Z1296 18),(R Z2193 u59 59),Z3500⟩,⟨⟨Z558,Z4145,Z558,Z558⟩,(R u32 Z1502 32),Z2368,Z3726⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2679,Z3884⟩,⟨(R u18 Z1088 18),Z2039,Z3087,(R Z3985 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3992,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1107 82),Z2044,(R Z3096 u59 59)⟩,⟨⟨(R Z379 u16 16),Z4080,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u18 Z1306 18),Z2205,Z3536⟩,⟨⟨Z580,Z4150,Z580,Z580⟩,(R u126 Z1545 126),(R Z2377 u109 109),Z3739⟩,⟨Z924,(R u98 Z1829 98),Z2691,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2067,(R u126 Z3220 126)⟩,⟨⟨(R u65 Z443 65),Z4096,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u31 31) u59 59),Z2239,Z3582⟩,⟨Z627,(R u98 (R u65 Z1694 65) 98),(R u80 Z2479 80),Z3789⟩,⟨Z963,(R (R Z1904 u109 109) u117 117),(R Z2778 u62 62),(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z194,(R Z4029 u117 117),Z194,Z194⟩,Z1214,(R u34 Z2125 34),Z3328⟩,⟨⟨(R Z506 u66 66),Z4115,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u32 Z1406 32),Z2265,Z3620⟩,⟨(R u80 (R u79 Z805 79) 80),Z1752,Z2594,Z3817⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),Z2897,Z3934⟩⟩,⟨⟨⟨Z281,(R Z4047 u121 121),Z281,Z281⟩,Z1248,Z2170,Z3451⟩,⟨⟨(R u79 Z544 79),Z4133,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1445 u96 96),Z2329,Z3697⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,Z2653,Z3854⟩,⟨Z1048,Z2018,Z2968,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1115 82),Z2051,Z3117⟩,⟨⟨(R u1 Z414 1),(R Z4084 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨⟨(R Z588 u16 16),Z4156,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u63 Z2394 63),Z3756⟩,⟨Z936,(R u98 Z1841 98),Z2699,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1187 32),Z2077,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z450 65),Z4100,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1388 u95 95),Z2247,Z3593⟩,⟨(R u79 Z645 79),(R u34 (R Z1729 u2 2) 34),Z2511,Z3795⟩,⟨Z970,(R u34 Z1911 34),Z2795,Z3921⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4034 u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1227,(R u34 Z2134 34),Z3339⟩,⟨⟨Z515,(R Z4119 u117 117),Z515,Z515⟩,(R u32 Z1413 32),Z2269,Z3637⟩,⟨(R u80 (R u79 Z812 79) 80),Z1765,(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u82 Z1012 82),(R u7 Z1965 7),(R (R Z2906 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4053 u93 93),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1259,Z2175,Z3488⟩,⟨⟨Z548,Z4137,Z548,Z548⟩,Z1464,Z2336,Z3708⟩,⟨(R u82 Z901 82),Z1798,Z2664,Z3866⟩,⟨(R (R Z1075 u93 93) u117 117),Z2025,(R Z2991 u62 62),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4000,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,Z2055,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4088,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1329 82),Z2227,Z3561⟩,⟨⟨Z594,(R Z4162 u121 121),Z594,Z594⟩,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2446,Z3762⟩,⟨Z941,Z1860,(R (R Z2721 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1196 32),Z2094,(R u63 Z3272 63)⟩,⟨⟨Z469,Z4106,Z469,Z469⟩,(R (R Z1393 u95 95) u123 123),Z2254,Z3602⟩,⟨(R Z692 u16 16),(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z2871,Z3926⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4039,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1234 u96 96),(R u98 Z2151 98),Z3390⟩,⟨⟨Z522,(R Z4124 u109 109),Z522,Z522⟩,Z1424,Z2281,Z3644⟩,⟨(R u80 Z821 80),Z1770,Z2630,Z3835⟩,⟨Z1027,(R (R Z2006 u71 71) u111 111),(R Z2911 u128 128),Z3944⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4057 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1288,Z2185,Z3495⟩,⟨⟨(R u79 Z555 79),Z4142,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1473 u31 31) u61 61),(R Z2354 u62 62),Z3721⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2671,Z3881⟩,⟨(R u18 Z1082 18),Z2029,Z3071,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4006,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1156,Z2060,(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1349,Z2232,Z3575⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R Z2459 u16 16),Z3774⟩,⟨Z952,Z1872,Z2753,Z3911⟩⟩,⟨⟨⟨Z173,Z4025,Z173,Z173⟩,(R u32 Z1202 32),(R (R Z2116 u109 109) u121 121),Z3318⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,(R u32 Z1400 32),Z2258,Z3616⟩,⟨Z722,(R u98 Z1742 98),(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R Z2880 u55 55),(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4043,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1241,(R u98 Z2158 98),Z3422⟩,⟨⟨(R Z534 u15 15),(R (R Z4128 u109 109) u117 117),(R Z534 u15 15),(R Z534 u15 15)⟩,Z1440,(R Z2297 u61 61),Z3683⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R (R Z2645 u119 119) u123 123),Z3845⟩,⟨Z1039,Z2011,(R (R Z2934 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),(R Z4061 u93 93),(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3517⟩,⟨⟨Z562,Z4146,Z562,Z562⟩,(R u32 Z1503 32),(R u126 Z2369 126),Z3733⟩,⟨(R u82 Z914 82),(R u34 Z1815 34),Z2680,Z3885⟩,⟨(R u18 Z1089 18),Z2040,Z3091,(R Z3986 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3993,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1109 82),Z2045,Z3111⟩,⟨⟨(R u80 Z399 80),Z4081,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1311,Z2211,Z3539⟩,⟨⟨Z581,(R Z4153 u117 117),Z581,Z581⟩,(R u126 Z1546 126),(R u63 Z2385 63),Z3741⟩,⟨Z926,(R u98 Z1836 98),Z2693,Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4011 u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2070,(R u126 Z3222 126)⟩,⟨⟨(R u65 Z446 65),(R Z4097 u121 121),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1367 u31 31) u59 59),Z2240,Z3587⟩,⟨Z628,(R u98 (R u65 Z1695 65) 98),(R (R Z2482 u111 111) u128 128),Z3791⟩,⟨Z964,Z1905,(R Z2779 u62 62),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4030,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1215,(R u34 Z2128 34),Z3333⟩,⟨⟨(R Z509 u66 66),Z4116,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1407 32),Z2266,Z3632⟩,⟨(R u80 (R u79 Z807 79) 80),Z1754,Z2598,Z3823⟩,⟨(R u82 Z1009 82),Z1955,Z2898,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,Z1251,Z2171,Z3452⟩,⟨⟨(R u79 Z545 79),Z4134,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1446 u96 96),Z2330,Z3703⟩,⟨(R u82 (R u65 Z866 65) 82),Z1794,Z2654,Z3858⟩,⟨Z1052,Z2019,Z2969,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3997 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),Z2052,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4085,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨⟨(R Z590 u16 16),(R Z4158 u117 117),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u32 (R Z1628 u31 31) 32),(R u63 Z2396 63),Z3758⟩,⟨Z937,Z1850,Z2706,Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1190 32),Z2080,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),Z4103,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1389 u95 95) u123 123),Z2250,Z3594⟩,⟨(R u79 Z646 79),(R u98 Z1730 98),Z2512,Z3799⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R u126 Z2799 126),Z3922⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1229 u96 96),Z2140,Z3341⟩,⟨⟨Z516,Z4120,Z516,Z516⟩,Z1414,Z2271,Z3639⟩,⟨(R u80 Z814 80),Z1766,(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨Z1021,(R Z1979 u55 55),(R (R Z2907 u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4054 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1264,Z2177,Z3489⟩,⟨⟨(R u79 Z550 79),(R Z4138 u121 121),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1469 u31 31) u61 61),Z2338,Z3716⟩,⟨(R u82 Z902 82),Z1799,Z2665,Z3868⟩,⟨Z1076,Z2026,(R u126 Z3003 126),(R Z3958 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4002,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1130,Z2056,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4089,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,Z2228,Z3564⟩,⟨⟨(R u80 Z597 80),Z4163,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1659,Z2449,Z3763⟩,⟨Z948,Z1866,(R (R Z2722 u55 55) u61 61),(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z146,Z4022,Z146,Z146⟩,(R u32 Z1197 32),(R (R Z2111 u109 109) u121 121),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z471,Z4107,Z471,Z471⟩,Z1394,Z2255,Z3613⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3805⟩,⟨(R u18 Z983 18),(R u34 Z1923 34),Z2872,Z3927⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4040 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,(R u98 Z2152 98),Z3395⟩,⟨⟨Z528,(R Z4125 u109 109),Z528,Z528⟩,Z1429,Z2283,Z3651⟩,⟨(R (R u80 Z829 80) u96 96),Z1777,(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨Z1032,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2920,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4058 u93 93),(R u7 Z307 7),(R u7 Z307 7)⟩,(R u18 Z1290 18),Z2188,Z3496⟩,⟨⟨(R u79 Z556 79),(R Z4143 u117 117),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1500,(R Z2355 u62 62),Z3722⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),Z2673,Z3882⟩,⟨(R u18 Z1083 18),Z2030,Z3085,Z3983⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4007 u117 117),Z88,Z88⟩,(R (R Z1177 u95 95) u119 119),Z2063,(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨(R u65 Z437 65),(R Z4093 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1355,Z2233,Z3577⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),(R Z2460 u16 16),Z3784⟩,⟨Z960,Z1875,Z2756,Z3912⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4026,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1205,Z2117,Z3319⟩,⟨⟨Z498,(R Z4111 u121 121),Z498,Z498⟩,(R u32 Z1401 32),Z2259,Z3617⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2583 82) 98),Z3810⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),(R Z2881 u55 55),Z3931⟩⟩,⟨⟨⟨Z249,Z4044,Z249,Z249⟩,Z1242,(R u98 Z2160 98),Z3428⟩,⟨⟨(R u79 Z539 79),(R Z4129 u109 109),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1441 u96 96),(R Z2299 u61 61),Z3684⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R (R Z2646 u119 119) u123 123),Z3847⟩,⟨Z1043,Z2013,(R (R Z2935 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨(R u7 Z357 7),(R (R Z4062 u93 93) u121 121),(R u7 Z357 7),(R u7 Z357 7)⟩,(R u18 Z1299 18),(R Z2196 u59 59),Z3521⟩,⟨⟨Z565,(R Z4147 u121 121),Z565,Z565⟩,(R u32 Z1512 32),(R u126 Z2371 126),Z3735⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2681,Z3886⟩,⟨(R u18 Z1094 18),Z2041,(R Z3092 u59 59),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3994,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),Z2046,Z3112⟩,⟨⟨(R Z402 u71 71),Z4082,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨⟨Z585,Z4154,Z585,Z585⟩,(R (R Z1547 u93 93) u96 96),(R u63 Z2388 63),Z3745⟩,⟨Z934,(R u98 Z1837 98),Z2696,Z3900⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2074,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4098 u121 121),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2241,Z3589⟩,⟨Z637,(R u34 Z1714 34),Z2488,Z3792⟩,⟨Z966,(R u34 Z1906 34),(R u126 Z2793 126),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4031 u121 121),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1218,(R u34 Z2131 34),Z3335⟩,⟨⟨(R Z510 u66 66),Z4117,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1411 32),Z2267,Z3633⟩,⟨(R u80 (R u79 Z808 79) 80),Z1763,Z2604,Z3826⟩,⟨(R u82 Z1010 82),Z1958,Z2901,Z3936⟩⟩,⟨⟨⟨Z289,(R Z4051 u93 93),Z289,Z289⟩,Z1254,Z2172,Z3456⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,Z1452,Z2331,Z3704⟩,⟨(R u18 Z890 18),Z1795,Z2655,Z3860⟩,⟨(R (R Z1071 u93 93) u117 117),Z2020,Z2981,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3998 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1121 82),Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4086,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2223,Z3553⟩,⟨⟨(R Z591 u16 16),(R (R Z4159 u117 117) u121 121),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u63 Z2399 63),Z3760⟩,⟨Z938,Z1852,Z2707,Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1191 32),Z2083,(R u63 Z3270 63)⟩,⟨⟨Z459,(R Z4104 u109 109),Z459,Z459⟩,(R (R Z1390 u95 95) u123 123),Z2252,Z3595⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z1731 98),(R (R Z2539 u117 117) u121 121),Z3800⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R Z2802 u117 117),Z3923⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4037,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1232 u96 96),(R u98 Z2145 98),Z3384⟩,⟨⟨Z520,(R Z4121 u121 121),Z520,Z520⟩,Z1418,Z2273,Z3641⟩,⟨(R u80 Z816 80),Z1768,(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨Z1023,Z1985,(R (R Z2909 u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R Z4055 u93 93) u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1286 u93 93) u121 121),Z2179,Z3491⟩,⟨⟨(R u79 Z551 79),Z4139,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1470 u31 31) u61 61),Z2342,Z3718⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),Z2666,Z3875⟩,⟨(R u18 Z1077 18),Z2027,(R u126 Z3004 126),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1135 7),Z2057,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R u1 Z424 1),Z4090,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,Z2229,Z3572⟩,⟨⟨(R u80 Z610 80),(R Z4165 u121 121),(R u80 Z610 80),(R u80 Z610 80)⟩,(R u34 (R u1 Z1663 1) 34),Z2456,Z3764⟩,⟨Z950,Z1867,(R (R Z2724 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,(R u32 Z1199 32),(R Z2112 u109 109),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z472,Z4108,Z472,Z472⟩,(R u32 Z1395 32),Z2256,Z3614⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2875,Z3928⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4041,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,(R u98 Z2154 98),Z3397⟩,⟨⟨Z532,(R Z4126 u109 109),Z532,Z532⟩,Z1430,Z2285,Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨Z1037,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2921,Z3947⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4059 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1293 18),(R Z2191 u59 59),Z3498⟩,⟨⟨(R u79 Z557 79),(R Z4144 u117 117),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 Z1501 32),(R u126 Z2367 126),Z3724⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2678,Z3883⟩,⟨(R u18 Z1087 18),Z2031,Z3086,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4008 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1178 u71 71) u119 119),Z2064,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨(R u65 Z440 65),(R Z4094 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),Z2235,Z3578⟩,⟨Z625,(R u98 (R u65 Z1689 65) 98),(R u80 Z2474 80),Z3786⟩,⟨Z961,Z1882,Z2757,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4027,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1211,(R u34 Z2119 34),Z3325⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,Z1403,Z2261,Z3618⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1746,(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),(R Z2883 u55 55),Z3932⟩⟩,⟨⟨⟨Z261,(R Z4045 u117 117),Z261,Z261⟩,Z1245,(R u98 Z2163 98),Z3432⟩,⟨⟨Z541,(R (R Z4130 u109 109) u121 121),Z541,Z541⟩,(R Z1442 u96 96),(R Z2300 u61 61),Z3686⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,Z2647,Z3848⟩,⟨Z1044,Z2015,(R (R Z2938 u59 59) u61 61),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u7 Z363 7),(R Z4063 u93 93),(R u7 Z363 7),(R u7 Z363 7)⟩,(R u18 Z1302 18),Z2198,Z3524⟩,⟨⟨Z568,(R Z4148 u121 121),Z568,Z568⟩,(R u32 Z1514 32),(R u126 Z2374 126),Z3737⟩,⟨Z917,(R u98 Z1827 98),Z2682,Z3895⟩,⟨Z1100,Z2042,(R Z3093 u59 59),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
