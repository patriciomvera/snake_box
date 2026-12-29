import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2561602 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816619602099) (lf 6376087631) (lf 141838208024582)) (node (lf 14161207443) (lf 103366643761306) (lf 2007157) (lf 14161207443)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 3260741) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 133605092909203) (lf 128652524994576) (lf 102816082665643))) (node (node (lf 92919001391241) (lf 4094074901) (lf 127558852821190) (lf 92919001391241)) (node (lf 5838659591) (lf 103915929829532) (lf 3195139) (lf 5838659591)) (node (lf 88521223381137) (lf 6241787981) (lf 3293533) (lf 88521223381137)) (node (lf 7315365933) (lf 16443449557) (lf 117659958689846) (lf 7315365933))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 1630361895557480490) (lf 112710479126669)) (node (lf 84122774184073) (lf 47834057990151) (lf 3408159) (lf 84122774184073)) (node (lf 96218610196615) (lf 114363102478534) (lf 3285391) (lf 96218610196615)) (node (lf 3154468903) (lf 1777753) (lf 128657491050586) (lf 3154468903))) (node (node (lf 936845489248239752) (lf 101717107974297) (lf 1941681) (lf 936845489248239752)) (node (lf 6107389979) (lf 7047159881) (lf 3359031) (lf 6107389979)) (node (lf 7046897705) (lf 63228026200147) (lf 3539325) (lf 7046897705)) (node (lf 11879702701) (lf 120960977617098) (lf 11879702701) (lf 11879702701)))) (node (node (node (lf 9799024774) (lf 133603213615283) (lf 1859683) (lf 9799024774)) (node (lf 7748434236364146507923) (lf 4094124085) (lf 206715971502168) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 120410282221707) (lf 3490127) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 1089988771796639890) (lf 119856968712216) (lf 102816082649227))) (node (node (lf 221195) (lf 12685090997) (lf 1908841) (lf 221195)) (node (lf 118207768879251) (lf 175925887434784) (lf 3293443) (lf 118207768879251)) (node (lf 160532187676712) (lf 15906480331) (lf 3359079) (lf 160532187676712)) (node (lf 15906218155) (lf 12617996333166656897094) (lf 128655075131446) (lf 15906218155))) (node (node (lf 385041) (lf 101167352037526) (lf 129758144315562) (lf 385041)) (node (lf 7969714099905612644488) (lf 113812943986823) (lf 3195173) (lf 7969714099905612644488)) (node (lf 100617059360903) (lf 13893189830) (lf 3424627) (lf 100617059360903)) (node (lf 96768768688294) (lf 119311441764505) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 1204243) (lf 1531963) (lf 1712305) (lf 1204243)) (node (lf 120407060603019) (lf 13490512009) (lf 3391803) (lf 120407060603019)) (node (lf 12416589993) (lf 63228026183699) (lf 3441023) (lf 12416589993)) (node (lf 11879686289) (lf 120410617757850) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 10134560903) (lf 133602945163411) (lf 15705358563) (lf 10134560903)) (node (lf 117108525703317) (lf 4094124077) (lf 7852630109) (lf 117108525703317)) (node (lf 1288081172622163990) (lf 129206509461643) (lf 3408215) (lf 1288081172622163990)) (node (lf 837765199746654346) (lf 5973385299) (lf 119857237147676) (lf 837765199746654346))) (node (node (lf 13624254603) (lf 16443220149) (lf 15638257865) (lf 13624254603)) (node (lf 118209782145171) (lf 178126521466952) (lf 3482023) (lf 118209782145171)) (node (lf 1368103) (lf 14027432077) (lf 3211625) (lf 1368103)) (node (lf 12684992653) (lf 119311441748167) (lf 126456320278586) (lf 12684992653))) (node (node (lf 385031) (lf 466999) (lf 7315742765) (lf 385031)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 3326245) (lf 7969822190145161560200)) (node (lf 819750800968704134) (lf 14027448521) (lf 3408249) (lf 819750800968704134)) (node (lf 1450033) (lf 1794139) (lf 1450033) (lf 1450033))) (node (node (lf 3422773267) (lf 1414163272302936090) (lf 1666395641519816754) (lf 3422773267)) (node (lf 981870491076804746) (lf 15638143177) (lf 3350935) (lf 981870491076804746)) (node (lf 1400875) (lf 120410953392339) (lf 83572547584016) (lf 1400875)) (node (lf 63225610018867) (lf 6241869853) (lf 63225610018867) (lf 63225610018867)))) (node (node (node (lf 13356032135) (lf 1089973376486105234) (lf 1612345848116297798) (lf 13356032135)) (node (lf 5838675991) (lf 499741) (lf 208914457788476) (lf 5838675991)) (node (lf 270365) (lf 1053955576194228362) (lf 3391835) (lf 270365)) (node (lf 3288703019) (lf 14832804051) (lf 119858445107246) (lf 3288703019))) (node (node (lf 909820593553113227) (lf 1396146674501730326) (lf 59930565173323) (lf 909820593553113227)) (node (lf 963870385950048390) (lf 14228750536) (lf 3244303) (lf 963870385950048390)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 3457387) (lf 56628540203047)) (node (lf 1433647) (lf 118761685926086) (lf 126457662455886) (lf 1433647))) (node (node (lf 114910844559501) (lf 466997) (lf 130307900154029) (lf 114910844559501)) (node (lf 3959644179) (lf 963883583378350214) (lf 3211569) (lf 3959644179)) (node (lf 1384489) (lf 14027399313) (lf 3219847) (lf 1384489)) (node (lf 3288702993) (lf 12765570287955625000986) (lf 3288702993) (lf 3288702993))) (node (node (lf 12013707411) (lf 102816351084699) (lf 134156727894226) (lf 12013707411)) (node (lf 103914654638235) (lf 50033081294923) (lf 3522881) (lf 103914654638235)) (node (lf 32438747488267) (lf 120410819158163) (lf 113259361976336) (lf 32438747488267)) (node (lf 63225610002451) (lf 121510666338508) (lf 63225610002451) (lf 63225610002451))))) (node (node (node (node (lf 1138823) (lf 100617462112403) (lf 778331) (lf 1138823)) (node (lf 12013756563) (lf 846779546229620890) (lf 958579) (lf 12013756563)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 3293509) (lf 8117288054694580748428)) (node (lf 129204361732267) (lf 133605361344659) (lf 85772107743256) (lf 129204361732267))) (node (node (lf 110511187435657) (lf 12416622771) (lf 127558852821158) (lf 110511187435657)) (node (lf 5838921751) (lf 4094107681) (lf 3227907) (lf 5838921751)) (node (lf 10805805208) (lf 7315628109) (lf 3318163) (lf 10805805208)) (node (lf 11879686315) (lf 16443482325) (lf 119858981978166) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 828762948696850582) (lf 129207851638955) (lf 918828892453707914)) (node (lf 119307280507017) (lf 12027736546106405347334) (lf 3490079) (lf 119307280507017)) (node (lf 127005338443943) (lf 114363102478534) (lf 3482023) (lf 127005338443943)) (node (lf 1360113478899417126) (lf 5973401685) (lf 1884262) (lf 1360113478899417126))) (node (node (lf 936845490254913676) (lf 101717107875993) (lf 1908945) (lf 936845490254913676)) (node (lf 102814874558611) (lf 14027399367) (lf 3424567) (lf 102814874558611)) (node (lf 11879653543) (lf 63228026216531) (lf 3359103) (lf 11879653543)) (node (lf 97318524493969) (lf 990912328639266970) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 73735) (lf 133602810945683) (lf 63229100089443) (lf 73735)) (node (lf 86321931657363) (lf 4094124077) (lf 206715971502136) (lf 86321931657363)) (node (lf 270363) (lf 129206375243915) (lf 3162451) (lf 270363)) (node (lf 129205167055019) (lf 1089990970819895442) (lf 1245208) (lf 129205167055019))) (node (node (lf 352267) (lf 12416622741) (lf 7047274569) (lf 352267)) (node (lf 100615582834823) (lf 175925887369248) (lf 3326211) (lf 100615582834823)) (node (lf 1417385) (lf 13758980237) (lf 3424615) (lf 1417385)) (node (lf 12685025453) (lf 12617996333166656897046) (lf 113262180548666) (lf 12685025453))) (node (node (lf 647185) (lf 100617260679318) (lf 129207784521898) (lf 647185)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 3227941) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 1712209) (lf 3539315) (lf 127005875364007)) (node (lf 11812593834) (lf 119311441666201) (lf 11812593834) (lf 11812593834))) (node (node (lf 1812111379) (lf 33539064487963) (lf 129757943038128) (lf 1812111379)) (node (lf 120409073885339) (lf 14564335817) (lf 3440955) (lf 120409073885339)) (node (lf 12416524425) (lf 12470404365078758055954) (lf 3473791) (lf 12416524425)) (node (lf 11879653521) (lf 1810525) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 13355786375) (lf 133603213598867) (lf 16242229475) (lf 13355786375)) (node (lf 1237015) (lf 4094124061) (lf 208914994790492) (lf 1237015)) (node (lf 1318945) (lf 129207314768011) (lf 3424599) (lf 1318945)) (node (lf 1053937981860438154) (lf 6241820755) (lf 1277980) (lf 1053937981860438154))) (node (node (lf 11476885643) (lf 1499191) (lf 15638257833) (lf 11476885643)) (node (lf 118209782145159) (lf 1679561) (lf 3514795) (lf 118209782145159)) (node (lf 30239724216359) (lf 15906611405) (lf 3342697) (lf 30239724216359)) (node (lf 15906349229) (lf 119311441748119) (lf 128655343566906) (lf 15906349229))) (node (node (lf 647175) (lf 3825655849) (lf 1639370194860736556) (lf 647175)) (node (lf 1269787) (lf 118211393151111) (lf 3211559) (lf 1269787)) (node (lf 1035923583082487942) (lf 114912858284177) (lf 3424633) (lf 1035923583082487942)) (node (lf 3288719405) (lf 51133398278219) (lf 3288719405) (lf 3288719405))) (node (node (lf 5570256915) (lf 1414162721943142426) (lf 1666395641519685682) (lf 5570256915)) (node (lf 981886983818403986) (lf 14564270217) (lf 3375425) (lf 981886983818403986)) (node (lf 32438747504683) (lf 133605092925651) (lf 95667175669776) (lf 32438747504683)) (node (lf 63225878454323) (lf 12839352759550854397980) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 891803995751907463) (lf 1482805) (lf 1612345298024710182) (lf 891803995751907463)) (node (lf 3691175955) (lf 103916399665309) (lf 3129438) (lf 3691175955)) (node (lf 2214797329) (lf 1053962173263995018) (lf 3490139) (lf 2214797329)) (node (lf 7315234859) (lf 16443416787) (lf 1425454) (lf 7315234859))) (node (node (lf 86321394720907) (lf 1396146124410372118) (lf 1630362445917470794) (lf 86321394720907)) (node (lf 1253401) (lf 1630279) (lf 3211543) (lf 1253401)) (node (lf 56628540137479) (lf 1695823) (lf 3539307) (lf 56628540137479)) (node (lf 26941189349415) (lf 118761685926038) (lf 128656685744206) (lf 26941189349415))) (node (node (lf 114910844690577) (lf 3825541145) (lf 15906480301) (lf 114910844690577)) (node (lf 6107127827) (lf 1035941177416278150) (lf 3162419) (lf 6107127827)) (node (lf 3288670247) (lf 1728595) (lf 3375485) (lf 3288670247)) (node (lf 3288670225) (lf 12765570287955624935450) (lf 3288670225) (lf 3288670225))) (node (node (lf 14161191059) (lf 846779546229620890) (lf 134156727894194) (lf 14161191059)) (node (lf 103914386186381) (lf 58829979639883) (lf 3547567) (lf 103914386186381)) (node (lf 58827831894059) (lf 133604958691475) (lf 119856431841296) (lf 58827831894059)) (node (lf 11289668611578937106450) (lf 121510666338460) (lf 11289668611578937106450) (lf 11289668611578937106450))))) (node (node (node (node (lf 1204359) (lf 133602945179827) (lf 778327) (lf 1204359)) (node (lf 14161240211) (lf 102816283967642) (lf 134706483601589) (lf 14161240211)) (node (lf 8117414157133615939732) (lf 113813212455051) (lf 3211591) (lf 8117414157133615939732)) (node (lf 102815948431499) (lf 1089990970954121427) (lf 100065759117336) (lf 102815948431499))) (node (node (lf 900812294115631238) (lf 12685058227) (lf 127558852591782) (lf 900812294115631238)) (node (lf 84023517546404981246148614) (lf 3825606689) (lf 3260675) (lf 84023517546404981246148614)) (node (lf 10805805200) (lf 14027432139) (lf 3514795) (lf 10805805200)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 1490998) (lf 12684992683))) (node (node (lf 139275) (lf 101167352135846) (lf 129758144512202) (lf 139275)) (node (lf 119307280490633) (lf 118211393167559) (lf 3522847) (lf 119307280490633)) (node (lf 100616656707719) (lf 13960339658) (lf 3359091) (lf 100616656707719)) (node (lf 97318524510375) (lf 5973401673) (lf 1917034) (lf 97318524510375))) (node (node (lf 936845490254913672) (lf 101717040857256) (lf 1908913) (lf 936845490254913672)) (node (lf 120407060603027) (lf 14564270279) (lf 3522871) (lf 120407060603027)) (node (lf 12416524455) (lf 50033618214931) (lf 3383707) (lf 12416524455)) (node (lf 11879702697) (lf 120960977617050) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 188423) (lf 102816619585683) (lf 194621209362531) (lf 188423)) (node (lf 117108257235091) (lf 4094124061) (lf 206715971371064) (lf 117108257235091)) (node (lf 270359) (lf 129207314800843) (lf 3293523) (lf 270359)) (node (lf 129204361715851) (lf 1089990970954113170) (lf 100066027552796) (lf 129204361715851))) (node (node (lf 10403029131) (lf 16443187381) (lf 7047274537) (lf 10403029131)) (node (lf 118207768879239) (lf 175925618933792) (lf 3350935) (lf 118207768879239)) (node (lf 1482921) (lf 14832771277) (lf 3457383) (lf 1482921)) (node (lf 11879686285) (lf 12617996333166656798742) (lf 119859250413626) (lf 11879686285))) (node (node (lf 385035) (lf 1515577) (lf 1941613) (lf 385035)) (node (lf 7969822186296669536392) (lf 118210990497927) (lf 3260709) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 14027448525) (lf 3252619) (lf 127005338427527)) (node (lf 11812593830) (lf 119311374647496) (lf 11812593830) (lf 11812593830))) (node (node (lf 3422740499) (lf 1414163272303001642) (lf 1990771) (lf 3422740499)) (node (lf 120409073868947) (lf 15638077641) (lf 3473723) (lf 120409073868947)) (node (lf 15637881001) (lf 12470512451469814947858) (lf 3506559) (lf 15637881001)) (node (lf 1466419) (lf 6241869909) (lf 1466419) (lf 1466419)))) (node (node (node (lf 11208417415) (lf 837769598330101906) (lf 16242262243) (lf 11208417415)) (node (lf 1677910035) (lf 499765) (lf 208914994790460) (lf 1677910035)) (node (lf 2214830105) (lf 1053962173398221003) (lf 3490135) (lf 2214830105)) (node (lf 1053944578930204810) (lf 6241853525) (lf 100067235512366) (lf 1053944578930204810))) (node (node (lf 13624369291) (lf 1396146674501828646) (lf 128108541313192) (lf 13624369291)) (node (lf 819738705199775878) (lf 1745097) (lf 3547567) (lf 819738705199775878)) (node (lf 56628540153895) (lf 14832738445) (lf 3391851) (lf 56628540153895)) (node (lf 15906218125) (lf 119311441649815) (lf 119860592590926) (lf 15906218125))) (node (node (lf 647215) (lf 3825655833) (lf 15906726093) (lf 647215)) (node (lf 3959660571) (lf 127007486173319) (lf 3309867) (lf 3959660571)) (node (lf 1035927981128999046) (lf 14027448465) (lf 3449251) (lf 1035927981128999046)) (node (lf 3288719401) (lf 51133398278171) (lf 3288719401) (lf 3288719401))) (node (node (lf 5570453523) (lf 103916399648939) (lf 1666395090623021106) (lf 5570453523)) (node (lf 981886983818403978) (lf 8560262142083443769480) (lf 3408193) (lf 981886983818403978)) (node (lf 58827026571307) (lf 118211795902611) (lf 100065222246416) (lf 58827026571307)) (node (lf 32439284424723) (lf 121510733455517) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 84122371432583) (lf 3825639475) (lf 128108608413863) (lf 84122371432583)) (node (lf 5838659603) (lf 103916399599773) (lf 3162371) (lf 5838659603)) (node (lf 270361) (lf 1053962173398212746) (lf 3539291) (lf 270361)) (node (lf 4094042157) (lf 14295916693) (lf 102266795671606) (lf 4094042157))) (node (node (lf 112710479093899) (lf 101717107957927) (lf 1630362445917470762) (lf 112710479093899)) (node (lf 84628054252200188107210772) (lf 47834058006599) (lf 3375385) (lf 84628054252200188107210772)) (node (lf 10847144907794660253702) (lf 5302214727) (lf 3244397) (lf 10847144907794660253702)) (node (lf 3288719403) (lf 118761685827734) (lf 1753174) (lf 3288719403))) (node (node (lf 792721505079361672) (lf 466985) (lf 130307833036972) (lf 792721505079361672)) (node (lf 3959644171) (lf 1035945575462789254) (lf 3277107) (lf 3959644171)) (node (lf 3825606697) (lf 50033618231379) (lf 3391869) (lf 3825606697)) (node (lf 11215841098488869093392) (lf 12765570287405265141786) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 10403111059) (lf 103366643826858) (lf 134156727763122) (lf 10403111059)) (node (lf 121508719730843) (lf 50033081278475) (lf 3178821) (lf 121508719730843)) (node (lf 58827026554891) (lf 133605361377491) (lf 1179664) (lf 58827026554891)) (node (lf 11289920813158069854226) (lf 121510666272924) (lf 11289920813158069854226) (lf 11289920813158069854226))))) (node (node (node (node (lf 1204363) (lf 102816485367955) (lf 778319) (lf 1204363)) (node (lf 14161436819) (lf 1548349) (lf 16443408564) (lf 14161436819)) (node (lf 8117414157133615939724) (lf 129207314784459) (lf 3408207) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 981902380739747986) (lf 117657945423896) (lf 129205167038635))) (node (node (lf 1138699) (lf 16443154611) (lf 127008761233574) (lf 1138699)) (node (lf 100615582834835) (lf 175925887434800) (lf 3285391) (lf 100615582834835)) (node (lf 10805772432) (lf 14832738507) (lf 3309923) (lf 10805772432)) (node (lf 11611234445) (lf 1761367) (lf 126456051843126) (lf 11611234445))) (node (node (lf 139271) (lf 101167352135830) (lf 129758144512170) (lf 139271)) (node (lf 6789122479188201341064) (lf 127007486189767) (lf 3178789) (lf 6789122479188201341064)) (node (lf 127005875314855) (lf 13960339654) (lf 3391859) (lf 127005875314855)) (node (lf 96768768688294) (lf 5973401625) (lf 1982578) (lf 96768768688294))) (node (node (lf 7674638256168252833928) (lf 101716906541208) (lf 15638077617) (lf 7674638256168252833928)) (node (lf 102814874558603) (lf 15638012103) (lf 3359035) (lf 102814874558603)) (node (lf 15637749927) (lf 63227757748243) (lf 3408255) (lf 15637749927)) (node (lf 11879702673) (lf 120960977551514) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 581639) (lf 133603213631667) (lf 133606435250403) (lf 581639)) (node (lf 99516339658901) (lf 499771) (lf 206715166064696) (lf 99516339658901)) (node (lf 221207) (lf 120410416439435) (lf 3342675) (lf 221207)) (node (lf 129205167022219) (lf 1744981) (lf 102265050841116) (lf 129205167022219))) (node (node (lf 11476770955) (lf 12685058197) (lf 1621353597059530792) (lf 11476770955)) (node (lf 118209782161559) (lf 696393) (lf 3449251) (lf 118209782161559)) (node (lf 12081004712) (lf 15906513101) (lf 3539303) (lf 12081004712)) (node (lf 15906250925) (lf 12617996332616565440534) (lf 1523770) (lf 15906250925))) (node (node (lf 647179) (lf 3825655833) (lf 7315742797) (lf 647179)) (node (lf 7969822190145161576584) (lf 127007083520135) (lf 3309861) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 114912858316945) (lf 3375481) (lf 127005875298439)) (node (lf 11745444006) (lf 119311240331416) (lf 11745444006) (lf 11745444006))) (node (node (lf 5570224147) (lf 1414163272303001626) (lf 1666395641519816786) (lf 5570224147)) (node (lf 120409073868939) (lf 14027399305) (lf 3522875) (lf 120409073868939)) (node (lf 8560118009301034123400) (lf 12470512453668838203410) (lf 3539327) (lf 8560118009301034123400)) (node (lf 32439284441139) (lf 6241869901) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 13355901063) (lf 1089971177462849682) (lf 1892455) (lf 13355901063)) (node (lf 3691192343) (lf 499757) (lf 208914994659388) (lf 3691192343)) (node (lf 2214830097) (lf 981897982156300426) (lf 3359067) (lf 2214830097)) (node (lf 1417261) (lf 14564368595) (lf 113261375242286) (lf 1417261))) (node (node (lf 13624500363) (lf 1396146674501828630) (lf 1925227) (lf 13624500363)) (node (lf 963853893275631750) (lf 1745101) (lf 3383707) (lf 963853893275631750)) (node (lf 30239724199943) (lf 15906480269) (lf 3441003) (lf 30239724199943)) (node (lf 8707709976289488486540) (lf 118211661586583) (lf 1687630) (lf 8707709976289488486540))) (node (node (lf 9961593105863934033926) (lf 3825639449) (lf 15906726061) (lf 9961593105863934033926)) (node (lf 6107144219) (lf 127008023044231) (lf 3522863) (lf 6107144219)) (node (lf 1035927981531652230) (lf 14027432081) (lf 3187075) (lf 1035927981531652230)) (node (lf 3288719377) (lf 12765570287955625001034) (lf 3288719377) (lf 3288719377))) (node (node (lf 10403094675) (lf 103916399583387) (lf 133605898215603) (lf 10403094675)) (node (lf 981886983751221386) (lf 1663051) (lf 3440961) (lf 981886983751221386)) (node (lf 58827831877675) (lf 133605361361107) (lf 102264245534736) (lf 58827831877675)) (node (lf 63225878470707) (lf 121510733389981) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 92919001325703) (lf 4094074931) (lf 127008828350631) (lf 92919001325703)) (node (lf 3691175943) (lf 103916332548268) (lf 3187075) (lf 3691175943)) (node (lf 270353) (lf 6241755211) (lf 3244381) (lf 270353)) (node (lf 7315267629) (lf 14832836821) (lf 113261912113206) (lf 7315267629))) (node (node (lf 95118293082253) (lf 101717107957911) (lf 1630362445917274154) (lf 95118293082253)) (node (lf 84628054252200188107210760) (lf 56630687948871) (lf 3359007) (lf 84628054252200188107210760)) (node (lf 100617059377319) (lf 12322848423588720623686) (lf 3309933) (lf 100617059377319)) (node (lf 3288719399) (lf 118211594469526) (lf 1785946) (lf 3288719399))) (node (node (lf 936836693155217544) (lf 466969) (lf 1941713) (lf 936836693155217544)) (node (lf 6107127819) (lf 5973286983) (lf 3309875) (lf 6107127819)) (node (lf 3288670217) (lf 63227757764691) (lf 3416479) (lf 3288670217)) (node (lf 97318524526737) (lf 121510733439179) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 12013723795) (lf 103366643826842) (lf 133605831098546) (lf 12013723795)) (node (lf 121508719763613) (lf 58829979607051) (lf 3227973) (lf 121508719763613)) (node (lf 10994520702001000833034) (lf 120410953375891) (lf 126453501706256) (lf 10994520702001000833034)) (node (lf 11289920815357093109778) (lf 6376087639) (lf 11289920815357093109778) (lf 11289920815357093109778))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xae22e4c37d0771 0x159429445cb85d6 0x12fe2b284be8a53 0x173e08885cd89e6) (w 0x4422e8c56509e5 0x12d427c45d381c2 0x154a2eac2ad09f3 0x16ba27bc4f70aaa)) (q (w 0x103c210455381c2 0x17661e582b88baf 0x176e25b85630935 0x139a2eec5650a9d) (w 0x148c26744e78aca 0x177e15881290a06 0x178624685db0a9d 0x1382258c4b10a59))) (q (q (w 0xc341f0452d8bba 0x178e16983488bbb 0xd1c2f2c3250b95 0x17a619283468bcf) (w 0x17ae1a783530571 0x13122f6c3050571 0x62c0e744c5896a 0x9f22f8c1490bdf)) (q (w 0x15b424d45f3841e 0x17de26184b30beb 0x91a2fcc2bb068d 0x17ac1a045fb8126) (w 0x17fe05683bc8bfb 0xd222f3c5e70691 0x100c2df4601861e 0x181608f857c8c07)))) (q (q (q (w 0x22303c14d0849 0x155c26d46098426 0x136e09481fd098e 0xa9a305c2510469) (w 0x8b4243460d851e 0xb8c17583bc8c1f 0x184e0f081ca8c23 0x13ca30ac2230429)) (q (w 0x153427f461789ce 0x13fe1f982b10a3e 0x142228fc263018d 0x12bc27145098a4a) (w 0x15742af84f4895f 0x18662b2851689c7 0xd0230dc55f09d1 0x15a424d461d85a2))) (q (q (w 0x17661e485d88ad3 0x3ce07a800701e5 0x123207ac56509c1 0x3d427944e189ee) (w 0x144e2aa85128c3f 0x92a26bc4b509ad 0x157c2ae46218296 0x12ce25984c28c47)) (q (w 0x1372261c2510b49 0x129e26681ff094e 0x12b609484ad09a1 0x60413e823d039d) (w 0x9fc019827c847b 0x13460c58448899b 0x732312c54f0919 0x157c28c46278296))))) (q (q (q (q (w 0x11fa288c5110c53 0xb441a3462b881e 0x18be18783e08c5b 0x158a318c14b039d) (w 0x158e24d82ab0ba2 0x10142de45d18532 0x18d620585c48c67 0x35c2df46378b8e)) (q (w 0x6240e546398b26 0xd3422d846a8c77 0x18f61ba83ba88b7 0x14942b6463f8792) (w 0x29c10682468adb 0x164c1f885be8c83 0x191621882f48c87 0x9c2323c2d5068d))) (q (q (w 0xab2324c29302f6 0x15542a4464b83ae 0x172275c4eb0a93 0x15942a2402f805e) (w 0x159616983468a8b 0x138e24b84e30551 0x5b417a464d8532 0x193e2a7848e85eb)) (q (w 0x1946111822904fd 0x9ba2a8c6230aa1 0x1272329c2a90c2e 0x426386558aae) (w 0x5d40be86578252 0x5f62af854682eb 0x2012c2f30049 0xb72179c49f093a)))) (q (q (q (w 0x5c1a342dd85c6 0x127e2418472893b 0x151e11c852d091d 0xb761a482dd0689) (w 0xa120cac1a30329 0xd4415c4659806e 0x19760fb82728cb7 0x156a25ac4b509dd)) (q (w 0xc441a444ef89ce 0xcc01a844a8cbf 0x198e18683488cc3 0xc34332c4070b6d) (w 0xa3432946678c06 0x19ae0c581ca8cd3 0xfa2334c1f70cd1 0x131a336c0ed06fe))) (q (q (w 0x142e094850b0aae 0xf922abc0490af9 0x150c29c466f81da 0x1104276c4ed0a73) (w 0x171c2d7817b0cba 0x6940d581ca8a87 0x58e0b181ca8ce3 0x9c2339c1f704dd)) (q (w 0x14d221fc43f09da 0xd441a344ed8abe 0x19d625a826c8a6b 0x123a33bc30d07d1) (w 0xb1c21046798852 0x8b611682668cf7 0x14aa33ec37d07d1 0xb441a4452b8aaa)))))) (q (q (q (q (q (w 0x5400c83be8aab 0x1a061cf82b88cff 0x1a0e19686110776 0x72a342c2c50681) (w 0x641de46878066 0x1a2e16983be8d13 0xd12312c4830c49 0x5940a9468d806a)) (q (w 0x1a46125868f848e 0x12de25b855b0931 0xac4000865509f9 0x7bc0fa865689fb) (w 0x1956118848683eb 0xa12349c20f0495 0xadc1fe4695841e 0xd41a443fb87f6))) (q (q (w 0x17fe2ec85fe87fb 0xf9434bc3a308f1 0xc341a0469986ee 0xefc17283ba8d37) (w 0x165402485748d3b 0x129e25381288b2b 0x1a7e1f4832707c9 0x104a350c20f08fd)) (q (w 0x80c12346a3883e 0x1a9e2af84c08d4b 0x159a354c4830bc1 0x1aae24d83d70c52) (w 0xbe617c82fd09f9 0xbf617682e30849 0xf941f080350631 0x138627082a88d5b)))) (q (q (q (w 0x12de1eb84b70a2d 0xe961db83b50749 0x13f21dac6a70a31 0x9f21aec36506ba) (w 0x44228bc2270462 0xb441df451981aa 0x58e0b181ce8d4f 0x11ea357c5670935)) (q (w 0x63c34a46b1841e 0x51c21984228d67 0x126c2b685148d6b 0x17de2fb85d28adb) (w 0x1ade0a282630491 0x126c2ae855f0acd 0x126a2b3c4930abb 0x149428a456b8ad6))) (q (q (w 0x9cc25a856e8a2b 0x13bc24c42738936 0x1aba35cc29304de 0x13ec272455f8abe) (w 0x126c11b856f09cb 0xee400b83ba89f7 0x1af6272823a8d77 0x1aee35d82db0771)) (q (w 0x1afe00c80170491 0x91a360c0a30221 0x5c12546c38102 0x108c00c82d88d8b) (w 0xb5421346c78842 0x13a62af84e88d93 0x8c413f455f84e2 0x1b3618883448d97))))) (q (q (q (q (w 0x121a281c5030561 0x1b3e23c847f044e 0xfa228dc5250a35 0x28c11b452581de) (w 0x111401b83168da3 0x13a413746d3888e 0x13de27b82a889d3 0x195236ac2d10771)) (q (w 0x2a431f46d78746 0x174e20185d28c7f 0x235bc0ab0d6d 0x12ac00044a98952) (w 0x128625080008957 0x2251c4a30001 0x131c0944001894a 0x131e2648128894b))) (q (q (w 0x4a2264c4cb0251 0x14041584129899e 0x126e2b7849a8563 0x131a250c5590941) (w 0x153425144c78ab2 0x13262a684c88947 0xac2000c5410001 0x148c28642b18a82)) (q (w 0x133e29185208997 0x140a254c5230951 0x13c425545018a46 0x13c620286c08957) (w 0x140e1e283c30a01 0x144c1ee810f075d 0x143635785690c52 0x165a11fc23f0c29)))) (q (q (q (w 0x177a290c5730096 0x64a291c42b085a 0x696142827f034a 0x13ca2a0c007010a) (w 0x12a426f454d8bb6 0x1566180834489bf 0x11fa2b7c3990d2d 0x12b22b9c47b0736)) (q (w 0x153415644ad852e 0x1856255850e8b2f 0x9c234bc35b08f9 0x12cc08844ef89de) (w 0x13e415446c18bea 0x11bc21c84928db3 0x17ea21cc62307ae 0x140429f449383da))) (q (q (w 0xbec355450188a6 0x5860b0842e8a7f 0xef41dc80810715 0x114e29e84528bf7) (w 0x14f616584310841 0x10341b684cb0a4d 0x132e1308246881b 0x1112293c40f0d9d)) (q (w 0xb2c1de46ab881e 0x1b6e05783bc8597 0xc86190831f067d 0x1b76074831307cd) (w 0x58624481610919 0x11c4237807506d5 0x1154183844486d7 0xcae195805e860f))))))) (q (q (q (q (q (q (w 0xc7e191831f0875 0x108a36fc02102dd 0x1b4a173c42705ce 0x1b8620786ab064e) (w 0x85a371c2d70779 0x85e1428281044a 0x63c372c0e70501 0x1ba627982ac8dcf)) (q (w 0xe22375c08b0111 0x1252376c3e7010a 0xa3c2b146ef851e 0x1bce05082f88de3) (w 0x150237ac2bf0751 0x83c2664541810e 0x1bde18c83e6899b 0x1ab41c48007010a))) (q (q (w 0x1be610782448d5b 0x1bee1fb83f50571 0x92c12482230431 0x17961cb85e48dfb) (w 0x1bfe1b3809d075d 0x1b1a380c4550889 0x172a381c42105ca 0xf822e5c39f065a)) (q (w 0xa3c15446ed8dda 0x1c1e07283e48e0b 0x4f2384c28f0555 0x1524237413d89a6) (w 0x84067446f8ad2 0x15b41b186f489a7 0xccc19483e08adb 0x1c2e19682b88deb)))) (q (q (q (w 0xd12386c03f00b9 0xb44210470f861a 0x1c4e1cb85dc8e23 0x136238ac1a90321) (w 0xd220eec1dd098e 0xe6c2ee44d985ee 0x1bec1f3439b8746 0x1c4e1cf87128747)) (q (w 0x222380c3030e01 0x120c24b408d811a 0x1c6610e84da8e2f 0xfa238dc3270d01) (w 0x196a38ec38301da 0xd44342471f869a 0x1c861c083ba8d0b 0x11aa09ec15b0279))) (q (q (w 0x10c433d4723889a 0x1c961aa83468cf7 0x1b22393c2d50691 0xe0c3834729829e) (w 0x1cae168865e8e0f 0xb441de80810da9 0x21403e86a68e5b 0x1cc61b183aa8e5f)) (q (w 0x9fa399c48309c1 0x7b412247358c12 0x7340a684108e6f 0xc3439347398316) (w 0x1cee16983bc8e4f 0x1cf622484610395 0xa1239fc1890501 0x103c22547418316))))) (q (q (q (q (w 0xd241a7831a8e87 0x1d1602a859e869f 0x1d1e12c82950551 0x1d260e981d50949) (w 0x1d2e06d80df0951 0x1d3614482570551 0x1d3e0e981d50251 0x1d4614082250509)) (q (w 0x1d4e1d0839708f1 0x1c5a3aac04b0b3d 0x79c0e54757851e 0x1d6e20787528eb3) (w 0x73a3aec4690395 0x1a8a3afc16302aa 0x6540e746a388da 0x2141f04195839a))) (q (q (w 0x79c0e6476187ce 0x1d960a184228ec7 0xea23b3c3250635 0xc5a288c3dd0a22) (w 0x1da622584470652 0x4223b5c21304fd 0x5523b6c10700ee 0xbc415c415582ce)) (q (w 0x1c0e207875b0e06 0x9f23b7c1430391 0xae23b8c2810106 0xccc2244773858e) (w 0x177433382b902e2 0x139c20883a104e2 0x171c279847f08fa 0x20c06986690552)))) (q (q (q (w 0xefc16283bb0e5e 0x18cc332837f00fa 0x3942c9828d0232 0x130c30180ed0b5e) (w 0x5c4277428d8b4a 0x10442408449092e 0x13be14382aa89cf 0xf8c334c07d0011)) (q (w 0x1dde16983428eeb 0x1de605880b30011 0x178c3ba477b8c66 0x172c30186650c66) (w 0x1dd61d885e68bc7 0xee23bec44d0879 0x1dfe2ee869b0b96 0x109c21481310a8d))) (q (q (w 0x153c33c45478842 0x8dc33f80f5084a 0x11f40f6807f0012 0x162c12a8547082a) (w 0x24c3bf83c90742 0x18043bd85a50782 0x1a9c30182d10daa 0x1b542f386650c66)) (q (w 0x151e332863305a2 0x18041df85e30681 0x199430186330772 0xd1c23481cc8bc7) (w 0x170c11c81390b36 0x169412a80930a8e 0x162c1df86010ef6 0x19942f183010bb2)))))) (q (q (q (q (q (w 0x19e631983b90c06 0x3d61e080f50c49 0x3d411c81310cf1 0x1dec2d282550126) (w 0x17642c583bf0c02 0x171c1dc85e30602 0x3d631986650c06 0x104407a87530bcd)) (q (w 0x1994319877f0772 0x139a07ac5470c06 0x16bc23f847d0526 0x164c00480ed0106) (w 0xfac19686fb0d1a 0x1a7c37a83e101a6 0xb1416985470602 0x180c319866501ea))) (q (q (w 0x16bc22686b884ab 0x2401980ef0892 0x34c2c9807d03da 0xfac1fa83bb08fa) (w 0x1774389839b0cfa 0xae430182d30cce 0x199407a82c504aa 0x18bc00444e78c66)) (q (w 0x15cc2b783bb00fe 0xae427384110ea6 0xb4c2a3860304aa 0x18cc33280f5058a) (w 0xeec1cf83e484ab 0x166a273c07f0106 0x16bc06a85430ebe 0x16942e186370b8a)))) (q (q (q (w 0x7442774543850a 0x1972277c1cd04fe 0x166c27785af01aa 0x14ac20d81310272) (w 0x14ec29b84f9096a 0xbdc2a181710882 0x1dec08a83e90b4a 0xfd41dd859300fa)) (q (w 0x17142e382bb073e 0x151c2e182550c6e 0x24273863f0b16 0x180c33280f505a6) (w 0x14a431241158c66 0x92c12681310836 0xa341dd83c1048e 0x139c08a83e500fa))) (q (q (w 0x18dc2e382bb0c06 0x242a385c304aa 0x199431980f505a6 0x125c1498592822b) (w 0x164a146c3eb07ea 0x34c06a83e307ea 0x13be024859a89cf 0x5dc0f9842d0a15)) (q (w 0x9c4137841906d6 0xa4c25a85290a8a 0xa342c985610ab6 0x180c1e8840507ea) (w 0x13ba146c483071e 0xa4e20d8131039e 0x166c0e581d10e11 0x14bc27c84b50c92))))) (q (q (q (q (w 0xd542be81170526 0xcc074868d0b26 0x16bc273828d07c6 0x18dc08a830f0a4a) (w 0x151c2e186030b8a 0x171c33280f50576 0xcc334411584aa 0x1c4c22583e90776)) (q (w 0xb4c30181150cce 0x104c332863301ea 0xd1208ac54704aa 0xae418083e1065a) (w 0x199407a82c5022a 0x199207ac6330c06 0x3d41b882b9069a 0x19941a286030c66))) (q (q (w 0x45631986650d0a 0x19941b883010cb5 0x454319860301ea 0x45418780090aca) (w 0x180c07a837f0cca 0x1fc00440f58c66 0xf9c1cc870a822b 0xd14171825587d2)) (q (w 0x89c10a428d8692 0xd1a10ac47f08f2 0xef2113c3490ece 0xd24149c3470bca) (w 0x12521b5c2d30d16 0xb9416d438f88a2 0xdfc1f0c3bf0776 0xab40e881ca8837)))) (q (q (q (w 0x139e0a48194885b 0x542285c14b0491 0x546210842702ce 0xb4c34583970779) (w 0x14a61aa857c8843 0x1c5422241d783ae 0xb44213452f8896 0x14ee16881508a6f)) (q (w 0x11222a1c1f708e5 0x11ca2a2c2f7089a 0x135c0e1454782fa 0x135e0fb82348387) (w 0xb442aa82930d4d 0x15561cb87748527 0xf9a2b0c4830915 0x149629283890732))) (q (q (w 0xe222a8c5510929 0x4e42e145e38732 0x179e040847c8bcb 0xd1a29ac2c90a69) (w 0x9e412546038026 0x111c194844a8c4b 0x15402485788c5f 0x17962f285a48af3)) (q (w 0x111a319c2990b25 0x19d424d463788ae 0x135232ec28f0cb7 0x122a0bfc17f0952) (w 0x15cc30744d58aa2 0x5940e6455188f6 0x19c4140466582d2 0x19a617382d88ccf)))))))) (q (q (q (q (q (q (q (w 0x9f233ac40f084d 0x21423e46798452 0x5a40b281c88cff 0x1a2e1cc83868d0b) (w 0x19e2333c1810ccd 0x5240e646798446 0xcfe17d833e8d73 0xc6237ac38107c1)) (q (w 0x92a18cc3e90d3e 0x102c2d347098292 0x5060a081cc8b4f 0x1da2385c14d039d) (w 0x542f747158316 0x1a5e24086968ecf 0x73233fc67f0ed5 0x540e64769829a))) (q (q (w 0x1dee0c186368eeb 0x3223bfc0e907cd 0xbec1ed47818046 0xd661ac82b88f07) (w 0xf922eac1d10ba9 0xb942eb478581d6 0x1544123478785e2 0xc5e15b83168f13)) (q (w 0x16123c5c03501ed 0xf1c2c5478d878e 0x1fc10c43c78b7a 0x33a3c7c249048a) (w 0x72a3c8c01f015a 0xcc3ae4793831a 0x23c068475d8d1a 0x1d563aa85748f2b)))) (q (q (q (w 0x1c22398c3ff0e61 0x101437f47098166 0x15b6200856c880b 0x14321ffc3ff0a21) (w 0x84c33f4407880e 0x1446200853e8a1b 0x15e25184b900ad 0x128e2b9848708f5)) (q (w 0x55225cc30d0519 0x7320aac019083a 0xdc16e441d8262 0xaec17b83fe8a7f) (w 0xfc03143ff868a 0x111401b81908cff 0x19a421346ff888e 0xc18882dc8cd3))) (q (q (w 0x1e6617d84408f2f 0x3c2309c1810c25 0xca422e479b80fa 0xcde19b80428653) (w 0x148222ec07d04fd 0x2bc12345218af2 0x1e7e10785508f3b 0x3c23d0c201025d)) (q (w 0x1e8e3b88281006a 0x1e823c6c78d0b41 0x1e961428281053a 0x83c37c8015048d) (w 0x5143d082468f4f 0xb9434047a9802a 0xfa2340c3bb077e 0x2c412347ab85ee))))) (q (q (q (q (w 0x1ebe0a582448f5b 0x1c5a3d8c0370689 0x1a5c24b455d8aba 0x176c28d855b07b2) (w 0x7dc11b46978bea 0x19e4342812e8f67 0x1b2e36586b08f6b 0x167a2a0c54108f9)) (q (w 0x9123dbc5b90272 0x3542c847b98406 0x10fe0bd843e8f77 0x1ef62db82fb0b7d) (w 0x1eea3dfc3570571 0x25c2c347bb81c2 0x35c2c745878146 0x161404c85a08f83))) (q (q (w 0x46c2be40998b0e 0x70e0e1849a8237 0xdf434f868107c9 0xb8c17585c88b0f) (w 0x172605182388b43 0x162a3e1c1150775 0x110c35046418c82 0x3b438e8383050a)) (q (w 0x1f1602a85b68e3b 0xaa23e3c35508d5 0x111a3e4c24f023a 0x1ea4124446188c2) (w 0x45608a85e68f97 0x2a42f3c0ad0011 0x150e1b185428f9b 0x11f22cbc2510b2d)))) (q (q (q (w 0xfac08347cf841e 0x1f4e07a85da8fa3 0x112a256c2950959 0x11b43c743138626) (w 0x1b260a686c88f1f 0x9fa3b2c4330ec9 0x19ba3eac0e3040e 0x19641a247d78706)) (q (w 0xc343b046598d1a 0x52c12687368d1b 0x1d8618783448e6f 0x99e342867904cd) (w 0x114a342c0dd05e5 0xc0c22444538992 0x6411344c988aa 0x11fc2b983868fb3))) (q (q (w 0x50e0a181cc8fb7 0x1a123eec09f05e5 0x1f7e252868581b2 0x7d23eec09b0fb9) (w 0x5cc0bc81370266 0x5ce0bd865a8267 0x12a20bcc4f3054d 0xa320fac051009a)) (q (w 0x112232dc44b0066 0x6bc22441838306 0xd5c1ac47e18346 0x9b4038871886b3) (w 0x29c004426d84e2 0x1abc27684408e33 0x8a412247e38816 0x9843ca47e5844a)))))) (q (q (q (q (q (w 0xbbe17780c88f2b 0x1b920ffc4df03fd 0x12c2db44df8312 0x7fe03881fe8dcb) (w 0x11223f3c1db0559 0x84066445988b2 0x11660c38458819b 0x1fa6128825f0b09)) (q (w 0x4ba161c5050585 0x16aa282c1e903d6 0x7b427447eb80aa 0x1bc40de855e8fdb) (w 0x13f23f7c0e1051e 0x7a433f47f181b6 0x1fce020805e8cff 0x3c23fac1850501))) (q (q (w 0x16723fbc003000a 0x8c02f47f981c2 0xce43b6878a8ff7 0xfd404881028edb) (w 0x1ff604780c68f17 0x292269c26309a5 0x8143ce40a58976 0x38c00444bb84c2)) (q (w 0x17a400c0e70fff 0x115c0db48038076 0x41a0dbc03f030e 0x7dc274476d8eda) (w 0x201e128859e900b 0x6c614f81b10205 0xf721afc35f09f9 0x4ba17fc0df05fe)))) (q (q (q (w 0x1b942be48098346 0x45e08b85928dcb 0x6a63a181a90d55 0xe2405c0550b71) (w 0x3842bb480d864e 0x203e08880490af6 0x112a408c2d10779 0x176c3274813831e)) (q (w 0x1a9605386a48c9f 0x14ba0a9c01902a5 0x174c2c84815861a 0xd416e45198a32) (w 0x6d60da8336902f 0xcfa19bc29b0fa9 0x100c17f433f8802 0x100e03f845c85ff))) (q (q (w 0x1c7222ec2010d95 0x1408a46cb8426 0x6de0f481b6822b 0x11e2109c2130a81) (w 0xa740db4479881e 0x10062008782836f 0xe241cc82b70ded 0x68c0c943898632)) (q (w 0x18a40be84388347 0x150610680088873 0x71a08bc1170af9 0x604097413f827e) (w 0x83c3478692838f 0x83405886908d1f 0x92c04386fc8def 0xd0e1a983428e3b))))) (q (q (q (q (w 0x9fa066c2630199 0x48406343538a82 0x63418947838116 0x83610682848627) (w 0x9406347d58316 0x153432540258196 0x153637b8008818f 0x1f9a325c7d50011)) (q (w 0x11843c946f784ba 0x79409f4461831a 0x1cfe39f8352827f 0x1b0a391c4290e45) (w 0x1c7c1a34087810e 0xd0638f83408d87 0x11fa26dc19909b5 0x1cf23c9c083010a))) (q (q (w 0x1b3239ec0350066 0x102c3cc47d586aa 0x1f9e2b783f88f33 0x1e2c03180230f7d) (w 0x79c3ac803b005e 0xd7e1b3835e8f7f 0x1e9a1b3c3550ec1 0x5a40e347618f3e)) (q (w 0x163a3cfc1cd039e 0xa1c15342998532 0x206e0c482849033 0x149240ec6cd0821) (w 0xe2292c00701de 0x2c420d481f81ce 0x1cb639680088837 0x1052337c37f0cdd)))) (q (q (q (w 0x13ac339472b8e56 0x1496187852489d7 0x17c03281ad0085 0x6b60c4875e8087) (w 0x162a410c31b0691 0x4742c1411b8236 0x3d43f686968b07 0x1f2404b85ce8d2f)) (q (w 0x3d4378409781ea 0xacc15a83f88b9f 0x1f260f386268de3 0x1b8420783330fcd) (w 0xa3c07086968dc3 0x8e234bc5bf07d6 0x8fa129c253026a 0x4642c1423f80fe))) (q (q (w 0x1f9e28885c48b07 0x3223f6c1190b25 0x1292411c08b0152 0x1a24347482584b2) (w 0x4e42ba46898d26 0x8240e348278afe 0x1cd626f8734838f 0x1f9e2db835b0fcd)) (q (w 0x9fa414c6970b5d 0x4ba0e3c281038e 0x1cd414e829b0286 0x1b940f387691002) (w 0x166a372c3fb1052 0x18240d247eb8fd6 0x20b63e2859a9057 0x20be01d803f0325))))))) (q (q (q (q (q (q (w 0x1b3a372c6e51059 0x1b94208856f0fce 0x181a372c5bf07d6 0x53421347e785ae) (w 0x1ffc39a483185ae 0x1542cc44df89be 0x1cd60c480088b33 0x1346199832709a1)) (q (w 0x1ffe1cc839f0d75 0x1b84268883387f2 0x20d641486e50de2 0xaa40e880630c09) (w 0x1e443f44837854e 0x3fc0978837049a 0x34c13f82870536 0xe0423b83d90012))) (q (q (w 0x18a41f586bb06b6 0x3d42ed84f30d5e 0x70c02a87b681ff 0x193c214846b03a2) (w 0xf042d280f504a2 0x11140b8818f01fe 0xcd419384590892 0x1ffc1fc832d0666)) (q (w 0x166c378882907f6 0x3fe37286e1106a 0xf3c0a284bb025d 0x15343bc86890d26) (w 0xc9c22c8449031e 0x1bc43ff83f90666 0x20d407f86e50dc2 0x13442cc40ff9052)))) (q (q (q (w 0x1bc437088330b5a 0x3fc34b85b50dca 0x9340f6865281ff 0xcce0a5850b0496) (w 0xea2088c0f50221 0x3d41ed433581ea 0xf6607a83d88753 0xeb21ebc0f507ad)) (q (w 0x3d41d743ad81ea 0xeae07a83aa875f 0x17421edc0f507b9 0x3d425b43dd81ea) (w 0x116607a86a887f7 0x178225bc0f509f5 0x3d424d44d181ea 0x13ee07a85688937))) (q (q (w 0x17d22a6c0f50d5d 0x3d42b5456981ea 0x9ce07a82728ad7 0xc822ccc0f50d81) (w 0x3d432e432181ea 0x11be07a846e8ba3 0x15722b3c0f50acd 0x3d4274455d81ea)) (q (w 0x165e07a859689d3 0x158a0b9c0f502e5 0x3d43f1456381ea 0x70e07a81c28bb7) (w 0x1fba2afc0f50abd 0x3d440245e181ea 0x146607a85188beb 0x193a329c0f5101d))))) (q (q (q (q (w 0x3d421c464f81ea 0x31e07a80c68873 0x15a207ac0f50bed 0x14541d645f78a36) (w 0x1a260e6859a8cbb 0x1f0234bc0550b35 0x112a354c1110ba6 0x40a357c18b0f46)) (q (w 0x2c431e46c18076 0x1b86059873a8c7b 0x2da372c0eb0f49 0x1a9a05bc003000e) (w 0x98c36f46f186fe 0x44236fc1470866 0x1ae04a80bd00d6 0x25608185cb01a1))) (q (q (w 0x34606485cb00cd 0x17a02cc0590211 0x153239dc109018a 0x13942e447918c46) (w 0x40c06280668f4b 0x1f4c0bc47b78082 0xbac172869a82f3 0x91c0a4854085cb)) (q (w 0x52c21342eb8492 0x1f0617b83da884f 0x150a3f1c36307b5 0xed41ed44eb89d6) (w 0x18401881b4876b 0xc29f41b5868a 0x66c138453f8326 0x43c1d7419b8342)))) (q (q (q (w 0x1f4c37441a187b6 0x1ba61b183d88a87 0x16b23f7c363075d 0x25a28cc5190d52) (w 0x25e2d2858b0c72 0x111622283250da5 0x10b2354c61f0b91 0x28c2cc442d8316)) (q (w 0x151e2a3854c8fff 0xfb41ed82ff0fe1 0xb0415e862907de 0xbec203854d0a22) (w 0xcf41d742bd86c6 0x1b6424d42c187b6 0x101e216859a867b 0x7e00f80ab0a3d))) (q (q (w 0x19a216c5cd0221 0x40a033c04106ae 0x14e42b543578116 0x1fc603684a68a3f) (w 0x15a210fc21f094d 0xa6c09744a78a12 0x203e17d83da900b 0x195a3c8c7910931)) (q (w 0x9c4015800d02ee 0x9c62a6861b0b32 0x197615f865d0ad1 0x2c0ce82210cad) (w 0xab403580bd02be 0xa3c3c8400b817e 0x2f6241856680d7 0xaa40ec81db1049)))))) (q (q (q (q (q (w 0x2c15440bf8556 0x57e21682a88017 0x15a208cc11907b9 0x147c22041d98a2a) (w 0x97c32084c283b7 0x10742e44221849a 0x29c05485bd0b4a 0x1c0d2811d0b16)) (q (w 0xa9c0e882a909ca 0x1f413f82870442 0xf7624d84f900fe 0xa1c24d82210db1) (w 0x47403f807d04fe 0x114a20ec0a70b16 0x7c424a842d8646 0x18ac2e384830aba))) (q (q (w 0x166c09c81d30b86 0x2041ee84370e82 0x56c25b854d0c46 0x169404984e50472) (w 0xa1c11082a7083a 0x1f413f849b09f2 0x7c62d7807f80fe 0x11c2110c6bd0935)) (q (w 0x5c42e843dd8906 0x9ce0fb8272883b 0x1c12220c1e50edd 0xdba229c7b30c3e) (w 0xeb61d683af0722 0x112a144c2890251 0x10b228fc311031a 0xc3432d419f833e)))) (q (q (q (w 0xcae192832a885b 0x1c622b3c1210f01 0x38c080461f8156 0x16602d80588c57) (w 0x16e1308201048d 0x724320c1e1025d 0x162a32dc201027e 0x18d42e146bd823a)) (q (w 0x1b6615f87ee8c6b 0x18603081a70325 0x1fb430280e70d81 0x39c32141938226) (w 0x1cac29b41a781de 0x1cae0c584468e33 0x21a3b7c2b71041 0x1a843ed85730c1e))) (q (q (w 0x4ba350c20f0d62 0xd223c0c1650ca2 0x34c08145e98bd2 0x1ece2f482b88f23) (w 0x13a20a9c153068d 0x1a82249c5990926 0x2c41df47ef881e 0x8f2410c2d10702)) (q (w 0x1a4411ec12f0ce2 0x12ec3ce80af04c6 0x59411e4263841e 0x92c123868f00b6) (w 0x62429f405b841e 0x205c34a86b3030a 0x98c02d80a70012 0x18ec277405b8b16))))) (q (q (q (q (w 0x19641aa84690afa 0x8f610780a70012 0x1964131c3550aad 0x190c32644bb841e) (w 0x3b424085930fda 0x240d282131002 0x166c207824d0976 0x8f43108789048e)) (q (w 0x16e107858b00b6 0x1a3c3e781470459 0x1f4042824b048e 0x1fc3474147841e) (w 0x84c41087ee8427 0x240a3882b0d96 0xa1c08e84e0828f 0xf1c08a84030902))) (q (q (w 0x2ec10788210c42 0x62c133421384be 0x1fc3c482470822 0x83c00481470426) (w 0x46c19e407f8176 0x133432c828706aa 0x2ec107825f00fe 0x118c323405b80b6)) (q (w 0x1fe0a782d5084a 0x2ee00c80170d25 0x1f4c2f984f31031 0x166c1a481d70886) (w 0x9340a2814902a6 0x51e05d84110f4e 0x166c0a9c0c70af9 0xd1c2f7811d06aa)))) (q (q (q (w 0x51c34980ab0b16 0x93403f84110176 0x16e02d87a70ec2 0x7940a1411d8b6e) (w 0x51e2f583468287 0x18da08ac0070229 0x98435241d7830e 0x8f6002841a8427)) (q (w 0x1eda133c1eb0dbd 0x4843df441b8242 0x3bc40d442581d2 0xa46148838e8887) (w 0xf6c1eb80d30fa1 0xc561928314871f 0x3dc079802d0211 0x3ce0d88104805b))) (q (q (w 0x3de2da80e10b55 0x7fa0d8c0e1101d 0x8ec11c821d843a 0x12ee128859c864b) (w 0x1c12243c3a1090d 0x2a43c144e184a2 0x14fe2ec882289df 0xa622bec0a90111)) (q (w 0xb40824299851e 0x17be0f28640805b 0xfa231bc2bf0669 0x1b0a1f3c3e70bc6) (w 0xc8c27f43e9858a 0x178e045862a89ff 0x10020aac155068d 0x8ac064462b8bee))))))))) (q (q (q (q (q (q (q (q (w 0x3842c7422b819e 0x163e3dd85ad01ae 0x18ee2cc80a30ea9 0x40a320c17b0abd) (w 0x1e610c808300f2 0x3fa10cc7f90b45 0x1437a464d8cfa 0x84403e86208cb3)) (q (w 0x19f620787928ce3 0x1a3e1b983c90775 0xdcc2b987530f85 0x8a40d9812e8d23) (w 0x169e2d385a88367 0x1a9638982e50571 0x4ce27481330abd 0x1ace3ad87870571))) (q (q (w 0x150a0d0c3630341 0x1e7c32880eb022e 0x45e0e681d1049a 0xbdc2e185db0b89) (w 0x80412180170692 0x105439481cf02e2 0x52419d811d0be2 0x1b2c0f2812e8d97)) (q (w 0x5240e681cf0302 0x4740a481170b8e 0x155c2cd41178676 0x112a08bc1170d97) (w 0x104c00c80170c4a 0xc34393866307ce 0x322312c33b023a 0x7ac37246df872e)))) (q (q (q (w 0x742ed806502e2 0xbdc35e85c50b86 0x105439480eb07ce 0x4742e381130c4a) (w 0x45c1aa87ed0676 0xa040d1806080cb 0xcf40e88287039a 0x5c124824d0a86)) (q (w 0x3ac1a380190026 0x19408b83550c4a 0x7440da846a8027 0x1adc12684350a86) (w 0x6400b81230492 0x14d42ac83470086 0x47430184150e52 0x1ae42cd40198676))) (q (q (w 0x19400980188087 0x14001862506aa 0x14d421a4013822e 0xd1a00cc07f02da) (w 0x6600c86bf08c6 0x44122816f0f41 0x11a40eb87cb0f52 0x17a41a383490636)) (q (w 0x104c00980030d7e 0x6419d811d00fe 0x89c10086c48023 0xc0a485f10f3e) (w 0x166c30281528033 0x4c008824d0032 0x92c0b687a08023 0x6842e340198492))))) (q (q (q (q (w 0xbdc2b485150a36 0xd141aa83470576 0x4c2df801106aa 0x9ba008c05b0b7a) (w 0x17342e94013851e 0xcac3bb405b8e0a 0x7416985ff0bd6 0x18605584210226)) (q (w 0x162032c2610ff9 0x17ac04880c9073e 0x1c3401f81ab00be 0x24416483cc80b3) (w 0x51400f84d30036 0x1fb40328059025e 0x44c302801d00c2 0xe7436f401b8156))) (q (q (w 0x16600184e6803f 0x73200dc01b0d79 0x3b410640618baa 0x1ec422440658012) (w 0x1f433b407f8622 0xc0d640ab8102 0x48e0ec83ae822f 0x108a0a9c1150e41)) (q (w 0x5340e6816d88ca 0x6861aa849c82df 0xd1a0d1c7c10689 0x6b6168871108ce) (w 0x14dc29d801506d5 0x80616887b2836b 0x1f6a106c6d506e6 0x18ac2db4245840a)))) (q (q (q (w 0x1d343ef42498b8a 0xb26216881484df 0xb4e0ea825b0a85 0x36c2cc806f07b5) (w 0xcf218dc5690a36 0x5c42af432b849e 0xd9404e82c0873f 0x88e11186208583)) (q (w 0xd961a48037044d 0x7321e6c2510679 0x6ac3da415582aa 0xcf413584b68843) (w 0x143c1d6426b8b32 0x1ebc210827c875b 0x17ba210c14b0392 0x10b63d78627040a))) (q (q (w 0xfa2116c22d08f9 0x129c19f43e9856a 0x103c183870288c7 0x17d41ea854688cf) (w 0xf5624181f70aba 0x1aa253c6750b8d 0x11fc2e3406b889a 0x1444248846e88ff)) (q (w 0xbec2b585390876 0x139e32c85c68923 0x1542da85e10b55 0x1446241846e8a1f) (w 0x38400945b586c6 0xb0606d82c08027 0x11e6293848508f1 0x9cc0fb81c10441)))))) (q (q (q (q (q (w 0x8861be85c68383 0x171a102c2050b8d 0x82c2e342098412 0x9ce23d85c68417) (w 0x171a1bec47d0b8d 0x18242e3440f881e 0x1056236841488f7 0xe2a23bc4770b8d)) (q (w 0xdcc2e3438b88da 0xdde1bb85c686e7 0xe121bdc37b0b8d 0x11b41c6438588da) (w 0xe0e1c185c6871b 0x171a1c0c3810b8d 0x8442e3420f841e 0x104e23684128423))) (q (q (w 0x171a23ec6990b8d 0x1a4c2e344858d9e 0x149e29385c68b9b 0x171a2eac46d0bf5) (w 0x15bc2e345d78bae 0x15ce2b985c68adf 0x1ab22edc6ab0b8d 0x11b437645e988da)) (q (w 0x17ee38385c68be3 0x171a2ffc46d0df9 0x14342e346038ed6 0x15462a885c68a1b) (w 0x171a251c4a30b8d 0x1ac42e346098f4e 0x17ce2f985c68c4b 0x171a32cc6f90b8d)))) (q (q (q (w 0x8542e346758f9e 0x117622e85c6842b 0x171a2d0c5a10b8d 0x4542e345878b0e) (w 0x1a4e3ed85c6822b 0x171a34cc7430b8d 0x6a42e346ab8fae 0x1ab6236871c8353)) (q (w 0x171a292c46d0a49 0x3fc2e346b18f26 0x137e26f85c681ff 0x171a266c4cd0b8d) (w 0x20ac2e341c7838e 0x1a5634a85c68d6f 0x171a1c4c46d0711 0x11b410b411d823a))) (q (q (w 0x1ae62368718842f 0xf9a05dc0bb0b8d 0x19342e343e788da 0x1e623680788c9b) (w 0x171a122c2450b8d 0x1acc2e3446d8cfa 0x54e0a985c68cfb 0x171a106c20d0b8d)) (q (w 0x1a3c2e346918d22 0x19c633885c68d1f 0x171a350c6a10b8d 0x8b42e3442d885a) (w 0x119e23385c6845b 0xa0223cc4790b8d 0x18aa140c6030e6a 0x88418c43f187e2))))) (q (q (q (q (w 0x78c0ef812e8b8f 0x180e0fb84b683bf 0x120c38b84ff0929 0x7660ec873089ff) (w 0x99214fc1ab053d 0x7b41be42658452 0x554194846a8c57 0x122a0aac355068a)) (q (w 0x18aa194c25109ee 0xe5c1c244f78902 0xe5e12882a8870b 0x124a315c7a50935) (w 0x14941c64493849a 0xd02292c33b023a 0xed21f4c3e90bda 0x15dc32983b581c2))) (q (q (w 0x95c15645ed8af6 0x1442798175037a 0x1f4c169831b03b6 0x17b42c0811d0816) (w 0x15fc18783110af6 0xbdc19d85710012 0x8320bac35b0092 0x17b212bc6b905fa)) (q (w 0x95c1208049050a 0x1cb41878037006a 0x46c17b835b02ea 0x1b840578349068e) (w 0x5d604980810766 0x15dc12bc3b50ba5 0x15ec2b1828704f6 0x163c093838e85a7)))) (q (q (q (w 0x49e2fb835b07b6 0x44412d804704dd 0x126c27c84c5055a 0x49c2c485ad0516) (w 0x11e08d828704f6 0xc4023811b0ac5 0x7440e7824105a6 0xc3c01b80350396)) (q (w 0x2041d986e10012 0x2bc08d81750b36 0x24c1ad834905ee 0xf1c1d540478e4a) (w 0x24c2de84fb0a26 0x49e30f804706b6 0x40a0bac2990ac5 0xd2401ac031006a))) (q (q (w 0xe7408987ed04b7 0x9be300868b070e 0x16ba120c2410d25 0x90212bc5bf04ae) (w 0xe3431881cf0822 0xdc1888081008e 0x19242c84241824e 0x18a41ed85c10b5a)) (q (w 0x14642c784c10c36 0x48402485ec84f7 0x9042cd827b006a 0xd6c04982f70622) (w 0xe7434580b704de 0x11c0938525070e 0x49c30083490102 0x48609086c0808f))))))) (q (q (q (q (q (q (w 0x24c1ad81230b79 0x11e02383b70576 0x1b2c24e84690ee9 0x68402380810172) (w 0x2e602380810172 0x95a093c3b70d85 0x46c1ad80930ece 0x1b2c04082f7016a)) (q (w 0x2e41db80470692 0x2b432f80088343 0x2e41db80810342 0x2e404085e68343) (w 0x9be1aa85648483 0x11c12080b50342 0xedc32f80b90102 0x2e41db86630172))) (q (q (w 0x2e41b881268343 0x89e1db8226824f 0x72a120c365039d 0x105429d81ad06ca) (w 0x55c1b2875e84f7 0x684023801504f6 0x5609380b9076e 0x55e08980350fd9)) (q (w 0x9ee32981210a31 0x96c2c781c10b5d 0xff413d81130b4a 0x9042cd85690966) (w 0x2040498003016a 0xedc2ea8399073a 0x2e400a81270766 0x175200ac0470342)))) (q (q (q (w 0x2e41d983b70ede 0x49c00a81a1016b 0x68409380b4802b 0x34c01b8216816b) (w 0x2d40c983490b32 0x17541ce8399002a 0xecc02380810126 0x5605c8127076e)) (q (w 0x12402888270649 0x9c08b859b0b2a 0x126c2cc84e504d2 0x1c4423b8284804f) (w 0xd24106803705da 0x51c01383fd068e 0x541b983b30126 0x9e02380b9076e))) (q (q (w 0x95a023c0c11005 0x9c1ad834905ee 0x2e41db81270126 0xdcc2f58604804f) (w 0x5601380b9002a 0xc1401887fb0571 0x541a340278bfa 0x9a00ac0b9076e)) (q (w 0x68411340278bd6 0x5605c8015024e 0xc601e880d020d 0x9ca01ec08f0201) (w 0xdba040c43d0812 0x48c1c880730c2a 0xa402982bf0cba 0x130c36840b58b32))))) (q (q (q (q (w 0x1b5400a88108173 0x1da42348646824f 0x68636b837c828f 0x70620787010cf9) (w 0x49c16887130681 0xe0c33b420d861a 0x1ac2ed422788da 0x60e22b818280d7)) (q (w 0x60e0c1813f025d 0x18720e0c1c108cd 0xd4a120c1270b96 0x3b400442578dce) (w 0x96e0a483130c96 0xb1c13dc3030571 0xab640281c68533 0x1743bc80110af1))) (q (q (w 0x5a40b5859b0b9a 0x182409787b5028a 0x3ec14d829d1002 0x3e607385f301f2) (w 0x1a02046c3750119 0x87207dc3f90732 0x13c411d85c90052 0x18ca0a2c4c509ca)) (q (w 0x1c420b5c28709be 0x1bc210ec12705e2 0x19f416542d38162 0x130c32742cb8572) (w 0x129c0a785d70852 0x53e37182d70782 0x1c1c086910a4d 0xdcc1dd42d7881e)))) (q (q (q (w 0x176a165c67d0596 0xb5c004803708aa 0x103c165862f029e 0xb2e0498292829f) (w 0x150c02881bf0289 0x12220a2c0a30936 0xb5e215841905be 0xf6c014832109f9)) (q (w 0xf141e182f907ae 0x124c19e42ed86c6 0xbe63dc878e85e3 0x157a17ec5eb0d99) (w 0x57413641bd837a 0x13e425a82ab0552 0xc1626f859a84db 0x1a02189c533085d))) (q (q (w 0xe042be43418152 0x3e607c869486a7 0xdbe26884f7096d 0x17a04bc583012d) (w 0xd6c09142e985d2 0xdd621a845a86e3 0x3a407787ed02e9 0xc3c146868703a2)) (q (w 0x16a427085b282eb 0x166c1b38556851b 0x7e411d417582ea 0x5d4346800883f3) (w 0xc3e11083e48477 0xdd21b3c1ed0111 0x1fc0c8812b0fc2 0xd3422a84c90c3a)))))) (q (q (q (q (q (w 0x129203fc3030566 0x158c2a1829704ba 0x4ae3e984f30e8e 0x222059c0b306d5) (w 0x103c10a4089870a 0x856111850a8323 0x88e3398617072d 0x166a181c66b0b35)) (q (w 0x1284052436b8c4e 0x2b400e822a814b 0x44c3f985d88457 0x1af4302801d0fda) (w 0x4bc16682f486eb 0x17c020803f0572 0x8ac06480cf0122 0x1814056801d06ea))) (q (q (w 0x33e08986bd0fda 0x8ae302801d0d79 0x7340e781691011 0x3240488358859b) (w 0x1fb411580cf0226 0x2b635e80ad0c0a 0x1814064c3c906b1 0x2b606786bd015a)) (q (w 0x33e1bf80e507c5 0x2b4067877f0011 0x107401c40cf8fda 0x7dc30287ed0076) (w 0xe605680090b5e 0x1694057861100bd 0x8c01d81130072 0x193430286bd0df6)))) (q (q (q (w 0x2407480cf02ea 0x159a01cc7ed015a 0x2a404586fb0bb2 0x1af406783f70072) (w 0xa7a01cc6050fda 0xec0908107011e 0x33c1ef83b8819f 0x8c02f805d05c6)) (q (w 0xc243c585d90572 0x1fb435e81130076 0x8c29f422b8c0a 0x3ca17ac3f70df6) (w 0x15f417a8105044a 0x8ac004808b06fe 0x1fb435e80ad0226 0x39400442258c0a))) (q (q (w 0x1fb401c822501d2 0xa3c2ae4039815a 0x8963ac859a81d3 0x8ae2fa82a30c05) (w 0xcfc28386290361 0xcc41ab838a8547 0x2217ac2b7065a 0x3ec31e80910242)) (q (w 0x2b408982f50572 0x1af405786050fda 0xcc318869681f7 0x53c07d80850012) (w 0x16bc1a582a30b8a 0xaec2db80390b7e 0x2bc17180ad05b6 0x3ee1d8835b0d7a))))) (q (q (q (q (w 0xe42df834b08c5 0x1e2151c2bb0b6e 0x107c12585ff0406 0xa8c2e2814f088a) (w 0x1a0c2ec8331065e 0x44c05780fb0776 0xb6c01c87ed0d7a 0x1af203cc2e3015a)) (q (w 0x4a064c6050192 0x120c239854b096a 0xeec0a7835b03ee 0x64414783d481f7) (w 0x1af407d80a9076e 0x169401c85bf0b5e 0x32417180ad05b6 0x118c2e2407980f2))) (q (q (w 0xe42df834b00f2 0xee203cc2bb0b6e 0x1e4411540fb86e6 0xef41dc80930732) (w 0x166a0fbc0fb0226 0x2440fb42038ec6 0x1af436d85a506b2 0x2430287ed0076)) (q (w 0x1e406485af015a 0x7dc05483bc83ef 0x1e635e80790192 0x1e603c83550c09) (w 0x326126879d0985 0x54c139881d0011 0x54e05684810906 0x54c24a87230915)))) (q (q (q (w 0x7b4064817903a2 0x188c30d828f0026 0x1e43e9854f0a9a 0x54e01c85bf0b5e) (w 0x7de2e2828f0c81 0x16fc2d7807f01c2 0xf2c1e482b90072 0x18a03fc1530b36)) (q (w 0x104089807f03ce 0x18141e583c90572 0x1af40a987ed00f2 0x54e24186ee80ff) (w 0xacc15b82db0ba9 0x113420980ad0da6 0x1fc3e9855b02a6 0x122a115c5af0072))) (q (q (w 0x7b40f985230192 0x1144248847106c2 0x5f42e2840b089e 0x1bfa064c4830a9a) (w 0x10a423581e703d2 0x1e411583c10912 0x113424186050826 0x153c2ad81530192)) (q (w 0x1fc2db85c30fa6 0x1af42d780390b7e 0x5f605484e68193 0xc2c0f9c4550671) (w 0x8ac0d885c48457 0xec2b4851b0bb2 0xba416d41b18c0a 0xf841ad81b1077a)))))))) (q (q (q (q (q (q (q (w 0x16bc07f80790226 0xec2db80390b7e 0x1fc35e817d0012 0x181406487ed015a) (w 0x17140f982b88363 0xd6c1b983db05f6 0x7ce2b4851b0b7e 0x8c0f980c30d75)) (q (w 0x40c01a80d300be 0x2401d81b1008e 0x2b408986050b6e 0xe407f87ed00f2) (w 0x1fc35e80c902fa 0x11e14f8062806b 0x3fa03fc03b005a 0x16bc193824101d2))) (q (q (w 0xd431f80390572 0xf2c2b340c987d6 0x10ec1c9840c82fb 0x146c27683a907b6) (w 0xce422685690a9a 0x11b42e2831d05f6 0x34c0348007082e 0x54a0d8c5b70b7e)) (q (w 0x54e226854d0c46 0x166c31085f50b49 0xa1c2d781b10f8a 0x42406980830e5e) (w 0xae406480410206 0xe408983a702fa 0xd431f80a900f2 0x3263f686050116)))) (q (q (q (w 0x49c07f83eb0ab9 0x16bc14780350072 0x200c06083ba8213 0x1fa060c0910716) (w 0x244065802d0452 0x44c05783bb0716 0x18143f680790072 0x42405680c90012)) (q (w 0x34c14385f480ff 0x44c0608103005a 0xec2d780790072 0x1fb405680c90012) (w 0x1fc2d281090c0a 0x3061d280fa80ff 0x10fc07dc1e70b35 0xae419c817d889a))) (q (q (w 0x8c411480cb0182 0x6ac2e2812f05f6 0x18c34c80210046 0x34c019828700be) (w 0x44c0818157005a 0xe42df85af00f2 0xec01a81270b6e 0x1fb405680c90012)) (q (w 0xb603f81090c0a 0xec03c8113008d 0x181405680c90012 0x11e3f6802d011e) (w 0x4bc15c81af0ed9 0x17c03180210046 0xb40478091008e 0x1814004803b0212))))) (q (q (q (q (w 0xe405681130fda 0x1cea016c0c900f2 0x11e30287ed0226 0x90407f83eb01d1) (w 0xd403c80470e36 0xec01c85af0796 0x1fb405680c90012 0x1c5a023c02d0c0a)) (q (w 0x33c20d407f87d6 0x44c2a6862300fe 0x5f203fc6050fda 0x1714069833905f6) (w 0x3fc0a7812102ae 0x18143f6803b0b7e 0x55c19c40c18b6e 0x33e30287ed0076))) (q (q (w 0x54c06780fd00fd 0x18c06180c50182 0x11c143820100be 0x16bc00482b90076) (w 0xf241e587ed0c0a 0x2b408980c9005a 0x1af401a80790072 0x8c2d08802805b)) (q (w 0x1a7c1a086fb0012 0x44c0758221061e 0x18143f686bd015a 0x3fc0834023805a) (w 0x44c07382fd0076 0x22c1a94035805a 0x2b4004847b01c6 0xe63f686bd005a)))) (q (q (q (w 0x4bc010835900bd 0x44c01a829d0536 0x181401d80230d7a 0xd601687ed0072) (w 0x2440c987d501fd 0xb401186bd006a 0xd630287ed0072 0xe401d881f0059)) (q (w 0x402023c6050fda 0xba031c08f0536 0x4bc010802f83d6 0x181401d8063030a) (w 0x1af43f6803901ce 0x25203cc113005a 0xc540b485eb0122 0x176010805f00ba))) (q (q (w 0x24401382c50571 0x41c080803101fe 0x11c02e812f053a 0xec01a806300f2) (w 0x44c011803901ce 0x18143f686bd005a 0x2407387f48047 0x44c01f829d0bc6)) (q (w 0x1fb435e802d015a 0x7ac03340278c0a 0x4bc01081130bb2 0x1fb430286bd004e) (w 0x1c10b80228063 0x8e01687ed01ce 0x4bc01180af09a5 0x44c35e8605004e)))))) (q (q (q (q (q (w 0x1fb407380630062 0xbc089802d0d7a 0x39c031812f0042 0x1fb435e802d0226) (w 0x342011c0270c0a 0x4bc01084ef02d2 0x2a404580630206 0x44c011800901c6)) (q (w 0x1fb435e802d015a 0x232011c0270c0a 0x8415c812f040e 0x38c054808b0ace) (w 0x10400485d90a7e 0x181401380230076 0x2b408986bd0fda 0x15541df4021805a))) (q (q (w 0xb541a74023877a 0x1d3a001c0030c8e 0x7842cd40278e96 0xbe0c0859a805b) (w 0x166a018c24d0679 0xa740e340358cce 0x8541664039855a 0x16fa01fc14b0a16)) (q (w 0x14b426b40478aa6 0x168a02ec429091e 0xb0a02fc5a9057a 0x120c27540638942) (w 0x169402384f080cf 0x1e62de85690966 0x1baa03fc1250049 0xe0c10880a701ca)))) (q (q (q (w 0x23e3a38748811b 0xfa048c1cb0b35 0x11c04ac5990126 0x16bc27085a48153) (w 0x2a4056c49b09f2 0x53c11f85508183 0x5bc16c40c3881e 0x10b421382e70186)) (q (w 0x1a5a061c40f0296 0x4f411c40c18182 0x130c250828f02f2 0x16940518053009e) (w 0x18a4160849b09ca 0x16f42b485150a9a 0xa3c1cf40c58042 0x79c062814b0392))) (q (q (w 0x38430284170372 0x16fc06085af0d2e 0x31604983328183 0x186c02d87370025) (w 0x88a064c5d30982 0x31406440cf851e 0xd12062c0e1051e 0x16f43f182f70a52)) (q (w 0x18a404980490526 0x326070854d01ea 0x3dc04a850f0b35 0x3242d740d18182) (w 0x2a606880a90b36 0x3262d584e10b3d 0x3d2068c4bb08b1 0x49c1e080d10596))))) (q (q (q (q (w 0x126c27c80c900f2 0xaaa03cc0c10152 0xffc1a340a989f2 0x1bdc145828881a3) (w 0x2fe17984a9017e 0x3162f080c50b35 0xa3c06288070679 0x4ba073c0c10b56)) (q (w 0x1c18882450352 0x10c42eb4007881e 0x8442b982b9058e 0x19f409380070012) (w 0x103c35a87290e02 0x31606285ae800f 0x1fa4353809300b5 0xd3438f85d906e6))) (q (q (w 0x1e42d781270c5a 0x4ba03cc0c501ce 0x39e1bd84790eca 0x1dec1a382c70572) (w 0x1b2428f80090e02 0x39c38f40f5881e 0x147c364800901ea 0x16a073c40f0ef6)) (q (w 0x16f42d282510146 0x16fc03c85af018a 0xf04098805c80b7 0x17609385370e22) (w 0x140430c83ef0dd1 0x10a42b084d50a9e 0x65c22b81e90f8e 0x32c1268261025e)))) (q (q (q (w 0x120c1e083c50786 0x22c06880a7086e 0x191c08987d50012 0x842de836306aa) (w 0x171203cc6bd04ce 0x166c14780790c82 0x16fc2d780e10f92 0x3042db87ed0c0a)) (q (w 0x7dc2cd407980b6 0x16bc0708007018b 0x1e430287c90b7e 0x1e060805b0b6e) (w 0x16bc023828f00cd 0x16942df80210b7a 0x3ca033c05b000e 0xa642b785730416))) (q (q (w 0x544297846d0116 0x103c07387d50012 0x55203cc3550c8e 0x314065c1e70cfe) (w 0xd5408986bd00f2 0x16bc07080070fda 0x181406085b700ce 0x32a003c05b0b7e)) (q (w 0x1f9401e405b86aa 0x77c019803b016e 0x7340ca8631007e 0x29c31040338296) (w 0x119435f86068077 0x73417c818d0012 0x52c030824d0c62 0x1a5a01ec5210936))))))) (q (q (q (q (q (q (w 0x1f243f5403f8f92 0x1a1404785ce80c3 0x126c27c806780a2 0xa3c0de85ce80f3) (w 0x1843e4859b00f2 0x188c27f403d807a 0x35427a839505c2 0x1384399832909c6)) (q (w 0x130c1478483019e 0xf4401e85af0b4a 0x1541b5403d800e 0x130c19e406183a2) (w 0x1542cd80c300f3 0x16dc2d7803d051e 0x17fc0418676807b 0x20e0a586210d5a))) (q (q (w 0x20c0a380ab0011 0x98c387408382ea 0xf400380830b36 0x16f405184528107) (w 0x16bc2d284c3041a 0x20e0418007007a 0xb2436482270011 0xf40ba8083081e)) (q (w 0x11b40c8403d800e 0x20e207847d06ee 0x1d5a047c25104d5 0xfc30240b787d6) (w 0x180a060c03d0b6e 0x30e2d284c30146 0x842d785bd0182 0xb1c1a140c1807a)))) (q (q (q (w 0x7e00e801e8197 0x177411d85f1002a 0x30418680cb0df6 0x1af40108113000e) (w 0x30601e86050fda 0xfd429383df00d5 0x1c32035c7ed07d6 0x99c3ca812f0a0a)) (q (w 0xb3c32240cf803a 0x33c04182b906b2 0x7420781c1060e 0x1ac36e85fb0012) (w 0x16bc35e8113000e 0xf401086050fda 0x109c2cd401d8182 0xfac07485ae807b))) (q (q (w 0xad429e85e880d7 0x3061db86ac8107 0xf8c31880370329 0x157a01bc0d30182) (w 0x16ec0bd828f00ce 0x19e3e984f300aa 0x254213814b006d 0x1ac20a80670b36)) (q (w 0xb6201bc01d000e 0x166c12684270d7e 0x1b1c21480670ac2 0x10543e9854f006e) (w 0x20a01bc01d0b5e 0x105400380370566 0x77201bc06b003a 0x1c143a3829104ba))))) (q (q (q (q (w 0x13cc02580550906 0x16bc2e787d30ab6 0x1f4c27980c9051a 0x16f201bc01d006e) (w 0x842d7804b8186 0x18142db803f00cf 0xb4c0044037806e 0x58201fc72902ea)) (q (w 0x14c406a83f3055e 0x131c13884cf0a06 0x125412e83230252 0x1c143a3855d0522) (w 0x24034828f0906 0x16bc01f85bd0b8a 0x10541e884170e52 0x126c27c800702ea))) (q (q (w 0xdc3e9855b0a9e 0x94402e403f803a 0xfc2d7804b0b4a 0xfe01b801d082a) (w 0xae40b9837906cd 0x40c16382870082 0x156c05b8347020a 0xcc053859b0fa6)) (q (w 0x17142d780210226 0x2407286bd0116 0x5d430283550c8e 0xdc00380670fda) (w 0x8b201bc03f003a 0x19941c182110076 0x5d402c842d0012 0x16dc03085ce8077)))) (q (q (q (w 0xcc416403f8b5e 0x44c01087ed0c0a 0x23a019c01d007e 0xcc056403f8146) (w 0x114424080808083 0x1a12025c1770522 0x7742528133026e 0xa3c306815b0096)) (q (w 0x1f4c2ad84f3023e 0x7bc0f6854d09da 0x12bc2e480a3096e 0x842de85af09f6) (w 0x12e2e284c30b4a 0xdc00e80330082 0x74c0bd826c8067 0xec14785cf0b36))) (q (q (w 0x171400382330936 0xdc01985af003a 0x6c04680088077 0xdc01d86bd0fda) (w 0xee003803302ea 0x944353809306dd 0x49c2d282210782 0x10401f85bc8083)) (q (w 0xec01985af0b4a 0xec0258007006e 0x16fa003c037003a 0x9740cf401d8492) (w 0x173c3a38497092a 0x16bc241828f0e0a 0x10dc3e984f30ab6 0xc7c1c985de8067)))))) (q (q (q (q (q (w 0x1d1c16b829102ba 0x14ac276833d0aba 0x11bc279854f0ab6 0x13ec2a6828f0b9e) (w 0x16bc2e184830fa6 0x1c01986350b8a 0xde09a860a8067 0x132a01dc045017d)) (q (w 0x18541b6403f840a 0x16bc14782f0808b 0xac052404b808e 0x13a42af825f00da) (w 0x16bc147870509c2 0x13cc0238599001a 0x7fa015c3a70fa6 0x172436880df0276))) (q (q (w 0x16b42ce84bb09e2 0x16601980070b62 0x13a42af809d09b5 0x138412e82190b32) (w 0x16414785cf0e0a 0x12cc25787470096 0x1f4c2b484fb09e6 0xae019802b0b7a)) (q (w 0xc6c1ed83ed0089 0x146c02782fb0802 0x362cc8569001a 0x116129821f046d) (w 0x1f740ff80370949 0x37c06d8045013e 0xbcc3a7812a806f 0x13cc3a3804d03ea)))) (q (q (q (w 0x97c19e404b8fa6 0x34c2c380af0b16 0x17605a85c280b3 0x7f42e881990251) (w 0x28400084a909ba 0x9642e7815d00ba 0x8cc2db828f067a 0x34c1e884b90003)) (q (w 0x15a02ec0d901ba 0x48c007803b0096 0xcec08787d309e6 0x11f4242835b0002) (w 0x34c1e8805d0822 0x1642de80d901ba 0xac0198007051e 0x1b426d40018b5e))) (q (q (w 0x13a42af815d04b2 0x8cc2e7833d0b32 0xcc2d78001051e 0xb1413d4001815a) (w 0x1a3c38f8023068a 0x284176400f8126 0x15b415f82c10db2 0x15a428d85150a12)) (q (w 0x6c01082dc8047 0x1f8c17b80230b6e 0x170c03385690a36 0x401085bd000e) (w 0x1262011c5bf008e 0xd72015c3a90a8a 0x14c027865d078a 0x842de83db021a))))) (q (q (q (q (w 0x48c1e286f28067 0xfb401983d30c6e 0x146c28a82c107de 0x842de82bf0ad2) (w 0xec015801c8077 0x16fc147855f02e2 0x15a428d87d30ab6 0xc84019403b8b6e)) (q (w 0x16f415f840105f6 0x66c28040338042 0x1204204849505ae 0x153c1ad837d08fe) (w 0x126c25a84fb0a56 0xac1f683ef086e 0x15a428d855f02e2 0x146c0d187d30ab6))) (q (q (w 0x1d64062402b8ad2 0x7b40b8802b00af 0xd5414780130abe 0x126c25a86050b7e) (w 0x1c01185c30076 0x4e00080470b5e 0xd7a00fc01f0011 0x14c1d7804f078a)) (q (w 0xc8c08682bf0cba 0x16f4241855d092a 0x14543e9855b0042 0xeb2011c5c30ad2) (w 0xebc02780750956 0x8c086851500a6 0x15a401085bd057e 0x8e14784e90b86)))) (q (q (q (w 0x18141aa870f00ad 0x157c0b880230b6e 0xf442d7810b051e 0x600380010026) (w 0xbba003c0b109cd 0x19dc34d811b00f6 0x39416382e50196 0x2ac18681130df6)) (q (w 0x4e402883248027 0x131427281110052 0xd6c3d581da8047 0xa627d854908ea) (w 0x166a015c18b0b35 0x5342cd403b8292 0x15e303859a808f 0x166a02cc1e50b35))) (q (q (w 0x6242cd405d839e 0x19e0a5859a80c3 0x166a034c1e30b35 0x58c2cd406b838a) (w 0x1ee39c859a80eb 0x166a040c1b902a1 0x1c242cd40838e2a 0x23e3ae859a811b)) (q (w 0x166a049c7750b35 0x5042cd40958c62 0x2963b2859a813b 0x166a055c13f0b35) (w 0x1cf42cd40ad8e7e 0x2c6325859a815f 0x166a05ac4610b35 0x71c2cd40b7884a)))))))))) (q (q (q (q (w 0x3060dc81a4817f 0x166a061c1b90d6d 0x1da42cd40c59062 0x33e0dc882e8193) (w 0x166a068c7e70b35 0x1abc2cd40d585d6 0x3763a0859a81b3 0x166a070c72b0b35)) (q (w 0x147c2cd40e58286 0x3a6220859a81cf 0x166a079c70b0b35 0x196c2cd40f58886) (w 0x3f62f7859a81ef 0x166a07fc1b90369 0x19c42cd4101822e 0x4160b7859a8207))) (q (q (w 0x166a083c7670b35 0x1cd42cd41098842 0x43e364859a821b 0x166a088c6130b35) (w 0xa042cd411782aa 0x47e0a3859a8237 0x166a090c1830b35 0xe42cd412984b6)) (q (w 0x4ae0b5859a8073 0x166a099c2cd0b35 0x842de405b80b6 0x4ee1e284fc826b) (w 0xfea09ec2870ac5 0x112c22382f7089a 0x4e009868c827f 0x4ba0a0c30d07cd)))) (q (q (q (w 0xaec091414382ca 0xa540ea87f0828f 0xaa42a182350472 0x126c27287d309e6) (w 0x52e25683128293 0x20a6c2690001 0x824000414f840e 0x54e14d800082a3)) (q (w 0x20aac1870001 0xac0004157831e 0x56e23d80008057 0x2077c0ef0001) (w 0x3ac00040ed81da 0x57613c800081d7 0x2071c0e30001 0xa0c000416184fa))) (w 0x59613f800082c7 0x7ea0b4c2850001 0x83c000416b829a 0x2df))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,186),(1,8634116677870652891271),(3,8486470661088258187378),(5,6491079259499060025380550817792010),(6,34458333872123555715743770),(7,8670938102373095981079),(8,963884132261617799),(9,71032915284523646211743777),(10,14161666199),(12,8597025012095827361942),(13,113811735502881),(14,1053962173397303322),(15,527426233476203905599208038538),(16,1761313),(17,1072090532207288853196399968278),(18,455612715245090992391564951686),(19,3357541635536950878214),(20,66194370739048437453832234),(21,15771983918),(22,11879686190),(23,102815948431406),(24,12415631392),(25,856755456439488124334826070042),(26,102815948292142),(27,421969078570217142447304209010064514973723),(28,6899838974626769027118),(29,100616522227758),(30,1040455772025577518),(31,824258247879999602),(32,8523382168583599997042),(33,100617126207534),(34,51509897286394392717062857665607286802),(35,127004801294382),(37,25840670883846),(43,1044962120431624238),(44,11879653422),(45,70729798219245426123612206),(46,11409866798),(47,70730204047590304023961654),(48,102815813951534),(49,30830486416546749686562822),(50,8080516178031825469574),(51,127005875298350),(52,97318121644078),(53,97318256042030),(58,11409891374),(60,12214304800),(61,8375664079362954682414),(63,455612715097517039801888538758),(64,8523413684433464639535),(65,71032730812578761746235438),(67,116010826260627),(68,4422102624257213091369524367876211),(70,968374537145081902),(71,113809856487470),(72,11812552750),(73,96767157788718),(74,127005875322926),(75,981884784795123772),(76,117659959230487),(78,96768365748270),(82,127008760995886),(84,238048294338592),(85,100616723832878),(86,6936818045460759494702),(87,129203019276334),(88,71031291808886434852552750),(89,118211393020039),(90,129207784005678),(91,8080381053548652224558),(92,1396215945881903154),(93,896319142465953906),(94,7718404188),(95,6936818037214422122542),(96,8633918497493259206703),(97,70729060223369592003510319),(98,1040455773166034990),(99,30789479956497),(100,127005405274158),(101,1040445326933696657),(102,65288746528713412862705809),(103,8633846428353745231919),(104,1044962121572474926),(106,6899911046514189877294),(108,71032730812568866141732910),(110,1058448728715903022),(112,1062978719843835950),(113,10537361555),(114,15503532078),(115,1058470171138678830),(116,127005002899502),(117,14698127515),(118,14698111123),(119,14698111115),(121,127005002620974),(122,986391134677852206),(123,6899906540716881657902),(124,842273747042017394),(125,11879456814),(126,12081045550),(127,8523413693780991590447),(128,1035930730847363118),(129,8523220006007638736942),(130,127008760717358),(131,1058448726903808046),(132,8523238035801391841326),(134,842267148361449518),(135,1040455772629164078),(136,12550774830),(138,134150553231474),(139,70729798219254223223267374),(140,393245),(141,6936818029516498550830),(142,102816619053134),(143,127007485648942),(144,8670879542385613029422),(145,47834259308566),(147,127008090284239),(148,71032730817071915744944174),(149,842246805248253998),(153,101716906524718),(154,704545),(157,26901809598238475948212230),(158,12683968544),(159,71032730596343301026758716),(160,71032472540147878844317811),(161,101716906573991),(162,34457595853725325345546272),(163,109407246106646),(164,282267860447734174876485074976),(165,472934040799256616),(166,59),(167,12148170899),(168,12148170866),(169,12685058205),(170,15772000427),(171,15771984011),(173,98415552807026),(174,12013887643),(175,270246766115504150),(176,12617924778),(177,103366039781530),(178,12617924762),(180,11946770586),(181,1378131176279400466),(182,127008761061542),(183,12282388594),(186,14698537099),(191,17531121683048928624328710),(208,995410979054829682),(211,102814740209757),(214,1040455773166624945),(217,130304812982440),(219,1058448728380383377),(225,26391433527334),(235,129207784399021),(236,517963990832963606),(237,58830449360938),(248,10134642746),(252,11437499269896189689875),(257,11141259310),(265,100617461899411),(270,1040455773166624969),(271,34456636623030742931537938),(274,11409694766),(286,8486488680436113793171),(298,986403230916870298),(299,71031328720404924974973062),(306,103916265455784),(307,1040432130579177617),(311,118211392708743),(313,134155586650226),(344,220457719136328),(363,13873563895874768879689),(383,1558304301049856011),(385,129205167063086),(386,6936818031165765992494),(395,981901830581215370),(396,8634062630277010899082),(397,50032745381907),(405,32989040082969),(410,1540279456911474758),(411,102816485187731),(414,4026990624),(434,1053962173465280683),(440,116004315774998),(443,120410819158130),(446,134154512908402),(448,118211661160562),(449,120410684416114),(452,579422134970316159343226077299),(459,175925887426592),(461,1103511116020621519),(465,986399382491603098),(486,4026982432),(492,1558296054712647706),(493,1558295504352788506),(494,203417369460786),(500,968390482010357899),(504,481935193209544730),(513,103366643605651),(514,1540294300318351379),(515,11806974655894640771104),(519,129208120270962),(521,15436898419),(522,15705333875),(540,126034796857422979273547858),(556,7718240312),(558,8338770595064497520754),(567,63779392733266),(579,16443449524),(589,432),(591,203417369329714),(593,124256894992498),(595,1058472919313989746),(599,3449143),(600,3481959),(604,129207314800794),(607,3383583),(609,1491001),(610,3547423),(614,846779546564911218),(620,13893156939),(626,3547447),(630,3416427),(632,1288077325875019802),(636,3547457),(637,420),(644,3514703),(646,1098981675721973874),(648,7718322258),(650,3514711),(651,134702725243050),(653,3514715),(660,14027448336),(666,13893181575),(668,3481963),(672,842273747645841542),(673,3758489632),(675,63779392602162),(676,3449203),(678,416),(683,1179695),(684,120410483581133),(686,7718273084),(689,4026925088),(691,65289410557456870878118033),(692,428),(693,424),(697,124259109585010),(715,3691380768),(716,2147696662),(723,8634112154473641828406),(730,63228496011351),(739,70730241089747271422132338),(740,1396163716999208998),(742,842273746773524594),(747,1058473471284658290),(753,56826413324833400894414988),(754,126456051392551),(761,846779546565165170),(764,13960339527),(770,1179681),(773,170427993702438),(775,16443408569),(780,3383643),(783,100615582834826),(786,1099002566443196530),(788,3416411),(789,47832514355238),(793,1278013),(794,128658296430691),(796,14631010331),(797,7600878292671192629274),(801,14631010397),(803,127007553347719),(808,102816753819802),(810,16443408573),(811,1918659564040838266886),(812,842274297670320242),(816,129207784136843),(820,8523413693231168536710),(822,986406529451647123),(823,990912328974688403),(826,1098993770350174322),(828,102816753819818),(829,127008761307337),(836,11812519982),(841,8338910223695174844530),(842,842273747041992818),(846,118211594494102),(848,8338910223695779127410),(849,124807925784691),(850,1058466323519627468),(851,1040449725517127830),(852,1445703312900284454),(853,990912327095312498),(856,124255217016946),(858,127008761110697),(862,1245217),(882,8080516178031825715357),(884,12765664863547799822362),(893,121510733349021),(896,129207784562893),(909,121510599155912),(911,14228791503),(919,1040449725315375251),(930,113261911916591),(931,21475270688),(936,102816485294234),(952,103366643761299),(953,1040448076048335047),(958,1630433364417462314),(960,842274846687944858),(962,990912328639144093),(966,963870386016690230),(971,1058472370632253579),(972,109412029908202684592807978),(973,981870491076845706),(976,842273747646120104),(977,8043694750228364476572),(982,968375087236792467),(984,114363102224523),(990,119860592730187),(994,1687599),(998,118207768879242),(1001,413),(1002,129206508986507),(1004,8634058125025498710151),(1010,103916131229862),(1012,12215058489),(1014,1277985),(1019,119857237680263),(1023,47832447057946),(1024,102814874558598),(1027,113261912113209),(1029,126457662455855),(1033,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561602,get4 s2561602 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561602 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2017c02f0001 0x9d4000406180c2 0x5de14e800082e7 0x20bcc2770001) (w 0x145c000417b8b9a 0x1ee03d800082fb 0x5fa0c0c7710001 0x20c000417f829a)) (q (w 0x60e28680008107 0x201ac0350001 0x194400041858f0a 0x62633c8000830f) (w 0x20c5c7a10001 0x1894000418d8806 0x6463d18000831f 0x20c9c5f30001))) (q (q (w 0x19d400041958cb2 0x66622e8000832f 0x20cdc3370001 0x6dc000419f8d56) (w 0x69640080008347 0x2056c0ad0001 0xc1400040b18162 0x6ae26680008353)) (q (w 0x205fc0bf0001 0x30c00040c18182 0x6be40980008187 0x20d8c6950001) (w 0x36400040d581aa 0x37606e800081b3 0x7c20dac6e50001 0x38400041b7829a)))) (q (q (q (w 0x6e6181800081c3 0x20dec4070001 0x47400041c18cde 0x3d607a8000823b) (w 0x207bc0f70001 0x69c00041c58f02 0x71e0eb8000834f 0x205dc0bb0001)) (q (w 0x40400040198032 0x19603280008203 0x20e4c6a10001 0x41c00040118022) (w 0x4260848000820f 0x20e5c7510001 0x444000410d821a 0x46e08d80008223))) (q (q (w 0x2094c1290001 0xe400041cd8a82 0x3e607c80008073 0x20e7c66d0001) (w 0x5340a2412b8256 0x75e12b8000828b 0x112000c5e30001 0x53401b4045829a)) (q (w 0x7760a6821e806f 0x522011c14d0045 0x1d40974149829a 0x1bc2d3847480eb) (w 0x1d20a6c09b00da 0x27201ac1cb006a 0x2cc008406980d2 0x1960ba80650023))))) (q (q (q (q (w 0x1d60b2828700f1 0x165a059c63300f1 0x3ac05941df83a2 0x18d4014407580ea) (w 0x7b401581710b8a 0x272014c07502ba 0x56c0a880bf01fa 0x1d40ae81730052)) (q (w 0x77c2d2402980c2 0x1812014c0290122 0x2760158075844a 0xdc2059c0fb022d) (w 0x2cc2db8319057e 0x170c07580b70146 0x27435e87ed0c0a 0x44401481350b4a))) (q (q (w 0x3dc20981288053 0x27601580dd0362 0x24083803b0485 0x62c0b082a10312) (w 0x3bc0768091005a 0xac05581b5013a 0x7140db80d48077 0xbc0ba80090d12)) (q (w 0x196014801100ca 0x74407d86050ac5 0x44056828700ca 0x10c08640658052) (w 0x21a04ec23d0087 0x1405682870062 0x18418c809d0712 0x18d41ee40318076)))) (q (q (q (w 0x1524018816903da 0x128a018c03b09f6 0x592043c16f0332 0xb402c818b027a) (w 0x1044043803103a2 0xd6c28840318076 0x170c05b840b0632 0x171435e87ed0c0a)) (q (w 0x104403280870062 0x242018c0290076 0xa401880ed0086 0x74408c85928053) (w 0xa601880eb0052 0x592018c7d90d11 0x1984041403b83da 0x16627c81bc8087))) (q (q (w 0x126a032c0b50105 0xac03a84c300b2 0x120c01d847080b3 0xc409581a50c6a) (w 0x165c143863303a2 0x15242d2810100f2 0x181402c802909f6 0xc602c81110166)) (q (w 0x28c14a80370019 0x6740bf8799008a 0x14e42cb8053009e 0x15ac261831b09ca) (w 0x171403c87bd0936 0x16942e185bf0b6e 0xde02c80310052 0x142428d810b0065)))))) (q (q (q (q (q (w 0x170c2df85b70ad2 0x16401880370b8a 0xd8c2de40318052 0x6cc32187ad027e) (w 0x6940b082870156 0x39c05881cd0012 0x38401580310022 0x19401485bf0826)) (q (w 0x482008c0290826 0x65c114860f062e 0x243cd8085048e 0x3e419d87f7015e) (w 0x4740b781b10326 0xc4014802b0022 0xfbc22780bc8023 0xda40b584dd0562))) (q (q (w 0x11bc23882d706c2 0x13e411984830e8e 0x12c43e9854f0936 0x170c27d85490ad6) (w 0xce31a85c50b7e 0x18d401985b50269 0xc401480110b7e 0x2432a81aa8067)) (q (w 0xcec2b9808d000e 0x4740b781c9031e 0xa400884110066 0x195413940078062) (w 0x1a4097401182e6 0x22014c02f021a 0x48a018c0ed01de 0x16fc2d283630146)))) (q (q (q (w 0xe0c18c40338b7a 0xee05c85a4806f 0x8740e7871b0381 0x9443544045824e) (w 0x1a24027c131072e 0x1ac0b64053850e 0x14c2d24059800e 0x43402280590b7a)) (q (w 0x1c0158415021e 0xac1688364808b 0x94431c815e80a7 0x66c02cc5a50146) (w 0xa1c01780e5025e 0x59402280530b7a 0x1054003810f021a 0x43c086814f0056))) (q (q (w 0xbc00380e5025e 0xe22022c02b082a 0x184003810d018a 0x19a2032c02b082a) (w 0xa1c2d28415009e 0x141bf85bd0056 0x184003831900ca 0x4ba022c02b008a)) (q (w 0x190c2ae404f81ca 0x17e02f859e80cb 0xa1c022815300c9 0x1054052812f02ca) (w 0x11601780070056 0x168c2c680d707e1 0x432032c5a90b3e 0x294097814f020a))))) (q (q (q (q (w 0x1140178007082a 0x66c09740458056 0x3ec06480e5021a 0xbc02287ed0c0a) (w 0x1642de4045800e 0x116022803480b3 0x1a61c181a1033d 0x49408a8025012d)) (q (w 0x99401c8231045e 0x394143802f025e 0x47c017802b0166 0x43408d815b00d2) (w 0x1840038045023e 0x11940a38056804b 0x16f42d280a300f6 0xd6c1bb810d0022))) (q (q (w 0x1c18c85c7006e 0x594015802500c2 0xf340324011808a 0xe40a9804e8073) (w 0x1c0b282870022 0x46012802f0056 0x1c0b980e5017d 0x16fc17d81da804b)) (q (w 0x128c2db80370812 0x18140a9805b0052 0x4408987ed0b8a 0xac030802502ca) (w 0x4601a804502e2 0x80c012c63b0b79 0x43402380c5021e 0x44069800701da)))) (q (q (q (w 0x16fa014c02b082a 0x13c426086290dd2 0x38c2de86430b4a 0x1c0878053021a) (w 0xac20a801101a6 0x190c00e40358052 0x31408680e3003b 0x105400880d3000e)) (q (w 0xde01a80290056 0xdc2de87ff00bd 0x440698029006a 0x32408640298056) (w 0x1fb430280e301f6 0xa600880070052 0x12fc279812b072d 0x1cbc2de85a509e2))) (q (q (w 0x44069811f021a 0x1ea01ac0070052 0xde08280d108ca 0x4340238203004a) (w 0xd400880d301da 0xdc0d44025800e 0x1c014801102f2 0x4b4101807e806f)) (q (w 0x121c20f860f079e 0x1a741dd83bf0742 0x1ac404280770306 0xdc3fb80f10f36) (w 0xa4008817900c2 0x18ea01bc025000e 0x34c0d480470406 0xa401a801102f2))))))) (q (q (q (q (q (q (w 0x7401b85bd000e 0x440698035004a 0x80c302401d8056 0x743f681a9008e) (w 0x4400381790052 0x1743518348803b 0xefa012c0d90322 0x22014c07d010a)) (q (w 0xd6003872f015e 0x1c01bc0f30349 0x11614380588073 0xc401a8039004a) (w 0x1c00e801101e6 0xc62328056804b 0x3b407780f30011 0x1c00e8011006b))) (q (q (w 0xa4351805c8073 0x10c0d280af01e2 0x16fc32186e88053 0x147414380a88087) (w 0x2bc07880430302 0xa42de81b903a2 0x9401c80d3034a 0x74079801d0022)) (q (w 0xd40034025800e 0xd600e80908053 0x1140c0808f01e1 0xa401a81ad034a) (w 0x1c00e801101e6 0x192014c025082a 0xd40e880370b2e 0x1c01280290072)))) (q (q (q (w 0x7403a801d0022 0x18641ec85be804b 0x3d40d382ab09e6 0xa1c1ad80850012) (w 0x5440be816106fa 0xd40e8802d025e 0x9400380e901a6 0x1a012c011003a)) (q (w 0x6943f6402981e6 0x4400e8029004a 0x6540c381328023 0x634004401d80ce) (w 0x4bc00c80170fca 0x105435a8423007a 0x19c015802f00c2 0x4404a80070022))) (q (q (w 0xc40494017800e 0x7408180090176 0x5bc0bd810900c2 0x1c0088067002e) (w 0x14404d804a800f 0x12bc09c82510472 0x52a008c00709f6 0x1164245801785c2)) (q (w 0x120c128839702b2 0x13cc2a78011025e 0x4620981c70fa6 0xe5c24580170919) (w 0x5e12884f30a9e 0x168c1a282f70635 0x1d1402584b906aa 0x44024857500a2))))) (q (q (q (q (w 0x5340254011800e 0x8e402884fb0a92 0x4e427d84af04a2 0x165c0ea80168033) (w 0x1c3e980190906 0xd1a008c0110b4a 0x94411c40198a52 0x4d42d280a30272)) (q (w 0x170c00384fb095e 0x5c40e540118022 0x9609c81c2803b 0x165c0ea87d3002d) (w 0x7e200bc0070906 0x7540e986570136 0x86c028804d0b2e 0x13ec25781390022))) (q (q (w 0x9200bc007002e 0x5c2d2401d803a 0x1c00e85c2802f 0x1722008c0110b4a) (w 0x4e427d84af054a 0x169409a80070b86 0x8e2008c011002e 0x762728017837e)) (q (w 0x9a012c055000d 0x1c424f40278e8e 0x1664028804b00e6 0x151a014c4fb0a92) (w 0x12a015c06d00de 0x1c014802b00a2 0x73406040298906 0x6ba015c00702ea)))) (q (q (q (w 0x1f14003402d8622 0x3ac06583a2805f 0xde400a801e8063 0x44c37d82b9030a) (w 0x1af43f6860502ea 0x840098140802b 0xf6a009c0eb0052 0x7e2b4851b09b2)) (q (w 0x5201ac1230576 0x4c18084150cf6 0x1fb401786050062 0x4dc03140138052) (w 0x7c2e480df01b6 0x139415d82df04a2 0x8424d803303b2 0x169405183630676))) (q (q (w 0xbc20b8007026a 0x7e01480130b7e 0x1f540048213025d 0xce35e87ed0346) (w 0x101419a80a10275 0x17e42b485150246 0xbfc21c83ed07de 0xd8c2b4854d0a36)) (q (w 0xcc2e28483026a 0x4c2df801f04ce 0xbc30283550c8e 0xd2009c0290d7a) (w 0x34c07585bf06c6 0x4d42d280110146 0xa400987ed005e 0x29c04585668023)))))) (q (q (q (q (q (w 0xac0a080150d4a 0x6941aa80210ab2 0x6c3f686050d7a 0x7e014802f0022) (w 0x22c09780890199 0x240e68153014e 0x6943cb81a303ae 0xac31a85b48057)) (q (w 0x4400d801f0b7e 0x843f686bd0026 0xa4302802f026a 0x44012811c8023) (w 0x6e011849a8027 0x93c19582970291 0x1c2c585a50bca 0x474020401f8022))) (q (q (w 0x8601780110676 0x1c16880c70031 0x2042b987728033 0xcec08e800702b6) (w 0x59c09740258022 0x1a4c2eb84a702a2 0x16012800505aa 0x12f4262804d0015)) (q (w 0x126c2c2878d09e6 0x16f404c81450fa6 0x4743f480070032 0x2e008802f0676) (w 0x1c24d801d0a85 0xcec08e801e8033 0x1af4017800b0022 0x15401185b88017)))) (q (q (q (w 0x7600380110936 0x170c008801b000d 0x11240ae837c8037 0x117c12a83770736) (w 0xc341a283510e3e 0x1200fc011005e 0xbc07f8701005a 0x44003840f038e)) (q (w 0x7743054005803e 0x754405801f8272 0xcf4257809b03a6 0x94427d801d0b2e) (w 0x1c3a28011000e 0x3c00c401d800a 0x1694008800b04a2 0x28c00d400f803a))) (q (q (w 0x1400785bd0b4a 0x130c315400f8026 0x169400380050bca 0x2a002c00f026a) (w 0xfc0a140198c3e 0x55400c817b048e 0x440b780f902ae 0x3c3f680050016)) (q (w 0x201c00b8596800b 0x3e27d84af00aa 0x842de82510289 0x662d28011000e) (w 0x16fc2db80270019 0x3c04f85970b8a 0x4400387d309e6 0x361d380050032))))) (q (q (q (q (w 0xe04004826f0aad 0xf241f487cd0d4e 0x1c006812705a2 0x512006c0110016) (w 0x1c00685bd0986 0x1a006c5a50022 0x170c2578011003e 0x74c0ea80170136)) (q (w 0x13cc1288597072e 0x1c27d84af0fa6 0x3600985a5001a 0xc0400a85350185) (w 0x1542db81750062 0x3ac12885c90bca 0x12bc00887ed0c0a 0x1694002800709f6))) (q (q (w 0x22007c00d026a 0x58c06787b10002 0x11aa000c00b000e 0x6ec20484330efa) (w 0xa9c251812f03a2 0x4143817702a6 0xbc0018355034a 0xec2e481ed0bca)) (q (w 0x13cc257800f04a2 0x15343e984fb09da 0x171400887ed0226 0x169400280070c0a) (w 0x472000c00d026a 0x44003800100aa 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  intro h7 h31 h32 h48 h55 h56 h59 h61 h62 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u120 := (R (R (R Z4137 u48 48) u56 56) u112 112)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have good : Claims4 f s2561602 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1262,(R u63 Z2396 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z2965,(R u65 Z447 65)⟩,⟨Z718,Z1880,Z3637,Z718⟩,⟨Z1051,Z2106,Z3913,Z1051⟩⟩,⟨⟨Z184,(R u18 Z1305 18),(R (R Z2641 u119 119) u123 123),Z184⟩,⟨(R u15 Z530 15),(R (R Z1552 u96 96) u126 126),Z3319,(R u15 Z530 15)⟩,⟨Z814,(R u34 Z1916 34),Z3747,Z814⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z4039,(R u18 Z1094 18)⟩⟩,⟨⟨Z288,Z1381,(R (R Z2726 u55 55) u61 61),Z288⟩,⟨Z593,Z1764,Z3462,Z593⟩,⟨Z949,(R (R Z2005 u111 111) u119 119),Z3823,Z949⟩,⟨(R u7 Z1141 7),Z2223,Z4128,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z402 u71 71),Z1423,(R u128 (R u120 Z2900 120) 128),(R Z402 u71 71)⟩,⟨(R u15 Z634 15),(R u34 Z1813 34),Z3572,(R u15 Z634 15)⟩,⟨(R u18 Z985 18),Z2070,Z3879,(R u18 Z985 18)⟩,⟨(R u120 Z1212 120),(R (R Z2323 u111 111) u125 125),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1268,Z2488,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z455,(R u32 Z1501 32),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z455⟩,⟨Z723,Z1887,Z3686,Z723⟩,⟨Z1063,(R Z2114 u97 97),Z3930,Z1063⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u82 Z1325 82),Z2647,(R u7 (R u1 Z205 1) 7)⟩,⟨Z542,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3325,Z542⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1937 98),Z3784,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R Z2191 u59 59),Z4045,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R (R Z1392 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),(R u15 (R u7 Z308 7) 15)⟩,⟨Z613,Z1779,Z3489,Z613⟩,⟨Z960,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3837,Z960⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z406,Z1447,(R u128 (R u120 Z2905 120) 128),Z406⟩,⟨Z653,(R u98 Z1829 98),Z3591,Z653⟩,⟨(R u82 Z1007 82),Z2083,Z3883,(R u82 Z1007 82)⟩,⟨(R u120 Z1224 120),(R (R Z2328 u111 111) u125 125),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1277,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z116 65)⟩,⟨Z498,(R u62 Z1509 62),(R u62 Z3194 62),Z498⟩,⟨(R (R u15 Z747 15) u31 31),Z1894,Z3718,(R (R u15 Z747 15) u31 31)⟩,⟨(R Z1070 u81 81),(R u34 Z2119 34),Z3951,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1332 82),(R u120 Z2679 120),(R u65 Z227 65)⟩,⟨Z554,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3335,Z554⟩,⟨Z917,(R u98 Z1944 98),Z3794,Z917⟩,⟨(R u82 Z1119 82),Z2198,Z4059,(R u82 Z1119 82)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u60 (R u32 Z1401 32) 60),(R u62 Z2762 62),(R u15 (R u7 Z317 7) 15)⟩,⟨Z617,Z1789,Z3496,Z617⟩,⟨(R Z964 u81 81),(R u120 Z2043 120),Z3859,(R Z964 u81 81)⟩,⟨Z1182,Z2276,Z1182,Z1182⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1471 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),(R u1 Z423 1)⟩,⟨(R Z666 u79 79),(R u98 Z1839 98),Z3613,(R Z666 u79 79)⟩,⟨Z1023,Z2091,Z3895,Z1023⟩,⟨Z1239,(R u62 Z2339 62),Z1239,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1286 u81 81),(R (R Z2615 u55 55) u59 59),(R u65 Z130 65)⟩,⟨(R u15 Z519 15),(R u62 (R u32 Z1516 32) 62),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u15 Z519 15)⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z1901 u97 97),Z3735,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z4024,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1366 u31 31) u59 59),Z2706,(R Z244 u71 71)⟩,⟨(R Z564 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3385,(R Z564 u79 79)⟩,⟨Z935,Z1955,Z3806,Z935⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),Z4108,Z1129⟩⟩,⟨⟨Z395,(R u60 (R u32 Z1407 32) 60),Z2789,Z395⟩,⟨(R u15 Z630 15),(R Z1794 u97 97),Z3546,(R u15 Z630 15)⟩,⟨Z970,(R u120 Z2056 120),Z3868,Z970⟩,⟨(R u32 Z1196 32),(R Z2299 u61 61),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z440 65),Z1490,(R (R Z2959 u123 123) u125 125),(R u65 Z440 65)⟩,⟨Z700,Z1854,Z3619,Z700⟩,⟨Z1037,Z2097,Z3906,Z1037⟩,⟨Z1251,(R (R Z2376 u112 112) u126 126),Z1251,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1264,(R u63 (R u15 Z2398 15) 63),(R u65 Z24 65)⟩,⟨(R u65 Z449 65),(R Z1498 u125 125),(R u62 (R u60 Z2966 60) 62),(R u65 Z449 65)⟩,⟨Z719,Z1881,Z3639,Z719⟩,⟨Z1053,Z2109,Z3918,Z1053⟩⟩,⟨⟨Z185,(R u82 Z1316 82),(R (R Z2642 u119 119) u123 123),Z185⟩,⟨(R u15 Z531 15),(R u32 Z1618 32),Z3321,(R u15 Z531 15)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z1922 34),Z3756,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z4040,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1388 u95 95),Z2745,(R Z298 u66 66)⟩,⟨Z600,(R Z1769 u33 33),Z3465,Z600⟩,⟨Z950,(R (R Z2006 u71 71) u111 111),Z3830,Z950⟩,⟨(R (R Z1151 u31 31) u55 55),(R u60 Z2226 60),(R (R Z4135 u48 48) u112 112),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z403 u71 71),Z1428,(R u128 (R u120 Z2902 120) 128),(R Z403 u71 71)⟩,⟨Z650,(R u98 Z1826 98),Z3575,Z650⟩,⟨(R u82 Z997 82),Z2076,Z3880,(R u82 Z997 82)⟩,⟨Z1214,(R Z2324 u111 111),Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1271,Z2499,(R u7 (R u1 Z89 1) 7)⟩,⟨Z486,(R u32 Z1502 32),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z486⟩,⟨(R u15 (R u7 Z726 7) 15),Z1888,Z3697,(R u15 (R u7 Z726 7) 15)⟩,⟨Z1064,(R Z2115 u97 97),(R (R Z3931 u48 48) u112 112),Z1064⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u82 Z1328 82),(R u60 Z2655 60),(R u7 (R u1 Z206 1) 7)⟩,⟨Z546,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3327,Z546⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3787,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R Z2193 u59 59),Z4053,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R (R Z1393 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),(R u15 (R u7 Z309 7) 15)⟩,⟨Z614,Z1780,Z3491,Z614⟩,⟨Z961,Z2011,Z3841,Z961⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2258,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z1453,(R u120 (R Z2908 u119 119) 120),(R u1 Z411 1)⟩,⟨Z654,(R u98 Z1836 98),Z3593,Z654⟩,⟨(R u82 Z1010 82),(R Z2086 u33 33),Z3884,(R u82 Z1010 82)⟩,⟨(R u120 Z1227 120),Z2329,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1280,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z118 65)⟩,⟨Z512,(R u62 Z1510 62),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z512⟩,⟨Z777,Z1898,Z3719,Z777⟩,⟨(R Z1072 u81 81),(R u34 Z2122 34),(R (R Z3952 u48 48) u112 112),(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R u120 Z2680 120),(R u65 Z237 65)⟩,⟨Z558,(R u98 Z1735 98),Z3337,Z558⟩,⟨Z922,(R u98 Z1948 98),Z3800,Z922⟩,⟨(R u82 Z1120 82),Z2200,Z4060,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R u60 Z1403 60),(R (R Z2776 u50 50) u56 56),(R u15 (R u7 Z318 7) 15)⟩,⟨Z618,Z1790,Z3500,Z618⟩,⟨(R Z966 u81 81),Z2044,Z3860,(R Z966 u81 81)⟩,⟨(R u32 Z1184 32),Z2281,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),(R u1 Z424 1)⟩,⟨(R Z667 u79 79),(R u98 Z1840 98),Z3614,(R Z667 u79 79)⟩,⟨Z1025,Z2093,Z3900,Z1025⟩,⟨Z1242,(R Z2351 u48 48),Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1288,(R (R Z2620 u55 55) u59 59),(R Z139 u71 71)⟩,⟨(R u15 Z524 15),Z1532,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u15 Z524 15)⟩,⟨(R u15 Z782 15),(R Z1903 u97 97),Z3739,(R u15 Z782 15)⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),(R (R Z4025 u48 48) u112 112),(R u18 Z1083 18)⟩⟩,⟨⟨Z275,(R (R Z1367 u31 31) u59 59),(R (R Z2721 u55 55) u61 61),Z275⟩,⟨Z565,Z1746,Z3424,Z565⟩,⟨Z937,Z1958,Z3809,Z937⟩,⟨Z1130,(R (R Z2219 u111 111) u123 123),Z4109,Z1130⟩⟩,⟨⟨Z399,(R u32 Z1411 32),(R u120 Z2795 120),Z399⟩,⟨(R u15 Z631 15),(R Z1795 u97 97),Z3553,(R u15 Z631 15)⟩,⟨(R u18 Z971 18),Z2064,Z3873,(R u18 Z971 18)⟩,⟨(R u32 Z1199 32),(R Z2300 u61 61),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1494 u95 95),(R (R Z2960 u123 123) u125 125),(R u65 Z441 65)⟩,⟨Z705,Z1866,Z3620,Z705⟩,⟨Z1038,Z2100,Z3908,Z1038⟩,⟨(R Z1256 u17 17),(R (R Z2378 u112 112) u126 126),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1265,(R u63 (R u15 Z2401 15) 63),(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R (R Z1499 u95 95) u125 125),Z3001,(R u65 Z450 65)⟩,⟨Z720,Z1882,Z3644,Z720⟩,⟨Z1057,(R Z2111 u97 97),Z3923,Z1057⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1319 82),(R (R Z2645 u119 119) u123 123),(R Z190 u66 66)⟩,⟨Z536,(R u32 Z1623 32),Z3323,Z536⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1932 98),Z3763,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1107 82),Z2166,(R (R Z4041 u48 48) u112 112),(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),(R (R Z1389 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R u15 (R u7 Z302 7) 15)⟩,⟨Z606,Z1777,Z3467,Z606⟩,⟨Z951,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3833,Z951⟩,⟨Z1156,(R u60 Z2231 60),(R (R Z4136 u48 48) u112 112),Z1156⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1442 u96 96) u124 124),(R u128 (R u120 Z2903 120) 128),(R Z404 u71 71)⟩,⟨Z651,(R u98 Z1827 98),Z3579,Z651⟩,⟨(R u82 Z998 82),Z2077,Z3881,(R u82 Z998 82)⟩,⟨(R u120 Z1215 120),(R (R Z2325 u111 111) u125 125),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1273,(R (R (R Z2512 u17 17) u33 33) u50 50),(R u7 (R u1 Z99 1) 7)⟩,⟨Z489,(R u32 Z1503 32),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z489⟩,⟨(R u15 (R u7 Z729 7) 15),Z1892,Z3704,(R u15 (R u7 Z729 7) 15)⟩,⟨Z1065,(R Z2116 u97 97),Z3944,Z1065⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1329 82),(R u60 Z2656 60),(R u65 Z225 65)⟩,⟨Z547,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3328,Z547⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z3789,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),(R Z2195 u59 59),Z4055,(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1394,Z2753,(R u15 (R u7 Z314 7) 15)⟩,⟨Z615,Z1781,Z3493,Z615⟩,⟨Z962,(R u120 Z2040 120),Z3854,Z962⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2270 u112 112) u124 124),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1469 u31 31) u61 61),Z2912,(R u1 Z420 1)⟩,⟨Z663,(R u98 Z1837 98),Z3594,Z663⟩,⟨(R u82 Z1011 82),(R Z2088 u33 33),Z3885,(R u82 Z1011 82)⟩,⟨Z1235,(R u62 Z2335 62),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1282 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u65 Z128 65)⟩,⟨(R u15 Z513 15),(R u62 (R u32 Z1513 32) 62),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u15 Z513 15)⟩,⟨(R u15 Z778 15),(R Z1899 u97 97),Z3722,(R u15 Z778 15)⟩,⟨(R Z1074 u81 81),(R u34 Z2128 34),Z4017,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u31 31) u59 59),(R (R Z2697 u114 114) u124 124),(R u65 Z238 65)⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),Z3339,(R Z559 u79 79)⟩,⟨Z926,(R u98 Z1949 98),Z3803,Z926⟩,⟨(R u82 Z1121 82),Z2205,Z4104,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R u60 Z1404 60),(R u120 Z2782 120),(R u15 (R u7 Z320 7) 15)⟩,⟨(R u15 Z621 15),Z1791,Z3524,(R u15 Z621 15)⟩,⟨(R Z967 u81 81),(R u120 Z2047 120),Z3861,(R Z967 u81 81)⟩,⟨(R u32 Z1187 32),Z2283,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z426 1),Z1478,(R (R Z2938 u59 59) u61 61),(R u1 Z426 1)⟩,⟨(R Z668 u79 79),Z1850,Z3615,(R Z668 u79 79)⟩,⟨Z1027,Z2094,Z3901,Z1027⟩,⟨Z1247,Z2362,Z1247,Z1247⟩⟩⟩,⟨⟨⟨Z172,(R u18 Z1290 18),Z2630,Z172⟩,⟨(R u15 Z525 15),Z1534,Z3317,(R u15 Z525 15)⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z1904 u97 97),Z3741,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z4034,(R u18 Z1087 18)⟩⟩,⟨⟨Z282,Z1369,(R (R Z2722 u55 55) u61 61),Z282⟩,⟨Z588,Z1751,Z3432,Z588⟩,⟨(R Z940 u17 17),(R u7 Z1971 7),Z3813,(R Z940 u17 17)⟩,⟨(R u7 Z1132 7),(R (R Z2221 u111 111) u123 123),(R (R Z4115 u48 48) u112 112),(R u7 Z1132 7)⟩⟩,⟨⟨(R Z400 u71 71),(R u60 (R u32 Z1412 32) 60),(R (R Z2804 u114 114) u126 126),(R Z400 u71 71)⟩,⟨(R u15 Z632 15),(R Z1796 u97 97),Z3559,(R u15 Z632 15)⟩,⟨(R u18 Z981 18),Z2065,Z3874,(R u18 Z981 18)⟩,⟨(R Z1205 u56 56),(R Z2302 u61 61),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R u65 Z443 65)⟩,⟨Z707,Z1867,Z3632,Z707⟩,⟨Z1039,Z2102,(R (R Z3909 u48 48) u112 112),Z1039⟩,⟨(R Z1259 u17 17),(R (R Z2379 u112 112) u126 126),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1267,(R u63 (R u15 Z2402 15) 63),(R u65 Z28 65)⟩,⟨(R u65 Z452 65),Z1500,(R (R (R Z3017 u114 114) u124 124) u126 126),(R u65 Z452 65)⟩,⟨Z721,Z1886,Z3682,Z721⟩,⟨Z1058,(R Z2112 u97 97),Z3929,Z1058⟩⟩,⟨⟨Z194,(R u82 Z1323 82),(R (R Z2646 u119 119) u123 123),Z194⟩,⟨Z541,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3324,Z541⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1936 98),Z3773,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1108 82),Z2170,Z4044,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),(R (R Z1390 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),(R u15 (R u7 Z305 7) 15)⟩,⟨Z612,Z1778,Z3488,Z612⟩,⟨Z952,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3835,Z952⟩,⟨(R (R Z1176 u71 71) u95 95),(R u60 Z2233 60),(R (R Z4138 u48 48) u112 112),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z405,(R (R Z1446 u96 96) u124 124),(R u120 Z2904 120),Z405⟩,⟨Z652,(R u98 Z1828 98),Z3589,Z652⟩,⟨(R u82 Z1000 82),Z2080,Z3882,(R u82 Z1000 82)⟩,⟨(R u120 Z1218 120),(R (R Z2326 u111 111) u125 125),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1274,Z2525,(R u7 (R u1 Z101 1) 7)⟩,⟨Z497,(R u62 (R u32 Z1504 32) 62),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z497⟩,⟨(R u15 (R u7 Z735 7) 15),Z1893,Z3706,(R u15 (R u7 Z735 7) 15)⟩,⟨Z1069,Z2117,Z3945,Z1069⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1331 82),(R (R Z2670 u50 50) u56 56),(R u65 Z226 65)⟩,⟨Z548,(R u34 Z1720 34),Z3333,Z548⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1943 98),Z3792,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1115 82),(R Z2196 u59 59),(R (R Z4056 u48 48) u112 112),(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),(R u32 Z1400 32),(R u62 Z2761 62),(R u15 (R u7 Z315 7) 15)⟩,⟨Z616,Z1782,Z3495,Z616⟩,⟨Z963,Z2041,Z3858,Z963⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2275 u112 112) u124 124),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1470 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),(R u1 Z421 1)⟩,⟨Z664,(R u98 Z1838 98),Z3596,Z664⟩,⟨Z1021,(R Z2089 u33 33),Z3886,Z1021⟩,⟨Z1236,(R u62 Z2337 62),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1285 u81 81),Z2594,(R u65 Z129 65)⟩,⟨(R u15 Z518 15),(R u62 (R u32 Z1515 32) 62),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u15 Z518 15)⟩,⟨(R u15 Z779 15),(R Z1900 u97 97),Z3733,(R u15 Z779 15)⟩,⟨Z1076,(R u98 Z2145 98),Z4022,Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u59 59),Z2700,(R u65 Z239 65)⟩,⟨(R Z560 u79 79),(R u98 Z1739 98),Z3341,(R Z560 u79 79)⟩,⟨Z934,(R u98 Z1950 98),Z3805,Z934⟩,⟨Z1126,Z2211,(R (R Z4105 u48 48) u112 112),Z1126⟩⟩,⟨⟨(R u7 Z323 7),(R u32 Z1406 32),(R u120 Z2783 120),(R u7 Z323 7)⟩,⟨(R u15 Z622 15),Z1792,Z3543,(R u15 Z622 15)⟩,⟨(R Z969 u81 81),(R u120 Z2053 120),Z3866,(R Z969 u81 81)⟩,⟨(R u32 Z1190 32),(R Z2297 u61 61),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z437 65),Z1481,Z2958,(R u65 Z437 65)⟩,⟨(R Z670 u79 79),Z1852,Z3616,(R Z670 u79 79)⟩,⟨Z1032,Z2096,Z3902,Z1032⟩,⟨Z1248,Z2364,Z1248,Z1248⟩⟩⟩,⟨⟨⟨Z175,(R u18 Z1293 18),Z2636,Z175⟩,⟨(R u15 Z529 15),(R (R Z1548 u96 96) u126 126),Z3318,(R u15 Z529 15)⟩,⟨(R u32 (R u15 Z785 15) 32),(R u34 Z1910 34),Z3745,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z4038,(R u18 Z1089 18)⟩⟩,⟨⟨Z287,Z1370,(R (R Z2724 u55 55) u61 61),Z287⟩,⟨Z590,Z1763,Z3460,Z590⟩,⟨Z948,(R Z1979 u55 55),Z3816,Z948⟩,⟨(R u7 Z1135 7),(R (R Z2222 u111 111) u123 123),(R (R Z4124 u48 48) u112 112),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z401 u71 71),(R u60 (R u32 Z1413 32) 60),(R u128 (R u120 Z2899 120) 128),(R Z401 u71 71)⟩,⟨(R u15 Z633 15),(R u34 Z1801 34),Z3560,(R u15 Z633 15)⟩,⟨(R u18 Z982 18),Z2067,Z3875,(R u18 Z982 18)⟩,⟨Z1211,Z2307,Z1211,Z1211⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R u65 Z446 65)⟩,⟨Z713,Z1872,Z3635,Z713⟩,⟨(R Z1044 u17 17),Z2103,Z3912,(R Z1044 u17 17)⟩,⟨(R Z1260 u17 17),(R u63 Z2394 63),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
