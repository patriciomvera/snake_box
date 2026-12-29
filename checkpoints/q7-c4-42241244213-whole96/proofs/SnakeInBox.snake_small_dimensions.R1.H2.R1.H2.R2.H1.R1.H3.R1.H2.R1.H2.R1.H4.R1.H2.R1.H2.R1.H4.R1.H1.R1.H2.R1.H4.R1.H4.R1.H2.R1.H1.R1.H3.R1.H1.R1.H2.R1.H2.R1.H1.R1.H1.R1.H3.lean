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
private def s2561602 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 128657222615126) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1466419) (lf 14832836821) (lf 3260709)) (node (lf 47832447000599) (lf 136901614297269) (lf 6241869853) (lf 3539287)) (node (lf 2214846493) (lf 56630687948871) (lf 66527500754985) (lf 113259361976336)) (node (lf 15637881001) (lf 15906513101) (lf 112434528969722038816768052) (lf 1876003))) (node (node (node (lf 1400987) (lf 1966309) (lf 1400987) (lf 1400987)) (lf 133053122248883) (lf 118211661586583) (lf 3277107)) (node (lf 84628054252200188107210760) (lf 103916399648923) (lf 6376087639) (lf 3342691)) (node (lf 352291) (lf 5973286983) (lf 1630362445917470762) (lf 10201096216)) (node (lf 12550791339) (lf 1712209) (lf 16712114361) (lf 16107552814))) (node (node (lf 5301985287) (lf 16443187381) (lf 66526426767385) (lf 3408193)) (node (lf 32437673615379) (lf 499757) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 132507057873101) (lf 10469531676)) (node (lf 15906250925) (lf 1728595) (lf 3195139) (lf 113262180548666))) (node (node (lf 3422740499) (lf 101167352037526) (lf 12765570287955625000986) (lf 3244363)) (node (lf 121508719730843) (lf 680003) (lf 1892455) (lf 3539325)) (node (lf 3288670247) (lf 14698537163) (lf 1666395641519816786) (lf 13825064990)) (node (lf 1450033) (lf 133055538430163) (lf 3277079) (lf 1966147)))) (node (node (node (node (lf 319495) (lf 14630559834) (lf 319495) (lf 319495)) (lf 32439284424723) (lf 16443416725) (lf 3260711)) (node (lf 47830836371463) (lf 136901614280857) (lf 6241755165) (lf 3440987)) (node (lf 2214846481) (lf 98530627489893313900199942) (lf 132506789404841) (lf 15369109520)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 1103514964915290292) (lf 16241279011))) (node (node (node (lf 10537279629) (lf 16644874360) (lf 10537279629) (lf 10537279629)) (lf 4094074931) (lf 118211594469526) (lf 3408183)) (node (lf 119307817394327) (lf 103366643826842) (lf 6376054815) (lf 3211625)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 130307900334251) (lf 10201374744)) (node (lf 1053944579064430763) (lf 5436448785) (lf 7852630077) (lf 12214362166))) (node (node (lf 5436088337) (lf 31339772796951) (lf 136903762043081) (lf 3547567)) (node (lf 10404224882845128286226) (lf 103916332548268) (lf 128658297356515) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 1080994217999302828) (lf 10469810204)) (node (lf 8707709976289488486540) (lf 50033618214931) (lf 3293443) (lf 15369453626))) (node (node (lf 5570453523) (lf 3825655849) (lf 121510733373595) (lf 3457359)) (node (lf 6936696433977169445004) (lf 696397) (lf 1612345848116297766) (lf 3441023)) (node (lf 3825606697) (lf 1679437) (lf 134706483716275) (lf 1875998)) (node (lf 3288702993) (lf 6241820755) (lf 3244315) (lf 119860592590926)))) (node (node (node (node (lf 4765048839) (lf 16107913306) (lf 4765048839) (lf 4765048839)) (lf 92484965266054652776169490) (lf 48934106587159) (lf 3326251)) (node (lf 84023517546404981246148614) (lf 33539064487963) (lf 121510666338508) (lf 3408225)) (node (lf 2214797329) (lf 127007486189767) (lf 9150634525732254580904) (lf 133050571571216)) (node (lf 10994736874783114616866) (lf 5436465223) (lf 66528306077753) (lf 11677491246))) (node (node (node (lf 112710479126669) (lf 16108044394) (lf 112710479126669) (lf 112710479126669)) (lf 7852204085) (lf 8120901719) (lf 3211577)) (node (lf 7969822190145161576596) (lf 1548349) (lf 6241787937) (lf 3457387)) (node (lf 1482925) (lf 14564270279) (lf 1062978719843958954) (lf 16107372568)) (node (lf 4094042157) (lf 114912858316945) (lf 208914994790460) (lf 12214640694))) (node (node (lf 936836693155217544) (lf 1396146674501730326) (lf 136903761928345) (lf 3260741)) (node (lf 120409073885339) (lf 4094042145) (lf 827491) (lf 3449251)) (node (lf 127005338443943) (lf 12175328519691929477186) (lf 132507057660081) (lf 16107405340)) (node (lf 3288719399) (lf 102158438002440724053245970) (lf 3482023) (lf 133053390143546))) (node (node (lf 117110136316053) (lf 66524279136281) (lf 120960977551514) (lf 3162451)) (node (lf 8117414155484147122316) (lf 1876169) (lf 128108608413863) (lf 83572547584016)) (node (lf 11879653543) (lf 7315529805) (lf 134156727763122) (lf 16241279006)) (node (lf 132503030849709) (lf 5973385237) (lf 3359007) (lf 128656685744206)))) (node (node (node (node (lf 109962438312073) (lf 15436914790) (lf 109962438312073) (lf 109962438312073)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3178801)) (node (lf 14362787991) (lf 1414163272302936090) (lf 778331) (lf 3539297)) (node (lf 10805805208) (lf 126457663258823) (lf 59930565173291) (lf 10200834072)) (node (lf 129204361732267) (lf 114363102478534) (lf 1693419988130267192) (lf 11677769774))) (node (node (node (lf 5301854225) (lf 16644964472) (lf 5301854225) (lf 5301854225)) (lf 12685058227) (lf 5973385241) (lf 3506491)) (node (lf 17044376608787) (lf 499771) (lf 1585318752055590944) (lf 3285391)) (node (lf 1368103) (lf 15638077641) (lf 7315742797) (lf 10469269532)) (node (lf 11879686315) (lf 132505178579089) (lf 2040049) (lf 16107618358))) (node (node (lf 7674638256168252833928) (lf 100617327796375) (lf 1117012018828214424) (lf 3211591)) (node (lf 33537319477275) (lf 175925887369248) (lf 1876195) (lf 3375485)) (node (lf 126455515512999) (lf 129207314784459) (lf 16174948529) (lf 11677319198)) (node (lf 96768768688294) (lf 133605361361107) (lf 3162383) (lf 14630469699))) (node (node (lf 17044108140563) (lf 8120639529) (lf 6241869909) (lf 3359063)) (node (lf 2214846487) (lf 125358554317000) (lf 127558852591782) (lf 95667175669776)) (node (lf 12416589993) (lf 14832738507) (lf 66528306159701) (lf 12482723875)) (node (lf 132503030833297) (lf 14564368595) (lf 3522847) (lf 119861129461846))))) (node (node (node (node (node (lf 73735) (lf 16107880534) (lf 73735) (lf 73735)) (lf 32439284441139) (lf 16443449557) (lf 3309861)) (node (lf 30238650327059) (lf 101717107875993) (lf 761941) (lf 3178841)) (node (lf 2214846493) (lf 47834057990151) (lf 13282128667113555558440) (lf 117657408552976)) (node (lf 15637749897) (lf 15906611405) (lf 136905641320661) (lf 15435874339))) (node (node (node (lf 1663131) (lf 16241279077) (lf 1663131) (lf 1663131)) (lf 133053390684339) (lf 118761685926086) (lf 3309875)) (node (lf 84122774184073) (lf 102816351084699) (lf 6376087631) (lf 3424615)) (node (lf 417827) (lf 7047028807) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 129205167055019) (lf 5436465229) (lf 16712016057) (lf 133052584837166))) (node (node (lf 5301985311) (lf 16443220149) (lf 103972048106303450790821912) (lf 3440961)) (node (lf 50029859659795) (lf 499741) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 56628540203047) (lf 1663051) (lf 132507057873069) (lf 113260167282716)) (node (lf 12684992653) (lf 50033618231379) (lf 3227907) (lf 117660227125306))) (node (node (lf 5570224147) (lf 100617260679318) (lf 12765570287955624935450) (lf 3342667)) (node (lf 121508719763613) (lf 811075) (lf 57731273482311) (lf 3359103)) (node (lf 3825541159) (lf 15772278987) (lf 1666395641519816754) (lf 14362001438)) (node (lf 3288719405) (lf 133055538446547) (lf 3375385) (lf 16241279043)))) (node (node (node (node (lf 581639) (lf 15369715802) (lf 581639) (lf 581639)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3309863)) (node (lf 47832447049751) (lf 833265998702641304) (lf 761885) (lf 3490139)) (node (lf 2214846481) (lf 98531217785703672605851654) (lf 136904835915977) (lf 126453501706256)) (node (lf 58827026571307) (lf 1695823) (lf 1117027413064843444) (lf 16643981347))) (node (node (node (lf 11611021453) (lf 16108011622) (lf 11611021453) (lf 11611021453)) (lf 7852171315) (lf 1777753) (lf 3424567)) (node (lf 101715094462601) (lf 103366643761306) (lf 6375989279) (lf 3309929)) (node (lf 1417385) (lf 7047159881) (lf 130307900137643) (lf 15369175064)) (node (lf 3288703019) (lf 5436416017) (lf 7852499005) (lf 113261912113206))) (node (node (lf 114910844559497) (lf 31339772698647) (lf 119311441666201) (lf 3178821)) (node (lf 10404369013426366930962) (lf 103915929829532) (lf 133056343867619) (lf 3375481)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 16175177961) (lf 15369207836)) (node (lf 1433647) (lf 63227757748243) (lf 3326211) (lf 126456320278586))) (node (node (lf 10182981059645553156114) (lf 3825655833) (lf 120960977617098) (lf 3490127)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3473791)) (node (lf 3288670217) (lf 5436448843) (lf 133605898215603) (lf 15435874334)) (node (lf 3288670225) (lf 7852433491) (lf 3326235) (lf 13825253454)))) (node (node (node (node (lf 92919001391241) (lf 133055537627226) (lf 92919001391241) (lf 92919001391241)) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3359023)) (node (lf 118209782161559) (lf 32439015923739) (lf 121510666338460) (lf 3440993)) (node (lf 270361) (lf 127008023060679) (lf 9150666052578913616040) (lf 136349106503696)) (node (lf 10994736881380184383522) (lf 5302214727) (lf 66528305946681) (lf 113261375242286))) (node (node (node (lf 2080514055) (lf 133056611369066) (lf 2080514055) (lf 2080514055)) (lf 4094074901) (lf 5973401625) (lf 3359035)) (node (lf 7969822190145161576584) (lf 4094124085) (lf 5973352481) (lf 3244397)) (node (lf 1876141) (lf 15638012103) (lf 129758144315562) (lf 133051108442136)) (node (lf 3288702989) (lf 132505178595529) (lf 208914994659388) (lf 15369420854))) (node (node (lf 936845489248239752) (lf 1396146124410372118) (lf 1117012018962530504) (lf 3293509)) (node (lf 14698373275) (lf 3825606689) (lf 860261) (lf 3506553)) (node (lf 127005875314855) (lf 120410416455883) (lf 16175145169) (lf 133051376877596)) (node (lf 3154468903) (lf 102158438020455122562727954) (lf 3514795) (lf 136351925076026))) (node (node (lf 116560313385109) (lf 3825639449) (lf 990912328639266970) (lf 3277139)) (node (lf 8117414157133615890572) (lf 1745101) (lf 127008828350631) (lf 85771570872336)) (node (lf 12416524455) (lf 5436448781) (lf 133605831098546) (lf 16643981342)) (node (lf 97318524493969) (lf 7852499029) (lf 3408159) (lf 16107814990)))) (node (node (node (node (lf 1269901) (lf 15704342629) (lf 1269901) (lf 1269901)) (lf 133603213615283) (lf 119311441748167) (lf 3211569)) (node (lf 1253401) (lf 11584825526706189451290) (lf 778327) (lf 3162467)) (node (lf 10805805200) (lf 126458200129735) (lf 59930564976683) (lf 95667712540696)) (node (lf 12550774955) (lf 13960339658) (lf 1693419988130136120) (lf 15369355310))) (node (node (node (lf 5301985297) (lf 136355683172466) (lf 5301985297) (lf 5301985297)) (lf 12148170901) (lf 8120901705) (lf 3522875)) (node (lf 32437673631771) (lf 4094124077) (lf 1585318751787155488) (lf 3482023)) (node (lf 30239724216359) (lf 14027399305) (lf 7315742765) (lf 95667980976156)) (node (lf 12684992683) (lf 132505178546321) (lf 2031856) (lf 133053121708086))) (node (node (lf 1543675923) (lf 101167352135846) (lf 1794139) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 175925618933792) (lf 1908965) (lf 3391869)) (node (lf 126456052383911) (lf 14698520779) (lf 1085497268139327664) (lf 12214255646)) (node (lf 11812593834) (lf 133605361377491) (lf 3244303) (lf 1876035))) (node (node (lf 17044108140551) (lf 8120639513) (lf 6241869901) (lf 3408215)) (node (lf 2080595991) (lf 1630279) (lf 127008761233574) (lf 100065222246416)) (node (lf 11879653513) (lf 15906480331) (lf 7852679221) (lf 13825064995)) (node (lf 132503030800529) (lf 14832804051) (lf 3178789) (lf 14362124374))))) (node (node (node (node (node (lf 2617319431) (lf 133055269191766) (lf 2617319431) (lf 2617319431)) (lf 63225610018867) (lf 16443482325) (lf 3326245)) (node (lf 47830836371475) (lf 136901614297257) (lf 6241820701) (lf 3359067)) (node (lf 2214846489) (lf 56630151012359) (lf 13282196222757233557544) (lf 119856431841296)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 1663147) (lf 16242221170) (lf 1663147) (lf 1663147)) (lf 1482805) (lf 118761685926038) (lf 3326259)) (node (lf 119307280507029) (lf 846779546229620890) (lf 6376087583) (lf 3457383)) (node (lf 811043) (lf 5973352521) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 15772016811) (lf 5436465225) (lf 1121530463204868280) (lf 136351119769646))) (node (node (lf 1216014783430656006) (lf 1499191) (lf 136903762043093) (lf 3506497)) (node (lf 50031738740763) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 56628003266567) (lf 50033081294923) (lf 1080994218402152652) (lf 117658213859356)) (node (lf 15906349229) (lf 63227757764691) (lf 3260675) (lf 119859250413626))) (node (node (lf 3422773267) (lf 1515577) (lf 12765570287405265141786) (lf 3359055)) (node (lf 121506572181645) (lf 630857) (lf 57731273482279) (lf 3383707)) (node (lf 2751782921) (lf 15772377291) (lf 1666395641519685682) (lf 14630469662)) (node (lf 3288719401) (lf 1744981) (lf 3490073) (lf 16643981379)))) (node (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 63225610002451) (lf 1761367) (lf 3162411)) (node (lf 47832446984199) (lf 1116994424494424216) (lf 121510733455517) (lf 3318163)) (node (lf 270367) (lf 98531217821732469624815622) (lf 136904835915945) (lf 128652524994576)) (node (lf 58827831877675) (lf 44535523139655) (lf 2039929) (lf 100067235512366))) (node (node (node (lf 13758505101) (lf 133056342933606) (lf 13758505101) (lf 13758505101)) (lf 4094107701) (lf 5973401685) (lf 3506487)) (node (lf 119307280507017) (lf 846779546229620890) (lf 6241853521) (lf 3342697)) (node (lf 1482921) (lf 99135754527527676485877768) (lf 129758144512202) (lf 126454038577176)) (node (lf 4094009387) (lf 12396576851988690042896) (lf 7315628093) (lf 117659958689846))) (node (node (lf 114910844690577) (lf 1396146674501828646) (lf 136903762043033) (lf 3195205)) (node (lf 12550643867) (lf 4094107697) (lf 133056612303075) (lf 3408249)) (node (lf 88859811120682653817520134) (lf 12175256455500821782594) (lf 16175177937) (lf 126454307012636)) (node (lf 26941189349415) (lf 63228026183699) (lf 3350935) (lf 128655343566906))) (node (node (lf 99516339658901) (lf 8120639543) (lf 990912328639266970) (lf 3178833)) (node (lf 8117414157133615939732) (lf 1679561) (lf 1612345298024710182) (lf 3506559)) (node (lf 7046832169) (lf 6241755211) (lf 134156727894226) (lf 15704342558)) (node (lf 11215841098488869093392) (lf 6241853525) (lf 3391773) (lf 15369617486)))) (node (node (node (node (lf 110511187435657) (lf 136354072559706) (lf 110511187435657) (lf 110511187435657)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3457327)) (node (lf 12215058583) (lf 1414163272303001642) (lf 121510666272924) (lf 3490145)) (node (lf 270353) (lf 127008023109831) (lf 1925227) (lf 85772107743256)) (node (lf 102816082665643) (lf 12322848423588720623686) (lf 66527500640313) (lf 117659421818926))) (node (node (node (lf 5301739527) (lf 136355146301546) (lf 5301739527) (lf 5301739527)) (lf 7852236853) (lf 66526426882073) (lf 3391803)) (node (lf 7969822190145161560200) (lf 4094124077) (lf 1585318752055656528) (lf 3309933)) (node (lf 1876149) (lf 13490512009) (lf 129207784521898) (lf 136349643374616)) (node (lf 7315267629) (lf 114912858284177) (lf 208914457788476) (lf 126456051843126))) (node (node (lf 936845490254913676) (lf 101717107957911) (lf 1117012018962530456) (lf 3342661)) (node (lf 119859250954395) (lf 175925887434800) (lf 893029) (lf 3187075)) (node (lf 127005875364007) (lf 129206509478091) (lf 16175145137) (lf 136349911810076)) (node (lf 1360113478899417126) (lf 120410953392339) (lf 3547567) (lf 13825065027))) (node (node (lf 116560313417877) (lf 8120639541) (lf 120410617757850) (lf 3293523)) (node (lf 18144022454295) (lf 1876173) (lf 127558852821190) (lf 9663922192)) (node (lf 11342766217) (lf 7315628109) (lf 2007157) (lf 11677319203)) (node (lf 132503030849705) (lf 6241820693) (lf 3440927) (lf 133054732320846)))) (node (node (node (node (lf 1400973) (lf 15705350250) (lf 1400973) (lf 1400973)) (lf 133603213631667) (lf 119311441748119) (lf 3244337)) (node (lf 31338296188951) (lf 1414162721943142426) (lf 778319) (lf 3228003)) (node (lf 10805772432) (lf 1646665) (lf 58830516477995) (lf 100065759117336)) (node (lf 129205167038635) (lf 13960339654) (lf 1693419987324829752) (lf 126455514972206))) (node (node (lf 3154370567) (lf 16443154611) (lf 5973286937) (lf 3350935)) (node (lf 50029859676187) (lf 4094124061) (lf 1859683) (lf 3359091)) (node (lf 56628003282983) (lf 15638143177) (lf 7315497005) (lf 100066027552796)) (node (lf 15906218155) (lf 1080978823360118984) (lf 3162371) (lf 136351656640566))) (node (node (lf 1812111379) (lf 101167352135830) (lf 51133398278171) (lf 3424585)) (node (lf 85837127663781805736280076) (lf 581699) (lf 1941733) (lf 3416479)) (node (lf 126456052433063) (lf 15772262603) (lf 1990771) (lf 12482723870)) (node (lf 11812593830) (lf 119861130461395) (lf 3178773) (lf 15435874371))) (node (node (lf 30238650343447) (lf 94300641405253634983526424) (lf 761947) (lf 3424599)) (node (lf 10551960966121102983190) (lf 47834058006599) (lf 1908841) (lf 102264245534736)) (node (lf 15637815465) (lf 13758980237) (lf 8121131093) (lf 14362001443)) (node (lf 1080961229026328744) (lf 16443416787) (lf 3195173) (lf 15369683030))))) (node (node (node (node (node (lf 188423) (lf 136353804124246) (lf 188423) (lf 188423)) (lf 63225878454323) (lf 14832803989) (lf 3162407)) (node (lf 30238650327047) (lf 136901614297241) (lf 761933) (lf 3391835)) (node (lf 2214846489) (lf 56630687883271) (lf 132506789404873) (lf 9664503824)) (node (lf 1400875) (lf 15906480269) (lf 134706483601589) (lf 1966115))) (node (node (node (lf 111062084173964) (lf 16643981413) (lf 111062084173964) (lf 111062084173964)) (lf 3825639475) (lf 118761685827734) (lf 3359031)) (node (lf 101715631349911) (lf 103366643826858) (lf 6376054863) (lf 3178857)) (node (lf 434217) (lf 7047094345) (lf 130307900334283) (lf 119856968712216)) (node (lf 15772115115) (lf 5436465169) (lf 7852630109) (lf 102266795671606))) (node (node (lf 1187857) (lf 31339772796967) (lf 119311441764505) (lf 3522881)) (node (lf 50031738707987) (lf 103916399599773) (lf 133606435250403) (lf 3309941)) (node (lf 56628540137479) (lf 58829174317131) (lf 1080994218402152620) (lf 119857237147676)) (node (lf 15906218125) (lf 63228026216531) (lf 3285391) (lf 12483076154))) (node (node (lf 5570256915) (lf 3825655861) (lf 121510733439179) (lf 3408207)) (node (lf 121508719730829) (lf 696393) (lf 1612345848116297798) (lf 3408255)) (node (lf 7046766631) (lf 1053962173398221003) (lf 1666395090623021106) (lf 827422)) (node (lf 3288719377) (lf 5973385299) (lf 3522841) (lf 117661569302606)))) (node (node (node (node (lf 4764917767) (lf 128657491050586) (lf 4764917767) (lf 4764917767)) (lf 63225878437907) (lf 48934106587207) (lf 3244331)) (node (lf 84022336846697872777953286) (lf 1531963) (lf 121510733389981) (lf 3375457)) (node (lf 270365) (lf 118211393167559) (lf 8855486620552901755048) (lf 16107307024)) (node (lf 58827831894059) (lf 5436465227) (lf 66528306077785) (lf 102266258800686))) (node (node (node (lf 13758603405) (lf 136354877866086) (lf 13758603405) (lf 13758603405)) (lf 3825639445) (lf 5973401673) (lf 3522871)) (node (lf 119307280490633) (lf 102816283967642) (lf 6241853473) (lf 3391851)) (node (lf 1876137) (lf 14027399367) (lf 129758144512170) (lf 128653061865496)) (node (lf 7315234859) (lf 132505178595533) (lf 208914994790492) (lf 119858981978166))) (node (node (lf 792721505079361672) (lf 1396146674501828630) (lf 136903762026649) (lf 3227973)) (node (lf 14698127515) (lf 4094107681) (lf 1876069) (lf 3424633)) (node (lf 100617059377319) (lf 12175328513094859710530) (lf 16175177905) (lf 128653330300956)) (node (lf 3288719403) (lf 102157552558725185994768402) (lf 3449251) (lf 16107651130))) (node (node (lf 117108525703317) (lf 66524279136297) (lf 120960977617050) (lf 3260753)) (node (lf 8117414157133615939724) (lf 1745097) (lf 128108608643271) (lf 3539327)) (node (lf 7046897705) (lf 6241787981) (lf 134156727894194) (lf 1966110)) (node (lf 97318524526737) (lf 7852466261) (lf 3490077) (lf 126457662455886)))) (node (node (node (node (lf 110512261243017) (lf 15435874405) (lf 110512261243017) (lf 110512261243017)) (lf 102816619602099) (lf 12617996333166656798742) (lf 3522863)) (node (lf 14362542231) (lf 1414163272303001626) (lf 121510263619740) (lf 3514795)) (node (lf 88521223381137) (lf 117661570236615) (lf 59930565173323) (lf 10200793112)) (node (lf 11745468587) (lf 114912858300615) (lf 1693419988130267224) (lf 119858445107246))) (node (node (node (lf 3154370577) (lf 16242311282) (lf 3154370577) (lf 3154370577)) (lf 12416622771) (lf 8120901717) (lf 3473723)) (node (lf 1269787) (lf 4094124061) (lf 1585318752055656480) (lf 3342701)) (node (lf 125356406571176) (lf 14564335817) (lf 1941613) (lf 10469228572)) (node (lf 7315365933) (lf 132505178595473) (lf 3129438) (lf 128655075131446))) (node (node (lf 936845490254913672) (lf 101717107859607) (lf 1117012018962432152) (lf 3162439)) (node (lf 1286173) (lf 175925887434784) (lf 958565) (lf 3219847)) (node (lf 100067236446375) (lf 13893214411) (lf 132506789224625) (lf 286750)) (node (lf 96768768688294) (lf 133605092925651) (lf 3383707) (lf 14362001475))) (node (node (lf 1237015) (lf 3825541145) (lf 1810525) (lf 3342675)) (node (lf 2214846491) (lf 1876181) (lf 127558852821158) (lf 9663963152)) (node (lf 15637749927) (lf 14027432139) (lf 8121131123) (lf 12214255651)) (node (lf 132503030849681) (lf 7852433429) (lf 3490079) (lf 136353267253326)))) (node (node (node (node (lf 1663117) (lf 1966181) (lf 1663117) (lf 1663117)) (lf 102266796671155) (lf 119311441649815) (lf 3162419)) (node (lf 84628054252200188107210772) (lf 103916399648939) (lf 778271) (lf 3309923)) (node (lf 319523) (lf 5436416071) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 15772000427) (lf 13893189830) (lf 16712114393) (lf 128654538260526))) (node (node (lf 5301854215) (lf 12685090997) (lf 8120901657) (lf 3375425)) (node (lf 50031738724379) (lf 499765) (lf 63229100089443) (lf 3391859)) (node (lf 56628540153895) (lf 15638012041) (lf 13429720636300764741676) (lf 102265050841116)) (node (lf 12685025453) (lf 1080978823225868432) (lf 3187075) (lf 12482797626))) (node (node (lf 3422724115) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3162443)) (node (lf 121506840682651) (lf 614467) (lf 2007269) (lf 3506557)) (node (lf 1384489) (lf 129207314800843) (lf 64329148424243) (lf 548894)) (node (lf 11745444006) (lf 133055269994707) (lf 3211543) (lf 15704342595))) (node (node (lf 47830836387863) (lf 101717107974297) (lf 6241869853) (lf 3490135)) (node (lf 1318945) (lf 56630687899719) (lf 66527500755017) (lf 9664225296)) (node (lf 12416524425) (lf 14832771277) (lf 8121131061) (lf 14630469667)) (node (lf 1080961228892078224) (lf 14295916693) (lf 3227941) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbe241ec3db0845 0xcbc1cd483f866e 0x1b942f84841873e 0x1cb2421c63f0be3) (w 0x1b9431f4845887e 0x20e421f8730908f 0x212e06280fc9093 0x1dcc3e98499021a)) (q (w 0xec41cd484d902a 0x191e2ea8646909f 0x2114417485185b6 0x214e36886ce908b) (w 0x131c27a48558c86 0x216622582f890af 0x1a4a309c6e50c25 0x12ea367c6cf0da2))) (q (q (w 0x1a3a42dc10d093e 0x1b8c2db485d8be2 0x1b94365485f8bae 0x218e372868e90c3) (w 0x219634786e50dc5 0x21a625d88678b6e 0x1a3c319c6e50c65 0x194c346860290d7)) (q (w 0x21be175886d8252 0x21c62cd885f0d95 0x13b4352c5d10d49 0x2186430862690e7) (w 0xe7a43ac35f08d5 0x99412e48778842 0x21ee0bb851290f3 0x20fa43ec3db08d5)))) (q (q (q (w 0x22061ce887f86ee 0xbe2441c3770739 0xbe21d8c3b1076a 0x17542fc488586ae) (w 0x22260a181d4910f 0x1d42445c21d054d 0x16da446c81108fe 0x22462e9888f8dda)) (q (w 0xadc3a848938bee 0x225e17d839c912b 0x98a44cc07704b9 0xe6244dc4ed0272) (w 0x22041cf489d8762 0x227e1b0839e9103 0x54c27c818104b5 0x126424f87649143))) (q (q (w 0x1c0c18a870a9147 0x187e36a861e914b 0x229e09482130bf6 0x1442454c26d0499) (w 0xb52278c33309e2 0x9042c548ab8572 0xcbc19b8426915b 0xc641d782f8915f)) (q (w 0x7c40ed48b1865e 0x8dc10f48b38332 0x22de319863e916b 0x1a4245cc15509ed) (w 0x1b6245dc6db0dba 0x1a5c34a45d78bae 0x19a245fc645117b 0x1a5c33548c18d76))))) (q (q (q (q (w 0x173e2e7862a8cd7 0x1902315c85d0971 0xb6442ec6db0dba 0x231625087649187) (w 0x1a3c463c6e50d09 0x232e2e986389193 0x17cc466c6dd0c69 0x232e465868a919f)) (q (w 0x16da468c3150731 0x111c42c48d38dd2 0x17462e8861490b3 0x23563b084a90fcd) (w 0x235425584a70ec5 0x235637286268957 0x18fa42ac8550b35 0x80414b48d791aa))) (q (q (w 0x236e368867c91b3 0x1b9433c48dd8bea 0x17d62e785f491bf 0x16dc30a86bb0dd5) (w 0x185e2ea86168c2b 0x201a470c19703b5 0x98a471c7ad04da 0x10c43de48e582aa)) (q (w 0x237c34748e78f5a 0x23ae36e86da91d3 0x17f22e9c5d30bed 0x17de09486310dae) (w 0x180410a85c70c41 0x18063fe81368b8f 0x1812318c64b05d5 0x21b22e6c1290b9a)))) (q (q (q (w 0x15ba117c2eb045e 0x21b626c860589be 0x23b61548021054d 0x14ca477c8bf05b1) (w 0x131c29748f18346 0x23d60aa81dc91e7 0x1a3c332c6e50cc9 0x23e636e868691ef)) (q (w 0x131c2b948fb8cf6 0x23fe18a839c91fb 0x1d8a480c30f0739 0x12943fc48c5918a) (w 0x11aa462c8c50952 0x55427c490386c2 0x241e0aa81de920b 0xe6c18d8909804a))) (q (q (w 0x211c371490b873a 0xb0c486c5b705b2 0x2446161873a921f 0x9f641385f704f9) (w 0x17de24d849f0ec5 0x1dc4489c4bf0ed9 0x1d611d8074922b 0x15b248bc49f0ed1)) (q (w 0x76a48cc4d909be 0x1a5c376491b8342 0x8c29984cc8ddb 0x1e5421887a4923b) (w 0x6ec0e28532923f 0x13741c085489243 0xbbc17983be9247 0xaf40c78298924b)))))) (q (q (q (q (q (w 0x24a60f382da924f 0x1b02495c1e103b9 0x7402746c18da2 0x24be37286bc925b) (w 0x217416b49318c7e 0x175c35e49338b66 0x1af6365859c8baf 0x24d611b823f0551)) (q (w 0xa5a49bc63f05ad 0x16f249cc2d7116e 0x42fd893b8daa 0x24fe0c5893d8252) (w 0x166a4a0c4fd0b31 0x10fc2cd45798af2 0x25162bb87729287 0x20d235fc6dd0d7d))) (q (q (w 0x16f4000494784da 0xcbc18d45bd8b7e 0x25262bb85648b7f 0x218612888610b39) (w 0x16fe1cf85bf0735 0x1cd24a5c3fb092d 0xa624a6c26b04da 0x63c3d2494f916e)) (q (w 0x9b43c649518fa6 0x255601282ae92a7 0x18ea4abc3b305f1 0xaf42d945d58baa) (w 0xd7c296463b8916 0x250e138894292b3 0x132a4adc14309d9 0x18cc36c44cb89b2)))) (q (q (q (w 0xe7a4afc29712bb 0x8c29a496186c6 0x257c2d949638042 0x259e1af839e92cb) (w 0x25a624e849f0ec1 0x77a4b5c8a306be 0x68c0ed496d830e 0x25c6105856692df)) (q (w 0x1db24b9c49f0eb1 0x1aec3584975893e 0x76a31bc6370d63 0x25e60dd8977837e) (w 0xa5a4bdc17103b5 0x63c291497d8416 0x148c31b829892ff 0x1abe36e86ae8c6f))) (q (q (w 0xa524c0c1f303b9 0x1b5433849838baa 0x197a4c2c64b0ce3 0xd7c23a465f8daa) (w 0x26261ed8474930f 0xe7a4c5c6d10d45 0x100417c498d862a 0xdfc4578425131f)) (q (w 0x264e18783989323 0x98a4cac02103b5 0x4ac14649978402 0x266e36e867a9333) (w 0x77a4cec0230735 0x5cc0ac499f834a 0x98c4d1c25d1343 0x449d864a934b))))) (q (q (q (q (w 0x82449e493b85d6 0x12f42b742038406 0x26a610e8262934f 0x1e5a4d5c21d055d) (w 0x13224d6c7950942 0x23bc25b44c989b2 0x124c179849491df 0x1256011839e8927)) (q (w 0x15b24d7c3db0849 0xf6423789b1880a 0x26d61af83989367 0x1e344dbc0370df5) (w 0x171e2e381289373 0x26ee23a837908dd 0x17ca4dec21d0ae5 0x15dc43849bf8dba))) (q (q (w 0x270e43384b69383 0x117c4e2c8f90dcd 0x126423e89c78b6e 0x272e1a2893a9393) (w 0x273619c832f09f1 0x11bc4e7c02308d5 0x274e16182d693a3 0x159a42ac85505ad)) (q (w 0x102a149c5250526 0x165a205c421083e 0x13d42b684fd0aea 0x105c47484ba93ab) (w 0x26fe4df868693af 0x276606284631096 0xf0e1e483c31275 0xf2625b82cf0b35)))) (q (q (q (w 0x276e11e8243054d 0x10a24eec0bb01f9 0x11f423149df862a 0x25ee4bd81de93c3) (w 0xe6a4f1c6e70b6d 0x232425b49e58686 0x224434549e788c2 0x172c31e86629123)) (q (w 0x15ba4f4c001069e 0x4343ac49eb843a 0x4dc2a1851293db 0x9a4f7c5870b06) (w 0x69c4d549f18052 0x54c28484f693e7 0x27de1d284ba93eb 0x270a4fcc43f096d))) (q (q (w 0x5c40ac49fb88fa 0x16dc376867e82e3 0x212a4fec4170ddb 0x1a4425b48939126) (w 0x280624589c293ff 0x280e3ac88930f1d 0x1b9e36d86dd0dcd 0x281e2d78a058b6e)) (q (w 0xbaa504c57508fa 0x2c438d46558caa 0x105c132809d01fe 0x1a4433d859b096e) (w 0x16bc36d86dd0d9a 0x15d4201840908fa 0x1b3623e84b6813b 0x1dc36d899b082d))))))) (q (q (q (q (q (q (w 0x15d423e809d0b5e 0x1524095850e813b 0x109412a85a50b72 0xbcc2c184450ae2) (w 0x282e2a687a09337 0x69c10e82af133a 0x12940838a02941b 0x1c6c5068a038eb2)) (q (w 0x100c21280770126 0x27a44488464941b 0x19dc1e889e708f6 0x1e400085cb0c7a) (w 0x1c6c501810700f6 0x1dd43c88425088e 0x126420683e50a2a 0x1ee3c78759018a))) (q (q (w 0x1dc0498a030e35 0x1c6a03dc38b00f6 0x10fc21288918126 0x15c410e807b0856) (w 0x1e6c4cd87a5141a 0x4344fd407b8aba 0x16942dc850e9337 0x27a610f88b5025a)) (q (w 0xefc05380ab009d 0xaac2d2899d0516 0x7040e281c70a1e 0x86c2dc85490256) (w 0x15c4212852913d2 0xbcc2c184450ada 0x14dc24c8a08814f 0x12dc43186268517)))) (q (q (q (w 0x14a603e8107049e 0x1d6242ec85d0b69 0x1264100847d0a52 0x10ac223871b04e2) (w 0x9c614585710f1a 0x12e2294c6eb0b6d 0x218e1cd868f0742 0x43412786270dca)) (q (w 0x11f4313c78d12a6 0x9c421280770eb2 0xa2c2b882010932 0x1ec3cd80a70f4a) (w 0xae43c7407b8f2e 0x1ec18d839e814f 0x128c08989fa80f7 0x108c21584470e36))) (q (q (w 0xa2e2dc87a084e3 0x27f233fc6970cfd 0x1e343ac89e98116 0x16d24fec3010946) (w 0x1e3c15c85b70dce 0x15c423e89fd043a 0x14dc2518301013a 0x1e943ca891f13fb)) (q (w 0x1e4c18c82710516 0x1ee3ce879700f6 0x16dc14e85d50ddd 0xa5c4ae85b484e3) (w 0x804069878f057a 0x15c4067873b016e 0x11d42358477080a 0xc6203dc53700f6))))) (q (q (q (q (w 0x1e4a4aec42306c6 0x160c3d289fd06c6 0x1e5c3ce85270ada 0x280e36e89e293fb) (w 0x15b42c1891f13f9 0x25741b287950a4e 0x1ec293856d0806 0x1a6432389d280f7)) (q (w 0x18be324862e8a4f 0x27f62db824f0dde 0x11f44e181070eb1 0x44c4e14a098e36) (w 0xe8443384b4941b 0x16dc37385b0941f 0x1a5c36f85b48dcf 0x94c3c646df8d2a))) (q (q (w 0x142427b813902a6 0x18a43d08543026e 0x11f42d786db0dba 0x109403b85370f36) (w 0x80420185870aea 0x1ec263856d0ae6 0x13d41b183168db7 0x4ac0de89ef0a6a)) (q (w 0x18bc12949ef898e 0xbec48f809c9423 0x152409b850909ea 0x1b6c3ca89ad13de) (w 0x1e6c17985370f2e 0x15b42c187a50b0e 0x26ca04ec07b098e 0x15b4202809d139e)))) (q (q (q (w 0x108a03dc07b098e 0x15043d0409d8632 0x1e6c03d86db85f2 0x26b60ac825a80f7) (w 0x273e12d812d02b1 0x1cea4f7c3810735 0xac405b80d901da 0x1b342da846101fe)) (q (w 0x1b4434786d90d12 0x104c33c867d0dca 0x15341cd87930602 0xfec3ca85b9123e) (w 0xbe423e83d707fe 0x14dc3cd87a10a82 0x12643ce807b0782 0xc041ce879281b3))) (q (q (w 0x247c2a6841305f6 0x1a1c36e867b0b72 0x1e543d0847d08be 0xd0c1bd82f907ae) (w 0xf043cd849901b2 0x3f206cc79d00f6 0xf6436d46798116 0x1ec3cd80d90f2e)) (q (w 0x1a6c36a864a81b3 0x236c20a464b85d6 0x54c27b467b8d26 0x15ba344c50d0d0f) (w 0xbaa366c5850432 0xc5c27a464f8c9e 0x13d443d84fa8db7 0x18d6501863490f7)))))) (q (q (q (q (q (w 0x90c1544a038532 0x28561b1839a9427 0x86418b815709f5 0x131c36d8509026e) (w 0x285c2a68a14942f 0xbe41eb83fd0ade 0x1e6c3d085430a82 0x1ee06c84c700f6)) (q (w 0xa5206cc3a113c9 0x31414e4a178572 0x28662ba85b2853b 0x23a620b88e90969) (w 0x11aa329c65305d5 0x12942db4a1b86b2 0x15cc11e858a943b 0xebc1cd4a1f8ada))) (q (q (w 0x1412511c3551443 0x289627384ed02ce 0x1e843cd8a2305f1 0x289e4f689c29447) (w 0x28ae04e8a298856 0x28ac48f8499144d 0xa2c24c847d1446 0x23de47b84b89447)) (q (w 0x1ec29980211375 0x1e5c3cd82f906b2 0x26141754a239446 0x1e32515c3d3130b) (w 0x1a5c3454a2d849e 0x28be06984748d17 0x28c615182710f1d 0x14cc23a8187016e)))) (q (q (q (w 0x211c3424a338402 0x211e045824e8d0b 0x17e442581a70f1d 0x42c25c86990c92) (w 0x12d22fcc6f908fa 0x61c1d0829510d6 0x12da435c5330736 0x9429645278a4e)) (q (w 0x266c3ac4a358a5e 0xa5a4cdc28b123e 0x189c3ac46358c6a 0x285a313c0770126) (w 0x12d434a86970c72 0xe84313871b087e 0x61c0d3878f0736 0x274212895d0a66))) (q (q (w 0x80414587a500f6 0x216450446278ae2 0xbcc3cd86270856 0x1a564cd847d1446) (w 0xe6c1d083b70bf1 0x1dc1b187590a66 0x254c13d88908bf3 0x10942fc87a09123)) (q (w 0x1ec34a8403013a 0x28aa2fcc99b1446 0xe5403184ff0746 0x19a420b841309ce) (w 0x1b4435d867d0d46 0x16dc18086e90dd6 0x1e4451983430cd3 0x1e5c1f2855d0f32))))) (q (q (q (q (w 0xa8c435878e8cfb 0x123429984751222 0x1e4c43a835f08ee 0x12f4100891f0cfa) (w 0x288c03d856d0ae2 0x1e5c3ce828b0f4a 0x19a233ec7950bf2 0xf942ae87990f22)) (q (w 0xd0c14587a51446 0x28c2334c5f90f3a 0x15cc2978201030e 0x1e4c48f8669097a) (w 0x11ac2378875016e 0x288c03d867d080a 0x1e542fc87970516 0x19f643a809c8cd3))) (q (q (w 0x18fc06880a705ad 0x1b8c24586e50e76 0x9ec08985b71386 0x100442c846f0e36) (w 0xbcc3cd809d0856 0x11dc20086268d2b 0xa2c3d2869510ea 0x288c2fc87970cd2)) (q (w 0x100c202867c8c4f 0x17e43cb86690c4e 0x12e22fcc9731446 0x189e23e8a1d10ca) (w 0x19a62db89c508c1 0xa6a33ec4fd0b2d 0xc54211429b8572 0x14b401288f28d2b)))) (q (q (q (w 0x17e403d86a3898e 0x162626f85888bf3 0x22b2278c4db09e1 0x137c2c546bb89be) (w 0x143e26d850e8b17 0x1522289c4db0a25 0x13742a2454989ba 0x151e26e85468a8b)) (q (w 0x642288c4db0a21 0x134c28141918242 0xc3616e830c8a07 0xd3a1a8c2df06a1) (w 0xb7c1a6434f85be 0x64e0908192869b 0x1602282c4d30a09 0x48c10a458189ae))) (q (q (w 0x84e0918212842b 0x522108c1230421 0x135429f4149823e 0xf4e17083d28a7f) (w 0xf421e7c2e1079d 0x47c0a643d185c2 0x52e08f814a829b 0xc22185c2dd0615)) (q (w 0x494261430985ba 0x130609284c08987 0x212a262c1250989 0x12644f046e3894a) (w 0x1ba609188a68dcb 0x24fa13ec78b04f9 0x126c4eb46eb8242 0x219616f89ca9097)))))))) (q (q (q (q (q (q (q (w 0xf0a435c49913f5 0x126c47443c385c2 0x229e24c89e68937 0x2313c49f0c4d) (w 0x172c00045c98b92 0x17062e080008b97 0x22e1c5c30001 0x17ec09440018b8a)) (q (w 0x17ee2fe81288b8b 0x4a22fec5ff0251 0x193417541298c06 0xbae32882ea8bff) (w 0x16da196c65d0659 0x1b742f645b78dde 0xcb6368832c8bdb 0x17ba2f2c6970bc9))) (q (q (w 0x19242f345ef8d2e 0x180e36a869a8bcf 0x1762324c6d50cad 0x1b5430345d98daa) (w 0x183636a860c8c0f 0x17ea2e0c6d70b81 0x1b5c2ff45fb8dae 0x1936364869c8bff)) (q (w 0x17f22e1c6c90b85 0x1b2432745fd8d92 0x182635c86088c9f 0x2328c6b90cdd) (w 0x1ae417540018d72 0x195e346867485d7 0x194a2e4c68d0b91 0x18f42f546538d1a)))) (q (q (q (w 0x184631e86108bd7 0x172a312c63d0c49 0xb8c26145cb8c7a 0x130617184c08987) (w 0x130a262c2e30989 0x134426044c389a2 0x131626884c48983 0x13c2266c4d90999)) (q (w 0x12a433c44f182ee 0x129625289d88c7b 0x27a232ec0211239 0xbec1cc466f8952) (w 0x19e612a88b48ceb 0xb5a346c3570735 0xe43c94697856e 0x21ba34dc7590df2))) (q (q (w 0x18fa34ec4ff0a02 0x172431146b990be 0x1b461a9839a8d93 0x15ca36ac3fb1361) (w 0x173236bc56f07fa 0x1ae416d46dd8582 0x22b647f87928ddf 0x15c245ac5cb0ced)) (q (w 0x8044d348e98782 0x21e610088789223 0x1cec15c80d10f1d 0x11ba48ec9d305ae) (w 0x105449fc0b70782 0x223c2e980fc92bb 0x269e32382d69337 0xe724d8c6b905ad))))) (q (q (q (q (w 0x157c2d949c58636 0xb0c46185b28abf 0x1d62461c5770902 0x6f42a449cb81fa) (w 0x276629689d78a6a 0x1ad244cc2011131 0x6dc4f0c53f0ca6 0x17ec354850293cf)) (q (w 0x1dc4cd875893d3 0x2474132895304ba 0x247605b885f0c7e 0xc2a4a9c02308dd) (w 0x2762504c5cb0cb6 0xf042124a1786be 0x2dc10082a8943b 0x28ae4c283d09447))) (q (q (w 0xc324e3c34b138d 0x5bc281430d8016 0x28ce43885971463 0x118c25c80f70eb1) (w 0x278c44788f9117a 0xd0c22f40f78696 0x17e426383c10a5a 0xe5432c830c946f)) (q (w 0x28e621d84ad0bfe 0x16ba51dc11305ad 0x15dc5034a3d91d6 0x29061f08422947f) (w 0x16bc2d981b70a7d 0x2916359853e9487 0x16bc2d983a313cd 0x1e644f685770972)))) (q (q (q (w 0x10ec4f188eb0f22 0x13d2523c7a5086e 0x172a524c3130a0e 0x1dd43c88759007e) (w 0xf3407b83a30caa 0x10ec21b8a47138e 0x223c45e87910f32 0xf242d94a478f4a)) (q (w 0x214c4758a470aee 0x223c46989e3117a 0xf421e4c47d0f4a 0xbac3ac80c30ce6) (w 0x3dc47c83a308c6 0x1e641a589c713c6 0x131c52440f78f22 0x292e03383d0948f))) (q (q (w 0x1ea526c2c10251 0x292c22f407b948e 0xc341ca4a4b8dca 0x13141c684e6861b) (w 0x194c339869f1496 0x12e42c783a305d6 0x23e447588bd0b5e 0x234c4f1888f1316)) (q (w 0x1e6429b807b0f3a 0x3dc3cf87a30f22 0x1ee21d8431086e 0x16542ad81e105b5) (w 0x293e1c684e709fa 0x28dc25c879d0742 0x191c4c588f9117a 0x234c4f1888f1392)))))) (q (q (q (q (q (w 0x13142fc83c10b6e 0xbe41b486530d3e 0x1e643cd85f907ae 0x3dc3cf87a30f22) (w 0x1ec21d8431086e 0x19cc5278a4a946f 0x12e41d083a305d6 0x191c4c588f9117a)) (q (w 0x16dc46989e3111e 0x291c51a879d097a 0x3dc3cf807b146e 0x10ec3d187910f32) (w 0x1e844f684370862 0x289c1e487a5123e 0x3de2638a1e80f7 0xc0e1818007082d))) (q (q (w 0x1ea1e4c4c70a59 0xc4c213407b88fa 0x292e4f684ba946f 0x522527c093084d) (w 0x16740b280030496 0xe9427f832d09d6 0x1e443cc860905d6 0xe520a4c8531316)) (q (w 0x172a0b2c36f06da 0x13fc32a824b800e 0x19cc1e985770b2e 0xfa403181650292) (w 0x214c3358413082e 0xc04469888f11b6 0x1e943ba87910f32 0x52648f879500f6)))) (q (q (q (w 0x104c20b806307a5 0x3e607c8758865b 0x18c1e9824b0ced 0x147a125c413082e) (w 0x2754263879f0726 0x1abc46988530782 0x182617d87a313c6 0x28ca4eac2fd0495)) (q (w 0x1052519c8d310a6 0x28cc2d3860901f2 0x130c19683910976 0x18c4354869f0ce2) (w 0x1e743cc85ff0ca6 0x236c44789d5117a 0x121c3c8877511a6 0x17fc3548a328c13))) (q (q (w 0x12ec07c841693ab 0x15dc4ea83a505fa 0x1e443cc8609090e 0x247c3ca807b0f4a) (w 0x22f446988db0292 0x166a07cc483111e 0x1aa40a4c5971462 0x1a41e742fd8bfe)) (q (w 0x14b2304c5630ac2 0x11c2518c54106b2 0xe945254a33819e 0x1e443cc857713aa) (w 0x2756270888f117a 0x1e8c525c3db13a1 0x3e423b87a513aa 0x120c243807b0f2e))))) (q (q (q (q (w 0x16c40da82d893ab 0x12c413a81290582 0xe52528c7750f32 0x182427184bf06a2) (w 0x18c4330867114a2 0x140427f864f0ca6 0x1e644e085770b2e 0x1b042db86470f22)) (q (w 0x278c47588d310a6 0x120c243888f0cd6 0x193e23b8a4a86a3 0x1e944ea83510f39) (w 0x3e432787a3081a 0x28ca1a8c07b0f2e 0x1e443cc8a390686 0x193e23b8437081a))) (q (q (w 0x12fc3cf83651465 0x121c3cb84770c9e 0x19ac304848b0e76 0x19c4469888f0d82) (w 0x1e6424385770c62 0x10dc21d840d0f22 0x198603b89ca8c9f 0x147a4e5c2fb084d)) (q (w 0x3e24eac37506da 0x1e941a8807b0c9e 0x11dc07c8a4b0f46 0x16ca07cc07b0f2e) (w 0x278c4758871059e 0x2624067849686a3 0x28e607c8a268c9f 0x29462d988bb096d)))) (q (q (q (w 0x294e16b88bf096d 0x1e3c15e820b12c9 0x2dc06780d30e76 0x24c1b2878d08ea) (w 0x10fc38d842b084a 0x175c30449658aee 0x1ad433884c11486 0x175e32986310d3e)) (q (w 0x1d641dd810b0df1 0x5c45e83410972 0x158404981570d86 0x141c25e842709f2) (w 0xe8c17c8a490626 0xf041ea85d706d2 0x1e643cd851512ca 0x10c421d842b0f22))) (q (q (w 0x10fc38d8797086e 0x1cea00bc4e10aee 0xbe42de848d0172 0x2dc23789bb007e) (w 0x1e6c21286610eb2 0x2e621587750f22 0x80448e82a9014d 0x15dc05c83c10aca)) (q (w 0x234c36085b7110e 0x145c18684b30562 0x18c432c86710c12 0x16bc2d985390bfe) (w 0x223c36088eb0cd6 0x133452488d313c6 0x1e6427080170f3e 0x10c421d87970f22))))))) (q (q (q (q (q (q (w 0x5e3d18577086e 0x16bc29b83650a59 0x261430440a78aee 0x29c3cf84bf0a72) (w 0x278c36088eb0b5e 0x5c3ce84cb11a6 0x1e443cc87a30aee 0x10dc218843b0f2e)) (q (w 0xbb4177864e802f 0x29e1ed85f906ca 0x14e431889ed0171 0x10ec3c887990b5e) (w 0x23ac2db8887086e 0x10ac211831313c6 0x15c410089fc8173 0x287a186c5750b26))) (q (q (w 0xc3405c84c90daa 0x24c3c680a70f3e 0xf6c525842500ee 0x10ac07c879b002e) (w 0x1c6c03d8797123e 0x1e843d28a39087e 0x1ee0678988802f 0x13da053c0130309)) (q (w 0x12da05cc4fb0666 0x1aec4e740f98cf6 0x8e411041858b16 0x3f2110c2af0556) (w 0x94155430d8c56 0x12ce06682aa8683 0x18fc16d45d7834e 0x18ae50285b28bff)))) (q (q (q (w 0x2432327c2b90b61 0xc0420946618572 0x1ad61e084128cf7 0x290237cc5930b65) (w 0x23b23bac2ef0626 0x1dc50e4799843a 0x25961ef89d0923b 0x19524c2c21d04b5)) (q (w 0x123417c4a39890e 0x183c0c84a43891e 0x219c25c4a4b8bfa 0x29562d3851e90cf) (w 0x122c15e86df0971 0x295e0ab84f68dbf 0x98c13082370445 0x296e13282da94b3))) (q (q (w 0x106243fc3f910fd 0x14b252ec3cb010a 0x111417c4a5f8a82 0x113c17c4a618892) (w 0xdfc41f445188a2 0xae416b483f8802 0x299615c82d894c7 0xc041c68a550c11)) (q (w 0x1b042b04a25944a 0x90c2c44a5591a6 0x2ce00980b294cf 0x19ea534c34308c9) (w 0x29ae376867b878e 0xaa2536c37f05f1 0x86c2b84a6f843a 0xa2c00b4a718b0a))))) (q (q (q (q (w 0x29ce32584c4802f 0x26b253ac3dd0ad9 0x180c2e249ad843a 0xd0c33a4a77898a) (w 0x237c463841308be 0x1a3634682f88ceb 0x143a53cc35f0735 0x3d43ac4a7b82fa)) (q (w 0x19fc345841508c2 0x29fe18a84f494fb 0x270a540c3f910e9 0x29f61e3888f14fa) (w 0x186a541c16110dd 0xe7a542c1ed0bf6 0x2a264e48a878686 0x108c1e08a8708bd))) (q (q (w 0x2a1c1cb852c950f 0x1e4c25c868f118e 0x28f21cbc3a1002e 0x12e41cb86910a6e) (w 0x197c1a743978742 0xff443a4a3d8c62 0x13bc1cf4a87880a 0x2a2e1d0886689df)) (q (w 0x22b2546ca4308e1 0x3c18548ad802e 0xe5a007c4150826 0x100454043978aee) (w 0x2a3e1b1898c9503 0x22b2548c0170f26 0x297a456c9ed1516 0xe5c50a4a5f86aa)))) (q (q (q (w 0x22b426589c30856 0x5c3c9879713da 0xe5e14587a50f46 0x132c2968a0b14f1) (w 0x1e4c1cb835f1522 0x22ec2d94397802e 0x29f453c8796915b 0x1e5400b87930f46)) (q (w 0xa2c1cb891f141e 0x22ee2bb85b2872f 0x23fc2a9833910f5 0x154e3cd831514fe) (w 0x289a367c6cf096d 0x5c3c98553123e 0x154e1cb84cd0516 0xae410088ed0f1d))) (q (q (w 0x15dc2d985630562 0x234c360885f0db2 0x1e7c2a9879d097e 0x1e8c14587a5072e) (w 0x140409f84e88517 0x154e1e38674872f 0x169233ac2270dd1 0xc3c2fc478f883a)) (q (w 0x1e7e1d088fe8f3b 0x282e32986c70b01 0x21aa507c379131d 0xfbc5054a27821a) (w 0x34c4f94a7d846a 0x160e2c1856c9523 0x29f62da8a7d0b5d 0x213a3cec79d0845)))))) (q (q (q (q (q (w 0xd541cc484f86aa 0x255e1d789569527 0x288417c4a958736 0x1e763ce83d70f36) (w 0x1e924c9c3b31325 0x17e2510c7a10b72 0x17e63cd82f907ae 0x114e17682f308a5)) (q (w 0x255a54bc5370ab5 0x2a6634a88ff07ae 0xd542fc4a9b8f36 0xecc48045f98f3a) (w 0x28b22fcc5f90f3b 0x1dc04988910402 0x1a32448c4250ae6 0xe8438d889107ae))) (q (q (w 0x1e6c25b84b9087e 0x1a3c46985cf0992 0x1e4c54d85f910be 0x1e4c3ce89ed002e) (w 0x247c4e145f9802e 0x28a44f685f90b1a 0xa2e51087a10516 0x8422fcc3b70739)) (q (w 0xc9c17e471b8c42 0xd841cd42fd8b2e 0x22461b084708f37 0x1cec00b8793019e) (w 0x11dc23e87970916 0xfe41f040178516 0x13d419e887a8517 0x1e4e1c082f88e77)))) (q (q (q (w 0x104a480c3c70829 0x15dc42a491f878e 0x117c47d841893db 0x232e46582989443) (w 0x96a514c30f1079 0x189432a4a2d8402 0x18bc1284a9b8422 0x14cc2a781da953b)) (q (w 0x2a860d082aa953f 0x6cc1b983f1045d 0x6ce06e80db02d2 0x149a117c10d0eb5) (w 0x122c47743f18916 0x9ec3de45278586 0x2a8e0d182ae91df 0x14d2552c43f10d5))) (q (q (w 0x1ae44554aa7898e 0x2aae15e85b49553 0x2992556c18703b5 0x10c3d5485d90ba) (w 0x186c01c81ec955f 0xedc1cd461b8bf6 0x2ace03286e89563 0x294e21f827b14a5)) (q (w 0xb5a55ac0c10b95 0x16ca55bc275057e 0x8c615f82d70462 0x2ae60f181e50b89) (w 0x253e15c894f14c9 0xb5a55dc0c30b91 0x4a255ec2b304e6 0xaba55fc1e303ca))))) (q (q (q (q (w 0x4da560c2ab0472 0x15dc2b04ac38f66 0x2b1e2dc87b8958b 0x2b2620183f90ad9) (w 0x76a565c0390f55 0x15440ed4acd83ee 0x2b262638ac8959f 0x77a568c55903b5)) (q (w 0x22b2569c97b02b6 0x7dc0ee48ad8aee 0x2b5e0a884f695ab 0x2b6625b88c908bd) (w 0x115622a82ef08ad 0x115e1e484c713ad 0x275e10d85850add 0x25a21a3c3470a45))) (q (q (w 0xac416c4adb8736 0x16d4100895e95bb 0xedc3b7495f8ae2 0x156a56dcadb12d2) (w 0x2b6a56fc1e109fa 0x2b6e451896906c2 0x2b864b483611145 0x25a2571c39d12d1)) (q (w 0x228a572c8a3113e 0x17544934ae788ea 0x76c31d89730dc2 0x1dc42dc8559128a) (w 0x1d7417c83bf0daa 0x2674069802106fe 0x290c39b8ae7016e 0x25d456d88a3122e)))) (q (q (q (w 0x2b9418784e10992 0x25a448185f712d2 0x25a445183611146 0x106e20d88808c77) (w 0x245c18788b10d19 0x228c31d83d509c2 0x2b8a346c9690bee 0x25a448b868d12ae)) (q (w 0x17dc451863b07aa 0xe0450a463b8ede 0x17dc48b830f05f2 0x1a364b589690a5a) (w 0xe04491899305f1 0x14d40de868d136a 0xf6c1ea84cb0a5a 0x228c4b485f7122e))) (q (q (w 0x20fc211468d92d6 0x257a440c875136a 0x1d742658537057a 0x8406985350a66) (w 0x11dc1bf82f9150e 0x1cdc4b58475016e 0x17dc440830f1486 0x245c451896910ea)) (q (w 0x25ac3468475133a 0x138445189690c76 0x18ec4c6876a8c77 0x17de2fb8ae112d2) (w 0x13ec27e813910c1 0x784532463b89ea 0x17de24f85f68d1b 0xb2a430c1cd0a41))))))))) (q (q (q (q (q (q (q (q (w 0xfec53648818472 0xcbc451c47508e2 0x87a48bc39f0736 0x257e2b9856d047a) (w 0x109a4b4c28704b9 0x16c243fc39d10fe 0xcc418c496b8a76 0x15ca4b9c429084a)) (q (w 0x8f42b9497587b6 0x15ca536c3db0ada 0x2b6e1ed8a6d043e 0x76a570c1a10441) (w 0x982571c2db03c2 0xd8448b4ae582aa 0x13ec0bb815695cf 0xe0c2a4415789ea))) (q (q (w 0x2bae18a84fa95d3 0x55a576c31305f1 0x88c12e4aef862a 0x29640ac812d02e6) (w 0x51409e893c95e3 0x2bd625f856095e7 0xefa306c60d0b89 0x1afc2b24af786fe)) (q (w 0x2bee30b81d495f3 0x206257ec20b0499 0x2bfe26c84db14fe 0xc544c6887f13bd) (w 0x106e1fc841a90ff 0x2c0617184d11279 0x109a27cc31509f1 0x1692581c33d0666)))) (q (q (q (w 0x7142a4450f8a1e 0x2c1e2158426960b 0x11c2584c1e714c9 0x2c2e51783df07f6) (w 0x265a586c3fb07bd 0xdec29a49978272 0xe43ae4b0f8a5e 0x1bd2588c7c10dfa)) (q (w 0x1c0201dc03b0086 0x2c4e01d8761006e 0x1d0a58ac08b0829 0x2c5e3e087610176) (w 0x14ba58cc48b096d 0x2c1415545438a86 0x16da582cb0f0a5e 0x2c6e15c89839306))) (q (q (w 0x4da58ec825026d 0x1b5c35d4b1f8ed2 0x5cc0ee46bb8ade 0x1b3c2cd4b2182f2) (w 0x25e64bc82aa8d9f 0x13da591c0b9062d 0x8fc1534b25898e 0x5e40b981d8964f)) (q (w 0x2cae1fd83dc9653 0x2c9a0cac19512f1 0x13fc5394979846e 0x1d5421f871494e7) (w 0x205421f8726964f 0x14465818510965b 0x130a581c47f0e7d 0xe52597c5cd0d42))))) (q (q (q (q (w 0x122c3a34b318696 0x15dc3fa4b3388fa 0x2cde25f87b4966b 0x1092474c57511d1) (w 0x25dc1534b39812a 0x6660cc854292ef 0x2cee0fc81fb163d 0x2832541c36b1505)) (q (w 0xd2c2314b3d8bee 0xeee1dd82f8967f 0x11ba428c1e110a1 0x49c1094b4181a2) (w 0x17243058623029a 0xa5414c800900ca 0x18fc309863303aa 0x1d92093c18f05aa))) (q (q (w 0xebc549421388fa 0xcf419888568c27 0xd544f783c8867b 0x2d0e0a9821e9527) (w 0x3c25a2c50d09ed 0xa545a3c7370562 0x278c13888cd017e 0x69c010801d0eba)) (q (w 0x23141b18535030e 0x1b541ec83ff0eca 0x231626386d70402 0x2c7c2848b4309ed) (w 0x14d422b81bd034e 0x22a25a1c4c70792 0x2d0a5a4c62f0272 0x23142b6858706c6)))) (q (q (q (w 0xc4454982f90dae 0xc462638769062a 0xea462c36507b9 0x231450f403b80a6) (w 0x131c3b482ef0626 0x16c42408b46918b 0x102442f86d90b5e 0xc5c1eb856d0aea)) (q (w 0x1d94251801f0046 0x231417c86d506ca 0x942978b0f0a6e 0xc443b084c70ed2) (w 0x15b42c38b428903 0x131c17986d707ae 0x86435d825c918b 0x2a4e096851314ae))) (q (q (w 0x13dc0be81830075 0x2c7c2b7821f02a6 0x287c2108a930b16 0x231417c85410702) (w 0x69c00e83170eb2 0xc443b08769034a 0x120429a83c9037a 0x784029403b898e)) (q (w 0x1d6430a81d51626 0x14d40c381a5003a 0x12ac19a832f0902 0x2e409c83130622) (w 0x1dba01dc4c70076 0xee01d83118b72 0x12062a0850705f1 0x120428982ed08ad)))))) (q (q (q (q (q (w 0x8642b786d70b0a 0x67c1e48157163e 0x5dc3b48025034a 0xec42b84c709f6) (w 0x115e30f85c4833f 0xec42b854b0edd 0xee263819f0a5e 0x67e089826b0ddd)) (q (w 0x120625f88730a51 0x1c72255c3c71441 0x144a21ac7bd086a 0x10cc39a454b8672) (w 0x10fc39245858862 0x1d6621f87168c2b 0x201a439c3c10ae5 0x96a2c2c5850c2a))) (q (q (w 0x61c0eb46158446 0x2a4e0498762918b 0x1dc25a1c1a503b5 0x5dc0ee4b478076) (w 0x845684b4b82fa 0x11bc5994ad1933a 0x18443314b4d88ee 0x43408a86f48c23)) (q (w 0x11f41a8886a8cc7 0x2d3e03680b486a3 0x299a565cacb0df5 0x12a458a4a67880a) (w 0x24062508900962b 0x19ea32ec4d90cb9 0x12a452e467b8946 0x297624f888e8953)))) (q (q (q (w 0x287a580c1251601 0xb845154a1f9232 0x282e26b8a0a9457 0x29aa51ec2df1479) (w 0x43c2934a6b8946 0xc0e25383028a4f 0x2bca510c4a11441 0x134c34e4af3823e)) (q (w 0x247e250891e8d3b 0x294a4e3c4a3138d 0x12842554a538226 0x128625085528957) (w 0x154e2e185db0089 0x162e36b858b0add 0x215a5a8c47708dd 0x12fc2744b53862e))) (q (q (w 0x2d5e1af891696ab 0x2d6637983a70e85 0x2d6e0ee814f026d 0x144a5aec319084d) (w 0x132a5afc4f70172 0x2c3c2a44b618ad6 0x20a409b4b638a5e 0x2c8e59184fa96cb)) (q (w 0x11d25b3c3630b7d 0x20125b4c4cd0ad6 0x155c1cd4b6b8aee 0x2dbe1a5852496db) (w 0xe7219fc33f0031 0x1a6a278c1dd09e2 0x24c12e469b9626 0x2a4e549871696e3))))) (q (q (q (q (w 0x13225b9c21d0d75 0x8744c2858b02a6 0x2dde1e3856096eb 0x4dc41485771049) (w 0x2dee26c813696f3 0x16225bec217026d 0x15dc3de43fd87fa 0x10d621a87ac96ff)) (q (w 0x11c25c0c3db0ad9 0xd8c29a4b8381a2 0x17042ef808e970b 0x2e1e1b28a2e811f) (w 0x2df2574cae90a65 0x2e2615782ab058e 0x2e2e16282170549 0x263a51cc5cd1471))) (q (q (w 0x263e21284290662 0x162610e82170b11 0x1c5a5c5c0cd1715 0x7042974b8d8126) (w 0x5f45af4b8f96c6 0x2e4e0a781dc9723 0x2d425cac15504b5 0x941cd4b518782)) (q (w 0x2e6650288ba972f 0x23a623088e90b65 0x223c42f868b0db2 0x22b645684b69737) (w 0x1db2125c3010495 0x93a01dc7710076 0x2ca45bd4b9d8416 0xa145bd4b2992f2)))) (q (q (q (w 0x284c4f54b9f8502 0x8401289889427 0x2e8e3f681369743 0x18da5d2c0bb0e8d) (w 0xee417c4637831e 0x2e960628ba4974f 0x1c92462c1391189 0x1eda392c08b00fa)) (q (w 0x270a5d4c7a7031e 0x17dc38f8bab887e 0x17dc5d58732975b 0x2fc06287369757) (w 0x2ebe05e873e817f 0x1c9438e807f0f59 0x50c03e872c8e4b 0x2ece40c81369763))) (q (q (w 0x20ba57dcafb0b6d 0x11ba5dac7bd0286 0x2ede1ed89bb131e 0x2ee619783371079) (w 0x9425ddc1e705b1 0x2d841574bbd8116 0x28bc06981a70a6a 0x13a42ba891096c3)) (q (w 0x173c4c585991152 0x16844f5491190a6 0x61c0ea4bbf96e6 0xedc2ad4bc18556) (w 0x14bc2a78b8e9787 0xe1e1c38548971f 0x152614482810129 0x154028817b03f9))))))) (q (q (q (q (q (q (w 0x1bbe13686ee82f7 0x26625e2c21d0ae1 0x232c23149998262 0x71c0e08054978f) (w 0x2f2e23b80ee9793 0x1f9a5e6c5f710bd 0x8945804bcf8736 0x8040f281e30b16)) (q (w 0x22a40ea8061000e 0x1eb4471814304a2 0x162a5e8c58d097a 0x1f0a4e7c6bb139e) (w 0x273c100821d1636 0x16dc30b862f17a2 0x147425e858d0bee 0x12fc40284e10396))) (q (q (w 0x145c29688008a3b 0x273e1a184bd0a6e 0xe525e8c62f1151 0x156c3f383a111ee) (w 0x281c29b89cf1786 0x23de2fb8763021a 0x12bc34e86b9156d 0x163c47b8437090e)) (q (w 0x17dc403877d0fae 0x26c2271c4e309fa 0x28fa47bc5a90b26 0x180c32984c506e2) (w 0x2adc25c85c50252 0x223c45e85b70c8e 0x1d8a4e7c43b086e 0x28e44e74a3f821a)))) (q (q (q (w 0x10dc21d8a3f156e 0x201c3be87fb0fae 0x2f4e2fb85b70c8e 0x2f562fb8a3f1385) (w 0x180c2cb85770989 0x21c25ebc5c50d3a 0x120c5eb82750afe 0x214c5e98bd5090e)) (q (w 0x1f5c0f281e311a6 0x17dc403877d0ff6 0x13c42958bc297a7 0x13c61db81db0736) (w 0x15d45b589eb0f85 0x214c16b85990572 0x17dc2db88d30c8e 0x2f563b1810d0a57))) (q (q (w 0x8042ba856f16d5 0x18bc42988a90b32 0x2f662fb85b711a6 0x9e45ec8bd50f59) (w 0x2f56403850102c2 0x29de2bb857f14ed 0x2f6e15c896f0f85 0x16cc2da81b514ed)) (q (w 0x2f7e0da85b097bb 0x2adc16b81290b26 0x2f7424384af0ca6 0x16dc4f1864711d6) (w 0x1f5c5ea843b086e 0x17dc403877d0ff6 0x7845e9879517b6 0x194a5f0c4bd1002))))) (q (q (q (q (w 0x9ec51d4be38906 0x16744e08a7297cb 0x13141d2864a94e7 0x16c427885770fce) (w 0x21a40f481b50e06 0x29cc13a82d317ae 0x214c5ee84870906 0x2f544f188d311d6)) (q (w 0x201c3be87fb0fae 0x2f4c3ca8bdb0bee 0x2f8425e880103c2 0x14f42da44f19006) (w 0x131434f8653090e 0x10ec21b857714ee 0x14f425785b28a7b 0x45433044af85b2))) (q (q (w 0x7dc0d187030f86 0x28fc16c453d971e 0x2f6c2db86470c97 0x200425e853d0bee) (w 0x14f627888030bee 0x61c158888b16d5 0x1f0c0ea82d50b32 0x174432388530f5a)) (q (w 0x16dc4698bd91552 0x140413c85f70a52 0x13c440384bd027a 0x166209ec53d0f2a) (w 0x454167870309c6 0x4a43298487139e 0x12bc15f82c114ee 0x234c32388eb10a6)))) (q (q (q (w 0x1fec3eb85b713c6 0x4f427885f70efa 0x201c401843b086e 0x1b7615f86dc89c7) (w 0x166424382cf139d 0x29dc09484e50ca6 0x61c15f82c103aa 0x10ec2718b8f095e)) (q (w 0x1df43fd87d7086e 0x13c44008807097a 0x191c29485d1027a 0x214c4f188eb0b6e) (w 0x14f43ca85f711a6 0x13940688bc0895f 0x29dc1a885970ff2 0xac415c82c10f86))) (q (q (w 0x12bc29387450c96 0x234c2e8864710a6 0x1e5409e85290b6e 0x201c3be87fb0a7a) (w 0x76a09ec4f10bee 0x16a42cc4351971e 0x138e2be8a2a895f 0x13c62ba89eb16d5)) (q (w 0xb6a293c24d0f59 0xae4325453d947e 0x1b5c06983dc8c97 0x8744de858b1426) (w 0x238c32589cf8f86 0x28fc16b4a738a7a 0x2f62554c2b914ef 0x1eb429188671506)))))) (q (q (q (q (q (w 0x10dc21d88f70b56 0x1f5c2ce85990a56 0x14a4358877d0ff6 0x6c455b88d310a6) (w 0x17dc2db864705ae 0x16b4545855a8a57 0x1a722d6c5f70a6e 0x21a44338437090e)) (q (w 0xe841d38bce91ef 0x16b4291834311ee 0x14042fe861d03da 0x76c0c3852b09fa) (w 0x28fc55b82d70362 0x1df43fd87d70396 0x191c0f085290d62 0x14ae40185f70b6e))) (q (q (w 0x13c43d6814317b1 0x17dc46988530b32 0x222c100852691ef 0x14742918187054e) (w 0x29dc15882d10b5a 0x1e5447b84fd09ca 0x201c55487c30a56 0x78431785290d62)) (q (w 0x17dc2db864714e6 0x4f425f88051006 0x2acc14c44e5897a 0x147628c81b51636) (w 0x194c0c783ab03d9 0x6ac2fe81290c3a 0x15bc25d82011636 0x15d42be8593090e)))) (q (q (q (w 0x12f428e85b10b6a 0x223c45e85b70baa 0x9e413689e311d6 0x273c1698275059a) (w 0x191c53984e511c6 0x1fec3eb85f70b6e 0x201440384bd0efa 0x276a09ec13d097e)) (q (w 0x27ac10e858b0342 0x64e0c981d489cb 0x147624384830ca9 0x4f4293c5b91005) (w 0x14ae1b28534827b 0x27da30ec47d0ff1 0x121c5f148f78876 0x27de2fb86b8939f))) (q (q (w 0x15540ee4a738c96 0x1f0a2aac8b902aa 0x4ec4544a7394e6 0xb0c2eb874494ef) (w 0x28fc16c8a838562 0x2a2e4008a7313ee 0x2aa62cc843b0a05 0x28fc16b88f511c5)) (q (w 0xae40f087ff0f2a 0x4f454589f70a4e 0x2ae451f8ab69567 0x1fec29388071566) (w 0x4f426086030efa 0x238a559c9f71516 0x2f6c0ec82d702aa 0x2adc55c87950346))))) (q (q (q (q (w 0x200c2dc8807147e 0x1fec4fb8ab30f86 0x180c40087ff0efa 0x2a2c0f0813d0982) (w 0x4f447a87fe9517 0x15dc2bf8b2e9567 0x2acc47182d6965f 0x180c55c8795147e)) (q (w 0x1fec2bb857f0986 0x784403813d0efa 0x9945ca88e29567 0x165a5c7ca3f05ae) (w 0x10ec42d8bc1864e 0x81c55f89cf0ec6 0x2f3e3be87fb0fae 0x162c35082250b99))) (q (q (w 0x7945e788050986 0x1b2c1008b8f0f2a 0x6d442f8b1b0d1e 0x1fec2d885b30a32) (w 0x4f43ff84bd0efa 0x192c55985f71516 0xae440185b9100e 0x17dc50289f70f86)) (q (w 0x10ec5e084ba8c97 0x1b2c36c85b3139e 0x1e5455f885f0d1e 0x78455988e311ea) (w 0x28fc16c8ab705ae 0x1f5c29388070bee 0x4f43ff877d0ff6 0x5545c84a0593ee)))) (q (q (q (w 0x1552559c8f51172 0x2e3e09e87ff097a 0x5360ea80090299 0xaac50380d10c39) (w 0x185c0a681870a32 0x181c5c787950b6e 0x9b413c84f10b8a 0x200c2fb853d11c6)) (q (w 0x201c25e877d0ff6 0xb0416187450a4e 0x192c50282b1057e 0x13c609e8a8b13ee) (w 0x2aa228cc50915ad 0x173436588710d5a 0x1e540f2885f165e 0x78416685f71236))) (q (q (w 0xb04293880709e2 0x1fec3258a05057e 0x2e1209ec13d0efa 0x15bc1008295030e) (w 0x36006814a89e3 0x25da0a5c0610429 0x19c51545278342 0x192e01480e88c3b)) (q (w 0x25de2e286070299 0x842502c3c10ac1 0xd844204a8b88ae 0x26744aa839a9553) (w 0x267e0aa899e92ab 0x99447181551309 0x2e16358852095af 0xd7c50b89ef0a59)))))))) (q (q (q (q (q (q (q (w 0x285e1ec8a9493df 0x2a2a54ac36516c1 0x158c13c82c100d2 0x1afc29e82d9156e) (w 0x217c4f186ef0c7e 0x4f43be87fb14aa 0xac4476453d8bee 0x18fc3d682d9043a)) (q (w 0x201c2fb885f0dde 0x200c5398a3f0b72 0x28fc147853c9517 0x2a2c5b5880514e6) (w 0x14f640185b9100e 0x28b60aa82651459 0x1fe41af8a1710e9 0x1ff63fe847708fa))) (q (q (w 0x21a42d883a1152d 0x13a427e85950b22 0x23d43ff81dd0272 0x1b6435282d711c6) (w 0x4f442f85290c7e 0x7842dc88070bee 0x28fc3e182b90a7a 0x1ff450c4a179006)) (q (w 0x1b6437c89c29433 0x5141844a7390be 0x14fc27484e705ca 0x2f0c32486b709fa) (w 0x15fc29b8ab90b9a 0x1ffc3fe85b30b6a 0x201c09e877d0ff6 0x78c0f281e10b72)))) (q (q (q (w 0x200440181e70e06 0x286427846b78716 0x1e5415c86b7098e 0x16dc2ea885f0db2) (w 0x14f450b85290d4a 0x200440187c30bee 0x173428e8a7289e3 0x1a3c55b82d711ee)) (q (w 0xd3429246b790be 0x11f424384f1031e 0x2ae453987e70cbe 0x28fc55b82d70d6e) (w 0x1f5c4fb85290d62 0x17dc09e877d0ff6 0x1f0c15c85b9100e 0x285c3ca81e303ca))) (q (q (w 0x2ae21a6c8030a7a 0x158c30482070ce2 0x2e6435f847d0906 0xd344028b6b13c6) (w 0x1f0c15c8a170f2a 0x17dc09e877d0ff6 0x14f440185b9100e 0x14f40f0896e869b)) (q (w 0x132427244f1869a 0x18fc16b8ad711c6 0x16e42fb84f110be 0x1396401834d147e) (w 0x13c642f8a73126d 0x197e42f863f0d6d 0x1d1435bc0d11121 0x11f424587e70ff2))))) (q (q (q (q (w 0x78c278865f08ee 0x1f5c272879503ca 0x201c2fb877d0ff6 0xd3451f853d0b72) (w 0x2a0c1a644e59006 0x29e2278c80109ca 0x25042d64703876e 0x17dc42f86cb0b52)) (q (w 0x8040e6824c8b5b 0x222c15387950f5a 0x16b4290818703b6 0x16dc294862f0d62) (w 0x139415882cd09e2 0x16e440385f7027a 0xd3451f853d03c2 0x2d043a244e59006))) (q (q (w 0x11f424583c10ff2 0x4f452a8b9908ee 0x201c5b5834d0bee 0x200c27288050b72) (w 0x16640b68128827b 0x10ec3658a07139e 0xb34438885f0b5a 0x2dac09e82bf0582)) (q (w 0x14f40f08a3f09ca 0x17dc3be87fb0fae 0x4f640185b9100e 0xd364cc81a11651) (w 0x2912272c1511689 0x4344d844f18bfa 0x784455453d893e 0x15041aa85328bfb)))) (q (q (q (w 0x15cc36b83dc8f2b 0x1ff61d388668f5b 0x200647588f911d1 0x4a20a8c15103b9) (w 0x21c2de488b939e 0x1c192893a9123 0x16cc1b983f700b6 0x36c07e84b70972)) (q (w 0x174c45e86d901ba 0xa5c31c86330bde 0x127c15e80bb0916 0x210457b839a80b7) (w 0x13b4191850481b7 0x3042de40dd89d2 0x2242282c5c506e7 0x10ec25a45ef8106))) (q (q (w 0x18e60c789828c67 0x1722448c63f05a9 0x6240ea48e3807a 0x23a639287628313) (w 0x24de23e80c51001 0x250629a8021122d 0x24da4c1c9cf157d 0x75246cc0c511b2)) (q (w 0x7563748af303ca 0x24de0dc81c10a65 0x19d21ddc3b90775 0x19d614c829500ca) (w 0x219a4ccc4771385 0x60434349f788ee 0x1a1e08b80ee8303 0x12fc4f186af0a49)))))) (q (q (q (q (q (w 0x286635680dc942f 0x8fc12d4a458b9a 0x238c55f4a738472 0x2a2e0a786149507) (w 0x14256bc06d0591 0x1d4a072c0b501ca 0x9b439e4af78aee 0x1b2636482149653)) (q (w 0x166a5a2c47d1029 0x2d8636582d70b56 0x2432259c1a10965 0x17a40654b8f8562) (w 0xdc42da4b918b86 0x2f0e1338abf0ca6 0xf4c06585eb0ced 0xb8420c4bcf80ce))) (q (q (w 0x77400b4bd385ba 0x2f560f0813903a2 0x2f5e09180650d91 0x16ca5ecc1eb05b5) (w 0x99c2e24bdb88fa 0x2f8601f8b9097bb 0x2aea5f1c2170595 0x10c3fa4be7807a)) (q (w 0x2fae02187f697d3 0x1fa25f6c4050b11 0x12dc25d847d074e 0x18ae23e862a97df) (w 0x1fca5f8caaf0eb5 0x23bc38e4bf38086 0x1dfc5c848ef929a 0x1c9404087169723)))) (q (q (q (w 0x7cc5c94081881a 0x2fde01b871097eb 0x1046345841108c1 0xf9c1b5803d1275) (w 0xc942308463079a 0x278c43389c311f2 0x4da1e6c0bd08fe 0xf320fcc1f903f6)) (q (w 0x1d3c40d87df0f0a 0x10444cd4bf99066 0x2092208c9c3111e 0x10c3b749199232) (w 0x2ff60218b1e97f7 0x1d425ffc47d0e09 0xe9c3134c018586 0x122424286548c4f))) (q (q (w 0x1f644e387de890b 0x9e436e448985c2 0x30161618b989807 0x1d72603c0c50821) (w 0x1bf2604c7c10086 0x10c3e04c0b806e 0x303e1008634981b 0xcb230ac1530c29)) (q (w 0x73c5014c11863e 0x304e06282b90cc2 0x305626b84d30b2d 0x26c260bc20116e1) (w 0x26c63b9875b04da 0x30663fc808b0f5d 0x279a60dc1531309 0x279e2d785b306e2))))) (q (q (q (q (w 0x219c47c836b08c5 0x2e2260ec47b13c6 0x66c1554c1f8336 0x1d141e688049843) (w 0x1f5c3fd877d0ff2 0x30961d080589847 0x4da613c6dd0a39 0x3143d3423d847a)) (q (w 0x30ae00a80509853 0x2b5e0778ad701d5 0x3aa616c0230711 0x301a617c48d00de) (w 0x20d2618c81508fa 0xa0c059495192a2 0x177e2ef80908167 0x2dc2619c5ef1571))) (q (q (w 0x2c261ac27f0432 0xa40284c3780da 0x30b661680ee9873 0x32261dc20b0c69) (w 0x19c064c5c30bd2 0x43c08a86f28bd3 0x30fe25e84ec987b 0x1672319c3a50c65)) (q (w 0x13b2620c26d0862 0xb1458f4c438602 0x2ca43aa4b1f858e 0x1eac13687f69653) (w 0x2b0c1368b64988b 0x10bc1d288689587 0x31260878742988f 0x20243bf87d910dd)))) (q (q (q (w 0x5d60ba81589897 0x3aa626c47d101d 0xf0a627c2c90386 0x18cc4e384b50746) (w 0x314e1e2893a98a3 0x105c2098063011d 0xa760c7829c811f 0x10c423e830318a1)) (q (w 0x234c46d885f0d1e 0x31460dc81368607 0x249a62acbfb0fe5 0x1f4c3aa87730176) (w 0x11ce1a1847298af 0xf4262cc10313b9 0x44c38b4c5b8ce2 0x10fc3fb4c5d821a))) (q (q (w 0x10fc3e94c5f8e46 0x1c4c21f86f098c3 0x12dc25c8c5f074e 0x2a9c0de83c898c7) (w 0x3186630871e98cb 0x1d0a633c48b0ea9 0x31ae0218c698916 0x1fa2636c47d18c5)) (q (w 0x212425b4c6f8086 0x42c08887169093 0x1bd408386f08223 0x101c03941118222) (w 0x1322638c0e901de 0x236c4ae4c7393e6 0x257603f88d31336 0x257263ac0430fdd))))))) (q (q (q (q (q (q (w 0x10cc08389c308ee 0x257649185328867 0x31b45ff8b2d17dd 0xde40134c6398c6) (w 0x31de279842898db 0x31666308c59164d 0xdc38280c50df9 0xbcc22c4c7981fa)) (q (w 0x31f61b0898c98f7 0x11b262bcc571069 0x16c3aa4c7f819e 0x1f4c3f2878b104e) (w 0x1dd41b088d080b7 0x29fc39d887b0a96 0x152e270831515fe 0x16c230ac12d0c29))) (q (q (w 0xc54213473b8aee 0x21ee0d385348eeb 0x116235ec85f0d79 0x116621284290662) (w 0x2402581cb030f89 0x11f45cc4c818cfe 0x2c41ff80749907 0x1d60498b71084a)) (q (w 0x32163fb80390e25 0x321e4ee86e30e8d 0x2d62644cbf9101d 0x2d664e188690916) (w 0x151c2a283811791 0x322e01185be9793 0x62646cbad0fa5 0xcee02780550676)))) (q (q (q (w 0xcfa647c68f18c5 0x71c1c3433f8306 0x2061228080838f 0x284a1c3c4a31661) (w 0x127447b4a13842e 0x278626a89e091ef 0x13c2597c125165d 0x1f645c844f189aa)) (q (w 0xc3624f830c9663 0x2dd2101c1230405 0x126446c449f825a 0xf3624c83cc91b3) (w 0x18ca2b6c4c70ad9 0x128c59f449d893a 0x18ce26b8b2e8947 0xfc224cc4990c55))) (q (q (w 0x129c12543f1821e 0xf3608183cc8497 0xb743f1891f0fad 0x6f60de8136894f) (w 0x223a315c2fb12cd 0x2f4c3eb49679902 0x7160e28b62965f 0x1f0a59fc15516bd)) (q (w 0x438d47c38862 0x2d7e500873e8e37 0x2a2a5b1c14f03ad 0x5dc2a54a8b825a) (w 0x28720bbca7f15d6 0x1b5450f454b8856 0x2d925bac3db13a2 0x200a5c8c6010862))))) (q (q (q (q (w 0x1f4a401c8390862 0xe437e47c38f86 0x272c2734c818f82 0x1cbc4ee84bf00ee) (w 0x10ac59387170e66 0x159c4cb84ec9397 0x109421383c105f6 0xd8c4ae8a14932f)) (q (w 0x324625f899692bb 0x462649cba103b5 0x15e02b80530052 0x32562648a130b15) (w 0x26a264bc21d13e6 0x248a4d1c21d1346 0x76c299839b0382 0x1a1a64cc1a506c6))) (q (q (w 0x2afc48646878052 0x270c28e89cf0dba 0x327615882a49937 0x325a648c0931921) (w 0x43c0868737019a 0xb5c15c87d0993f 0x2a32650c5930aee 0xa402a4ca3819e)) (q (w 0x77a653c117194b 0xf343994ca984b2 0x1c8438b87150e4e 0x20b2655c7290e32) (w 0x1dac3a6880d079a 0xf363c187dd102e 0x1dc43b189670ec9 0x308e611876292cf)))) (q (q (q (w 0x14f2656c0cd0e6d 0x224c4064caf8562 0x3e2658c7cb0ed6 0x11d423883c108ee) (w 0x10c4212813c81f3 0x5d40294cb38856 0x78448d4cb582e2 0x316438b4cb7921a)) (q (w 0x2cb262cc0770126 0x24c38b8c610dc6 0x26c22c4cb980ee 0x17841e8809107ca) (w 0x18c2e580010cee 0xf0444386e3000e 0x31425b88a70d32 0xf460d2852a8123))) (q (q (w 0xf9603b899b1525 0x1cda295c11701d1 0x192c087c10f021a 0x88c11c823b01fe) (w 0x10c408689668447 0x178608687608473 0x112325c10d0ed5 0x19542ed8c470756)) (q (w 0x1c04285cb0b86 0x19de4148ae68bb7 0x1dc34c88871099 0x1f943c58091096e) (w 0x2463b988150fa6 0xbe4463835710c5 0xf041eb830f08c2 0xc32426c425084e)))))) (q (q (q (q (q (w 0x213403b84a501b2 0x31441480910856 0x24640a87d30ee6 0x1a2c4e1854b08c1) (w 0x266c03b80d9911e 0x18d403b8878894b 0x201a2a5c99b0a7a 0x225c48f44118822)) (q (w 0x218e20480f0909b 0x213235cc6b91251 0x223c434867f0742 0x1dc42188a6b0ec2) (w 0x325c3b587650ec6 0xbbc1fc8b5c90f3 0x25142b248a787c2 0x269421282010782))) (q (q (w 0x10ac21f87170126 0x1dc446989c30d82 0x10fc5c689969253 0x270c4c586c10856) (w 0x259e3b8891511a6 0x259c297854f1685 0x1dac2dd89290342 0x21e410989298996)) (q (w 0x24c5f2871692cf 0xac442f89a30c7e 0x87415782a90342 0x2f8a43cc87912ce) (w 0x69c15782ab0a86 0x48c092856692cf 0xbfc32a85cb1347 0x240448f8089010a)))) (q (q (q (w 0x10c409e4a93878e 0x28043a34ae790d6 0x2d7657387f90862 0x158427f80691535) (w 0x120c2bb85970ac6 0x1b0435789d5156e 0x278c4e1863f0d96 0x203c42f84bf11a6)) (q (w 0x20243ec828f048a 0x1fe63fc8431101a 0x14dc15885770dcd 0x1fe40d3852f0bae) (w 0x132c573881316ba 0x32443a946e7992e 0x10ac21f80bd1956 0x1b0459989c3094a))) (q (q (w 0x234c1e68bf91316 0x32443a743cd802e 0x2f438a874d0ea6 0x270c252842b087e) (w 0x234c4c586c11666 0x21e42dd84cb12ce 0x2e3c155474d8dce 0xd0c2408525039a)) (q (w 0x1abc1ce839b05f6 0x2e5c3fcc4bf13c6 0x317c54dc3b713ab 0x265c04980430de2) (w 0x234c360898b097e 0x279a5aec0370856 0x1f7c62688670aee 0x217c36c8b5d1036))))) (q (q (q (q (w 0x206e21d8437087e 0xffc16383fb01e1 0x10940598b7d07c2 0xa40498117134a) (w 0x2094388873316bb 0x21145ae870a971b 0xdc5c6881b1032 0x5c435842b087e)) (q (w 0x1d3437388790b76 0x2e360f8813696bb 0x1cac0ef81db029e 0x25ec5c64b8f8126) (w 0x10941f082f71236 0x21ac215843f171e 0x6845c586e70b76 0x14a5aec74d16ba))) (q (q (w 0x164c24c4b8f8026 0xac4435853d17c7 0x21e45ae874d0bae 0x2a6c637474d992e) (w 0x132c2dd89671912 0x203401b87051026 0x31bc1d089d492cf 0x16ec407881b10d2)) (q (w 0x1b9c3a6880d1026 0xac439d481b90f2 0x69c29785d70a6e 0x217c36c89671036) (w 0x1d3440984cb10f2 0x1d1c5998c048e77 0x195c24183ce9037 0x84415886231732)))) (q (q (q (w 0x29541008069054a 0x234c360828f0ac6 0xd4440743cf8aee 0x18fc55b83cf097e) (w 0x1e5c0d0824510be 0x103426588130e76 0x325c3a6880d0dce 0xabc0d18c94879f)) (q (w 0x13fc64d46e7843a 0x270455b859704f2 0x18fc46988530aee 0x2a4c3b0473b90be) (w 0x32e4578467b8cf6 0xf0a43cc43f0e9b 0x10543c48307063e 0x24044168901082e))) (q (q (w 0xf0e03b8af0860f 0x214c23d8c15060e 0x234c4e188690cfe 0x259e09e8431111e) (w 0x21aa453c8a712e5 0x259c44785d310f2 0x225c33d4879879e 0x225e3b687710902)) (q (w 0x19fc54987890bb5 0x11e446986c1111e 0x77a4b3c9c308f6 0x225c33d8139172e) (w 0x19fc0e589670ee2 0x11e446986c1111e 0x19ee1d089c308f6 0x19ec3b587830bb5)))))))))) (q (q (w 0x11ec2538c15060e 0x21a433f885308f2 0x72c44788d31386 0x1a72183c13d0862) (w 0xe84112886708f6 0x76c0cb8b97026e 0x14f416d81e10362 0x49417189150b2a)) (w 0x234c4c584ed09d6 0x129e21b885f0c7e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(6,10847144907794660253719),(7,6937391252185562137352696987500616),(11,11677712430),(29,127001244287006),(43,936845489718042760),(45,74960263707529944708153375),(58,65289927187904618030137497),(61,1094495120404332701),(64,83568722632727),(71,465521898161861758626222792861621575417862),(72,22655985215932567859233209173510269771809634566176),(78,8486475169637500305608),(83,70124486732194071539032209),(89,65288746528717261354746001),(92,127008761258150),(95,85768014356507),(100,163425615864568328805763137542),(108,64985297250897379620814874),(109,1080985420496978064),(110,108816532174561988472799270),(114,4482947375374922190413203466494088),(123,74962366992199753001500882),(124,542278793642907660631004151830),(135,1277985),(136,10201727009),(147,155186539809360768382819225098628385595426),(148,14905419600110310195234),(158,1753174),(164,113652309244507546731610184),(165,11289920815357093109783),(166,747804643539490373091471999016),(168,127005405601961),(171,1040455772025569454),(178,12322848430735546228806),(184,126455716888743),(186,126455515504777),(187,74962330121229603585056975),(189,72543223806133317556904076),(192,1040455771153162409),(194,74962440756647601322213550),(196,11142099159290017587238),(200,1342130966160048171),(201,747805852612901954708832616486),(202,102816082665626),(204,1085496717980590253),(207,51680737886233),(217,212523165492200682788326650029407069528578917757329434),(222,1067478468093370536),(226,8855504637700055998634),(227,16108069005),(234,3367567710853278892426797391595888968754085906),(252,1085492866602901649),(257,247607957310063223078939590662),(264,11289668611578937106450),(265,14630494238),(266,11289920815357093109778),(272,1089973926376063130),(273,8929061899622740533281),(279,12214255649),(280,1711543786435682336),(284,599228873367044501126682779670),(286,1103507265045233832),(293,56826809269542822027814563924534640674),(312,423370803921633306),(318,614054529363309102598229131288),(325,133055538471123),(329,7505387856700126030729720984199195),(333,1414162721943142426),(334,94904624852840169098043423),(373,14794739153262386675778),(382,62476170260686008290953803965177364546),(385,299613831962508920996512784418),(387,4908922549543220423065074387345440),(388,12027664488512367419398),(389,12027736546106405347334),(390,3394561215127013769238),(392,2039838),(406,6937420966373282454330931436748870),(413,6494010606654292369548),(414,1094503917571219657),(415,15637610633),(416,111613048217754),(419,13355929156954645700650),(422,9150607480492104474776),(423,1486246156383649867),(424,129207784300714),(441,117570471193471488694116358),(451,12322906976431257542726),(459,13208413748962376736809),(472,1026937277300465809),(477,1085492868750647441),(481,8929260061856581926935),(484,1094504467595583690),(486,22107821764914138112058021551229620814088224636959),(487,5030607100017042615589631634948128),(488,129207784661167),(489,12470512453668838203410),(498,55313927587465191147913240),(504,51682952544285),(510,134706416476340),(517,73752592532275843088703636),(520,5030567456313671398602503425875994),(525,1026940026482221263),(537,986340001279369241),(538,9150548930945954291766),(552,1121521666105114777),(553,136354006221005),(554,136354006220952),(555,11326751249810657181730),(556,9150553451042148909206),(569,990912328638873675),(576,4243233078744483151910),(578,15052993575241854238749),(580,1053962165746786371),(585,14832844956),(586,13893157019),(588,7785373756),(589,3394597274163891191830),(590,1585333595462557769),(591,74962366987671961165291689),(592,1022601344229814078840305811543),(593,12765628834750780792858),(594,64983231206553371181047834),(595,181107275875860895144859821807447379880346014716313632),(596,12618090908207934595091),(597,34760011924705551143452694),(599,13872496538914858180664),(601,103366643802269),(608,194620672491619),(609,194621209362531),(610,194621209395299),(612,15705358563),(613,16242229475),(614,16242262243),(625,2454461274469120495468819977404434),(626,1121523315976298665),(631,1049465722005741770),(632,32947139636544433371283490),(636,1044962121573064870),(641,1621353597059530792),(642,16616688732437931716369072554770653190),(647,616567892894588971334980010152),(648,9150634525731381903510),(649,1117024664621220008),(652,1085494518957334697),(654,1837523629790265410),(659,102816284008621),(660,3473502),(661,56825306493165181198278796),(670,4026990623),(671,1639370194860736556),(673,1085496717980573866),(674,131957302051020),(675,131957302050988),(676,136901614280855),(677,55311824505503557521498138),(681,23576488659887274332389382),(682,1085494518957400239),(687,14020043460559512240179),(694,1099011915513651410),(700,13872496542212319518776),(704,13724918087124272185396),(705,1121529913046376658),(706,136353804386393),(708,1103498469489172659),(709,1117026313418735794),(726,72844274430690835927859232),(731,3539038),(734,1751936541212688390),(735,126458200187082),(736,1769950939722170374),(737,1787965338231652358),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,1823994135250616326),(741,1842008533760098310),(742,15089887040847405711394),(743,3449143),(744,3481903),(745,3514655),(746,3547451),(747,129205234262173),(748,3186959),(751,118477903405421912725274630),(752,13825064993),(754,3514649),(755,3547417),(756,205517995937372218446829543430),(757,3350811),(758,3416349),(759,14351864157160289329175),(760,3383583),(762,2547999),(763,95),(764,132505044304017),(765,14499591230488700059682),(766,175933739196472),(767,226503153811488),(768,963869287847886934),(769,3187043),(770,133606032556210),(771,3186983),(772,916177787583101432530488442964),(774,11031603344631304355874),(776,2711851),(777,1085496716705767622),(778,8929264565456276480169),(779,3547439),(781,2028436570609217775577336796954655),(782,282280555275775397087943393307),(783,3186995),(786,3350835),(787,409870998947749905),(789,129207314800711),(791,3547447),(792,14315123807345938333762),(793,4464639043075850993704),(794,423371354281492506),(795,32644945066126123295170586),(796,3948026603128125538351),(797,571996609764109550677930729494),(798,10551929453568162258970),(803,3547457),(804,3187015),(805,15435874337),(806,3252579),(807,208914994790459),(808,3285329),(809,14942313105852063088706),(810,15052993570294320398402),(811,3318099),(814,133056746512539),(815,20106601909963823850541815018348101664),(816,51681006321696),(817,1179681),(818,3383631),(820,423388948615282714),(821,3514703),(823,396364600662482975),(824,3187027),(826,52174511276858908223245567086349860904),(827,1117013118003921016),(828,102266997989527),(830,1693481561117065304),(831,3514711),(834,2842945),(835,8117414155484147163281),(836,1121523315976364201),(837,3514715),(838,175933739196448),(842,1040450275608510671),(843,1441184320109936669),(845,13825851536),(846,2454431560583041301546289728946210),(849,133606502392039),(850,3481959),(855,3416427),(856,3481963),(858,12618523257621661278278),(859,990912328437817501),(860,423369154452783121),(861,1117026313418776754),(862,544992735825428536),(863,3416435),(864,3449203),(868,282270278373146871829142585350),(870,1121529913046130869),(871,36574286111356581564579872),(872,120410483581133),(874,133605831188693),(875,133605831123122),(877,8560329705974331457736),(878,1842027227269890082),(879,3984920102270660771869),(881,10551947470165694996502),(882,190221619118106),(883,74962366969657562588635290),(884,282280554095039643588122443794),(885,2170465435547780508135207559380998),(886,2809950),(887,544987235649716256),(892,14020070482157679116345),(897,1085496717511090321),(909,163425616602537183590800834566),(914,963870386016215063),(925,20106906168397147226431776990867767328),(934,3189344163711677046704752174380095440102359064),(940,83571004612638),(954,1040450275608486038),(967,75264635327071961598066839),(969,1067478470241165512),(970,1085496716705767594),(972,133603280773303),(973,14698545359),(974,132505581248713),(975,127008023109713),(982,1094498968896454834),(993,1117010367815032890),(1020,283149326845843278343845746204485307719712),(1022,423388947809566737),(1024,1032515441575013017177448480794),(1025,136355549724761),(1037,8043483044207406071898),(1054,1094495120471548102),(1055,125359158403281),(1056,13893189833),(1057,2629919),(1058,1117019161626460249),(1059,11437373169657520209951),(1060,106394622792095407073361952),(1061,3247018814125625311254),(1062,103370832354893808502767703),(1063,129206509478033),(1064,238056146141216),(1065,3449209),(1066,4464634531777025081376),(1067,1094503917638443206),(1068,1026940026482163865),(1069,193519952723999),(1070,3984911084076289884192),(1071,3383390),(1072,109411771653782901061181479),(1073,74054823978158554413744268),(1074,2028466290842674116885172300431366),(1075,51683221176352),(1076,51682952740896),(1077,6107627552),(1078,16309330098),(1079,2028448957264014187371642338213922),(1080,544999332895195192),(1081,133605830836307),(1082,1058466873409683663),(1083,968389932254576791),(1084,337600321797937455472611981971416404418592),(1085,129207784521915),(1086,1094495670428688586),(1087,1040456872678252694),(1088,103915862720668),(1089,113813212455110),(1090,1026937277166215368),(1091,3547423),(1092,11142297321521979711530),(1093,247616118039010507887974088738),(1094,131956026343517),(1095,3506270),(1096,226503422312496),(1097,3468397745861227175958),(1098,131951864815675),(1100,101167351095319),(1101,108205613165563492789141574),(1102,8412670174545569169553),(1103,14698537158),(1104,1040440377856114857),(1105,8412701700842472407194),(1106,7637848342013284106256),(1107,8929260079450915717270),(1108,1396182408629731366),(1109,175925820325936),(1110,36574249217868434145509408),(1111,118211527385238),(1112,8892366596800853450951),(1113,132506923163821),(1114,1526756559844163590),(1115,2629947),(1116,1044962122311065775),(1117,1711434386572542012),(1118,3514721),(1119,2892097),(1120,3481935),(1121,4464630029825859649565),(1122,96768767647783),(1123,3383643),(1124,2892123),(1125,1562782060006162458),(1126,3416379),(1127,2580767),(1128,1040449725382910154),(1129,3440734),(1130,3383607),(1131,2629943),(1132,126042102344528122318643231),(1133,3449175),(1134,2810143),(1135,3383639),(1136,11812593837),(1137,14942159963120948469778),(1138,1040432131183337622),(1139,1117010367546597430),(1140,963870386016665623),(1141,3416445),(1142,12617998514),(1143,136351656902713),(1144,1062978718233223343),(1145,1094504467595583658),(1146,127005875372207),(1147,1585333594590093344),(1148,3416411),(1149,2842967),(1150,1094503917571162290),(1151,127008023118031),(1152,12618090910408166268950),(1153,120960977617103),(1154,1044962120432017583),(1155,127005875364010),(1156,127007217606831),(1157,7896143326083057901743),(1158,51681073430560),(1159,51680267993117),(1160,1042418959786412277014991396902),(1161,1053905541636317214),(1162,1089999759597133854),(1163,1026941125456904346),(1164,15369650290),(1165,12550799535),(1166,118761684885527),(1167,12618090910408166268998),(1168,129206173802669),(1169,131957301846188),(1170,131955691233424),(1171,11585037195888474431514),(1172,337600321797930029041633982064091711406110),(1173,11745411121),(1174,792727553399988360),(1175,3383667),(1176,3039553),(1177,522468138336845856),(1178,102816753819802),(1179,129206173704365),(1180,2213875032012842336282),(1181,247613398103517356855681761286),(1182,247607957051759260403119570950),(1183,120960976576539),(1184,8670996659618042208458),(1185,1693419988129865753),(1186,136347294523422),(1187,1117021357562339383),(1188,1666398390298755122),(1189,121510196510876),(1190,136349642858551),(1191,265738769112760346),(1192,9150639005139001606187),(1193,120960977617099),(1194,114363102355634),(1195,1085492868750647503),(1196,1062978719844098255),(1197,13208332681418425950255),(1198,1080993117078126762),(1199,1094498968359354550),(1200,15772278982),(1201,15772434587),(1202,1089992070801309908),(1204,1121496924475826326),(1205,1711431637256339501),(1206,11745411115),(1207,129205167063215),(1208,13651108582383788974135),(1209,1035946125889749142),(1210,1094498968963571890),(1211,411078048925814595148352666896638757109794),(1212,102816753819818),(1213,11745444009),(1214,11585073225236054728730),(1215,13355929156954310008879),(1216,96218610188433),(1217,247616118039010507888309690402),(1218,1094477526137757862),(1219,1058466323049865370),(1220,1094495120404332698),(1221,3449191),(1222,127008023109834),(1223,8412710711340798935190),(1224,8412710711340798976150),(1225,1085485721589465289),(1226,11812593819),(1227,7505377983709173572520184189345890),(1228,121502343823392),(1229,423355959239458838),(1230,13960339611),(1231,129208119910575),(1232,126456253759655),(1233,203417369329699),(1234,1035928531555958934),(1235,238048294404128),(1236,1094477526070509718),(1237,1094477526070542490),(1238,73450729886136926427529384),(1239,1094495120471548054),(1240,9150404767373192331294),(1241,1094498968963555482),(1242,1058466322915647686),(1243,819734300642893855),(1244,819750799357165599),(1245,120410617782426),(1246,1094498968359362743),(1247,2842911),(1248,544998783139381304),(1249,51683221241888),(1250,1035945575999725768),(1251,481935743771099215),(1252,6107578442),(1253,2194747647783684571283310387231292583988572693950753931288),(1254,127007620407462),(1255,1824012830908153922),(1256,14765744338),(1257,175925618802717),(1259,1121529913046163637),(1260,1080993118353457354),(1261,134702725243050),(1262,86441664356061815668711446),(1263,1040449725517127830),(1264,32947139672586426409041964),(1265,3407966),(1266,13960339531),(1267,7707602883516972952303497768403010),(1268,259998239548003133278107533346),(1269,1099011914909311159),(1270,4464630028177397710880),(1271,1080993118353580239),(1272,909820593754554513),(1273,1094503914618151066),(1274,1085494518957400233),(1275,121502343757856),(1276,12987052815129656950809),(1277,51683154133024),(1278,423369154989801494),(1279,1873549128207368224),(1280,51682952347677),(1281,423371354281426970),(1282,1666447868389384290),(1283,63778922938460),(1284,252563344724350999822212415494),(1285,297140974714950986839901093940),(1286,51683221241881),(1287,1026942225639629000),(1288,1950088878576943126),(1289,8966135536155247419546),(1290,15772287183),(1291,4243233078744483184682),(1292,123323642009937538569273382),(1293,1058466873409683661),(1294,118761685434451),(1295,1117026313418997970),(1296,27808651550416138681237526),(1297,103366642786331),(1298,152227352245898735853383168924944594676844371489284072748893200456),(1299,6107627551),(1300,8966104026902922125513),(1301,282280555275775397087943393298),(1302,1040432130981044275),(1303,120410617757883),(1304,1085496717980950733),(1305,120960977551517),(1306,15839617250),(1307,1040450275608436886),(1308,2028471242602572963445848871862306),(1309,175925887434777),(1310,32040223946947669793529928),(1311,14362001441),(1312,8929206035155875692742),(1313,1026942225773822109),(1314,59485386955573298366970991795922845730),(1315,8966203116541158547657),(1316,1085494518957662409),(1317,262473513392659557448776220706),(1318,14905419605058649391138),(1319,972895730301067417),(1320,4280068014049029750816),(1321,544987238132842521),(1322,522480785271013458),(1323,8560329705972183711912),(1324,1089973376687325334),(1325,175934275977248),(1326,3506207),(1327,1085496717980852429),(1328,1121521666105204940),(1329,175925820325920),(1330,175925820260384),(1331,134706416558269),(1332,12766061181414520012826),(1333,4243215057748501389391),(1334,1094498968963571893),(1335,1094478076094898330),(1336,1121529911972421813),(1337,103916131229862),(1338,9003105606939157643476),(1339,11437526291494759424041),(1340,129207314809039),(1341,1080992019110232241),(1342,63140763971218915807341201539184787522),(1343,1044962122311327951),(1344,1058466323519676623),(1345,247607957051781782249547227154),(1346,247603725700719154157431570448),(1347,1103511116020621519),(1348,113812741775442),(1349,8929061902373466005673),(1350,8412701696994047139994),(1351,129208120172751),(1352,1094503916765667511),(1354,129208053096635),(1355,1085495067505197165),(1356,73451135912689123112706255),(1358,1950089428668301334),(1359,1085496716369977514),(1360,103366643802266),(1361,1058448728716075162),(1362,66526560649241),(1363,1094503917571096746),(1364,14698537161),(1365,1711427238203187229),(1366,11812593707),(1367,927841582420713503),(1368,132505044336785),(1369,9150666051479267631279),(1370,123615100291544634567647238),(1371,175929981050912),(1372,14315123789751940145186),(1373,122407096840658888262115334),(1374,1441184319908610073),(1375,14905419600110645796898),(1376,102816485294234),(1377,9150404814659709632569),(1378,1666398390298886226),(1379,16711598134),(1380,1094503917571219669),(1381,927841588460568607),(1382,132502896590993),(1383,1085497816351367338),(1384,132505044115611),(1385,126456052441258),(1386,132502896558225),(1387,544749838682580024830702329996),(1388,28413151371729298268962848),(1389,8966135553749580988598),(1390,175934544412704),(1391,1085497266527871025),(1392,1089973926376104090),(1393,1441248099434954784),(1394,1040432681274695830),(1395,117655865090080),(1396,8855495622802609111210),(1397,1040455773166624934),(1398,8523422700980582056135),(1399,8523413693780991590574),(1400,8929260061856581927062),(1401,255045873673483133110347685906),(1402,13651113095330943262802),(1403,1089956879851757596),(1404,1878064824006098994),(1405,423364756406353958),(1406,11437499272096421175334),(1407,125908511481958),(1408,3652689537967054798854),(1409,981886983817895994),(1410,8855495625550381531290),(1411,118210788769881),(1412,1441184319505956881),(1413,8929210537655118815386),(1414,133055739773139),(1415,129207784546474),(1416,113262181089338),(1417,13825605679),(1418,12617969311018801094687),(1419,927843788289327131),(1420,1585318751786762269),(1421,51681006338090),(1422,1089970077414260850),(1423,851283145185796126),(1424,12416573609),(1425,1040455773099507878),(1426,1094503917638443174),(1427,1116978479696125980),(1428,1116992773615460380),(1429,121510666354899),(1430,1117012564556595289),(1431,1540348726613663766),(1432,65889777844154731103141894),(1433,14631010397),(1434,1089984367642452046),(1435,8486321992267675230262),(1436,972895731106365592),(1437,1085466478122246174),(1438,6174736409),(1439,74962256293718160435437736),(1440,990912328639144093),(1441,15772025007),(1442,136354072559709),(1443,129208119345182),(1444,1950150455992967218),(1445,15637799081),(1446,115459191160925),(1447,65288783476248604570755208),(1448,120406858768467),(1449,73450914556265487358607560),(1450,13208386729564038815782),(1451,1058471271456170138),(1452,7600761199081351217184),(1453,8412539555311223431340),(1455,6862891408644775559200),(1456,124531165881500667216330784),(1457,824255500577489065),(1458,1116991675178483832),(1459,129208053055695),(1460,8634098664021563957402),(1461,1089988765688963158),(1462,1085495617194115249),(1463,13355924648408021327914),(1464,968375087236792473),(1465,9150679559526753444023),(1466,1117026313419055319),(1467,13651113095330339184727),(1468,9150675030637351862389),(1469,124806650757288),(1470,8412557571359201657000),(1471,1116992770998689846),(1472,1099011914909573335),(1473,990912328102273181),(1474,1914089222441812010),(1475,129207314825403),(1476,68915671624569631903293594),(1477,842273747780321437),(1478,8892357563210970554536),(1479,7674638261116592070796),(1480,9150548929847785488473),(1481,100617126535337),(1482,1040432681274720431),(1483,13960339627),(1484,544998783139414076),(1485,73448811005867911578877978),(1486,11437499272096421175318),(1487,1121521114201645228),(1488,133605361377451),(1489,927840490828922958),(1490,981870484633411611),(1491,8892357580805304287377),(1492,8633913996085943459883),(1493,8928908745346887942176),(1494,6862873409089941487648),(1495,6862891406993494630427),(1496,69518842685763405895426071),(1497,1035926881885814886),(1498,9150620988537844391975),(1499,8966144560948835467414),(1500,1094495120404390089),(1501,1441184869261770769),(1502,11437373169657520111647),(1503,1094498966815842487),(1504,13872496542762075299913),(1505,34711779049106740402409148945044988408885317853218),(1506,1099011913835569335),(1507,232760536037143348928926007322),(1508,1080994218401595537),(1509,6936696433977169379421),(1510,413),(1511,34457706651298201522634779),(1512,1950125162796302374),(1513,1540282755446235158),(1514,6308634663),(1515,34456821090472030252523526),(1516,1441182669835862033),(1517,208914994651196),(1518,117269494108169190139822114),(1519,1711431634102132781),(1520,1825612478804273427332050008104978),(1521,544985588664074297),(1522,175929981108249),(1523,122407096840666035289055259),(1524,1089984367172116511),(1525,1117005965338992671),(1526,1103503417291497651),(1527,106393515834296710929317905),(1528,113261911916591),(1529,131955220144159),(1530,100617059377297),(1531,1089950282311655455),(1533,16106774575),(1534,810742502201614383),(1535,119856431865872),(1536,16107405373),(1537,15089981642829000548386),(1539,28413151371728746969301023),(1540,113262180384815),(1541,837748699420811295),(1542,927843781712404511),(1543,806196014372839450),(1544,56831352556529929865878990329846833225),(1545,3468397745862233817119),(1546,206716307021912),(1547,968375087236587571),(1548,8043744286519219970071),(1549,8966158054153451397289),(1550,423388397919535130),(1551,68915671624571281170735258),(1552,103366643785882),(1553,599228873367202127113573752864),(1554,6493974569610130817105),(1555,30226576909058900492615714),(1556,6863008500583537827867),(1557,7674750846159474008204),(1558,584374197137547170308611612812),(1559,66196547657538609962229900),(1560,614084150370359577527967809567),(1561,2028404385075001414378051304939543),(1562,1094492919233421465),(1563,65288783476248604570755222),(1564,936836693960564872),(1565,4243174508307478405146),(1566,10470162465),(1567,1612413468081176614),(1568,1693419987324821559),(1569,13208332681419566997542),(1570,1117005969499996217),(1571,423386199030833184),(1572,113260167282721),(1573,539769061058762446553242501160),(1575,544750745893543643508466991252),(1576,1026919682966642856),(1577,19109680895795185690677187267669409798),(1578,16107814959),(1579,94909827478753528008081455),(1580,47524931419262886766112815325591052312),(1581,14352080346988189212690),(1582,1245217),(1583,1117005967486820430),(1584,1116994972370542650),(1585,871584749101432061770966220832),(1586,1094503917571096749),(1587,136349911810141),(1588,113260167405646),(1589,927827291386798111),(1590,995408229000495244),(1592,56826155070416369027842188),(1593,8966153572544257908890),(1594,1035941170838364191),(1595,8523418197380820164758),(1596,5801308944721869864786460504481814),(1597,1117012018358452376),(1598,127008291610831),(1599,990912328639266973),(1600,927843787483856927),(1601,544998783139405884),(1602,1117005966950203423),(1603,708167594684214036332414230550),(1605,126458200187035),(1606,9150422813659686715424),(1607,1020137553815677694758861127712),(1609,1094495120404119727),(1611,9150679561725776683162),(1612,131957167612079),(1613,16617256711713401682501861754007732256),(1614,842270998262923325),(1615,9150679561725776683041),(1616,96722994631038068396335136),(1617,1026941125121343645),(1618,936845490255011985),(1619,936845490053652625),(1620,824257149844930711),(1622,102814739316764),(1623,12684034079),(1624,69521278245982927002533910),(1625,115458788237401),(1626,8486439118297606791308),(1627,842269343894437920),(1628,47524931426699291824819364668362719256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561602,get4 s2561602 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561602 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1142cac27917b1 0xad415985d90b9a 0x152c00386310caa 0x1dac65880c5183a) (w 0x1e0c3ee88170f96 0x4e40a782f7094e 0x29641f082fb0716 0x32e42128427114e)) (q (w 0x10ac21f84370876 0x217c2e9863f10d6 0xf3c18381cb111e 0x10c44fd404590f2) (w 0x2b3c298414f827a 0xc1e0d283630736 0x10fc39982b91905 0x229c049886b18c2))) (q (q (w 0x21e4022814f060e 0x1161e785bb0996 0x48409182710ef1 0x129e218886a829f) (w 0xb6a298c275157d 0x194c55f890d1806 0x2adc4e483490caa 0x1db21a4c85f0c7e)) (q (w 0x3142ecc761138e 0xe6c3e045db81b2 0xf044e489c70686 0x1f0c04983a1084a) (w 0x21ac5d688670856 0x176a33dc7cd08fa 0x32cc1e089c913ca 0x219c2e983a11972)))) (q (q (q (w 0x21ac23e843f111e 0xf3c33d84a7027a 0x164c55f82da8bb7 0x219c1b589e70ca6) (w 0x18fc23e8ab71392 0x10ec21b885f0db2 0x1f0c65c8cb30782 0x223c2e9886b087e)) (q (w 0x14543e387bf0ef2 0x79433a467b802e 0x14d40c38b1a90f3 0xd0c4d282010ad6) (w 0x32e465983c11392 0x4f421f888f0ba6 0x176c33d886b0862 0x14ca33dc3cf008a))) (q (q (w 0xd8c5a1839b0aa2 0x11f43fe4551834a 0x69456686fd0f82 0x7d45c945518aa2) (w 0xd460d28350912f 0x1c5c062847d0949 0x10c421f813d186a 0xd445bd855113f6)) (q (w 0x176c33d88971166 0x1161e785bb008a 0x165c2d881b50d39 0x15dc15c8661156e) (w 0x1b64365863f0906 0x21a44e1836f10be 0x20343bf87d90aa3 0x4f421888130f8a))))) (q (q (q (q (w 0x19ee0fa8b628bb7 0x2adc5cc843b1305 0x18fc15c873b0cc2 0x9e4625496790be) (w 0x6d421b843b090e 0x2adc5cc82d70b62 0x15dc15c86610aa2 0x1b6431f877f0fb2)) (q (w 0x1f14409880d10be 0x30422a8c3cf008a 0x79455f8c9b0cae 0x270c3308483156e) (w 0x217c31f843110d2 0x1f644eac88f0cfe 0x15743e2877f1012 0x27ee18f84ea93cb))) (q (q (w 0x1dfc3ec869d1896 0x7a465387049527 0xe840ee81391526 0x2f9413c872703c2) (w 0x121c2418ab705ae 0x198431f898b1666 0x217c46989c310d2 0x279400b8a9b8572)) (q (w 0x1f14406813d0862 0x19d40e68a9293cb 0x120c16b81e303ca 0x202415c8661156e) (w 0x234c4c5885f0c7e 0x21a41b785b70baa 0x20342ae82451386 0x164c4e785b29527)))) (q (q (q (w 0x198455b82d7157e 0x217c36c863f0572 0x5c5498acf8876 0x1f143bf88090fb2) (w 0xf5c458855a9527 0x32cc21385110a6e 0x7842c98cb90b62 0x1b642e9842b087e)) (q (w 0x223c54d86610a7a 0x225c3b282b910be 0x1f142a889e51526 0xf3c022880b101a) (w 0x9458540458b76 0x1df439d8804879f 0x144620a8b2f0ffe 0x2cd43f187890cbd))) (q (q (w 0x1e2464d45518aee 0x165c2b283270fc6 0x234c36088690aa2 0x7940f186cb182a) (w 0x18fc16b8275121a 0xabc158820110be 0xf041b080250556 0x270c23b846f08e2)) (q (w 0x13f454b4551802e 0xaaa3ffc5970b62 0x154402243cf879e 0x2a841588cb68aa3) (w 0x24322a8c5511163 0x2adc15885b31306 0x1df43eb87fb16d6 0x18fc21d8431079e)))))) (q (q (q (q (q (w 0x2e3a3bec85f0db2 0x2c743888bab03f6 0x24a41d080371292 0x11c41e0847710ce) (w 0x74100821708ea 0xaac154819b004a 0x1df446986c10b76 0x1fd23bec0450aa2)) (q (w 0x15943f187890cbe 0xd8401282af0402 0x135423784710782 0x1b642d985b108ee) (w 0x164c42f88d30d82 0x243416b81e303ca 0x217c31f877d0562 0x22c42a88045002e))) (q (q (w 0x19fc1e185108aa3 0x217c3658c15111e 0x21c21e1c3c1002e 0x270c13d8be50b56) (w 0x259a288c85f0c7e 0x1cb439987210e32 0x305404985110e3e 0xf0c578885f0d96)) (q (w 0x260a1e1c551002e 0x1e0c3e58a65156e 0x11dc1e1846e8a23 0x1f321e1c0451386) (w 0xae43e587d115ea 0x11dc32fcca10b66 0x18fc23a84710782 0x234c360885f0db2)))) (q (q (q (w 0x12fc4b387cc8e5b 0x158409182e309a2 0x1e24567477d9292 0x22c63e888230fc6) (w 0x1df417184d10a21 0x328432f88b10ac2 0x217c36c863f0876 0x318232fc8d30d82)) (q (w 0x11dc0498b990572 0x197c1e0846f1966 0x1df6218813d1162 0x16ba458c36508e9) (w 0x11dc36c863f1942 0x217c29684710a6e 0x132c1e1877d06ca 0xf0e0228551002e))) (q (q (w 0x1b742e68bdf1219 0x295409282e30a3a 0x305423783270782 0x11dc13a82790b2e) (w 0x21a44e086cb0db2 0x1df62bb885f1386 0x4a409c89fb139d 0x148c0c3818d03b2)) (q (w 0x9e42d385910686 0x2adc16b87ff08e2 0x262c35784770742 0x78431f86cb0db2) (w 0x234c4f189c310d2 0x20cc15c866110be 0x20b441187e30f12 0x11c23bec77d0fa2))))) (q (q (q (q (w 0x1df44e1847706ca 0xe6c1ea89568efb 0x1df41e147ff8b7e 0x1df62dd80450aa2) (w 0x76c0f086611621 0x259e0128361159a 0x259c26583510e59 0x1142a883c30efa)) (q (w 0x163c52a43c38b76 0x1ccc39789cb097e 0x223c2e98c61108a 0x154621f88d31316) (w 0xa62396c9570739 0xc04288477d856e 0x1f02288c2dd027a 0xd8416e877b13aa))) (q (q (w 0x3054209831f0a22 0x21a431f86cb0cfe 0x116c42f888f1386 0x211600b813d0862) (w 0x21142dd8c9712cd 0x11c41e083db192e 0x1141e1855d08de 0x13242468a1e908b)) (q (w 0xf6c21288b118b2 0x10c421f85d3027a 0x325c4e1888f0856 0x211423b80450786) (w 0xf0e4ab8398808b 0x10fc61183e50849 0x5c4e1842b0862 0x211605b80cd1666)))) (q (q (q (w 0xf3440dc81b1025 0x211459983e31252 0x4f21e6c045019a 0x10c421f8cb31972) (w 0x203439d8812908b 0x1b2c4358c150fb2 0x1d3409e473b90be 0x174c39d8431087e)) (q (w 0xf3400b814f111e 0x2d620a7c045016e 0x297449443cd8b7e 0x2ccc25b88bd079a) (w 0x8c01080cd159a 0xf362dd814f008a 0x1cee218890f0e89 0x1c9c39988c3164d))) (q (q (w 0x78439d84250126 0x11401080cd03b6 0xf3421f842b029e 0x2ccc252881a879b) (w 0xf8c0668b331252 0xf3602280b7079a 0x176e1e6886b0bb5 0x221c07e886b0ec9)) (q (w 0x1dc0498c630d32 0x2dc2ed8ad1114e 0x114010814f159a 0x17c464745db8b76) (w 0x2b444538cb90126 0x176c218843f027a 0x53c0228021159a 0x1d3a0a7c3cd0b76))))))) (q (q (q (q (q (q (w 0xae4501818f1402 0xe844ce43cd96be 0x2b344348b590bb7 0x8406783cd002e) (w 0x1cee06983cd816e 0x46c0f08a5b00e9 0x197c00b8acd03b6 0x18fc65983c10aa2)) (q (w 0x10ac05b885f07ca 0x84218813d087e 0x99429e4075819e 0x1d439d411b8572) (w 0x1142dd814f01a6 0x132c4b1804480eb 0x6ac374407580ea 0x844ed858a829f))) (q (q (w 0x1d4022821d13d6 0x2b9c4f243e58992 0x2a4a2a8c3e500ea 0x1d41f2865f90d6) (w 0x36623e80d88e77 0x2dc2db88871972 0x1d45498551008a 0x1cee39d843f07ca)) (q (w 0xe845ff899d17dd 0x217c43489c30d1e 0x36433087c48e9b 0x10fc2db88871972) (w 0x2b340ed81e10e9a 0x154402280b70042 0x3661f285bb0e76 0x34c09e84310799)))) (q (q (q (w 0x2dd42dd80d9008a 0x36603a84c901b2 0xb2c09689791359 0x8406688ed1242) (w 0x197a1e6c21d0046 0x1141e6813d0862 0x26921f2c07501b2 0x221c4228cb90ad6)) (q (w 0x21ac21f89630b6e 0x3641f283cd1526 0x2a7a1f2c04500ea 0xf942a8c0230042) (w 0xf9606c85bb008a 0x11ac62385110d69 0x191c23b8c69182a 0x16dc4e1885311b6))) (q (q (w 0x2d9c09e843111a6 0x2742a68a788a23 0x11ac24b82ef0802 0x14cc2a0851107b6) (w 0x5c0118021019e 0x3642dd8045079a 0x156a03ac3e500ea 0x154403a43cd8742)) (q (w 0x1162dd804501b2 0x1d5c3b683030ec1 0x1d611c80f50eca 0x84c3b684a30ec1) (w 0x1d408680d98eca 0x1b2c60a89e311f2 0x271203aca3f10be 0x1d41db8051002a))))) (q (q (q (q (w 0x3174331810f0052 0x10c451f407581fe 0x3d403a85ba81eb 0x29ac3b04075808a) (w 0x4343b2876b0ee2 0x28fc2188b6701eb 0x2cea03ac04500ea 0x97a11cc663021a)) (q (w 0x8e45c5827f0446 0xedc5cb8055196a 0x198c07f88a70052 0x1d462e8093021e) (w 0x43a03ac0450b76 0x322c07a4239819a 0x267207ac13d0862 0x24c33188a7076e))) (q (q (w 0x16ec03a80f518ba 0x9e435e4075808a 0x280c032869d0dd2 0x30540c786390a76) (w 0x3d615c885f0d96 0x27840a281e30311 0x1d84180849d011e 0xdc407a876d16ce)) (q (w 0x12642da857f0afa 0x1a3c10984b50572 0x234c46d885f0db2 0x1d9421885b70c2e) (w 0x4343ae87570ebe 0x26c2ae8245027a 0x25ca07ac64b18ba 0x11841a183c11562)))) (q (q (q (w 0x28520c4c47d0dca 0x14ec0ea425f876e 0x75615c818f0c72 0x5141828c3f0a59) (w 0x127422f88650686 0x97c4b987610782 0x15f429b81d50eda 0x12642da80c70afe)) (q (w 0x157410982b90312 0x262c42f86d90d1e 0x23e42db861711a6 0x1d7c3b3876513c6) (w 0x24c086875d0eae 0x31742dd824501ea 0x327c022864b0cc6 0x1d603a8045002e))) (q (q (w 0x112c42c835b1519 0x2cc60f813681eb 0x24c4d2821701ea 0xac423b8b9881eb) (w 0x1dc41ef83cf1682 0x30bc086876901ea 0x3fc62e86630052 0xd841cc40f5821e)) (q (w 0x24c4d24145876e 0xc040a287608313 0x1c047414585f6 0x1d7c2188145082e) (w 0x4f2047c10d0eae 0x234c46d808f0312 0x16ec12280f50446 0x192c62e809b0cc6)))))) (q (q (q (q (q (w 0x287a047c04500ea 0x3d623a83650992 0x4340a286ed0825 0xf041ed813d0862) (w 0x3fc0148c2f01ea 0x192c087866318ba 0x11403a85bb011e 0x11403a810f019e)) (q (w 0x23e25f8b6e80eb 0x1db448a8b6f0ec1 0x124207ac10d0eca 0x3d456b81458daa) (w 0xee41db89e30d5e 0x65c0d080550992 0x2b340148b43030e 0x192c0878c5d01fe))) (q (q (w 0x1d4022866303ee 0x7dc4ca40f58b76 0x1d402280f50cc6 0x4343b440f58b76) (w 0x15400a8ba68313 0x2b34014892d185e 0x1d407f85bb03ee 0x624087866318ba)) (q (w 0x43c067804501ea 0x314a022c04501ea 0x1fe441a40f58796 0x2fac1db825f172e) (w 0x20ec2dd80370e26 0x1144178773021a 0x75460987d283ab 0x1e943b9810d102a)))) (q (q (q (w 0xedc3cd41d5808a 0xc0e3898beb0447 0x16ec18180370f49 0x75402287a50ee6) (w 0x1194100887283ab 0x132441a8343053a 0x1fdc1db825f0736 0x31401b80430e26)) (q (w 0x1a2c2ea8c970fa6 0x1dcc2dd888f0b6e 0x11440a81d50f4a 0x233415c88d883ab) (w 0x1e9433b8bea853b 0x756022877303aa 0x7c44868b7d1939 0x225c414891b03c2))) (q (q (w 0xe6608683038342 0x201c2df83c714d1 0x10a417d8480879f 0x265c52c841b0272) (w 0x1a2c4c586c1079e 0x224c44788d300ee 0x20a41838835097e 0x31441d84cb105e)) (q (w 0x23c41a43078fa6 0x7dc5668b43030e 0x278c35780390e26 0x20541cc83070fee) (w 0x7543b9810d105e 0x23e022883b0b76 0x1ffc1d089f708d9 0x1a9a183c3610736))))) (q (q (q (q (w 0x120406e830506e6 0x7840b481dd0272 0xae4330853d0a96 0xc0c3e983070fee) (w 0x20d425f88d31316 0x132c41d808f07a2 0x20bc41487e50f16 0x7540228773021a)) (q (w 0x434048408f8b76 0x1c4a048c55d0ee6 0x2f1c0c38039159a 0x318a181c0c50696) (w 0x2b345b28691186a 0x20d40d288b3053a 0x104404887f70606 0x2054062847d1862))) (q (q (w 0x225c3b9810d048a 0x16ec02287d30572 0x8c40da827c8123 0x201c23b84330b6a) (w 0x5a44b38c9308e2 0x14f431f86d903c2 0x1dcc086885f0cc2 0x1b9c04887d30572)) (q (w 0x16ec12281d5011e 0xb0c39f408f808a 0x7560d082ae8123 0x9a161c0d31615) (w 0x34c2384303819a 0x2a3c266430786b6 0x6060c086148733 0x23a21e7c3610585)))) (q (q (q (w 0x50c45440818102 0x104610288a887cb 0x1e843dc83e51055 0x10ce576883c87cb) (w 0xd9a235c1a115a5 0x17dc4d8451186f2 0x15462ec87648a97 0x17662fb80c508c1)) (q (w 0x1dcc38b82b914a5 0xae42a546158bee 0x19de08687648cbf 0x1d1a35ac10d0ed9) (w 0x17dc4e146e78202 0x1cee086876e8ddb 0x303c5cd474d8dda 0x17dc330479b8bee))) (q (q (w 0xbb417784908cc3 0x1e960fb88f48f43 0x270c29e88eb0df1 0x28aa37cc5f713c6) (w 0x5123fcc49d0a72 0x51635184c70706 0xe8c1d282311415 0x219c32388eb07de)) (q (w 0x16dc4f1849910d6 0x28744e443ef8bee 0x185432f834b0126 0x1e6a30ac7610eda) (w 0xae430a86a3818a 0x15f43fc85b48c2b 0x126447588bd018e 0x278c44785510f36)))))))) (q (q (q (q (q (q (q (w 0x17dc3b687670aba 0xae420687730ff3 0x1a8c23b86150bc2 0x18562dc84770572) (w 0x1a8e06288cb0bb1 0x6d427385911155 0x127443289e1060a 0x262c063857d0b6a)) (q (w 0x272432388eb117a 0x223c469879b0932 0x1dcc3b585b713c6 0x1d9c3af87570ec2) (w 0xc162fb82b90d46 0x14b429984bd030e 0x12441b4838306f2 0x51404e83c107f6))) (q (q (w 0x1e8423b86150a2a 0xae437c46158b72 0x1a8e3b28677102a 0x185623b85b90c2a) (w 0x1dba3ffc2b90f35 0x3143ff481b8c2a 0x204423b881b108b 0x13642c546158c2a)) (q (w 0x4fc128481b826a 0x21143b0486584de 0x21ce46688d8908b 0x1fe63b982b90ff1) (w 0x1be2453c6d917b5 0x1fdc15c87610bc2 0x1ffc06287f89163 0xa7408689fe8ff3)))) (q (q (q (w 0x10343fc47ff8ee6 0x1a8c0a284771162 0x283439846a388ee 0x16e43a648b18bee) (w 0x185421584770d46 0x1d3642287e88d47 0x1fe4422c6771385 0x17dc215840d0e9a)) (q (w 0x178414e89fe8e9b 0xa762fb84770ec2 0x15f424e8a2b0609 0x126445e80c709ae) (w 0x17dc2ae888f0f36 0x1ffa063c40d0572 0x61c06343058bee 0x14542968533097a))) (q (q (w 0x10ac23b829d060a 0x21141bc838306d2 0x124421584770e9a 0x17dc35186150802) (w 0xa762dc87f2818f 0x113421584771161 0x31e30a80c70b72 0x22f441a89f90e5d)) (q (w 0xc162fb888f138e 0x18562fb8b2d1385 0x136409784db14ad 0x1c9c5968a0c8d47) (w 0x2cf4391472f8bee 0x27ac10e81848e9b 0x149c53982ca830b 0x1d44080876e8597))))) (q (q (q (q (w 0x1fe60f088f48f37 0x1ffe38581430df5 0x1f043ae86270df9 0x3232313c0ff0966) (w 0x11dc31381170966 0x124c07180ff018e 0x189c25987c48c4f 0x124c2dc80e3018e)) (q (w 0x1d3662f874c8c4f 0xc12422c5f710cd 0x87459c874d0782 0x1a6c08b8c090552) (w 0x38c07f80c708ee 0x5c24985b901be 0x1c12182c5f70c4e 0x185413681170d72))) (q (q (w 0x1f1440a8a6f0f5e 0x16e43138017060a 0x38c07f80c708ee 0x37e2fb849301be) (w 0x37c21580ff1331 0xd42f440df8bee 0x1a3c463845f0946 0x17dc1a583a70972)) (q (w 0x28ac06184a2806b 0x10dc21d868b0746 0x21ac52e8867138e 0x16e43e940e38bee) (w 0x11dc206875d01c6 0xc163e687c70aba 0xc142f4c10d0eb9 0x21ba182c0c70f82)))) (q (q (q (w 0x7ac21b843b0752 0x21ac43382bf0582 0x1eac38086f90dde 0x1f543bd87f70ec2) (w 0x1bd230ac5f70fd6 0x1db43af8757006a 0x1c4c38380e2806b 0x185401a80390e1a)) (q (w 0x35c2ae8477081a 0x2dca01ac0c70926 0x98c4c28093069a 0xc1401a821d02aa) (w 0x10dc30e40358b72 0x1dcc3b3855101b2 0xac437c83ee81b3 0xe9447c80d90966))) (q (q (w 0x219c4f184890746 0x17dc23b855d10d6 0x2d9437c8b1e81c7 0xb14158847702a2) (w 0x7dc2dc84b3058e 0x124c1828035069b 0x5440c48136806b 0x7dc25982c5058e)) (q (w 0x124c18280350cc6 0x11dc3fe8704806b 0x19dc1a685f70fd2 0x124c06380350f8a) (w 0x5a0a8c69b006b 0x17dc06380351812 0x2ae40618c5a860b 0x10ec15f84a50692)))))) (q (q (q (q (q (w 0x270c29e86ef086e 0x1fc43b08c450f56 0x1fac3ea877b0fee 0x17dc00b855d081a) (w 0x278c47c80d88693 0x21141d183a51386 0x10dc51540d98bee 0xd2402180d8869b)) (q (w 0xd400b855d081a 0x13a06cc5f708ee 0x4dc24f81fb02fe 0x1e6416280e7058e) (w 0x124c06c821d1036 0x16e4182815101be 0x18fc1188c4a81b3 0x10dc21d83a311d6))) (q (q (w 0x278c42f81e503c6 0x1ebc37789c310ce 0x1d92073c5f7102a 0x39c3cc82b10df2) (w 0x16e43cb87c5102a 0x31c23b80d90fd2 0x2406440d9806a 0x1d7c212807704a2)) (q (w 0xda427140c98eae 0x324215885910e2 0xf04251849d00ce 0x271c47c868f0b9e) (w 0x9b44f1885f11a6 0x1db43b987670eb6 0x17dc62e840d021a 0x35c2ae84770d46)))) (q (q (q (w 0xd406c80c70bc2 0x5fc49640358926 0x4dc24f81790cc6 0x38416282c7055e) (w 0xd410e881b0f32 0x124c06c80df0bd2 0x3642dc8677018e 0x1f044e387cc806b)) (q (w 0x12ca06cc4770193 0x1fdc3b086f90562 0x37c20680e281bf 0xf04063849301b2) (w 0xd426486d5143e 0x4342a840d988ee 0xf0423b80d901bf 0xd426486d5143e))) (q (q (w 0x1544021834881b3 0x5c2648a1f0782 0x37c26481850bee 0x287c1e080d90192) (w 0x132436a80c708ee 0x152064c5b9006a 0xe9c382811703ee 0xdfc1c2867710ce)) (q (w 0x17dc23b84910e5e 0x14040db845681b3 0x166450385b3042a 0x15bc2c58575044a) (w 0x22a4128820100c2 0x50c47586cb0b9e 0x278c42f88d304da 0x3643cb81850f5e))))) (q (q (q (q (w 0x1b542ae8477102a 0x20343e2877f1012 0x3243f485b90bee 0x124c06380350992) (w 0x3264e38830806b 0x1c3a06cc0350b75 0x2dec3b780391302 0x108c25984f3058e)) (q (w 0x3840ea40df94e2 0x1fca071c56b0966 0x37e3e780e301be 0x12cc14f80e1004d) (w 0x29842cf83850ae2 0x1f3c07184d901be 0xb1c272813681bf 0x275c24882f50966))) (q (q (w 0x31c3e780df0daa 0x124c06c80350a22 0x38e62a801681bf 0x37e2fb803501be) (w 0x22c2071c5f701c5 0x322073c44d0856 0x1e84073809d0782 0xd406f80d90fe6)) (q (w 0xd601a881108ee 0xb6c262816109d1 0x19542c986030dba 0x10dc34e89e70c62) (w 0x270c55b83a30582 0x262c43388f70df2 0x43447588bd0c7e 0x278c447885f11a6)))) (q (q (q (w 0x11dc0a287cb0eba 0x1de401a85150aba 0x1f4c3df87c70f82 0x23c2064c5f7018e) (w 0x27206cc38306f2 0x244206fc3fb0802 0x69c29940e784da 0x37c248838306f2)) (q (w 0xd40a287a10192 0x50c5d8876a8193 0xbd417b849082a3 0x31c2dc87ce82ff) (w 0x50c3dc40c78192 0x16e407141859056 0x32406380d901c7 0xd40a280df0922))) (q (q (w 0x193435940358f42 0x3260868772818f 0xf8206cc5f70cd1 0x51601a809d01be) (w 0x1b3a17acb350fed 0x16c3b943058bee 0x994100893880b7 0xd260aa8ae504c6)) (q (w 0x104a07ec5f701f9 0x17dc25d43838bee 0xfbe2fb84b6870b 0x1182209c5f708c5) (w 0x17dc22f44578bee 0x11862fb84b888bf 0x105a231c5f70969 0x17dc20c44178bee))))))) (q (q (q (q (q (q (w 0x10562fb84148833 0xe52232c5f708c9 0x17dc48743958bee 0x124e2fb89c08913) (w 0x27f2251c5f713b9 0x17dc43844a58bee 0x12d62fb85b68967 0x278a25bc5f711a5)) (q (w 0x17dc44744b98bee 0x138e2fb85288977 0xcb2138c5f704e1 0x17dc4cd432d8bee) (w 0x5962fb81648a23 0x294a294c5f70dbd 0x17dc00b45518bee 0x3e2fb800e802f))) (q (q (w 0x2c6a2cfc5f710d1 0x17dc24045b78bee 0x180e2fb8a548903 0x281a0cfc5f7033d) (w 0x17dc5cc46158bee 0x189e2fb86348c3b 0x18e231ac5f70ddd 0x17dc48646398bee)) (q (w 0x19a62fb88008c9b 0x2bea351c5f7142d 0x17dc60346b38bee 0xfc62fb83f08d9f) (w 0x307236fc5f717a9 0x17dc50146ef8bee 0x1cbe2fb8bd28e03 0x304a3a6c5f71091)))) (q (q (q (w 0x17dc61d47978bee 0x20062fb8c868ffb 0x2c62424c5f718f1 0x17dc35e485f8bee) (w 0x219e2fb8a008d7b 0x22b2434c5f7165d 0x17dc03a48718bee 0x1162fb804480eb)) (q (w 0x294235cc5f70d71 0x17dc449488f8bee 0x3e62fb80f89127 0x23a456c5f715b1) (w 0x1a2c25d408f8bee 0x22c633f84168bef 0x20639280810eb5 0x5a459c1dd002d))) (q (q (w 0x237420c48c38086 0x3f43718bae9197 0x236609c80dc91a7 0x20da46ec35311a1) (w 0xa407548e98b72 0x10e421e865491e3 0x10f645f83848873 0x24361d1847b08c1)) (q (w 0x2a2a487c0d11711 0x19c49d491182f2 0x17449d491587d2 0x16e441d43f587ea) (w 0x142414180a69243 0x17407e40a782a6 0x1dc202ec079013e 0x22f42314079821a))))) (q (q (q (q (w 0x2d2494c4310976 0x14249cc0eb107e 0x12e24b3c0f3015e 0x2bc02c497991d6) (w 0x22424c0c03101d6 0x7843264891979a 0x265e0c782709307 0xcc619b83311369)) (q (w 0x1a4219bc47d08bd 0x68465446698cd2 0x70e0e180269333 0x36227dc15509f5) (w 0xf1c232499b878e 0x26c625f8834935b 0x1f3a4dac9bf08c9 0x2e5c01349bf8416))) (q (q (w 0x270e01282c29383 0x6be0db81af0531 0x17fa0d4c9c30351 0x233c14c45ff979a) (w 0x200446987c4919f 0x234e36084b69003 0x6424e1c1a315c5 0x6b41b6834f0c22)) (q (w 0xa6c14b85d908ca 0x1b1436185d50d16 0x14420c8c0c50ace 0x2be425c41ad8116) (w 0xd3e4d384b48537 0x3f21b6c47d07dd 0xee402c45d99086 0x4c40fe40598062)))) (q (q (q (w 0x1ac4271412d825a 0xee603085c683fb 0x27a2308c2290b8d 0x19ac25d49a782da) (w 0x32e03280ca938b 0x4da4e5c47d1089 0x11924eac2c7058a 0x25e42da49d78696)) (q (w 0x1c0c6893c93b7 0x12e446685110532 0x10b421786548533 0x278e245884493bb) (w 0xc04458c8b10975 0x6c4119893c93cb 0x17404f816b0006 0x276a02ec0a105b6))) (q (q (w 0x15dc30a416b8572 0xea41d586308467 0x4060808696927b 0xb5a02ec05d05ad) (w 0x19fc25d46978bb2 0x14924f4c38313b7 0x30643b241fd83fa 0x1f4a4fbc91f082e)) (q (w 0x3143e749f984da 0x284425a49fb9022 0x27fe2bb856293fb 0x9c2500c1870b6d) (w 0x235c53142718416 0x147c3ef48d7973a 0x1712501c2df05c6 0x3ec2f782970566)))))) (q (q (q (q (q (w 0x12941b98bdc940f 0x17541018a070a22 0x69429a4a07896a 0xfc5034a0d86c6) (w 0xb6416d82b504d2 0x2502503cbcd0c7e 0x10f45f2494186be 0x9fc10b825c887b)) (q (w 0x11c44a584749423 0x19ec5c681d89297 0x2d4420a41d9842e 0x19ee25b88db0dda) (w 0x25a0ecc1a103b1 0x162250bca6108a2 0xb62431cbed10c6 0x16e462a4a1d9802))) (q (q (w 0x198c06688f09457 0x169251fc0ff021e 0x95403780a50b12 0x102422285a48b13) (w 0x85c2c4809700e6 0x11f43f4440984aa 0x38e4cc80e28b13 0xa40c1817d009d)) (q (w 0x43c33180cd1712 0x1dba0bec4db01fe 0x198a0c1c0b70a22 0x15a528c0ff009e) (w 0x24c575833f14f6 0xd8440884ab027a 0xe6c17d83330686 0x1dbc01b870f073a)))) (q (q (q (w 0x21141d08077106e 0x3345994057899a 0x1adc3a8433381a6 0x11dc23e848b1022) (w 0x132a02bc01700ae 0x15c1b1887b09de 0x38c2dc8259043a 0x60c15540579332)) (q (w 0x9a0c1c1a700ee 0x14cc0e381830542 0x38c2dc81a706c6 0xbc01483be8307) (w 0xcfe420839b004e 0x38c19f81c31101 0x1e3a0e1c2a10b72 0xa8651782c307fa))) (q (q (w 0x25e42d9847d1021 0x208450b85a50aea 0xac40e1836106ae 0x16e4071805704aa) (w 0xccc1d088448387 0x2ccc42242c3933a 0xe8420f85a510c6 0x2e5c1cf85bf0542)) (q (w 0x85c155801d004a 0x15c26684f704aa 0x96407181830586 0xa7c0e14057843a) (w 0x20fc2d2405780ae 0xd8451f8a6702fe 0x5f419f817b0812 0x95410e829f058e))))) (q (q (q (q (w 0x33407f89990b72 0x43c331802901c6 0x6a4248417b80ae 0x2e5c1bf8093080e) (w 0x3bc63880e90336 0xa40bd82ab0bae 0x3fc0878663019a 0x85c10e899900ae)) (q (w 0xe64575405781c6 0x5ee4b18b0481c7 0x14ba015c02b0675 0x11f4367417d8346) (w 0x60e1428c1a82ff 0x4da0d4c0fd0edd 0x167a0e1c173126a 0x9561ce82178742))) (q (q (w 0xa7e01089071915 0x3aa150c883073d 0xa8417c42c3816e 0x144444c86268677) (w 0x98602b8260867f 0x8742c580d31425 0x312401280f88733 0x10c450882c500ee)) (q (w 0x26ac2dc87f70fce 0x127a07cc0d314de 0x6ec07c8b7b0506 0x34c26389ab14de) (w 0x16e41cc87f7008a 0x1d0c163879881f3 0x99414183f116f6 0x10c42f086ec8733)))) (q (q (q (w 0x1fa423e87f70fce 0xe0a07cc5b901f2 0x237c5e282fb0782 0x2e8c31f85751142) (w 0xb1c1628be510aa 0x87402287990562 0x9ec1f887430226 0x1f9c21880f90e46)) (q (w 0x2d0207cc5b90fee 0x11dc23e87e907b6 0x1d0c3cc82b10aa2 0xefe21f827b07e2) (w 0x98c1cc84f3160d 0x30d45b880930b16 0x3e402283bf0e46 0x3e62dc821d0fee))) (q (q (w 0xa0c09b85271349 0x1cd461a8b710126 0x87440d8a99008a 0xefe645808e8733) (w 0xe8440a866908c1 0x267419980d30472 0xa0c09b43fd816e 0x1b5c279898514e6)) (q (w 0x6ec0128957073e 0xac41fe89ab172e 0x161421883bf0f32 0x206c2158399027a) (w 0x212a203c5b9043a 0x1dc09b82830222 0x4f44d4898514e6 0x263436b82fb09e6))))))))) (q (q (q (q (q (q (q (q (w 0xe841db8957073e 0x206c5cb81bb004a 0x10263cc85b9043a 0x13cc4d480770935) (w 0xe7c36b813d05f6 0x8c1d08957131a 0x1024157899d0666 0x101c2dc821d1036)) (q (w 0x13240d18794880f 0x24c42c858b134a 0x1cd41df8399186a 0x87440d8407008a) (w 0xfe45e243998b72 0x255454c89570806 0x10f21dfc21d1036 0x1e644aa82b10742))) (q (q (w 0x100e21f8113043a 0x1a6400b86471775 0x15641c287131236 0x255415883a1076e) (w 0x87408984030f32 0x16e41df85850b72 0x1b5a1ccc3990136 0xac44ab83fd18e6)) (q (w 0xe64022879912aa 0x3e42dc821d1036 0x27aa1ccc7f301f3 0xc6a1dfc5a1173e) (w 0x24c5bd851309ee 0xac41a7431b8506 0x13244c6809687fb 0x21041df831b177e)))) (q (q (q (w 0x6ec0d38025073e 0xc6e3cc8a73130a 0x43c16b85d90edd 0xc6c15780b7019a) (w 0x1e64158898504ca 0x118218dc077043a 0xefe34783a1111a 0x43c1df85f10351)) (q (w 0x255406980cd016e 0x26f20d4c077043a 0xe7c2df84c90842 0x284c26f8136877f) (w 0xefc0a984f30ade 0x27cc0dd8025073e 0x87418d81a91356 0x2dec30241538f32))) (q (q (w 0x8744d581bb0386 0x26820d4c23f02e6 0x2efc2798b7b0a4e 0x8fc0d48023073e) (w 0x54c131825d02e6 0x3e41cc821d0f32 0x98c0d48a6e81f3 0xe720a9c21d04ba)) (q (w 0x10c41f741738762 0x6ee21883848353 0x6f20e1c26104b5 0x31dc26441bd89ba) (w 0x150a130c97507b6 0x7ec053419d833a 0xae095802a814f 0x292a06fc2ef01bd))))) (q (q (q (q (w 0x134c4d3412b8242 0xe6617089148637 0x27da1dfc1171301 0xb8407a4403881a) (w 0x101e1668bc281eb 0x1d2022c58d0089 0x10c418240758b1a 0x75606981d48813)) (q (w 0xc6a20fc26d0eb5 0x22fc0d4443d83c6 0x12ae36f8bbc8937 0x13be42087930735) (w 0x2f2a15dc2bb12d5 0x144e232845f016e 0x15c21b3c37706cd 0x1f43d745278cf2))) (q (q (w 0x6c07945438e4e 0x313c076401b81aa 0x1c7c13d87d281ab 0x1fa406287c081e7) (w 0x3144eb45518ec2 0x42c1d388448ab3 0x16161138bd68217 0x43a2c5c25304a2)) (q (w 0x1dca2d0c0ff01de 0x27e43d345d7883e 0x1ee413688388bb3 0x19a645e84ba8c0b) (w 0x205435bc26d14c5 0x24615c80908d9f 0xc6a00dc01b01d9 0x7d45c646d78d3a)))) (q (q (q (w 0x1e3e180838283eb 0x1e4e2388b0d08e9 0x28f23cac2b910b9 0x192435347e786d6) (w 0xbcc277852c8d4f 0x6f429a481b86aa 0xd8465141bd8a5a 0x1ee1b2807a8a6b)) (q (w 0x1472420c36510f9 0x212e1f78385074a 0x16d411881b50b89 0x16d616c82d702d2) (w 0xa54095c1ab0255 0x1c5c13d877290bb 0x6ce19281b290c7 0x1482396c30f0e59))) (q (q (w 0x18bc25a48818c66 0x2f405f873e9107 0x1d0a05fcba50f8a 0x63c380488d856e) (w 0x228661487ae9133 0xb5c23081b307dd 0x17b431f868f05b2 0x6ce15b85f30be2)) (q (w 0x1c022f6c9890069 0xdc428f48bf856e 0x58c274436b86d6 0x111c212416382de) (w 0x253451d416f87ae 0x91c45547358e6a 0x2f3431c86b30c7e 0x1f2a48ac2b9031e)))))) (q (q (q (q (q (w 0x1eda48dc7cd097e 0x10c42cf4935966e 0x2a0419882f892ab 0x25ae19483f48663) (w 0xcf6564833d05f1 0x11924c0c47d1251 0x1fea4d0c3c7018a 0x1344404882316ee)) (q (w 0x10c41c144d189ae 0x61c0f086b28ff7 0x269e2158a26934b 0x1b8a4dec2b9052d) (w 0x2c22421ca631086 0x21440ee49d78c8e 0x266e05b899a90a3 0x26741ab802d1381))) (q (q (w 0x27064ed8418805b 0x27ce23b84711665 0x12d24fbc5b90ea1 0x23b410081df1692) (w 0xac43aa80910342 0x2424fcc9f70e7a 0x5a508c2b10f32 0x1cfc3a78a139132)) (q (w 0x840698aa7120e 0x1d5402280b70046 0x14c250bca1113ee 0xc74330834f139e) (w 0x26ac17c80170e7e 0x941ad83d9120e 0x2ccc50b8471169a 0x1ce43a4874b08ee)))) (q (q (q (w 0x27dc3aa80450e82 0x233443c44719422 0x12e4330834f0a76 0x5c39f818f02d6) (w 0xd9448389ab0e9e 0x1141228749004a 0x28442ae89f70eaa 0x1bb2298ca1708e2)) (q (w 0x14c44c487450862 0x11c44fb8755142e 0xd3c5f186ec8a63 0x11c450889f70eaa) (w 0x23b2238c5310e8e 0x7660aa81d90596 0xdc3a18ab10de5 0x1cdc165c7510086))) (q (q (w 0x1d5402281d9002e 0x7663a5875113ee 0x1cdc48382cb002d 0xb2e4fb8755008a) (w 0x175409e8c170529 0x1b842188b2704ca 0x27cc2d988711266 0x24416581870042)) (q (w 0x1d4c57b81d90e7e 0x7664fb875508e2 0xb2e4fb861d0ea9 0x14c43a387970e6d) (w 0x5c39f82cb0ea6 0x1140ec8025120e 0x1d4a238c9f70eaa 0x8c23889ab0596))))) (q (q (q (q (w 0x242165c1d9004a 0x222a238c2b10556 0x7940f1827511ee 0x2f34326834f0d1e) (w 0xb2c59983610e86 0x94483801708e2 0x1d2402281d90046 0x27dc3aa87410e72)) (q (w 0x764594834e83b3 0xd044a542cb93ee 0xac404883070666 0xb2e23b8b330596) (w 0x16b432983470e85 0xe840f08abf0736 0x12e442286350d5e 0x1d3c37684370876))) (q (q (w 0x68401281a7002e 0x1d0439c8749030e 0x764594873d0eaa 0x24415f82cb13ee) (w 0x30cc00b42cb8ea2 0x1d244fc8635094a 0x1cf43aa87410e72 0xafc4fb81d91652)) (q (w 0xaac65688ed0402 0xd3c04882b10596 0x43c4fb81d91652 0x18bc25582da83b3) (w 0x7842ff42ab8c8e 0x237c3238b608597 0x71429743078d02 0x1ec43d48298838b)))) (q (q (q (w 0x89c09080610492 0x1c04313851103d6 0x7ae15c8661069e 0xc5453f85570739) (w 0x11141eb809c8667 0x19941ca409d85de 0x2bfc19d43418d1e 0x232422f433b862a)) (q (w 0x1a541eb833a868f 0x11c629385a4888b 0xdca255c2190f59 0x1412293c0fd0066) (w 0x10c442f4505957a 0x169605b85108a63 0x1b5a1c8c3910b3d 0x8d40d883f3064e))) (q (q (w 0xd3c2ff84b30d7a 0x19a41f7838506de 0x9ec08987e30f12 0x20ea089c733087e) (w 0x17fa089c11311d2 0x3ba332c1e504ee 0x19a608b80d10052 0xec400a842b01c9)) (q (w 0x11dc2468a430dda 0x1192072c1170cd2 0x1a2c061851100c6 0x88c40946698976) (w 0xe6c1a186d78cd2 0x1b8603c8837076e 0x29e43e8897f1065 0xdd43a9881301ca))))))) (q (q (q (q (q (q (w 0x1f8c318848508f6 0x44c3d188251046 0x17fc13284e30d62 0x39603c864d0562) (w 0x172c072843b1241 0x167c1f686e10b7a 0xd0c25d88bd08c2 0xf441b83b70736)) (q (w 0x1e8c3c480790fc6 0x9b402287ba81cb 0x26c4028443062a 0x160430a43758226) (w 0xba41b883750352 0x1e419284ad075a 0xdd61c584bb117a 0xfbc33f847d0659))) (q (q (w 0x110e03c84bb117a 0x2bcc26281b70a45 0x20b427584e703a6 0xc9c2218805062a) (w 0xfbc1b783ad05ce 0x19b4341867306ea 0x16f4000869f0d8e 0x12ec45e804711c6)) (q (w 0x138c35884b71316 0xbec1cd83430716 0x8b441b83b7073a 0x1f8c01e85ff0c9a) (w 0x1e8c411878900f2 0xd0c03c86d701ca 0x641b83b70736 0x1d4a072c8b507a5)))) (q (q (q (w 0x11f420980bd194e 0x40f082231026 0x1a2c089839b0686 0x2fa441b83b70976) (w 0x1dc43d18bf70f46 0x2a8c4cc82208003 0x1e42d280010342 0x169205ec77100ee)) (q (w 0xccc41b411380f2 0x76c266809908d6 0x2f605e80010342 0x2f412c8add0549) (w 0x7840ef8bcd0c7e 0x40d0807903b6 0x2f603b87710226 0xe43888acd106d))) (q (q (w 0x6843b880bd0fea 0x9ac1a740bd8002 0x93411486c88227 0x144404380830dbe) (w 0x12d431787e30f12 0x8b611b88e4836f 0x112173c025073d 0x9b41a7437591ea)) (q (w 0x2b9402244438dba 0x23a441d86350f76 0x2f42ff82650002 0x2f3431f8a650fa2) (w 0x8d443740bd80f2 0x16640d88325086e 0x12dc42982d70d7a 0x1bb2242cbcd0c7e))))) (q (q (q (q (w 0x4a44e78653086e 0x16540f483ab0752 0x7a65e6863f156e 0x6da291c1550089) (w 0x1f4415887711446 0x9b44548a6305ae 0x77409c85230f76 0x40f084b70b9e)) (q (w 0x16e441d8bcd0c7e 0x641b8079017a 0x1e653286850dc9 0x14441a782910949) (w 0x23d410c81f4817b 0xbbc39641b7972a 0x10141fd85708b03 0x18564e283868b4b))) (q (q (w 0xa6a336c2bd0c4d 0x82c30e87fd08ba 0x231414a445d8aee 0x82c31785d515fa) (w 0x11e423d86308d07 0x1b1e29b816a8d0b 0x123c2468a610865 0x1b5e4ba80008d93)) (q (w 0x82c138893f0535 0x1b8643980008dbf 0x211ec4df0479 0x80c14a45738ae6) (w 0xa5665983ee8407 0x1f3c44a879b0c99 0x36436c855e8e23 0x1f022afcbcd0c4e)))) (q (q (q (w 0x1cb602187e90f2e 0x13c2399c8ab0eb9 0x15dc3014739836a 0x26f23a2c3c70e83) (w 0x161c2b64749818a 0x99c42e40f781ee 0x31fa2c3c1690416 0x27f23a5c3611486)) (q (w 0x9c6138820b03a6 0x1dca3a9c8f30001 0xf6c00047598eb2 0x86610c800087b7) (w 0x210dc21b0001 0x15c4000456f8ade 0x131e26380008ae3 0x2266c55d0999))) (q (q (w 0x15ac00045698ad2 0xf862ae83e08ad7 0x21ebc3d70001 0x15741ef43d987b2) (w 0xf8e2ae83e287bf 0x197210ec21d0001 0x2624000465d8aba 0x132e2ae84ca8ee3)) (q (w 0x23c4c9b30001 0x26a4000479b943e 0x1eee2ae8a408f47 0x23e8ca470001) (w 0x1b5400047e390ae 0xf261e480008dab 0x25923fac83d0001 0x29d400048058aba)))))) (q (q (q (q (q (w 0x208e51480009027 0x2412cadb0001 0x157452c482d94da 0x20de2ae8ae09067) (w 0x235dc6bb0001 0x2e04000483b96a6 0x215e2ae8b78907b 0x242fc9eb0001)) (q (w 0x127c000486f930a 0x21c64af8000893f 0x2439cba10001 0x2ee40004879935e) (w 0x22ae5db80009117 0x2366c6cd0001 0x2a9c00047ad8f5a 0x23166328000916b))) (q (q (w 0x20bbc55d02ed 0x1574545456d8ada 0x23a664980009193 0xf3a0c0c55d0301) (w 0xd400043cf8aba 0x21f643e8000806b 0x23ccc7990001 0x39c00044338866)) (q (w 0xbd62ae82f481cf 0x2442479c9ab0001 0x23f400049118aba 0x2486592800091fb) (w 0x207cc0f90001 0x54c00041838306 0x8862ae822082a7 0x2145c55d0515)))) (q (q (q (w 0x1574071426184c2 0x21b6436800081c7 0x1e4a2c1c5830001 0x210400047938aba) (w 0x17b62f680009083 0x203dc07b0001 0x12ac000493f9422 0xcf619e80008957)) (q (w 0x2268c55d09a1 0x1114000447188e2 0x15765488000888b 0x20b7c16f0001) (w 0x6dc000409d813a 0x16962d28000836f 0x2364c6c90001 0x22543e7400181ee))) (q (q (w 0x7cc0f7813681ef 0x225647785fe83e7 0x2e124a5c20b0949 0x20524afc4e3097e) (w 0x2f4425a49658862 0x25fe105899692eb 0x1d6a4c2c4770dd9 0xbb463d41038206)) (q (w 0x10ac08188669313 0x23bc24941038e7a 0x276c48049978f7a 0x1cc11d82a89203) (w 0xfe408180d101da 0x8ee215899681db 0x1c9609e87250cf5 0x3ac11d837d14c1))))) (q (q (q (q (w 0xfe407682c500e6 0x3443d98b831682 0x41c39289850206 0x40c068842b0e3a) (w 0x165c56f87b880e7 0xac45bf810d0c9a 0xdf45e680ef0d96 0x2a343de837706f6)) (q (w 0x2164225844d091e 0x40c068842b0f66 0xfe41ef407380e6 0x10ac37684771682) (w 0x1ce039810d0206 0x1bb418f85bd0d09 0x240404280890b3e 0x12ec33f8403021a))) (q (q (w 0x1ea43bb87b1027a 0x3b63d7875b0856 0xdde3d789a70eb5 0x1732039c75b00e6) (w 0x198428e85b1036a 0x9d413c85910572 0x1e9c3d487770f62 0x1bb45e686d90f7a)) (q (w 0x165a1bec3270856 0x298c1be83df8aee 0x1b2c31f87bd0f4e 0x43442d842b179a) (w 0x1d6c2158bcd0d1e 0x1a3c231437d80e6 0xb260df82c887f3 0x172231c2010ae1)))) (q (q (q (w 0x23bc531459191de 0xae41a74725845e 0xf361e6839490b7 0x9324c2c1e51489) (w 0xc12006c24f001a 0x216453087bd11de 0x20f42ba822f0856 0x11dc4dd84c90f66)) (q (w 0x14a4cbc3db08de 0xe9c3dc86fb03f2 0xd0423040538f66 0x1eac00f822f00a6) (w 0x1fd441182fb066a 0x11dc1a1888b132e 0x11bc3b889bb05f2 0x132441683db0f12))) (q (q (w 0x29842198b870f66 0x1ecc41283db1376 0x20941ed879b01a6 0x34c23740538daa) (w 0x14e1ed882500a6 0x7e61ed895310f9 0x223c14b857508c5 0x1cf411787a7057a)) (q (w 0x3f403b898f091e 0x221c1ed80b70eb6 0x1ecc1f786990baa 0x7e423b842b045e) (w 0x298442c8724857b 0xf6c3d382bd1376 0x1ecc1f786990c8e 0x7e423b842b045e)))))))) (q (q (q (q (q (q (w 0x1dc2c8871c857b 0xde44558a6110b2 0x1ea43bb87b108d2 0x1a642f388870c8e) (w 0x10ac11787b307de 0x28bc3ad81f908ee 0x1d6a15ec3db057a 0x2dc4ce83a1061a)) (q (w 0x8bc34a84c9130e 0x7e423b805307b6 0xcd615e887900ee 0x14dc2f988eb1555) (w 0x1d6c39e85330946 0x2e1c03d88730f4e 0x7e423b822f08d2 0xf6c15e887900ee))) (q (q (w 0x7e41b2877083f3 0x10c0ef878c83f3 0x1324279875b10e6 0xaf43fa805303f2) (w 0x24ea029c3350f56 0x120c0fcc0850112 0x6a447b838506de 0x8bc3d487770f62)) (q (w 0x20ea15ec053027a 0x165c3cd84fd05de 0xe0c1e0856d0aea 0x1a3c34988df10a6) (w 0x16e43de88e7057a 0xe2c029813d098e 0x23dc1d181f8857b 0x1ddc3d887bd12aa)))) (q (q (q (w 0x14c09e822f0f52 0x1e3a0fcc4bb117a 0x239c0fc81a907d2 0x14c09e822f0f7a) (w 0x16e425d88bd0cfe 0x7e63dc82bd0f6a 0x141c17c83d910e1 0x131c3f187b91462)) (q (w 0x7e417d83010f6a 0x7e6029813d0f66 0x2d0215ec3af0da1 0x147c5d485a7140a) (w 0x1abc1cd83430d46 0x12dc25c84770d82 0x8bc3da89350dda 0xcc43db81030856))) (q (q (w 0x52215ec7b3057a 0x214c17e43358d56 0x12dc2cf836f0906 0x16e43de8b7f0dda) (w 0x8bc3d487b109c2 0xaf21a0c7b90856 0x8bc3dc8341042e 0xfcc30142178856)) (q (w 0xbfc27342bd878a 0xaec1084383864e 0x165c11383cb0d3a 0x124c31186030ac6) (w 0xaf41c1865316fe 0x1ddc3d887b5126a 0x167c376836f0f52 0x262c429842b045e))))) (q (q (q (q (w 0x12e447584b70d82 0xbf215ec7b70f7a 0x1ea43d8848316fe 0xbf63de836f0856) (w 0xcd21c1c3c7001d 0x1ea43d889cf16fe 0x216411d43358f7a 0xdf211dcac70f66)) (q (w 0xcc415e43c5958e 0x1bec1d387ab0682 0x4f422a83c5022e 0xddc08187b30476) (w 0x2b1c215822f0b3e 0x40c08b837c8477 0xbf215ec23b1312 0xbac3398609097e))) (q (q (w 0x1ef44298597064e 0x1ea41b487b10b3e 0x1bb424184b70d82 0x8bc215886b16fe) (w 0xbf611d8453081a 0xbf43db8a310f71 0xbac3398609097a 0x214c3608597064e)) (q (w 0x12dc2cf87af0906 0x2dfc206886b0dda 0x1ec421587bd08a6 0x8ec1b4822f0f52) (w 0x28c41a0893485fb 0x21ac3d7823b097a 0xcc63dc822f0856 0x1edc1a08a250f69)))) (q (q (q (w 0x1b044c582fd0b1a 0xcc425c86af096e 0xbac33989cf0d56 0x1e3410b87ab074a) (w 0x1ec42cf886b0f5e 0x8bc21586ed0906 0xbf63d4823b06d2 0xbf41ac85410711)) (q (w 0x1eac1d386fb0062 0x11dc1d087b9042e 0x21ac376859f0f5e 0x8ec081822f0856) (w 0x2b1c4c442178f1a 0x1b4407642fd8476 0x8bc2cf83a10476 0x7a416c40ed8856))) (q (q (w 0x11343de8595184e 0xe9c1d587ab01da 0x1bb45e6859f0c7e 0x1ea43bb87b10856) (w 0xbf408b86fb045e 0xefa039c0730206 0x1ee437d81f7019e 0xe843768477074e)) (q (w 0x3b6215822f0b3e 0x40c07686d10f55 0xe8411d8989042e 0x10ac1178ac70b3e) (w 0xaf41cd8aca81db 0x2b1c3ad859f0742 0x16f2081c22f0856 0x1bec1a1893d0cd2)))))) (q (q (q (q (q (w 0x11e400382bd0206 0x167c07687af1126 0x1cc3d38ac70dda 0x1ddc3d8842b0eb6) (w 0x4da039c22f0f52 0x136c36d40ed9696 0x17f4341410385e2 0xae45e684b50c7e)) (q (w 0x40e26c8102842f 0x40c1428281026d 0x8ee13682d68207 0x31e26080c70a7d) (w 0x8ea140c3a70709 0x14042cc42bd8936 0xbf6100856e85e3 0x1da2198c265067d))) (q (q (w 0x13644ac433f908e 0x10c3b4434189ba 0x2ecc0a1897486ef 0x136c26c801714ae) (w 0x1ecc0998135025e 0x2b0c441833e86fb 0x180443682010b72 0x4bc09a8133107a)) (q (w 0x136426f885f0f66 0x1bb4167861c867f 0x14ba1e2c4770926 0x158c25f881d034e) (w 0x137426c84b70d82 0x4bc099813510ae 0x32cc1e243cb8402 0x96414d83c113a2)))) (q (q (q (w 0x8041e5881909ee 0x20a442b84db09b2 0x4cc097833f0b72 0x105c30043c5826a) (w 0x97439580770126 0x4bc249826504f6 0x12dc46d8133026a 0x29fc1bb87ec84bb)) (q (w 0x136409a825d1722 0x20a426d8133025e 0x1cac049826302b2 0x4d412e8b91087e) (w 0x5c4148133025e 0xbec27a807482b3 0x20a426d84d902b2 0x56619f85b9078a))) (q (q (w 0x1b042b1820103a9 0x2ecc40e84bf096e 0x215c0ac88b902fa 0x137426d84d90b72) (w 0x4d4099812f067e 0xc6c2d6895e82b3 0x17fc0c382c103c2 0x62457182d7156e)) (q (w 0x214c31f843b0b32 0x1e0425b8bcd0926 0x5f440e8829067e 0xcfc42b84dd09b2) (w 0x56409781351586 0xf343f641d58266 0x6f41a089a50686 0xbec240881d0a5e))))) (q (q (q (q (w 0x2e441288077084e 0x50c2e788c10856 0x2ecc25b84e30926 0x2b0c0ea801714ae) (w 0x137426d84d91052 0x4bc19f81590f66 0x5662dc81350266 0x7dc38481150bfd)) (q (w 0x6244e541d583c2 0x136c0ea855b0742 0x75626e81591016 0x9140ea85b91585) (w 0x7560998135025e 0x22e42dc80451051 0x136c26c81d50f66 0x2bfc5fe87ec83ab))) (q (q (w 0x4d409784931722 0x98e00b88290266 0x1a740c483711089 0xb0415f88530b32) (w 0x187411984b7086e 0x20a442b82630926 0x11f43ed87810b72 0x4cc09781591016)) (q (w 0x1d20c4c1d5026a 0x96414a407589c2 0x1a3c15882cf11da 0x206427b8bcd0c3a) (w 0x20a456183e100ea 0x136c17b84d90b72 0x11f40998135025e 0x5640ea81891016)))) (w 0xeb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962071826278524663537778),(6,767611684168065468537604784168),(7,846849518089030855946956030024),(11,1425454),(13,66498963705999737239085204),(21,792728652911673489),(22,114363102503057),(26,995415378846400626),(29,127001244287006),(34,15436537977),(41,986406528108871734),(43,1121499123834839191),(44,72845344589573134576918664),(45,9150422815860588953632),(46,3568508561317665567577733999289327619426951190),(57,119309226369078),(58,132506520608883),(60,3357640720226378317850),(61,1058466323385000050),(64,117659959230487),(71,136354878382234),(72,12483526717),(78,9187514494833447780466),(83,8892371075658583056529),(89,65288746528717261354746001),(92,127008761258150),(94,2176968032515577339926),(95,981886983817388059),(99,4021867645710920941612),(100,16643981345),(101,10404369013427910443035),(106,66497783078335928956305556),(108,50583642456090),(109,1080985420496978064),(110,108816532174561988472799270),(111,1035949424760234190),(113,1040449725315465331),(114,282277532887434871271873200134),(115,127243907139973097386860582),(118,1049464069583921324),(121,1116994972370288697),(122,284756435391235138336973930502),(123,131953878859837),(124,102816619053134),(126,1288047087694594070),(128,1441184320109928477),(129,75264155630656302309892268),(133,50582836731921),(135,1277985),(136,10201727009),(137,32989040082969),(141,12415623199),(147,155186539809360768382819225098628385595426),(148,14905419600110310195234),(149,32040223802816536785543208),(150,131953543487662),(158,1753174),(162,69521389070625237620080840),(164,113652309244507546731610184),(165,11289920815357093109783),(166,747804643539490373091471999016),(167,2312442299146564760276648040136722),(168,8486186851289478258711),(169,842273745968218226),(171,1040455772025569454),(172,132506520871099),(177,1612345298024603689),(178,1504253408134668358),(181,7248511035),(183,968391028141899890),(184,126455716888743),(185,1026937277166174353),(186,126455515504777),(187,74962256293718162583183475),(189,1080993118353318058),(190,1062978719843836079),(191,409875398806208543),(192,8523413677836462268531),(193,9187518983037898793074),(194,1080990366620311591),(200,19109802617489906538005272892369387551),(201,747805852612901954708832616486),(202,102816082665626),(204,1085496717980590253),(206,1085496717980688557),(207,3691380761),(212,1585333595462623264),(214,391843406298734618),(215,1414190210337841178),(217,5821299172063615574813113483239450),(219,72846304054465343981478002),(221,1585333595127021600),(222,1058470170803470504),(225,1121499123901980838),(226,1080993118353334442),(227,16108069005),(236,1277980),(244,299611715641222196711626375185),(245,55010072661427373574668305),(249,1026919682966675601),(250,1085492866602901679),(252,4766908530817115286564888622915607),(254,58830449360938),(257,52174227238944534428444760434744295430),(264,11289668611578937106450),(265,14630494238),(266,11289920815357093109778),(267,788193160668315703),(268,100617462112370),(269,102816485367922),(270,102816619585650),(272,842273197286178931),(273,132505849684113),(278,8523229028602338467990),(279,12214255649),(280,1711543786435682336),(281,66528171884636),(284,12550627361),(285,1441218405239021600),(286,134702188298408),(293,56826809269542822027814563924534640674),(298,113812741750816),(302,69217755482975759791489094),(303,132506923425937),(304,70730241089731879131857010),(312,4243016879570935824406),(318,614054529363309102598229131288),(320,1585315452647899153),(325,119861331779699),(329,7505387856700126030729720984199195),(332,1193225992035504769351963476334033625973735442),(333,63779392602162),(334,16711794766),(335,963884131993116827),(336,13893214406),(341,15975272211790069760031),(349,1711431637256331309),(350,4464526444836212367392),(353,8117288054694178029595),(356,103916332548273),(357,11878727712),(371,13893157035),(373,14794739153262386675778),(376,13872496542763081728041),(378,1117005965138223182),(382,134155586125875),(385,909829940475830412),(386,4464634533977927385120),(387,12655011421252860968992),(388,12027664488512367419398),(389,12027736546106405347334),(390,3394561215127013769238),(392,2039838),(397,31738066224962816346259490),(406,846853145309220565352855535686),(408,55310570122401846132989978),(409,8892371099301170503857),(410,7626800084242881631041392283811894),(411,190221619183690),(413,8523364152535823220838),(414,8671010171516301705330),(419,1589821252104241226),(420,571983612963129055019895357466),(422,2454453842597238586166346861051922),(423,4026990624),(424,15772434607),(435,1053962173599563979),(437,1630361895557537869),(438,193520154116128),(441,117570471193471488694116358),(442,100617126535289),(446,1031424381903904818),(449,6937391256114866212516770131591240),(450,193519952724000),(451,12322906976431257542726),(456,48383813804064),(458,1504246261309063238),(459,13208413748962376736809),(460,247616118444883924500303011846),(472,1026937277300465809),(476,2312442300355490579888528234397719),(477,1085492868750647441),(479,4462667441652123926058495919726737),(481,8892357580805170086086),(484,1062978720179503218),(487,986405980031377523),(488,129207784661167),(489,12470512453668838203410),(491,118211795902578),(492,120410819158130),(493,120410953375858),(495,1693419988063158360),(496,119860996235379),(497,119861130453107),(498,93700606493217123155779634),(503,193520221224992),(504,5906038813),(506,2028471240184721324206693776793606),(508,226505570058320),(510,12684034080),(513,103371201177185291808202822),(515,4237277715955412646778460564567175162835099682),(516,4464634533977860276256),(517,73752592532275843088703636),(520,11437526324480443850790),(521,1558296054712582170),(522,1540279456911474710),(523,1540279456911376406),(524,1540278906820018198),(525,1026940026482221263),(527,100063678767134),(537,571997215002210520882378014834),(538,9150548930945954291766),(540,15052993573043099418649),(542,31738066224962816346284066),(545,123617129618051872816644128),(546,69823436044572410126418022),(552,1121521666105114777),(555,1558296054712647706),(556,9150553451042148909206),(558,4464630029826665177143),(559,1558296054712647754),(560,193520221159456),(562,1558295504352788506),(565,126456388042927),(568,616567892599378012461369319538),(569,990912328638873675),(576,517972787932479526),(578,164713947582120949846178128612222078042144),(580,3221487645),(585,66528171720760),(586,13893157019),(588,7785373756),(590,1585333595462557769),(591,74962034734607802572284018),(592,1022601344229814078840305811543),(593,10551803340134145040406),(594,30790016974870),(595,66526561099808),(596,12618090908207934595091),(597,8338910223695510675570),(599,13872496538914858180664),(601,66528238829624),(602,432),(603,420),(604,416),(605,428),(608,194620672491619),(609,194621209362531),(610,194621209395299),(611,129208120270962),(612,15705358563),(613,15436898419),(614,15705333875),(616,1666451723256750181),(625,424),(626,1121523315976298665),(631,1067478470241149130),(632,32947139636544433371283490),(636,1044962121573064870),(637,1040455772025577647),(641,1621353597059530792),(642,3568255355678995814374085643310471410817900550),(647,616567892894588971334980010152),(648,17594266632214),(649,856711332602670283501880361034),(652,1085494518957334697),(654,1837523629790265410),(657,100617059360889),(659,7890565457472423925014783756255249),(660,486432744180809757),(661,56825306493165181198278796),(664,1585333595126628381),(666,1026941125456887965),(670,4026990623),(673,8043600154838469697559),(674,131957302051020),(675,131957302050988),(676,136901614280855),(677,1116992767172804638),(680,981897980947316763),(681,23576488659887274332389382),(682,1085494518957400239),(684,104576031409769848825667615),(686,1058466321506164850),(687,4243165518150721036314),(692,134705409581170),(693,124808731189362),(694,1099007517198532722),(695,134155586650226),(696,134154512908402),(697,124258908258418),(700,13872496542212319518776),(704,1085492868951957705),(705,1121520566325100658),(706,34456821090474779031592966),(707,52174531574135881641439197620817240110),(708,119860592615502),(709,6287829247410390991799128628051974),(719,5906235424),(720,990895282450432033),(722,121510330515570),(730,960756330244685100811729256480),(731,3959832618),(734,1751936541212688390),(735,126458200187082),(736,1769950939722170374),(737,1787965338231652358),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,1823994135250616326),(741,1842008533760098310),(742,15089887040847405711394),(743,3449143),(744,3481903),(745,3514655),(746,3547451),(747,136351656124446),(748,1116994974383554617),(749,13892804689),(751,118477903405421912725274630),(752,13825064993),(754,3514649),(755,3547417),(756,12482723873),(757,3350811),(758,8154429267762761384050),(759,14351864157160289329175),(760,3383583),(762,2547999),(763,347),(764,132505044304017),(765,14499591230488700059682),(767,3758489632),(769,63779392733266),(770,136355549462585),(771,3186983),(772,916177787583101432530488442964),(774,11031603344631304355874),(776,2312442301262406305528384630046738),(777,1085496716705767622),(778,481935193277063238),(779,3547439),(781,2028436570609217775577336796954655),(782,66528171753532),(783,3186995),(786,3350835),(787,32989308665882),(789,129207314800711),(791,3547447),(792,14315123807345938333762),(793,4464639043075850993704),(794,66524144861216),(795,32644945066126123295170586),(796,481918149437308975),(797,571996609764109550677930729494),(798,10551929453568162258970),(803,3547457),(804,3187015),(805,15435874337),(806,4026925088),(807,208914994790459),(808,3285329),(810,15052993570294320398402),(811,3318099),(814,129757607059571),(815,1116992767105695774),(816,3959816224),(817,1179681),(818,25841274978329),(820,409868250168680467),(821,3514703),(822,32438948700186),(823,396364600662482975),(824,3187027),(826,52174511276858908223245567086349860904),(827,14630469665),(828,102266997989527),(829,8080367507011749019670),(830,1693481561117065304),(831,3514711),(834,14315123812294747291714),(835,8117414155484147163281),(836,1121523315976364201),(837,3514715),(838,175933739196448),(842,1040450275608510671),(843,2213861508018545573910),(845,13825851536),(846,2454431560583041301546289728946210),(850,3481959),(851,2957639),(855,3416427),(856,3481963),(857,26391433527334),(858,15704342561),(859,1441218405171912736),(860,30789479956497),(861,1117016964818419826),(862,66527433523256),(863,3416435),(864,3449203),(867,15905554491),(868,616563963442912835274760495218),(870,1121520564311597170),(871,96723216136065094663987232),(874,124259646742642),(875,1017933926738837618),(877,8560329705974331457736),(878,1842027227269890082),(879,66499000275189672045895722),(880,15385098017863092363295),(881,10551947470165694996502),(882,190221619118106),(883,981870486713802783),(884,282280554095039643588122443794),(885,2170465435547780508135207559380998),(886,6174736416),(887,50032946708506),(892,544986136473501727),(896,32989308600346),(897,1085496717511090321),(904,131953878859824),(909,163425616602537183590800834566),(918,8043708259918338588703),(919,188022327369750),(921,1441254139098431518),(922,11807033183452638183479),(924,32947139636544433706827810),(925,1966113),(928,66528171802706),(930,544998783407841367),(932,1414180314733232159),(933,8412701701392563765405),(934,12987624852550708854816),(937,1062978720179241074),(940,136349643120670),(952,986406529451376754),(954,1040450275608486038),(958,1414162721406165018),(967,12618036865563303231567),(969,986405979695562867),(970,486439341250707488),(971,409860004838113311),(972,103366643867762),(973,1117016966630621298),(974,132505581248713),(975,127008023109713),(976,14832845001),(977,842273746773524594),(978,1085494516071653521),(982,1017933376915914866),(989,8043753311868605218931),(993,1117010367815032890),(1000,8892389116448459006066),(1011,32040223946949319195189320),(1020,127005875363889),(1021,1540297598853333062),(1022,517946946456313882),(1023,8486322008206566809616),(1024,86446239720617418101612566),(1025,136355549724761),(1026,990912328907784307),(1033,9003029041347177382002),(1037,1058471271925932237),(1042,8338914727845095194738),(1049,837770147146154099),(1051,842273197621723251),(1054,1099002568590942322),(1055,125359158403281),(1056,1058466873409724530),(1057,3357573164581626568726),(1058,6174670880),(1059,11437373169657520209951),(1060,708167595791243854139286085654),(1061,123323420558928413895180320),(1062,103370832354893808502767703),(1063,129206509478033),(1064,1950154857059385376),(1065,3449209),(1066,4464634531777025081376),(1067,9150395803062139527283),(1068,1026940026482163865),(1069,3959881760),(1070,52174349017582079009859655311515041832),(1071,1099002566443196530),(1072,109411771653782901061181479),(1073,136349642858526),(1074,11437526317883373985814),(1075,5905842205),(1076,188030850195478),(1077,6107627552),(1078,15369388146),(1079,842274297670320242),(1080,1017928976990388338),(1081,120410953048178),(1082,1058466873409683663),(1083,968389932254576791),(1084,986407080079573106),(1085,129207784521915),(1086,990912328974811250),(1087,1040456872678252694),(1088,7342531893376476957884493351698472),(1090,1026937277166215368),(1091,3547423),(1092,11142297321521979711530),(1093,986406529921523826),(1094,927827290380279867),(1096,4026990640),(1097,409860003831472150),(1098,1116992773346951200),(1099,132503433502889),(1100,481918149437284378),(1101,108205613165563492789141574),(1102,8412670174545569169553),(1103,14698537158),(1104,8043618185727237677083),(1105,8412701700842472407194),(1106,7637848342013284106256),(1107,226507180695612),(1108,1396182408629731366),(1109,8412701704137785655410),(1110,3394610785512663367712),(1111,118211527385238),(1112,48384350666774),(1113,11812519982),(1114,1058472919582457970),(1115,2629947),(1116,1044962122311065775),(1117,1711434386572542012),(1118,3514721),(1119,32438411829274),(1120,3481935),(1121,11677589535),(1122,1058472919582482546),(1123,3383643),(1124,6863017558368448749683),(1125,1292580927314640918),(1126,3416379),(1127,1292566082363932698),(1128,1040449725382910154),(1129,371),(1130,3383607),(1131,4243016880121228558358),(1132,108816532386240517144068136),(1133,3449175),(1134,8523382168583667310797),(1135,3383639),(1136,11812593837),(1137,14942159963120948469778),(1138,1040432131183337622),(1139,1117010367546597430),(1140,986406527706718322),(1141,3416445),(1143,136351656902713),(1144,8117288054694580748433),(1145,842273747041992818),(1146,127005875372207),(1147,1585333594590093344),(1148,3416411),(1149,2842967),(1150,1058472920119394418),(1151,127008023118031),(1152,517963990832963606),(1153,120960977617103),(1154,1044962120432017583),(1155,127005875364010),(1156,127007217606831),(1157,7896143326083057901743),(1158,1585317101915709472),(1159,68916852234211894783967389),(1160,6863013051470286495859),(1161,1053905541636317214),(1162,481917599413043247),(1163,1026941125456904346),(1164,15369650290),(1165,8634112156672665083962),(1166,118761684885527),(1167,12618090910408166268998),(1168,1058473471284396146),(1169,131957301846188),(1170,131955691233424),(1171,11585037195888474431514),(1172,66526628208720),(1173,11745411121),(1174,792727553399988360),(1175,3383667),(1176,3039553),(1177,522468138336845856),(1178,8634112154473641828406),(1179,129206173704365),(1180,37887237359087562859652910133361606792),(1182,14315123807346273828881),(1183,100615783858237),(1184,1058471271926030543),(1185,1693419988129865753),(1186,136347294523422),(1187,1117021357562339383),(1188,1666398390298755122),(1189,517946396499173398),(1190,136349642858551),(1191,265738769112760346),(1192,9150639005139001606187),(1194,66526292607008),(1195,1085492868750647503),(1197,13208332681418425950255),(1198,1080993117078126762),(1199,517973337956999210),(1200,15772278982),(1201,15772434587),(1202,1117012560395837527),(1203,4462667441651496664702395689869452),(1204,1121496924475826326),(1205,16617236411973846406574652797659193350),(1206,11745411115),(1207,129205167063215),(1208,13651108582383788974135),(1209,1035946125889749142),(1211,411078048925814595148352666896638757109794),(1212,381),(1213,11745444009),(1214,11585073225236054728730),(1215,4243233054552609906714),(1216,66526561099856),(1217,11878760480),(1218,487304289940056460222226387314046782455842),(1221,3449191),(1222,127008023109834),(1223,8412710711340798935190),(1224,8412710711340798976150),(1225,1085485721589465289),(1226,11812593819),(1229,698121170335785047),(1230,13960339611),(1231,129208119910575),(1232,104576326557677776622018591),(1233,203417369329699),(1238,12765664862997775466522),(1240,9150638968851158327395),(1242,1292583126337929242),(1243,819734300642893855),(1244,819750799357165599),(1245,120410617782426),(1247,1080966172868272179),(1248,47834259308566),(1249,11806974655902626807840),(1250,335),(1251,481935743771099215),(1252,6107578442),(1253,6107562016),(1254,127007620407462),(1255,1824012830908153922),(1256,14765744338),(1257,175925618802717),(1258,1026924631440031901),(1259,1950091077398822929),(1260,1080993118353457354),(1261,343),(1262,15052993573043837698114),(1263,1040449725517127830),(1264,32947139672586426409041964),(1265,5368971293),(1266,463919145969901590),(1267,7707602883516972952303497768403010),(1268,48384350765126),(1270,4464630028177397710880),(1271,1080993118353580239),(1272,909820593754554513),(1274,1085494518957400233),(1277,1080983769818849307),(1279,1666398390298886194),(1280,11476099122),(1281,199027308986435),(1283,2028436574840827119644608366379039),(1284,252563344724350999822212415494),(1285,297140974714950986839901093940),(1286,129207784562863),(1287,1026942225639629000),(1289,783685163061567514),(1290,15772287183),(1292,123323642009937538569273382),(1293,1058466873409683661),(1294,1441283832623267872),(1296,27808651550416138681237526),(1301,16711794735),(1302,1040432130981044275),(1303,120410617757883),(1304,1085496717980950733),(1305,120960977551517),(1306,15839617250),(1307,1040450275608436886),(1308,2028471242602572963445848871862306),(1311,120958829625377),(1313,1026942225773822109),(1314,59485386955573298366970991795922845730),(1316,1085494518957662409),(1318,14905419605058649391138),(1319,972895730301067417),(1320,96766419599393),(1323,8560329705972183711912),(1326,3506207),(1327,1085496717980852429),(1328,1121521666105204940),(1329,175925820325920),(1330,175925820260384),(1337,103916131229862),(1339,11437526291494759424041),(1340,129207314809039),(1342,63140763971218915807341201539184787522),(1343,1044962122311327951),(1344,1058466323519676623),(1345,247607957051781782249547227154),(1346,247603725700719154157431570448),(1347,1103511116020621519),(1348,113812741775442),(1350,8412701696994047139994),(1354,129208053096635),(1358,1950089428668301334),(1360,103366643802266),(1362,66526560649241),(1364,14698537161),(1366,11812593707),(1367,927841582420713503),(1369,9150666051479267631279),(1370,123615100291544634567647238),(1371,175929981050912),(1372,14315123789751940145186),(1373,122407096840658888262115334),(1375,14905419600110645796898),(1376,102816485294234),(1377,9150404814659709632569),(1378,1666398390298886226),(1379,16711598134),(1381,927841588460568607),(1382,132502896590993),(1385,126456052441258),(1386,132502896558225),(1394,1040432681274695830),(1396,8855495622802609111210),(1397,1040455773166624934),(1399,8523413693780991590574),(1401,255045873673483133110347685906),(1406,11437499272096421175334),(1408,3652689537967054798854),(1409,981886983817895994),(1410,8855495625550381531290),(1415,129207784546474),(1417,13825605679),(1418,12617969311018801094687),(1419,927843788289327131),(1423,851283145185796126),(1424,12416573609),(1425,1040455773099507878),(1428,1116992773615460380),(1429,121510666354899),(1430,1117012564556595289),(1432,65889777844154731103141894),(1439,74962256293718160435437736),(1441,15772025007),(1442,136354072559709),(1443,129208119345182),(1447,65288783476248604570755208),(1450,13208386729564038815782),(1451,1058471271456170138),(1453,8412539555311223431340),(1458,1116991675178483832),(1459,129208053055695),(1460,8634098664021563957402),(1462,1085495617194115249),(1464,968375087236792473),(1469,124806650757288),(1470,8412557571359201657000),(1471,1116992770998689846),(1475,129207314825403),(1482,1040432681274720431),(1483,13960339627),(1492,8633913996085943459883),(1494,6862873409089941487648),(1497,1035926881885814886),(1498,9150620988537844391975),(1502,11437373169657520111647),(1504,13872496542762075299913),(1508,1080994218401595537),(1510,413),(1511,34457706651298201522634779),(1515,34456821090472030252523526),(1520,1825612478804273427332050008104978),(1523,122407096840666035289055259),(1525,1117005965338992671),(1528,113261911916591),(1529,131955220144159),(1530,100617059377297),(1533,16106774575),(1535,119856431865872),(1540,113262180384815),(1541,837748699420811295),(1542,927843781712404511),(1546,206716307021912),(1548,8043744286519219970071),(1552,103366643785882),(1554,6493974569610130817105),(1555,30226576909058900492615714),(1557,7674750846159474008204),(1558,584374197137547170308611612812),(1559,66196547657538609962229900),(1563,65288783476248604570755222),(1564,936836693960564872),(1566,10470162465),(1567,1612413468081176614),(1568,1693419987324821559),(1569,13208332681419566997542),(1570,1117005969499996217),(1576,1026919682966642856),(1578,16107814959),(1579,94909827478753528008081455),(1582,1245217),(1583,1117005967486820430),(1587,136349911810141),(1589,927827291386798111),(1590,995408229000495244),(1594,1035941170838364191),(1598,127008291610831),(1600,927843787483856927),(1602,1117005966950203423),(1605,126458200187035),(1612,131957167612079),(1618,936845490255011985),(1620,824257149844930711),(1623,12684034079),(1625,115458788237401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561602 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271c3f68a7f08d5 0x20a41be817d103a 0x204c10083c10b72 0x1d4436891910be) (w 0x13640ac880b08fa 0x137426d82f709be 0x1f244b685b680eb 0x80410f852300ea)) (q (w 0x20a403a813510da 0x1143d941598b72 0x11dc27086df02fb 0xae424c880b0c3a) (w 0x158c105817c8313 0x61c297881d097e 0x215c25b86c10312 0x1f2426e84d902b2))) (q (q (w 0x4d4099812f00ea 0x5662dc882909c2 0x7f440583c108e5 0x12fc24c84770c06) (w 0x2dc2b788570c3a 0x18e40c788990402 0x56400b8a35103a 0xae426e84df09b2)) (q (w 0x4cc09780750f92 0x5662dc8829026a 0x81c21b843b1471 0x78c2b7825d0c3a) (w 0x18e4359820103ca 0x1e0426784df09b2 0x20740c782b90fb6 0x137400b8a3514ae)))) (q (q (q (w 0x20a409780750f92 0xbec27b81390b72 0x136c0ac881909ea 0x87c436417d89b2) (w 0x1ecc5618217026a 0x56440c817d1172 0x1f2426d84d90b72 0x4d4099812f00ea)) (q (w 0xf3c1f140759042 0x1052097c38b01f2 0x1dcc218813393b6 0xf0403b83110ec6) (w 0x11fc1a38460826b 0x8c1d080eb0e6e 0xe7c1ce8343003e 0x317421083c1023a))) (q (q (w 0x1d941fd83ff0126 0x10842fc813507aa 0xf0a0acc76f026a 0x5f603a8581110a) (w 0x4d421081590ede 0x56606289b4826b 0x62638286fd1092 0x1bac0e7827305b5)) (q (w 0x19a40fe803d0c7e 0x3e425f8bcd0cca 0xd8c38281890e1a 0x1bfc378870b06c2) (w 0xdc1a1838b0e0e 0x273422241d58782 0x62210bc4e101c6 0x85c12c8037055e))))) (q (q (q (q (w 0x7541b080250046 0xe7408883430782 0x4d420e8093073e 0x56437141d580ee) (w 0xac415286fd02b3 0x144a12ec7050c9a 0xf0423280bf023a 0xcc282411d8bee)) (q (w 0x221c16d80fd04ee 0x1f1415a84b50c8e 0x1f643bf88090e4e 0x44415882a5023a) (w 0xcc088864c8067 0x77c12c825d003e 0x9401181db03c2 0x4440ea801706c2))) (q (q (w 0x4d41cf83430126 0x13a019c0770782 0xff40e441118596 0x642a28111009a) (w 0x9942a48285026e 0x85c047807518ba 0x10741ce83b7076a 0xd5c01982570126)) (q (w 0xe7c011801f06c6 0x27ea00cc39f004a 0x96c28885bb00ae 0x5643e7405780ee) (w 0x15c12c82af1022 0xedc62e83c100ee 0xd0c0498135073a 0x941b080330032)))) (q (q (q (w 0x193200cc39f0046 0x8c07540338122 0x4461cf8057803e 0xf741ff80ff021e) (w 0x1eb208ec89f1656 0x241c0ef84c904b2 0x941b1801907c6 0x1f1449387468393)) (q (w 0x233447c8465101e 0x75640080bf0be6 0x15c08b80370311 0xd8c0e4801703aa) (w 0x4741e080770686 0xffc5958135012e 0xe7c00c812f07ba 0x47603a889c8033))) (q (q (w 0x23c200cc89f0031 0x270409e412f822e 0x108417d80770782 0x2ffc23040198032) (w 0x26600c8098826b 0x20243e285270c61 0x11f424387d90efe 0x167c1f68bff0ba6)) (q (w 0x25820c4c8450976 0x2620e4c0990842 0x77a0eac36110ee 0xf04544421785ce) (w 0x75404c84210eca 0xccc17381da84af 0x2b4a12cc4cd15de 0x9640ae825b85ce)))))) (q (q (q (q (q (w 0x97605f851084b3 0x57641b8aef02b9 0x4bc0ae810f04b9 0x964492839f0046) (w 0x6403b8095073a 0xffc0e484cd04ae 0x107421087bb07f6 0x43a0aec1d50132)) (q (w 0x200202bc0ff00ae 0x2c0a0e4c849025e 0x2fc373845704e2 0x72407f822f0222) (w 0x12ec2e9868b092a 0x1dc04a8217002e 0xfec1ff82570782 0x75420e84210f76))) (q (q (w 0x44600c809902ba 0x144405b80250441 0xfec0888a3f073e 0x6403b87bb07fe) (w 0x2640ea8421083a 0x1ffc2c5411184ae 0x26e401b803d0dfe 0x18bc147846b002e)) (q (w 0x5ca0aec4b50a22 0x15ac157417380ea 0x1114012833914fe 0x12541ce84e1073e) (w 0x107403b817302ba 0x108408883d704ae 0x5a0aec0190132 0x12ec2e9884904b6)))) (q (q (q (w 0xcec18e818882e7 0xe841d8817309c2 0x5741ce807507ae 0x44412b81d500ee) (w 0x6600c80990842 0x4441eb83b10cc5 0x6603a80190132 0xd5c00f8c2b05f1)) (q (w 0x641ce4111823a 0x44200cc0990842 0xd204cc0750762 0x31b4077411187c2) (w 0x1d417c402f805e 0x57603a8858823b 0x4da0b9c0751321 0x1d4530413780ea))) (q (q (w 0x72603a883e8313 0x11420eac0751485 0x1d443f421780ea 0x96603a88a284af) (w 0x106a12dc075122d 0x1d44ab425d80ea 0x9c603a8a0e84c7 0x263a13bc07516f9)) (q (w 0x1d4455429580ea 0xabe03a8a8c854b 0x10ca165c0750785 0x1d41dd42f780ea) (w 0xc7603a893885f3 0x2752199c075121d 0x1d4628433980ea 0xd0603a83b0867f))))) (q (q (q (q (w 0x2d6a1a3c0751281 0x1d4277435780ea 0xdf603a853486ef 0x2d5a0fac07503e9) (w 0x1d440d43b180ea 0xcf603a833c876b 0x21ddc0750d91 0x1d40db400180ea)) (q (w 0xf0e03a874a836f 0x3b20f9c07503e5 0x1b4074407580ea 0xf9c03380e481db) (w 0xfc18089e51382 0x25ac05040e58a22 0x2b121e2c36f013e 0x7f21e5c2e105c6))) (q (q (w 0xf3617182df155a 0xf7634a80190ee9 0x18d41f1c5b90fc9 0x12ec33583950092) (w 0x7dc37f82df05ba 0x1d7a024c3cd03c2 0x1f5402480170086 0x13e43fd87d68093)) (q (w 0x19fc31788a90272 0xb8416e84bb096a 0x14242dc87e5079b 0x23821f3c2010092) (w 0x12bc16a41f583ea 0x9b41e681cd09fa 0x1abc3f288a91406 0x16e431f86cb0c5e)))) (q (q (q (w 0x2f3425a84b903fa 0x12428a82e305be 0xf743eb42d5802e 0x4dc0fa82d4879b) (w 0x7d6100821b07ce 0x1f941368caf054d 0x7f40c3875f0b72 0x7d60fa82df05c6)) (q (w 0x166c21584310799 0x15dc1e5892f0d96 0x1242dc87e504da 0x22c3af41f583ea) (w 0x159c361867f0e5e 0x86e17082e30416 0x43431e829105ad 0x9b41f142a7908e))) (q (q (w 0x191c443862f054e 0xa9e045872f0d02 0xb560fa87bf0ebe 0xf7418a82a102b9) (w 0x56463e87d8879b 0x41417082df00fa 0xb543eb83cd0e42 0x1d7c02481f50f7e)) (q (w 0x4164b787be8093 0x23f40cc85190479 0x5661ed84c70ada 0x6664e18a630f7d) (w 0xf2c0ac83370fb1 0x66431f88c7125e 0xb7c2dc87e504da 0x56602487df05c2))))))) (q (q (q (q (q (q (w 0x25bc3df86b707c5 0xe432386ff03ee 0x1f5c045872f0d02 0x1243ef810d02b2) (w 0xf7415387d682b3 0x131c52f833c83eb 0xa9e54082ca847b 0x1f5c3ec831506be)) (q (w 0x8f4105821b0322 0x1f7c17082e303ea 0x5643ea81cb0092 0x1243ef810502b3) (w 0xf2c4988198820b 0x153c3f2875304da 0x1243ef81a30b72 0x4140fb86ff0212))) (q (q (w 0x4140ac87be820b 0xb841718970820b 0x119447d88688213 0x1f643eb80c50116) (w 0xb7c11e834707ba 0x1243ef84c705c2 0x64602187d482b3 0x566082879102b2)) (q (w 0x4260ac88d30211 0x56602483b10fbd 0x20f408e84051081 0x66626387d11462) (w 0xd7c1ee8315054d 0x1f5406981588347 0x1efc08287910086 0x11f451041098212)))) (q (q (q (w 0xb8416f82dd0116 0x22b20acc1090fb2 0xb7c0ae8c5d08fa 0xf74309842b05c2) (w 0x1f7c0ac87d7062a 0x64408487d90092 0x1263af81050f22 0x41617082e30e81)) (q (w 0x42617082df066d 0x1ec5c380910df1 0x1f641ed884108ee 0xb7c3af810d1392) (w 0x5662dc87e505c2 0xf6c3cd86d513a1 0x13244e487d903eb 0x16e417082df02b2))) (q (q (w 0x1f5c21889e882b3 0x16e43f2810502b2 0x12602482e105ba 0x4160b980770619) (w 0x56617082dd0ff5 0xf7418a82a10311 0x626469856682e7 0x160a024c0490fc1)) (q (w 0xe84082421b87b2 0x2dc4ce875f08ee 0x240c1be8771187a 0x1f843ce822306c2) (w 0x2b343c8410587b6 0x1f8401c86ff0086 0x4143ea88730ebe 0x8f62dc87e0820b))))) (q (q (q (q (w 0x4143eb89db02b1 0x41411e87e4820b 0xb8416f89c8820b 0xfe2082c1050fb2) (w 0x426084847d118e 0x62211ec4c71565 0x62608282e105c6 0x70c3df42a18402)) (q (w 0x19342ff829104ca 0x4e40c4875f021a 0x1ea425b898b09da 0x1f7416e82e30092) (w 0x7440ee8790854f 0x1143f282a703c2 0x14444c584ed0272 0x43417182dd096e))) (q (q (w 0x1f7402487a90ebe 0x262c44d42a780ee 0xa9c0c484b70402 0x1ea417182dd0fba) (w 0x72446842a78092 0xb744e041c987ba 0x4243ec42d585c2 0x10ac1ce889f0742)) (q (w 0xb543eb83dd062a 0xa9a084c2a700ee 0x25a43f242e184ae 0x19fc100872102b2) (w 0xb5425d818900fe 0x1d7c08482e10fae 0x1d7c0c880490f52 0x1f8456a86fe80ff)))) (q (q (q (w 0xb7c16e8395074e 0x1e441538155138a 0x42602487a900fe 0x1fc3c882a111c9) (w 0x56602487a9054e 0x1dc16a80e30fad 0x55408487d502b2 0x1ea4082807f0f22)) (q (w 0x472024c2a70092 0x37c237407f86aa 0xf5408e40df87aa 0x4161af877081c7) (w 0x42624883fb0529 0x566212840108b1 0x10520c4c8cf01f9 0x16145de41918732))) (q (q (w 0x221c317863d04a6 0x19bc09e42a18092 0x28da153c2fb062a 0x1f3a16ac11d067a) (w 0xb763dc88390d6e 0xcf416a83d70849 0x15045f98b4685ab 0xf241c08a15002e)) (q (w 0xb545878025034a 0x18141a74025898e 0x2afc471876e834b 0xf9412880610452) (w 0x12dc0d286350b9e 0x1e1c40f81cb030a 0x12430288390f72 0x17bc11485c485ab)))))) (q (q (q (q (q (w 0x7940e88251049a 0x69431a85cf03c6 0x1ee43c3881f096e 0x69602486051072) (w 0x4f416fc07704ad 0xf40e882a085c3 0xb8e04584b50bfe 0xcde0248be701f9)) (q (w 0x10bc061800b1411 0xf1c48085111382 0xc842cb437d8092 0xe521e4c4ff09ce) (w 0x1e0a1cac45f095a 0xf2e08f81251886 0x1a12198c331069d 0x167c37683a50bde))) (q (q (w 0x17d407e43e38092 0xd0450a43e5849e 0xfa612b87f287cf 0x22d426380231609) (w 0x69c0bd4023834e 0xfb60e7870082f7 0x3de07b87cf0e22 0x19d21f9c20b0cd9)) (q (w 0x175416c82d702d2 0x149c49e43f98c8e 0x191c16e43fd8092 0xffe356850285bb) (w 0x22c2018c0310a55 0x2a0c35943918722 0x12fc41844018092 0x17c4347836c8837)))) (q (q (q (w 0x1ee4086841d8c7a 0x12437544339006 0x114602485c2888b 0x172a229c0490b91) (w 0x12417544558092 0x115e024863085d7 0x16f222cc0490ca9 0x1242e044638092)) (q (w 0x11ce0248a7c88d3 0x2aea23cc0491415 0x12455a447f8092 0x126e0248af28923) (w 0x49a256c0490d39 0x1244f041278092 0x133e02489ce895f 0x1472125c0490495))) (q (q (w 0x12447144d98092 0x137602485ee89b7 0x101a1b9c04906e5 0x1244f344078092) (w 0x139e0248bd689bf 0x10e2277c04917c1 0x1241fa44398092 0xa66024829887eb)) (q (w 0x281a02ec04900b9 0x1244ee44f58092 0x13e6024855289ef 0x6ca281c0491095) (w 0x12438d41b38092 0x144e02485268a0b 0x7a2242c0490909 0x12461341e98092))))) (q (q (q (q (w 0x80e02482028a33 0x39228ec0490d09 0x1241e240e58092 0x52e0a582508093) (w 0x5c0c28a9d0969 0x33447943c58f72 0x2b040f988e88a3f 0xe43878043002e)) (q (w 0x21cc1b087f30ede 0x148e1ed80d308ea 0x5a293cbfb002d 0x145c239452b9256) (w 0x21ac195847d1392 0xed441882d50b1a 0x61427684eb097a 0x12dc00b88eb1316))) (q (q (w 0x47423583690972 0xf7418780f91056 0x148c408881f0716 0x272a16ac2fb0e76) (w 0x20444358395071e 0x1a2c33587f30e76 0xf5c16a85230976 0x109c21282fb0782)) (q (w 0x148c435881085ab 0xb5616a842b0e76 0xda61c580f908d5 0x108c2b982fb187d) (w 0x1cc4129844d0402 0x9ac30285cf1316 0x5c1e28185096e 0x6403b882b06d2)))) (q (q (q (w 0xe2c07c87b905aa 0x16ec226809486d3 0xe2c07c836907ba 0xac42da436985aa) (w 0xfc550846308fa 0x207c07e80b70186 0x1fcc03b88110f0e 0x12ec2e983690ede)) (q (w 0x12d432384b911d6 0xb5639d82d50a46 0xb5400b836918a9 0x4460888b2a85ab) (w 0xa2e1ee828b13bd 0x3da1b4c44d0b75 0xd8423a80b7019e 0x26721cac38b01f2))) (q (q (w 0x1dbc01b870f0682 0xf6c1ec829f002e 0xed4131839a876b 0x19821dac3d906c2) (w 0xd8412d446b83ce 0x1c042845488e7 0x27441bf899c88eb 0xaa28bc473076a)) (q (w 0x15344ae80db126e 0x14cc14a80930232 0x1b542648b6714f2 0xd840108517023a) (w 0xed406789d11552 0xe5400b402b88e6 0xed40158021120e 0x255402d411988e6)))))))) (q (q (q (q (q (q (q (w 0x15c410081190b72 0xe841bf811d080a 0xac4c6839b027a 0xed44e8810f1552) (w 0xe2c07c8473019e 0xdc3ae402b86c2 0x2db40ee405b802e 0x1bf208cc1551172)) (q (w 0x133408c822300b6 0x11aa02dc3610056 0x46400b82230cc6 0x16c01584cd06c2) (w 0x2afc21784ce852b 0x198c16c88450b3e 0xe7c1cd88a50742 0x2f3431c863f040e))) (q (q (w 0x1bdc383870d0572 0x5c2708223052a 0xd8401584cd0232 0xac63e83cf00b6) (w 0xd8420685be80b7 0x21142dc8c668233 0xf541e18c3d008a 0x88c1cd83a104c6)) (q (w 0x16c08c813d1326 0x14a4379405b86c2 0x14a439b41198dfa 0x14dc08c80370eba) (w 0x197461e83a1002e 0x1e4c067899d053e 0xd1c2658c7d079e 0xac1b0822300b6)))) (q (q (q (w 0x16e4c189948057 0x5c05b802b01ed 0xae087809100b6 0x11ca02dc91103fd) (w 0x33c239402b8056 0x34c239402b8056 0x43c019402b8056 0x26540f080cf01a6)) (q (w 0x22c465863c8067 0xd84019825a81ef 0x1f3435b88348067 0x30f442241198f6e) (w 0x87c09889230446 0xe8443e85a508ee 0x29e45b384cb06ee 0xac1b083470a66))) (q (q (w 0x11cc06980cf0042 0x7fe4f187368263 0x1c343ff84810e15 0xe8441281ff006e) (w 0x30f41cd85bf05f6 0xac1b08223073e 0x132423980d3019e 0x7fe01980170262)) (q (w 0x4c426488251915 0x87e015847301a6 0x2ea439e877d0f4d 0x12d42ea80cf016e) (w 0x4c4015847301a6 0x1f3a111c033002e 0xfcc3a7425b92fe 0x87c111825b0f9a))))) (q (q (q (q (w 0xcc00b80cf016e 0x11cc069813103fe 0x7fe10682528263 0x87e23980cf021d) (w 0x1db429985370a51 0x2dc019801712fe 0x87c1cd83a10042 0x1cdc1b0802b0eb6)) (q (w 0x11cc069875d019e 0xec15b88988447 0x5c39b875d0446 0x34c06780b70066) (w 0x1e9a111c4730262 0x5c5d4873d117e 0x33c05b8033035a 0x4f4111821f01a6))) (q (q (w 0x11cc1b08131131a 0x11dc18640338056 0x22c07b83c110ea 0xe841cf82fb016e) (w 0x4f4111821f0736 0x11cc1b08033131a 0x14a43d340f78262 0x14cc29b80f70e7a)) (q (w 0xe6c1d0821f0066 0x11cc01080cf01a6 0x2142015c3610056 0x6c418d403382aa) (w 0x14f42ff83a5046a 0x4344aa84b30d7a 0x4c61ed846e81ef 0x15e4106846308ad)))) (q (q (q (w 0xdbc1cc421f849e 0x9e42e24223863e 0x2adc32685ff0582 0x144211acbcd0c7e) (w 0xfd212dc6270492 0xe14194800308f6 0x22f4050809f07de 0x93c1f2862d0bca)) (q (w 0x12214ac07d020e 0x3f41f783850006 0x17942e988bd0142 0x1772001c07d020e) (w 0x17c1fb806b08c6 0x41c050809f000a 0x87c27340058456 0xe14004847b064e))) (q (q (w 0x17c434c80fd07de 0x8ac00285e30bce 0x18b44a1859d04a2 0x1f414a80030da6) (w 0x1712001c43f020e 0x131c438400588c6 0x17e5bd81bc8093 0x1d5c2eb84930495)) (q (w 0x260425d866f0cfe 0x1ee2035c3010862 0x8b4572409f937e 0x41e19f89068143) (w 0x87e4be88b70475 0x115a116c31b0b31 0x23d400b424b8c92 0x177a14ac1e1157e)))))) (q (q (q (q (q (w 0x1b8c01f830d88d2 0xf8c21b84568653 0x584542437789ba 0x18d445482b3056a) (w 0x7bc33143958476 0x90411b857083df 0x9062348658846f 0x1e6a157c35b055d)) (q (w 0x5e419f439f8992 0xda21dac1dd03be 0x43a1b4c44705f2 0x280401343c39466) (w 0x82c331810f0052 0x22bc02840278bd2 0x3fc013822f0126 0x31740ea80150052))) (q (q (w 0xf0c01585ed0cc6 0xb22013c10f019e 0xa409780ef00da 0xf0c23384228787) (w 0x54028804f065e 0xd6c617815d023a 0x43c62e80ff0052 0x43c01380cf0cc6)) (q (w 0xd6e21583dc804f 0x252a1e7c2b90c39 0x117a1eac7fd059e 0x199c47c85590426) (w 0xf821c3c3870696 0x1bc09743e385e6 0x43c1f1811d0212 0xf9662e80930cc6)))) (q (q (q (w 0x32430e80430425 0x241c1de80170b72 0xf941f0802105e6 0xae41c386b5004a) (w 0x9c33b85e90742 0xcbc18c82fb0bc2 0xbce1e08c5d0126 0x9c33b83a10c29)) (q (w 0x20ca1c3c2fb0bc2 0x1ad40128a3509e6 0x10940ae8381070e 0xc6462e809305e6) (w 0xda462e42f3865e 0x84c45d43698cc6 0x24bc2ea86d90e92 0x82c2bb85650d8a))) (q (q (w 0xae421280250782 0x12415c845c870f 0x19dc2f483870842 0xef21c3c22f004e) (w 0x29421f2c3810b72 0xdfc09783c30146 0x28d432e85b9077a 0x43c0148c5d01fe)) (q (w 0xf9421080490cc6 0xbcc1b483870192 0xef2024c32f0632 0x109401285b907c6) (w 0xc641c380c90092 0x9c1798369065e 0x12430a86b48093 0x178401386770742))))) (q (q (q (q (w 0xf5c211404985f6 0xfec16183d485e7 0x3fc213842300ee 0xbe4161c06f05e6) (w 0xa462e8a4f045e 0x2d3a17cc663021e 0xe1e0f9804b0a92 0xd2c0ad87530d69)) (q (w 0x2dc010846503ae 0x28c1de80eb0702 0xe1c0278013002a 0xa42f08c5d01fe) (w 0x16ec2938663021e 0x178433b84bb0d16 0x17a417c8c5d149e 0x4443dd83c1084e))) (q (q (w 0x9c02483690846 0x198c08780290586 0xda4527822f0bd2 0x1cea024cc5d0092) (w 0x1260248663076e 0x3fc44881e11949 0x175c15c810f0cc6 0x17a4024810d008a)) (q (w 0x15dc32741118192 0xb0e2e6845883af 0x6c17cc2c900a9 0x77c09683698052) (w 0x293c213815b0146 0xf0c4ce80210632 0x30e4009801500aa 0x16e462e844d004e)))) (q (q (q (w 0x444331810f0052 0x143a096c0ff0092 0x42400984050156 0x5140168c39023a) (w 0x43c013812d0f42 0x12462e844d0cc6 0xb608885b901fe 0x75a055c3cf0191)) (q (w 0x42629b84b911d6 0x324088c5b90e75 0x11dc2f482b90c3a 0xb401383dd006a) (w 0x30e40518424825b 0xda2051c06f07c2 0x1bc058801b047e 0x3fc049842507c2))) (q (q (w 0x198c0878049004e 0xac43fe4145825a 0x28c075801b016e 0x17a4024802701fe) (w 0x4b4331810f0052 0xbca051c145045e 0x7dc00b41458816 0x14dc5e4815b8c6e)) (q (w 0x2c40a2811d0712 0x4dc1a58243047e 0x4c00a81bf0d6a 0xac40288055116a) (w 0x15c00d80b70042 0x17a402480ff01d6 0xf742f080270cee 0x198c0878029005a))))))) (q (q (q (q (q (q (w 0xbe200dc0a3025a 0x198c014804901fe 0x28e087801b00da 0x4dc08e81c11859) (w 0x14402a8013002a 0x6c036806f0146 0x43c3318029025a 0x259a00dc04901fe)) (q (w 0x28e331810f01fe 0x11340648477079d 0x28c13881c9006a 0x17a4225802d0092) (w 0x198c0878029004e 0x11dc45d40a38036 0x2c41e183be8163 0x43c07f84b911d6))) (q (q (w 0x56c2a340b18cc6 0x2dc1c4834b0a6e 0x9409780570d6a 0x43c0148677006a) (w 0xe22075c5e10cc6 0x198c087802900ae 0x15c07080b080af 0x2bc0df80eb0212)) (q (w 0xcec0288055015a 0x32401480a30562 0x43c33185e9023a 0x6c223844b089a) (w 0x1384024802701fe 0x30e200dcc5d005a 0x4c40ea80151116 0x43c62e80ff01a2)))) (q (q (q (w 0x3ba013c01b0cc6 0x3341f38029006a 0x43a016c01b01fe 0x2722024c66313e2) (w 0x14419784230782 0xd0c1ae815d023a 0xb1409b80130092 0x317407f802d058e)) (q (w 0x198c01480270cee 0x6c08780cd034e 0xd8c12f8ae8805b 0x28fc0748035058e) (w 0x3fc0d3802d00de 0x6c066802718ba 0xb6331810f0052 0x43c01483030035))) (q (q (w 0xb1407440498cc6 0x7ec39d405580da 0x4dc0098057925a 0x198c01480550336) (w 0x6c62e810f019a 0x1bc18e40a381fe 0x13c1b381790682 0x472027c01300a2)) (q (w 0xd40378099061e 0xb1c07780e9005e 0x28c024804f026e 0x334014802d00aa) (w 0x317400d80ff004e 0x3082013c663021e 0x43c00d82c7019a 0x1cec0fd8058805b))))) (q (q (q (q (w 0x4dc00980ff02ba 0x43c3318c5d005a 0x3341108026805f 0x2ca013c01b021e) (w 0xb409b80270126 0xbc07f8c5d0cc6 0x317408780cd00aa 0x4c02b80ff0036)) (q (w 0x3fc0668055026e 0x198c0878c5d0036 0x43c3318029005a 0x6e23b861c8027) (w 0x9e213825d0851 0xb6288891d01b1 0x13dc20b831f0709 0x19ea017c48709b2))) (q (q (w 0xfc2484035816e 0x13e06185108093 0x26004800b0901 0x5a028c47f157d) (w 0x65400b405583e2 0x16615c811280af 0xc7c005836f0321 0x22c428886ed0cfe)) (q (w 0x1dfc404859f0976 0x1dec111406f9202 0xe44376859f0fd6 0x19fc20a85110016) (w 0x12ec33f84170976 0xe0c324851c8133 0x167c33f891f063e 0x115a051c4bb0dda)))) (q (q (q (w 0x120c1d2832d0ce2 0x167c46d88c102ca 0x2b625b84e30dda 0x55457280a10769) (w 0x2be16685868143 0x2cfa058c289186d 0x1f0c43540b38302 0xdb2070c7c501b3)) (q (w 0x11d427b40e98862 0x3ae051837d0dde 0x18fc33080af14c5 0x2be25c88cd179a) (w 0x1afc4d188a101d5 0xdf2077c3c70972 0x13444d180ef0116 0x4f41e384b90d7e))) (q (q (w 0xc7c008839881df 0x105c58a8251070a 0xc1c24388d5117a 0xaf434b863f0c8a) (w 0x4613682b90d6e 0x75423080151849 0x1eaa00ac11708ee 0x42084c08b03f2)) (q (w 0x3943fb40118862 0x264218878b105e 0x44e0f183f88133 0x45e26284550d41) (w 0x5a096cab71571 0x3054413412f83b6 0x21141c78412828b 0x59603b80a082b7)))))) (q (q (q (q (q (w 0x5e60aa8ad51909 0x20ca0b2c1650a21 0x38423e8bad0126 0x5940aa80c50fa6) (w 0x1f143fc866081c3 0x23dc1bb40e181c2 0x24343e387d30f4e 0x8b20c0c4bb117a)) (q (w 0x17fc47b81918582 0x1f4c11d8577156e 0x31445087790bb2 0x12d432384bb117a) (w 0x56a0cacbcd0d96 0x13840ca815b88fa 0x65607084b911f2 0x1ebc10580390729))) (q (q (w 0x1dfc40487c5102a 0x18bc32380e1032a 0x31a070c1cb096a 0xd140eb8745035e) (w 0xf1c062855908ca 0x4f433b85e90192 0x233427080e10026 0x230c25c88eb11f2)) (q (w 0x9433c86ba818f 0x13ec05c8317098e 0x3862638155036e 0x65606384c706a1) (w 0x6a424e834d138d 0xdb43e387d30f9a 0x314061890d08fa 0x23e4063819502b6)))) (q (q (q (w 0x230c25d88bd0972 0x1b941c78980818f 0x32425c88f9018a 0x31c2f48013027a) (w 0x1ebc2678294818f 0x8ec37c88f7156e 0x198415c88bd0c8e 0x1f1440a84bb096a)) (q (w 0x31c3bf88090cee 0xb04220831a818f 0xd3c2ff84930b32 0x1b2c3bc871f01e6) (w 0x3ce3e98577179a 0x25f20bcc1791185 0x4aa0cac7bd0572 0x1dc1a4412b8f62))) (q (q (w 0x210c5168748837f 0x70637185f3119a 0x7020e4c2b9043d 0x6fe06282b9037e) (w 0x1c9c596827b13d9 0x268c07541c1902a 0x95c09e84d1078e 0x12e444986bf00ee)) (q (w 0x5a0edc0c509c2 0x31c2a881650e5a 0x1bb41ad813c83bf 0x76c3e980e908fa) (w 0x77c06384bb117a 0x1fdc35b87aa81d3 0x176424941db8f82 0xb7c44941df8fa6))))) (q (q (q (q (w 0x3bc1ee842b03be 0x3a425a864703b6 0x5a074c0c709c2 0xd3a077c797037e) (w 0x1f0415c80ef188a 0x231402f41bf818e 0xf7426383630956 0x131c4fa8a5f067a)) (q (w 0x7c6173890680bf 0x7c400b85f91815 0xdb20fcc1bf062a 0x7e406c41fb8f86) (w 0xdec2ad40d981de 0x78427e82630596 0xb6c2ce844702ba 0xc32388530e3e))) (q (q (w 0xdb41f886990d26 0x17643bc87c70856 0x210a001c7d30f4e 0xf5c47789df00ee) (w 0x23fc1d7826302ba 0xf7418a800307ba 0xe06c81bf01d2 0x211c620816d0b8d)) (q (w 0x18bc42982c105b6 0xaf4061857f0c8e 0x107420486990d26 0x4f43e181fb08fa) (w 0x17643e987790f8e 0x36606c80e90f4e 0xc06c817f0279 0x267c26685548007)))) (q (q (q (w 0x3a61e681c081b3 0x6ec38289d70d31 0x205450a83a1076e 0xae4074813d002e) (w 0x136c55f40e98f8a 0x18e4330820f040e 0x36400b80e9101e 0x1f1415c88090efe)) (q (w 0x3a618a81f081b3 0x19c404283d3001d 0x120c22b83fd0c92 0x6ec0d483a90756) (w 0x2054404877f12ca 0x18fc2f880e9027a 0xcc16b86810d32 0x1e940db870504ca))) (q (q (w 0x3643e282b909c2 0x44c33040338fd2 0xcc00b818f096a 0xae406c805f101e) (w 0x31c3f48809048a 0xe12019c0030f8a 0x17e1ee842b0f3e 0x17c09e8c190021)) (q (w 0x1ebc35b8645117a 0x1fa43e288150066 0x31c001877f1012 0x59400b4003821a) (w 0x1a2c0ad40118086 0x1eba019c0c50976 0xc3e7405f8d6e 0x10c41ee813c818f))))))))) (q (q (q (q (q (q (q (q (w 0x3bc06340d98856 0x5a077c0031022 0xb7425a415b8142 0x1fcc4fd8011037f) (w 0x114c31141c18006 0x7e6604801683e3 0x7ee021823d002d 0x25612b83cd0129)) (q (w 0xc04a84330279 0x31c06280ef0382 0x1dc12b8c188007 0x20543d7826d017a) (w 0x70407780030f8a 0x25c53980ec8007 0x2840f980210052 0x860aa81dd120e))) (q (q (w 0x1a6a001c10d0005 0x121c2304095933e 0x10e428140a18746 0x28413985cd018f) (w 0x81c077c27d01db 0x83e3d288c28383 0x1cfc048848b0c39 0x8863d281f8843f)) (q (w 0x1982107c20f0fed 0x1fac3bd8373025a 0x191c096c043007a 0xfb43304223896a) (w 0x1e9400b82230572 0x25604a8221041e 0x144a107c4c10c11 0x3ec46b422189ba)))) (q (q (q (w 0x2b2c111c26d0392 0x8b604a8c81190a 0x64211ec6350fa5 0xd3c365843b057e) (w 0x17643bc8bcd03be 0x8f40c8c7d30aee 0x254270823d8f4e 0x209c28a80ae847f)) (q (w 0x2be3fb80430f7a 0x10c434f8673041d 0x120c19a84cf05d6 0x22f445d80a111ee) (w 0x191449788eb10a6 0x1ec431f86410c86 0x25e42d8420f8aee 0x298c0b48a85036a))) (q (q (w 0x15dc1078ab714ca 0x13843d887770572 0x10c111851508b6 0x8b4023823f015e) (w 0xe62023c003012a 0x21c4a4843b090e 0x235c49789ed1266 0x18fc10582b90392)) (q (w 0x76c3d58c4505ea 0x2bc02387eb0ef6 0x11e2dd8095047e 0x3da04ac0e103f1) (w 0x4f43e180950bb2 0x11c00184e10332 0x2563e787d30ef2 0x2be02380e11185))))) (q (q (q (q (w 0x1a3c24880a109ed 0xe445e68511007e 0x726413878b01ef 0x7240fcc4310721) (w 0x66409e80af0212 0x25604a80470006 0x2be04a804703f5 0x4f408481f91071)) (q (w 0xc04a80af104a 0xcb204ac047098e 0x2afc33884cf063e 0x9d433f84831572) (w 0x14f452e86610df2 0x2be21882b912aa 0x116c3f5877b0fee 0xdbc125800e8213))) (q (q (w 0x6ec0d483c1064e 0x214c45e856d0b3a 0x19142ba857d11be 0x298c42a863f0c86) (w 0x3e21882b909c2 0x311408480e1002d 0xc0cc813d001e 0x1fcc3fb87c10fd6)) (q (w 0xec2007c047012a 0xac0074047816e 0x241c461400f8006 0x3865f98016812b) (w 0x137a007c10d001d 0x15dc5e689290db2 0x42617282e9090e 0x315a0ccc21f0fa5)))) (q (q (q (w 0x78447a80170c3a 0x72625a864d0baa 0x7e623b800f0122 0x2ca405d861d0329) (w 0x24425a834f0baa 0x6560fc84770332 0x2f3434781a917d5 0x141c09e88b9002e)) (q (w 0x77a0ccc4cd1492 0x22c07b41f98f86 0x7ee413878b0f7a 0x18fc34781db0352) (w 0x4f40fc820f979a 0x3c2668a490332 0x1d342258a4e8333 0x6a441c41f98626))) (q (q (w 0x2f3434781f9027a 0x6540ea8199037e 0x17a20cac4770006 0x2ae23b81950156) (w 0x78447a8c6b002d 0x3c04881c90c9a 0xbbc5248804832b 0x1bf415886868333)) (q (w 0x4405b810b0c3a 0x32c4a4410b8fa6 0x1aac0a48cb30782 0x42c26c84cf0bd6) (w 0x35c22d84e10126 0x1b2c00885770f8e 0x1f4c25b86c1179a 0x1f0c33e86da8197)))))) (q (q (q (q (q (w 0x2adc47b80f30196 0x2f3432388bd0d96 0x1f4c25a8a5d0aee 0x32e26684e10f82) (w 0x33c23782af01c5 0x3ce210883281c7 0x11b2085c1790fed 0x2dc07981499212)) (q (w 0xae4096870082f3 0x18fc02187f1031e 0x5540bc412d979a 0x4b400b816509f6) (w 0xc05584cd0216 0x13dc2814179801e 0x72607d80f6837f 0x209c3c587f70022))) (q (q (w 0x5c18b84fa83f3 0x5e409e81f9025a 0x2ac0ca80cb099a 0xc0cc8003001e) (w 0x2ae055800f099a 0x5a4133818d0c35 0xae453186390b6e 0x1f4c3de820b09ea)) (q (w 0x4640ed88270f16 0x2ac0078bcd0c7e 0x1e9c0c886348197 0x1ddc13c8a84825b) (w 0x298c55b82bb0f62 0xe402185770d6e 0x19845e686d90c7e 0x76c08c80cb025a)))) (q (q (q (w 0x2ac5e6863f09c2 0x2cc07040ab801e 0x2ce055800f099a 0x171430380430019) (w 0x2bf415a82b302c2 0x181404f86350476 0x1fcc3c3881f0f72 0x12dc2e78bcd0c7e)) (q (w 0x2ac05988390f9e 0x1dc251400d89c2 0x2ec24583490366 0x6d4257409f8572) (w 0x43400640ab8906 0x116421b8502801b 0xa059c0a111ee 0x3600680cb8056))) (q (q (w 0x16ea070cbc10669 0x42e001802b0216 0x2ec15b825b0201 0x52080cbcd0c7e) (w 0x2dc3b88131003e 0xae4531825b0e6a 0x2f34347863f190a 0x209c3c584f503c2)) (q (w 0x5608087550fee 0xc00a81fb0279 0x1ef43e980c9001a 0x11e200ac7f70216) (w 0x21140b585b306e2 0x7e5e686d90572 0xbc23c82bb0b99 0x10bc216801f090e))))) (q (q (q (q (w 0x2dc13482670cf6 0x2f434786d90cfe 0x22c5e684bb0a22 0x560658014803f) (w 0xbe3e088730129 0x1f0c00880fb0721 0xc006802f027a 0x33c152402f8f82)) (q (w 0x2c8411b828d0126 0x1c5204ac3db036e 0x2ec13d82a50126 0x244008834f016e) (w 0xbc00a800d0006 0x22340b28a12817b 0x3c05e87f1162e 0x317c1f740bd805e))) (q (q (w 0x4c4347809308ee 0x10c0678bcd054a 0xc05e8095002e 0x1e9400b4095801a) (w 0x32e15c853c817b 0x2ba085c11b036d 0x5c02187eb0ef6 0x34001845b0216)) (q (w 0x5404a813d005e 0x22a2017c10d0b76 0x2cc0b086250296 0x6c445e85cf150a) (w 0x297425b8039057e 0x1de43e386350a7a 0x542ec87a70f82 0x2560e5800d005e)))) (q (q (q (w 0x2be029826d0195 0x1ddc13c84910531 0xae45318ab709b2 0xe9404580850112) (w 0x76c08c81450722 0x25545e6863f0d96 0x4f4218802f041e 0x2be057800f002a)) (q (w 0x540068003012a 0xa9409e4095805e 0x5c0578c0c8197 0x540068003012a) (w 0x1442006c10d005e 0xac0064015806a 0x10c400a40038006 0x560248510801b))) (q (q (w 0xbe33082b90225 0x137a01ac4cb068d 0x272c43588f7086e 0x1f143e0857708fa) (w 0x1b6434787c70fa6 0xcc3fb4049979a 0x7dc1ba4095902a 0x11404a40af802e)) (q (w 0xcc02f410b8092 0x124085809503b6 0x1260018bcd0c7e 0x1e9c2ec82f10885) (w 0x1f042bb80b3008a 0x1f1c3bc87d30f96 0xc5e686cb0d1e 0x25639c85b080bf))))))) (q (q (q (q (q (q (w 0x1fdc46184cb07a1 0x16cc05585b08217 0x15dc05082b90cc2 0x1b64347851511ee) (w 0x121c39c40ab979a 0x2adc2d985b104f2 0xbd415c8a630cc2 0x145408580ab0ef6)) (q (w 0x17c5e686d90c7e 0x12600185150092 0x20545a280c50abd 0x1f4c15c834700bf) (w 0x10dc21d84de8157 0x1b6423e89cb10d6 0xd43e2410b979a 0x14543e385770216))) (q (q (w 0x6d43bf84f0806b 0x16c424c8279090e 0x19845318ab70df2 0x1b6431f85770572) (w 0x14dc0eb4113979a 0xd4089835f0a5a 0x1b6428a84cb0156 0xd60248003179a)) (q (w 0x211429c81e90759 0x133c05982350466 0x188c312861f0ca2 0xdac42240498c42) (w 0xb0428c8437095a 0x8ec1cb81df0b32 0x124108824504da 0x2adc1e4856300d2)))) (q (q (q (w 0x1b2c4c586c10d5e 0x12dc25c8647117a 0x15dc25d8603179a 0x1f343e5891b096a) (w 0x1263e387790fa6 0x209c15d81c10ac5 0x14ec29040ab8f16 0x15ec13e4113831a)) (q (w 0x1e2c41380ab01da 0x81c24d84008157 0x254444c86390182 0x20d43c58827002e) (w 0x4b601587f68237 0x12dc36082450156 0x198415c834f02d2 0x17141108a848157))) (q (q (w 0x72c05587bd04ce 0x1abc0b481130236 0xd3c2e988bd0db2 0x12fc25c866100be) (w 0x20bc41a84bb179a 0x12415c88270f16 0x25202fc003006a 0x1b64243827504f2)) (q (w 0x2f3433086f9069e 0xb0a04ac7850572 0x1ed43d887770792 0x9d413c82bb126a) (w 0x262c243848304da 0xd3c04a86cb0db2 0xae45e684b70df2 0x12402f80450aee))))) (q (q (q (q (w 0x11ba01ac003006a 0x158c1e082910036 0x12dc36085770c06 0x4fc454401b816e) (w 0x17e07d867a8093 0x25603b808b0195 0x321400b81f71685 0x2ae41c838b0086)) (q (w 0x32e3de825b069d 0x23c34885db08c1 0xae440a8b450dc2 0xd405587f70fa6) (w 0xae440a80c50196 0x114055c0030fa6 0x163c242411b8006 0x272c08580a110ca))) (q (q (w 0x173c347818110d6 0x1f1c1368635096e 0x228435b87c50ef2 0x1f2c28a8bcd0c7e) (w 0x2f3431f88a10d6e 0x1bf412f87ce827f 0x1de43e389cb03d2 0x1adc09f85510f8a)) (q (w 0x2f3431f88a10c6a 0x1de40c087c4827f 0x1c0413c812a8297 0xae43308a630d6e) (w 0x2adc28a80430296 0x4fc2888bcd0c7e 0x4ae001811b0156 0xd541cd83a11395)))) (q (q (q (w 0x1f438f816f023a 0x9c18787c50f4e 0x184186411d80ee 0x1adc313827b0eee) (w 0x76c08e82b914c6 0x4fc28880070256 0x103408d8bcd0c7e 0x47605580350006)) (q (w 0x139a095c2c10c99 0x18f45de8847028e 0xc3e587a70bb2 0x2140a7413f806a) (w 0x1ec428886270e02 0x298c35b82791142 0x46c09f82b90cc2 0x18fc2e985cf156e))) (q (q (w 0x4f45e684bb096e 0x2ae01a80ab023a 0x46e00180450fa5 0xcc406280451029) (w 0x476001811b0572 0x51e4328611049d 0x137427380490b89 0x1260618147010e)) (q (w 0x11f4435842b0059 0x8ec1608049005b 0x1f143d385d9156e 0x1f1c3bc87d30f96) (w 0x2f3431f84b70b9e 0x12601a811d0006 0x31645080c50d9d 0x1c27c83290f5d)))))) (q (q (q (q (q (w 0x226412d812300c2 0x3140f585110c4e 0xae453188ef0136 0x12ec2e9840d0092) (w 0x2ac5e6863f0232 0x2adc09f4049823a 0x5fc3d7409b8fa6 0x4f404d80c50c7a)) (q (w 0x18fc2e985cf0092 0x4745e684bb096e 0x118c55f82348093 0x2f3431f8ab709b6) (w 0x12341b2839e8137 0x1dc409880450eaa 0x262055c0b707b6 0x4f422d802b01f6))) (q (q (w 0x16c204cc0bb0156 0x262055c4d709aa 0x46c02480350006 0x5a40d580ee8133) (w 0x1a3c14b8a65044e 0x17cc2f888cd0c7e 0xae407e86970312 0x25ca05dc78b104e)) (q (w 0x9141c580bb00ee 0x1ba205dc12d07b6 0x184062c1ab0156 0x1c040b486d904ea) (w 0x2f341a785110c4e 0xae412280bb0cc2 0x21411380c48177 0x189c38081690db2)))) (q (q (q (w 0x19845e6834f0a22 0xae404c80bb027a 0xd400182450236 0x19427740998092) (w 0x1de424b80d7094a 0x37c3e080770f4e 0x4c44dd84c9020a 0xc1ed8825054a)) (q (w 0x176401a804908b6 0x184205dc0b70132 0x173c160806510ca 0x22c25b834f094a) (w 0x1f1c01a80bb027a 0xc3e587d30ef2 0x2ee04c85d90f4e 0x123c39f40c58a22))) (q (q (w 0x5741ac83f110fa 0x1f443c871f0856 0x209426480c500ee 0x1e9c02480350006) (w 0x4f2062c0990bb2 0x1e9c05d80c5035a 0x1ec59440bb8132 0x14c41281010992)) (q (w 0x20d2062c2b9069e 0x3943fb83b1003e 0x1e2c41787bd0116 0x2f3436c80ab08b6) (w 0x2ec15c80c5027a 0xd402480030132 0x1adc473805e81bf 0x2f3431f80b701be))))) (q (q (q (q (w 0x26405d80c5027a 0xe00180350092 0x144413a8061029d 0x32c12d86270e02) (w 0x5a436c80ab0006 0xae43308bcd069e 0xe01a80990176 0x9c1cd830f00fd)) (q (w 0xd603b816f04c6 0x16e4001c10d0005 0x1ee415c87fc8093 0x1fca02fc9fb0f9e) (w 0x12440887cf0066 0x2dc06a80be8067 0xae407d833080ff 0x2ee02487ce8133))) (q (q (w 0x2fe26688b91185 0x10c062c99f002d 0x33c0ea81488197 0x1e1c40f809f0ea2) (w 0x55427d80f30a16 0x32c4618003099a 0x2fc01980bb0092 0x207c0e440bf8196)) (q (w 0x2ec09e80110f0e 0x6fa008c0bf0092 0x3dc05080890922 0x1fca05fc787103e) (w 0x5a008c0490022 0x2fcc3c3881f013e 0x27e00183bb0ea2 0xbb4177844905ed)))) (q (q (q (w 0x35648480168197 0x16e404f887d0086 0xd940de409f8006 0x37e26386890d9a) (w 0x23d45ca8219020d 0x2412077c50d0b46 0xc46180ef062e 0xcc05d8011013e)) (q (w 0x40c5b48b9481df 0x241c0ee81b9019e 0x33e0aa84971212 0x2e544728287012d) (w 0x22e406789d10ad6 0x230c28582ef05da 0x27c00180df01de 0xa7401980bb0022))) (q (q (w 0xa1446440118006 0x7b41b98618813f 0x298c089833102d2 0x20c425f82b90cc2) (w 0xe45e6863f0f0e 0x132c0e5803f07a2 0x1f3c41584b90d5e 0x230c01980110092)) (q (w 0x33e02487f28073 0x21cc65440398072 0x125c03d84c90dae 0x27423782a51376) (w 0x2dc198407b87b6 0x443e782b900f6 0xc01980390b72 0x20ac04c80e480f7)))))))) (q (q (q (q (q (q (w 0x1f3c25b898b0796 0x4422d807b027a 0xc01980390b72 0x13d2008c0cf1186) (w 0x1243dc4039903e 0x1204cc01100f7 0x9a413381ab0182 0xae453185b70ffa)) (q (w 0x18fc3c3881f0072 0x2ec105803f179a 0x1243f980490132 0x1d441dd80e28073) (w 0x16e43e781010196 0xe4008803300a6 0x2fc3e740338006 0x2f34347808b0a22))) (q (q (w 0x4f402487b90fe6 0x952019c0110066 0xb44064099854e 0x10c1d887f2813b) (w 0x57439140bb816e 0x1bb423b88751436 0x4f443c83db0856 0x144431e807700fa)) (q (w 0x12ec2e980bb0086 0x2fe01687e88177 0x13b2060c125022d 0x90418440cb8c56) (w 0x33e04580870106 0x94c128822709cd 0x18bc07e8143007a 0x15dc08540df910e)))) (q (q (q (w 0xd4c1bf887c81c7 0x16e447340e591ba 0x130c0fe40ef8dda 0x133c1c683010d3e) (w 0x255421881a9015a 0x2b625d88bd11ee 0x5a079c8250279 0x55400b40f78342)) (q (w 0x4060cb801681fb 0x5a081c90b002d 0x72c0ab410592f6 0x45e4838016820f) (w 0x5a08cc8b9002d 0x326400b411b97ea 0x4b644b8016823b 0x5d209fc1cb02e1))) (q (q (w 0x139400b41478396 0x52e50680168293 0x5a0a7c29f002d 0x2e5400b415586ae) (w 0x5860e58aee82af 0x5a0b2c1b7002d 0x7cc00b407580ea 0x5c6470801682df)) (q (w 0xf1202dc05b002d 0x7bc00b41758396 0x27e04f801682f3 0x5a074c0e9002d) (w 0x4c09e40178042 0x13fc1b884ae8043 0x1af40b581b50afa 0xae444884991302))))) (q (q (q (q (w 0x84c32f80210862 0x1dcc28a802b0eca 0xc3ae85d70ed6 0x12c4363855a82ff) (w 0x12cc1f5806b0742 0x3104218878f09fa 0x1b2c33f802103c2 0x2f3425d834f1122)) (q (w 0xae43b7817f0ec2 0x1d743b9876b0bae 0x216a035c003048a 0x78c448417f84da) (w 0x216c3ae41818582 0x64612280030bae 0xd1c0cac05f0edd 0x1dba0cbc4cb048a))) (q (q (w 0x65e0cb80398072 0x71c0b584770b41 0x2dc29781c50a6e 0xae42db87fd030e) (w 0x65c26585e90416 0x11e023825a832f 0x91c02380cb0ed5 0x2ac0b4826710ba)) (q (w 0x12f415c866114c6 0x1b6431f851513de 0x262c25a85d5179a 0x27ec12d4047896e) (w 0x2f3431f8a630572 0x11e3e780470ede 0xfc00a80c11431 0x12dc4c5882b0fe6)))) (q (q (q (w 0x82412482470246 0x12d42ea826710ba 0x18fc531866102d2 0xae45e686d90156) (w 0x163402385150ede 0x563e7819700d6 0x2ec01fc7971021 0x65c00a87cf0ede)) (q (w 0x1f9c4e440158e76 0x1ac2dc8014808f 0x1ae21880a2802b 0x8f2051c4310925) (w 0x5fc00a84e1048a 0x2ee00a800f0ee6 0x28a060c40708c1 0x3c3b9802104da))) (q (q (w 0xb6205dc0bb002a 0x18fc34786d90182 0x3c05d8b468183 0xcc3b7400f802a) (w 0xac00a873b0177 0x652065c00f0b72 0xbec4e04169848a 0x16e4065816882ff)) (q (w 0x131c0a540cb801e 0x131c4f787cf007e 0x5406585150076 0x32c28a803b0066) (w 0x43401d4033802a 0xcc00a80cb0a2a 0x1dba007c00f0b72 0xac01c40158006)))))) (q (q (q (w 0xcc122805e8067 0x106c41540338ede 0x17e00189448073 0xf72019c73b0065) (w 0x7c07940cb889a 0x96c3c3883113f6 0x91415c8a630156 0x16ec2c687cf0066)) (q (w 0x2f3436c863f0992 0x27ea079c76f001e 0x1634019825b003e 0x1b64055834f0b76) (w 0x1e1c3e782b9179a 0x4f43b7800f1062 0x16ec07987310196 0x3cc05d87cf00b2))) (q (q (w 0x504128401f8e76 0x78c4444033811a 0xafc4c240598316 0x2f3431f82d70bfe) (w 0x291205dc4b71316 0x7941dc40cb84d2 0x17fc1268251057e 0x18bc5e6863f05ae)) (w 0xf3896a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150643533480057020530),(1,16644522015),(2,30225064149929771279728646),(4,63229100089351),(6,8080218887670598983702),(7,15772106807),(8,927843790100889631),(9,1761313),(10,16644964538),(11,69823362113455085803675694),(12,14161666199),(13,8080218903068191186971),(15,16107651127),(16,704545),(17,1080993118688862322),(18,1058472920454709362),(19,118211393142934),(21,1794255),(22,968323949811458074),(23,1072090532096612891804014297120),(24,61964384938171274156474513),(25,11437373169657520185351),(26,72846451569883780872028183),(28,1080992568865349731),(29,127001244287006),(31,8855418972538098941983),(34,15436537977),(35,262473514831676752877232701512),(36,16174759967),(39,409845160357314579),(40,2028466281170160629202035841130502),(41,986406528108871734),(42,132503030833198),(43,102815948292142),(44,11142315362309238022189),(45,594267440659900174887608541230),(46,435608955238972847604334823373357428449302),(47,136351925051507),(53,299616249887962148147464618016),(55,65890700316498841330507798),(57,119309226369078),(58,128105185640494),(60,3357640720226378317850),(61,102266795638815),(63,544759510605735849569378623515),(64,117659959230487),(71,136354878382234),(72,12483526717),(74,8080367521303252688919),(76,8523328055558881411103),(77,299611714386699475165250732038),(78,69521278376587312035520538),(79,9187316318854703898670),(80,193519348719648),(81,66528171712568),(83,8892371075658583056529),(85,25502195772),(86,2454453844713264616878167260741664),(87,1085468125242007598),(88,75263602079690012673384598),(89,15054128497742993547296),(92,127008761258150),(93,19940509272580542821514415495455195168),(94,1085494516071407662),(95,65894390196733391468224538),(96,560801957901843578461484892612726463152160),(98,129208119910446),(99,123323420558923465891250201),(100,16643981345),(101,487304289940056460222410881779130421264418),(103,23576710133417695477227543),(106,127007217606702),(108,127007485534297),(109,1080985420496978064),(110,108816532174561988472799270),(111,8782565639842110285384908540207126),(112,511825889608658945858178486160667854905398),(113,4464630038075687002144),(114,8523382168583600185458),(115,127243907139973097386860582),(116,1040449725315604526),(117,19109721492803252272932525194952826906),(118,7139655792371633129678117485674521),(119,8892294513909993750560),(121,18943527324513387903853903513211125792),(122,284756435391235138336973930502),(123,12550758446),(124,102816619053134),(126,127005875298350),(128,11611234350),(129,7896143326083057901614),(130,11409891374),(131,1040455772025569327),(132,4464630038075686969421),(133,4464634541675314372640),(135,1277985),(136,2039841),(137,1630361895557357613),(139,127005875322926),(140,1044962122311065646),(141,100616656527406),(142,131957167611950),(147,18943669410320545996094440448819847202),(148,14905419600110310195234),(149,3221594144),(150,132503433453614),(151,11812552750),(152,990912328974418034),(153,48384350765078),(154,12987489691780497276944),(155,12081004712),(158,1753174),(159,126455716831279),(162,206724829847640),(163,126455045496879),(164,1121523315976249390),(166,747804643539490373091471999016),(167,963884131992952878),(168,8486186851289478258711),(169,842273745968218226),(170,824257699667869742),(171,1040432681274720302),(172,9150580474289180573846),(173,127005875159086),(174,119311441690777),(176,8523413693780991590447),(177,1612345298024603689),(178,8892371076209278074926),(181,7248511035),(183,98967925956654),(184,11812577326),(185,136904701567183),(186,8855473083354196598806),(187,74962256293718162583183475),(188,97318389268513),(189,131957167767739),(190,1085485721925050566),(191,109407246106646),(192,3758481453),(193,9187518983037898793074),(194,1080990366620311591),(196,18136064199188913963876374),(200,136351924543520),(201,747805852612901954708832616486),(206,1085496717980688557),(207,3691380761),(209,8892389116448727556303),(210,9150666024529219026975),(212,1585333595462623264),(215,1414190210337841178),(221,1585333595127021600),(225,1121499123901980838),(236,1277980),(248,168777316712454),(250,1117016967100424306),(255,11437499269896189689875),(257,6368924221690545846916723656425478),(265,14630494238),(266,11289920815357093109778),(267,136903761952921),(268,100617462112370),(269,1121520566727778418),(270,102816619585650),(279,12214255649),(280,1711543786435682336),(284,12550627361),(285,1441218405239021600),(288,179772432990214),(300,986403230916870298),(304,70730241089731879131857010),(305,132505379938511),(315,842273747646120104),(320,1585315452647899153),(325,8523377664983972364403),(329,7505387856700126030729720984199195),(333,63779392602162),(336,71946777681972486200700469567958466566),(341,15975272211790069760031),(356,103916332548273),(362,131955825270898),(368,127007485247511),(369,282276625233717865230715060255),(382,134155586125875),(386,4464634533977927385120),(388,12027664488512367419398),(389,12027736546106405347334),(392,2039838),(397,31738066224962816346259490),(406,846853145309220565352855535686),(409,8080516178031825715357),(411,1002817873374779577945752330262),(412,103916399558813),(415,98967926169768),(416,116562259992721),(423,4026990624),(438,193520154116128),(446,2332729671694228797331117286088726),(459,13208413748962376736809),(472,129207314800794),(477,75264155662188648540119154),(484,113652235457531251960594505),(486,127008023109785),(492,120410819158130),(493,120410953375858),(494,127008090284239),(495,1693419988063158360),(500,1080990918591561806),(511,1837526379173314600),(513,103371201177185291808202822),(520,11437526324480443850790),(523,1540279456911376406),(524,1540278906820018198),(527,100063678767134),(538,9150548930945954291766),(542,31738066224962816346284066),(546,264949393471234821048244518918),(552,218255339962374),(553,222653386473478),(554,224852409729030),(561,213857293451270),(568,616567892599378012461369319538),(575,14942272545964605792262),(576,517972787932479526),(580,3221487645),(585,66528171720760),(586,13893157019),(588,7785373756),(591,74962034734607802572284018),(592,1022601344229814078840305811543),(594,30790016974870),(595,66526561099808),(596,12618090908207934595091),(601,66528238829624),(602,432),(603,420),(604,416),(605,428),(611,129208120270962),(612,15705358563),(613,15436898419),(614,15705333875),(615,222657816272968),(616,1666451723256750181),(620,224307083714632),(621,1823983689890258962),(622,1751930493898842135),(625,424),(632,32947139636544433371283490),(642,17531416866987304116436998),(648,17594266632214),(655,842273747042017394),(661,11140472878),(664,1585333595126628381),(673,8043600154838469697559),(677,1116992767172804638),(686,1058466321506164850),(692,134705409581170),(694,1099007517198532722),(696,134154512908402),(697,124258908258418),(708,119860592615502),(731,3959832618),(735,126458200187082),(739,2312442300355490579888528234397714),(742,15089887040847405711394),(743,3449143),(744,3481903),(745,3514655),(746,3547451),(747,136351656124446),(752,13825064993),(756,12482723873),(764,132505044304017),(765,14499591230488700059682),(767,3758489632),(769,63779392733266),(770,136355549462585),(774,11031603344631304355874),(776,2312442301262406305528384630046738),(777,1085496716705767622),(779,3547439),(782,66528171753532),(791,3547447),(793,4464639043075850993704),(794,66524144861216),(796,481918149437308975),(797,571996609764109550677930729494),(798,10551929453568162258970),(803,3547457),(805,15435874337),(806,4026925088),(811,3318099),(816,3959816224),(817,1179681),(818,25841274978329),(820,409868250168680467),(827,14630469665),(829,8080367507011749019670),(831,3514711),(837,3514715),(838,175933739196448),(850,3481959),(851,2957639),(855,3416427),(856,3481963),(857,26391433527334),(858,15704342561),(860,30789479956497),(862,66527433523256),(864,3449203),(870,1121520564311597170),(878,1842027227269890082),(884,282280554095039643588122443794),(886,6174736416),(897,1085496717511090321),(921,1441254139098431518),(925,1966113),(937,1062978720179241074),(940,136349643120670),(970,486439341250707488),(972,103366643867762),(977,842273746773524594),(1058,6174670880),(1062,103370832354893808502767703),(1063,129206509478033),(1072,109411771653782901061181479),(1073,136349642858526),(1075,5905842205),(1077,6107627552),(1079,842274297670320242),(1082,1058466873409683663),(1084,986407080079573106),(1085,129207784521915),(1088,7342531893376476957884493351698472),(1091,3547423),(1096,4026990640),(1098,1116992773346951200),(1100,481918149437284378),(1107,226507180695612),(1108,1396182408629731366),(1113,11812519982),(1117,1711434386572542012),(1118,3514721),(1132,108816532386240517144068136),(1133,3449175),(1139,1117010367546597430),(1141,3416445),(1143,136351656902713),(1147,1585333594590093344),(1161,1053905541636317214),(1162,481917599413043247),(1168,1058473471284396146),(1172,66526628208720),(1178,8634112154473641828406),(1183,100615783858237),(1186,136347294523422),(1187,1117021357562339383),(1188,1666398390298755122),(1190,136349642858551),(1191,265738769112760346),(1194,66526292607008),(1197,13208332681418425950255),(1199,517973337956999210),(1201,15772434587),(1202,1117012560395837527),(1211,411078048925814595148352666896638757109794),(1216,66526561099856),(1221,3449191),(1229,698121170335785047),(1232,104576326557677776622018591),(1233,203417369329699),(1238,12765664862997775466522),(1240,9150638968851158327395),(1243,819734300642893855),(1248,47834259308566),(1256,14765744338),(1257,175925618802717),(1260,1080993118353457354),(1271,1080993118353580239),(1277,1080983769818849307),(1279,1666398390298886194),(1294,1441283832623267872),(1301,16711794735),(1303,120410617757883),(1306,15839617250),(1318,14905419605058649391138),(1320,96766419599393),(1339,11437526291494759424041),(1343,1044962122311327951),(1346,247603725700719154157431570448),(1347,1103511116020621519),(1354,129208053096635),(1362,66526560649241),(1367,927841582420713503),(1371,175929981050912),(1372,14315123789751940145186),(1375,14905419600110645796898),(1376,102816485294234),(1379,16711598134),(1397,1040455773166624934),(1408,3652689537967054798854),(1417,13825605679),(1423,851283145185796126),(1425,1040455773099507878),(1432,65889777844154731103141894),(1442,136354072559709),(1443,129208119345182),(1450,13208386729564038815782),(1458,1116991675178483832),(1459,129208053055695),(1464,968375087236792473),(1471,1116992770998689846),(1475,129207314825403),(1483,13960339627),(1497,1035926881885814886),(1498,9150620988537844391975),(1502,11437373169657520111647),(1510,413),(1511,34457706651298201522634779),(1528,113261911916591),(1568,1693419987324821559),(1570,1117005969499996217),(1578,16107814959),(1582,1245217),(1594,1035941170838364191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561602 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x44c2db84bd05f9 0x15d42bf8a85031a 0x10c40b684930b36 0x2f3436581151882) (w 0x1ccc01084b90d5e 0x1dcc3b687570ece 0xc12285e90bae 0x6440078bcd0c7e)) (q (w 0x1af40b686b28227 0xcb208ac26f0276 0x2afc18d86570646 0x1b741ff414183c6) (w 0x5a62f481908297 0x79405580330405 0x63c48a82b903c6 0x2f3436c826d02d2))) (q (q (w 0x8425a85d50c5e 0x64400786b50226 0x7c2dc80030ee6 0x1dca00fc7b9001f) (w 0x3c3ad8033808a 0xa4c4d640ab8006 0x12dc36084bb0d16 0x44e1e384b90d5e)) (q (w 0xac40889fb0059 0x2684015881082d3 0x12ec34585bf0686 0x1dbc0b4813d0f9e) (w 0x5560b8815482d3 0x1e44a7851b0f29 0x20c440889fb08fa 0x5540f087cf0ede)))) (q (q (q (w 0x474264802b0d9a 0x1e600f85bb02d2 0x47603c80c5003d 0x12c026844f0169) (w 0x16c1a0828700e2 0x4045cb8097067e 0x27c0ad81171166 0x47407e84cd15d6)) (q (w 0x12e2dd8079003e 0x1fc07880910311 0x15a423880a50152 0x1d40a4876f01b6) (w 0x86409b816f0592 0x7404b828702ae 0x640c38101029e 0x45c45980d500ee))) (q (q (w 0xac07487cf02b6 0x12c03c801f01fa 0x4c5b340198b76 0xd8433b401d8032) (w 0x12fc2df83430226 0x7e01080130c96 0x1b3409b817902e1 0x1324331811b003e)) (q (w 0x17a400e86b50b76 0x760078019045e 0x3fc3318017021d 0x74007822f0026) (w 0x1243ad40178032 0x11400cc00f002e 0x5c2dc80030ee6 0x4dc02a8154803b))))) (q (q (q (q (w 0x7200fc017025a 0x40a024c019018a 0x2bac05c88b30aae 0x5c02484cd0232) (w 0x12600c801d01fa 0x7c0ad827f012d 0x5c02480e902ca 0x1d9200bc01d0032)) (q (w 0x36443580198056 0x7600180ab0ee6 0x229a00fc84d0ec9 0x84c02f82b90942) (w 0xedc38180d90eca 0x843ae87730cc6 0x1dbc0558b47003a 0xac00f40498006))) (q (q (w 0xedc25d867f0042 0x36400a801d0cc6 0x5600187730156 0x1ba413c81e50e65) (w 0x12640b5822b0a76 0x5401587650426 0xae42db889900ca 0x1d740c787670ee6)) (q (w 0x1243b68bcd0c7e 0x56001800f002e 0x5200ec02f0969 0xfc3b740158b72) (w 0x4343e7802b002e 0x3ec1be40178ede 0x5400b401f81d6 0x5e09c86b2802b)))) (q (q (q (w 0x4600a80110edd 0x44007807b0eb5 0x51c09f8a508023 0x4639d8010805f) (w 0xae445d84cf157d 0x1d6a01fc661156e 0x440078003017a 0x1b6447b803e8093)) (q (w 0x12ec5e688bd0c7e 0x1d5c3ae87730092 0x2ac00a87610ece 0x3c00e403f8006) (w 0x63c00187670eba 0x1d7401f803b017a 0x3c001875b0156 0x24c0ad401d8022))) (q (q (w 0x22ca01fc00f0eb6 0x6ec34c86470d1a 0x1dcc1d3803f027a 0x1bd400a87610eba) (w 0xc3ad80fd003a 0xb6a01fc0ab001e 0x3c3ad80fd0a56 0x22f43ac82808093)) (q (w 0xfc43180490c8a 0x7437a80150ec2 0x7458980030156 0x2bc331401d802a) (w 0xc3ad87730022 0x12ca01fc01d001e 0xc3b9843100be 0x63c00b8b228093)))))) (q (q (q (q (q (w 0x4c00a86b5099a 0x28d425e801a802f 0x84c2788537035e 0x17c30e81090b62) (w 0x9d413c80170a2a 0x1d743b9804905a6 0x1b6401087670eae 0xc25a85d5179a)) (q (w 0x5c16780a2802f 0x5e00187730042 0x1940f181e50dd1 0x18e444c81270456) (w 0x25dc0b386b28037 0x6c15a82b305a2 0x12d430b84b30d7a 0x194229401b831e))) (q (q (w 0x18e444c80410c16 0xb4c1678279029a 0x5c01d818f0036 0x1d743b9800f0862) (w 0x138401087670eae 0xc3b084b50c2e 0x2ac01f801d002a 0x3e05080c68007)) (q (w 0xe00885b90005 0x21aa008c8670e85 0xa3c001401591ce 0x6e07b8002802f) (w 0xa00ec2c50005 0x34c001403f834e 0x12606880028083 0xa025c2a30005)))) (q (q (q (w 0xab4001404d819a 0x16e154800280ab 0xa02fc0170429 0x66c0014071843a) (w 0x1e63d1800280eb 0xa03dca2f0005 0x9dc001405780ae 0x2465c3800280ff)) (q (w 0xa04bc86f0005 0x5c0c9409f893e 0x2a654a8002814b 0x2f3a055c0171661) (w 0x2c7c00140af802e 0x2e611c8002816b 0xa05ec7990005 0xccc00140c590f6))) (q (q (w 0x34619c8002819b 0xa069c0f90005 0x70c00140d58306 0x36e0a9800281b3) (w 0xa074c0170b8d 0x157400140eb833a 0x3de00b850481e3 0xa07ccac10005)) (q (w 0x5c15040fd8a3e 0x40e00b82e28203 0xa011c0230005 0xb54001410982f6) (w 0x44e00b86108007 0x3ca06fc01701bd 0x41409b4017802e 0x18c49a856681e7))))) (q (q (q (q (w 0x3ca082c08300c2 0x158202bc0f900ae 0x20ba079c93516fe 0x80402d41179362) (w 0x46e31a875a8233 0x193208ec0b70059 0x46c3b941278dba 0x107c4e98736825b)) (q (w 0x1c288413f8ee6 0xf1c04589c0800f 0x4f4201896511ce 0x15a0a3c4bb0cfe) (w 0x6c09740578036 0x6c0f084888037 0x2e402b804d03b2 0x10c008401b80ae))) (q (q (w 0x54425240118856 0x15e25b85cf049a 0x1dbc0c286051779 0x4be0d2876e8173) (w 0x4bc01080b9045d 0x2e600d84b70b9e 0x29202ac20100a9 0x99c12641498c1a)) (q (w 0xb04052414d840a 0x136c3078abf0c9a 0x27641a1866908a2 0xf44f7884f1022) (w 0xdc387851518aa 0x174440f876f0f0e 0x32c05d40a589c6 0x2ee01c883100b2)))) (q (q (q (w 0x1a942e7814d014a 0x61427184b70ba2 0x1e1c40f87b91056 0x2e42c6801b0996) (w 0x74431a40b98e76 0x1560c380548197 0x13b426981250135 0x20c01382fb09d6)) (q (w 0x50c27186a500ee 0x50c1368251007a 0x9e00d84b70b9e 0x18d455c84dd04a1) (w 0x31143f5877b029a 0x53e02184b70b9e 0x9c09e826d1779 0x50c25b85cf029e))) (q (q (w 0x2afc09540278036 0x19a427684db1602 0xe6c1ce834305f6 0x57c1d883b7102a) (w 0x2d943fb8713029a 0xdc01388270f16 0x6c0a1803d0086 0x1a9405c84cb01d6)) (q (w 0x9e25b85cf09c6 0x16640a6c32b0295 0x9b411d815f0926 0x205c4178bb30aee) (w 0x18fc36580270f06 0x132c05c80eb179a 0x16640a6859a804f 0x9b431f86cb0476))))))) (q (q (q (q (q (q (w 0x173c08c88a8829b 0x50c1a784b70562 0x9c3b58773083e 0xd0c33440278036) (w 0xec41db87af0736 0x1bec01e8bf10136 0x1ec43ad87bd006e 0x2e400d80270eee)) (q (w 0x26c2698598804f 0x2f34365810504da 0xf42bb84b70d82 0x9b4128824d0246) (w 0x5460a184b70b9e 0xbec02185f90fed 0x45c01b895b0e26 0x45e27186a502a2))) (q (q (w 0x15dc31a81e50299 0x45c3c18817105e 0x120a8c01b179a 0x164af80090a76) (w 0x834002800b0889 0xe5c4ad85630822 0x1dcc3b689130286 0x1d5c3b3876b128a)) (q (w 0x173c27186a502a2 0x1600d84b70d82 0x115411484d90c39 0xf24034803d01ee) (w 0x24d43de8b7f0ac6 0x1ec43da875b01e6 0x1a9436080050eee 0x2f3427184b70d96)))) (q (q (q (w 0x2605c801b004e 0xe741d083b70269 0x22013c3b10017 0x51a004c0b90b72) (w 0xedc1d8839d05f6 0x4c33180430bc2 0x2e400485b90036 0x9b40b180dc80d3)) (q (w 0x1aac2dc8947097e 0x94c091820d09b6 0x8bc045814304a2 0x173c27186a50042) (w 0x1a4325801b096e 0x28a034c0090172 0x16e40108773083e 0x2605c800900d2))) (q (q (w 0x292034c18701f1 0x894265882b0286 0x2963dc801b0012 0x2ea05cc323019d) (w 0x4bc2c68787103e 0x1a942e882250286 0x2943dc882b09c6 0x1aca052c0090036)) (q (w 0x16e405240bb8286 0x33c31a882e819f 0x7945e6814c81e7 0x1e0c00d857701e6) (w 0x3ce067882f102e 0x9a416088270291 0x4842ff864d0c6a 0x138c2e881430176))))) (q (q (q (q (w 0x7fa07bc01b0a2a 0x53c3fb40f98106 0x2c0427682fb004e 0x3dc0f281e301f2) (w 0xf40218037019e 0x50c0528009044a 0x138c35284bb117a 0x6c07984b70b9e)) (q (w 0x1a603480ba81ef 0x4fc454801d0231 0x2407b80cf0ee6 0x173c5e6863f0286) (w 0x2ee00d80f3096e 0x2fc407183b10f5d 0x1ef400d87b10a2a 0x1205dc0bb019e))) (q (q (w 0x1605d80a50b72 0xbec29281d30901 0xedc1cd839d0686 0x138c3588bf1136e) (w 0x1edc49a875b0f6a 0x6c05280bb000a 0x6c034864a800b 0x1a60048005045e)) (q (w 0x12dc2e782d31779 0x8400d864b0286 0x2c2052c005045e 0x1b43b98031042e) (w 0x20408780a3003a 0x1bd42e7825100ee 0x50c0f382d3096e 0x2400d80a50ed6)))) (q (q (q (w 0x8bc010801301fe 0x258a002c069000a 0x532004c0050996 0x2e427440138aee) (w 0x1a943c3803912b6 0x27200ec14309c6 0x45a018c0b70082 0x18f409e80310b72)) (q (w 0x2405b84bb0ba6 0xc400e80050036 0x10c288863d027a 0x12ec2e98005016e) (w 0x4b200ec01b0012 0xe4c29281cf0b72 0x244c35884950ec2 0x1db424082fb09c6))) (q (q (w 0x743b7876b0286 0x7600d8009000a 0x1ddc04d8ac70f79 0x144400381050f62) (w 0x12dc360801d0eb6 0x6c0028009016e 0x1dc1f4813c800b 0x221c02185110c7a)) (q (w 0x5cc0bb4007896a 0x144431e82e08013 0x53a00ec4b5110e 0xc602187f70196) (w 0x18bc020c1d104a1 0x253425a889500d3 0x28e5f8801a80db 0x1d5c09681e50025)))))) (q (q (q (q (q (w 0x4e3b98bcd0ece 0xc4052ca2b0035 0x29400940318036 0x14270801b0062) (w 0x2ae413389d28063 0x4e2dc80128163 0x6c0b983cd00d9 0x2042036c0050062)) (q (w 0xec4036813d06fa 0x1c05b80fb0f0e 0xc41c584e10036 0xf1c0bf40b9800a) (w 0x3ec0158811020e 0x13340048007027a 0x14018801b0172 0x4a4043847e800f))) (q (q (w 0xc2c4d182408013 0x2594190840f009e 0x12dc360806f028e 0x2c4244406f827a) (w 0xf1c3bf80ab08c6 0x134409e84a90832 0x9c1d8806d05f6 0x191c36080b701f6)) (q (w 0x12dc00e867f117a 0xc400384bb096a 0x6c01b803d000a 0x22c1c5806e803b) (w 0x1384015803d027a 0x13340b080070b72 0x6c0028031003a 0x1c009876f000f)))) (q (q (q (w 0x1e00284e10036 0x1c3dc40138146 0x255407081a8803b 0x2dfc3de813d11ce) (w 0x16e45e6868f0d96 0x1cc00983dd003a 0x1600284e1000e 0x142003c0430035)) (q (w 0x1b740634013956e 0x22f405080ed069e 0x1b7416b401d8976 0x3c0f181e501da) (w 0xc22007c63f0d1e 0x2d5406e83230d4e 0x12fc01e81d10902 0x9e25b898b03ca))) (q (q (w 0x17ec06c86a911b1 0xb0415f826502c6 0x262c2c6864d0bfe 0x1944a44031896e) (w 0x144401e809b00ce 0xa6a01bc4b70d82 0x26a028c06100c6 0xdc0288063807a)) (q (w 0x15dc3bd87eb0036 0x19600380a50fee 0x257c13285a9069d 0x37409c81cd01b2) (w 0x16342bd85fb0d52 0x7940f184b71316 0x1734059406d8062 0x1d5c0f181e500df))))) (q (q (q (q (w 0x9e403740738ece 0x1cc32685ff0582 0x12d445e8647156e 0x1d843b387570976) (w 0x19405287730036 0x4f400f881080cb 0xe2c27081730056 0x1be2dc881f0f0e)) (q (w 0x16e403784cb0211 0x1bc03240a180ca 0xbfc29c80f480df 0x9c301848112be) (w 0xc403681d1039e 0xf4418882b0072 0xe2c00d8787103e 0x19403785b90b1a))) (q (q (w 0x16ec013c0a1000a 0xdc028809a8063 0xe601e88070aee 0x2052028c3630189) (w 0x1dc145406d86da 0x1be0d1801b006e 0x286091812513fd 0x10ac0a2806d00de)) (q (w 0x12ec45e83dd0346 0x12dc3608bcd0d96 0x10b4192804680df 0x2d140368845078e) (w 0x11e25d88bd102a 0x21604280890135 0x11c0508037806e 0x1bc09e802b09a2)))) (q (q (q (w 0xe2c00d84b70d82 0x1b2c1ef40478a2a 0x1be1ee842b179a 0x29fc21584fd00da) (w 0x11c26683dd0056 0x7a023c4bb117a 0x138440388150f16 0x7e25b86c109a2)) (q (w 0x28426880370071 0xac00f84b70d82 0x9c1c5801b008e 0x23a00fc0650062) (w 0xac0228815023a 0x140328027003e 0x20544cd808e8063 0xac0228807168a))) (q (q (w 0x194002801f0062 0x9e3b7801f804e 0x84c0ae88630609 0xf740d186130856) (w 0x62018c773062a 0x25140188763094e 0x7c01385b90ee6 0x16e4019401980ca)) (q (w 0x7c00c876f0063 0x13f40374019800a 0x1942dc8a7f0ee6 0x9c00f8019099a) (w 0xce2dc80268033 0x1dcc015806b0ec9 0x138400c87630066 0x7c3b380650716)))))))) (q (q (q (q (q (q (q (w 0x6401880268033 0x1fa002c005003e 0x344066805b00ea 0x43c62e8049014e) (w 0x7e39d80048033 0x124a013c10d0009 0x251424c40318bae 0x107c16780190eca)) (q (w 0x16e43b984310926 0x1433180270042 0x16e400f4019803e 0x10c40228030803f) (w 0x8400c801f0ee6 0x34a002c027000a 0x1eaa00cc005000e 0x12d200fc72304d6))) (q (q (w 0x78c00b402781be 0x3f2019c5ff0063 0x643b74037830e 0x1c8c0cf87aa8073) (w 0x74400b4045800e 0x1c3f5877b0f56 0x78c00185b911de 0x317400d8005008a)) (q (w 0x1eac00f8102808b 0x4f400d80050086 0x67a00fcc5d008a 0x1d9c3ab8bcd001e) (w 0x7c38b87610eb6 0x7200fc01b18ba 0x1c5c332800f0256 0x2f3400c87570ece)))) (q (q (q (w 0x7c00280d30036 0x14011400f98ba 0x7e0a58890803b 0x3a011c0050005) (w 0x9ac081404582e6 0x1ee4398801b000a 0x1dbc002838b01a6 0x16e40078045027a)) (q (w 0x11e07d802c808b 0x1ee4398826b02e9 0x34c001801b0102 0x114002800f0716) (w 0xac00740458b72 0x14081801a80b7 0x1a3c005800280cb 0x6c18a8bcd0d72))) (q (q (w 0x221c02e4003800a 0x1c7421a863f0bc6 0x2f3425a87770f62 0xc09e80810206) (w 0x114477801b00b6 0x14007838b01a6 0x16a431988608007 0x78c0a686af002e)) (q (w 0x152c3328bcd0972 0x1d6c01d8773025a 0xc3ab87670e2e 0x114477801b09c2) (w 0x14007838b01a6 0x12d403485fe8007 0x13c031400b8036 0x1ddc3d887af0f7a))))) (q (q (q (q (w 0x23bc00d805b0016 0x3c1c580d3008a 0x56443a4017800a 0x150a01dc07707b6) (w 0x11400b803b008e 0x14007838b01a6 0xee55287bc802f 0x744128871d0f5e)) (q (w 0x12d4317801b0bfe 0x16e002838b01a6 0x15c39487190225 0x1400d807d0106) (w 0x15c01d871c80af 0x78c0f2805b0a86 0x13240fa85ff069e 0xc477801b002e))) (q (q (w 0x3c1c580d3008a 0x19c04d4017800a 0x10d42888133007a 0x1943bb87b10f7a) (w 0x6c00b813d0102 0xe2c069804511de 0x46a00bc005001e 0x6c3b387570062)) (q (w 0x50c018c75b000a 0x1d6c01dc76b0ee6 0x1144778003002e 0x3c1c580d30036) (w 0xca001cc5d000a 0x6c413878b176a 0x37c3f7400f800a 0x6c00284b50086)))) (q (q (q (w 0x1e00387f6802f 0x9e00280270035 0xce00283db0121 0x11609e808b002d) (w 0x74019801b17e2 0x105a02bc02b0ede 0x18ec15582fb0d02 0x1c045826d0862)) (q (w 0x2d1c00284c70b72 0x15c019813d000a 0x1e054801b17e2 0x2a1c299804b0ae1) (w 0x98c2a6825907b2 0x1c1af839b0766 0x14078800500ae 0xce07d80be800f))) (q (q (w 0x10b426d8a4d0181 0x13c1348267085e 0x6c5e681030132 0x12e23e808b000a) (w 0x22c027c0271055 0x8c09e87b900af 0x1eba00ec76f003a 0x40c09e4015802a)) (q (w 0x11c013405b8c0a 0x72023c82f102a 0xe62dc801d8072 0x23ac02185890b5d) (w 0x248409c82530c52 0x4dc10085370a12 0x42b987530aea 0x41c210803f0ada)))))) (q (q (q (q (q (w 0x3ac00d802500ee 0x1fda000c005098e 0x4f402187e9094e 0x74003801b0002) (w 0x14400d8bf10072 0x44a000c005098e 0x39c45484d30246 0x79463a80258286)) (q (w 0xd3c2e7808303c6 0x9b425b80170c6a 0x114002801b008e 0x4003801b155e) (w 0xd400540178072 0x14001804704da 0xb406180628017 0x1ec43d787bd006b))) (q (q (w 0x1c00d800b0eee 0x5c01c8001003a 0x20bc253880c8017 0x5400bc08b004e) (w 0x1c000800b027a 0x2d1c01d40018072 0xe4000875b0bae 0x64000c0050036)) (q (w 0x164c03982da8017 0x1bb431f868f0afe 0x1dcc3b28bcd0216 0x16e400587670426) (w 0x1c00e800101a6 0x628a80050036 0x2e1888007821a 0x944030818101d1)))) (q (q (q (w 0x173c280857f1152 0x10c425b86bd0966 0x50c00580c90bae 0x1d5c3b38b470ed6) (w 0x1400d822f000e 0x3f2003c0010042 0x43c0038005007e 0xeec09840018002)) (q (w 0x2872003c049000a 0x18fc01e810103a2 0x4f40458bcd096a 0x16e400d80050046) (w 0x744093865a8017 0x207c3c381010616 0x9a4057803d1382 0x144425a842f085a))) (q (q (w 0x14021867b0206 0x12406b84e108b6 0x1402480950036 0x16e40058007027a) (w 0x1ec1bc8496800f 0x1410d83db13a2 0x2c02b813c8017 0x13a005c0070992)) (q (w 0x140058049012a 0x2b1c00085b9000e 0x4a419b8810800f 0x4040e8864d0582) (w 0x174c01e881f0f0e 0x12ec25a826904ce 0x8c09e808b0206 0x16e4003801b000a))))) (q (q (q (q (w 0x1e2dc876f158e 0x1400d802300b5 0x18d2005c7b9000e 0x10c3fb8c450082) (w 0x4200ac4b70b9e 0x1dc04a88790092 0x6c0038005002a 0xf74072815c8023)) (q (w 0x4600180050022 0x22c01580150035 0x460038011027a 0x4f400ec0850019) (w 0x1ddc3d887bd00a6 0x1c002801b0022 0x5402180328023 0x8e00880070036))) (q (q (w 0xf7418a844702f9 0x8e00580030046 0x259408f88270095 0x40c04c810104da) (w 0x22c002801b096a 0x22c00a801b007a 0x1c00d8023027a 0xf3405140158022)) (q (w 0x1ebc23e80ef0006 0x2e0058011002a 0x22c0068027105d 0x1ec400e87bc801b) (w 0x7d409e800d0eee 0x400d84c9000a 0x22006c0070016 0x164016823104d2)))) (q (q (q (w 0x20545a2800f004e 0x209c417878b106a 0x138c2e88bcd0c7e 0x2600b813d0036) (w 0x1e0c40680130139 0x3e5e6863f102e 0x173c00280250035 0x1040418087001e)) (q (w 0x18d411d81e303ca 0x5c09e800904da 0x2f3431f84b911d6 0x6c00684b70b9e) (w 0x26003800b0002 0x1ebc435803511cd 0x243bb87b10f7a 0x26003801b001a))) (q (q (w 0x1abc0a685a91101 0x4ec0a181cd03c6 0x46c2a584b9179a 0x6c3b387570062) (w 0x1db43b985d70eb6 0x1e00380090002 0xc049826100f1 0xb5a004c00500e2)) (q (w 0x36c132804d127e 0x1c4001809316e2 0x64003400b800a 0x2b401b8736801b) (w 0x1d8c5e6868f0a62 0x14069845b0012 0x263b9876d0ece 0x18fc218800b0ec5))))))) (q (q (q (q (w 0x1d943b98bcd10d6 0x1c00683110012 0x2608880078002 0x452005c10d000d) (w 0xc9c0a58a7700aa 0x224415885ab1252 0x6c22d80490282 0x236c2e786bd000a)) (q (w 0x12cc2bf857d096e 0x2340f8400d8862 0x29dc128806100be 0x173c002801b0276) (w 0x10f400f400f896e 0x3433b8981064e 0x3c35e8767021e 0x175c21884b30afe))) (q (q (w 0x24064800b0eae 0x1c010801b045e 0x94403080e8801b 0x340a180591152) (w 0x173c2e8857f001e 0x10c425b84e30966 0x2c3ab87670bae 0x1411780090192)) (q (w 0x6c00386b50042 0xa0c04f40098002 0x2e001800501aa 0x25a006c0050179) (w 0xc141800b005e 0x400d80090052 0x1c3318005021e 0x10c05a800c8003)))) (q (w 0x43c00480d30002 0x2801b000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h48 h55 h56 h59 h61 h62 h69 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have good : Claims4 f s2561602 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4119,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1235,(R u98 Z2154 98),Z3493⟩,⟨Z522,Z1424,(R u62 Z2339 62),Z3724⟩,⟨(R u32 Z780 32),Z1763,Z2656,Z3906⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z2989,Z4002⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4146 u56 56),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1285 u73 73) u81 81),Z2211,Z3559⟩,⟨Z590,Z1479,(R u63 Z2394 63),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3926⟩,⟨(R u69 Z1063 69),Z2011,(R u128 Z3110 128),(R Z4030 u56 56)⟩⟩,⟨⟨(R u7 Z319 7),(R u82 Z1329 82),Z2243,Z3615⟩,⟨Z630,(R u62 (R u32 Z1515 32) 62),Z2511,Z3837⟩,⟨Z934,Z1850,Z2782,Z3947⟩,⟨(R u82 Z1115 82),Z2064,Z3319,Z4053⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3665⟩,⟨Z707,(R u34 (R u1 Z1668 1) 34),Z2594,Z3879⟩,⟨(R u18 Z971 18),(R u69 Z1893 69),(R (R Z2933 u59 59) u61 61),(R Z3969 u79 79)⟩,⟨Z1182,(R (R Z2115 u73 73) u97 97),Z3427,(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4125,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1247,(R u98 Z2163 98),Z3503⟩,⟨Z530,Z1436,(R u48 Z2344 48),Z3737⟩,⟨(R u32 Z785 32),Z1768,Z2680,Z3911⟩,⟨Z1025,Z1955,(R Z3016 u126 126),Z4011⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4150,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨Z598,(R (R Z1496 u95 95) u125 125),(R u63 Z2401 63),Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),Z2733,Z3932⟩,⟨(R Z1071 u81 81),(R u48 Z2026 48),(R u62 Z3195 62),Z4036⟩⟩,⟨⟨(R u7 Z362 7),Z1344,Z2257,Z3620⟩,⟨(R Z639 u5 5),(R (R Z1548 u96 96) u126 126),(R (R Z2537 u81 81) u97 97),Z3854⟩,⟨Z938,Z1860,(R Z2805 u126 126),Z3953⟩,⟨Z1126,Z2077,Z3325,Z4058⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1399 32),Z2311,Z3684⟩,⟨Z718,(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3883⟩,⟨(R u18 Z981 18),Z1905,Z2947,(R Z3974 u79 79)⟩,⟨(R u32 Z1196 32),(R u34 Z2122 34),Z3445,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4129 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1256,Z2174,Z3525⟩,⟨Z536,Z1453,(R (R Z2376 u112 112) u126 126),Z3759⟩,⟨(R u48 Z795 48),Z1778,Z2697,Z3915⟩,⟨(R Z1046 u5 5),(R u7 Z1965 7),Z3086,Z4020⟩⟩,⟨⟨⟨Z288,(R Z4158 u56 56),Z288,Z288⟩,(R u18 Z1303 18),(R u48 Z2229 48),Z3582⟩,⟨Z614,Z1500,(R u48 Z2450 48),Z3806⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R Z2749 u119 119),(R Z3936 u56 56)⟩,⟨(R u18 Z1087 18),Z2041,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4042⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1366 u31 31) u59 59),Z2269,Z3637⟩,⟨Z654,(R u32 Z1620 32),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z950,(R Z1877 u5 5),Z2901,(R Z3957 u56 56)⟩,⟨(R u7 Z1135 7),Z2088,Z3335,Z4062⟩⟩,⟨⟨Z501,Z1404,(R (R Z2326 u111 111) u125 125),Z3697⟩,⟨Z722,(R u98 Z1737 98),Z2630,Z3895⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨Z1212,(R u34 Z2132 34),Z3460,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4142,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1265,(R Z2196 u59 59),Z3545⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3764⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R Z1795 u67 67) u97 97),Z2707,Z3920⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4163 u56 56),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1319 82),(R u48 Z2236 48),Z3595⟩,⟨Z619,(R u62 (R u32 Z1504 32) 62),(R (R u48 Z2459 48) u64 64),Z3823⟩,⟨Z917,(R u98 Z1837 98),(R u62 Z2761 62),Z3941⟩,⟨(R u82 Z1103 82),Z2053,(R u128 (R u127 Z3295 127) 128),(R Z4046 u56 56)⟩⟩,⟨⟨Z405,Z1381,(R Z2275 u112 112),Z3644⟩,⟨Z674,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨(R (R Z966 u67 67) u81 81),Z1886,(R u128 Z2905 128),(R Z3963 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2096,Z3382,Z4083⟩⟩,⟨⟨Z513,(R u32 Z1412 32),(R u48 Z2330 48),Z3716⟩,⟨(R u7 Z729 7),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z3900⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),Z2968,Z3985⟩,⟨Z1224,(R u98 Z2145 98),Z3467,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4120 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1236,(R u98 Z2157 98),Z3495⟩,⟨Z524,Z1428,(R u62 (R u48 Z2341 48) 62),Z3725⟩,⟨(R u48 Z781 48),Z1764,(R Z2670 u56 56),Z3907⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),Z2994,Z4005⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4147,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z593,Z1490,(R u63 Z2396 63),Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨Z1064,(R u48 Z2013 48),(R u128 Z3115 128),Z4031⟩⟩,⟨⟨(R u7 Z320 7),(R u82 Z1332 82),Z2247,Z3616⟩,⟨Z631,(R u62 (R u32 Z1516 32) 62),Z2512,Z3840⟩,⟨Z935,Z1852,Z2783,Z3949⟩,⟨(R u82 Z1119 82),Z2065,Z3321,Z4054⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3670⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),Z2597,Z3880⟩,⟨(R u18 Z972 18),(R u69 Z1894 69),(R (R Z2934 u59 59) u61 61),(R Z3970 u79 79)⟩,⟨(R u32 Z1184 32),(R (R Z2116 u73 73) u97 97),Z3432,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4126,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1248,Z2166,Z3505⟩,⟨Z531,(R Z1441 u96 96),(R u62 (R u48 Z2345 48) 62),Z3739⟩,⟨(R u48 Z786 48),Z1769,Z2681,Z3912⟩,⟨Z1027,Z1958,(R Z3017 u126 126),Z4013⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z4154 u56 56),(R u69 Z276 69),(R u69 Z276 69)⟩,(R u18 Z1297 18),Z2223,Z3575⟩,⟨Z599,(R (R Z1497 u95 95) u125 125),(R u63 Z2402 63),Z3799⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2736,Z3933⟩,⟨(R u18 Z1077 18),(R u48 Z2029 48),(R u62 Z3196 62),Z4038⟩⟩,⟨⟨Z398,Z1349,Z2258,Z3632⟩,⟨(R Z643 u5 5),(R (R Z1552 u96 96) u126 126),(R (R Z2538 u81 81) u97 97),Z3858⟩,⟨Z940,Z1866,(R u128 Z2896 128),Z3954⟩,⟨Z1129,Z2080,Z3327,Z4059⟩⟩,⟨⟨(R Z484 u2 2),(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3686⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3884⟩,⟨(R u18 Z982 18),(R u34 Z1906 34),Z2958,(R Z3975 u79 79)⟩,⟨(R u32 Z1199 32),(R u34 Z2125 34),Z3449,Z4106⟩⟩⟩,⟨⟨⟨⟨Z184,Z4130,Z184,Z184⟩,Z1259,(R Z2191 u59 59),Z3536⟩,⟨Z548,Z1464,(R (R Z2378 u112 112) u126 126),Z3760⟩,⟨(R u48 (R u32 Z796 32) 48),Z1780,Z2699,Z3916⟩,⟨(R Z1048 u5 5),(R u7 Z1971 7),Z3087,Z4022⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4159,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u18 Z1305 18),(R u48 Z2230 48),Z3589⟩,⟨Z616,(R u32 Z1501 32),(R u48 Z2453 48),Z3813⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨(R u18 Z1088 18),Z2043,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4043⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1367 u31 31) u59 59),(R Z2270 u112 112),Z3639⟩,⟨(R u69 Z664 69),(R u32 Z1623 32),(R u34 (R u18 Z2557 18) 34),Z3863⟩,⟨Z952,Z1880,(R u128 Z2902 128),Z3958⟩,⟨(R u7 Z1141 7),Z2089,Z3337,Z4063⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 Z1406 32),(R Z2327 u125 125),Z3703⟩,⟨Z723,(R u98 Z1739 98),Z2636,Z3896⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),(R (R Z2964 u123 123) u125 125),(R Z3979 u79 79)⟩,⟨Z1214,(R u34 Z2134 34),Z3462,(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4143,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1268,Z2198,Z3546⟩,⟨Z565,(R Z1472 u61 61),(R u63 (R u48 Z2388 48) 63),Z3765⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R Z1796 u67 67) u97 97),Z2710,Z3922⟩,⟨(R u69 Z1057 69),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3094 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4165,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1322 82),(R u48 Z2240 48),Z3596⟩,⟨Z621,(R u62 Z1509 62),(R (R u48 Z2460 48) u64 64),Z3830⟩,⟨Z922,(R u98 Z1838 98),(R u62 Z2762 62),Z3943⟩,⟨(R u82 Z1107 82),Z2056,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z4047⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1389 u95 95) u123 123),Z2276,Z3651⟩,⟨Z694,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1887 69),(R Z2908 u119 119),(R Z3964 u79 79)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2102,Z3385,Z4088⟩⟩,⟨⟨Z517,(R u32 Z1413 32),(R u48 Z2331 48),Z3718⟩,⟨(R u7 Z735 7),Z1746,(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R u62 Z2972 62),Z3993⟩,⟨Z1227,(R u98 Z2148 98),Z3488,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4121,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1239,(R u98 Z2160 98),Z3496⟩,⟨Z525,Z1429,(R u48 Z2342 48),Z3733⟩,⟨(R u32 Z783 32),Z1765,(R Z2673 u56 56),Z3908⟩,⟨Z1021,(R u98 Z1949 98),Z2995,Z4007⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4148,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3561⟩,⟨Z595,(R Z1494 u95 95),(R u63 Z2398 63),Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R u69 Z1065 69),(R u48 Z2016 48),(R Z3121 u123 123),Z4032⟩⟩,⟨⟨(R u7 (R Z323 u5 5) 7),Z1341,Z2252,Z3618⟩,⟨Z634,Z1532,Z2513,Z3841⟩,⟨Z936,Z1854,(R Z2800 u126 126),Z3950⟩,⟨(R u82 Z1120 82),Z2067,Z3323,Z4055⟩⟩,⟨⟨(R u1 Z423 1),Z1394,(R Z2302 u61 61),Z3680⟩,⟨Z715,(R u34 Z1719 34),Z2598,Z3881⟩,⟨(R u18 Z973 18),(R u69 Z1898 69),(R (R Z2935 u59 59) u61 61),(R Z3971 u79 79)⟩,⟨(R u32 Z1187 32),Z2117,Z3437,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1251,Z2170,Z3517⟩,⟨Z532,(R Z1446 u96 96),Z2362,Z3756⟩,⟨(R u48 (R u32 Z787 32) 48),Z1770,Z2682,Z3913⟩,⟨Z1032,Z1959,Z3071,Z4017⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4155,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u18 Z1299 18),(R u48 Z2224 48),Z3578⟩,⟨Z600,(R Z1498 u125 125),(R u48 Z2446 48),Z3800⟩,⟨(R u82 Z907 82),Z1824,(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨(R u18 Z1081 18),(R Z2034 u56 56),(R u62 Z3197 62),Z4039⟩⟩,⟨⟨Z399,(R (R Z1363 u31 31) u59 59),Z2259,Z3633⟩,⟨(R u69 Z652 69),(R u32 Z1617 32),(R (R Z2539 u81 81) u97 97),Z3859⟩,⟨Z941,(R Z1874 u5 5),(R u128 Z2899 128),Z3955⟩,⟨Z1130,Z2083,Z3328,Z4060⟩⟩,⟨⟨Z497,(R u32 Z1401 32),(R Z2324 u111 111),Z3689⟩,⟨Z720,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3885⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨(R Z1205 u56 56),(R u34 Z2128 34),Z3452,Z4107⟩⟩⟩,⟨⟨⟨⟨Z185,Z4131,Z185,Z185⟩,Z1260,(R Z2193 u59 59),Z3540⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z2379 u112 112) u126 126),Z3762⟩,⟨(R u48 (R u32 Z797 32) 48),Z1789,Z2700,Z3918⟩,⟨Z1051,(R Z1979 u55 55),Z3091,Z4023⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4160,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u18 Z1306 18),Z2233,Z3591⟩,⟨Z617,(R u32 Z1502 32),(R (R u48 Z2456 48) u64 64),Z3816⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3938⟩,⟨(R u18 Z1089 18),Z2044,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4044⟩⟩,⟨⟨(R Z403 u71 71),Z1370,(R Z2272 u112 112),Z3641⟩,⟨(R (R Z667 u73 73) u79 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z961,Z1881,(R u128 Z2903 128),Z3959⟩,⟨(R (R Z1151 u31 31) u55 55),Z2091,Z3339,Z4079⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u32 Z1407 32),(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨Z725,(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2965,Z3981⟩,⟨Z1215,(R u34 Z2135 34),Z3463,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4144,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1274,Z2200,Z3547⟩,⟨Z571,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3769⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1799,Z2719,Z3923⟩,⟨Z1058,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z4028⟩⟩,⟨⟨(R u7 Z317 7),(R u82 Z1323 82),(R u48 Z2241 48),Z3613⟩,⟨Z622,(R u62 Z1510 62),Z2488,Z3833⟩,⟨Z924,(R u98 Z1839 98),(R u62 Z2773 62),Z3944⟩,⟨(R u82 Z1109 82),(R Z2058 u112 112),Z3317,Z4048⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1390 u95 95) u123 123),Z2283,Z3654⟩,⟨Z695,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R (R Z969 u67 67) u81 81),(R u69 Z1888 69),Z2912,(R Z3965 u79 79)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z3412,Z4091⟩⟩,⟨⟨Z518,Z1418,(R u62 (R u48 Z2332 48) 62),Z3719⟩,⟨(R Z747 u31 31),Z1751,Z2647,Z3902⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R u62 Z2977 62),Z3995⟩,⟨(R Z1230 u96 96),(R u98 Z2151 98),Z3489,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4122,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1242,(R u98 Z2161 98),Z3498⟩,⟨Z529,Z1430,(R u62 (R u48 Z2343 48) 62),Z3735⟩,⟨(R u48 Z784 48),Z1766,Z2679,Z3910⟩,⟨Z1023,(R u98 Z1950 98),Z3001,(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u71 71),Z4149,(R (R u69 Z244 69) u71 71),(R (R u69 Z244 69) u71 71)⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨Z597,(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3793⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),Z2732,Z3930⟩,⟨(R u69 Z1069 69),(R u48 Z2020 48),(R u62 Z3194 62),Z4034⟩⟩,⟨⟨Z353,Z1343,Z2253,Z3619⟩,⟨Z637,Z1534,Z2525,Z3848⟩,⟨Z937,Z1855,(R Z2801 u126 126),Z3951⟩,⟨(R u82 Z1121 82),Z2076,Z3324,Z4057⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1395 32),Z2307,Z3682⟩,⟨Z717,(R u34 Z1720 34),(R (R Z2615 u55 55) u59 59),Z3882⟩,⟨(R u18 Z974 18),(R Z1899 u97 97),(R (R Z2938 u59 59) u61 61),(R Z3973 u79 79)⟩,⟨(R u32 Z1190 32),(R u34 Z2119 34),Z3439,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1254,Z2172,Z3521⟩,⟨Z533,Z1447,Z2364,Z3758⟩,⟨(R u48 (R u32 Z793 32) 48),Z1777,Z2696,(R Z3914 u56 56)⟩,⟨Z1038,(R u7 Z1962 7),Z3085,Z4018⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4156,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u18 Z1302 18),(R u48 Z2228 48),Z3579⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),(R u48 Z2448 48),Z3803⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨(R u18 Z1083 18),Z2040,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4040⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1364 u31 31) u59 59),Z2265,Z3635⟩,⟨(R u69 Z653 69),(R u32 Z1618 32),Z2541,Z3860⟩,⟨Z948,(R Z1875 u5 5),(R u128 Z2900 128),Z3956⟩,⟨(R u7 Z1132 7),Z2086,Z3333,(R Z4061 u56 56)⟩⟩,⟨⟨Z498,Z1403,(R (R Z2325 u111 111) u125 125),Z3692⟩,⟨Z721,(R u98 Z1736 98),Z2623,Z3886⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),(R (R Z3977 u56 56) u79 79)⟩,⟨Z1211,(R u34 Z2131 34),Z3456,Z4108⟩⟩⟩,⟨⟨⟨⟨Z187,Z4141,Z187,Z187⟩,Z1262,(R Z2195 u59 59),Z3543⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z1470 u31 31) u61 61),(R (R Z2381 u112 112) u126 126),Z3763⟩,⟨Z814,(R (R Z1794 u67 67) u97 97),Z2706,(R Z3919 u79 79)⟩,⟨(R u69 Z1052 69),Z1985,(R (R Z3092 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4162 u56 56),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1316 82),(R u48 Z2235 48),Z3594⟩,⟨Z618,(R u32 Z1503 32),(R (R u48 Z2458 48) u64 64),Z3817⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1836 98),Z2753,(R Z3940 u79 79)⟩,⟨(R u18 Z1094 18),Z2047,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4045⟩⟩,⟨⟨(R Z404 u71 71),Z1375,(R Z2274 u112 112),Z3642⟩,⟨Z671,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1882 69),Z2904,(R Z3961 u79 79)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2093,Z3341,Z4081⟩⟩,⟨⟨Z512,(R u32 Z1411 32),Z2329,Z3706⟩,⟨(R u7 Z726 7),(R u98 Z1742 98),(R (R Z2642 u119 119) u123 123),Z3898⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R u62 Z2966 62),Z3983⟩,⟨Z1218,(R u34 Z2137 34),Z3465,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4145 u56 56),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1282 u73 73) u81 81),Z2205,Z3553⟩,⟨Z588,Z1478,(R u63 (R u48 Z2392 48) 63),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨(R u69 Z1059 69),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u128 Z3109 128),Z4029⟩⟩,⟨⟨(R u7 Z318 7),(R u82 Z1325 82),(R u48 Z2242 48),Z3614⟩,⟨Z628,(R u62 (R u32 Z1513 32) 62),Z2499,Z3835⟩,⟨Z926,(R u98 Z1841 98),(R Z2776 u56 56),Z3945⟩,⟨(R u82 Z1113 82),(R Z2063 u112 112),Z3318,Z4051⟩⟩,⟨⟨(R u1 Z414 1),(R Z1391 u123 123),(R Z2297 u61 61),Z3661⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3878⟩,⟨Z970,Z1892,Z2922,(R Z3967 u79 79)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2114 u73 73) u97 97),Z3424,Z4093⟩⟩,⟨⟨Z519,Z1423,(R u48 Z2333 48),Z3722⟩,⟨Z777,Z1754,Z2655,Z3904⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R u62 Z2978 62),Z3997⟩,⟨(R Z1234 u96 96),(R u98 Z2152 98),Z3491,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
