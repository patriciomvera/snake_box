import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2561602 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 97318524526737) (lf 1810525) (lf 141838208024582)) (node (lf 10403094675) (lf 12416524441) (lf 202317388120144) (lf 10403094675)) (node (lf 120409073868947) (lf 14564270279) (lf 3522863) (lf 120409073868947)) (node (lf 11879653513) (lf 50033618214931) (lf 3416479) (lf 11879653513))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 194620672491619) (lf 92919001391241)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 134156727763122) (lf 954862087250813074)) (node (lf 270363) (lf 129207314784459) (lf 3178821) (lf 270363)) (node (lf 96218878664843) (lf 1089990970954113170) (lf 126453501706256) (lf 96218878664843))) (node (node (lf 112710479093899) (lf 12685090997) (lf 127558852821158) (lf 112710479093899)) (node (lf 118209782145171) (lf 4094107681) (lf 7852499005) (lf 118209782145171)) (node (lf 1417385) (lf 14027432139) (lf 3539291) (lf 1417385)) (node (lf 7315234859) (lf 12617996333166656897046) (lf 117659958689846) (lf 7315234859))) (node (node (lf 1187857) (lf 101167352135846) (lf 129207851638955) (lf 1187857)) (node (lf 7969822186296669536392) (lf 118211393167559) (lf 3547567) (lf 7969822186296669536392)) (node (lf 100617059360903) (lf 114363102478534) (lf 3375473) (lf 100617059360903)) (node (lf 1360113478899417126) (lf 119311441666201) (lf 1753174) (lf 1360113478899417126)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 12839352759550854397980) (lf 9799024774)) (node (lf 12013723795) (lf 1414163272303001642) (lf 1990771) (lf 12013723795)) (node (lf 981886983818403986) (lf 15638077641) (lf 3424567) (lf 981886983818403986)) (node (lf 8560118009301034123400) (lf 133605092925651) (lf 3408255) (lf 8560118009301034123400))) (node (node (lf 221195) (lf 133603213598867) (lf 15705358563) (lf 221195)) (node (lf 5838675991) (lf 4094124077) (lf 7852679221) (lf 5838675991)) (node (lf 2214830105) (lf 120410416439435) (lf 3293511) (lf 2214830105)) (node (lf 129204227498123) (lf 14564368595) (lf 117657945423896) (lf 129204227498123))) (node (node (lf 139275) (lf 9002857885867424759956) (lf 7047274569) (lf 139275)) (node (lf 963870386017198226) (lf 175925887369248) (lf 208914457788476) (lf 963870386017198226)) (node (lf 1368103) (lf 14832771277) (lf 3309923) (lf 1368103)) (node (lf 12684992683) (lf 119311441748119) (lf 128655075131446) (lf 12684992683))) (node (node (lf 792721505079361672) (lf 1515577) (lf 129758144315562) (lf 792721505079361672)) (node (lf 3959660571) (lf 127008023109831) (lf 3408159) (lf 3959660571)) (node (lf 819750800968704134) (lf 1712209) (lf 3359091) (lf 819750800968704134)) (node (lf 11812593834) (lf 1794139) (lf 1884262) (lf 11812593834)))) (node (node (node (lf 581639) (lf 32439284424723) (lf 121510263619740) (lf 581639)) (node (lf 14161436819) (lf 103916399648939) (lf 1666395641519816754) (lf 14161436819)) (node (lf 121508719763613) (lf 8560262142083443769480) (lf 3473723) (lf 121508719763613)) (node (lf 58827831877675) (lf 133604958691475) (lf 3539327) (lf 58827831877675))) (node (node (lf 11476770955) (lf 3825639475) (lf 1612345848116297798) (lf 11476770955)) (node (lf 3691175943) (lf 499765) (lf 134706416484532) (lf 3691175943)) (node (lf 270361) (lf 981897982156300426) (lf 3342675) (lf 270361)) (node (lf 129205167022219) (lf 14832836821) (lf 128653061865496) (lf 129205167022219))) (node (node (lf 385035) (lf 31339772698647) (lf 15638257833) (lf 385035)) (node (lf 84122774184073) (lf 1745097) (lf 3227907) (lf 84122774184073)) (node (lf 56628003266567) (lf 15906480269) (lf 3457383) (lf 56628003266567)) (node (lf 12684992653) (lf 118761685926038) (lf 128655343566906) (lf 12684992653))) (node (node (lf 936845490254913672) (lf 3825639449) (lf 893005) (lf 936845490254913672)) (node (lf 3959644171) (lf 963883583378350214) (lf 3227941) (lf 3959644171)) (node (lf 3825541159) (lf 114912858316945) (lf 3309941) (lf 3825541159)) (node (lf 3288719405) (lf 12765570287405265141786) (lf 3288719405) (lf 3288719405)))) (node (node (node (lf 13355901063) (lf 102816619602099) (lf 778327) (lf 13355901063)) (node (lf 99516339626131) (lf 846779546229620890) (lf 134706483585203) (lf 99516339626131)) (node (lf 8117414157133615939732) (lf 58829979607051) (lf 3408193) (lf 8117414157133615939732)) (node (lf 10994520702001000833034) (lf 133605361344659) (lf 102264245534736) (lf 10994520702001000833034))) (node (node (lf 13624500363) (lf 12416622771) (lf 128108608643271) (lf 13624500363)) (node (lf 118207768879251) (lf 103916399599773) (lf 1908921) (lf 118207768879251)) (node (lf 10805805200) (lf 5436448843) (lf 3342681) (lf 10805805200)) (node (lf 1053944578930204810) (lf 16443416725) (lf 100067235512366) (lf 1053944578930204810))) (node (node (lf 647175) (lf 1396146124410372118) (lf 1630362445917470794) (lf 647175)) (node (lf 101715094462601) (lf 47834058006599) (lf 3350935) (lf 101715094462601)) (node (lf 127005338443943) (lf 5302214727) (lf 3391851) (lf 127005338443943)) (node (lf 26941189349415) (lf 1549287205720621080) (lf 126457662455886) (lf 26941189349415))) (node (node (lf 5570224147) (lf 101717107875993) (lf 15906717868) (lf 5570224147)) (node (lf 120407060603027) (lf 5973286983) (lf 3162411) (lf 120407060603027)) (node (lf 12416524455) (lf 1728595) (lf 3187075) (lf 12416524455)) (node (lf 401455) (lf 990912328639266970) (lf 401455) (lf 401455))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 6241869909) (lf 1138823)) (node (lf 12013707411) (lf 1531963) (lf 202317388120112) (lf 12013707411)) (node (lf 120409073868939) (lf 15638012103) (lf 3162419) (lf 120409073868939)) (node (lf 15637815465) (lf 63227757748243) (lf 3539325) (lf 15637815465))) (node (node (lf 110511187435657) (lf 102816619585683) (lf 194621209362531) (lf 110511187435657)) (node (lf 954862087519248530) (lf 102816283967642) (lf 133605831098546) (lf 954862087519248530)) (node (lf 221207) (lf 120410282221707) (lf 3195205) (lf 221207)) (node (lf 129204361732267) (lf 1744981) (lf 128652524994576) (lf 129204361732267))) (node (node (lf 95118293082253) (lf 12416622741) (lf 127558852591782) (lf 95118293082253)) (node (lf 118209782145159) (lf 3825606689) (lf 208914994790492) (lf 118209782145159)) (node (lf 1482921) (lf 14832738507) (lf 3244381) (lf 1482921)) (node (lf 4094042157) (lf 12617996333166656798742) (lf 119858981978166) (lf 4094042157))) (node (node (lf 114910844559501) (lf 101167352135830) (lf 129758144512202) (lf 114910844559501)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 3383707) (lf 7969822190145161576584)) (node (lf 127005875364007) (lf 13960339658) (lf 3457393) (lf 127005875364007)) (node (lf 96768768688294) (lf 14564384921) (lf 1785946) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 32439284441139) (lf 121510733455517) (lf 1105927)) (node (lf 14161207443) (lf 1414163272303001626) (lf 64329148555315) (lf 14161207443)) (node (lf 981886983818403978) (lf 14027399305) (lf 3522871) (lf 981886983818403978)) (node (lf 1400875) (lf 118211795902611) (lf 3441023) (lf 1400875))) (node (node (lf 352267) (lf 837769598330101906) (lf 16242229475) (lf 352267)) (node (lf 3691175955) (lf 499771) (lf 1675403390463148084) (lf 3691175955)) (node (lf 2214830097) (lf 129206509461643) (lf 3408207) (lf 2214830097)) (node (lf 102816082649227) (lf 14832804051) (lf 119856968712216) (lf 102816082649227))) (node (node (lf 139271) (lf 1499191) (lf 7047274537) (lf 139271)) (node (lf 963870386017198214) (lf 175925618933792) (lf 3129438) (lf 963870386017198214)) (node (lf 56628003282983) (lf 15906513101) (lf 3342691) (lf 56628003282983)) (node (lf 15906218155) (lf 119311441649815) (lf 119859250413626) (lf 15906218155))) (node (node (lf 936836693155217544) (lf 3825655861) (lf 129207784521898) (lf 936836693155217544)) (node (lf 6107144219) (lf 118211393151111) (lf 3490079) (lf 6107144219)) (node (lf 1035923583082487942) (lf 5436465229) (lf 3391859) (lf 1035923583082487942)) (node (lf 11812593830) (lf 12765570287955625001034) (lf 1917034) (lf 11812593830)))) (node (node (node (lf 11208302727) (lf 63225878470707) (lf 6376087639) (lf 11208302727)) (node (lf 7748434236364146507923) (lf 103916399648923) (lf 1666395641519685682) (lf 7748434236364146507923)) (node (lf 121508719730837) (lf 1663051) (lf 3522875) (lf 121508719730837)) (node (lf 32438747488267) (lf 133605361377491) (lf 83572547584016) (lf 32438747488267))) (node (node (lf 13624254603) (lf 7852171315) (lf 1612345848116297766) (lf 13624254603)) (node (lf 5838921751) (lf 499757) (lf 2007257) (lf 5838921751)) (node (lf 270353) (lf 1053955576194228362) (lf 3424599) (lf 270353)) (node (lf 837765199746654346) (lf 16443449557) (lf 102265050841116) (lf 837765199746654346))) (node (node (lf 647179) (lf 1396146674501828646) (lf 15638012073) (lf 647179)) (node (lf 119307280507029) (lf 1745101) (lf 3285391) (lf 119307280507029)) (node (lf 56628540137479) (lf 8707854109071898132620) (lf 3309929) (lf 56628540137479)) (node (lf 15906349229) (lf 118761685827734) (lf 117661569302606) (lf 15906349229))) (node (node (lf 7674638256168252833928) (lf 3825541145) (lf 892973) (lf 7674638256168252833928)) (node (lf 6107127819) (lf 1035941177416278150) (lf 3260709) (lf 6107127819)) (node (lf 3825606697) (lf 114912858284177) (lf 3342709) (lf 3825606697)) (node (lf 3288719405) (lf 121510733439179) (lf 3288719405) (lf 3288719405)))) (node (node (node (lf 13356032135) (lf 100617462112403) (lf 778319) (lf 13356032135)) (node (lf 99516339658901) (lf 103366643826858) (lf 133605898215603) (lf 99516339658901)) (node (lf 8117414157133615939724) (lf 120410416455883) (lf 3473729) (lf 8117414157133615939724)) (node (lf 10994736874783114616842) (lf 981902380739747986) (lf 113259361976336) (lf 10994736874783114616842))) (node (node (lf 909820593553113227) (lf 12685058227) (lf 128108608413863) (lf 909820593553113227)) (node (lf 100615582834823) (lf 103916332548268) (lf 134155989614776) (lf 100615582834823)) (node (lf 10805772432) (lf 6241787981) (lf 3359067) (lf 10805772432)) (node (lf 1417261) (lf 9003002018649834406036) (lf 1425454) (lf 1417261))) (node (node (lf 5301985287) (lf 101717107957911) (lf 1630362445917470762) (lf 5301985287)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 3449251) (lf 6789122479188201341064)) (node (lf 100616656707719) (lf 12322848423588720623686) (lf 3441003) (lf 100616656707719)) (node (lf 3288719403) (lf 14564384981) (lf 128656685744206) (lf 3288719403))) (node (node (lf 3422773267) (lf 12416639145) (lf 15906472108) (lf 3422773267)) (node (lf 102814874558603) (lf 5973352521) (lf 3244331) (lf 102814874558603)) (node (lf 11342766217) (lf 50033618231379) (lf 3219847) (lf 11342766217)) (node (lf 401453) (lf 120960977617050) (lf 401453) (lf 401453))))) (node (node (node (node (lf 1204359) (lf 97318457409704) (lf 6241869901) (lf 1204359)) (node (lf 14161191059) (lf 32439015923739) (lf 202317387923504) (lf 14161191059)) (node (lf 837755303000948874) (lf 13490512009) (lf 3277107) (lf 837755303000948874)) (node (lf 15637881001) (lf 12470512453668838203410) (lf 3359103) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 194621209395299) (lf 900812294115631238)) (node (lf 1237015) (lf 1548349) (lf 2007157) (lf 1237015)) (node (lf 1288081172622163990) (lf 129206375243915) (lf 3227973) (lf 1288081172622163990)) (node (lf 102815948431499) (lf 5973385299) (lf 85772107743256) (lf 102815948431499))) (node (node (lf 112710479126669) (lf 12685058197) (lf 127008761233574) (lf 112710479126669)) (node (lf 819738705199775878) (lf 175925887434800) (lf 208914994790460) (lf 819738705199775878)) (node (lf 1482925) (lf 15906480331) (lf 3318163) (lf 1482925)) (node (lf 7315365933) (lf 12617996332616565440534) (lf 1490998) (lf 7315365933))) (node (node (lf 114910844559497) (lf 101167352037526) (lf 129758144512170) (lf 114910844559497)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 3244303) (lf 7969822190145161560200)) (node (lf 127005338427527) (lf 13960339654) (lf 3482023) (lf 127005338427527)) (node (lf 96768768688294) (lf 14564368537) (lf 126458467762266) (lf 96768768688294)))) (node (node (node (lf 188423) (lf 63225610018867) (lf 121510733389981) (lf 188423)) (node (lf 12013756563) (lf 1414163272302936090) (lf 63228563054643) (lf 12013756563)) (node (lf 981886983751221386) (lf 15638143177) (lf 3359035) (lf 981886983751221386)) (node (lf 32438747504683) (lf 133605361361107) (lf 3473791) (lf 32438747504683))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 16242262243) (lf 2885902347)) (node (lf 5838659603) (lf 4094124085) (lf 16443662549) (lf 5838659603)) (node (lf 270365) (lf 129207314768011) (lf 3490127) (lf 270365)) (node (lf 129205167055019) (lf 16443416787) (lf 1245208) (lf 129205167055019))) (node (node (lf 385041) (lf 31339772796967) (lf 1621353597059530792) (lf 385041)) (node (lf 963870385950048390) (lf 178126521466952) (lf 3162371) (lf 963870385950048390)) (node (lf 30239724199943) (lf 14027432077) (lf 3359079) (lf 30239724199943)) (node (lf 12685025453) (lf 118211661586583) (lf 1523770) (lf 12685025453))) (node (node (lf 936845489248239752) (lf 3825655849) (lf 1941613) (lf 936845489248239752)) (node (lf 3959644179) (lf 127007486173319) (lf 3522847) (lf 3959644179)) (node (lf 1035927981128999046) (lf 5436465225) (lf 3424627) (lf 1035927981128999046)) (node (lf 11745444006) (lf 12765570287955625000986) (lf 1982578) (lf 11745444006)))) (node (node (node (lf 13355786375) (lf 11289920813158069854226) (lf 6376087631) (lf 13355786375)) (node (lf 86321931657363) (lf 103916399583387) (lf 1666395090623021106) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 58829174317131) (lf 3350935) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 120410953375891) (lf 95667175669776) (lf 58827831894059))) (node (node (lf 11476885643) (lf 4094107701) (lf 1612345848116068390) (lf 11476885643)) (node (lf 47832446984199) (lf 499741) (lf 2007225) (lf 47832446984199)) (node (lf 88521223381137) (lf 1053962173263995018) (lf 3490135) (lf 88521223381137)) (node (lf 1053944579064430763) (lf 16443482325) (lf 119857237147676) (lf 1053944579064430763))) (node (node (lf 5301985291) (lf 1396146674501828630) (lf 128108541313192) (lf 5301985291)) (node (lf 101715631349911) (lf 14228750536) (lf 3293443) (lf 101715631349911)) (node (lf 100617059377319) (lf 1695823) (lf 3342697) (lf 100617059377319)) (node (lf 15906218125) (lf 118211594469526) (lf 119860592590926) (lf 15906218125))) (node (node (lf 1204243) (lf 101717107974297) (lf 130307900154029) (lf 1204243)) (node (lf 6107389979) (lf 1035945575462789254) (lf 3309861) (lf 6107389979)) (node (lf 7046897705) (lf 114912791199944) (lf 3252619) (lf 7046897705)) (node (lf 3288719401) (lf 120410684874907) (lf 3288719401) (lf 3288719401)))) (node (node (node (lf 891803995751907463) (lf 133602945179827) (lf 1859683) (lf 891803995751907463)) (node (lf 117108525703317) (lf 103366643826842) (lf 134156727894226) (lf 117108525703317)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 3522881) (lf 8117414155484147122316)) (node (lf 10994736881380184383498) (lf 1089988771796639890) (lf 119856431841296) (lf 10994736881380184383498))) (node (node (lf 86321394720907) (lf 12148170901) (lf 127008828350631) (lf 86321394720907)) (node (lf 118207768879239) (lf 103915929829532) (lf 7852630109) (lf 118207768879239)) (node (lf 368681) (lf 7315529805) (lf 3391835) (lf 368681)) (node (lf 3288703019) (lf 1761367) (lf 102266795671606) (lf 3288703019))) (node (node (lf 647215) (lf 101717107859607) (lf 1630362445917274154) (lf 647215)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 3482023) (lf 7969714099905612644488)) (node (lf 127005875314855) (lf 114912858300615) (lf 3457387) (lf 127005875314855)) (node (lf 3288719399) (lf 119311441764505) (lf 133054732320846) (lf 3288719399))) (node (node (lf 5570256915) (lf 12416639129) (lf 7315726385) (lf 5570256915)) (node (lf 120407060603019) (lf 7047094345) (lf 3309867) (lf 120407060603019)) (node (lf 15637749927) (lf 63227757764691) (lf 3375485) (lf 15637749927)) (node (lf 401449) (lf 120960977551514) (lf 401449) (lf 401449))))) (node (node (node (node (lf 1204363) (lf 97318323159184) (lf 6241869853) (lf 1204363)) (node (lf 10403111059) (lf 11584825526706189451290) (lf 202317119488048) (lf 10403111059)) (node (lf 981870491076804746) (lf 14564335817) (lf 3309875) (lf 981870491076804746)) (node (lf 15637749897) (lf 120410953392339) (lf 3383707) (lf 15637749897))) (node (node (lf 1138699) (lf 133602945163411) (lf 133606435250403) (lf 1138699)) (node (lf 3691192343) (lf 4094124085) (lf 7852679253) (lf 3691192343)) (node (lf 1318945) (lf 129207314800843) (lf 3293509) (lf 1318945)) (node (lf 129205167038635) (lf 7852499029) (lf 100065759117336) (lf 129205167038635))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 1908841) (lf 918828891648401546)) (node (lf 963853893275631750) (lf 175925887434784) (lf 208914994659388) (lf 963853893275631750)) (node (lf 12081004712) (lf 13758980237) (lf 3514795) (lf 12081004712)) (node (lf 11879686315) (lf 119311441748167) (lf 126456051843126) (lf 11879686315))) (node (node (lf 114910844690577) (lf 100617260679318) (lf 1062978719843958954) (lf 114910844690577)) (node (lf 1269787) (lf 118210990497927) (lf 3359007) (lf 1269787)) (node (lf 127005875298439) (lf 13893189830) (lf 3539313) (lf 127005875298439)) (node (lf 96768768688294) (lf 14564270233) (lf 128657491050586) (lf 96768768688294)))) (node (node (node (lf 319495) (lf 63225878454323) (lf 121510666338508) (lf 319495)) (node (lf 14161240211) (lf 1414162721943142426) (lf 1666395641519816786) (lf 14161240211)) (node (lf 1286173) (lf 14564270217) (lf 3391803) (lf 1286173)) (node (lf 58827026571307) (lf 120410819158163) (lf 3506559) (lf 58827026571307))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 1892455) (lf 10403029131)) (node (lf 47832446984211) (lf 4094124061) (lf 16443662517) (lf 47832446984211)) (node (lf 2214797329) (lf 1053962173398221003) (lf 3244369) (lf 2214797329)) (node (lf 129204361715851) (lf 14295916693) (lf 126454038577176) (lf 129204361715851))) (node (node (lf 647185) (lf 31339772796951) (lf 15638257865) (lf 647185)) (node (lf 1253401) (lf 1679561) (lf 3187075) (lf 1253401)) (node (lf 56628540203047) (lf 15906611405) (lf 3424615) (lf 56628540203047)) (node (lf 15906250925) (lf 118761685926086) (lf 126456320278586) (lf 15906250925))) (node (node (lf 936845490254913676) (lf 3825655833) (lf 893035) (lf 936845490254913676)) (node (lf 6107127827) (lf 127008023044231) (lf 3178789) (lf 6107127827)) (node (lf 1035927981531652230) (lf 12396576851988690042896) (lf 3473779) (lf 1035927981531652230)) (node (lf 1450033) (lf 12765570287955624935450) (lf 128658296356966) (lf 1450033)))) (node (node (node (lf 11208417415) (lf 11289920815357093109778) (lf 778331) (lf 11208417415)) (node (lf 117108257235091) (lf 102816351084699) (lf 134706483716275) (lf 117108257235091)) (node (lf 8117288054694580748428) (lf 58829979639883) (lf 3375425) (lf 8117288054694580748428)) (node (lf 58827026554891) (lf 133605092909203) (lf 100065222246416) (lf 58827026554891))) (node (node (lf 13624369291) (lf 7852204085) (lf 1612345298024710182) (lf 13624369291)) (node (lf 100615582834835) (lf 103916399665309) (lf 1908953) (lf 100615582834835)) (node (lf 10805805208) (lf 1679437) (lf 3211609) (lf 10805805208)) (node (lf 1053937981860438154) (lf 14832803989) (lf 1277980) (lf 1053937981860438154))) (node (node (lf 385031) (lf 1396146674501730326) (lf 1925227) (lf 385031)) (node (lf 119307817394327) (lf 1630279) (lf 3326211) (lf 119307817394327)) (node (lf 96218610196615) (lf 5436465223) (lf 3359083) (lf 96218610196615)) (node (lf 1433647) (lf 1777753) (lf 1687630) (lf 1433647))) (node (node (lf 3422740499) (lf 12416639157) (lf 15906717900) (lf 3422740499)) (node (lf 102814874558611) (lf 1646665) (lf 3326245) (lf 102814874558611)) (node (lf 11879653543) (lf 114912656949392) (lf 3449251) (lf 11879653543)) (node (lf 3288719401) (lf 120960977617098) (lf 3288719401) (lf 3288719401)))) (node (node (node (lf 84122371432583) (lf 102816485367955) (lf 63229100089443) (lf 84122371432583)) (node (lf 117110136316053) (lf 103366643761306) (lf 134156727894194) (lf 117110136316053)) (node (lf 8117414157133615890572) (lf 113813212455051) (lf 3547567) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 1089990970819895442) (lf 1179664) (lf 102816082665643))) (node (node (lf 112709673787531) (lf 16443154611) (lf 127558852821190) (lf 112709673787531)) (node (lf 118209782161559) (lf 4094107697) (lf 7852630077) (lf 118209782161559)) (node (lf 160532187676712) (lf 7315628109) (lf 3490139) (lf 160532187676712)) (node (lf 4094009387) (lf 12617996333166656897094) (lf 113261912113206) (lf 4094009387))) (node (node (lf 9961593105863934033926) (lf 100617327796375) (lf 1630361895557480490) (lf 9961593105863934033926)) (node (lf 7969822190145161576596) (lf 12027736546106405347334) (lf 3514795) (lf 7969822190145161576596)) (node (lf 127004935774343) (lf 114363102478534) (lf 3539307) (lf 127004935774343)) (node (lf 3154468903) (lf 14564384969) (lf 119861129461846) (lf 3154468903))) (node (node (lf 10134659219) (lf 12416622745) (lf 7047094321) (lf 10134659219)) (node (lf 120409073885339) (lf 14027399367) (lf 3457327) (lf 120409073885339)) (node (lf 12416589993) (lf 63228026216531) (lf 3391869) (lf 12416589993)) (node (lf 401425) (lf 120410617757850) (lf 401425) (lf 401425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16522f8c393079d 0xb522cac1ff03f2 0xbfc1b145f3860e 0x1342d045f586ce) (w 0x17e62c3854c8bef 0x145c273c58709cd 0x145a2fec1250bf7 0x3d409245ff8b0e)) (q (w 0x180e1b883628c03 0x173228ec4e10a39 0x109c21f460581ea 0x18261f082d48c0f) (w 0x182e2f280f50b9d 0x183627185850995 0x13d2286c5870a19 0xb3409f85270a8a))) (q (q (w 0x154626e85508c1f 0xc9c1fb4611886e 0x18561e683668c27 0xfda30bc2eb06cd) (w 0xd042f946198726 0xd9230ec3650c37 0x161c2b0461f8682 0xb52311c5850c43)) (q (w 0x98a312c37106e6 0x13b2313c0b7044e 0x6b40f644ed89c2 0x782315c1610c53) (w 0x894131462d829e 0x18c6112829a8c5f 0x132a319c1f90595 0x13ac26f86358b1e)))) (q (q (q (w 0x18e605282628c6f 0x18ee21b814904cd 0xf4a31ec62506bd 0x18741b3463f817a) (w 0x190619483668c3b 0x167a321c4170bc5 0x8a400446458266 0x13bc2bc85028c8f)) (q (w 0xb1210ac13f042a 0xc1c1e945038556 0x18842a6464985fe 0x8e4115454d8902) (w 0x192e28685168c43 0x150c292c5750a49 0x14b2204c409059a 0x136c284452d8a8e))) (q (q (w 0x15fc2c0851889b7 0x150e2c0850e8a13 0x162c265464d89d2 0x18261ee86088b17) (w 0x95a27fc4dd09fd 0x1c084464f84d2 0x15ec29141098216 0x14ca085c2cd0a6e)) (q (w 0x21c06645238aee 0x140627085008a67 0x99a29bc1a103d1 0x16042bf457b82c6) (w 0x137e26f84ea8ca3 0x13cc10b84d30a09 0x4fc26c84f689a7 0xa7401a829a89b3))))) (q (q (q (q (w 0x13ce0d6846889d7 0x7aa27bc42708c9 0x160429e450582c6 0x195621384a28ca7) (w 0x9141db81130145 0x195e19483f68227 0x161232cc16303d9 0x161626582c90bfe)) (q (w 0x10642f045ff856a 0x197620f85ea8cb7 0x8f4051465f8bda 0x16dc07585e28cc3) (w 0x68c23a84668cc7 0xe2c1e84665863a 0x163a1eec3dd0ccf 0x88c131458f8a8e))) (q (q (w 0xd041bb4669816e 0x19ae1b28367060e 0x10b226ec4dd0ac5 0x178a2b1c03708d2) (w 0xdda336c5b7080e 0x155a337c2d105a6 0xbb41b245578b0e 0xabc0ca828c8ce3)) (q (w 0x19d61bc83fe8ce7 0x15b233bc1ef03d5 0xc4034456d8aee 0x15a62c385688cf3) (w 0xb1a2c3c2eb06c9 0x53c2f2467b8a12 0x614188467d8b86 0x8e4120829c830b)))) (q (q (q (w 0x19fe0cf81e88623 0x192e163864b0515 0x13bc340c5790999 0x65c341c13f0002) (w 0x16042b54197831e 0xc3e18780248ad7 0x133626784cd0001 0xd92267c2ff05e9)) (q (w 0x133c1b146858032 0x71c0dc44cf86ce 0x1a1e18d83668373 0x144a344c213051d) (w 0x53c21b44e189c2 0x1a2e286857c8a27 0x11aa346c32b06cd 0xd9a347c035006e))) (q (q (w 0x106c2eb4691864e 0x1a5632183270d27 0xffa34bc18b03d9 0x167a34cc101072a) (w 0x15942ae469b809a 0x117c288c5110abb 0x17b42e681950d12 0x1a760e681e88acb)) (q (w 0x5dc0f4469f8392 0x15662c085588d43 0x1446146851108b5 0xa22351c3ad0739) (w 0xc9c1ff46a589c2 0x1aa623784c88d4f 0x1212355c39307fd 0x15dc2a746ad88de)))))) (q (q (q (q (q (w 0x15de17483668a9f 0xf44357c3b105a9 0x7a2358c3490c92 0x51410346b3806a) (w 0x1ade17583d48d6b 0x7b235cc03706c5 0x157422e46bb835e 0x1afe0bc816a8d7b)) (q (w 0x138e271857d0991 0xb3400086810a41 0x82c10886828a43 0x14460ca85108d03) (w 0xa8a360c22504cd 0xdc1b346c3844a 0x18fe304863e8d8b 0xfec363c3b50939))) (q (q (w 0xc9c1af46c9871a 0x16e402685968d97 0x134e269813e8b73 0x1b361ff834307f5) (w 0x1b3e20c80a90249 0x10aa368c2250945 0x86c13146d3887a 0x1b5e2c084e88dab)) (q (w 0xfac36cc6530b11 0xbfc22146db8996 0xdc19946dd8612 0xb1a36fc3fb07ee) (w 0xa1424a46e1856a 0x138c29d428588be 0xf2c1dd44e387d6 0x11bc22c43cb879a)))) (q (q (q (w 0x14f636b853c8a77 0xdbc16685250a5d 0xe041bd852086df 0x14be07481248a4b) (w 0xd8c01a834907f9 0xf5236bc32903d2 0x1a840f646e385d2 0x1b962c484ca8d43)) (q (w 0xea373c225093d 0x6c436146e9807a 0x1bb60bb816a8dd7 0xf0c265858f0a69) (w 0x18de31b86008b1f 0x132c2bf85810b11 0x15f426244c38986 0x1626256849c8aff))) (q (q (w 0x132a377c5090991 0x1534218458d8b1a 0x14d62a385348a9b 0x16422c7c0b30b1d) (w 0xa3e265828f09c2 0xabc145868b0991 0x16062c086e48de3 0x1644285c51f0a15)) (q (w 0xf4228fc4cb04aa 0x132a379c3cf0032 0x142c12c46238c46 0x1bcc17983ce8deb) (w 0x6c00c82648def 0x98c00b816a8df3 0xd2c1b146fb84c2 0x1bfe05981248dfb))))) (q (q (q (q (w 0x99a380c08b04c5 0x57422047038032 0x87424f470588a2 0x6c1784707895e) (w 0x1c2e21f87098882 0x143a386c2ed0889 0x1606146850f8b02 0xd8a387c2470539)) (q (w 0x5f422a47118656 0xb3629382cc8e27 0x1272293c32107ed 0x151c29f4715883a) (w 0x151e08183fe8a7f 0xeea38bc0b304a9 0xe419843bb813a 0xa2a38cc46508c6))) (q (q (w 0x1b641f6450f8a1e 0xb6c1ad46d98996 0x1c7617483ce8e37 0xf72330c0830cc1) (w 0x105c30043dd8172 0x135626a80008c03 0x226bc4d70001 0x13bc09f400189a2)) (q (w 0x13be278813e89a3 0x132a09fc4f5027d 0x15e427c44cb8b22 0x62ba800089e3) (w 0x14a2277c57509dd 0x151426a44f58a8a 0xb362a282cc89ab 0x1bfa26bc51509ad)))) (q (q (q (w 0xd42b144f98832 0x14a620c858e8a2b 0xf122a2c2d706bd 0x194c29183f10246) (w 0x1c6a291c6e50b16 0x11bc2404563862e 0x15e612d86208aeb 0x5aa2c7c68b0989)) (q (w 0x7240db45918026 0x1212310c2a3053a 0x135428346238c46 0x1b1e1d586c68a0f) (w 0x1bfe24f83ad0945 0xe6a38ac3790e29 0x7bc164471b8122 0x14c626b85308e3f))) (q (q (w 0x183a390c3790941 0x1a2c14647238322 0x188e23786228d17 0x1c9631a84df0249) (w 0x1b82393c51d058d 0xc5c27145098a12 0x72c23d44e388de 0x118c394c46b0dc3)) (q (w 0x18e610486388e57 0x1caa396c32707f9 0xc5c36d472b864e 0xf3c045839e8db7) (w 0x9d4131472f87a6 0x1cce21384628e63 0xf4a39ac2e507a5 0xd1c0354737817e))))))) (q (q (q (q (q (q (w 0x155626c85548e73 0x110239dc0fd0d55 0x1c6239ec4450606 0x1cfe21387330686) (w 0x8b23a0c2ef07a5 0x1d0e151829f0476 0x6c43a2c0fb053d 0x1d2628b82ca8e8f)) (q (w 0x14923a5c2ab0b09 0x894275452580b2 0x1d3e19983fc8e9b 0x28a3a8c22504c1) (w 0x28e07180e500fe 0x1d4e206840b05a9 0x118c235834f0dc1 0x13bc27d819a8dc3))) (q (q (w 0x10fc00d816889df 0x8e411744fb8882 0x186a3aac26704ca 0x2b41e2461b8752) (w 0xf6c16a47578706 0x113c21f475987be 0x10fc180870a889f 0xf9c1f282d48e17)) (q (w 0xec41a485f28eb7 0x1d7615582c68be7 0x8b23afc2ab0591 0x1d8614d829f011a) (w 0x1d8e26884f10331 0x1d962c5856d091d 0x38a3b3c2470961 0xe6425147698042)))) (q (q (q (w 0xd3c1a283f68ed7 0x1dbe1a482d48edb 0x12823b8c2250539 0x127a3b9c4af0442) (w 0x151238dc49d0e36 0xc9c1b145458626 0x1dde174843e8eeb 0x6ca3bcc3a90c25)) (q (w 0xc4c1b3477b8396 0xed41d686128efb 0x1e0621c83668eff 0x1cba3c1c75307f9) (w 0x1de23c2c2d105c2 0x25c04947798762 0x7ec0fe84d8812f 0x85611882148f0f))) (q (q (w 0x12aa3c4c3c90975 0x1aba166c2cd0ae2 0x40c37545718686 0x1e361c485888f17) (w 0x1e3e1cc810107fd 0xd7a3c8c31d0c05 0x8ec1154793863a 0x1e5e25284a08f2b)) (q (w 0xd9a3ccc2290545 0xe3c1fd479b85da 0x1e7e0b3870c8f3b 0x59c3d0c2ed0885) (w 0x1e961d4839e8f47 0x1c723d3c2e90d19 0x1ea617483d30116 0x1eae04780870dc5))))) (q (q (q (q (w 0xf02227c2e3089d 0xdfc1df47ad86fe 0x1ebe323829c877f 0x11a3d8c20904c1) (w 0x22c0044347868e 0x59421447b3802e 0x1e6a3dac1ad03d6 0xbac1e947b7864e)) (q (w 0x1344278819c8f73 0x1ef60d682a28f77 0xcd23dfc42708d5 0x1d7a3e0c36706e2) (w 0x1742df46ef8dde 0x7c40fa84d08ebf 0x3bc07984d48f87 0xa9c13882c68f8b))) (q (q (w 0xa7c11d82a28f8f 0xecc1d4849c8f93 0x7b23e5c4270767 0x7b23e6c6a102da) (w 0x122436947cf8036 0x7ac0dc81ec8da7 0xff404783f68373 0x1f4e1a083348fa3)) (q (w 0x1f5623283450661 0x4623ebc2290539 0x47a04cc09901ee 0x1ca23ecc11b0102) (w 0xb52394c733084e 0x109c3e5870b061a 0x884257849e8fb7 0x1c5638a853a8fbb)))) (q (q (q (w 0x1f7e14f808d0535 0x16b23f0c2e305a9 0x1a4a3f1c26f07c6 0x62c34547e586c6) (w 0x10a42528469098e 0x1f9e0a481ec8d17 0xb223f4c31b0eb1 0x21c00447eb854a)) (q (w 0x14423f7c3f90fdb 0x30c0044511855e 0x1fce32d87f18182 0x1fd6043875907a1) (w 0x1a4c32d86170fdd 0xdda3f7c5f30c86 0x1fd41fd47f78692 0x12a4253860e8feb))) (q (q (w 0x15a422d848f0322 0x129425d41918aae 0x155e1b38692894f 0x2416a834b0e21) (w 0x118c32d82eb05c2 0xf4a2b4c6950d26 0x1c72307c3cf0f66 0x1874349865b07b6)) (q (w 0x1a4c32d82e90e3a 0xf543f7835e8ff3 0x190c32d83cf0c82 0x190c34987e90d26) (w 0x1a2a1afc65b079e 0x173425184a1055e 0x16dc0048101011a 0x10041a487530d72)))))) (q (q (q (q (q (w 0x1b343b683f701ce 0xb8417587f90636 0x190c32d869306be 0x173423686f08d17) (w 0x2401a810308d2 0x39c2db80870412 0x100420583d10942 0x184c3bc877f0d56)) (q (w 0xb5432182eb0d2a 0x1a4c1af82e10d16 0x195c00446f18cb6 0x1bfc36383d10112) (w 0xb5437884290766 0xbac3fc86430d16 0x196c349835f05c2 0xf441d883fa8767))) (q (q (w 0x16ea345c089011a 0x3a42b286f18f9a 0x17a432f85eb0b9a 0x1faa2b2c2a30b8a) (w 0x1dfe0f5829d03de 0x1dfc2e680e90d11 0x10dc0a4814f0b76 0x156c28e84e10a9e)) (q (w 0x15940c5845f0abe 0x4a41ff85c50626 0xf442db80870fe6 0x17b416b83b10816) (w 0x17a41d9865f0bd6 0x1a2c1ee85ad0ff2 0x1a4c1af82eb0012 0x190c3fa865b0c86)))) (q (q (q (w 0xd7c175800905a6 0x195a094c6930cb6 0x15d22adc4bb076a 0x17e42b0836306d2) (w 0xb5c2ad84470862 0x17a41d9865f0bd6 0xd7c09483290ff2 0x196c1ed86430d26)) (q (w 0x1aa409685088ab7 0x100420582ab0b6e 0x9a432186930cae 0x17342f581290ab6) (w 0x190c09483290a8e 0xd43f641298d26 0x1de423583ff07a2 0xbac32181290d2a))) (q (q (w 0x10ac349865b06be 0xd8a094c7f90766 0xb5418d83f70692 0x1a4c1af82e10252) (w 0x1a4a094c65b0c86 0xf1c32183870c3a 0x1c7a1afc1290cb6 0x16ec0c886d70a2e)) (q (w 0x1534288844b0892 0xde4349846f055e 0x190c09483930bda 0x4ac2f483370cb6) (w 0x40c07e85cd0b6e 0x17ac32f83fd01ce 0x17a421580090ad2 0x155c16b82e905d6))))) (q (q (q (q (w 0x1a4c1b483710b3e 0xe1c16a8393072a 0xd8c321865b0252 0xb841b3412b8d26) (w 0x196c349812b0323 0x15bc2ae853a8257 0xc4c2f68379092a 0x1b742f4865f0bd6)) (q (w 0xc6c16a82e10c1e 0xd7c3498329070e 0x196c32181290726 0x1dfa19bc12b0d2a) (w 0x117c0db855f0a3a 0xa8c14e818b0392 0xcdc10482130b9a 0x167c2f4812f0cbe))) (q (q (w 0xe4c2f683730dba 0x1a542f583f50626 0x2431f85ad0c1e 0xf4c3f985c5072a) (w 0xe1c18d82d505c2 0xca41af865b0252 0x161c34986430256 0x1a4c09583290012)) (q (w 0x196c3218129072a 0x4ac1f987e48257 0xb5219bc6430252 0xfcc19b83490322) (w 0x190c09483870256 0xaf2094c65b0d26 0x224004412b8476 0xff41d5876e8323)))) (q (q (q (w 0xd8c17f833787fe 0x8fc115435f86ce 0x98a1d9c4a3093a 0x1f4c1b2444b84fa) (w 0x186c1e9450986ce 0x1adc1b3851186ca 0xc04179454d85d6 0xe542abc3d507a2)) (q (w 0x157e1c984a28ab7 0xe4c24e823f0945 0x15a60df86828acb 0xe4c2b2822b0945) (w 0x15d60d587428adf 0xb2c2fcc1ef03d1 0x190e0b182648c37 0x10fc222817d02d1))) (q (q (w 0x195e3f185c482d3 0x118a32dc34f08f5 0x111232fc46b0ef6 0xb5c21b468985d2) (w 0xb9617282d48d17 0x1a0a349c2e902d1 0x11a20a5c1510296 0x13420a8c31308da)) (q (w 0x15ac249468389e2 0x15ae28081e08927 0x1b8a129c21304a5 0x144617485770a22) (w 0x11ea2bbc4550975 0x64222469583a6 0x1b5e1b484848d6f 0xff238fc4010d51)))))))) (q (q (q (q (q (q (q (w 0x1dbe2a3839d0756 0x17a23bcc3ab0739 0x22c250477b829e 0x82c15682888eff) (w 0x1f4e14b8266855b 0xd16232834508d5 0x1b402e804d0b35 0x166e3bd85c480db)) (q (w 0x16da3bdc0b30781 0x1a5414f47e3856a 0x132a34ac34508ca 0x13f2352c2ab0d4a) (w 0x7b20ccc19909aa 0x2ec13347e582c2 0x1a7c14f47e982c2 0x1fb6176801c8fd7))) (q (q (w 0x1112178c73d05e1 0x109c22047ef884e 0x1fd6120829a8fe7 0xe6a3fcc08f0941) (w 0x68c0dc47fb8756 0x67c3f547fd83da 0x1fd611c87f48fd7 0xd6a3ffc16103d5)) (q (w 0xe5c2ab4801862e 0xffc36683329007 0x20160b082668667 0x7aa403c41f0b8d) (w 0x5940f6480982ae 0x203600b86289017 0x1f5a390c4a50e41 0x1bcc06247f98ff2)))) (q (q (q (w 0x5940f5480f87a2 0x80c0ab81e29023 0x1a7634e829a9027 0x37240ac0fd07f9) (w 0xdc08248178046 0x1b942ac845a9033 0x207618b83ee9037 0xbca40fc0ff07f5)) (q (w 0x20861cf872f000a 0xc3618683010c0d 0x992411c4510881 0xdc08648258972) (w 0x107c308858c904f 0x984044822e8c23 0x62c0f1482984ca 0x20b60d781e89057))) (q (q (w 0x5f60c1817d03d5 0x20be16783350be9 0x20c620083fb0cd9 0x392012c3050049) (w 0x1d6c13f88338136 0x1d9e1da8766906b 0x2621a3c033068d 0x10643bd4099856e)) (q (w 0x1eb620987ac8ef7 0x158a402c0c31009 0x10643ab4563882a 0x106e20d85228833) (w 0x32606480050195 0x1e12065c413077d 0x8a43fc43bf87be 0x104e003857487bf))))) (q (q (q (q (w 0x17a291c4150db5 0x1d52000c00109ca 0x14082405f82c2 0x109c38441058006) (w 0x107c21944e58c0e 0x1b6e193835e8aeb 0x7ac384c155028d 0x142441782f48eaf)) (q (w 0x118c01c81b28f0b 0x155422647f988ca 0x20de0c882608aab 0x17d241cc21d0859) (w 0xd1423d483b864e 0xbc4222483d88ca 0xc19584ce85e3 0x178c3d685e0907f))) (q (q (w 0xc5c22f47ad8bda 0x210e04381069083 0x51a422c0870539 0xeb425848478432) (w 0x1d8e0df87629093 0x1bca425c3930939 0xad4354484d8726 0x21461968546909f)) (q (w 0x211a429c65b08d1 0x2156151829f0572 0x98a42bc0870545 0x21661128751002e) (w 0x5c0ad884704c5 0xf5418086ae90b7 0x86425846af87a2 0x88c14d485d844a)))) (q (q (q (w 0x20f40e7846490bf 0x218e0aa81ea90c3 0xd8a432c16304c1 0x1c8426348678072) (w 0x14fc2be872187da 0x952434c6350c1a 0x9ec0a342558426 0x1c3c373486b84ee)) (q (w 0xd401c86aa8e1f 0x1f7e0cf87de90db 0x21be2ec814f0b7d 0x16d2438c21b04c1) (w 0xc5c2f1487381d2 0x3d443948758bae 0x2cc05385a890e7 0x21de07585b28b53))) (q (q (w 0x16a42d380a90b81 0x53c05385ae8b53 0x4be097859e8b83 0x168a43cc31308b9) (w 0x15ac265487b809a 0x1b3435783fa8ad7 0xc1c2f8487d8726 0x2cc12b487f85fe)) (q (w 0x78401585689103 0x220e0d686a08ad3 0xe6415184610da1 0x1b9a442c1010f1e) (w 0x1742eb46e7896a 0x222625a84a0910f 0xb1a445c1f90591 0x962446c26f0262)))))) (q (q (q (q (q (w 0x1dfc131488f8422 0x6443bf4891844e 0xd461a8847a8eff 0x312449c0bd0011) (w 0x1c001827f04ee 0x225e0bf8204912b 0x1bc03581810409 0x9fc14081469133)) (q (w 0x227611284a09137 0x227e0ea81cf00dd 0x1832450c4010235 0x7e42b5460d8252) (w 0x6b443081e89147 0x229e015819c914b 0x1daa454c7870ae5 0x4a426548ab8452))) (q (q (w 0x229e45381e08997 0x8de11b88a90955 0x992454c32d08d5 0x122441448ad8176) (w 0x1c360b2870c915f 0x22c607b821f0539 0x1cb234ec1ab0d39 0x1aec41b472d81fe)) (q (w 0x116a41bc1630c86 0xc9c3e848b38aba 0x1cac37e84628fa3 0x9a43d846fd864e) (w 0x3c4266472b82c6 0x208e0ac88228f63 0x11bc40d48b5884e 0x22de00d85089037)))) (q (q (q (w 0x1bfe25186ff0735 0x1c8632886530e41 0xd8a058c0b10999 0x9623fbc5f50fee) (w 0x3b43d848b98246 0x1ec6237848281db 0x2c245dc0ed09a1 0x145c16240b18156)) (q (w 0x15c02884d4917b 0x23060c681e0917f 0x121424182fd0899 0xd7a0e1c1c3038a) (w 0x11a20e2c46b006a 0x852226c1c7039e 0x856146828900f6 0x382461c41f0929))) (q (q (w 0x156422f48c58046 0x982463c41f0dca 0x1d2a464c23b0482 0x89c3b548cb83f2) (w 0x20a60aa88288ed7 0x85a185c30b01b9 0x1f1409f42178a0e 0x1d160d587448a0f)) (q (w 0x175a33fc2010cfd 0x7ac2dd48cd809e 0x7bc0a481dd119f 0x1ee03d821691a3) (w 0x7a210bc47508d1 0xb6c28944758402 0x234e13584d08a27 0xf6246ac1a7042d))))) (q (q (q (q (w 0x19542f4410b8216 0x235e22884428cab 0x218a46cc0570f89 0x7e42c248638406) (w 0x57e0af873c91b7 0x143a46ec32d08d1 0x2cc2e148df8412 0x3bc29045df8bbe)) (q (w 0x238626e84828a43 0xb7a471c04500d5 0x69414f42df85f2 0x2ec0b387ec85f3) (w 0x1408347ed803e 0x69c23248e58006 0xc002810c91cf 0x23ae011806a91d3))) (q (q (w 0x209a476c045022d 0x45a3ecc3530fb2 0x1da2413c40b013a 0xbf4166427984f2) (w 0x23be07b80088ed3 0xf403548f181f6 0x1f663ec811a91e7 0x176a47ac2130a1d)) (q (w 0xadc0a348f788de 0xf9404e80de91f3 0x16460bd859091f7 0x23f615d81d1022d) (w 0x3ce079831907e1 0x15d20e3c1c7028d 0x23342cf4319829e 0x1efc0e587328aeb)))) (q (q (q (w 0x46c1db80a08e67 0x6c2ab48cd822a 0xea2abc26507aa 0x3d42cc48ff8686) (w 0x2406092804d0b3a 0x11aa481c2e907a5 0x8fc11749058362 0x1b5605b86d4920f)) (q (w 0x197a0b5c01b02d5 0x18042da4909864e 0x11bc261490b8a5e 0x243619480088987) (w 0x11e423b834b113d 0x11e601b84ce88ef 0x22c20eac1d506a1 0x80429b4351856e))) (q (q (w 0x200620a8800913f 0x2112079c41701e5 0x86438744178112 0x211611488848e1f) (w 0x70a3bfc0050efd 0x109c24e413d827a 0x105620a881c8387 0xe741d582d30e9d)) (q (w 0x72c0a3474f8666 0x207623785ea8397 0x14ba442c2d70d21 0x74c41e452f8152) (w 0x22c6111800883a7 0xa2a414c1431051 0x51a487c2af01d2 0x21b40f44911833e))))))) (q (q (q (q (q (q (w 0x7860fc81e090db 0xd82489c25f03d9 0x4d406d491586e6 0x6bc4544917812a) (w 0x37c18780da9153 0x246611e811c861f 0x20b2461c37f1185 0x1c02430c1af10c2)) (q (w 0xc1407047018122 0x128a48dc2f50602 0x103a48ec08d011e 0x5fc48846c78d8e) (w 0x16ca48fc1eb03da 0x30c2a64921856a 0x24960d582a29247 0x1dbe00381030edd))) (q (q (w 0x156a493c0fb0075 0x40c1fe455b8182 0x1ea400449298646 0x24ae0fc84828f53) (w 0x13123d3c7a70859 0xca43b7467b8cf6 0x24be0d587cc925b 0x179a498c33506cd)) (q (w 0x194432983ed0d52 0x4bc2d649338252 0x24d609885a4825f 0x21a609488df10d1) (w 0x4a444680a70bf9 0x1d2e094874a8bfb 0x223616782d1081d 0x1cfc213834f0d8d)))) (q (q (q (w 0x1cfe15588688d8f 0x1cfa271c12909c5 0x15e239fc40101ea 0x1cfc2f145798112) (w 0x21a609689348e7f 0x16da31fc2e70c7d 0x2e406e48df825a 0x7e41624935812a)) (q (w 0x24e607a828a926f 0x148c2ac84a50e29 0x4a418b86e50986 0x16840a785968987) (w 0x244611089108e2b 0xa723d7c7450f5d 0x1eba488c29f1222 0x235a3a2c74511de))) (q (q (w 0x59422247af82b2 0x1742dd48d785de 0x2249dc5d711df 0x130c2f5493d8356) (w 0x130e2f184010bae 0x13ce1a7834309e5 0xec61d583b10ded 0x228a39fc73f0b99)) (q (w 0x16ec02e812910de 0x1cfc27984690316 0xec42078343069e 0x13ce44684c30d8e) (w 0x6c443587f10c5d 0xd0c234873f11aa 0x22341d8840f069e 0xd3e27984c30d8e))))) (q (q (q (q (w 0x2082261c1290db1 0xec61a786f70762 0x99c13482090c95 0x492279c1630c86) (w 0x4a41f741258252 0xfb609483ec87df 0xf0a1f5c12907d5 0x4a41e243c38252)) (q (w 0xf0609483c0878b 0xd6a1f8c12907e1 0x4a42ff435b8252 0x147e094851e8bff) (w 0x1b922c5c1290b15 0x4a431a462f8252 0x1636094858c8c6b 0x1c92147c129051d))) (q (q (w 0x4a4352464b8252 0x184609486108d4b 0x143a363c1290ec9 0x4a440d450f8252) (w 0x188e09486228db3 0x1612372c1291195 0x4a439045858252 0x1c9609488c68e43)) (q (w 0x16022b5c1290ad5 0x4a446d45818252 0x1d9609488f48e7f 0x240240dc1291215) (w 0x4a429748218252 0x4a609486368a5f 0x16ea31bc53f0c69 0x14d41e148a383d2)))) (q (q (q (w 0x1c6c2578146918f 0x49430088769197 0x79e0f385ba90ef 0x16ea46ac03d022d) (w 0x222c0f788db8a0a 0x30433348f58592 0x1ee606187b88ccf 0x98c1e8823f1091)) (q (w 0x3fc42a423f8976 0x242e0bf88289203 0x24fe0018007018d 0x3922aac1750aa9) (w 0x1ca4a0c1170be6 0x18ba039c0dd0be6 0x18342b049438ca2 0x22f630688bc928b))) (q (q (w 0x222a4a3c1ef0b09 0xc0436542b5856a 0x88c42b4307860e 0x88c14b874e90af) (w 0x244e0d589129293 0x1c7a0e8c1d10075 0x584458471f854a 0x1f324a5c26504c6)) (q (w 0xdfc261494d835a 0x253e1bf83f08987 0xea29ec53d07e1 0xe43b7495190ce) (w 0x1c1984953836e 0x6d64a981b48663 0xfb23a4c60d0e91 0x193414643ed86fe)))))) (q (q (q (q (q (w 0x2556331864a92a7 0x206e40d88770b95 0x17142d686630bf9 0x118c1a087188bfb) (w 0x186e0d6861a8cc7 0x11d2203c4070e41 0x4c436744758346 0x124e249862e8d9f)) (q (w 0x100c1f880f30a41 0xb7416c8653080a 0xc5c20d862f0a46 0xd641e240f386fe) (w 0x190c2dd42d987e2 0xd6639384ca85bb 0x492290c6bd0b19 0x25408b45238bf6))) (q (q (w 0x1dcc04780088d7b 0x50c0a282048e43 0x1c9e2ae858c840b 0x15fe237860d0afd) (w 0xd8c1b2831b0fc1 0x24411648778c4a 0x255e29686348123 0x1482396c7530e59)) (q (w 0xc5c1f84521862e 0x256e4a184c892b3 0x18d22b1c9570ac5 0x256a463c2db118e) (w 0xc042b8495b8556 0xfea180c36306ca 0x1b421fbc3f71032 0x1d440b187b30852)))) (q (q (q (w 0x17fa2b8c1ab035a 0x14d431a412d825a 0x1c9e393845e9033 0x32e06585df0785) (w 0x17b21e1c2690e91 0xabc3b284c70f2e 0x1ef42dd42af81d2 0x213c15a85eb0f2f)) (q (w 0x194415785cd11be 0x20c4265862f0a3a 0x22c0438089021e 0x213e39f85ba855f) (w 0x257614e87bd054a 0x1d2c10988d104b1 0x132c285895d0b9a 0xaac090876491a3))) (q (q (w 0x1d6c36687ac92bb 0x226c01080e507ae 0xa741a882b9028e 0x16b405c895d0b9a) (w 0x234409386450262 0x1fc0438089014a 0x14d415785b70116 0x17a2157c5ed0c6a)) (q (w 0x17b40a3841f1046 0x20c420e877f0132 0x1aa422d84a50802 0xa940e4818b0afe) (w 0x1c14e82a30c42 0x157404580870112 0x17ac31786510b1a 0x3d43b24099903a))))) (q (q (q (q (w 0xfec3bf85e30bda 0x256c2bf8401094a 0x22c04380070556 0x16b23d6c81d0bd6) (w 0x20c4137859f026a 0xb2435482c703fe 0xa7404c82a5024e 0x2242f587ad0b9a)) (q (w 0x132c28e808b010e 0x19523d6c62f0ca2 0x9842e282af0c5a 0x15ac162814904d2) (w 0x132c0fc851d0a02 0x1ef4152818b0b76 0x21c044829d0546 0xac27742c58116))) (q (q (w 0x178c07a828d117e 0x100423983fb027e 0x128425284c7098a 0x1d4136826b055e) (w 0x115c04580870112 0x194426584e10556 0xa3616285cd0c5e 0x68c20082bb0231)) (q (w 0x12bc0f284c711be 0x7e425085bb094a 0x49c0a485ed03de 0xb1c12b82550a06) (w 0x21c04480a5051a 0x1474155808b00fe 0x18bc32884cb0a16 0x135203fc2c50b9a)))) (q (q (q (w 0x1a9c09f85d700b2 0x1f1c2f181fb03fa 0x4c407a80f10592 0x3042d685e10d9e) (w 0x13b403f85c5016e 0x173415584cb0a3a 0x22c0438075058a 0x10041fd85e280ff)) (q (w 0x51a0f2c95b0c02 0x4ec09b886306a2 0xa8c31080990392 0x13b40f285cd053a) (w 0x2dc2d681310996 0x1fc40e87ad0b8a 0x21c0448007014a 0x1bd4265407f8116))) (q (q (w 0x4de0c586a48133 0xfc20f2c213051d 0xe9c255428d86f2 0x15f4155895b098a) (w 0xa9c268428f8c1a 0xa9e09180b10516 0x192c28f80ed11a5 0x132c2708681054e)) (q (w 0xcac0d7846a81db 0x14c02c80ec854f 0xb2c154826d01db 0xabe30685170592) (w 0x712162c46f10f1 0xd0439c41c5864e 0x29e05381288957 0x45226ac135102d))))))))) (q (q (q (q (q (q (q (q (w 0x7e4467465581ee 0x230c2e946cf83de 0x17542ee85db0bb2 0x175609885ac8ba7) (w 0x1ab22edc65d0bd1 0xd941b485dd83f2 0x1a442f5858d09ba 0x19764588019110e)) (q (w 0x13741b4881d0909 0x7bc4a4858d0d0a 0x16ec31487ff0fca 0x30c12f82250cba) (w 0x3cc2f5465d9162 0x15b42e985ed0bc6 0x142421684450b16 0x141a2e9c5e10c52))) (q (q (w 0x192c15982b104e6 0x4c439f81f90e92 0x16ec098c5ad0bc6 0x97c05282090ba6) (w 0x6406180bb0016 0x174e45882250cba 0x19763ac875b018d 0x235237ac81d1255)) (q (w 0x49c46f864501f6 0x1eb648985d28e73 0x274069885d0975 0xf6c25d47bd84b6) (w 0x1ef406380a10772 0xc12d82190446 0x1eb449d40a18ba6 0x61c0c180688f7b)))) (q (q (q (w 0x191407d8855007a 0x192a0c1c12711be 0x1a4322418781ce 0x15c0984817824e) (w 0x18342b086f48263 0x4c605f81309063 0x20c242ac9430d51 0x3ec3364831888e)) (q (w 0x20c42dd485d8206 0x24143c0842a9063 0x174c11288310656 0xa7a3c0c7ad0f7a) (w 0x20c60d880a5030e 0x75441882930075 0x174c0d8832b08d2 0xf41bb48318f7a))) (q (q (w 0x17d41b1803b0082 0xddc0e8812a86ef 0x4ae14987bd0ba6 0x151c3b788490f11) (w 0xa4e40e84c483a3 0x197425d84a51286 0x88c152812b063e 0x1e042e9800304b6)) (q (w 0x2552095c7bd1062 0x4c21bbc10301f6 0xa7c01c84cf03a2 0x1104001825b0432) (w 0x20c41bb8781085a 0x174c3de87ad0b76 0x4c611280a504be 0x4ae09882910255))))) (q (q (q (q (w 0x1ce43b385f30975 0xae40c188990142 0x1eb412d82250522 0x237c322803d024e) (w 0x103a050c5d30256 0xd2405f83b7036a 0x233408a81a510ce 0x28414f87470236)) (q (w 0x237c32280fb007a 0x8943d6812b024e 0x1ef42e982190446 0x4ae3d386888143) (w 0x24e2098c34d06c1 0x16dc2f1852f0c9a 0x60e2e685ad0bc2 0x15520dac1f9090d))) (q (q (w 0xb4c49841d185fa 0x5e418881468447 0xa460be845484b7 0xdde01a865908f1) (w 0x45a1dbc61f06cd 0xedc16a447981ce 0x5ae0b583648a5f 0x151e32586390a1d)) (q (w 0x9922aac43b0e25 0x96c13340a18142 0x724112877f1122 0x227404787710d86) (w 0x6c00c86c08ba7 0x187e25c84428beb 0x18e642c84290dcd 0xa8c42182b910d5)))) (q (q (q (w 0x1a4437f84610c62 0x30c1b3861f0c72 0x140018225002e 0x239230fc5f510b2) (w 0xa8c3fa81470572 0x56c42c84610c62 0x17d411282670d22 0x59c1b386390dce)) (q (w 0x2164112861f04ce 0x105a2fac5d70bea 0x16ea30fc8570392 0x17e644582c90bf2) (w 0x21aa20bc4170011 0x18e63a687510392 0x18ca326c4e70249 0x16ec05280e70a46))) (q (q (w 0x9a411282a303da 0xa8c07d88df0ea2 0x16ea31cc2250c72 0xb240f786b303f2) (w 0x1acc2dd465d8a2e 0x237c326865c8e8f 0x3ec073874d054a 0xf34368464d814a)) (q (w 0x19761b384cf0852 0x57421e870f028d 0x72401c83670cba 0x18e432686c30dd6) (w 0x72412d46398e9a 0x1a7435f41c98d86 0xd9c373843d028e 0x5e412081c9006e)))))) (q (q (q (q (q (w 0x1d3431c826704c6 0x12d42e9425b844a 0x96c11282630012 0x1b9c3d987508c73) (w 0x1184267464d8da2 0x15c40ae81b70cbb 0x51c42b87f10ea2 0x242e982470c3e)) (q (w 0x96c31c84170c9a 0x6dc213865c8ae3 0x91c2b8825d123e 0x242e988570c3e) (w 0x18e420b864d0fe2 0x96e2fa85d704b6 0x98c13381c90ee1 0x18941b241c9844a))) (q (q (w 0x15c61758686882f 0x9ec050c0a104c1 0x9d436a45d382b6 0x156e002855a8beb) (w 0x32a30fc2cf0c7d 0xc1bb40cb877a 0xef61f1884c86ef 0x228231cc1031249)) (q (w 0x18fe1f883eb01ce 0xcba181c3030aa9 0x15e4250432f8682 0x155623d87188683) (w 0x434084802f023d 0x42647e8118805f 0x2562086c67f0b75 0x29c2e6411f81ea)))) (q (q (q (w 0x29e2f185c50b5a 0x15e61cb82290945 0x175c2f5881d0a41 0x8c403d45218bc6) (w 0x193612c825700f7 0x1976093811b11bd 0x245a33fc2011059 0x182449a46878172)) (q (w 0x1afe0ff85848d3b 0x248236ac0b90125 0xbc08c46e78556 0xff43bc83fe805f) (w 0x1bbe15586ee8e1f 0x72e23181cb08d5 0x13ba38cc32d0e75 0xa2c144802d037a))) (q (q (w 0x195604a865489df 0x37220ac6370829 0x16ca121c0e30486 0x21cc2e580eb01ea) (w 0x16ce0ca858081d7 0x16aa292c0530a49 0x20c08b473b84de 0x1212041c22f011a)) (q (w 0x1aac1a7408d83f2 0x1aae0028802845f 0x9b43e188c109a1 0x2bc447474d84d6) (w 0xce419e8458815f 0x5d40b884328673 0xcf6213891c82eb 0x10ce2e8841f0b9d))))) (q (q (q (q (w 0x22b23a8c8070b91 0xc3416a476784fa 0x1d4c309430d8f96 0xb4436d838d020a) (w 0xdfc07a83f0820b 0x1dbe4a284868c27 0x6c00c87d308d5 0x1edc348870f0856)) (q (w 0x11ae1aa825b064e 0x9f407083b90975 0x1f921dcc0bb003e 0x23422d85bb0316) (w 0x20742f685eb0bb6 0x3723b8c42d0f3e 0x15743b843a98752 0xda4306858d0ac2))) (q (q (w 0x1dc61aa825b08d6 0x1de62f585db0a75 0x1c3c189858d0aba 0x11ac216879f01fe) (w 0x237c1aa825b0bda 0xd9413486f888d7 0x16ea387c0050ee2 0x14740f786330ffe)) (q (w 0x1c3c23584cb0e92 0x7e43b7446b800a 0x19c422383690e1f 0x1e7c216862b0b76) (w 0x1dbe1aa825b0f46 0xd9418485d308a9 0x1dc63b784b90df2 0x19bc10c84b10975)))) (q (q (q (w 0x96c2e986fb0cd6 0x12c637c836506aa 0x12c2046c46d0119 0xedc19a862b0ee2) (w 0xc37c836708d6 0x86438144b18ede 0x584315891f0a12 0x19143a442198006)) (q (w 0x12c413482190b2a 0x1d6c1dc421988d6 0x1fb40b583b70c4a 0x198416884548773) (w 0x38607180e1026a 0xee407083e50c39 0x86400f87ed0ba6 0x98c001894b0142))) (q (q (w 0x86613e86f90176 0x183447385610119 0xedc1b38369066a 0x1be4215885b02d6) (w 0x11ac00188590142 0x1d22046c5bb0ba6 0x234134816b83f2 0x1dbc10c85d50b76)) (q (w 0x7bc2ea83c2811b 0x2340b081eb0142 0x1ff40a3408d8432 0x8660b08003011a) (w 0x1afa0c1c6e70305 0x11a1e1c59f0dce 0xf0c46683470262 0x4ec34882bb11d2))))))) (q (q (q (q (q (q (w 0x8640bf88630df2 0x2340dc87fd000a 0x17540b081eb0006 0x19c0318114808f) (w 0x50c0f582070d0a 0x98411e82651192 0x23a43fe816104ee 0x5840dc86f90d22)) (q (w 0x234001804704ee 0x98410485d50306 0x11c13b86f90d22 0xc0b0808d0372) (w 0x1732023c1610ece 0xc7432f40638e96 0x2ec07083b88263 0x6c0ad816704fa))) (q (q (w 0x165403140e18026 0x38c09386fb01c2 0x2340b3815b0eb6 0x4c023801b076e) (w 0x18e13e80bb0ece 0xa2a070c6e50b99 0x3842dd415b8556 0x1802023c08d008e)) (q (w 0x17a046c75d0bf6 0x248c023405f800a 0x18c1f187b8808f 0xea2023c0470baa) (w 0x22c0e44063875e 0x89436886ff011e 0x22c04386a68307 0x866001892e8393)))) (q (q (q (w 0x1ae418f803f12a1 0x8f620f86d8807f 0x215218ec0e70b01 0x20641e24347854a) (w 0x7bc0fc88a28753 0xf0e0a186b48773 0x11921e2c0170d6d 0x12cc0e141d383a6)) (q (w 0x11560ff85a28387 0xb441ed83890ded 0x8ac3ca891888d7 0x16560dc85ba8963) (w 0xe24297c2e90a5d 0xd0425d45fb8e3a 0x18ae10e86fe8683 0x10562f584150bad))) (q (q (w 0x122c147c573051d 0xab422d86a50f0e 0x13842c6855d08de 0x15ce155857f0996) (w 0x120a147c787051d 0x1a942b9848b0ed2 0x157426e82ad08b6 0xe9c26584e10b1a)) (q (w 0x256c19d82ab0afe 0xbf439142ad88de 0x120c136833b055a 0x163426e85030c46) (w 0x15fc1d384cb0a3a 0xab6237895b0556 0x242219dc7c71175 0x9bc0b541c5838a))))) (q (q (q (q (w 0x7d413987488917 0x192c03c83f083eb 0x15ce31a853f01de 0x92232fc2a50b09) (w 0xb62124c09b04fe 0x15ea056c381015a 0xe428442398472 0xe441742d986ce)) (q (w 0xa7a1c0c2f5099e 0xc4c0c583fd0e3e 0x15ee237853b08b6 0x1d2a330c9571001) (w 0x17b2335c1ff0266 0x76414446b58fde 0x17b20ecc21304a6 0x128c2f642538abe))) (q (q (w 0xde420e848d0947 0x157e3cc85ec891b 0x56a355c6ab0bd9 0x3bc056415b81ea) (w 0x84c13584ee815b 0x77c04c46b782e6 0x1d8236cc1e50426 0x13dc2f646f78912)) (q (w 0xe4e1c985ec89ef 0x17b210ec21d0bd9 0x12bc2f642218442 0x127e24f85ec895f) (w 0x17b224ec49d0bd9 0x109c2f644a18942 0x191e32385ec884f 0x17b2216c4890859)))) (q (q (q (w 0x126c2f64497892e 0x8b6244822c8937 0x17b21cfc489073d 0xe342f643898712) (w 0xe461c885ec871b 0xe821cec4890739 0xe642f643a18912 0xe5e1cb85ec8733)) (q (w 0x17b224cc4990bd9 0x12b42f64225844a 0x8a611485ec895b 0x1452113c2270bd9) (w 0x122435145158912 0x10ae244842a8d47 0x17b2368c6d10bd9 0x1bac2f646c98d92))) (q (q (w 0x1b0636085ec8dd7 0x17b237cc4890e5d 0x1e342f646078c0e 0x17c62f885ec8df7) (w 0x17b2381c71b0bd9 0x12241df471b8f1e 0x15be2b785ec877f 0x1d522b2c5650bd9)) (q (w 0x1ca42f6471f8912 0x1ca63ee85ec8e47 0x17b2209c4890825 0x1f5c2f6472f8fb6) (w 0xf7e1ef85ec8eab 0x17b2272c4e50bd9 0x212c2f64761909a 0x18c631885ec8ecf)))))) (q (q (q (q (q (w 0x17b23b4c7730bd9 0x21fc2f643b38766 0x1dc643e85ec8edf 0x17b23b9c8450bd9) (w 0x1c1c2f6477f9156 0x1bfe37f85ec8e0f 0x17b23c0c7bf0bd9 0x22d42f646278c4e)) (q (w 0x1cce39985ec8f0f 0x17b23c4c4891051 0x21b42f6476b8ed6 0x1e3e244892c8f1b) (w 0x17b23cac91d0bd9 0x1d142f6434f869e 0x186630c85ec8e8b 0x17b23ccc9110bd9))) (q (q (w 0x122448546c38d86 0x1d3e244874e8f3f 0x17b211fc489047d 0x232c2f647a39112) (w 0x1c8639085ec8f4f 0x17b23d6c7f30bd9 0x101c2f6425b84b6 0x1d0e2448742880f)) (q (w 0x17b23d2c4890f49 0x122409543bd877a 0x16262c485ec8257 0x17b2117c22f0bd9) (w 0x122404147198e32 0x15e62bc85ec8107 0x17b2315c62b0bd9 0xc342f6433d867a)))) (q (q (q (w 0x17e244805e861b 0x17b21a0c3410bd9 0x1e2c2f645fb8bf6 0x1ede24489068f17) (w 0x17b2048c4890121 0x60c2f6446b88d6 0x41608285ec8307 0xb220e1c1c30bd9)) (q (w 0x13441548287037a 0x1474136826b049e 0xf9c46241bd89c2 0x179c0ca81e0850f) (w 0x24f414f43e78b96 0xe4c19944898eaa 0x1d561eb84ba8bdb 0x1ef61018201028d))) (q (q (w 0x22ca28fc2130a3d 0x16ea3dfc58d083e 0xf9e0a4816307ce 0x74624281d10905) (w 0xee215dc1cd0575 0x109c45244838316 0x7e4470851a8f87 0x2243b847c79116)) (q (w 0x2262b782530f2a 0xdf61be83a70d8d 0x95a0bec17d028d 0x124a2b7c5c30e76) (w 0xdfc3b284c30982 0x7040ce44c18426 0x151e1348546833b 0xe8239dc0c300bd))))) (q (q (q (q (w 0x1e3e1aa825b0f1e 0x31e0458047018d 0x208429ec0f50a79 0xb2a3e5c59d0b32) (w 0x145c0cb81db04e2 0x7d42b9872700ae 0x168c12d841f0c1a 0xca4195859d0f96)) (q (w 0xd542c980090b42 0x65e1bc804d0626 0x4ae09586dd0bf5 0x97c02682a30f95) (w 0xca401c80370256 0xc4c1bc81970f52 0x2fc1b38365025e 0x29404583c90f72))) (q (q (w 0x65e29e86008257 0x161415282990b32 0x4ec31f41db8b3a 0x18dc1bc83f101d6) (w 0x9cc025833a8277 0x147427682cb024a 0x16ac2e582a90996 0x4bc15282990276)) (q (w 0x12c09785848097 0x7b412f81db0066 0xe401b81e903de 0xf243dc80090652) (w 0x4bc09585bb0116 0xde41b38313017e 0x1ee4004404b814a 0x5aa095c08b0792)))) (q (q (q (w 0x2fc0f685bb0baa 0x4ac01c825d04d2 0x111c0da412b86ce 0x18342b084bb0277) (w 0xda41e481ed0b76 0x1c4c25d41db875a 0x65e0cb85cc83d3 0x6d42b3850107ce)) (q (w 0x1ddc2dd84470546 0x76c12f81e90cb2 0xda41e48379014a 0x17541c4842d075a) (w 0x2fc1b2862506e6 0xca4025812b0626 0xd9c01b80390656 0x22c1e487b90012))) (q (q (w 0x22063c0c70097 0x22c063812b8176 0x1b741c682d4818f 0x1a4434283b7085a) (w 0xdc08b41b5888a 0x7a61b381db8066 0xe6c1d7812711be 0x1bfa12ec6410ff6)) (q (w 0x65c2f1427384be 0x7b42148272832f 0x22c02583a10cb2 0x9ce06380390656) (w 0x179c2e586730b69 0x13a42a1865307e2 0x1f2a14cc81b01d6 0xa640ed8135009a)))))))) (q (q (q (q (q (q (q (w 0xc4c19582730b76 0x24fc12e8379014a 0x1e3c1cd83af0ff6 0xd9c045804b018e) (w 0x2352025c0c70c82 0xea42f040c7826a 0xf3416b80a506f2 0xc642d1404b8096)) (q (w 0x247a09ac5970b42 0xa4425d81b904fe 0x514116425d8006 0x6de3a18621036e) (w 0x9fc08488df0c65 0x4ec25d826901aa 0x158412e85bb036e 0xebc265860d0a3a))) (q (q (w 0xc1ce86a305a2 0x1a141b48691002e 0x1d6c1b383f307ea 0x33400c83b70192) (w 0x21ea06ac04b0116 0x4ee2dd81f90c46 0xa9425d84990539 0x1d2435f85d104d2)) (q (w 0x6de2d184550e96 0xda400b86770c45 0xc24322813b036e 0x3541c682d50c4a) (w 0xedc34880c90eb6 0xd9c1fa868506d2 0x12c04580cd0032 0x33400c8017036a)))) (q (q (q (w 0x42a06ac04b0116 0xf041f5833f0892 0x14d429f8485090e 0x1b3c30686350ac2) (w 0xcd435a85e30bd2 0x1a141b383690626 0xc2f08379014a 0xe840678019002e)) (q (w 0x3541cd83a305a6 0x12c04580cd0192 0xe241e684168193 0xcac00440d58192) (w 0xf3404580bd06ce 0x1a6c2dd410b8192 0x4bc053413b81aa 0x31409d880d01aa))) (q (q (w 0x29e045804b0216 0x356064808b1125 0x39c150811d01d5 0x7540a2822d0c96) (w 0x10ac232883d03a6 0x4ee05281968217 0x132c285867d0add 0x7cc106813e836b)) (q (w 0x18b43e288b903ee 0x142c0da85c50b36 0x16ec265864b0a02 0x2c052813b101a) (w 0x294085818b0bd2 0xf2437c83ab075e 0x3141e683670626 0x29c045804b01aa))))) (q (q (q (q (w 0x16ea053c3790192 0x2940cb880d0e1e 0x29c221844706d2 0xc4c2c387b306f2) (w 0x12c06a80c506ce 0x29e06483cd0116 0x32405388930ba9 0x3241e6868d0116)) (q (w 0x29e06483cd0d22 0x1b1a06ac6150191 0x4d420f8447094e 0x162c2a7804d0b46) (w 0x132c285814f0c9e 0x2942dd85f70b72 0x117a085c3c906f2 0x18bc2ac85eb0d2e))) (q (q (w 0x42c21686890bb6 0xca43d986890626 0x12c053842d01aa 0xf3420b80c90726) (w 0x142206ac0c9070e 0xb640f6410b879a 0x4ee075864a826b 0x5c209869302dd)) (q (w 0x5bc46f813a82df 0x19bc1b38037018e 0x183c00b80c506ca 0x10b4045804b014a) (w 0x1be41d583af014e 0x35406483c9079a 0x49c0ed88de8277 0x2084063881a82df)))) (q (q (q (w 0x3ac36c85cc836b 0x6d409385c503d2 0x16ec31a84df0d8a 0x29400180c5026a) (w 0x1be41d583af0116 0x4ec06a83c9079a 0x4d602580a70192 0xf241e682230df1)) (q (w 0x4d4053813b8192 0x35409d413581aa 0xe43a1413b814e 0x1ce41b3864b01ce) (w 0xebc1d581350276 0x12c04580a50df2 0x32406a83cd0792 0x15c38a864c826b))) (q (q (w 0x8642dd85b9009a 0x192c2858283004e 0x126c151404d8996 0x17ec01c83090eee) (w 0x134362836506ce 0xe241e480a5082e 0x12c06483cd026a 0xd9c18981968097)) (q (w 0x354052804b06f2 0x1912025c0c9079a 0x32409a83890c4a 0x23ac16a404b8096) (w 0xce31e831f0066 0x3241e6804b06c9 0xce31280328097 0x12c06a80a70215)))))) (q (q (q (q (q (w 0xe7c1a7404b8192 0x10447f811a809b 0x29e04d81148083 0xe9403e85310709) (w 0x16416d88c70752 0x8da064c64b0052 0x21541ac8585074e 0x216c05040d58afe)) (q (w 0x1d22085c14504ee 0x12c481413584a2 0x1f9c21b413b8e3a 0x6d60df87ba832f) (w 0x4ec17483b70eb1 0x76e175861c836f 0x51a0f4c38d0b11 0x42e08581f38ba6))) (q (q (w 0x1b7a0fbc3910b11 0x23e43cc420d8822 0xae40f988f08447 0x78a0f9c631056e) (w 0x4cc3a4422d8402 0x174437413383fe 0x1fac3e48146846f 0x2212ec1ad1106)) (q (w 0xe2c04b4273872e 0x103c1d586ae812f 0xa464a9812484ff 0x964440802900f5) (w 0x1ee276850b09f2 0x1f8a14cc4510f59 0x1732154c2a50e8a 0xb52168c59f0cd6)))) (q (q (q (w 0xc3439a4309868a 0x1d04139431985aa 0x12dc303427387a2 0xf4218fc74105de) (w 0xc3618683190712 0x109c3828707028d 0x5dc0bd806c8633 0x1f1a036c1470532)) (q (w 0x111c25888df0dce 0x50c25784fb093e 0x11b41a5831900da 0x144411784630b76) (w 0xc940d781a90362 0xd14003868f0062 0x70a036c427061a 0x1b40048273072e))) (q (q (w 0x154266406d863e 0x77403d405b80b6 0x2cc265874900ae 0x5de46c812480f7) (w 0x9720bdc871115d 0x1c420d4c4f901ce 0xbbc35a41c38c4a 0x4ea0eec31f002e)) (q (w 0x69c37b427387c6 0xdc34a42998572 0xbbe0d88781084e 0xb2416381730429) (w 0x1a92163c51d09c2 0x2e4357430d8426 0x2dc113844a8633 0xcd605c83d0863f))))) (q (q (q (q (w 0x1b0a19dc3970da9 0x19dc2dd41f383e6 0x13602687fa867f 0x17f214cc1450531) (w 0x1e94371437390d2 0x17c2dd43858276 0xca6194835e80bf 0x1b9c42789470d65)) (q (w 0x1e7c103438b91be 0xe2e1c58328840f 0xe2e1c580fd0651 0xca61c581030651) (w 0x2221c5c39307f5 0x7040cc40898af2 0x66618b884108b2 0x1dac113841d0c75))) (q (q (w 0x218420e8196872f 0xb41454197835e 0x93c325439d8512 0x109c1d9424f8a1e) (w 0xa043ad80e48743 0xeb613e80de8747 0x23721d7c4ad0941 0x8e432143b3835e)) (q (w 0xf0623a85ba8473 0x90a1e4c2010c89 0x4fa121c0bd003e 0x2621f3c473117e) (w 0xc9422640998b36 0xf4c3d283d487eb 0x1c41a68068881f 0x49c471860880e3)))) (q (q (q (w 0x1754322801f11be 0x51c1738184882f 0x1ac022804305aa 0x90c06e80e3013a) (w 0x191405e801f082e 0x61609385d511be 0x1752173c47706a5 0x71a1a9c645003e)) (q (w 0x105e0f581ed02fe 0x71c10b86230bd5 0x105c0f7817f112e 0xb54255801b00e2) (w 0x37404e861f07a6 0xda4093824301c6 0x191446f8353030a 0x17541f185d5017a))) (q (q (w 0xe5407c83f88037 0x1c440a800880e3 0x143a038c8df0036 0x4dc01d40bd8242) (w 0x84c32288df007a 0xee00d80090b9a 0x171405f864900d5 0x8c01e81270076)) (q (w 0x8bc32285d50ea6 0x2407e80710652 0x135201dc8df0036 0x2e404a87530c12) (w 0x1754038840d0076 0xaea01dc64511be 0xf4063811b0136 0x1c41f983ce80e3))))))) (q (q (q (q (q (q (w 0x8c035806905fe 0xc8c413860905aa 0x237c2ea8127007a 0x8c34e40dd8c8a) (w 0x42209bc40d0ea6 0x1b5409b81190476 0x3740048095072a 0x237c2ea801b024e)) (q (w 0x3e400440dd8c8a 0x237c01d80dd01fa 0x18941b1403b8036 0x1d94160851e81bb) (w 0x14ac329811e81fb 0x1af41cf41199002 0x47e1698349069a 0x199c04e80c70011))) (q (q (w 0x49c08f82d504fe 0x2fc32288df0036 0xb4c1ba41378baa 0x1b409b808f073e) (w 0x17341b481190bd6 0xb5c2eb803b0bc6 0x2fc17f801b05e6 0x4661e383790baa)) (q (w 0xec2f183690cc1 0x20a09bc2d70bae 0x10f4133871f0436 0x4dc2f5806d0cc6) (w 0x1ac4304834d0696 0x49c05f811907a2 0xbcc01d88df0baa 0x1752041c2ff0036)))) (q (q (q (w 0xd2c1ba411987c6 0x1c40688816826f 0x14541ba8349018e 0xf42ea81270cc6) (w 0x241d0864511be 0x20c09b80b9079a 0xbfc00d82f30076 0x23c1cf40838baa)) (q (w 0x1b41ba82d3023e 0x1754093808307a2 0xbfc00d82f311be 0x17aa041c03b0232) (w 0x178c1b480830cc2 0x20e16b85d70076 0x3f2063c389079d 0xf3c05283ab08f2))) (q (q (w 0x274063812707a6 0x19444a883281fb 0x13dc2f5411f8f7a 0xfc40f1831702da) (w 0x45c1a580e7006a 0x8401180d106ea 0x1754093811f00d2 0x191446f803d0bae)) (q (w 0x178c31a853f11de 0x242ea87370bae 0x1be41bc83d30036 0x20c08c83cf009a) (w 0x2401e80fd0076 0x173432288df0036 0x20c08c87370b8a 0x2e41e9404d8baa))))) (q (q (q (q (w 0x17540418119009a 0x20e1c483ae809b 0x1d942e280bf0759 0xaac0ad82090106) (w 0x3d446f809d024e 0x18242ea862f0a86 0x17342f183710c4a 0x13401d85d50c8a)) (q (w 0x20e15585b2809b 0xf4416a808f11d9 0x3f605c809507ba 0xbc08fc2bb00dd) (w 0x7b41028137807a 0x1cdc1e9816d01a2 0x1c435c803505e6 0x23cc010802300de))) (q (q (w 0xf42ea83e30076 0x191446f801b0012 0x15da038c127009a 0x9fc01083b501b2) (w 0xec401f88f305aa 0x6c0048071111a 0xf8c32288df0076 0x1c6093804d0baa)) (q (w 0xbcc07e83430c05 0xf741e984d505aa 0xf8c03880b9012a 0x49c2ea88df0c8a) (w 0x90408f40718036 0xf4406f808f022a 0x25405c804d024e 0xf7416a804507c6)))) (q (q (q (w 0x3641f084d481b3 0x237c32280950172 0x8fc181871e81b3 0x171405f873704fa) (w 0xd3c06c85cd0eca 0x3d4038803b0276 0xec2e682ab0bc6 0x23cc06883d081fb)) (q (w 0x4da068c09d073e 0x27406f802f0482 0x49c05f83d1073e 0x191446f804d0076) (w 0x3f400d80d90012 0x39c1528764826f 0x49c0688117005e 0xf42e6804d0076))) (q (q (w 0x237c00d80d90012 0x4dc2e280fd0c8a 0x31e1e580c681a3 0x37c06382e705a9) (w 0x7340a382470482 0x1bc3c080210046 0x5bc017803500d6 0xec0268127022e)) (q (w 0x364004803d00e2 0x3f432288df0036 0x49c08f402f81a2 0x364004803d009a) (w 0xbc04d86450036 0x73c3ec407191be 0x84011814705aa 0x274038806b00de)))))) (q (q (q (q (q (w 0xf407e802f0136 0x49c46f86450012 0x364026803b0036 0x23ca017c5d507c6) (w 0x1d4c00480230ede 0xe4c1c586cd0632 0x175400d812701fe 0xee017864511be)) (q (w 0x70c01e834f0235 0x136017812701f6 0x191c07b80950675 0x1754017801b0012) (w 0x3ec151406f91be 0xbc03781b111be 0x191437488de80e3 0x2941778098818f))) (q (q (w 0x220c03585bb0c92 0x824063832505aa 0xadc0a3802100e2 0x1754093804d0572) (w 0x6c4322803d0076 0x1bc07d86eb0b8a 0x214a026c02f11be 0x4541a782b90656)) (q (w 0x6c4026809d0e72 0x3ec01d85d5024e 0x237c037803d005e 0x249c017404d8c8a) (w 0x191446f806f007a 0x26c15b811480e3 0x2743128886818f 0x19e4035817f1282)))) (q (q (q (w 0x6ac2dd81470042 0x191401e80c7034a 0x175446f806f01f6 0x2502068c127005e) (w 0xcbc0bf8625013a 0x1a6010806b00d2 0x27401982e105a9 0x46c08a8041069e)) (q (w 0x1c403481470572 0xf402680c701a2 0x49c01d806f01f6 0x191446f85d5005e) (w 0x2407d82f88067 0x49c02182b90caa 0x237c2ea802f0036 0x1d0c019403b8c8a))) (q (q (w 0xbc46f80fb000e 0xcc05f82788067 0x1754322803b028e 0x3ec0638119024e) (w 0x49c01785d511be 0x7bc1b486228067 0x6c433c85eb00d6 0x31c0a380210066)) (q (w 0x1754017812701f6 0xce01d864511be 0x84343817f00e5 0x2540638117028e) (w 0xcc00480f70172 0x1754017801b024e 0xce01d864511be 0xb540a3821f012d))))) (q (q (q (q (w 0x2e404a84d50042 0x24304869d01ee 0xec019803d008a 0x49c2ea88df0c8a) (w 0xe6a00dc02f0036 0xbe00d812700c6 0xc33882ed0f81 0x63412682888067)) (q (w 0xb0402d84d10e9a 0xee280826d04d6 0x1842020c0ef0c95 0x962007c00f0022) (w 0x67c2dd40438426 0x1363f585ba808b 0x123202dc7af0b75 0x144c12c80698412))) (q (q (w 0x1a41d4406b829e 0x16ec07f825c80df 0x1ce0d485ba80e3 0x1e6204bc25d0b75) (w 0x16ea05cc2230572 0xaac47a40bf8f86 0x34630d85ba818f 0x58c3218239082d)) (q (w 0x3be30285e281b3 0x10a07bc2bf0d6d 0x3dc3ae40438166 0x150c30685170e96) (w 0x3cc2e140f78c5e 0x3bc27c40f38b92 0x178431a84df0b8a 0x45e15580d481fb)))) (q (q (q (w 0x45c2e441198bd6 0xa3c15641178b7a 0x109426b854a8237 0x1e041a28330823f) (w 0x1604104818b0dfe 0x294279413782b6 0x234395815a82db 0x5b430084e90a86)) (q (w 0x1782046c0f50556 0x5b605280b300da 0x51a0b7c51d0591 0x1c195862b0e66) (w 0xb6432c4185884e 0x234477419f85d2 0x132c28e80c6811b 0x69606c85ba818f))) (q (q (w 0xf449f88c9014d 0x196406c87bd006a 0xd60b181eb0372 0xabc0fd81fd01d9) (w 0x1b6a06cc5c5014f 0xcf41d040ed81ce 0x6a621386c9071a 0x18a0e1c2e31229)) (q (w 0xe40dc4063803e 0x5ec00440398cb2 0x3642eb41b982c6 0x31c2e640d98b9a) (w 0x73e20a85e2818f 0x78e2ad873b0011 0x9c18985730001 0xd540eb850906ce)))))))))) (q (q (q (q (q (w 0x17e05d805e804f 0x105a091c1230191 0x5844028265043a 0x87439840c38186) (w 0x8162a3835883d7 0xfa409142178556 0x99410e87088247 0x544264421b84c6)) (q (w 0x54642a85eb07de 0x178a031c0630011 0x2362e685d7011a 0x362111c1fd0595) (w 0x9b4111408d811a 0x30606086aa81b3 0x3ae073810901d5 0x4263de889f0ead))) (q (q (w 0x88e23a8863028d 0x85e07782170b99 0x14c05881bd0eb9 0x183426581290a2e) (w 0x175c2f180ef0b8a 0xff2058c2170b9a 0x6441241298dc2 0x240b387ad0d6a)) (q (w 0x1dac38381cb065a 0x1e220b3c4270e0a 0x163c14541bd84f6 0xfec10484a501ce) (w 0x8f20e5c4a3093a 0x8be2f5874b0906 0x1742dd81e31152 0x173421585d70162)))) (q (q (q (w 0xd6a0f1c0c70bd2 0x524189843508fe 0x24380817b07fe 0x8e60f788a90ffe) (w 0xc541be84490811 0x176c3bc86a90862 0x39c07482390bd6 0x1d2c3ae820504d2)) (q (w 0xb6c02e85bb0556 0x153c2ac81e30bc2 0x18d42c5862f0a5a 0x10ac30685170afa) (w 0x2c41f480c70bd2 0x243a063c5d70b9a 0xdac16684090466 0x16ea074c3a706da))) (q (q (w 0x1ab40f785050bba 0x137435484c501d2 0x146428d850d0ca2 0x207415588f50a2e) (w 0x17341f481670bd6 0xfd432d40e98bae 0x1e341d983f70822 0xe4c06180090e32)) (q (w 0xb1c12f882a8187 0x9a40f781fb0aae 0x131433d86ef0b06 0x94c0e584a50802) (w 0x30c214881d0ece 0x11ac06083930496 0x3a449d85cd0556 0x2433f81188187))))) (q (w 0xe5c132821b02c2 0x13c2d6859f04fa 0x153c05280a90b76 0xb6c2c580c900ba) (w 0x3a42f480c30bc2 0xfa42e685d7018e 0xa98162 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2877899250978227568646),(7,63229100089351),(13,1761313),(18,896308694488260742),(19,4746623651680836168893726309089286),(23,65894242384129611611045921),(25,8634116677870652891271),(26,4746655840237035087323690811236497),(28,70730683757550851753107622),(29,8783060808604306422306838868664338),(31,936862535705043083),(32,50029926727699),(33,11437499287489785290790),(34,102815948431406),(35,13893034119),(37,14161666199),(38,102815948292142),(45,127006881947694),(47,6863013038273462165550),(49,527426233476203905599208038538),(52,6644457523),(53,7261870192064704909931283600498710),(54,1058472920454709362),(55,445904196563525654),(56,1058466321505951790),(57,86446866914381592246206496),(61,34457595853725325345546272),(63,1237139),(65,58827831894042),(68,8338914727844826472562),(70,1040451374515961888),(72,950359589014364275),(75,129205166882862),(76,8486321959278500765718),(80,102816686727334),(81,534854176828936409132123234440),(83,43434669170720),(84,113262181408800),(86,12766687180113188610067),(87,11437373171306787553299),(92,6899870505871676227698),(94,32989308665889),(95,1058472918575366190),(96,8486470661088258187378),(101,103371201177185291808202822),(104,11806974655894640771104),(106,62679343923232),(108,175925551767584),(110,116562125734033),(112,12482633760),(117,66498963696989239449387035),(118,129207314800667),(119,14631256091),(121,70730204047590304023961654),(123,4243228550952982528032),(126,981902378994679840),(130,71032472535644281364340850),(132,824257699600539787),(133,102816619528327),(134,102815948218414),(137,121508719665298),(139,8633913996089970049056),(140,128650511343648),(141,4206344096393365741620),(143,4206335084793312657414),(145,66192894945468348769763355),(146,157232310468630),(148,1058470171944501402),(149,824242854582960266),(150,393245),(151,10201727009),(152,71032730763038616022532234),(153,458769),(154,247724370401951767),(155,3501536899980256258043176708897220837469806618),(157,127008090284239),(158,1657522581810946093),(159,222104838832168),(165,31131758528153741401669642),(168,114860718775951298902065178),(173,172629432950834),(175,1040455772226789511),(180,8523413684433464967302),(181,3758481440),(182,1058472913675935767),(183,238048294338592),(186,1612345298024603689),(187,14943150779229098213398),(189,6863017558367844589683),(190,128105185665196),(193,8338910223695779127410),(194,4766938251050645703121184612245618),(195,10402136086),(200,98416425255046),(203,13208927198905067429958),(204,60149737269758787654810196241998233606),(206,10994750418568285085706),(207,70730683825120790692946095),(210,127005875159086),(212,71032915284526946693070962),(218,32038784983802034270830602),(219,15503909071),(220,571984519989683841333472575603),(222,837770147750289523),(225,1040445326933696657),(226,8670987648569691291822),(227,98967926169768),(228,1058466322848080019),(231,1053962173397303322),(232,111225160360664306899353644),(233,129207784415402),(234,1941645),(236,6369444173129812637842476311650351),(237,977399330868158599),(238,1058472920454586482),(240,166029410254886),(242,517946396431958042),(243,96768433111086),(244,124259512524914),(245,824258247879999602),(249,842273747042017394),(250,25841274978329),(251,124259109331058),(259,56221802917644587175641203),(262,70730241076238675053478044),(266,6368958884011645846577117779017768),(267,119859251175456),(268,1035930730847658123),(270,100617462112370),(272,102816485367922),(273,1058446529827037329),(274,102816619585650),(275,100617327632498),(276,102816350888050),(278,788225053955506321),(279,1053905541635989536),(283,1035941176207073319),(286,63229100089386),(292,9002857884217955819673),(295,2213875032562933694490),(297,1017933926738837618),(298,11437499272096421175318),(301,102816619053134),(313,127008023109785),(322,7505387856700126030729720984199195),(323,7416419864085382987921),(326,1558361475654434842),(327,513469735107985457),(328,2213875024315052933142),(329,208922913701948),(332,8670811987840976789619),(339,1058470171138973835),(340,842269346579234877),(342,481917599413076016),(346,175925014822941),(349,103916332548273),(354,199025228603434),(358,4317051569790144544820),(360,1523856),(364,1053962173465280683),(366,1040432681274490926),(367,12027736552154121953286),(370,1040449725651321031),(375,1058472918575571058),(376,8523413693231168536710),(384,121510599196879),(387,1058466323519627465),(388,1058470171474722986),(389,65289705903524282327285908),(390,63225878470698),(391,455612715245090992391564951686),(392,102816753819802),(398,85216178167850),(399,100615582802034),(404,14698537099),(409,8634062630277010899082),(410,972895731106128019),(411,986403230916870298),(412,1630361895557537869),(415,11140472878),(416,73753035258635561605455986),(419,12684451932),(424,102816485187731),(431,120410416431258),(439,3099417838839076028432),(441,981884784795123772),(443,7896138809287613046923),(448,579425459663930110100767072390),(450,69823509831548701609443443),(453,990912328974418034),(454,120410819158130),(456,117112149532786),(457,120410953375858),(460,120410684416114),(462,1414163272303001611),(464,71032915243979706371031154),(465,7527032778381721763976),(468,47834259308566),(475,13893214406),(476,1392689),(477,73752592536779443454320793),(478,986406526162886770),(479,981902930159935603),(480,129204227285038),(481,12148154512),(482,127008760848519),(484,97318524526625),(495,1098981675721973874),(499,490920949840150546),(501,1558296054712647754),(502,12765664863547799822362),(504,1558295504352788506),(515,126037084249175721389563930),(516,3431499767861029175324),(519,8043748798918967836787),(521,6899902034917157068915),(523,101716906598566),(524,1540294300318351379),(525,3357699279667998572614),(531,129208120270962),(533,15436898419),(534,15705333875),(537,8634112156672665083962),(549,100617260572822),(551,127008761307337),(577,401451),(580,6936818041062712983666),(581,30239724142617),(585,63779392602162),(587,134705409581170),(589,124808731189362),(591,134155586650226),(592,134154512908402),(593,124258908258418),(598,16443416690),(599,16443154546),(608,4243161012352003268634),(609,517964540790104090),(613,432),(614,213856219643910),(615,1035945575932575878),(616,213308745809960),(617,34456525915544702910005266),(619,224851335921670),(620,224853617901608),(621,3449143),(623,3514655),(624,3547451),(625,3948017612972844769340),(626,71032952232058840738758770),(627,3383583),(629,103366643826827),(630,3547423),(631,6368939076971017257972522568499240),(632,3186987),(634,3318087),(636,1288077325875019802),(639,3481903),(640,3547439),(641,175925820325936),(643,3357541632787702046726),(644,1053962173465280650),(645,3547447),(647,32989308665882),(649,108202661326189092844003375),(654,3547457),(656,128657491869738),(657,176473763954710),(658,3357699280217754402888),(659,1058466873409683661),(660,48384350666807),(663,1040449725651345608),(665,963870386218524806),(666,3514711),(667,96768768712843),(669,199018786078794),(671,3514715),(674,114363101438023),(678,118211392749703),(679,3449191),(680,3481959),(682,8670987648019868516524),(684,3416427),(686,3481963),(687,842266599142613106),(689,3948067152569081397327),(690,1017933926738862194),(692,6125438744705404038538038238920710),(693,26391433527334),(694,3449203),(696,986406529787338887),(697,50032745381907),(698,1687696),(700,1017931725836279922),(701,114861309292490270379434082),(703,7785504828),(704,32989308600346),(706,4026925088),(708,124259109847154),(709,420),(710,424),(712,126455515504777),(714,1053944578527281198),(717,126456051392551),(724,117659959230487),(736,8486186851289478258711),(746,1245217),(749,128658296430691),(750,202317320814639),(751,981902378725490711),(758,70730241089747271422132338),(760,986407080079966322),(761,14832836817),(762,100617461899411),(764,175933269442592),(767,3221487645),(773,1035947773545725979),(774,413),(776,517972787932479526),(777,12765664862997775466555),(779,118211393175687),(780,990912328974811250),(782,119311240388806),(784,8633918497494601515146),(786,116562259992721),(787,828762947018973298),(788,129205167055014),(790,11142297321521979711530),(791,416),(792,846779546565165170),(793,175925618925600),(794,428),(796,986391134678147211),(802,1179681),(803,842271545871089778),(805,2147696662),(806,6287829244992428595538186706436102),(808,3416445),(809,3416411),(811,119311441510457),(812,127005875364010),(814,990895282450432033),(815,12683968544),(818,8670987641972487217325),(820,842274297670213779),(821,483345),(822,14631010397),(823,14295900304),(824,127007553347719),(826,120410080493651),(830,8486484158686758821927),(832,17833685210871661313736710),(833,164380478373928),(836,1040455773166624934),(837,1612398074918617126),(840,129207314800838),(842,1058470169796755610),(844,986406529451647123),(847,12685009069),(848,11745444009),(850,3959832618),(851,1058466323049865370),(860,114363102093451),(861,129204361674891),(863,4026794001),(864,842273746773524594),(865,842273747041992818),(867,63779392733266),(868,1017933926604423282),(869,1058466322915647686),(870,120410617782426),(872,1017928977057505394),(873,124807925784691),(875,202324166148144),(877,129207314800794),(882,3959808032),(883,12483526717),(886,1035925232752582790),(888,1035927981262946350),(889,118761685926023),(890,202325843836975),(893,124259244089458),(894,129207784661199),(895,8338910223695174844530),(897,9003029041347177382002),(898,127008761110697),(899,124257096343666),(901,8560329705974532849870),(902,1040455772629491847),(907,1396163716999209010),(909,986399381619105906),(912,6899897520321339637874),(913,1058472919716937842),(914,517972787932512298),(916,124257364779122),(918,8670956116774760177821),(919,71032915275520298536501362),(926,127008761258150),(927,4026916896),(930,6936818041062914310258),(931,96767426256942),(933,3959816224),(935,579422134970316159343226077299),(936,8634112154473641828406),(937,121510733349021),(938,134155989352537),(940,14564384972),(941,14564294809),(942,175925820325920),(943,113261911916591),(944,986407080079450226),(945,18438258805648117498970122),(946,517946946456313882),(947,1099002568590942322),(948,115461271756914),(949,1017933924591100018),(950,130306826453197),(952,986406526230118514),(953,8670956105778502721650),(954,129207314809039),(956,1630431723404550218),(957,1540279456911474743),(958,13893156939),(959,1017933924859535474),(960,1058472919582457970),(961,986399382491603098),(962,70730646931632093517660294),(963,1058472917770510450),(965,8670956105778502656114),(968,129206509478033),(969,1058460275534569670),(970,124255217016946),(971,1058448728715903022),(972,6936818041063652671602),(973,127007486197895),(974,990912328840200339),(976,1044962121035858055),(977,115461137514610),(979,68312352552529565769334898),(981,1040449725315375251),(984,202317321011248),(985,116009685147786),(986,8375664079363223412871),(987,1103484175300837491),(990,98967926202513),(991,517973337956999210),(994,222657211752454),(996,102816485294234),(998,1035927981598785670),(999,109413152407687),(1000,1058466873409659027),(1002,71032730812578762820239498),(1007,846779546028318867),(1008,1040448076048335047),(1012,824256600088977543),(1019,121509928059024),(1020,8707921672960638042284),(1026,968374537145409671),(1028,96768768680071),(1029,127005338452103),(1031,7969961829223346929810),(1032,127005405601927),(1033,788223404620783751),(1035,96766419599393),(1036,343),(1038,1917037),(1039,990912328639144093),(1041,127008761045161),(1050,7527086821577518686344),(1051,8671010147324763955334),(1052,1053967119656853683),(1053,129207314800841),(1054,129207784276138),(1055,1058472370632253579),(1059,842273747646120104),(1064,1058466323049701515),(1066,7181402172),(1070,102814740209757),(1071,846779546565165203),(1073,100617059377297),(1074,1040432681274720431),(1075,114363102224523),(1082,119860592730187),(1083,1040451924674601105),(1088,1396163716999208998),(1090,129207314800711),(1091,1687599),(1093,175925887361056),(1101,12416549017),(1105,11812552750),(1106,129207784399023),(1107,747805852612901954708832616486),(1112,842273747645841542),(1115,8634058125025498710151),(1118,4026990640),(1119,27179474962),(1123,463919145969901590),(1127,11812519982),(1129,1747427995192492072),(1131,1040455773166362759),(1133,127005875372078),(1135,1277985),(1144,102814874558598),(1147,128656685768782),(1149,7859141725703172726934),(1152,8080516178031825715357),(1158,986402131471908998),(1163,55616380669045303061651592),(1165,569517102945257196904988704902),(1172,990912328303599755),(1173,202317388120111),(1177,126039150752886889338339354),(1179,175925887434799),(1182,842269349062525062),(1183,117657945956491),(1190,8671005645374336917638),(1191,12765664862997775466522),(1197,7248511035),(1198,63225878470689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561602,get4 s2561602 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561602 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb92058c6bf0001 0x30e1e883d3070e 0x31e09d83db0a5d 0x128a064c2f705a9) (w 0x31a074c04b0322 0x187407140c7877e 0x5a400b801311f6 0x2141854013888a)) (q (w 0x70c35386cb025e 0x1d4c07c82e3060e 0x5e0e48327024e 0x9a425187b301c5) (w 0x52412c82570412 0x1cbc16a873d0046 0x216213832d0642 0x3e61b387cf0f99))) (q (q (w 0xbd2097c885086d 0x20ec34882d5020a 0x53c02b864c820b 0x13b428581250052) (w 0x59e1ca83348277 0x47c05a806b0751 0xb6c2898055015e 0x132c2858457029e)) (q (w 0x125202ac58b0a9e 0x5542dd406b8842 0x47e0d785ba815f 0x16ea0aac1a30b75) (w 0x5842dd4191835a 0x5960b285ba82c3 0x6ca0abc1570b75 0x7b42dd41a383ae)))) (q (q (q (w 0x6ae0d585ba835b 0x16ea0b1c1630b75 0x80c2dd415982b2 0x6ce10085ba835f) (w 0x16ea0d0c1a10b75 0x1a7c2dd41c98cca 0x78e35d85ba8397 0x16ea0f6c6a10b75)) (q (w 0x104c2dd42018f6a 0x5a60eb81688407 0x16ea102c8130b75 0x18a42dd421b8fd2) (w 0x8e640285ba8467 0x16ea11dc6590b75 0x1f7c2dd423f9012 0x90e0eb87f88483))) (q (q (w 0x16ea12bc7870b75 0x75c0e2425d90c6 0x97e0eb86ec838b 0x16ea133c1d70b21) (w 0x1e642dd42798e8a 0xa2e41185ba84ff 0x16ea157c1d70c41 0x20442dd42bf91ae)) (q (w 0xa9e15385ba858f 0x16ea165c80b0b75 0xddc2dd42e18c72 0xb9643285ba85c7) (w 0x16ea173c8370b75 0x22942dd42198432 0x4c60eb813085e7 0x16ea17ac93d0b75))))) (q (q (q (q (w 0x1c342dd417d82fa 0xbe63de85ba85ef 0x16ea17fc5370b75 0x2e42dd43038912) (w 0x8b611685ba8173 0x16ea183c94d0b75 0x81c2dd42a98552 0xc2e20b85ba840f)) (q (w 0x16ea18ac3c90b75 0x88c2dd4197832e 0x6f60de85ba8447 0x16ea013c0270b75) (w 0x6e42dd40398072 0x3e607c85ba8373 0x16ea0cfc19f0b75 0xd42dd41098212))) (q (q (w 0x4e0eb8012806b 0x17820ebc01b0bc1 0x1e44082431987da 0x107409741058c8a) (w 0x18b401581b4825f 0x1cfc06c826b0b9e 0x183428b816b03f2 0x3da0dac4cb0a02)) (q (w 0xc8e2e680f788ae 0x115c19186e50369 0x178c07a84c0836b 0x100432e432583ae) (w 0x74c23681d512b6 0x1d940c580e708ca 0x173410982ab0d4a 0x1aa0dac1b50856)))) (q (q (q (w 0x1334035c54b0706 0x93a0e9c4d909a2 0x145c155875d01da 0x4421a40ed8c1a) (w 0xa3c000847d03ab 0x93c014860b0d7e 0xaac3a5858b0a9e 0x183428b875d04d6)) (q (w 0x9ac277824d0422 0xaac3a5875d02e6 0x6d422b835501da 0x138430685170b9a) (w 0x7542ec40ed8996 0xa3c053800108fa 0x1d2c2c5854f0cd6 0x1d7412780f104d6))) (q (q (w 0x934155860d0a2e 0x138413584ef0422 0x1d743a581730996 0x115c155860d0a2e) (w 0x3842e681b501da 0x3c600d810481db 0x54c008806f086d 0x1604108802b0002)) (q (w 0x138405980ef02b6 0xaac2c5854f0996 0x173432285e300c2 0x3c41aa81d70bd2) (w 0x322000c1b501da 0x11c420084090a4e 0x129425684c5098e 0x82405e402b87d2)))))) (q (q (q (q (q (w 0xde41d2802b0942 0xaac05985290752 0x237c087860d0afa 0x75c2eb85e905b6) (w 0x14e422483d88057 0xdec02984d70862 0x14a41d4805900d2 0x178c059815b015a)) (q (w 0x175c06782db0056 0x6d42f485cd0baa 0x132c27080ed03ae 0x153c31a853f0a6a) (w 0x712000c0010b16 0x15c340402b825e 0x56c0c9818d04da 0x178c15581e1126e))) (q (q (w 0x53c02a85d70056 0x75c0da85e90b9a 0x1404306851701da 0x162c2a784cb09c2) (w 0x7c41a40018002 0x5e00b87d08057 0x142c27081d90a05 0x96202ac2ab0a3a)) (q (w 0x74a034c0b5029a 0x154265406f831a 0x2d63ea8780815b 0x23205ec179028d) (w 0x1732046c001018e 0x31e41e818b061a 0x79424a80e70ce9 0x17342c5856d0426)))) (q (q (q (w 0x32620e818b08c2 0xde425d8439079d 0x124424a8269094a 0x142c20e821304aa) (w 0x17342c5856d0996 0x1d6406180a5018e 0x257419140c38002 0x68c23440cf8b9a)) (q (w 0x152076c329064e 0xe0c37285d70076 0x10742e68213092a 0x162c2b684cb09c2) (w 0x178406380cf01da 0x33e00b88de80ab 0x15623d80c300a9 0xc8406380c908d1))) (q (q (w 0x84c2e640c380aa 0xde42c5856d092a 0x31c20e80c30eda 0xc9407b405580aa) (w 0x173202ac0550b9a 0x23407e40c3864a 0xe74037408d8496 0xb04135826d0512)) (q (w 0x13842b68069015a 0x75c265858b0a16 0x30c04640698426 0x38403485cc80df) (w 0x4217845700aa 0x173437280f680ab 0x1e6c067800880d3 0x403483270652))))) (q (q (q (q (w 0x1c5c0b888d2811b 0x115c0cd84f10086 0x1aa021c21303ae 0x9ac136803b09b2) (w 0x13842b68043126e 0x143c01685170a16 0x1a9430684cb0b16 0x173410985d70556)) (q (w 0x1540dd842f08ae 0x234000806903ae 0x72416a402d80de 0x3a403681f70f4e) (w 0x95c17b82a70012 0xee213844f0dfa 0x401685cd0dca 0x173405385d68087))) (q (q (w 0x4c416a40438086 0x90a003c00703ee 0xe6c0a282d308f6 0x1c1d086ff0456) (w 0x109c37e844f0076 0x4a40c5831c80ab 0x109c0d480850f02 0xb400d8055024e)) (q (w 0x132c285824b0002 0x3bc09b40698086 0x132c27080690bc6 0x19142ea816d0556) (w 0xb400d8055084e 0x10c2e6824b0002 0x12c3ac83ce8003 0xb62a682eb0ae2)))) (q (q (q (w 0x1d8a021c3e302cd 0x120c35240558562 0x1a62e682130e96 0x12a415682c30e2d) (w 0x132c28581d70afe 0x42f582130556 0x742034c0690b9a 0x15a2035c46f0566)) (q (w 0x15840e8406d8156 0x1cfc306826b0566 0xeea037c1f902d6 0x12b420583e5071a) (w 0x1a408c408590ee 0x1c5a046c0010b9a 0x207408d826b0416 0x75c2f584cb0a16))) (q (q (w 0x23400080690b9a 0x63c0f8862c8003 0x2360b287a080d3 0x85a053c0010b89) (w 0x2b621580a70dfa 0x18d429f8285129d 0x18bc2ac858b0ada 0x7bc36b40c386fe)) (q (w 0x62c18988a306c6 0x10cc237823d0a76 0x18342b085d10b9e 0x17a2063c62f0ab2) (w 0x2b605680c7045e 0x7ec1dc818b0429 0xaac3a5875d03fa 0x1834265851709c2))))))) (q (q (q (q (q (q (w 0x2b605685cd0002 0x31e194876b0011 0x47c0e382770371 0x58c0de823b119e) (w 0x32605680a7008e 0x19403383e501c9 0x81c312827d013e 0x684433893f038e)) (q (w 0x69411d8595119e 0x58c2168689037a 0x19e05680a70192 0x2b4033803b022d) (w 0x1e8c172409f8002 0xca400482270732 0x1b9c14840c9808e 0x34c06b80eb023a))) (q (q (w 0xa2c3fb84970682 0x51c17c82bb02fa 0x24fc13e82e5043a 0x62c0d082e30062) (w 0x165401c80a50096 0x17340d2823b119e 0x58c01d80c9033e 0xc603380ad013e)) (q (w 0x175400485f50445 0x6c41f80470c8a 0xe600080310b8a 0x228c2fa8315028d) (w 0x1c942f1818b121a 0x107c26783130186 0x11c00d85d50bd2 0xe04284403b83ae)))) (q (q (q (w 0x51c18a82ff1146 0x97401d80c70e0e 0xe42f584290c8a 0x171402385cd0036) (w 0xb9a01cc0010062 0x19142ea822304ea 0xd446f403b808e 0xec00d81270c8a)) (q (w 0xc401c80010b8a 0xd61b485448063 0xe62e686e50061 0x246c312879305a9) (w 0x245c04a88fb0046 0x11c41f8009016e 0x191446f801b024e 0x22011c5d504fa))) (q (q (w 0x237c0238329002e 0x1b1a00bc0a70046 0x12f41898467083a 0x6340e8861308da) (w 0x194c2b0820f0316 0x143c2c084c3117a 0x3bc0fc862f0c1a 0xaac1bf842f0062)) (q (w 0x17340eb80170bc6 0xee01c80a70046 0x113c00381850011 0x5c01d84270e0a) (w 0x29c02380310046 0x1aa003c0390036 0xfc3f04017846a 0x372011c62506ca))))) (q (q (q (q (w 0xca400480b711f6 0x9f43228127008e 0x3d4041403b8baa 0x17ac2e680310bc6) (w 0xb1401d403f800e 0x237c3178559007e 0x1c2f58195014e 0x1e01c85cd0062)) (q (w 0xc2a018c0a70152 0xb6c0cb403984ee 0xc2201dc1d70bd2 0x51c47d828702aa) (w 0x2405b80950bea 0x237c2eb81270076 0x1c2c6855104fa 0x171402f81bd0856))) (q (q (w 0xee01885d50002 0x2943db8755118d 0x994130817b088e 0x184420f81490862) (w 0x175413e803b0bd6 0x16342a885d705b6 0x171400381d70bd2 0x99201dc0010062)) (q (w 0x2201fc0bb02c2 0x9f401f831f032e 0x1c1c084405f8baa 0x175413e803f0012) (w 0x16342a8805f0852 0x17a40eb85d705b6 0xc400085c5000e 0x175413e803b0c4e)))) (q (q (q (w 0xee00080310b8a 0xea02fc007110d 0xee00385d700ba 0x240a381e31071) (w 0xbc418a81af016e 0x236c16e82e5007e 0xec00d800702c6 0x17142ea827d05a2)) (q (w 0x602f80010062 0xc1c00040078506 0xee04b80008063 0x7bc01fc5ff0b6d) (w 0xec45180ff00bf 0x237a033c0010322 0x19e000806700e2 0x1ae2f4881d0f7d))) (q (q (w 0xa8c10180910665 0x17aa038c0010f92 0x62c033806b80d6 0x24610f80008107) (w 0x204ac2210001 0x69c0004097856e 0x29e0d88000813f 0x2054c1910001)) (q (w 0x40c00040ad8c8e 0x30e08080008177 0x2063c0ff0001 0x3ec00040c9852e) (w 0x34e14d8000819f 0x206bc29f0001 0xa7400040e18542 0x3a6151800081cb)))))) (q (q (q (q (q (w 0x2075c2250001 0x6ac0004045808a 0x3be114800081db 0x2078c2b90001) (w 0x19a400040f5852a 0x3ee368800081ef 0x207ec4eb0001 0x1c6c00040ff8d82)) (q (w 0x40e10080008203 0x2082c55f0001 0x1ca400041098d2a 0x45e1ef8000821f) (w 0x208cc2330001 0x207c000404d809a 0x47618880008237 0x208fc8470001))) (q (q (w 0x18c4000412f90a2 0x4de00388a68263 0x20a2c7690001 0x904000414d90be) (w 0x5561a8800082a7 0x20adc7730001 0x43400041678efe 0x5b64788000821b)) (q (w 0x20b8c9290001 0x9fc000417384f2 0x5ee157800082f3 0x20bec6c30001) (w 0x240400041858f2e 0x63e3908000831b 0x20c8c72d0001 0x96c00040d181a2)))) (q (q (q (w 0x65617080008327 0x134a050c0a10001 0x21740004197800e 0x67e2bc80008337) (w 0x20d0c78b0001 0xbcc00041a38432 0x60e0c18000834b 0x20d3c57b0001)) (q (w 0xbd400041a98f92 0x676003819c8357 0x20d8c3030001 0x22c400040bf817e) (w 0x42e0858000836b 0x205cc0b90001 0x1a6400041b983e6 0x6f615480008377))) (q (q (w 0x203dc00700f5 0xa64000407380e6 0x61778000838b 0x4ea0ccc0070331) (w 0x1c02a413b800e 0x1560f68146800f 0x1dc03c87510929 0x3c402a40778156)) (q (w 0x71e01686f080f3 0x1360d4804d00a9 0x17842e284f901ce 0x71e26584ed038e) (w 0xc4c07c41c98106 0x16dc1dc812c81f3 0x20c0e48071018e 0x107c0d3407180ce))))) (q (q (q (q (w 0x17ac46f85e9018e 0x16342be855d00e2 0x38a038c0670c1a 0x4e405285a90966) (w 0x324063864b093e 0x207422e408381ce 0x15741af83130bd6 0x5fc0c580830b1a)) (q (w 0xb411f8181035e 0x43c0a381670012 0x11403880670852 0x3242f6402d81da) (w 0x6bc11f408384a6 0x175c09184f8825b 0x132c27685c50bd2 0x3b404181238bc2))) (q (q (w 0x1c4033802d0852 0xe8a041c1c7005b 0x4442f88147060a 0x8343ac82d501e2) (w 0x1b3400180c50226 0x35c2f687710716 0x12cc3b040038726 0x7a400180bb015a)) (q (w 0x22412987670aca 0xb403880670852 0x1c404181230106 0x114c0ab81888007) (w 0xc4c08087830012 0x11bc2c6855d08ba 0x31c44d81af0042 0x51c46f85d50c8a)))) (q (q (q (w 0x17ac0c5804501da 0x1d6c071402d821e 0x100405680cd02e2 0x21541408021040a) (w 0x41415280f1028e 0x191406380d701d2 0x43c01688df0baa 0xc093801b0bd6)) (q (w 0xe033842900e2 0x8613d80af0141 0x42c0d5806b0ed5 0x19c214818b008a) (w 0x30c004402d8006 0xca402381b501d2 0x20e0b0822c80e3 0x13c004859f0216))) (q (q (w 0x22607481950186 0x13c0da80830b3d 0x22408f81a70176 0x18342c6857d0aba) (w 0x19c2eb85eb0bb6 0xc01680710042 0x7340b081e6809f 0x1c1c0ca82bd0012)) (q (w 0x13c075876b0262 0x10a4010802d031a 0x1612001c00300ce 0x197c072402d867e) (w 0x19e11e85c6809f 0x1c60c580a90a41 0x20e0cf854d0355 0x34c05688b70359)))))))) (q (q (q (q (q (q (q (w 0x2be02c81988113 0x1bca071c18b01f1 0x20c004804b03b6 0x41a041c6fb033e) (w 0x134044879500f2 0x39c01d4079821e 0xac02a403b824a 0xf0405487910062)) (q (w 0x94434583d28057 0x3442f080a50cae 0x13b42a880730076 0x1074265858d0a3a) (w 0xc62f485c5034a 0xee03580e30ef1 0x2c09f87c509f1 0x6f415982b10bc2))) (q (q (w 0xec03c80d50106 0x17ac21485e30346 0x3642c6855d09da 0xc01884cb0a3a) (w 0x1c06a400b8b8a 0x15cc0cc85db0a42 0x175c43a805300b2 0x14742ae80d90016)) (q (w 0xc42f584cb0b1a 0x2e00185e30b8a 0x175446f802b0c89 0x79a015c00b024e) (w 0x5140a48147035e 0xea42a88379086e 0x69420e842b0b1a 0xac1e085d705b6)))) (q (q (q (w 0x2cc2f480a90c8a 0xae2e2800b03ae 0xbc0a3837f0289 0x64002812d0752) (w 0x14243c282d7002a 0x75c00d81a3021a 0xbec1b58524802b 0xb6c2b188c70836)) (q (w 0x191400a85d710ea 0x2cc01585eb0baa 0x17a42f1800b03ae 0x9a005c0030b8a) (w 0x52430882d7001e 0x4340a382770142 0x3a2007c02100c2 0x1e1408f80ed05c6))) (q (q (w 0x19140238021021a 0x5d400340158036 0x15440ff81330b0a 0x69400740078b1a) (w 0x1c035400f8856 0x167c2f485db0092 0x17a42f185eb001e 0x10ac0d28003002a)) (q (w 0x107c05740078016 0xdfc18b841a801f 0x17a42f185d705b6 0x3a00ac1d70bd6) (w 0x15cc2c6855d00a6 0x178c2f588750bae 0x69400380150bd2 0x17e2003c0030856))))) (q (q (q (q (w 0x39c15284070a32 0x61409881b90b6e 0x138a007c0eb0152 0x240de817d0336) (w 0x30411c8379008a 0x43c0c180fb028e 0x178c00784290bd6 0xd5407580210006)) (q (w 0xe00580070326 0x237c10d816d0171 0x1c07580030baa 0xcca001c00b0042) (w 0x1e05481ab072a 0x51a005c0670b91 0x3e02281ab025a 0x192a00ac18b01ad))) (q (q (w 0xa94016400d801a 0x51a010c0e50033 0xb62013c0f1012e 0xae05488cf0876) (w 0xc0d582bf0e9d 0xb6054842d01da 0x1712017c0f30b7d 0x178432580318166)) (q (w 0x1260f781028077 0x14e043808f07a9 0xb541c7807f0125 0x91421f802b076e) (w 0xa2c0a3809101ca 0x10b4001844f008a 0xc043ce40598152 0xd7418d84bb05aa)))) (q (q (q (w 0xc467835f0876 0x2440728247023a 0x11414581470356 0x32a033c003089e) (w 0x1ae2f083d71032 0x19c035802b0975 0x47402c82d705d2 0x6ac04880e5048e)) (q (w 0x2a4216828b028e 0x1202015c0450006 0xa440e80b106ae 0xc41d4864b0022) (w 0x46223860d0ac2 0x1784008870b0975 0x3b4199800706f2 0x91c152811d00ea))) (q (q (w 0x51c0d5809101ca 0x114001842d0516 0xac03880a90056 0x6ac048804e800f) (w 0x7bc022828b028e 0xc054842d000e 0xdfc3d885e6800f 0x158401780b30752)) (q (w 0x7bc22382d70c1a 0x1104222802d0bc2 0x59417b82bf058e 0x2a42168003000a) (w 0x51c0aa88de8023 0xc054842d0516 0x440d58007008a 0x4602f82c6800f)))))) (q (q (q (q (q (w 0x1c06380c30356 0xbdc03840298006 0x1c2015c0a9085a 0xac0d5803b0f56) (w 0xc00380e70052 0x26c1e280da8053 0x19140b6889b003e 0xa409388df0baa)) (q (w 0x10b41458147000e 0x1e00180a9008a 0x9cc062401f809a 0x2ec0044029870a) (w 0x1eac014402b8186 0x19b426185e28053 0x5b401580290bc2 0xa600f80e70006))) (q (q (w 0x4643698053081d 0xb6073864b014a 0xb432983190bbd 0x694073862f0c96) (w 0x19b40e7402d8cda 0xac0b6802d01ce 0x152014c01f0052 0x5b446f402d821a)) (q (w 0x1c1658029003e 0x6bc46740078006 0x1c00c81b0803f 0xc022814702b2) (w 0xccc24d80208033 0x56400c82ed0a42 0x3b40a3828b00b6 0x1c05f818b008a)))) (q (q (q (w 0x192a00cc04d0006 0x1e8c25980df0b52 0x23c04081170272 0x7c0d581730a66) (w 0x3d4073808d05d2 0x1c064845102b2 0x148200fc00300b6 0x62c05f81ab0186)) (q (w 0x86003801f0006 0x7bc29080c7007d 0xa2c00f80210206 0x2fc0c58045028e) (w 0x7e00c8003000e 0xdca010c0f102e5 0x12cc25a80a3037a 0x19bc21e80250e06))) (q (q (w 0x2ec01b86b906ce 0x72c0a98009035a 0x5040108139036e 0x1c165802d00aa) (w 0x6600f80190006 0x15445181b30ae9 0xa2a00cc019003e 0x62c0a3845b083a)) (q (w 0x7e001804d0042 0x140b2800f0359 0x5b400f40058006 0x11bc2c6855d000a) (w 0x6446f86450bd6 0x160018007017e 0x178c1f5816f0a81 0x10f418988cf03de))))) (q (q (q (q (w 0xde405f82d901ba 0xe440bc82a50352 0x2e40a283990cda 0x1c002810f0286) (w 0xc3c1b9400f8006 0x3c03840198272 0x241cc808b0032 0x6a4076811d028a)) (q (w 0x2e40bc8245054a 0x3e00380050286 0x12c00e80650785 0x59417688cf0ce2) (w 0x12432f81788033 0x43c0a181a9001e 0xb22007c007000a 0x7bc15289330a32))) (q (q (w 0xac3a380fd0336 0x39c1bc8095031e 0x62c290401d828a 0x25404b80c701a6) (w 0x2fc007801d0032 0x1c0018005028a 0x14007801d0022 0x3e0018007017e)) (q (w 0x237c2ea80970491 0x1404a84af001e 0xe40504005800e 0xe001800502c6) (w 0x16093811511bd 0x4da003c23703c1 0x672007c1bf0d06 0x1792008c1c10d06)))) (q (q (q (w 0x1bf432582b30a0e 0x15ac3168007026a 0x9ac28b80d90e7e 0x18340fc805702d6) (w 0x54003c58d09fe 0x1714215873f054a 0x5e00b85ee8033 0xa9400b80150c59)) (q (w 0x15840fc873f02d6 0x562c684ff0c1a 0x77c30880350ebd 0x2c2e485dd0a76) (w 0x156400a85c70ea2 0x6430685610c5e 0x62c07440158006 0x762cd80028033))) (q (q (w 0x9640f082090031 0x17140eb80b3003a 0x162c26d858d09fe 0x78200ac0150006) (w 0x1cfc319826d001e 0x53c2b5400f83f2 0x7627e81368033 0x1c06c82b10021)) (q (w 0x145c22b873f00de 0x7e400e40078c1a 0x115c39f88bf0566 0x192c055858d09fe) (w 0x1c001814f01ce 0xc00a842b00a2 0x9442b440078b8a 0x222c0fc80d904d6))))))) (q (q (q (q (q (q (w 0x183428b801d8c66 0xc006858d09fe 0x192c03b80e70c96 0x162c2b6801501ce) (w 0x8d42b4401f800e 0x1cfc0fc81df02ea 0x183428b800b0c66 0x162c2a784cb0a02)) (q (w 0x3403b85c70ea2 0x162c2b6801f0c96 0xc00a800701ce 0x192c055801c800f) (w 0x1404306851700ae 0x4f409f400b8996 0xb7c3bd400d8aa6 0x13d445f83830832))) (q (q (w 0x9ac29a8561001a 0x1cfc31a860d04da 0x124a00ec05702d6 0x3c45f824d00fa) (w 0x9b413584bf027e 0x1cfc28e850108e6 0x132c005806f02d6 0xc22b8007085e)) (q (w 0x17447b806e8017 0x2c0018007085e 0x7e00381b70017 0x178400183550039) (w 0x1c005842f003e 0x17400140078b8a 0x9ec0ae80a08017 0x7e4438002803b)))) (q (q (q (w 0x8d4159881d03a1 0x15840b5873f03f2 0x35a010c0030c1a 0x5342db8009019e) (w 0x2840a481e10316 0x1cfc15a8269054a 0x1474023800302d6 0x1c00f84cb0a02)) (q (w 0xca40da817a800f 0x9f405040258006 0x31c0e187828053 0xe3c02580628057) (w 0x49c3a982d50236 0x175446f86450652 0xc9c18d842d089e 0x237c322801f0056))) (q (q (w 0x11c012402b800e 0xac21580150dfa 0x7c00388df018e 0x12ec2288146804b) (w 0x824072889b012e 0x10742478495094a 0x4c25c843e8057 0x15b409381c50056)) (q (w 0xdfc1d482d70b16 0x1df41f8401383ae 0x5a2015c6350a7e 0x39c009842d0066) (w 0xea41eb82d70056 0x7c2e280b30ef6 0xdfc2ea88df0c8a 0xc31a85350bc6))))) (q (q (q (q (w 0x4e012800703ae 0xf4067809d0009 0x3dc01380090046 0x4c023801d04fa) (w 0x175446f8645003e 0xb5c0154005800e 0xf440b40138752 0x4a00ec26704be)) (q (w 0x171400a80b301ce 0x178c1bf8005003e 0x4e00381d7004a 0xa407b801d0011) (w 0xc009804704fa 0x237c3228005003e 0x1692002c0070baa 0x1e319826f056a))) (q (q (w 0x64a009c3270375 0x132a005c0050016 0x57c0a340158276 0xc8404f800905aa) (w 0x42408781670d92 0x1421380010252 0xb3c22884e4803b 0x43c04f8555028e)) (q (w 0x109c00080b5084e 0x9e0db801e804b 0xc002826f00f5 0x17142f085ad0053) (w 0x9c00283550326 0x11bc0374027803e 0xa600180290b62 0xcdc00380e70a45)))) (q (q (q (w 0xc9c3ba80030322 0x16a42e2801f1076 0xca408080090c2e 0x141aa8193064e) (w 0x17cc30c4007803e 0x1d64175831b06c2 0x67c129880f015a 0x141aa81930726)) (q (w 0x54014402b8652 0x16a42e280050006 0x1c214802b0bc2 0x1400f83550326) (w 0x542d74007804e 0xa600280030916 0x9c4159814b0ad1 0x104280805700a2))) (q (q (w 0x132c0fa816b0e7e 0xa42d385c70b86 0x15a2014c00303f2 0x8d42e080ab04da) (w 0x1cfc28080570b8a 0x64c01484cb02d6 0x7e4002801f06aa 0x175400380270006)) (q (w 0x17409d85d8800f 0x9e00180050996 0xc9c00986170011 0x5400140138652) (w 0x4bc0044015800a 0x1c1de83930086 0x145c15a4029800a 0x16dc00184f909ce)))))) (q (q (q (q (q (w 0x7407380c70ebe 0xae01485e10006 0x1d7c2f080b3004d 0x9e01580290006) (w 0x171405981870db5 0x4e01380130bc2 0x112a013c0c70db5 0x1407580070256)) (q (w 0x14009815b0342 0x7740cf80088027 0xf9a004c005084e 0x1bc020826d04d6) (w 0x17142f180b300f6 0x10bc00080090bc2 0x600980050006 0x53c33e81770019))) (q (q (w 0x9b4135800f04a2 0x137c28b856109fe 0x18342c6816b0e7e 0x171400184570c6a) (w 0x600580010026 0x92004c0c70039 0xa342c4400d800a 0x1e4439182d50626)) (q (w 0x194c006844f0242 0x6c00485e30c5e 0x109c000864511be 0x9c46f4009800a) (w 0x1124166400d8002 0x13144958403080a 0x9ac160801102a2 0x4840c5888104da)))) (q (q (q (w 0x19442b084db00a2 0x18342c580190a7e 0x342f186350c5e 0x115c00281f9003e) (w 0x17a42cd85c503ae 0x2600180010012 0x3600380b70255 0x3fc13181eb0179)) (q (w 0x6e4053809f001a 0x24003800501d6 0x84000c00111be 0x1b400a4009885e) (w 0x13fc02b8017029e 0x1634136826b0ac2 0x7e40b5873f0c1a 0x171400080090006))) (q (q (w 0x9a447d40098016 0x2b438b80cd0046 0x221a005c20901de 0x237c3228007010a) (w 0x360018009000a 0xb0424f84a50525 0x166c04c88810412 0x15f4059800d0852)) (q (w 0x142c584db0c1a 0x75c2e280010006 0x100c1a3400d8012 0xce40c5836f01c2) (w 0x1d445f400f88b6 0x107421186ff0a92 0x10bc0028003001e 0xd54019816d0016))))) (q (q (q (w 0x1bd42ee82fd110e 0x6c0938007103a 0x18342b0864500c2 0x136c31785590bd6) (w 0xc00288df0b16 0x178c0eb85c50002 0x65a003c009001a 0x8c413686ff00ea)) (q (w 0x26403488810412 0x1c21485e90b36 0x163426d84ff001a 0x17ac00d80b30b16) (w 0x75c2e280010006 0x64a000c0050012 0x14001800100ba 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h7 h31 h32 h48 h55 h56 h59 h61 h62 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u60 := (R u124 Z3071 124)
  have good : Claims4 f s2561602 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1211,Z2329,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z437 65),(R u124 Z1440 124),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u65 Z437 65)⟩,⟨Z663,(R u98 Z1827 98),Z3543,Z663⟩,⟨(R u82 Z1008 82),Z2077,Z3875,(R u82 Z1008 82)⟩⟩,⟨⟨Z184,Z1268,(R (R (R Z2511 u17 17) u33 33) u50 50),Z184⟩,⟨(R Z509 u66 66),(R Z1498 u125 125),(R (R Z2961 u123 123) u125 125),(R Z509 u66 66)⟩,⟨(R u15 (R u7 Z726 7) 15),Z1886,Z3632,(R u15 (R u7 Z726 7) 15)⟩,⟨Z1052,(R Z2116 u97 97),Z3912,Z1052⟩⟩,⟨⟨Z282,(R u82 Z1325 82),(R (R Z2642 u119 119) u123 123),Z282⟩,⟨Z554,(R u32 Z1618 32),(R u62 Z3196 62),Z554⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z3741,(R u82 Z906 82)⟩,⟨(R u18 Z1083 18),(R Z2193 u59 59),Z4039,(R u18 Z1083 18)⟩⟩,⟨⟨Z353,(R (R Z1389 u95 95) u123 123),Z2745,Z353⟩,⟨Z615,Z1777,Z3339,Z615⟩,⟨Z960,(R (R Z2006 u71 71) u111 111),Z3826,Z960⟩,⟨(R (R Z1151 u31 31) u55 55),Z2258,(R (R Z4115 u48 48) u112 112),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,(R Z2351 u48 48),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),Z2912,(R u65 Z446 65)⟩,⟨(R Z667 u79 79),(R u98 Z1837 98),Z3575,(R Z667 u79 79)⟩,⟨Z1021,Z2093,Z3882,Z1021⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1280,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u15 Z519 15),(R u32 Z1502 32),(R u62 Z2972 62),(R u15 Z519 15)⟩,⟨(R u15 Z778 15),Z1893,Z3649,(R u15 Z778 15)⟩,⟨Z1059,(R u98 Z2145 98),Z3929,Z1059⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1337,(R u56 Z2653 56),(R u15 (R u7 Z302 7) 15)⟩,⟨(R Z561 u79 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z561 u79 79)⟩,⟨Z917,(R u98 Z1942 98),Z3773,Z917⟩,⟨(R u82 Z1107 82),Z2200,Z4045,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z400 u71 71),Z1394,(R (R Z2750 u119 119) u125 125),(R Z400 u71 71)⟩,⟨(R u15 Z621 15),Z1789,Z3462,(R u15 Z621 15)⟩,⟨(R Z964 u81 81),Z2011,Z3833,(R Z964 u81 81)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2276,(R (R Z4135 u48 48) u112 112),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1247,(R (R Z2381 u112 112) u126 126),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z452 65),Z1478,(R (R Z2934 u59 59) u61 61),(R u65 Z452 65)⟩,⟨Z713,Z1850,Z3594,Z713⟩,⟨Z1032,Z2100,Z3886,Z1032⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1290 18),(R (R Z2615 u55 55) u59 59),(R u65 Z226 65)⟩,⟨(R u15 Z529 15),(R u62 (R u32 Z1513 32) 62),(R (R Z3016 u114 114) u126 126),(R u15 Z529 15)⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z1900 u97 97),Z3706,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1069,(R u98 Z2154 98),Z3935,Z1069⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1349,(R u124 Z2682 124),(R u15 (R u7 Z314 7) 15)⟩,⟨Z593,(R u98 Z1736 98),Z3321,Z593⟩,⟨Z936,(R u98 Z1950 98),Z3789,Z936⟩,⟨(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z4060,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z404 u71 71),(R u32 Z1406 32),(R u62 (R u56 Z2767 56) 62),(R Z404 u71 71)⟩,⟨(R u15 Z632 15),(R Z1794 u97 97),Z3491,(R u15 Z632 15)⟩,⟨(R u18 Z972 18),Z2041,Z3848,(R u18 Z972 18)⟩,⟨(R u32 Z1184 32),(R Z2302 u61 61),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1262,(R u63 (R u15 Z2401 15) 63),(R u65 Z129 65)⟩,⟨Z491,(R Z1494 u95 95),Z2948,Z491⟩,⟨Z720,Z1872,Z3615,Z720⟩,⟨(R Z1044 u17 17),Z2109,Z3902,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2623,(R u65 Z239 65)⟩,⟨Z542,Z1534,(R u128 (R u124 Z3115 124) 128),Z542⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1906 34),Z3732,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R Z1074 u81 81),(R u98 Z2163 98),Z4017,(R Z1074 u81 81)⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R (R Z1367 u31 31) u59 59),(R (R Z2721 u55 55) u61 61),(R u15 (R u7 Z318 7) 15)⟩,⟨Z599,Z1751,Z3328,Z599⟩,⟨Z950,(R u7 Z1971 7),Z3803,Z950⟩,⟨Z1130,(R (R Z2249 u48 48) u60 60),Z4108,Z1130⟩⟩,⟨⟨(R u1 Z421 1),Z1428,(R (R (R Z2801 u114 114) u120 120) u126 126),(R u1 Z421 1)⟩,⟨Z651,(R u34 Z1801 34),Z3517,Z651⟩,⟨(R u82 Z998 82),Z2064,Z3866,(R u82 Z998 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2324 u111 111),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,(R u62 Z2335 62),(R u65 Z24 65)⟩,⟨(R u65 Z440 65),Z1447,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u65 Z440 65)⟩,⟨Z664,(R u98 Z1828 98),Z3553,Z664⟩,⟨(R u82 Z1009 82),Z2080,Z3879,(R u82 Z1009 82)⟩⟩,⟨⟨Z185,Z1273,(R (R (R Z2512 u17 17) u33 33) u50 50),Z185⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R Z510 u66 66)⟩,⟨(R u15 (R u7 Z735 7) 15),Z1887,Z3633,(R u15 (R u7 Z735 7) 15)⟩,⟨Z1053,Z2117,Z3913,Z1053⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R (R Z2645 u119 119) u123 123),Z287⟩,⟨Z558,(R u32 Z1623 32),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z558⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z3745,(R u82 Z907 82)⟩,⟨(R u18 Z1087 18),(R Z2195 u59 59),Z4040,(R u18 Z1087 18)⟩⟩,⟨⟨Z395,(R (R Z1390 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z395⟩,⟨Z616,Z1778,Z3341,Z616⟩,⟨Z961,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3829,Z961⟩,⟨(R (R Z1176 u71 71) u95 95),(R u124 Z2259 124),(R (R Z4124 u48 48) u112 112),(R (R Z1176 u71 71) u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1236,Z2362,Z88⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),Z2921,(R u65 Z447 65)⟩,⟨(R Z668 u79 79),(R u98 Z1838 98),Z3579,(R Z668 u79 79)⟩,⟨Z1023,Z2094,Z3883,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1282 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u15 Z524 15),(R u62 (R u32 Z1504 32) 62),(R (R Z2989 u50 50) u60 60),(R u15 Z524 15)⟩,⟨(R u15 Z779 15),Z1894,Z3682,(R u15 Z779 15)⟩,⟨Z1063,(R u98 Z2148 98),Z3930,Z1063⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1341,(R u56 Z2654 56),(R u15 (R u7 Z305 7) 15)⟩,⟨(R Z563 u79 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z563 u79 79)⟩,⟨Z924,(R u98 Z1943 98),Z3774,Z924⟩,⟨(R u82 Z1109 82),Z2205,Z4055,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z401 u71 71),(R u32 Z1395 32),(R (R Z2752 u119 119) u125 125),(R Z401 u71 71)⟩,⟨(R u15 Z622 15),Z1790,Z3465,(R u15 Z622 15)⟩,⟨(R Z966 u81 81),(R u56 Z2014 56),Z3835,(R Z966 u81 81)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2297 u61 61),(R (R Z4136 u48 48) u112 112),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1248,(R u63 Z2394 63),(R u65 Z117 65)⟩,⟨Z455,Z1479,(R (R Z2935 u59 59) u61 61),Z455⟩,⟨Z716,Z1852,Z3596,Z716⟩,⟨Z1037,Z2102,Z3895,Z1037⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),(R (R Z2616 u55 55) u59 59),(R u65 Z227 65)⟩,⟨(R u15 Z531 15),(R u62 (R u32 Z1515 32) 62),(R u128 (R u124 Z3109 124) 128),(R u15 Z531 15)⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1901 u97 97),Z3719,(R u32 (R u15 Z785 15) 32)⟩,⟨(R Z1070 u81 81),(R u98 Z2157 98),Z3945,(R Z1070 u81 81)⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),(R (R Z1363 u31 31) u59 59),(R u124 Z2693 124),(R u15 (R u7 Z315 7) 15)⟩,⟨Z595,(R u98 Z1739 98),Z3324,Z595⟩,⟨Z937,Z1955,Z3799,Z937⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z4103,(R u82 Z1120 82)⟩⟩,⟨⟨Z405,(R u32 Z1411 32),(R u62 (R u56 Z2768 56) 62),Z405⟩,⟨(R u15 Z633 15),(R Z1795 u97 97),Z3493,(R u15 Z633 15)⟩,⟨(R u18 Z981 18),Z2044,Z3849,(R u18 Z981 18)⟩,⟨(R u56 Z1186 56),Z2307,(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1264,(R u63 (R u15 Z2402 15) 63),(R u65 Z130 65)⟩,⟨Z497,(R (R Z1495 u95 95) u125 125),Z2958,Z497⟩,⟨Z721,Z1880,Z3617,Z721⟩,⟨(R Z1046 u17 17),(R Z2112 u97 97),Z3906,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1319 82),Z2630,(R Z244 u71 71)⟩,⟨Z546,(R (R Z1548 u96 96) u126 126),(R u124 (R Z3121 u123 123) 124),Z546⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 Z1916 34),Z3733,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨Z1076,Z2166,(R (R Z4025 u48 48) u112 112),Z1076⟩⟩,⟨⟨(R u7 Z319 7),Z1370,(R (R Z2722 u55 55) u61 61),(R u7 Z319 7)⟩,⟨Z612,Z1763,Z3333,Z612⟩,⟨Z951,(R Z1979 u55 55),Z3805,Z951⟩,⟨(R u7 Z1132 7),(R u124 Z2252 124),Z4109,(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z423 1),(R u124 Z1429 124),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u1 Z423 1)⟩,⟨Z652,(R u34 Z1810 34),Z3521,Z652⟩,⟨(R u82 Z999 82),Z2065,Z3868,(R u82 Z999 82)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2325 u111 111) u125 125),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1230 u96 96) u120 120),(R u62 Z2337 62),(R u65 Z25 65)⟩,⟨(R u65 Z441 65),Z1464,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u65 Z441 65)⟩,⟨(R Z665 u79 79),(R u98 Z1829 98),Z3559,(R Z665 u79 79)⟩,⟨(R u82 Z1011 82),(R Z2089 u33 33),Z3880,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z190 u66 66)⟩,⟨Z512,Z1500,Z2965,Z512⟩,⟨(R (R u15 Z747 15) u31 31),Z1888,Z3635,(R (R u15 Z747 15) u31 31)⟩,⟨Z1057,(R u34 Z2119 34),Z3918,Z1057⟩⟩,⟨⟨Z288,(R u82 Z1331 82),(R (R Z2646 u119 119) u123 123),Z288⟩,⟨(R Z559 u79 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z559 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3756,(R u82 Z910 82)⟩,⟨(R u18 Z1094 18),(R Z2196 u59 59),(R (R Z4041 u48 48) u112 112),(R u18 Z1094 18)⟩⟩,⟨⟨Z398,(R (R Z1392 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z398⟩,⟨Z617,Z1780,Z3385,Z617⟩,⟨Z962,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3830,Z962⟩,⟨(R (R Z1177 u95 95) u119 119),(R u124 Z2265 124),Z4127,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1239,Z2364,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),Z2932,(R u65 Z449 65)⟩,⟨(R Z670 u79 79),(R u98 Z1839 98),Z3589,(R Z670 u79 79)⟩,⟨Z1025,Z2096,Z3884,Z1025⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u1 Z211 1)⟩,⟨(R u15 Z525 15),(R u62 Z1507 62),(R u124 Z2994 124),(R u15 Z525 15)⟩,⟨(R u32 (R u15 Z780 15) 32),Z1898,Z3686,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1064,(R u98 Z2151 98),(R (R Z3931 u48 48) u112 112),Z1064⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1343,(R (R Z2671 u50 50) u60 60),(R u15 (R u7 Z308 7) 15)⟩,⟨(R Z564 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3317,(R Z564 u79 79)⟩,⟨Z934,(R u98 Z1944 98),Z3784,Z934⟩,⟨(R u82 Z1113 82),Z2211,(R (R Z4056 u48 48) u112 112),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z402 u71 71),(R u32 Z1399 32),Z2753,(R Z402 u71 71)⟩,⟨(R u15 Z630 15),Z1791,Z3467,(R u15 Z630 15)⟩,⟨(R Z967 u81 81),(R u56 Z2017 56),Z3837,(R Z967 u81 81)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2299 u61 61),(R (R Z4138 u48 48) u112 112),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1259 u17 17),(R u63 Z2396 63),(R u65 Z118 65)⟩,⟨Z486,Z1481,(R (R Z2938 u59 59) u61 61),Z486⟩,⟨Z718,Z1855,Z3613,Z718⟩,⟨Z1038,Z2103,Z3900,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),(R (R Z2619 u55 55) u59 59),(R u65 Z237 65)⟩,⟨Z532,(R u62 (R u32 Z1516 32) 62),(R u128 (R u124 Z3110 124) 128),Z532⟩,⟨Z814,(R Z1903 u97 97),Z3722,Z814⟩,⟨(R Z1071 u81 81),(R u98 Z2160 98),Z3951,(R Z1071 u81 81)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1364 u31 31) u59 59),(R (R Z2696 u114 114) u120 120),(R u7 Z316 7)⟩,⟨Z597,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3325,Z597⟩,⟨Z948,Z1958,Z3800,Z948⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z4104,(R u82 Z1121 82)⟩⟩,⟨⟨Z406,Z1423,Z2789,Z406⟩,⟨(R u15 Z634 15),(R Z1796 u97 97),Z3495,(R u15 Z634 15)⟩,⟨(R u18 Z985 18),(R (R Z2058 u112 112) u120 120),Z3854,(R u18 Z985 18)⟩,⟨(R u32 Z1187 32),Z2320,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1265,Z2488,(R Z139 u71 71)⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z498⟩,⟨Z722,Z1881,Z3619,Z722⟩,⟨(R Z1048 u17 17),(R Z2114 u97 97),Z3908,(R Z1048 u17 17)⟩⟩,⟨⟨Z275,(R u82 Z1322 82),Z2636,Z275⟩,⟨Z547,(R (R Z1552 u96 96) u126 126),(R u62 Z3194 62),Z547⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),Z3735,(R u18 Z890 18)⟩,⟨(R u18 Z1077 18),Z2170,Z4034,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z1375,(R (R Z2724 u55 55) u61 61),(R u15 (R u7 Z320 7) 15)⟩,⟨Z613,Z1764,Z3335,Z613⟩,⟨Z952,Z1985,Z3806,Z952⟩,⟨(R u7 Z1135 7),Z2253,Z4111,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z424 1),(R u124 Z1430 124),(R u56 Z2872 56),(R u1 Z424 1)⟩,⟨Z653,(R u34 Z1811 34),Z3524,Z653⟩,⟨(R u82 Z1000 82),Z2067,Z3873,(R u82 Z1000 82)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2326 u111 111) u125 125),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1234 u96 96) u120 120),(R u62 Z2339 62),(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R Z1468 u31 31),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u65 Z443 65)⟩,⟨(R Z666 u79 79),(R u98 Z1836 98),Z3560,(R Z666 u79 79)⟩,⟨(R u82 Z1012 82),Z2091,Z3881,(R u82 Z1012 82)⟩⟩,⟨⟨Z194,Z1277,Z2525,Z194⟩,⟨(R u15 Z518 15),(R u32 Z1501 32),(R u62 Z2971 62),(R u15 Z518 15)⟩,⟨Z777,Z1892,Z3639,Z777⟩,⟨Z1058,(R u34 Z2134 34),Z3923,Z1058⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),Z2647,(R Z296 u66 66)⟩,⟨(R Z560 u79 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z560 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1938 98),Z3763,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1103 82),Z2198,Z4044,(R u82 Z1103 82)⟩⟩,⟨⟨Z399,(R (R Z1393 u95 95) u123 123),(R Z2749 u119 119),Z399⟩,⟨Z618,Z1781,Z3460,Z618⟩,⟨Z963,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3832,Z963⟩,⟨(R (R Z1178 u71 71) u119 119),(R u124 Z2269 124),Z4128,(R (R Z1178 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1242,(R (R Z2376 u112 112) u126 126),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),(R u65 Z450 65)⟩,⟨Z671,(R u98 Z1840 98),Z3591,Z671⟩,⟨Z1027,Z2097,Z3885,Z1027⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),Z2594,(R u65 Z225 65)⟩,⟨Z528,(R u62 Z1510 62),(R u124 Z2995 124),Z528⟩,⟨(R u15 Z782 15),(R Z1899 u97 97),Z3691,(R u15 Z782 15)⟩,⟨Z1065,(R u98 Z2152 98),Z3934,Z1065⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),Z1344,(R u124 Z2681 124),(R u15 (R u7 Z309 7) 15)⟩,⟨Z565,(R u98 Z1735 98),Z3318,Z565⟩,⟨Z935,(R u98 Z1948 98),Z3787,Z935⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z4059,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z403 u71 71),(R u32 Z1400 32),(R u62 (R u56 Z2755 56) 62),(R Z403 u71 71)⟩,⟨(R u15 Z631 15),Z1792,Z3488,(R u15 Z631 15)⟩,⟨(R Z969 u81 81),(R Z2033 u48 48),Z3839,(R Z969 u81 81)⟩,⟨Z1182,(R Z2300 u61 61),Z4153,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1260 u17 17),(R u63 (R u15 Z2398 15) 63),(R u65 Z128 65)⟩,⟨Z489,Z1490,Z2947,Z489⟩,⟨Z719,Z1866,Z3614,Z719⟩,⟨Z1039,Z2106,Z3901,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),(R (R Z2620 u55 55) u59 59),(R u65 Z238 65)⟩,⟨Z541,Z1532,(R u128 (R u124 Z3114 124) 128),Z541⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1905,Z3726,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R Z1072 u81 81),(R u98 Z2161 98),(R (R Z3952 u48 48) u112 112),(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R (R Z1366 u31 31) u59 59),Z2700,(R u15 (R u7 Z317 7) 15)⟩,⟨Z598,Z1746,Z3327,Z598⟩,⟨Z949,(R u7 Z1965 7),Z3801,Z949⟩,⟨Z1129,Z2223,(R (R Z4105 u48 48) u112 112),Z1129⟩⟩,⟨⟨(R u1 Z420 1),(R u124 Z1424 124),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u1 Z420 1)⟩,⟨Z650,Z1799,Z3496,Z650⟩,⟨(R u82 Z997 82),(R (R Z2063 u112 112) u120 120),Z3861,(R u82 Z997 82)⟩,⟨(R u56 Z1189 56),(R (R Z2323 u111 111) u125 125),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨Z172,Z1267,Z2499,Z172⟩,⟨Z501,(R (R Z1497 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z501⟩,⟨Z723,Z1882,Z3620,Z723⟩,⟨Z1051,(R Z2115 u97 97),(R (R Z3909 u48 48) u112 112),Z1051⟩⟩,⟨⟨Z277,(R u82 Z1323 82),(R (R Z2641 u119 119) u123 123),Z277⟩,⟨Z548,(R u32 Z1617 32),(R u62 Z3195 62),Z548⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),Z3739,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1081 18),(R Z2191 u59 59),Z4038,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 Z323 7),Z1381,(R (R Z2726 u55 55) u61 61),(R u7 Z323 7)⟩,⟨Z614,(R Z1769 u33 33),Z3337,Z614⟩,⟨Z953,(R (R Z2005 u111 111) u119 119),Z3809,Z953⟩,⟨(R u7 Z1141 7),(R u124 Z2257 124),Z4114,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z434 65),(R u124 Z1436 124),(R u56 Z2878 56),(R u65 Z434 65)⟩,⟨Z654,(R u98 Z1826 98),Z3540,Z654⟩,⟨(R u82 Z1007 82),Z2076,Z3874,(R u82 Z1007 82)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2328 u111 111) u125 125),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
