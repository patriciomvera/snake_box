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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128653061865496) (lf 90119) (lf 90119)) (lf 3288670247) (lf 14564270279) (lf 130307900334283)) (node (node (lf 5301854215) (lf 15369355310) (lf 5301854215) (lf 5301854215)) (lf 3154468903) (lf 13960339658) (lf 208914994790492)) (node (node (lf 963853893275631750) (lf 16242221170) (lf 963853893275631750) (lf 963853893275631750)) (lf 16443154581) (lf 12617996333166656798742) (lf 3522875)) (node (lf 1318945) (lf 103916399665309) (lf 778319) (lf 3539307))) (node (node (node (lf 581639) (lf 128653330300956) (lf 581639) (lf 581639)) (lf 1400875) (lf 58829979607051) (lf 130307833233612)) (node (node (lf 7674638256168252833928) (lf 13087752250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 401449) (lf 50033618231379) (lf 3514795)) (node (lf 7969822190145161560200) (lf 101167352135830) (lf 5973385241) (lf 3293511)) (node (lf 10805805200) (lf 811075) (lf 1859683) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 16241279006) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204227498123) (lf 8634004080183119200394) (lf 1666395641519816754)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 120410953375891) (lf 3178789)) (node (lf 102814874558603) (lf 12416622745) (lf 12765570287955624935450) (lf 3408215)) (node (lf 1417385) (lf 1026937276964864194) (lf 1941733) (lf 85771570872336))) (node (node (node (lf 95117487743115) (lf 1876003) (lf 95117487743115) (lf 95117487743115)) (lf 7315267629) (lf 14832771277) (lf 16443662517)) (node (node (lf 30238650327059) (lf 119861129461846) (lf 30238650327059) (lf 30238650327059)) (lf 3825639475) (lf 14832804051) (lf 3162419)) (node (lf 121506572230805) (lf 103366643826858) (lf 6241869909) (lf 3539297)) (node (lf 88859811120682653817520134) (lf 127007083520135) (lf 127008761233574) (lf 133050571571216)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 3825541129) (lf 15638077641) (lf 129758144512170)) (node (node (lf 9961593105863934033926) (lf 102266795671606) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 96768768688294) (lf 5436465229) (lf 3129438)) (node (lf 1253401) (lf 31339772796951) (lf 119311441649815) (lf 3473729)) (node (lf 2214846489) (lf 4094107697) (lf 6376087583) (lf 3457393))) (node (node (node (lf 10134560903) (lf 11677319198) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 120410416455883) (lf 7315726385)) (node (node (lf 5570224147) (lf 12483076154) (lf 5570224147) (lf 5570224147)) (lf 97318457409704) (lf 50033618214931) (lf 3244303)) (node (lf 50031738724379) (lf 1515577) (lf 119311441764505) (lf 3244363)) (node (lf 352291) (lf 1859779) (lf 106994141370980030466244642) (lf 3416479))) (node (node (node (lf 614411) (lf 12215148598) (lf 614411) (lf 614411)) (lf 129205167022219) (lf 5436448843) (lf 134706483716275)) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (lf 133602945179827) (lf 8929188018558074372242) (lf 3309861)) (node (lf 120409073868939) (lf 33539064487963) (lf 120410684874907) (lf 3539287)) (node (lf 1876141) (lf 56630687899719) (lf 57731273482279) (lf 95667175669776))) (node (node (node (lf 112710479126669) (lf 15704342563) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 14832738445) (lf 2007257)) (node (node (lf 47830836371463) (lf 128657222615126) (lf 47830836371463) (lf 47830836371463)) (lf 3825639445) (lf 16443449557) (lf 3359031)) (node (lf 121506572181645) (lf 102816283967642) (lf 6241820701) (lf 3359079)) (node (lf 100616656707719) (lf 127008023044231) (lf 13282128667113555558440) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 8560262142083443769480) (lf 129207784521898)) (node (node (lf 114910844559501) (lf 117659958689846) (lf 114910844559501) (lf 114910844559501)) (lf 11745444006) (lf 663629) (lf 3227907)) (node (lf 101715631349911) (lf 1396146674501730326) (lf 118761685926038) (lf 3178821)) (node (lf 270367) (lf 175925887434800) (lf 6241853521) (lf 3359091))) (node (node (node (lf 13355901063) (lf 1597470) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 120410282221707) (lf 202317388120112)) (node (node (lf 10134659219) (lf 133053390143546) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 102158438020455122562727954) (lf 3244315)) (node (lf 50029859659787) (lf 3825639449) (lf 14564368537) (lf 3408207)) (node (lf 1400995) (lf 1679555) (lf 8929278099347788546210) (lf 3359103))) (node (node (node (lf 10403029131) (lf 1335363) (lf 10403029131) (lf 10403029131)) (lf 8633913990596238000266) (lf 6241787981) (lf 134156727894194)) (node (node (lf 954862087250813074) (lf 16241942642) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816619585683) (lf 5973385299) (lf 3162411)) (node (lf 981886983818403978) (lf 1414163272303001626) (lf 120960977551514) (lf 3490139)) (node (lf 30239724216359) (lf 56630151012359) (lf 1612345848116068390) (lf 13087408144))) (node (node (node (lf 5301739527) (lf 100067235512366) (lf 5301739527) (lf 5301739527)) (lf 12684992653) (lf 44535523139655) (lf 1908953)) (node (node (lf 100615582834835) (lf 126458467762266) (lf 100615582834835) (lf 100615582834835)) (lf 12685058227) (lf 9003002018649834406036) (lf 3506487)) (node (lf 8117288054694580748428) (lf 499771) (lf 121510733455517) (lf 3539303)) (node (lf 127005875364007) (lf 1646665) (lf 1049465172316979368) (lf 10201096216)))) (node (node (node (node (lf 873787397950750854) (lf 119857237147676) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637815465) (lf 58829979623499) (lf 7315742765)) (node (node (lf 936836693155217544) (lf 126456051843126) (lf 936836693155217544) (lf 936836693155217544)) (lf 3288719377) (lf 114912858284177) (lf 3350935)) (node (lf 7969714099905612644488) (lf 101717107859607) (lf 1777753) (lf 3293509)) (node (lf 270361) (lf 1597507) (lf 1585318752055656528) (lf 3309941))) (node (node (node (lf 110511187370119) (lf 827422) (lf 110511187370119) (lf 110511187370119)) (lf 96218878664843) (lf 129206509461643) (lf 64329148555315)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 32439284424723) (lf 133605361361107) (lf 3359007)) (node (lf 85232590831888008332066826) (lf 12416639157) (lf 51133398212635) (lf 3162451)) (node (lf 10773348927599370633250) (lf 1876169) (lf 893029) (lf 3473791))) (node (node (node (lf 13624369291) (lf 14362001443) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 14027432139) (lf 7852679253)) (node (node (lf 17044108140551) (lf 15369617486) (lf 17044108140551) (lf 17044108140551)) (lf 6863008549520194945170) (lf 7852466261) (lf 3359023)) (node (lf 85837127663781805736280084) (lf 103916399648923) (lf 6241869909) (lf 3408225)) (node (lf 56628003266567) (lf 127007486189767) (lf 127008828350631) (lf 9664503824))) (node (node (node (lf 3154370571) (lf 113261375242286) (lf 3154370571) (lf 3154370571)) (lf 1433647) (lf 12322848423588720623686) (lf 7852630109)) (node (node (lf 118209782161559) (lf 15436914790) (lf 118209782161559) (lf 118209782161559)) (lf 12416622741) (lf 48934106488855) (lf 3359035)) (node (lf 8117414157133615890572) (lf 499765) (lf 121510666272924) (lf 3359083)) (node (lf 8486285992611741450374) (lf 5973352521) (lf 1630362445917470794) (lf 119856968712216))))) (node (node (node (node (node (lf 548875) (lf 133051108442136) (lf 548875) (lf 548875)) (lf 3825541159) (lf 15638012103) (lf 130307900334251)) (node (node (lf 5301985287) (lf 126455514972206) (lf 5301985287) (lf 5301985287)) (lf 1360113478899417126) (lf 13960339654) (lf 208914994790460)) (node (node (lf 963870386017198226) (lf 128658296356966) (lf 963870386017198226) (lf 963870386017198226)) (lf 9002857885867424759956) (lf 12617996332616565440534) (lf 3350935)) (node (lf 18144022470681) (lf 103916399599773) (lf 778271) (lf 3285391))) (node (node (node (lf 2617434119) (lf 133051376877596) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 99739700883462732043010058) (lf 130307833233580)) (node (node (lf 1204243) (lf 113262180548666) (lf 1204243) (lf 1204243)) (lf 401425) (lf 63227757764691) (lf 3547567)) (node (lf 1269787) (lf 828762948696850582) (lf 5973286937) (lf 3342663)) (node (lf 10805772432) (lf 1630403) (lf 63229100089443) (lf 3219847))) (node (node (node (lf 1138699) (lf 11677319203) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 8634058123378647646346) (lf 1666395641519685682)) (node (node (lf 14161436819) (lf 1597541) (lf 14161436819) (lf 14161436819)) (lf 92487031319405306755432466) (lf 133605092909203) (lf 3195173)) (node (lf 120407060603019) (lf 12416524441) (lf 12765570287405265141786) (lf 3424599)) (node (lf 1482921) (lf 1630279) (lf 2007269) (lf 9663922192))) (node (node (node (lf 112709673787531) (lf 1335397) (lf 112709673787531) (lf 112709673787531)) (lf 7315365933) (lf 15906513101) (lf 16443416757)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 4094074931) (lf 16443416787) (lf 3277107)) (node (lf 121508719730843) (lf 103366643826842) (lf 6241869901) (lf 3162467)) (node (lf 100617059377319) (lf 127008023109831) (lf 1908841) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 95667980976156) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 14027399305) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 5436465225) (lf 3162371)) (node (lf 48932092846103) (lf 31339772698647) (lf 118211661586583) (lf 3506497)) (node (lf 2214846489) (lf 4094107681) (lf 6376054863) (lf 3482023))) (node (node (node (lf 11208302727) (lf 12214255646) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 129206509478091) (lf 7315529777)) (node (node (lf 3422773267) (lf 15369453626) (lf 3422773267) (lf 3422773267)) (lf 97318457409680) (lf 63227757748243) (lf 3490065)) (node (lf 32437673615379) (lf 3825655861) (lf 14564384969) (lf 3342667)) (node (lf 417827) (lf 696393) (lf 133606435250403) (lf 3473789))) (node (node (node (lf 2885902347) (lf 12482723875) (lf 2885902347) (lf 2885902347)) (lf 6862972516324592599178) (lf 6241755211) (lf 134706483585203)) (node (node (lf 99516339658901) (lf 15704342595) (lf 99516339658901) (lf 99516339658901)) (lf 102816485367955) (lf 8929206032956583854226) (lf 3326245)) (node (lf 837755303000948874) (lf 33539064422427) (lf 120960977617098) (lf 3211609)) (node (lf 1876149) (lf 56629748359175) (lf 56631493189671) (lf 100065222246416))) (node (node (node (lf 918828891648401546) (lf 15704809578) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 15906480269) (lf 2007225)) (node (node (lf 47832447049751) (lf 133055269191766) (lf 47832447049751) (lf 47832447049751)) (lf 7852204085) (lf 16443482325) (lf 3408183)) (node (lf 121508719730837) (lf 1548349) (lf 761933) (lf 3424615)) (node (lf 127005875314855) (lf 7896134315035445444742) (lf 15638257865) (lf 95667712540696)))) (node (node (node (node (lf 1597579) (lf 13087506460) (lf 1597579) (lf 1597579)) (lf 15637749927) (lf 1663051) (lf 1941613)) (node (node (lf 114910844559497) (lf 119858981978166) (lf 114910844559497) (lf 114910844559497)) (lf 1450033) (lf 663625) (lf 3260675)) (node (lf 119307817394327) (lf 1396146124410372118) (lf 972895731106496662) (lf 3195205)) (node (lf 2214830105) (lf 175925887434784) (lf 6241853473) (lf 3391859))) (node (node (node (lf 13356032135) (lf 13825064990) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 129206375243915) (lf 202317387923504)) (node (node (lf 10403094675) (lf 13825065027) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 120410953392339) (lf 3277083)) (node (lf 50031738740763) (lf 3825541145) (lf 14564270233) (lf 3457359)) (node (lf 1466531) (lf 1745091) (lf 1876069) (lf 3383707))) (node (node (node (lf 11476770955) (lf 1597603) (lf 11476770955) (lf 11476770955)) (lf 8633913991695749628042) (lf 5436448781) (lf 134156727763122)) (node (node (lf 954862087519248530) (lf 117661569302606) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213631667) (lf 6241820755) (lf 3244331)) (node (lf 981886983751221386) (lf 1414163272302936090) (lf 990912328639266970) (lf 3539291)) (node (lf 56628003282983) (lf 98530627489893313900199942) (lf 1612345298024710182) (lf 113259361976336))) (node (node (node (lf 3154370577) (lf 102266258800686) (lf 3154370577) (lf 3154370577)) (lf 15906349229) (lf 5436465227) (lf 1908921)) (node (node (lf 118207768879251) (lf 128657491050586) (lf 118207768879251) (lf 118207768879251)) (lf 12148170901) (lf 1761367) (lf 3522871)) (node (lf 8117414157133615939732) (lf 4094124085) (lf 121510733389981) (lf 3211625)) (node (lf 127005338427527) (lf 5436416071) (lf 1925227) (lf 13087473688)))) (node (node (node (node (lf 1105927) (lf 10469810204) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 58829979639883) (lf 893005)) (node (node (lf 936845489248239752) (lf 128655075131446) (lf 936845489248239752) (lf 936845489248239752)) (lf 401455) (lf 114912791199944) (lf 3416479)) (node (lf 7969822190145161576596) (lf 100617327796375) (lf 5973401685) (lf 3342661)) (node (lf 270353) (lf 581699) (lf 1585318752055656480) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 1875998) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 129207314768011) (lf 64329148424243)) (node (node (lf 12013723795) (lf 14630469699) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 120410819158163) (lf 3408159)) (node (lf 85232590957988797898440714) (lf 101717107875993) (lf 50033349713947) (lf 3277139)) (node (lf 1384611) (lf 1745101) (lf 958565) (lf 3506559))) (node (node (node (lf 13624500363) (lf 14362632278) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 14832738507) (lf 7852679221)) (node (node (lf 30238650343447) (lf 126457662455886) (lf 30238650343447) (lf 30238650343447)) (lf 8929043885775664726162) (lf 5973385237) (lf 3408175)) (node (lf 85837127663781805736280076) (lf 103916399583387) (lf 6241869901) (lf 3473761)) (node (lf 56628540137479) (lf 113812943986823) (lf 127558852821190) (lf 15369109520))) (node (node (node (lf 5301854219) (lf 117659421818926) (lf 5301854219) (lf 5301854219)) (lf 26941189349415) (lf 114912858300615) (lf 7852630077)) (node (node (lf 118209782145171) (lf 15704342629) (lf 118209782145171) (lf 118209782145171)) (lf 16443187381) (lf 47834326425623) (lf 3391803)) (node (lf 2214846487) (lf 4094009373) (lf 121510263619740) (lf 3391851)) (node (lf 8486322021408760414342) (lf 7047094345) (lf 1630362445917470762) (lf 10201374744))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469228572) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 13490512009) (lf 129207851638955)) (node (node (lf 5301985311) (lf 128654538260526) (lf 5301985311) (lf 5301985311)) (lf 97318524510375) (lf 13893189830) (lf 208914994659388)) (node (node (lf 963870386017198214) (lf 133056342933606) (lf 963870386017198214) (lf 963870386017198214)) (lf 1499191) (lf 119311441748167) (lf 3375425)) (node (lf 2214846493) (lf 103916332548268) (lf 6376087639) (lf 3375473))) (node (node (node (lf 4764917767) (lf 286750) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 99740291179273090748661770) (lf 130307430383788)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 97318524526737) (lf 63228026200147) (lf 3383707)) (node (lf 32437673631771) (lf 101167352037526) (lf 12691760790363645214744) (lf 3162443)) (node (lf 1335331) (lf 1663171) (lf 106993846205060452603936802) (lf 3375485))) (node (node (node (lf 221195) (lf 11678277678) (lf 221195) (lf 221195)) (lf 129205167055019) (lf 8634058124478159274122) (lf 1666395090623021106)) (node (node (lf 7748434236364146507923) (lf 1876163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619602099) (lf 133605361344659) (lf 3227941)) (node (lf 120409073885339) (lf 833265998702641304) (lf 121510733439179) (lf 3473751)) (node (lf 1876137) (lf 47834058006599) (lf 1892455) (lf 9663963152))) (node (node (node (lf 112710479093899) (lf 15435874339) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 14027432077) (lf 1103514964915290292)) (node (node (lf 47832446984211) (lf 15369683030) (lf 47832446984211) (lf 47832446984211)) (lf 7852171315) (lf 14295916693) (lf 3309875)) (node (lf 121506840682645) (lf 103366643761306) (lf 6241869853) (lf 3309923)) (node (lf 96218610196615) (lf 118211393151111) (lf 7047274569) (lf 10200793112)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 15638143177) (lf 129758144315562)) (node (node (lf 3288604689) (lf 13087719478) (lf 3288604689) (lf 3288604689)) (lf 11812593834) (lf 663631) (lf 3187075)) (node (lf 84122774184073) (lf 1396146674501828646) (lf 118761685926086) (lf 3522881)) (node (lf 2214846481) (lf 4094042145) (lf 6376054815) (lf 3506545))) (node (node (node (lf 13355786375) (lf 12482723870) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 113813212455051) (lf 7047094321)) (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 97318457376912) (lf 63228026183699) (lf 3211543)) (node (lf 50029859659795) (lf 3825655849) (lf 119311441666201) (lf 3375437)) (node (lf 811043) (lf 11953940565911115726914) (lf 8634112179769926238370) (lf 3506557))) (node (node (node (lf 5033385995) (lf 12483584058) (lf 5033385995) (lf 5033385995)) (lf 8633913991695816810658) (lf 7315497035) (lf 133605898215603)) (node (node (lf 117108525703317) (lf 15705071722) (lf 117108525703317) (lf 117108525703317)) (lf 133603213615283) (lf 8929206034056095482002) (lf 3162407)) (node (lf 981870491076804746) (lf 32439015923739) (lf 990912328639266970) (lf 3359067)) (node (lf 1026919682631073954) (lf 56630687948871) (lf 1612345848116297798) (lf 102264245534736))) (node (node (node (lf 918828892453707914) (lf 16241279011) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 8707854109071898132620) (lf 16443580633)) (node (node (lf 47832446984199) (lf 14630559834) (lf 47832446984199) (lf 47832446984199)) (lf 7852236853) (lf 14832803989) (lf 3424567)) (node (lf 121508719730829) (lf 4094124085) (lf 6241755165) (lf 3457383)) (node (lf 127004935774343) (lf 8486430125394151096454) (lf 15638257833) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 113260167282716) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 50033081294923) (lf 893035)) (node (node (lf 114910844690577) (lf 12214640694) (lf 114910844690577) (lf 114910844690577)) (lf 3288719405) (lf 663569) (lf 3293443)) (node (lf 101715094462601) (lf 101717107957927) (lf 118761685827734) (lf 3227973)) (node (lf 270365) (lf 175925887369248) (lf 6241787937) (lf 3424627))) (node (node (node (lf 891803995751907463) (lf 14362001438) (lf 891803995751907463) (lf 891803995751907463)) (lf 90068884532266470469812234) (lf 129207314800843) (lf 202317119488048)) (node (node (lf 12013707411) (lf 13826023502) (lf 12013707411) (lf 12013707411)) (lf 63225610018867) (lf 133605092925651) (lf 3326235)) (node (lf 50031738707979) (lf 11511025036863824265240) (lf 1794139) (lf 3490127)) (node (lf 1859747) (lf 1679561) (lf 827491) (lf 3408255))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 7315628109) (lf 133605831098546)) (node (node (lf 1237015) (lf 119860592590926) (lf 1237015) (lf 1237015)) (lf 133602945163411) (lf 7852433491) (lf 3309867)) (node (lf 1286173) (lf 1414162721943142426) (lf 120410617757850) (lf 3318163)) (node (lf 30239724199943) (lf 98531217785703672605851654) (lf 128108608643271) (lf 117657408552976))) (node (node (node (lf 5301854225) (lf 11677491246) (lf 5301854225) (lf 5301854225)) (lf 15906218125) (lf 5436465223) (lf 1777849)) (node (node (lf 100615582834823) (lf 133055537627226) (lf 100615582834823) (lf 100615582834823)) (lf 16443154611) (lf 48934106587207) (lf 3211577)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 121510666338508) (lf 3309929)) (node (lf 127005875298439) (lf 5973286983) (lf 59930565173323) (lf 113259898847256)))) (node (node (node (node (lf 188423) (lf 15369207836) (lf 188423) (lf 188423)) (lf 15637749897) (lf 50033081278475) (lf 892973)) (node (node (lf 936845490254913676) (lf 133053121708086) (lf 936845490254913676) (lf 936845490254913676)) (lf 3288719377) (lf 114912656949392) (lf 3449251)) (node (lf 7969822186296669536392) (lf 828762948696850582) (lf 5973401673) (lf 3162439)) (node (lf 88521223381137) (lf 614467) (lf 1585318752055590944) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 15435874334) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431499) (lf 8634058124478226456770) (lf 63228563054643)) (node (node (lf 14161207443) (lf 14631329882) (lf 14161207443) (lf 14161207443)) (lf 63225610002451) (lf 133604958691475) (lf 3490079)) (node (lf 102814874558611) (lf 12416639145) (lf 12765570287955625001034) (lf 3342675)) (node (lf 1417379) (lf 1876173) (lf 1876195) (lf 3539327))) (node (node (node (lf 909820593553113227) (lf 14630469667) (lf 909820593553113227) (lf 909820593553113227)) (lf 4094042157) (lf 15906480331) (lf 13724904574675183108148)) (node (node (lf 47830836387863) (lf 128656685744206) (lf 47830836387863) (lf 47830836387863)) (lf 8929061900174174208146) (lf 7852499029) (lf 3457327)) (node (lf 88521223397525) (lf 102816351084699) (lf 761947) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 127008023060679) (lf 127558852821158) (lf 126453501706256))) (node (node (node (lf 5301985291) (lf 119858445107246) (lf 5301985291) (lf 5301985291)) (lf 3288719403) (lf 114363102478534) (lf 7852499005)) (node (node (lf 118209782145159) (lf 15705350250) (lf 118209782145159) (lf 118209782145159)) (lf 12685058197) (lf 12617996333166656897094) (lf 3473723)) (node (lf 2080595991) (lf 499757) (lf 778331) (lf 3457387)) (node (lf 8486322024707295297670) (lf 7047159881) (lf 1630362445917274154) (lf 15369175064))))) (node (node (node (node (node (lf 1138823) (lf 10469269532) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 14564335817) (lf 129758144512202)) (node (node (lf 9961593097067841011718) (lf 133052584837166) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 96768768688294) (lf 1712209) (lf 208914457788476)) (node (node (lf 963870385950048390) (lf 133056611369066) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339772796967) (lf 119311441748119) (lf 3408193)) (node (lf 2214846493) (lf 103915929829532) (lf 6376087631) (lf 3408241))) (node (node (node (lf 4765048839) (lf 1335326) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 99740291233316286277107722) (lf 7315726417)) (node (node (lf 3422740499) (lf 119859250413626) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 63228026216531) (lf 3211535)) (node (lf 50029859676187) (lf 100617260679318) (lf 14564384981) (lf 3195211)) (node (lf 319523) (lf 1728707) (lf 106994141352965631956762658) (lf 3391869))) (node (node (node (lf 352267) (lf 12214255651) (lf 352267) (lf 352267)) (lf 129204361715851) (lf 1679437) (lf 134706483716307)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 8043744303020015894674) (lf 3260709)) (node (lf 120409073868947) (lf 1531963) (lf 121510733373595) (lf 3490135)) (node (lf 1482925) (lf 56630151028807) (lf 57731273482311) (lf 10939924496))) (node (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 15906611405) (lf 2007273)) (node (node (lf 30238650327047) (lf 126458199326806) (lf 30238650327047) (lf 30238650327047)) (lf 4094107701) (lf 14832836821) (lf 3326259)) (node (lf 121508719763613) (lf 846779546229620890) (lf 761941) (lf 3342691)) (node (lf 127005338443943) (lf 127007486173319) (lf 7047274537) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 14564270217) (lf 1062978719843958954)) (node (node (lf 82209907429036952849055752) (lf 113261912113206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11812593830) (lf 5436465169) (lf 3195139)) (node (lf 119307280507029) (lf 1396146674501828630) (lf 972895731106496662) (lf 3547567)) (node (lf 2214846481) (lf 3825606689) (lf 6375989279) (lf 3539313))) (node (node (node (lf 11208417415) (lf 548894) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 129207314784459) (lf 202317388120144)) (node (node (lf 5570453523) (lf 128655343566906) (lf 5570453523) (lf 5570453523)) (lf 97318323159184) (lf 102157552558725185994768402) (lf 3277079)) (node (lf 32437673615371) (lf 3825655833) (lf 14564384921) (lf 3359055)) (node (lf 1368227) (lf 1646787) (lf 8929260084949279064226) (lf 3539325))) (node (node (node (lf 5033517067) (lf 1597475) (lf 5033517067) (lf 5033517067)) (lf 8633859947400709554314) (lf 5167996941) (lf 134156727894226)) (node (node (lf 117110136316053) (lf 16241279043) (lf 117110136316053) (lf 117110136316053)) (lf 133602810945683) (lf 1744981) (lf 3309863)) (node (lf 981886983818403986) (lf 1414163272303001642) (lf 120960977617050) (lf 3391835)) (node (lf 1368103) (lf 47834057990151) (lf 1612345848116297766) (lf 9664225296))) (node (node (node (lf 2080514055) (lf 16241680498) (lf 2080514055) (lf 2080514055)) (lf 15906250925) (lf 1695823) (lf 16443580601)) (node (node (lf 84023517546404981246148614) (lf 15369715802) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12416622771) (lf 16443416725) (lf 3473719)) (node (lf 6936696433977169445004) (lf 4094124077) (lf 761885) (lf 3506535)) (node (lf 100617059360903) (lf 8486466154191170060422) (lf 15638012073) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 11879653513) (lf 58829174317131) (lf 7315742765)) (node (node (lf 792721505079361672) (lf 15369420854) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719401) (lf 114912858316945) (lf 3326211)) (node (lf 6789122479188201341064) (lf 101717107957911) (lf 118211594469526) (lf 3260741)) (node (lf 2214797329) (lf 175925618933792) (lf 5973352481) (lf 3277173))) (node (node (node (lf 84122371432583) (lf 14630469662) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 120410416439435) (lf 1990771)) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (lf 63225878454323) (lf 118211795902611) (lf 3490077)) (node (lf 85231410240267290920763402) (lf 101717107974297) (lf 51133398278171) (lf 3539279)) (node (lf 368681) (lf 1745097) (lf 860261) (lf 3441023))) (node (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 100344827939109294114947084) (lf 2007157)) (node (node (lf 17044108140563) (lf 13825253454) (lf 17044108140563) (lf 17044108140563)) (lf 133603213598867) (lf 6241853525) (lf 3326251)) (node (lf 33537319477261) (lf 103916399648939) (lf 1810525) (lf 3375457)) (node (lf 56628540203047) (lf 118211393167559) (lf 128108608413863) (lf 119856431841296))) (node (node (node (lf 5301985297) (lf 13087653934) (lf 5301985297) (lf 5301985297)) (lf 8707709976289488486540) (lf 5302214727) (lf 134155989614776)) (node (node (lf 118207768879239) (lf 15435874405) (lf 118207768879239) (lf 118207768879239)) (lf 12685090997) (lf 48934106587159) (lf 3326265)) (node (lf 8117414155484147122316) (lf 4094074909) (lf 121510666338460) (lf 3342697)) (node (lf 6715398561535624495238) (lf 7047028807) (lf 58830516477995) (lf 117657945423896)))) (node (node (node (node (lf 319495) (lf 126454307012636) (lf 319495) (lf 319495)) (lf 8560118009301034123400) (lf 58829174300683) (lf 130307900154029)) (node (node (lf 936845490254913672) (lf 12482797626) (lf 936845490254913672) (lf 936845490254913672)) (lf 401453) (lf 1728595) (lf 3482023)) (node (lf 7969822190145161576584) (lf 101167352135846) (lf 5973401625) (lf 3211591)) (node (lf 10805805208) (lf 680003) (lf 1585318751787155488) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 15704342558) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167038635) (lf 8043708269824413548682) (lf 1666395641519816786)) (node (node (lf 12013756563) (lf 827459) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 133605361377491) (lf 3522847)) (node (lf 120407060603027) (lf 12416639129) (lf 12765570287955625000986) (lf 3359063)) (node (lf 1482915) (lf 1876181) (lf 1908965) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 14631067738) (lf 86321394720907) (lf 86321394720907)) (lf 3288702989) (lf 13758980237) (lf 16443662549)) (node (node (lf 47832447000599) (lf 133054732320846) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 14564368595) (lf 3522863)) (node (lf 121506840682651) (lf 846779546229620890) (lf 6241869853) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 118210990497927) (lf 127558852591782) (lf 128652524994576))) (node (node (node (lf 3154370567) (lf 11677769774) (lf 3154370567) (lf 3154370567)) (lf 3288719399) (lf 114363102478534) (lf 7315628093)) (node (node (lf 819738705199775878) (lf 16241279077) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443220149) (lf 12617996333166656897046) (lf 3506491)) (node (lf 10551960966121102983190) (lf 499741) (lf 778327) (lf 3506539)) (node (lf 1384489) (lf 14027399367) (lf 1630361895557480490) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f22484c4bf0a19 0x11e2485c2a30536 0x243e246890d8b02 0x1202488c4070781) (w 0xffc2404913890e 0x1cc3ee4915890a 0x24663d98768922f 0x1c1448dc7b30d71)) (q (w 0x1c1248fc17f123b 0x4cc0bf49218f66 0x249624b84809247 0xe5c386c6a30e19) (w 0x24a60918362924f 0x176a495c2a3072d 0x14b41e0492d8b56 0x24c63d986d8925f))) (q (q (w 0x24ce0c885830b3d 0x24d647881331159 0x1a2249bc91b0ead 0x1d5a49cc6a50f62) (w 0x24dc499493b8f66 0x24fe3d987b0927b 0x250e34489418eae 0x1ecc37c49458b3e)) (q (w 0x252624a87c2928f 0x6e438c87550d91 0x1db24a6c3ad1297 0x253e2e9876d8d3e) (w 0x1b6249ec93d02fd 0x10d42a546d99242 0x254e1e1848492a3 0xc824aac50b0909)))) (q (q (q (w 0xf9424249578652 0x256e25f854a92b3 0x120c4aec4591221 0x258622c848292bf) (w 0x1ec44b1c7b30f09 0x125c24c83c092cb 0x3c416a832092cf 0x25ae35186be92d3)) (q (w 0xa42355c75f0d55 0x25be0f7896d848a 0xd924b8c1d70505 0xb4c19049738442) (w 0x25de243848292eb 0xe5a4bcc2d306c1 0x1eec344497b8536 0x25fe35e86a112fb))) (q (q (w 0x260627e83c30905 0x260e41482451059 0xc9a4c2c0d50641 0x11f24c3c5d3039e) (w 0x3dc28a498992ce 0x257e4af84849317 0x20da4c6c4370909 0x177a4c7c57d0b06)) (q (w 0xb5c00c499183e6 0xf8c47849938366 0x1e84370499591c2 0x6e416086c10dc3) (w 0x26661b88390932f 0x266e1ff84070a29 0x1da631789630ed1 0xb62494c36b1251))))) (q (q (q (q (w 0x251c382499d85de 0x205421a8820933f 0x7c42ee49a19032 0x22e442d80189347) (w 0x269e3af875c934b 0x26ae2ce89a98e16 0x1cd24d6c78b0e65 0x1a7437647358ebe)) (q (w 0x1bb649b859c8d3b 0x26be3d387a90e0d 0x26c609f81430031 0x1d5c4d9c7b30e99) (w 0x26de3d486fa936b 0x26c445349b98d76 0x624ddc8a1109a 0x50442fc8bd10be))) (q (q (w 0x26ee4dd8145027a 0x2136450884d0031 0x1b2c1d686990e35 0x26fe1f1847c937b) (w 0x24ba4e0c7b70d11 0x1a7c36e492f8a52 0x270e19483108dbb 0x53e0a8800f029d)) (q (w 0x546419858d11a5 0x5442c7858b1069 0xe941d3854a82a3 0x1c143d986e8938b) (w 0xd424e4c311138f 0x16e42fc49cb8562 0x1a8437849cd8b6a 0x273e3cf87428de3)))) (q (q (q (w 0x41a4e8c7b30e7d 0x212400c49d38172 0x1a8c36f4849911a 0x275611c828c8dbf) (w 0x1d5a4ebc1f1064d 0x1ea43d349d993a2 0x1a8635086bc93b7 0x1af6472885b0399)) (q (w 0x1b2a42dc7110759 0x252a34cc1b90d32 0xa42174c3ad05d2 0x170c32846cb8486) (w 0xd824eec5bd1297 0xe524efc36300ae 0x130428849e19352 0x6bc0d9832693c7))) (q (q (w 0xe8c1d3851693cb 0x27a6122860c93cf 0x1baa4f5c0bf0031 0x15c00c46eb936e) (w 0x27be2d5860893db 0x16724f8c1f1051d 0x1ecc39749f38afe 0x1d3a4fbc75713eb)) (q (w 0xf8c24149f98f52 0x27f61eb848293f7 0x34a4ffc63d0ba5 0x280617e84ed02d6) (w 0x152a501c3a307dd 0x7c41484a05886e 0x12041f7805b140f 0x129c4784a098906)))))) (q (q (q (q (q (w 0x24843d84a0b920a 0xdfc506c689072a 0x20b43658018941f 0xdfc40546cb9062) (w 0x284e1bf88209423 0x28561d183a90bc1 0x285e42288770031 0x27964f389e50031)) (q (w 0x215e45a88570031 0x28662bf85831069 0x20fa50dc5831079 0x287e4208a1d8b46) (w 0xbcc0694a218b06 0x28962c1883a9447 0x193a513c583104d 0xa32514c5bd0b86))) (q (q (w 0x187c3054a2b8486 0x1442516c42b0476 0x14a62948a2f896e 0x1eea0fcc1af03f1) (w 0xb441904a318ebe 0x116424e4a3381e2 0x28d62418485080e 0x16c251bc69f0f11)) (q (w 0x28e600980590c1a 0x28ee13382730c19 0x28f62e084630c49 0x28fe1db83bb0939) (w 0x120a520c7b30ef1 0x8ac1a94a4387ce 0x127c2aa4a4586ea 0x2926149828e948f)))) (q (q (q (w 0x25a3cac79f0f29 0x1ecc3c84a4b80a6 0x29361f284828f23 0x143e1d183a70a1d) (w 0x293e44981d711e1 0x29462fc8a410f49 0xd8a10dc21b0821 0xa32529c2ef05ee)) (q (w 0x1e843454a55846e 0x6e400286c114af 0x296e112822d14b3 0xfa3c9c7a90f25) (w 0x1a2c002440f881e 0xffc501468b8d1a 0x1a943bc85fa8d1b 0x29764ed87868ef3))) (q (q (w 0xc4a52fc0310905 0x1202375c34f0dd6 0x942346c4850d1a 0x1ea436d425184ca) (w 0x298e270857a94c3 0x12124b9c36b12e5 0x1a8c3804a658852 0x15bc1ba86848d47)) (q (w 0x29a621a895894cf 0x16ba535c1d70ba5 0x1e922d7c1b50b7a 0x29be1a88a6d928e) (w 0x1842538c4390909 0x1212539c05700b2 0x258c3974a75886a 0x258e34f87088e5f))))) (q (q (q (q (w 0x29de2c085831065 0xa4253cc98f086a 0x9141464a7b8442 0x1e264b1878894fb) (w 0x15524b1c2bb0c89 0x20c253fc1470982 0x289e51380190b06 0x153a540c5831051)) (q (w 0x160c41f4a83828e 0x2a1e3c5877c950b 0x99c544c26b0519 0x2a36106828c9517) (w 0x17f2547c2bb06a1 0x1ea43bd4a918456 0x2a5627184c89527 0xd3a54bc5a30bfd))) (q (q (w 0x29843bd4a998d46 0xe941d385548ef7 0x1ce63d0873894c3 0x1c44392c7a10e49) (w 0x155254dc3ad0846 0x100c10f4a9d886a 0x18543434a9f880a 0x2a8e25f85549543)) (q (w 0x1daa552c6150c65 0xf8c2424aa78f3e 0xbc01985169553 0x2ab627383c09557) (w 0x2abe230899b0a22 0xaba558c0570519 0xf9428b4ab3838e 0xa0c2e485fa956b)))) (q (q (q (w 0x1e1436d877d0c62 0x1bf4352869b0d3e 0x18541a986f90df6 0xaaa34dc22b06ea) (w 0x11fa155c2ad0382 0x16424042ad8852 0x1bf612382908d3f 0x17f23beca510d0d)) (q (w 0xe8c2424a51950e 0x2ae610781f8956f 0x6255dc3270642 0x2ada3f4c7f30fd2) (w 0x1e943434ab7874a 0x295c38846a58d4a 0x296252bc3ad000a 0x6255ec2b30572))) (q (q (w 0xb4c19341bb8376 0x2b06194831e957f 0x21f2561c2d306d1 0x1faa562c87b0b0a) (w 0x16b2563c871065e 0x160443c45ad8b7a 0x2b2e20083ea9593 0x15e2566c9e10b35)) (q (w 0x167a2bbc5770776 0x1642424579892a 0x2b463af878c959f 0x262a569c4bf0a21) (w 0x13ac3274ad5925e 0x2b6625c854f15af 0x1f2a56dc43508f9 0x2b7e4388add80e6))))))) (q (q (q (q (q (q (w 0x2b8623084690135 0x2b8e2aa845b0a9d 0x2b962c680dd02fd 0x16ba573c2d30ca9) (w 0xb1c1904ae98bb2 0x2bb63d486ba95d7 0x1ed2577c9430b35 0x1a2429e8af193f2)) (q (w 0x2bd62be855d15e7 0x2bde20a841d14ad 0x2be620483ff0bbd 0x153c2a580590881) (w 0x2bf61bf839295f7 0x2bfe2ff834d0c89 0x1a9629e86a50e99 0x2c06285850909e1))) (q (q (w 0x167a581c6150bf1 0x1d3a582c50113b2 0x128452b4aed95da 0x179c0ee44a18952) (w 0x15020eec5d30b9a 0x732583c41b024e 0x7cc0f380190472 0x2c2e092817e9613)) (q (w 0xe941e084b3087d 0x2c3e1f18516961b 0xa42588c55d0a81 0x1ed43444a8d951a) (w 0x2c5620984809627 0x109434b87030e55 0x2b443ae4b17800a 0x179c150863095a3)))) (q (q (q (w 0x1c643aa86c90372 0x1364176837d075a 0x1e143d286810d0e 0x2c6e16986509633) (w 0xde458ec2eb0725 0x16741c68686963f 0xde458f86829643 0x1794249862e963f)) (q (w 0x18c410583969647 0x2c963c287050542 0x166c0dc84d91379 0x21fc4218875164a) (w 0x26f624984910eae 0x1a02592c1911051 0x26f654087a5137a 0x16744de83790d0d))) (q (q (w 0x26f63d287571502 0x27de2cf89f708f1 0xd92378c6f10e8d 0x12343174b2786d6) (w 0x2cae02f805c9653 0x2bba596c2491585 0x8340fc4b2f8aba 0x2cce0c587ea9663)) (q (w 0x15941b581771015 0x1d1a59ac6810d06 0x1404518c6891462 0x25fe4bf8922966f) (w 0xc9259cc56f15dd 0x1ed259dc1e90676 0x1a2459ec7a70f52 0xeb25a0c681167f))))) (q (q (q (q (w 0x1e94341471b8e36 0x2d1601985dc9687 0x16ac5a3c65f0c9d 0x18940e085f09693) (w 0x194c28883170cee 0x22041dd865f0a4e 0x70c2f886769697 0x25a5a6c2d9133a)) (q (w 0xd1424e8111022a 0x17c41b286770d3e 0x704137827304ea 0x645a682cd0c4a) (w 0x194c28886030176 0xeec32f85270c9e 0x180e4d78686868b 0x1e2c5a7c7b90d11))) (q (q (w 0x1da63b485cc96a3 0x22044228b4b0689 0xfbc242434590ee 0x26f21a2c877068a) (w 0x157412a8689127e 0x220441486250322 0x2c121f7c3bb0c26 0x18ca49fc0df0332)) (q (w 0x1d5c3c287a51642 0x2c1634487b10f66 0x161c309848d0aba 0x1ec449d85989643) (w 0x12342c386890aba 0x1d1e3af87469277 0x1a1a59bc0eb166d 0x264a59ec689167a)))) (q (q (q (w 0x2c8443c4b4b8492 0x92a1a2c87d068a 0x1ef2590c2d9001e 0x2d4e34483550d46) (w 0xd44536ca6d0d0d 0x640a4887306ea 0x202c09182b1017e 0x194c42288771362)) (q (w 0x15542a5855709d6 0x621a2c613068a 0x14441f680bb0872 0x1e9434049b18a1a) (w 0x202c3d885650f66 0x9cc13a81770d12 0x10e400c8625017e 0x184c43b8881108a))) (q (q (w 0x2d5e3d48b1296ab 0x15402c8b3f1669 0x21f45628b55087e 0x19541dd861310ee) (w 0x193c27584ef0cae 0x27ac2a74b358c02 0x13ac4d88b350876 0x2114327865509d2)) (q (w 0xd161a2860110ee 0x27ae3b0870d15f9 0x1ef4379c70f0de5 0x144259ac689061e) (w 0x149c5aac50d0062 0x2d6e243847c96b3 0x16625aec33f0ced 0x25943444b5f9286)))))) (q (q (q (q (q (w 0x2d6456283ee92cb 0x2d1a5acc87d068a 0x1eb434346018c02 0x166c3d6c75d0ebe) (w 0x202c3098a11032a 0xdd41a84b618afe 0xc3c075882896c7 0xca419f86e910e2)) (q (w 0x17c44de86770f66 0x18940e08255032a 0xac440586131102 0x21ec5b0851f0fd6) (w 0x139c2758b550ca6 0xeec2a585570ae2 0xd163008b59068a 0x18063178ad10b31))) (q (q (w 0x21ca374c35d0495 0x2d241a24b5986c2 0x2d863798312868b 0x2d965aa83ed0a19) (w 0x604149809d0f91 0x2c62046c633011a 0x1d5c3c285991646 0x21d434487b10f66)) (q (w 0x1234441887f1086 0xc925b3c48110f2 0x2d9a5b4c0330062 0x2d025b5c55d0afa) (w 0x184c5b54b6d8cae 0xf04231845d088e 0x2dae4408877068a 0x7e25b7c48d0c65)))) (q (q (q (w 0x2dc618f8321005e 0x21f2374c0570dd1 0x119c22e8b6b0a96 0x220443b83450782) (w 0x7ac5a58b2096d7 0x17b42ed85dd0066 0x195430882f5039a 0x187c5b585ab0c9e)) (q (w 0x21141a283c108ba 0x2d9a1a2c8771102 0x29b41a74b218c26 0x26d42ce4a6d86e2) (w 0x2dae592859c96cf 0x2d661b5837116b1 0x111c231855d1641 0x2d6459e4b738afa))) (q (q (w 0x157413486110c9a 0x184c4408b730c4a 0x12025acc57d068a 0x15f41f74b7388c6) (w 0x220443b845d0782 0x2342cf43ef96b2 0x1cfc3d987570f0a 0x236246857f09fa)) (q (w 0x514405856f1641 0x191c30880570496 0x119c2a8857f108a 0x118c22e84470c3e) (w 0x220443b84b90782 0xfbc43e84bf10f6 0x3ac0bf473f868a 0x1c3c35f882916b3))))) (q (q (q (q (w 0x2c8434485930f7a 0x1544091857f10e2 0x21e41e6808d08ce 0x11ac22e84470902) (w 0x12fc43d888308c6 0x12e41e08613093e 0x21dc1a283ef10fa 0x146439f8b5d1102)) (q (w 0x1da42f1851f0fd6 0x1c643aa87650b52 0x23428e851b075a 0x18dc2f98875093e) (w 0x12341e6887f1086 0x111c235848110f2 0x12e41e0845d08c6 0x12fc43d888110ee))) (q (q (w 0x220c1a283ef10fa 0x1e84388408d8c26 0x18ba1f7c3ad0ec6 0x1d543cc46bf92ca) (w 0x19dc18a899c8e23 0x1cfe05e8320862b 0x732590c031064d 0x138c33083c10c3e)) (q (w 0x17b40f585dc96eb 0x1984164865096ef 0x60405087c896f3 0x1d642cc859b092a) (w 0x157434087a70f52 0x27b42a847a78afa 0x8343d3887d098a 0x177430881ed0422)))) (q (q (q (w 0x1174233846308d6 0x138c5ba83c10bda 0x21dc44088450cae 0x2342d583450c26) (w 0x14145a583148f4f 0x178c2ed85dd07d2 0x184443c848d0c02 0x131c22e8463137e)) (q (w 0x21dc44088450782 0x1e9c32880c30c26 0xc561a2808d0b56 0xf5432e87110e41) (w 0x123424982ed004a 0x166434084fd09fe 0x1ea43ab87a50e82 0x1a943a6874f0f66))) (q (q (w 0x9a430884130a7a 0x133c25a862510f6 0x15f42ae83150776 0x220443f88750a6a) (w 0xd1424f86130c6e 0xc5604685ab0b8a 0x187c30886e90aa1 0x12e41e0845d08ce)) (q (w 0x194443e86018b56 0x2342d587a7062a 0x21144408877068a 0x1ba638a83ac862b) (w 0x15742be861316d9 0x21e42468b048e23 0x131c22e8463137e 0x14d404686130782)))))))) (q (q (q (q (q (q (q (w 0x220443b855d0afa 0x202a38ac3450186 0x16740ab818102f2 0x1c5c1d6849108ae) (w 0xbb432e87970f06 0x1cb43ab87a50d02 0x14f4352874d0f66 0x9d428e86110826)) (q (w 0x189443d826904e6 0x133c25a84e509c2 0x1c4432887150776 0x21fc43a857d0aba) (w 0x16ac24f86130c6e 0x22041a28315011a 0x17740f6801882af 0x18442a885ed00ae))) (q (q (w 0x194422e846716ea 0x12e426286010782 0x2204422815710fa 0x2342d5834510ee) (w 0x177401983ea811b 0xf9c2f041578bb6 0xd162f1862e862b 0xd4c22bcb570df5)) (q (w 0x1bee17f83628c03 0x2c52388c4390901 0xdc41a74715890e 0x1d063ab859c8e5b) (w 0x248c35c87b30aba 0x1e9e59988288d73 0x21dc422801901e6 0x2c160cd87c893db)))) (q (q (q (w 0x244c2ce8481092e 0x1a243d887b30eae 0x2cce215857d0aba 0x2d9428c893b10f1) (w 0x21dc1e08b3310ee 0x2b24344493b9102 0x16643ae875f0f76 0x2b245b2848d0a32)) (q (w 0x155c230848110f2 0x24ec43e842f0a96 0x1d7644088770782 0x27ca3ddc42b0901) (w 0x1f243d9819b0eae 0x1a2424384970f62 0x21ec2bf842b0902 0x2bdc07285029277))) (q (q (w 0x16a42e981db0942 0xeb438c87550eca 0x243c28e851b083a 0x1d0c3b587330b32) (w 0x1ecc3cf878b0eae 0x15fc3d887b70f72 0x1076344848d079a 0x210c43a893b10f2)) (q (w 0xf0422385f310fe 0x21c4441888110ee 0x1d0e2ae887b0afe 0x1d5c4f981871051) (w 0x123434487b10f66 0x1184405848110f2 0x10bc2a585570ae6 0xf042bf874310fa))))) (q (q (q (q (w 0x18dc43d888110ee 0x7c2e947438eba 0x1d9436785a903ba 0x146c1d687190eaa) (w 0x1d5c3b585990a3a 0x1ec43db87b30f3e 0x15fc43f884310ea 0x17c20eec48d079a)) (q (w 0x77434449f38426 0x17cc31b893b10f2 0x15fc1828883088e 0x1a2249dc55d10f6) (w 0x21e40ee887b0afe 0x152c2ab84610902 0x18dc49d887d085e 0x21dc1e084470be6))) (q (q (w 0x220c3ae887b1102 0x194a0eec743060a 0x1a023a1c6610592 0x1074438475d8cae) (w 0x107643f884310ea 0xeb249dc5a10b99 0x162434447198e32 0x2cce0c3859a9593)) (q (w 0x1d025abcb2515dd 0x1be42ae818b0f66 0x1fac2c4813306aa 0x120407c84871052) (w 0x9241108873169a 0x2ec4d880190c1a 0x149c2888b5516ca 0xac443b8881108a)))) (q (q (q (w 0x1d063af87508df3 0x1ec43d9875716d5 0x121c2ae87518d12 0x2d3629a8ac50902) (w 0xf3448784150839 0x21cc1698b4d10f2 0x18dc30682210e5a 0x1574158808d0be6)) (q (w 0x1ccc3de870f0e02 0x21ec34487b90f16 0x107629a8ac51106 0x12442e686271631) (w 0x2bbc2ce851d09ea 0x1dac3d887b30eae 0x2c9434487b70f3e 0x1d3c20e84130a7a))) (q (q (w 0x157434487b50f52 0x2b1443f884310ea 0x1be4441887b0a6a 0x194c32785a1011a) (w 0x155220ec1dd0cbe 0x15c2aa46f98292 0x2ec4d880190c1a 0x1c06293851116aa)) (q (w 0x48c1ae8b5310e5 0xac430685550442 0x243c5a887328e1f 0x104c21a8879079a) (w 0x15fc32f86530e1e 0x107443e870110f6 0x220c0468877108a 0x7760ee865f0ca6)))))) (q (q (q (q (q (w 0xc3a20ec9210e99 0x334278470181d6 0x1cb64f5859a8e1f 0x1824303805b087d) (w 0x1d3622b83508e67 0x157456489410b39 0x1a24578853e8e9f 0x1e2e1e684788ed7)) (q (w 0x623cfc3cd121d 0xf8c28647a98176 0x1ece5a481dc8f63 0x55c55587a90a21) (w 0x21dc33486670bba 0x10ac42286550c9e 0x21dc44087b30782 0x27bc2d5860700b6))) (q (q (w 0xe5a0eec08d03ba 0xea42d74667865e 0x1ea605a8a228b5f 0x16b23d9c3a315d1) (w 0x6cc16e45ad836a 0x7de0d781f685bb 0x131a0fec1af03f9 0x170c33244c7874e)) (q (w 0x16c60da85b08ccb 0xb6a1f5c3a307d5 0xe9c26542db8366 0x92e0d8824a8997) (w 0x93a126c1b10499 0xe9421f424f8362 0x13261d384c8887f 0x7ea266c3a70999)))) (q (q (q (w 0xe8c1f641fb835e 0xb660d982d887db 0x110a129c1b104a5 0xe942204443874a) (w 0x10f61d2843c8883 0x2572222c3a50889 0x16fc2f847b5874a 0x18962e086248be3)) (q (w 0x188a310c5c10c41 0x6cc4ce46238b82 0x1ee61d38a948f6f 0x2b2a128c1b104a1) (w 0x6a411948458746 0x109e1ce84268467 0x108a212c39d0849 0x6a411a4423873a))) (q (q (w 0x17a62db85e8846b 0xb0a32ec5bb0cb9 0x6ac16042c38356 0xafe0d582be8583) (w 0x12ba258c39f0961 0x6a411844af873e 0x7860d381e08463 0xf520efc1a703bd)) (q (w 0xe6c1e943d58736 0x169e0d685a687a7 0x16a22d2c1ad0b49 0x3cc29445a9835a) (w 0x24862c489228a53 0x2c42491c0f51675 0x6ac4cb49418afa 0x265e4f38aae92bb))))) (q (q (q (q (w 0x2c5a4cec1b11611 0x209c36549b1873a 0x27ae0098a088d97 0x296a504c1b51471) (w 0xe7457b4a238352 0x27de2c089f69473 0x128252dc57d165d 0x160c49e44a1873e)) (q (w 0x1d3e2c1874e927b 0x1249fc51f127d 0x1a5c00246958d2a 0x1a3e34780048d2f) (w 0x12348c6910009 0x1b040dc40058d26 0x1b0636181b88d27 0x6e2361c6c50371))) (q (q (w 0x1b240dc46c58d8e 0x1b1e38983ac8373 0x1a221d6c7170759 0x1d7c35b46898f7a) (w 0x1b263d087628d6f 0x1b32389c7a10e39 0x1e8436846cd8f42 0x1c5e3d187268da3)) (q (w 0x1b02347c7a30d1d 0x1e8c36346c18f46 0x1a463ce86908d8f 0x1ba2361c79d0d85) (w 0x1e0c00246e98f3a 0x1b163c186c4800b 0x1c821d6c7830759 0x1d5434a471d8eaa)))) (q (q (q (w 0x1c663aa87188d2b 0x1b5a35ac7030d69 0x1c0c37346d78e06 0x1bde38186f68dcf) (w 0x6234bc7030d2d 0x6fc00c41af835e 0x6d60da8018837f 0x620d2c1a50031)) (q (w 0x6cc00c41b18362 0x6f60de80188367 0x62381c8510031 0x209c00c472190c6) (w 0x1d5643380188e4f 0x623afc86f0031 0x21ac00c47639012 0x663e380188f07))) (q (q (w 0x732005c00b0399 0x540e640118022 0x73642981cc802b 0x16922d3c3a10b4d) (w 0xe842d445a58742 0x169e2da85a68b53 0x16a22d2c5b50b49 0xea42d645a98b6a)) (q (w 0x16c62de85b08f3b 0x6920dac3a90369 0xe6438141a5909e 0x1c8646187208e07) (w 0x1c9a0e6c8c50399 0x23243aa47279062 0x1d7e468875e8eab 0x1e0a3b1c8130ec5))))))) (q (q (q (q (q (q (w 0x1f4400c4783919a 0x1e862c68b588033 0x28223d1c00713d5 0x163459b47bd80ae) (w 0x20261e1847c8f8f 0x273c2a1817d0a05 0x209e58989c113f2 0x1e2a428c1f505b1)) (q (w 0x1854317478b8836 0x218e0948b6290a7 0x7e2433c3170f6d 0x2c0d9486b8056) (w 0x1d443c486f8022 0x93a462c8290f92 0x27ae1b4836304ce 0x1c12504c00f0182))) (q (q (w 0x24a429f4a959272 0x2c4c3d289f90d0a 0x259431949299272 0x2aae3c4863292cb) (w 0x1202557c6950dc9 0x138456b4ac58852 0x194427186549593 0x2c0c5438b4e9597)) (q (w 0x38c34b4ad7910a 0x1a62578c0e915d3 0x2c5456b4af786fa 0xf3c1e28a569613) (w 0xdc43c483949623 0x2cbe54a8396962f 0x131a59bc6030729 0x7d41924b3b8186)))) (q (q (q (w 0x2aae55583949693 0x194a5a6c6970e79 0x89c4a64b51893e 0x221430a8b3c96b3) (w 0x255e1588956967b 0x108a4b2c61512c9 0x5144394b63809e 0x2bf41c9880b06e2)) (q (w 0x2dd624f854e96db 0x5fa5bdc3e90a2d 0x1a125bec97d0d42 0x1c341c94b3f967e) (w 0x185420d86a496ff 0x2a5654a83929703 0x24a43c982b10c85 0x9a431249299626))) (q (q (w 0x181c5c2c6111707 0x1ec423d85af170f 0x37c27f4b898a1a 0x261615889849717) (w 0x15425c6c7190ee9 0x2e450b4b8f886a 0x13f25c8c51116aa 0x16450b495392a6)) (q (w 0x2d542a5854f0172 0x2e562598b938a22 0x25325cbc5490901 0x218a5ccc61d0c36) (w 0x1c8c1ea48638d46 0x104c2a54b9b8d2e 0x1cd42818479093e 0x2e764e0897d139e))))) (q (q (q (q (w 0x14425cfc435170d 0x106c5794ba1893e 0x2d7e2468b5e95e7 0x14325d1c6150d01) (w 0x243c29e83c3093e 0x143405e84ca974b 0xf742ed4ba78a2a 0x2eae24687509753)) (q (w 0x262a5d6c3370641 0x16ac303498b87d2 0x2ec62ae8baa975f 0x14525d9c3dd0a29) (w 0x112c23c4bb581f2 0x7434b4bb788a2 0x12c25dcc4790092 0x2eee27e85010152))) (q (q (w 0x2a42588bb90e79 0xf145dec4fd0a02 0x10ec2a84bbf8916 0xeb25e1c1431783) (w 0x127c39d81dd07e2 0x21d443f84fd1776 0x12e40ee43ad910e 0x2f1644088770782)) (q (w 0x12ba5e3c13f142d 0x2f26320863f015e 0x10ec217892f1721 0x220443b854b0a9e) (w 0x13040a18a169797 0x145a5e6c54b0aa2 0x1242134bcf81ee 0x117c04c4bd188f2)))) (q (q (q (w 0x1fac0ce892f17a7 0x1a5c28b80d7005a 0x1c6c0bf807b01aa 0x21dc243848b0b2a) (w 0x210c43a887f1102 0x15bc40585670ad6 0x2f3c3f54bd58036 0x167c23c818b0786)) (q (w 0x2e4403a87c917aa 0x16409f8829142e 0x152c2a784130246 0x15bc4058557097e) (w 0x27b407b87a68f93 0x27b607e8b7a8f4f 0x2f2c56a84c1142d 0x10ec217888110ee))) (q (q (w 0x115422585f896f7 0x2e4e25f8b929723 0x2f125e5c6990eed 0x50c2bd4bcf885e) (w 0x26a42cd4bd59546 0xed41db8bd497af 0x2f5625f81dd0876 0x19045e480af1699)) (q (w 0x50c55140af8c7e 0x2f060a48bc097b3 0x23413483b50c49 0x2f6e2d58baf0c22) (w 0x2f762f084030bb9 0x202c414856f1665 0x116c3994b33828a 0x1452399c5ab175e)))))) (q (q (q (q (q (w 0xbc416d4bdf87d2 0x5fa5f0c36906ca 0xac418746ed8dda 0x2f960a0836497c7) (w 0x1c141cb4be78492 0x2fae06380c497d3 0x2fb62a880c10991 0x2fbe05c80bf0641)) (q (w 0x131a5f8c3711419 0x13f25f9c43f001e 0x30c5044bf5879a 0x2fde49688829413) (w 0x2e825fcc2d313bd 0x11042a84ba181aa 0x2ff6169831e97f7 0x47c09080b101a5))) (q (q (w 0x15cc2b883c097ff 0x18442338b829803 0x1b4c1194b838c0e 0x250c2ce4c038d86) (w 0x2f44392885a980b 0x14741e6844b180f 0x302626b848d0f3e 0x15ac5c6cb8d0bd1)) (q (w 0x167c10383fd0ace 0x269c31786330b3a 0x302e5a7897d146e 0x1672397c72f0c65) (w 0x1eb62b783750f5a 0x17742ed803303ed 0xc9417782dc981b 0x137c3da4c0f864e)))) (q (q (q (w 0x12ac07185028f6b 0x14ac29383c09823 0x167c604859c9827 0x17cc1e68b9d02f6) (w 0x25f44d38b4f135a 0xaf4345417b891a 0x19e4438885b0c86 0x167c2ce80fd0a42)) (q (w 0x127c26087a7142e 0x2dec28685150fd6 0xf0c1e883c700f6 0x1fac0c5859e96f7) (w 0x92a5cec52f0a32 0x181c308861f00ae 0x2f4427a863e982b 0x216c36487250b4a))) (q (q (w 0x167428d851d0cf2 0x26b44d3861b1266 0x2d3c4be8c0b0f2a 0x1b260c8848d1382) (w 0xf0c60bc5eb0bb5 0x104c217890f0782 0x16840574c198c0e 0x16742b386791832)) (q (w 0x269c309807b0102 0x25f46058795135a 0x12342e289c1169e 0x2ea62f58ba8815f) (w 0x220443b8b95015d 0x221c421887510fe 0x2be43d887d1052 0x6e4508829f0729))))) (q (q (q (q (w 0x1ec0fa8695179a 0x2b1c19880d701b2 0x2db40bf85df0666 0x1c344b585050246) (w 0x1fac3b0854b0aa2 0x304c2978933085e 0x21ec05785190ce2 0x21dc24681910d92)) (q (w 0x210c43a887f1102 0x21f42f98829110e 0x146c2cc40af8b8a 0x10040ab46c98ace) (w 0x14c41e04a118bb6 0x21fc0bd4ac78a66 0x11e20bdc87d10ea 0x21fc209843b16f6))) (q (q (w 0x1a625b6c84310ea 0x18cc38d85e7053e 0x21fc5918b1f0c5e 0x181a58fc84310ea) (w 0x15ac58f861316da 0x1e540c8859d0ace 0x26b458989db1382 0x25f44d38b4f146e)) (q (w 0x123444386890e1a 0x5ec43d848d173a 0x269c2d7887d1052 0x2be057888312fa) (w 0x5ee27384611221 0x155c488c1911809 0x2be41480af091a 0x302a5b6cbed0a95)))) (q (q (q (w 0x171443a887f0322 0x2e761b8839296f7 0xff45f6c2071719 0x153a605c62f0c66) (w 0x285c2608c19827e 0x2dea60dcbcd0862 0xe5260ec48d0c2a 0x30744424c1f86e2)) (q (w 0x196c15b8640983b 0x21fc36b86990462 0x19643404c219086 0x179c610871b0ace) (w 0x17ec317863304ae 0x185420f84171646 0x21d443f8ad7091a 0x24e43d287850b46))) (q (q (w 0x2c4c54989c10f2a 0x221c60e8883110a 0xb6a057c0af1052 0x105e1b08365017e) (w 0x1a1a60ec41316d9 0x1a5c3954c218c56 0x30445e8807b0102 0x1b441184c23879a)) (q (w 0x1e5431f4c258d26 0x178c2ed4c279382 0x2be5d880ae9853 0x1992615c2d1064d) (w 0xec08f4c2d85fe 0x18d2618c343185f 0x104c3074b17962e 0x30ce1b88acc8c1f))))))))) (q (q (q (q (q (q (q (q (w 0x2d7a5fac4a717e9 0x28c45fa4c358aba 0x284428281dc9463 0x21dc49685ab0802) (w 0xb4c11f836097eb 0x17ac5e78bda986f 0x30e62628654979f 0x2e964fa89b31749)) (q (w 0xeae32e83ab0bd1 0x152a61dc0db02fd 0x2d2261ec46708ba 0x11841e04b4981ea) (w 0x31060fa831e987f 0x30d2621c2d306c5 0x1f245af4c358a32 0x25f43ab86a10e6a))) (q (q (w 0x30d443e85191272 0x168430347c9815e 0x13f43a2876d0b9a 0x10bc5d78883079a) (w 0x7740468bc5093e 0x1234429408d90fa 0x221449c8785178b 0x14642f1840d011a)) (q (w 0x1f2443d80af186a 0x1d1c2b38bbc811b 0xf344be8b5f0e6a 0x210c43a8c45891a) (w 0x220c61a85190c6e 0x11bc057808d17ea 0x194a046c7c910f6 0x2fb25fac661059a)))) (q (q (q (w 0x1b24319856b177e 0x18545e28c4516be 0x24e43c28757091a 0x2efe4be87470e6a) (w 0x1f2443d808d110a 0x210c43a887f186a 0x23628c80af0c6e 0x1f261e183cd17ed)) (q (w 0x2f3c4418c091889 0x21d443f8bc5110a 0x24e43c286371086 0x2e4c43d897d0e6a) (w 0x2ec443e8bab0aae 0x2f3e2f1808d015e 0xeb4394851d0dd1 0x21fc2f987c917a2))) (q (q (w 0x2c7a1d6c63710ea 0x18545df8c0b0b26 0x21fc24683ad110a 0x1c1431b884310ea) (w 0x1cd449c87a50f0a 0x15ac2b3897d0e8e 0x2eac2ab8b9310f6 0x2340578bb110fa)) (q (w 0x19c04b408d979e 0x193c59d8650815f 0x1ba62098808875b 0x2e7c5c183bb16d9) (w 0x2c7e21a84808f93 0x2a6a59dc3e30bb5 0x137c4a84bab809e 0x2efe28c8b569763))))) (q (q (q (q (w 0x12125e7c2690495 0x2fde57a8bed8826 0x10e429e87a716cd 0x127c28a84850826) (w 0x1e9e24387b107c6 0x2d9e42d87250849 0x302627584e312a1 0x12125c5c51f1715)) (q (w 0x28dc1a24c0b8baa 0x16c43ad86151676 0x121c3d3859d110a 0x1d6e43e887713f6) (w 0x48c28880bb06c5 0x24a42a08a17093e 0xdac33d841300b6 0xe54303860910e6))) (q (q (w 0x18543158885183e 0x12445268b190c26 0x1d5c2ce84870926 0x296c49c89f90e1a) (w 0x220c2d78b130d12 0x21d443f8b250eb6 0x2efc04688791086 0x2bd23adc87d110e)) (q (w 0x23443c87a7962a 0xca433b4929894e 0x24a25dfc6571633 0x1d6c43d8751090e) (w 0x30123a8c88710fa 0x10d43e4475b890e 0x23458f88788f93 0xdf459289bc9253)))) (q (q (q (w 0x221459e86151272 0x2c943ad8928937b 0x15423a8c751137a 0x941ea475b9802) (w 0x2e9a012c4ff09fa 0x2ec2494c3b707ae 0x127c4a949bd89ce 0x121c5b5495392a2)) (q (w 0x1c445268a169763 0x25445cb8550986b 0x10d44a94b97886a 0x32606480c492a7) (w 0x17e2622c47b0a95 0x1b1c38f4b15962a 0xa7c1508698988f 0x312e170895c9893))) (q (q (w 0x1e9a626c5070ced 0x120c1eb81dd093e 0x313e1eb81dc8f4f 0x285c0ee84bd0781) (w 0x220443b83e707b2 0x1ddc3cd83aa98a3 0x18cc103825d0d32 0x19721d5c2ed0c5e)) (q (w 0xf523bbc7190f32 0x116c55647998042 0x31560c88a5a98a7 0x15ea62bc43517b5) (w 0xed41db8bd5178e 0x7744a889590aaa 0x1dda5e3c4bf086a 0x1a041d582ed0922)))))) (q (q (q (q (q (w 0x2ec65d889fa8757 0x7745eac49f15e9 0x21f4628892d0bd6 0x315c209842b0872) (w 0x1e941d541dd97b6 0x185459e89390f0a 0x21d443f81dd110a 0x14742e286371086)) (q (w 0x250c5d8887b0a36 0x1dda0eec08d10f2 0x1d721d5c2ed09b2 0x524596475d8c2a) (w 0x130c07d85109763 0x30d62438c3497b7 0x1a02628c4b5168d 0x14321d5c6870756))) (q (q (w 0x259c3d34c4f989e 0x1674582888110ee 0x313c26184b5186a 0x21e443d8bc710fa) (w 0x2d5c28c8751011a 0x10d457a887c8f4f 0xf0c27a847d0826 0x189c3b285a90b9a)) (q (w 0x121c24883ab0e32 0x14742f9887510fe 0x1e945538b6b0a36 0x220c31b89391382) (w 0x155227ac08d10f2 0x1e9a582c4c5028e 0x2d5c0ee894309ea 0x97436244f58ea2)))) (q (q (q (w 0x18bc31987970bce 0x136417684910cba 0x1e9459186810756 0x185449c8b3d0f0a) (w 0x77444184f5110a 0x18dc421887510fe 0x24920eecb570ea2 0x10ac23e44f58856)) (q (w 0x1d4649387608d8b 0xb623cbc0eb1241 0xb5c1b447a785e2 0x250e37182be924f) (w 0x167a59ec2b10c89 0x27ec243862f15a2 0x2eaa5abcb3b0bc6 0x2a4c51b85fb1646))) (q (q (w 0x168c5898b4f15ae 0x1854046887510fe 0x1e642804ad7910a 0x17f23ccc9c1139e) (w 0x1e625b5c22f0092 0x1c6c42d871315e2 0x15ac2b385910926 0x10d44ac8bcc8f33)) (q (w 0x15bc405855715e3 0x21e40ee855d10fa 0x2d5c4414bab811a 0x22142d88ad70c2a) (w 0x23443c88771756 0x7742ae856b0ace 0x306c1e04b57910e 0x14542f08409005e))))) (q (q (q (q (w 0xf8c59d8b9513f6 0x2bc42d88ad71106 0x220443b8b570a32 0x202c2b585670aae) (w 0x7742ae887d0ade 0x27ee443808d10f2 0x285c578c3e70909 0x15442d780c10286)) (q (w 0x2d5e4a884350f92 0x21cc27e8b3316e9 0x45b5871307aa 0x167c249879910b6) (w 0x155c421887510fe 0x157443e856b0ace 0x1d5c30a808d03ba 0x2a4c4be87471272))) (q (q (w 0x16445bd40019626 0x2b5c30a88830002 0x27ec43d8b57110a 0x159c2ab808d10f2) (w 0x202c2ae887d0ad6 0x644381dd0ade 0x167c3ab89d112a5 0x7742ab8b97090e)) (q (w 0x153a3ccc08d10f2 0x441448838976 0x3544bb893c8003 0x20a450b83e5156a) (w 0x28142a78123027e 0x155c5c984bf0a32 0x23443c856f1016 0x7742ae887d0002)))) (q (q (q (w 0x27ee0fa831492a7 0x21e42e285a71611 0x131460c4ad7811a 0x2cce1f385de9613) (w 0xfbc56b4b5783ea 0x1d5c2cf84870926 0x1e6443a887f1272 0x21ec31b856b0ace)) (q (w 0x157443e800112a6 0x11c5a943ef83ba 0x1cec56580050562 0xf6c0548bbb0782) (w 0x20a4241817f0786 0x153c091814510e6 0x285c00d8981093e 0x121c24084370852))) (q (q (w 0x1d5c35087470b3e 0x1e642d6893912fa 0x21d4440887707de 0x21ec31b85671086) (w 0x21e40008b0912a6 0x21f42b7880b011a 0xfbe0ee85570aba 0x18cc20884991215)) (q (w 0x24e430a8785068a 0x285c1e083db0072 0x10dc21484b9110a 0x21dc2a8854f086a) (w 0x23604688791102 0xd541a983730581 0x3ac0718697008e 0x1b9c5898b7d136e))))))) (q (q (q (q (q (q (w 0x21cc50b88290036 0x23409181450286 0x147428f871b0fd6 0x2c241f785190b22) (w 0x431b895310f6 0x159c2b5887d1016 0x21d443f855d0ade 0x60ee85571086)) (q (w 0x29c2046c4df0995 0x2f43d841dd87c6 0x2c3a1a2c3e30a2a 0x305a1aac0c10172) (w 0x2b4431a43ef87b2 0x1cee25384fe8dcf 0x13f2000cb250001 0x264c1b14799894e))) (q (q (w 0x202e1eb89088fd7 0xc7a421c3d70a19 0x104c3cf48738562 0x21fe11085fa90ef) (w 0x6ba440c45f00d5 0x16b2442c02f017a 0x254e122828f03e6 0x14524c0c43515e1)) (q (w 0x1b4411a4ad787ca 0x15746194b098d26 0x2dae123860c964b 0xba25bac24306c9) (w 0x81412f845309b6 0x20aa0acc15b02b2 0x15bc396415b8322 0xdfc2b78acc84bf)))) (q (q (q (w 0x114e122836885d3 0x136e2ae89ab183d 0x110a396c5ab0c21 0xa324d5c485092e) (w 0x15bc3434b7b8442 0x180c60f4b938c56 0x1e263c48aa48c07 0x1a5a5cac085111d)) (q (w 0x1a125cbc12b025e 0x2eae1bc839305d6 0x2eee14a82970d25 0x2f1e09681310d29) (w 0x2f361b683310725 0x305e1b282f106d1 0x193a60dc5a11851 0x223a614c4e909be))) (q (q (w 0x9141b24c3380ea 0x313e2d58c28986b 0xa4262bc4df098d 0x24ca62cca8d03f6) (w 0x1244d849d993b2 0x3176019829098b7 0xa4262fc6370f65 0x152a128c28f04a2)) (q (w 0x1772630c5510182 0x11642214c6383ce 0x182422e843e98cb 0x31a616b836298cf) (w 0x31ae0ba80b302f1 0x2e165d785ab1709 0x223442489931871 0xb34330865098db))))) (q (q (q (q (w 0x31c60f3828898df 0x31ce1b280bf06c1 0x31d605c869f1091 0x145263bc3d90781) (w 0x29da63cc3250cea 0x73c1484c7b8902 0x28942148c1298fb 0x20c44c78a771432)) (q (w 0x2aa450c4c7f8b06 0xdac1ca4c8194ee 0x29dc4ac8a189907 0x20b434d8804990b) (w 0x48c51381490286 0x181c2a88c61150a 0x266c24e846308c2 0x22c642898f1432))) (q (q (w 0x120431b85c50b5e 0x265c240469b94ee 0x2102643c54b190b 0x286c64384bf0d36) (w 0x29dc50c8a251902 0x265c622469b931e 0xac45374c458a2e 0x184c537c6530d0e)) (q (w 0xa2a5c4c60d1712 0x2a9454081cf0526 0x246451b8a450ba6 0x1e943d58a21128e) (w 0x2a142d68aa11592 0x15c41683751712 0x286c51383c30292 0x2e42868b55100a)))) (q (q (q (w 0x13ac60081231902 0x152c2aa855709ce 0xf042598c45090e 0x286453b898f1062) (w 0x31fc286428b944a 0x29dc145847b1713 0x20c451283c10966 0x125c24c898f1432)) (q (w 0x2e4513428b94ee 0xa2c63d4c7f8a9a 0x32061ba880498f7 0x299a643c54b131d) (w 0xd4c32b89470f4a 0x18342d782210ca6 0x178c609841094cf 0x2e2450c4c899062))) (q (q (w 0x2e460985109713 0x323626088311917 0x30043be837f1009 0x2884418854f0aae) (w 0xf042608c8d15b2 0xf5c50d85ad144e 0x286451283e307ca 0x10dc21484131062)) (q (w 0x2a1430a8a77131e 0x29da50dcc7b14f2 0xa2c50d8c7b8906 0x286e1b1882c8517) (w 0x29dc50c895918fd 0x31ec0bd8b89131e 0x289450c850d0a2e 0x263c53b898d1062)))))) (q (q (q (q (q (w 0x14246428c8698f7 0x29dc50c8c7b144a 0x321605c855498ff 0x263c5138c7f0a22) (w 0x286453b8c7b07ca 0x321e2aa898e98ff 0x1a7c646c4610939 0x31ec1eb828b190e)) (q (w 0x281463f8a1914ee 0x31fe4c78a7718fe 0x1df41b583751435 0x144451080bb0c2a) (w 0x30042738ac9100a 0x16b454285570a8e 0x10a41e084130b8a 0x289c4188a2507ae))) (q (q (w 0xf944c78c7f086e 0x151e53b8a1918f6 0x10a42a38c8b0a9d 0x10dc5138831144a) (w 0x31ec1f2898f18fe 0x25322a3ca771432 0x18fc113865b0cb2 0x16b652087910bf6)) (q (w 0x18fa3bec6570ced 0x1c343c8892b177e 0xa8c552878f0f0a 0xf0460984090336) (w 0x121453b4791892a 0x29dc51287910852 0x127c14587c31062 0x263c25f88410966)))) (q (q (q (w 0xab453b47919432 0x104c23e42ad931e 0x18bc3c28a411606 0xa2c3e1849514ee) (w 0x10dc513492b8c2a 0x24ac644802908fa 0xab41e08c130a2a 0x20c453b8a250f22)) (q (w 0x288454284b30982 0x151c50c898f097e 0x174c0e786ca855b 0x2a043c289190b5a) (w 0x111c151869b154a 0xf042f385e5085a 0xf5c2858769144e 0x185415683c307ca))) (q (q (w 0x12cc4208a21092a 0x151c24f84c1097e 0x29dc50c8a25150a 0x20bc4128831131e) (w 0xa2e14587c31072 0xf04156c4630e21 0x28941f283d7144e 0x29e453b86071432)) (q (w 0x151c51e8ada8a8f 0x16bc303861104d2 0x286426084bf0966 0x151e53c898f14ee) (w 0x254456d817b0a19 0x184c1ba8a6e8b5b 0x1844306882d0b5e 0x289c60480570292))))) (q (q (q (q (w 0x311423080b90782 0x1554091855712b2 0xf5c600880514f2 0x29dc4a88a190b5a) (w 0x1a6e4188a25131e 0xf0461e8a670c0d 0x144441684e706ea 0x289c05c8147017e)) (q (w 0x3004402869b0d3e 0x155409185ad07ae 0x29e42a3895112b2 0x29dc50c8a250516) (w 0xa2e2e28831131e 0x20f22a3c6c30e51 0x16b653b828b1552 0x1a6e28688850a29))) (q (q (w 0x28942d885e11826 0xa2c41e83e31062 0x10dc2148a791432 0x2e22361ca77131e) (w 0xf8c4c786c3097e 0x286453b828b107a 0x320a145ca190b5a 0x2a1c58145ad8526)) (q (w 0xa2e2c1828a8d87 0xe5a365c2f1070d 0x2ec0d947299392 0x15442708c3e8ed3) (w 0x12041ff87918aaa 0xbd416c492b890a 0xc824c7c6550c9e 0x319424149c9867e)))) (q (q (q (w 0x1ed428a4a19890a 0x2ad424287b58906 0x10041f64a1b87ca 0x1304510c5170a22) (w 0x289e25f8654944b 0x12fc32782f50ca9 0x29be12c8a5894cf 0x12fc53382d90ca9)) (q (w 0x29e61218be094ef 0x307a52eca5d1541 0xa323c4c2a30f12 0x2a161cb8a818526) (w 0xa425c4c1f10649 0x1ca2604c1b1035e 0x84c0fb4729865e 0x189261fc5db0bc2))) (q (q (w 0x2f3c3034c4588ce 0xf8c2f04bcf8c22 0x31ee1ee83c098cb 0x296263fc3e3187d) (w 0x18320e9c1d903a6 0x1a4a0ecc4130c26 0x311c1e94c838da2 0xa6c3944c478736)) (q (w 0x190e3c986428e53 0xc32643c6df0505 0x2cec47c4c898576 0x199a645c5bd0b7e) (w 0x1ed458746678536 0xa0a3dac3e31552 0x17c433b46d98db2 0x32461398624991f)))))))) (q (q (q (q (q (q (q (w 0x18ca649c0310bc1 0x155c5504c95890e 0x13242708550992f 0x29745524c998df2) (w 0x326e24a8aa494bb 0xa0c1a781cf10e5 0x1322439c6df0d46 0x2f43294c9d89c2)) (q (w 0xacc1b9834e993f 0x328e2018a029943 0x1902652c35d064d 0x11743084ca78b46) (w 0x2143e14ca98c12 0x1cc3e94cab80ee 0x26c656ccab1066 0x32c607584fe995f))) (q (q (w 0x10fa659c56f0b35 0x32a4308854900b2 0x32441b24cb586ba 0x19da648cca90c12) (w 0x1a2265bc4070812 0x32e61b88a999532 0x19443278cb51921 0x184c397890e996b)) (q (w 0x123430886090826 0x8c434a86d48e5f 0x44005884c9977 0x6bc1444cbd9156) (w 0x734008800b0362 0x32f600a8cbc997f 0xa4265fc015197d 0x443934cc183de)))) (q (q (q (w 0x20ec00a883b0016 0x7bc07a83269987 0x331e107828e998b 0xd2664ca8b06c9) (w 0x2f741f54ccb87ce 0x333e2d585e0999b 0xd82668c5ab0bb9 0x3043294cd385ee)) (q (w 0x335e27084c699ab 0x3366148823b04a1 0x334a664c2371991 0x7bc1474cd385de) (w 0x33762af880e99b7 0x288266fc41b08f1 0x2b8c2204ce18986 0x7bc19344418aaa))) (q (q (w 0x15742b7881899c7 0x339e2d1889899cb 0xa42674c1e5051d 0x33a46614ceb83e6) (w 0x33be122861099db 0x2d42678c02f12d9 0x33546344b518cae 0x33ce30a883e99ab)) (q (w 0x33d62888b5501fd 0x6c267bc1f3051d 0x20c411b824319da 0x7941434ced851a) (w 0xbc1474cf9854e 0x33f61348cc299f7 0x1542544ca8906c1 0x2f0c4024cff8286))))) (q (q (q (q (w 0x155c2ae856f106e 0x182402d86069a03 0x3416246859c9a07 0x52a683c03d0231) (w 0x2a4c2fd4d0980b2 0x1b7c3a44d0b9626 0x343e20d85409a1b 0xfb2688c1450a9d)) (q (w 0x344e2658ba70012 0x2c9235fc6150d7d 0x8ac2fd4b258516 0x345e2ae88369a2b) (w 0x346620684011259 0x346e2158b73175d 0x79c16c800f179d 0x19845a58cc303d6))) (q (q (w 0x16ac418864f0caa 0x197c68d83c09a3b 0x2eba68dc83b1062 0x10e45c28439055a) (w 0x346c32880c30e4e 0xab61ec83e70b56 0x330c68dc5ed0bb9 0x10ac5d7861f1a3a)) (q (w 0x197c33083c11952 0x20ec41882ad0c9e 0xab61ec83e70b56 0x131a640c1771901) (w 0x1c9a68fc3eb0012 0x347a690c3e90986 0x1c9a68fc3c1085e 0x2fce5f984c50876)))) (q (q (q (w 0x1cba655c09b1955 0x2fcc5c24d238536 0x197c15683b507c2 0x2ebc2f68cfc970b) (w 0xf0468f81571952 0x20ec4188d21170a 0x198432f82ad0b56 0x17740198d1c970b)) (q (w 0x2ebc1348cc30bda 0x2d2c1254cfd8b56 0x17b42ee803303ce 0x34762d588311986) (w 0x303401982d50e4d 0x218c39b4d1f8bba 0x2d40bb890f100a 0x20cc1e18727017e))) (q (q (w 0xc9416c48638562 0x19bc43180090062 0x8ec4168d1f0bae 0x34740e08267047e) (w 0x10bc22d845f106e 0xf046548cfd0826 0x197c156883b1062 0x218e2d586550cc2)) (q (w 0x1a0434185571901 0x184c13a82730f4a 0x347c11d86091272 0x1822640c5ab0382) (w 0x20b46408d1d0c4a 0x1c9c4c980bf016a 0x17ac1ee83e102a2 0x2e1432a8863076a)))))) (q (q (q (q (q (w 0x16ac41886570cc2 0x2e2c3f24863855a 0x19c44be811d0e8e 0xb2417782f31056) (w 0x16ac327849f0ca2 0x32063398324970b 0x193c32880c305b2 0x32d267ec5ab02ae)) (q (w 0x2e146618cfd047e 0xb401881570bda 0x54439383e10066 0x194469080c3106a) (w 0x16ac41888630c9e 0x348c4144151855a 0x9bc41983c3051a 0x16ac0a882410c12))) (q (q (w 0x29b441643e1855a 0x32a468082211696 0xf8468186250c26 0x1c2d588310562) (w 0x84465543e182a2 0x330c51e8829041a 0x20cc134824700a6 0xf041ee8bf29053)) (q (w 0x20ec41886111952 0x19540a88007055a 0x218e2d583e11596 0x16c5d782ad1051) (w 0x90466185ed0bba 0x1944330815110c6 0x330a0a8c5ab07c2 0x91c1208c3f16f2)))) (q (q (q (w 0x16ac2f08213000e 0x1c9a156c151125a 0x194412580c303e6 0xf863308c6f0c9e) (w 0x178410982691986 0xab40a8892d0b56 0x17840e383e09053 0xf8615681510b56)) (q (w 0x243378321187d 0x8ec271864b098e 0x24b410983e11986 0x16ac0a885e1110a) (w 0x1c9a337c831055a 0x218e061885190a2 0xf04217869b0cdd 0x194456585eb0cda))) (q (q (w 0xab441d883110c6 0x330c11f8829175e 0x16ac2f0821307c2 0x30fa336c151125a) (w 0x1784428800905aa 0x19bc33686548cdf 0xf84661823b047e 0x16ac2f08213055a)) (q (w 0x2bd2156c151125a 0x20dc24f86110826 0xf0432f864f0972 0x32a40a8892d0bd6) (w 0x20c441d85ab055a 0xab602c815282a3 0xf860cc832f165d 0x19b62d1894f169d))))) (q (q (q (q (w 0x19be3fa851f11a5 0x1442414c9e51349 0x100c5b248518182 0x147c40048638a1a) (w 0x279628f8802929f 0xb72536c79d0ca9 0x2cbe192831f0176 0x21025a5c2470519)) (q (w 0x84c1474b8582a2 0x110c48a4bf38432 0x60c61d4cab876a 0x155c2a78ce48307) (w 0xe6c1e28b8c9877 0x101401f4b8d8b6e 0x6440cd87c2807f 0x33f6246888e996b))) (q (q (w 0x482680c05500d9 0x30cc3e54d1d8196 0x2b1c1a08d1c9867 0x16c61d485b09a3f) (w 0x30b2442c3a71109 0x1544404c2d89d6 0x27ce2df89f29103 0x21ba629c3a518a5)) (q (w 0x1634658486f802a 0x1cee2c2873a9963 0x1ef2671c0fd19c5 0x161c58347bd8b7a) (w 0x1e2e2c3878a960f 0x3042364c57f0d91 0x160c4be458d8b1a 0x2b560068ad49823)))) (q (q (q (w 0x24fa57dc9c515f5 0x16ec3bb493f8afe 0x2d9e1ce8b668eef 0x1e42518c5871461) (w 0x6a465d479194c2 0xba60ca82e89977 0x347a5c6c3cd1719 0x16e45cc4d1f8396)) (q (w 0x136e2be84da9733 0x209a0e9c1a703a5 0x163c61148278b1e 0x40c00481048b1f) (w 0x182402d843e8207 0x73443741058c0e 0x15fe2bf8b8a90df 0x24a22c2c5850f31))) (q (q (w 0x1604682452b8a56 0x24a616b8cd48f33 0x2d7a53cc00f14f1 0x161c5794b5f8b02) (w 0x254e006895295e7 0x2e2e34886a90111 0x303a611c8ab1979 0x240a54cbd83de)) (q (w 0x155c2a74cd5800e 0x16ac5a283ea9a0b 0x168c2e74b45925a 0x348e21a892a9a43) (w 0x32fe14781e3197d 0xc82692c3cd0ba1 0xfb428a4d2785e2 0x1d644ed8aa09a53))))))) (q (q (q (q (q (q (w 0x28646558a029a57 0x181c02d824a9a5b 0x2f2c2f44d2f8c12 0x34c63b4831e9797) (w 0x2452699c2c90b61 0x32a43124d35886a 0x546044d378c12 0x33342f04d398022)) (q (w 0x1c21c868c999b 0x16c432685549a77 0x34fe20d85fe9a7b 0xd8a6a0c0b90299) (w 0x32b44624d438172 0x351607c8320918b 0x6d26a3c4a70c7d 0x16f40058011002a))) (q (q (w 0x352e162886e9a93 0x446a6c015035d 0x138c3324d4f839a 0x208c2b288f49aa3) (w 0x13c12c8c249aa7 0x139427183029aab 0x35660f985ae9aaf 0x2d526adc4bf0c9d)) (q (w 0x34ac3cc4d5d897e 0x36606c86969a57 0x2a826afc1450aa1 0x10ec37c4d6186fe) (w 0x3596622860c9ac7 0xda41b283831a95 0xe04162835e9acf 0x35ae05c83689ad3)))) (q (q (q (w 0x31066a58c4116e1 0xb4c5fe802f0641 0x7a46a583209adb 0x312438d4d6f805e) (w 0x279c2008aac9ae3 0xd82556c5110a2e 0xfa42ef4d7386d6 0xb143324d758f3a)) (q (w 0x5046b44d7785a6 0x35e616883609ad3 0x18226bdc7930c81 0xa3a6becd3704de) (w 0x3ec1904d7f83c6 0x360e0f8831e9b03 0x12026c2c49f1a09 0x2d443424d8780b6))) (q (q (w 0x1d043d28b518a7e 0x20ca6c4c97d1272 0xf345de4d8b879a 0x21040a8883e977b) (w 0x363615d830e82a3 0x363e19c833d1a91 0x2a8a37dc6fb1635 0xf026c8c05700b6)) (q (w 0x543f449fd93fa 0x1ff400587fd0022 0x365611b8c729b27 0x365e00a800b0361) (w 0x54008800b10ad 0x75c4474d9991b2 0xb1c18f4d9b91b6 0x4cc09288189b3b))))) (q (q (q (q (w 0x3ac06d87f69b3f 0x4a409988049b43 0x368e093880e8253 0x36843f680dd1121) (w 0x75c06d87fe9b43 0x369e00880189b4b 0x4400a800b0ea9 0x1cc41f4da991f2)) (q (w 0x36b620985fc9b57 0x20da6d5cdab0fbd 0x321c3444daf80e6 0x36be6d787d6990f) (w 0x36c63f080731081 0x12fc5718aad0a9d 0x100c20689089b67 0xffc2038908881b))) (q (q (w 0x6cc21b88629b6b 0x242432985d50176 0x314c2758ac91aba 0x36cc551840d0782) (w 0x12fc2a78ae314c2 0x218e0758310881b 0x29be141804714dd 0x2a320c1c1250305)) (q (w 0x18145734db7848a 0x51c58284c506d2 0x36ee3358b1a9b73 0xa0a6dec66b0ca5) (w 0xa6c1ca4dbf8442 0xcbc0c483929b83 0x371615c83129b87 0xd3c1a8804b0465)))) (q (q (q (w 0xb5464f83208467 0x327e3b48c9e9b8f 0x6e2235c46b0c49 0x37262dd820305d6) (w 0x372e07980f70361 0x1c1a0833901fd 0x1a42ba4dcd801e 0xaa26e7c17302de)) (q (w 0x185468a4dd1842a 0x26410b82a89ba7 0xd0c6cc4dd5813a 0xb4c3294dd78682) (w 0x376e05d85109bb3 0x9bc04e4ddd8186 0x155c0ba4ddf84ea 0x1f5403988349bc3))) (q (q (w 0x379614589389bc7 0x22926f3c48111a5 0x37a615882d31972 0x184c2fa860711d1) (w 0x379a2fac4130b42 0x1e143198487091a 0xc7c0e782831262 0x16846f486510cd6)) (q (w 0x17d4209829b0516 0x17dc30888e89263 0x379e20985a10442 0x1eee46987bb173d) (w 0x24c444881d7190d 0x24c614d828b1bce 0x1eee243848d0f75 0xa2c6f4c29b190d)))))) (q (q (q (q (q (w 0x20d26f5c89103ae 0x29f44524ded8322 0x37c62b387189bdf 0xe526f9c43511c1) (w 0x37d6344870d1bda 0xa3257bc37915ed 0x22946fbc2451afa 0x248c6204df986e2)) (q (w 0x1824681823f134a 0x8d2620ca3311ca 0x8842fe4dfb808e 0x12041108dac9bfb) (w 0x31243cd4dff851a 0x380e6ff88d29c03 0x30e2702cded072d 0x121c7014e0785ae))) (q (q (w 0x382614586889c07 0x37ec1414e0b8e1a 0x18cc2e4861d1bf7 0x37b460f4e0d8c6a) (w 0xcc42528b989c1f 0x23843fb8af50666 0x17d43dd84931882 0x22dc31886350c26)) (q (w 0x16846fb832910b2 0xa2c49c878511d6 0x37ce4a08df29883 0x3244397812311a6) (w 0xa0c1108de70c22 0x37dc43d85c70b92 0x8846f5472f8b42 0x18c462086130c12)))) (q (q (q (w 0x25f436f87410e5e 0xa2c49c87850d12 0x31062d08df710f6 0x127c1108ae71bd5) (w 0x23843098af50c12 0x383439787bb0c62 0x25f43c286df0e82 0x21ec49889390d12)) (q (w 0x16a43b386d71bee 0x383c4528c410c6e 0x382c70285a10516 0x3084602472f91d2) (w 0x2e62498c9390f4a 0x8841fa8cb9056e 0x184c2fa8609121e 0x26b42d08859116e))) (q (q (w 0x301a2fac28b169e 0x17d43178b230b8e 0x22dc47587c911a6 0x2d3c4d68a3711c6) (w 0x23a447087bb0516 0xb8411945c78b42 0x16a43b386d71892 0x1eec4a285c70c6e)) (q (w 0x15742b5856711c2 0x238c34486a31262 0xa8414f828b10b2 0x382c1c98df7114a) (w 0xa6c43d8df91bda 0x171e2d088e90e5e 0x307c2fac5951541 0x2a943d2870506e2))))) (q (q (q (q (w 0xa9c35e472f8f0a 0x296a3ddcdff054a 0x157455083ab0716 0x133c4a647c98c2a) (w 0xf6c44883c10656 0x2b1421b89a51ada 0x120c3e488e11c0e 0x21ec14182250902)) (q (w 0x1cbc4528c6f0f76 0x17242f388d30faa 0x121c248848d092a 0x2a943188b230652) (w 0x1e9436f8a871c0a 0x1a245a787050f0a 0x239447188b71272 0xa2c2d088b910b2))) (q (q (w 0x171c2d188eb0c2a 0x159c17587768b93 0x2a8434183930ad6 0x159c38d47bb8c2a) (w 0x13643bb47c98ad6 0x30145a08aef0922 0x1eec1bc8c490f92 0x1c143c287a51646)) (q (w 0x19723ddc6151272 0x1eea4a6c2eb1c02 0x171c2d185c91bda 0xa2c42c88e3116e) (w 0x17261108d368b8f 0x10ec30847bb84aa 0x31062b58df09843 0x22946f3ce0b1c1d)))) (q (q (q (w 0x37c607a83249bd7 0x1fdc5198b491349 0x2f9c19683331122 0xdfc1be88170d32) (w 0xca41ca836b06f2 0x37b442c88e31c0a 0x239c6f58e0b0fef 0x171c2d2876711d2)) (q (w 0x37dc14d887a9bd7 0xb8422b82329bff 0xa7c6248ded0726 0x2164471828b0536) (w 0x382c22bc3710dae 0x171c2d287671bd6 0x38046ff88a49c03 0x37ae6f588e90b42))) (q (q (w 0xc526ffc637165d 0x3794397431583e6 0x2512706cdeb1c03 0x1f2424986bf07fa) (w 0x1a0c1c982eb1892 0xa2c3d28ded1542 0x216447188b71bca 0x37ac7068e0f8c2a)) (w 0x383645283711c16 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,6937391252185562137352696987500616),(31,896308694488260742),(70,1089990971155439762),(87,6494033124652764766344),(100,64383048328715367900954771),(108,1012654900665982928595003260938),(129,117659959230615),(130,8707921672962785788108),(148,85768014356507),(167,119859250954395),(168,127001244287006),(171,70126220951341723301773506),(172,212523165492200682788326650029407069528578917757329434),(173,12214255649),(189,1026942225639678146),(193,86441664356074460052430873),(210,80273610948643),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(230,107214464712872),(233,2089335797133173826439968242941962),(236,129204025663563),(238,1058472920455176331),(239,10847144907794660253702),(240,10847144912192706764806),(251,819750800968704134),(252,1035923583082487942),(253,1035927981128999046),(254,1035927981531652230),(269,65289669010057027776749704),(280,10994520702001000833034),(281,777516413555760094553181634604),(282,10994736881380184383498),(293,837765199746654346),(294,1053944579064430763),(295,1053937981860438154),(296,1053944579131490442),(297,1053944579064422538),(303,423386747242807325),(325,95),(341,11879694480),(342,981896331680506002),(351,11289668611578937106450),(352,11289920813158069854226),(353,11289920815357093109778),(364,837769598330101906),(365,1089971177462849682),(366,1089973376486105234),(372,51682952478749),(394,1040455772629491847),(418,1040450275608486035),(426,1040449725315375251),(469,7707597932361278720592461202784322),(470,9003105606939157643476),(489,12027664488512367419398),(490,12027736546106405347334),(496,51680737886233),(501,963883583378350214),(502,1035941177416278150),(503,127008761307337),(518,8966167083895043580058),(519,977373487780929670),(523,8929070911221921120426),(526,2842945),(529,12175256455500821782538),(530,12175328513094859710474),(531,12175328519691929477130),(542,1053962173398221003),(543,981897982156300426),(544,8634062630277010899082),(545,1053962173263995018),(546,1053962173398212746),(553,1058448728716075162),(555,123624471935631607372144689),(565,15906209933),(592,2028466291749516060052333485178886),(599,12470404365078758055954),(600,12470512453668838203410),(611,981902380739747986),(612,1089988771796639890),(613,1089990970819895442),(614,1089990970954113170),(621,409871550515642400),(634,129206509478033),(647,118761685803158),(660,118211795427475),(661,1089990971021189321),(675,12212194965348715659298),(699,14832844956),(700,1585318751786762257),(703,1540278906819895321),(706,12618090910408166268998),(710,12618090908207934595091),(711,31243321878943707634555287773012210295862385197087),(722,194620672491619),(723,194621209362531),(724,194621209395299),(726,175934545469472),(727,16242229475),(728,16242262243),(739,117654657196118),(740,129207784276011),(756,1621353597059530792),(760,128108541313192),(762,1711426687709184033),(768,423371354281426970),(769,3984911084076289884192),(775,1062978719843696715),(784,15906717900),(785,15906717868),(786,15906472108),(801,1878064824006098994),(814,1675403390463148084),(818,134706416484532),(819,1441182120482701337),(822,4243233078744483151910),(823,963883580156223566),(836,3539038),(837,14351864145614343323654),(838,1035945575932575878),(839,14499438098204019736582),(840,14647012050793696149510),(841,14315123789751604543522),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,7969961822627082592394),(846,3449143),(847,114363102093451),(848,3514655),(849,3547451),(850,32644465531862044113453116),(853,3514641),(858,3350811),(859,3514653),(860,28413114428685608674385942),(862,963869287847886934),(863,58830852178000),(864,14499591230488700059682),(865,233653402353738),(866,1058460275534569670),(867,14499591248083033849922),(868,193519885656144),(869,103915862720668),(870,3186983),(872,3186987),(875,3350827),(876,1445681871819456550),(878,3481903),(879,3547439),(880,3186995),(883,194070782279728),(884,114363101438023),(885,18136064257745605462638614),(886,28413151322158912619364374),(888,2810167),(889,3547447),(891,3350841),(892,986403780672577675),(893,73450582312183786861117594),(894,129204361674891),(896,11437373169657520209951),(897,80273610948675),(902,3547457),(903,73752592536779443454320793),(904,129206576603275),(905,3187015),(906,13892198475),(907,3219787),(908,14942313105852063088706),(909,15052993570294320398402),(910,3318087),(912,80273610948709),(914,3187019),(915,80273610948638),(916,2029353538183405707286),(918,1094503917571096746),(919,226506576453680),(921,601710194387062244390360170690),(922,3514703),(924,3187027),(925,12618090910408166268950),(927,950360688727310483),(928,3514715),(929,133604757135541),(931,3514711),(934,423371354281492506),(935,50033148035103),(936,194067560792096),(938,1035908187906162790),(941,68916852301775236653883546),(942,208923651825756),(943,1089951383434608754),(945,702641815480746012),(948,873796744135131270),(949,423388948615282714),(950,3481959),(955,35365286459720864111280180),(956,1860046026913366058),(957,2973999),(958,127557845844085),(961,1053922586415644778),(964,481929144553439249),(965,100949254004974105169363023),(968,8412701700842472407194),(969,3416435),(970,3449203),(971,86441553801713007995387935),(972,193520221151264),(974,15705358563),(975,1504258906229694538),(976,10551929453568162258970),(977,64685206127272410331078795),(979,851282596369686674),(980,116560246309013),(982,3984920102270660771869),(984,1040450275608510671),(985,133056142303399),(986,1040456872678252694),(987,837771247731761298),(988,1103514963975757970),(989,129207783235627),(990,1090000867430719627),(995,396364600662482975),(996,1837523629790265410),(1012,684627416971264024),(1013,73449401725068866288173190),(1019,1012731674872020399019166187568),(1028,114363102478407),(1029,8966104026902922125513),(1043,27506272499040244306853919),(1044,6752183951195412414550),(1057,972895731106570441),(1058,977398780709625990),(1060,819735405792378934),(1062,837749804301860922),(1064,972895727415115923),(1065,202317321011280),(1067,927821796849270862),(1069,14315123807345938333762),(1071,981864992377716826),(1073,11437373169657520111647),(1075,837771247530205330),(1077,1035923583082487945),(1079,1026919683100868776),(1081,1072111691360620170398830813226),(1083,1504313882884890703),(1087,1630397080600928354),(1088,111611974123661),(1089,990912328840200339),(1090,116009685147786),(1122,13825851536),(1156,1094495120471548102),(1157,11678122033),(1158,1504246261309063238),(1159,183623744045126),(1160,51683221176351),(1161,13893189713),(1162,13893189833),(1163,1035907085977903135),(1164,3383655),(1165,3383583),(1166,2629919),(1167,11843233051280771596310),(1168,10551947470165694996502),(1169,100616656593031),(1170,113813212446865),(1171,1094477525197996179),(1172,1099011912359174291),(1173,8412701699742960730266),(1174,1094503917638443206),(1175,8412692696941886718105),(1176,423388946534637600),(1177,193519952723999),(1178,8486484160886587252763),(1179,2892063),(1180,3383390),(1181,1612413468148555846),(1182,3246987262537337356310),(1183,391857152744415257),(1184,190221619118106),(1185,14757656497436332810258),(1186,51682952740896),(1187,3383611),(1188,9664339998),(1189,133606032556210),(1190,35365286531782855188946978),(1191,1053925882802675799),(1192,1058466873409683663),(1193,8375664079363223412871),(1194,968389932254576791),(1195,100615380738099),(1196,118211393175687),(1197,1094495670428688586),(1198,282280554095039643588122443794),(1199,8412692695292820635842),(1200,113813212455110),(1201,13651108582383788974135),(1202,58830180974640),(1203,8412670175645416308881),(1204,1094475876802961555),(1205,3547423),(1206,129205167055014),(1207,1058448729051619463),(1208,11142297321521979711530),(1209,102814672461867),(1210,1094477526137757846),(1211,13893156945),(1212,1094478076094898346),(1213,175925618925600),(1214,3506270),(1215,3468397745861227175958),(1216,1058472920723611783),(1217,1058439924568932382),(1218,101167351095319),(1219,108205613165563492789141574),(1220,68916594069877302637379729),(1221,1040450275608043655),(1222,120410416398475),(1223,8966135548799832473746),(1224,1044962120431952007),(1225,8965991420966902775942),(1226,8043712770668483002454),(1227,8412710711340798976150),(1228,175925820325936),(1229,118211527385238),(1230,571997214079711165617330774162),(1231,2629947),(1232,7490080713748104462364),(1233,1044962122311065775),(1234,963850593868234838),(1235,3514721),(1236,2892097),(1237,70730204169238078947467402),(1238,3481935),(1239,3121473),(1240,262466865186225991416331452422),(1241,3383643),(1242,2892123),(1243,3416379),(1244,2580767),(1245,707150362641645626),(1246,1058466323519676623),(1247,1040449725382910154),(1248,3440734),(1249,1396217593001721878),(1250,14765744323),(1251,2629943),(1252,100617260572822),(1253,1414228693312036890),(1254,199018786103370),(1255,3449175),(1256,3383639),(1257,963870386218524806),(1258,96768768712843),(1259,1040432131183337622),(1260,188572150399007),(1261,3416445),(1262,16309330098),(1263,103366643826827),(1264,194067829227552),(1265,986407080079573139),(1266,1089954680358510679),(1267,14430003350),(1268,1062978718233223343),(1269,8633918497494601515146),(1270,1040449725516931207),(1271,1094504467595583658),(1272,127005875372207),(1273,128108541313191),(1274,3383631),(1275,3246987288378746650656),(1276,3416411),(1277,1040455772629557383),(1278,68916704772863042170486978),(1279,108203104070562660382826534),(1280,121508719665298),(1281,1035945575462789254),(1282,990912328639307915),(1283,127005875364010),(1284,1053958323832209555),(1285,8929260079443331440723),(1286,51681073430560),(1287,51680267993117),(1288,70126220951343373106135234),(1289,128653330300989),(1290,15503745190),(1291,783706608773414958),(1292,1053962173465280650),(1293,1026938926433222791),(1294,1053905541636317214),(1295,1089999759597133854),(1296,8486470663288824971398),(1297,2170465435547780508135207559380998),(1298,69521315270132641979064454),(1299,1094498968963571890),(1300,16309330130),(1301,102816149790859),(1302,8670987641972487217325),(1303,972895731307430035),(1304,4243215057748501389391),(1305,842274297670213779),(1306,119310904770704),(1307,3481969),(1308,2028466290842674116885172300431366),(1309,129206173802669),(1310,15906513068),(1311,14295900304),(1312,3383659),(1313,127007553347719),(1314,11585037195888474431514),(1315,120410080493651),(1316,11745411121),(1317,6494024117452704669832),(1318,118211460325511),(1319,8486484158686758821927),(1320,1914089222441615402),(1321,102816753819802),(1322,102816149790893),(1323,2028448957264014187361744988487686),(1324,2028404384168011861222355525255174),(1325,6107627552),(1326,481935743032721456),(1327,114363102060679),(1328,14698438810),(1329,121510196510876),(1330,120410416455878),(1331,1094498968963571893),(1332,1058466323385409671),(1333,13208332681418425950255),(1334,1094503367748239538),(1335,3367548648892260790728930442054176270729756678),(1336,129206509420683),(1337,129207784136843),(1338,129207314800838),(1339,73450582456316567458594962),(1340,8929066404873044705419),(1341,11745411115),(1342,129205167063215),(1343,986406529451647123),(1344,11745443889),(1345,990912328639144083),(1346,1441248099434954784),(1347,3481963),(1348,842270998598623402),(1349,12685009069),(1350,11745444009),(1351,11585073225236054728730),(1352,13355929156954310008879),(1353,3416427),(1354,51681073496096),(1355,13355960682153647882282),(1356,423371354281492522),(1357,2028463814962558657141726528421898),(1358,1058466323049865370),(1359,7416487435123968778406),(1360,208914390679612),(1361,1094495120404332698),(1362,202317320814640),(1363,3449191),(1364,127008023109834),(1365,486432744248049696),(1366,8412710711340798935190),(1367,11326598117525976858630),(1368,96768768565387),(1369,99517681959056),(1370,968389382498336903),(1371,1695939),(1372,1035929630799093894),(1373,8486326530506415587462),(1374,16616688732438838669006218255830958086),(1375,1094477526070509718),(1376,100617260679225),(1377,1094477526070542490),(1378,120410483581133),(1379,1026940025743884441),(1380,133605831188693),(1381,133605831123122),(1382,3468402265405652336672),(1383,113812742299787),(1384,3023201),(1385,1094495120471548054),(1386,8412683683694915035271),(1387,972895730904776839),(1388,1094498968963555482),(1389,1058466322915647686),(1390,819734300642893855),(1391,819750799357165599),(1392,995408229403074696),(1393,120410617782426),(1394,10551929440923711389721),(1395,1094498968359362743),(1396,1012661248707141040212998701062),(1397,828762948898046099),(1398,2842911),(1399,51683221241888),(1400,127007486197895),(1401,481935743771099215),(1402,6107578442),(1403,1842027227269890082),(1404,127007620407462),(1405,8634067138824709456076),(1406,175925618802717),(1407,7505387856700126030729720984199195),(1408,73752592532275843088703636),(1409,199018786078794),(1410,1094495119531794579),(1411,104576031414278396255133725),(1412,2150183023526277184971203076702218),(1413,86441664356061815668711446),(1414,564565645462391544464620978314),(1415,1040449725517127830),(1416,16617114724944771795730637837180223498),(1417,3407966),(1418,13356379571894910541922),(1419,468418345671458848),(1420,134155989614649),(1421,1099011914909311159),(1422,1441216206215749664),(1423,129207314809039),(1424,896316943107408007),(1425,202317388111945),(1426,409875948562153504),(1427,102815746965565),(1428,202317388120143),(1429,7453250304037310570635),(1430,8966176068551893532811),(1431,8929061902373466046630),(1432,1035925232752582790),(1433,1044962121035858055),(1434,423369154989801494),(1435,486439341317816352),(1436,51682952347677),(1437,1044962122311327951),(1438,1666430276136091730),(1439,63777983397948),(1440,63778922938460),(1441,226507180834876),(1442,73450914556265487358607560),(1443,133605831123154),(1444,1040432681274515591),(1445,129204428857483),(1446,12507189738243388162054),(1447,3473502),(1448,7708172377343631250118097261527066),(1449,423370803921633306),(1450,118761685926023),(1451,1044962121035997319),(1452,145657470096019569166547312004427082432546),(1453,113813011087441),(1454,1099005866924236953),(1455,6174736463),(1456,1950088878576943126),(1457,12175256455500821782571),(1458,69521204589670402503540930),(1459,262473514573395310948597170186),(1460,109413756493959),(1461,1062978718233125003),(1462,8929215044004330766538),(1463,202317387915312),(1464,8486331036855090659496),(1465,130306021105866),(1466,846779546028163211),(1467,127008761110697),(1468,133605830877365),(1469,11812593707),(1470,423355959239458838),(1471,238048294404128),(1472,32342234076958386819817532),(1473,129207784677578),(1474,129208119345182),(1475,129207784538314),(1476,1040432681274695830),(1477,193138595101796551330933850118),(1478,31737512876698645807292456),(1479,1058466873409659034),(1480,1630361895557636173),(1481,1711412392648646685),(1482,927841582420713503),(1483,123615100291544634567647238),(1484,32946327961798488759795746),(1485,2068998919981883390543564107759622),(1486,175925820325920),(1487,1058470171944542412),(1488,118761684885527),(1489,208914994782300),(1490,1022603762376506637685833195594),(1491,8929206035155875692742),(1492,127008761372873),(1493,1711543786435682336),(1494,824258249557745814),(1495,1094504467595583690),(1496,8966176086144348250251),(1497,1040450275608436886),(1498,972895730301067417),(1499,12322848430735546228806),(1500,67963555842068352477073370509482319890),(1501,14315123789751940145186),(1502,31243321877582079523831428445331070963849705832482),(1503,127557845295161),(1504,1058466873409495179),(1505,1058466873409249419),(1506,202317321011279),(1507,122407096840658888262115334),(1508,916177787583101432530488442964),(1509,259998239548003133278107533346),(1510,1441184319908610073),(1511,8670987639222433071242),(1512,6775141880085588885621298107613254),(1513,7674768884197953249416),(1514,14160715850),(1515,1445707163607171104),(1516,8966104026352293486731),(1517,1094493471136735379),(1518,127008761258150),(1519,1040450275608019079),(1520,8929066404872709161106),(1521,1396214294534086678),(1522,846779545692643467),(1523,1058449279075721355),(1524,226503153811488),(1525,63475173277808086433841299),(1526,13893156939),(1527,101167351947411),(1528,51681006321696),(1529,15637799081),(1530,133604757168309),(1531,113812741775442),(1532,1094478076094898315),(1533,70730278001249820706291850),(1534,1094477526137757862),(1535,534854176828936409132123234440),(1536,8412710713539151020189),(1537,2150183021712667094620374800023562),(1538,51683221176352),(1539,3724368744495445259213762556098501381221564482),(1540,873794544776331398),(1541,1049465722005741770),(1542,8560329705972183711912),(1543,8929061901822569136274),(1544,3506207),(1545,1026940026482163906),(1546,71032730754029767500349595),(1547,102816485294234),(1548,990912328638898323),(1549,127006881423459),(1550,8929215044004330766411),(1551,175925820260384),(1552,1058470171944239243),(1553,837768498281513018),(1554,2028384577127457100133599765872650),(1555,522480785271013458),(1556,133605831155925),(1557,842273746773524627),(1558,134706416558269),(1559,65288783422205408773849233),(1560,7969754636150751019153),(1561,927841588460568607),(1562,1058449279075868826),(1563,8966176069101918019757),(1564,1094498968963268755),(1565,115459191160925),(1566,130306826453197),(1567,8523413684433464967302),(1568,1824012830908153922),(1569,1094478076094898330),(1570,15906611372),(1571,247614002861602096447494873094),(1572,1842027226665984034),(1573,282280554205729115229634494482),(1574,9003056061295472607383),(1575,1094503917571219669),(1576,133605831139541),(1577,1026942225639629000),(1578,6107627551),(1579,981904030141407378),(1580,1035927981598785670),(1581,32039412254177977467813894),(1582,109413152407687),(1583,124807925784691),(1584,120960977551507),(1585,1044962122311000233),(1586,1040455773166624934),(1587,71032730812578762820239498),(1588,1094478076094660755),(1589,8117414157133615882380),(1590,601707171482019217629267410998),(1591,133605830910133),(1592,1040428282691272873),(1593,103366643761299),(1594,62871780391747587306209334),(1595,69823878752919380542677186),(1596,968382783818088598),(1597,69823878766432928203858114),(1598,11745443879),(1599,69823804979453883109982342),(1600,128105386918038),(1601,11031603344631304355874),(1602,986403780672282771),(1603,423364756406353958),(1604,11437499272096421175334),(1605,125908511481958),(1606,121510062260368),(1607,9003047054645235482792),(1608,1058470169796755610),(1609,1040455769877831815),(1610,202324166148144),(1611,208922041212988),(1612,599229175598864247485581377675),(1613,202317320552465),(1614,1089992620221554834),(1615,73753440987893553203069062),(1616,1414162722278776874),(1617,1049465171377447046),(1618,6899906536318566621334),(1619,13651113095330943262770),(1620,129207784546474),(1621,1053962173465305226),(1622,13825605679),(1623,7674773372952831393839),(1624,12617969311018801094687),(1625,1585318751786762269),(1626,1179681),(1627,134154445988024),(1628,51681006338090),(1629,163425616307353245215308726278),(1630,73146875099735434166681735),(1631,8412539555311223431340),(1632,100617059385479),(1633,98967590600734),(1634,824256600088977543),(1635,101716638163113),(1636,102816082665626),(1637,8523328098446211088519),(1638,8523413693231168536710),(1639,1094503917571063974),(1640,1094503917638443174),(1641,102816753819818),(1642,102265051635847),(1643,995415378779332754),(1644,837765749569536138),(1645,100617126535303),(1646,837755298839748666),(1647,100949253964441708053258310),(1648,73450730012249808406995078),(1649,968374537145409671),(1650,14631010397),(1651,8486321992267675230262),(1652,96768768680071),(1653,127005338452103),(1654,6899893028269067485214),(1655,1058470170803527855),(1656,1058448728514551943),(1657,15704367134),(1658,7969961829223346929810),(1659,127005405601927),(1660,788223404620783751),(1661,96768768532615),(1662,113261912137782),(1663,990912328102027403),(1664,918845935957803149),(1665,129758144512139),(1666,120410617364573),(1667,65289410570967669760229521),(1668,914332989407846546),(1669,486447590205538346),(1670,2810159),(1671,104576031423286146071388186),(1672,990912328639144093),(1673,4908912642396202648349303235002568),(1674,13355929156955920621615),(1675,14630494238),(1676,1094503917571219657),(1677,127008760996006),(1678,65288783476248604570755208),(1679,61662374952286191237669000),(1680,13208386729564038815782),(1681,8670996655768946098330),(1682,13208337187767973437478),(1683,851281496925184150),(1684,69521204589668203077222534),(1685,481935742965612576),(1686,70730646931632093517660294),(1687,8707921672960638042284),(1688,58639691477378641496719494),(1689,1053967119656853683),(1690,129207314800841),(1691,129207784276138),(1692,68915929865478614002499718),(1693,1058472370632253579),(1694,8634098664021563957402),(1695,13355924648408021327914),(1696,981870491076845706),(1697,846779546229465235),(1698,968375087236792473),(1699,13651113095330339184727),(1700,124806650757288),(1701,8412557571359201657000),(1702,564559297457987292910505246854),(1703,8412526040113757872262),(1704,134706416476340),(1705,1089990967061004381),(1706,2028426669809318655084077496205346),(1707,7859263338288086687922),(1708,1089995916138832007),(1709,1099011914909573335),(1710,1094495120471548039),(1711,990912328102273181),(1712,208914390679581),(1713,1058466323049701515),(1714,1058467422024335530),(1715,68915671624569631903293594),(1716,6899906541816393212043),(1717,842270998262898835),(1718,1094477526137757831),(1719,68915671629080378624761991),(1720,247613398103517356856889974818),(1721,102816283967549),(1722,8634121186418619629703),(1723,1103498469489172659),(1724,846779546565165203),(1725,1878064824006230066),(1726,129207784317098),(1727,100617126535337),(1728,968375087236792467),(1729,1040432681274720431),(1730,120406858768467),(1731,114363102224523),(1732,73448811005867911578877978),(1733,927798153926205470),(1734,11437499272096421175318),(1735,124806986391724),(1736,1094495120404078731),(1737,810742502202212376),(1738,846779546028318867),(1739,68915929865476964667949194),(1740,927840490828922958),(1741,8486430115490425069607),(1742,828762948898177171),(1743,981870484633411611),(1744,963870386016215063),(1745,6862891406993494630427),(1746,69518842685763405895426071),(1747,564555065922452710034360025104),(1748,1035926881885814886),(1749,128652524994607),(1750,1630414672786972714),(1751,119856431841327),(1752,133050571571247),(1753,8966144560948835467414),(1754,1094495120404390089),(1755,129205167055017),(1756,73450914497694500866375827),(1757,1094498966815842487),(1758,133604757151922),(1759,1360181098931675174),(1760,175925887361056),(1761,1441184869798633497),(1762,11437247068317056942099),(1763,1099011912090706067),(1764,14905496164052754554914),(1765,7932973744041330139274),(1766,101716973510795),(1767,539805937133561809179447034001),(1768,101716705263788),(1769,1630361895557357615),(1770,7674629255567074533516),(1771,927843239607869518),(1772,1099011913835569335),(1773,972895731106341011),(1774,118761685672083),(1775,1067467472507240593),(1776,6936696433977169379421),(1777,117657408553007),(1778,413),(1779,117653516017712),(1780,51680200966182),(1781,117654858522710),(1782,14362001441),(1783,8670933581732514545722),(1784,828762947891437703),(1785,856725539473524329970963922970),(1786,963822003075645488),(1787,129207784399023),(1788,8670987645818763919421),(1789,747805852612901954708832616486),(1790,1630397080600928330),(1791,6863017558368784269427),(1792,7181131824),(1793,7342762168057911746143633220968526),(1794,1441269534274551856),(1795,1094498968963342483),(1796,432),(1797,321),(1798,117660227231830),(1799,11806880036324014260273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38466f68e0f0729 0x2f2a709cdeb1c16 0x2a9431884930416 0x185442c88e31c0a) (w 0x1e64701859c9c2b 0x15746af88e09c07 0x17f42098e030aae 0xa6c43d828d0442)) (q (w 0x2d3c5438e150526 0x1d5c3c28ded0c2a 0xdfc40b8de50516 0x3834709837906fa) (w 0x171e2e38deb1c16 0x786141801f03c1 0x37ae09e82cb06c5 0x37ea011c02303bd))) (q (q (w 0x28323ddc2830f76 0x37e66f6828b1bf2 0x1e145208a7b0bf5 0x268c0f885e30c62) (w 0x159c2468a9a9c07 0x2c8c027855d0ad6 0x2c0c2fd8aa1154a 0x1c2452089db146e)) (q (w 0xdc460f872f0e0e 0x13c612472f8c2a 0x17ec1bc837d0bce 0x2a1c1ca86311606) (w 0x24e45a787050f0a 0x90c544404f8c2a 0x239c397804e9513 0x37e447486151c06)))) (q (q (q (w 0x238c45b828b1bda 0x13e13c85c710b2 0x17ec196832b1aa9 0x2a1c70283951606) (w 0x238c49c8b4f0e0a 0x380430a85c710b2 0xa2c6f68df911d2 0x3282397c89104f2)) (q (w 0x13c3974a9b8442 0x1cbe32088ea809f 0x19ec18f8bfd0562 0x38141ca81cf0652) (w 0x1b743c987050506 0x171c5a78b131272 0x37b41458bf1114a 0x21ec30986090442))) (q (q (w 0xcd42908aee9bf3 0x6e437a8c410e32 0x82c1bc837d0d82 0x38141ca83fb0922) (w 0x28dc38286310c66 0x238c45b8b4f1272 0x1b066f6828b10b2 0x23826fcc3051bf2)) (q (w 0x104c09181451282 0x37e2700c6111922 0xa2c6fa4df9809e 0x73c6df8d369beb) (w 0x36fe60685dd0382 0x1af433d8c6f0e5d 0x36fc2f185ed0c62 0x75c183823f11ce))))) (q (q (q (q (w 0x27e43c987bb1c02 0x171c3448b130dbe 0x37943c2828b1122 0x1b4443d88e9114a) (w 0x1c14702832d0d26 0x224442c88e31bca 0x205c1b8837d06f2 0xd8a397cdf506fe)) (q (w 0x5145c747bb827a 0x23a46fc872e971f 0x1854360404f809e 0x2bba397c305009e) (w 0x310438c8b4109b2 0xdf424884930372 0x3844552832d0656 0x1c143c28ded1c0a))) (q (q (w 0x238c45b8de50516 0x13c6dfc61510b2 0x782027c72f1122 0xf020f0c6930d9a) (w 0x2e3c40b472f8972 0x155c2ae856f11c2 0x123458f88d29123 0xfd45e84df5890e)) (q (w 0x15ac44887c911a6 0x22dc2cf859d0aba 0x37e639588e911c6 0x18141b281231be5) (w 0x13145414df38826 0x2e2437e8d309c03 0x13446134d3183e2 0x1c6c3e4865915de)))) (q (q (q (w 0x26b46fc84910926 0xa2c5a78ded0fee 0x23a42e388e3116e 0x1c1402785ab11d6) (w 0x379c4528de50eae 0x19fc2ce47f791d2 0x20242e64df98c66 0x1db44fc86271be6)) (q (w 0x22dc5a78b130756 0x124424385c711c6 0x123446988910926 0x123446988910b36) (w 0x37b41ca836b1bf2 0x239c2d786370516 0x13c6f388a50fee 0x1e943c287570e0a))) (q (q (w 0x1b02027c8e91bca 0x13e02786151b7e 0x13d44a8872f11d5 0x2f4433c88d31792) (w 0x25141fe83f50c5e 0x1cac39e8df507e2 0x159c22b88e10e36 0x1e4c2ab855d0ad6)) (q (w 0x24c451b89ad0e1a 0xdc45a786891626 0x22e447288e3116e 0xa2c15187d50b8e) (w 0x37bc474804f1bda 0x13c14d887b0526 0xdc46aa445791d2 0x383c58185fb06f2)))))) (q (q (q (q (q (w 0x37945a78705150e 0x2164471828b0c2a 0x13c150829b0b8e 0x2a1c2fd404f88ae) (w 0x171e2ae859c88af 0x181a313c43518c1 0x1b0621a8b9f16e6 0x346a397c12f0d15)) (q (w 0x1fde2d587d583ce 0x2a52404c6151a15 0x173242cc5830322 0xcc50c487b87ea) (w 0x195456584c69123 0x276c4fc8b509263 0x2b2e0e78286952b 0xa3c11081cf0dd5))) (q (q (w 0x12542e346eb851a 0x2d46073868a8b8f 0x41a35cc5830d71 0x12446b84b73818e) (w 0x1b3636686929793 0x323648a8c8d0901 0x18c2397c12b0e5d 0x1cbc3494d0b8c2a)) (q (w 0x2d460708b509a37 0x2a626aac5a90b9d 0x1c141c84a998456 0x1fc03c86949ae3) (w 0x379e11182829b7f 0x17a26f6c0c305b1 0x98c319863107f6 0x368441a4def84ba)))) (q (q (q (w 0x37d66df81b89be7 0x37e62ae81331529 0x24aa701c5ab1999 0x37e2702c61100ae) (w 0x14924e5c1331396 0x18326fcc6c70e96 0xd3a705c26504de 0x2ac6254e0d8456)) (q (w 0x11e2625c353069e 0x1c6c21383c70916 0xadc11944278e56 0x383e36b8c4908f3) (w 0x251c490898506a1 0x4cc1ca87051236 0x384e2d186449c23 0x5d270ac03d0239))) (q (q (w 0x2a4c2ff4e17833a 0xc7a70cc5a31626 0x173270dc2f105ee 0xa6c5f84e1d878e) (w 0x30e616a8c389c3f 0x2cba548c41b1521 0x5a404c4e2183c6 0x102c08c41698242)) (q (w 0xb0e55782c29c47 0x2952557c24317c9 0x99c1c34be5854a 0x4ea712c36306d2) (w 0x1cf2713c6910d62 0x2b4258813b0d6a 0xe6c1cf85028277 0x9fc14780008d6b))))) (q (q (q (q (w 0xb0a39ec293039e 0x1a12161c1ab0156 0x187c3064e298aba 0x38ae152828c8c3f) (w 0x29aa716c37f1029 0xcac3494e2f879a 0x38ce1968af69c63 0x38d603d80811c4d)) (q (w 0x187a71bc0851009 0x12343e94e39847e 0x17b42ef4e3b892a 0x38fe03f8bc69c7b) (w 0x2cfa720c4eb1aed 0x2e544154b3f8aba 0x368406f87e4972b 0x296c46a4e4389e6))) (q (q (w 0x35fe1538d7e9c8b 0x365a723c29b1419 0x1f826cbc1cd0022 0x13dc29f47e180e6) (w 0x440a64e498e82 0x8346064e4b802a 0x7b60f68bdc9c9b 0x2df25eec3c30b09)) (q (w 0x3926577897d1c92 0x2df43a3853709fd 0x2402727c97d15de 0xa6c5b74a299452) (w 0x394621d860c96df 0x215a729c1af063d 0x2b443cc4e55810a 0x2ca272ccb6f1caf)))) (q (q (q (w 0x1e6272dc79915a2 0x1f5a72ec48d0dce 0x26a44bd4e5f8aba 0x365c1b449a98f32) (w 0x15a438d4e6190de 0x4cc72445698ada 0x228c042882c8adb 0x398e04288a29c93)) (q (w 0x2cba732c2b10e99 0x9f43004e6783d6 0x39a6099837117e2 0x39ae47080eb1125) (w 0x2ff2736c12d14ad 0xe8c2ed4e6f83d6 0x28dc3184e718752 0x39d603480989ce7))) (q (q (w 0x150273bc3f507a9 0x2c4c60289f90892 0x8f41b24e798ab6 0x3d40fa8cca9cf7) (w 0x240a64ccb806e 0x8fc3044e7d800e 0x5240a388569cff 0x3a0e57b87c89d03)) (q (w 0x369e00580151b4d 0x3a16003800902a5 0x262743c1331111 0x1a40b84e89807a) (w 0x11b463582ac9d17 0x15c40668170855b 0x394e0d98e5298d7 0x3ba617c33b185d))))))) (q (q (q (q (q (q (w 0x32c08d46ad8d5a 0x3a3e1fd87769d1b 0x5d2748c05f0131 0xaec3a642ad855a) (w 0x1a4435881369d27 0x1f02358c0ad026f 0x1c9a74ac1950336 0x75c6924e9781e2)) (q (w 0x3a661e685d29a4b 0x3a6e1c183811985 0x366274ec61511b9 0x1d8a74fc8150702) (w 0x3a86008800b002a 0x3a8e29880cd0235 0x3a961a083431985 0x1912753c1951029))) (q (q (w 0x21aa754c2bb094e 0x1574479486b8422 0xe1413881709d57 0x25c02f87269d5b) (w 0x154e2ab85529d5f 0x2c1a251c4a314ad 0x10842a14b078abe 0x9946cb4eb18262)) (q (w 0x3ad60eb8d209d67 0x24c275bc0851079 0x1f7a75cc86f002a 0x21bc4984ebb80e6) (w 0x3afe0c38b0a9d7b 0x2f8a760c5c11a5d 0x6643f24be381d6 0x3747274ec38322)))) (q (q (q (w 0x352475e4e4f8a3e 0x2c42f4ebd802a 0x3b1647780150022 0x2eba6d3c7db1b4d) (w 0x20525d7c72d04d2 0x65c3f24ec78ade 0x62c3df4197831e 0x20520cbc1970f86)) (q (w 0x2cba0c9c7f50326 0x3a743434b2f9c36 0x5d427680d09d93 0x12344a24ecb82de) (w 0x3b3e51e860c9d9b 0x145a768c45b00b9 0x4cc3e64ed38bb2 0x3b560bf80730fae))) (q (q (w 0x3b5e07d80fd0369 0x399a76cc1430a99 0xf8c28a4e678386 0x3b7612486109db7) (w 0x440e6800b1a99 0x257e1d2895e9a9b 0xb72554c3e31552 0x33744534edf85ea)) (q (w 0xc4284884499bb 0x257e4af84849dc3 0x7e2575c0f115d5 0x10d45e741f98066) (w 0x2c2c49088189dc7 0x3b9e30a8b409dcb 0x1842774c4ab1c4d 0x20747504eeb8362))))) (q (q (q (q (w 0x10bc5c18b6c9d43 0x10dc7294eed8776 0x12543e04eef874a 0x121c2418e3a9de3) (w 0x3bd64a788e89de7 0x22963f7851f1149 0x3bde3f1851f102d 0x188c31084631bbd)) (q (w 0x2bbc5af81928c43 0x377e02c868c8327 0x25c04e840b0081 0x9d613a846a8817) (w 0x3722206c5bf0819 0xe046f5446b834e 0x37ae15289d49b93 0x337a721c3051c85))) (q (q (w 0x160c75f4cdf8b0e 0x16262c48eb09d7f 0x1bea6a1c0bb1a85 0xb5c6dc46fb858a) (w 0x327e0048c9e9b73 0x349a2e3c57d0b8d 0x16dc5e54d2785ee 0x30960d48c249797)) (q (w 0x1bb23adca610eb5 0x6dc6f745838b06 0x1bb60d58abc836f 0x193a4e5c57d1395) (w 0x5c64f464f8b56 0x161e2c38d0e957b 0x97a2bec57d167d 0x1604213425f832a)))) (q (q (q (w 0x16062c58bbc884f 0x132427083bb17f5 0x9a46cb458b8882 0x2cfe24a87d684d3) (w 0x93a5deceef0aa1 0x362c41e426584ca 0x327e1e18a7497f7 0x22da687c0731079)) (q (w 0x9cc69b46b58d6a 0x37be16881b29b17 0x311a4a1c0051285 0xd4a013c5cf004e) (w 0x70c7104c478442 0xdd409283509c43 0x3ac60e7825086eb 0x15e277cc2d11b01))) (q (q (w 0x8dc6cb418f831e 0x10e476787108af3 0x3bee16a8d809d9f 0x278a77ec1b11a6d) (w 0xa6c1414eff81f6 0x6f40df83869e03 0x3c160cc87ee9e07 0x2aee16880fb1575)) (q (w 0x1834240826f1479 0x3c1e1238439051a 0x2e6270bc05f1c2d 0x22c2784c8691196) (w 0x30c6074f0b86e2 0xc6c1484f0d864e 0x3c4624c847e9e1f 0xd941b182d10361)))))) (q (q (q (q (q (w 0x3c560a088049e27 0x45a36cc6d90729 0x2d9a78bc0c7033a 0x3c662a0853f09aa) (w 0x308278dc2931455 0x6740b74c21848e 0x3c7e16883689e3b 0x3c860ca81911009)) (q (w 0x20f2791c1911065 0x103c08b4f258322 0x644393440f8236 0x3ca6790813d1e4f) (w 0x5da795c2f302ed 0x137c6944f2d89de 0x1912694c4cb076e 0x384a797c1ab035a))) (q (q (w 0x34a45104e13894e 0x20cc579883e9a53 0x91c6be8b4a9e63 0x2d6e2098b5a9e67) (w 0x3cd602d800f1931 0xd925bacb751e25 0x3cd65308f131e6a 0x47239fc0c30e7d)) (q (w 0x216279bc401080a 0x27147754f398652 0x3cde79b8a029dd7 0x3cee05f80c10ca9) (w 0x20ca79ec5570a95 0x3ca279fc83f0b0e 0x34fa794cf210282 0x2b242ba4f418b46)))) (q (q (q (w 0x3d160c8883a9e87 0xd42251c4ab0945 0x1c2c37f839312ae 0x255e0c487f48dff) (w 0xa3c14882150af1 0x3d1e1bf880e8af3 0x3b027a4c0fd1435 0xd3a760c5bd0392)) (q (w 0xdc4706499f933e 0x3d2e12183689c1b 0x326600781491931 0x14327a6c4310a95) (w 0x1727a7c3a70746 0x11745b64f518282 0x3ec512445d8776 0x10c40a48550944b))) (q (q (w 0x1a6c0da8c649ea7 0x2a0a1a2c3e3068a 0x3d3457d4a838982 0x3d5614d86309e9b) (w 0x3d5e57d843b0a95 0x32627acc1dd0b61 0x390c6f94f5b886e 0x8846b986829be7)) (q (w 0x390e30a8f089ae7 0x3bf60da81bd1df9 0x26404f826d00d9 0x24247a78c7a80db) (w 0x3c262d18b0298f7 0x12127aec24318b1 0x5c4c74f5f8886 0x29727b0c3a9074e))))) (q (q (q (q (w 0x116c21e4f6386e2 0x3d9e55088f29ecb 0xa2c4ed89f90a7e 0x3cc679888369ed3) (w 0x3dae14581330a7d 0x25727b6c92115da 0x64441b495d814e 0x3dc60c8883e9edf)) (q (w 0x2a827b9c9b30b0d 0x1e942fe85870696 0x25f449c8a870e82 0x3dd61458615169e) (w 0x36227bbc28b15dd 0x247a6c4c28b1cca 0x247e1458dc301b6 0x15d25f8c28b17e1))) (q (q (w 0x3d0a6e1c3b5076e 0x1cce39985ab08ce 0x3622732c3711d91 0x106c7ba4d8986e2) (w 0x2c4c4ed8e65107e 0x2e02732c28b0aae 0x4cc6c44b818516 0x39962ab8e651b13)) (q (w 0x14344fa83c319bd 0x2e04550849f0f4a 0x1d643cc4b81891a 0x3dd63998e649e87) (w 0x38726c4cd891065 0xd3c172877707fa 0x181c30685a10442 0xdc45af857d09b2)))) (q (q (q (w 0x20bc209841508ce 0x3dac29e8575107a 0xa2c2ab849f09c2 0x39946e18d8916ca) (w 0x270435189f9154e 0x155c7ba86891626 0x306a344c28b0c6e 0x337c2fc8bc50786)) (q (w 0x1eac4fa8a41146e 0x2a8430a848d0f4a 0x2ec43347ab8836 0x306e19f8d4490cf) (w 0x30124e5c9b71395 0x155c7b78d458516 0x1a2634488d5091a 0x3d8a5d2c28b1749))) (q (q (w 0x3b0c5774d898536 0x1a2428c85570a5e 0x185454846898516 0x387624688d49523) (w 0x1f4a732c41b1605 0x2b527b1c833031a 0x3cc08c4ad587be 0x12344194f75818e)) (q (w 0x3dee14d83909ef3 0x1ede16c87b71a39 0x3df61d883b30ae9 0x375465646898d12) (w 0x3e064d78dc09eff 0x1f2a340ce9d0d01 0x21ba7c1c7dd03ae 0x33d27c2c2cd046e)))))))) (q (q (q (q (q (q (q (w 0x33ec5ef4ddb9bb6 0x1fae55787ea9f0f 0x161c02280710d61 0x16743ab89b30a7a) (w 0x1c6145841b091e 0x1f0a247c1911059 0x20fc417882500e2 0xd947c2836280e3)) (q (w 0x3e164c989ea8d63 0x3e2602f8067049d 0x3e2e0fa80fd157d 0x310c02b813d0361) (w 0x2c69c4f8d92f2 0x3e3e09e81b49a73 0x2a927c8caaf0fd6 0x269c3c28799071a))) (q (q (w 0xe36246877f1482 0x2a940258f730f09 0x1d9c36b8c490462 0xe3458185fd0b4e) (w 0x1854246837d06f2 0x22bc454841b0f56 0x9e42e2884b1146 0xa7c0988c248eff)) (q (w 0xe540bf85fb0656 0x1c344b58a410726 0x35243d787a503fe 0x3e441b583831d92) (w 0x2fd42888b5501aa 0x237446b85a104f2 0x36627b9c28b1d3a 0x8dc33985ed0606)))) (q (q (q (w 0xd841f4899102c2 0x1de27c9cf9106c6 0x3b241b487a50442 0x191c7c9836b02c6) (w 0x3c8c4198f730c9a 0x168446e8e9d111e 0x1de62ab86370efe 0x38a432b85790ced)) (q (w 0x16f43cc875913b6 0xd0c01d81209ee7 0x35247b98cb51d86 0xdac0b5838302ce) (w 0x14347c885d90baa 0x3dce2ab8bf516aa 0x19cc2f683031a91 0xfa44c88161046e))) (q (q (w 0x19347c8836306c2 0x35d40da41618c8e 0x365c121899d0bda 0x58c1c0838306d2) (w 0x16f4261864d02c2 0x5847b9877882c3 0x191e2ab86370efe 0x1723bcc3e91321)) (q (w 0x3e440da835702c6 0x11a432982d70ef2 0x191c60986690ce2 0x18dc3bf81610b7a) (w 0x19ac5fe46478aae 0x5843238dd903e2 0x5862ab86370efe 0x191e46e8e9d0bf5))))) (q (q (q (q (w 0x17824c8c1e71c79 0xd824cec3e903e6 0x35d64c9813d0362 0x39823f5caaf0fd6) (w 0x1fac0b183830faa 0x31bc2ba83bd133a 0x155c3bf81611592 0x15dc7b286890c6e)) (q (w 0x12341c68a5c82c3 0x22bc0008e650536 0x264a1c6c28b1146 0x1dfe1b083650282) (w 0x192433b834319e9 0x35246a1824f13be 0x6c271ec51117ea 0x38f411e89930f76))) (q (q (w 0x17545aa8f8d0efe 0x5842d0838d0a1a 0x1dfe2ab86890aee 0x1fd40cc8bd70ccd) (w 0x20023ddc28b111e 0x290469f889b0cce 0x166c3b087570e1a 0xd9476582210302)) (q (w 0x14642d081b50282 0x4f46344bd78516 0x5047c74bd797ae 0x39866798e589c7b) (w 0x3e340008bd70f75 0x14bc28c8bf50aae 0xa2c2de8c1308d2 0x57c04c8cac97af)))) (q (q (q (w 0x3d96732883e82bf 0x166c3ab8a41010a 0x1eec0af8ecb0302 0x3e2c28b80290002) (w 0x11a45eb800907d2 0x14642978c1302f6 0xe342de8bf50efe 0x1a242bb81610b42)) (q (w 0xd8a3bfc28b0aae 0x276c1d54bd79c7a 0x3c8c33385230e0e 0x3a7444787f50f76) (w 0xd8a7b9c8d71166 0x45ef802902be 0x3b0c2cd40298516 0x48c29f89b30eae))) (q (q (w 0x146429783630516 0x11842348bd70052 0x127c270864d0aea 0x5842d0838d0efe) (w 0xa62ab86890aee 0x1ebc3868f231b81 0x27aa0afc8791d92 0x1dfe67a8ddb001e)) (q (w 0x13842ba84611efd 0x4344838d0efe 0x1dfe14585570b42 0xd0c090803b1959) (w 0x1dfe14580010efe 0xb4c6c781eb063d 0x1a242d0838d0efe 0x1c346e0477f8aae)))))) (q (q (q (q (q (w 0x2f5e761859b0ec2 0x1464297828b06d6 0x5ac0b681630efe 0xe046a4800102ce) (w 0x16841c680290706 0x5842ab86890aee 0x14bc5d240298516 0x2a9472c87851e0a)) (q (w 0x106c14d848d0c2a 0xa2c45188af0002 0x50409e885682c7 0x1e9432b868082db) (w 0x375c52085ed0cee 0x88411e86471b2e 0xe36634836510ae 0x2bda340cf811541))) (q (q (w 0x8f43b38d9703fe 0xd941c688570b4e 0x171431b816d18d2 0x1a044c5885511ae) (w 0x31bc31b8f731e46 0x3e321c6c87911ba 0x57a1c6c38d1f16 0x57e2ab838d06d6)) (q (w 0x1c21c6c1411ae9 0x8445708cb5010a 0x365c2f685dd041a 0xd8c1b28993047a) (w 0xef40aa8557071a 0xa6c72e407198de 0x58c038815e871b 0x41de84470aae)))) (q (q (q (w 0x1a6c2f040718516 0x1c6038800707d2 0x1dc6ea8b810fbd 0xe0c1b5828b0002) (w 0xef40af807102ce 0x58c2348461088e 0x2d7c3dd40718aae 0x3e3428c80778002)) (q (w 0x1da0afc28b0a5e 0x14642ab815f1f16 0x203bc28b0a5e 0xa2c297851917ae) (w 0x58c038807706d6 0x5840148ac90aea 0xa62bb86890aae 0x178c5948f6f1cad))) (q (q (w 0x1fac1f481f30bbe 0xa242d0887e80e3 0xa4c0f387d51482 0x3d9c52e8ec50f4a) (w 0x1c41b583810706 0x1c624688f30c2a 0x1c443e8f6f1cb1 0x235445388f30c2a)) (q (w 0x15dc34485570052 0x1c612181b08053 0x2c8c1d58f2315dd 0x2c4c49c89db0f0a) (w 0x235c4598e9d11b6 0x14645af40778516 0x644246874e82bf 0x57c5b2849f1e62))))) (q (q (q (q (w 0x15d422380771b86 0x18dc014879d1592 0x17941d540778aae 0x2c4c5af86bf13b6) (w 0x123430a88ed1176 0x155c2ba84470516 0x23cc46a8ac90c6e 0xa43ce807711e2)) (q (w 0x1234488882c8053 0x119c22d89e880ef 0x13842738b6482bf 0xef41df857482c3) (w 0x155c03b88a282c7 0x37a203bc28b0d12 0x3752144c28b1b36 0x46028cad0302))) (q (q (w 0x4144848d0516 0x18342ab828b0442 0x118403b815f1c72 0x15d422d846908ce) (w 0x370c014873302c2 0x363c76b897482bf 0x183403b8e390492 0x15d4233845b0c0e)) (q (w 0xa43998dc302c2 0x91c76b402982be 0x57e145876a80ef 0xa2144c20f0af1) (w 0x58468940299efa 0x5fa0b0c02916ca 0xa2c27e417f8516 0x13f6145859e89cf)))) (q (q (q (w 0x15022bbc28b0b35 0xa2c29f45418516 0x14f6145853c8a7f 0x16622cdc28b0b39) (w 0xa2c28045998516 0x140e14585028a03 0x150a27fc28b09fd 0xa2c50745438516)) (q (w 0x167e14586a48b3b 0x2c2a344c28b1599 0xa2c59a46a58516 0x1dae14589c08e67) (w 0x25f23bfc28b1625 0xa2c5a747bb8516 0x21f61458bd090f3 0x2d4a43fc28b1771))) (q (q (w 0xa2c5be49118516 0x25d61458bb69273 0x301a3d6c28b0f59 0xa2c000497d8516) (w 0x9614580248003 0x32e24a2c28b1289 0xa2c17449c18516 0x1afe14586be85d3)) (q (w 0x309a336c28b0cd9 0xa2c1f049e98516 0x283e1458b4087c3 0x60a3a6c28b0e99) (w 0xa2c40441838516 0x2a661458a989013 0x387a4b2c28b12c9 0xa2c5064acd8516))))))) (q (q (q (q (q (q (w 0x2a561458a94941b 0x321a570c28b1c31 0xa2c2b64aef8516 0x97e145825e8adb) (w 0x39e239ec28b0e79 0xa2c3004b0b8516 0x2c4e1458e688c03 0x391a59ac28b1c9d)) (q (w 0xa2c7494b418516 0x2d4e1458ee6969f 0x3b525bec28b1dc9 0xa2c6594b818516) (w 0x2ce61458b38974b 0x1ad20c9c28b0325 0xa2c76646b58516 0x2ee61458f18976f))) (q (q (w 0x63a4bfc28b12fd 0x1d043dd418f8516 0x2f4614680008517 0x20aa5ebc7470a01) (w 0x120a602cda11be6 0x198475c4c0796d2 0xa3c0004c27875a 0x32ce0428000990f)) (q (w 0x32e645a80851061 0x344e35d89f90a7d 0x35d60bf89211b45 0x26fa6d0c0730001) (w 0x29f44584da38852 0x376e02f81709baf 0x37a629085230e35 0x27c40004df3972e)))) (q (q (q (w 0xe546e082931c33 0x38e61638d809c3f 0x167a517c0fb145d 0x1154319459f86d6) (w 0x12443ab87850b36 0x2b5e07e8ad688ab 0x391e244855b0b35 0xc8428882f51aa1)) (q (w 0x35c34b42f58cee 0x395e0a28d669c9f 0x40272ec2151c41 0x295a734c007001e) (w 0xa0a269c4d3015a 0x82c5e542838406 0x78614181e094af 0xbd420189f30649))) (q (q (w 0xa0e297833f0a2a 0x48273cc1911081 0x282749c17102f6 0x1832050c11902f6) (w 0x276c3bf4eb988c6 0x3b566f287849d9b 0x35c2772c3710c01 0xa4c5064d719bca)) (q (w 0x3c1611589109dcf 0x2b6a78cc37f1b81 0x1502203c4070802 0x157429e4f31936a) (w 0x35ae1688d6a9ecf 0x3dce168835d0b15 0x172787c2431e1d 0xdac64b427184e2))))) (q (q (q (q (w 0x7bc16881ae992f 0x31627bec3250642 0x7c42f04f7f848a 0x3e2e253815e9f03) (w 0x150a7c7c4a70a85 0x34342814aed95da 0xd0c1a08d969a1b 0x3e4e6c3805c9f23)) (q (w 0x32627cac4370d3e 0x22e27cbc24f00b6 0x1cf41884f999e9e 0x9367cb824c9f37) (w 0x14fa5f4cde517d1 0x26e41a94f97894e 0x3e7e25385029f3b 0x2df65be8d75114d))) (q (q (w 0x35d630384590209 0x247a7d0c7950ed5 0x914542491f8312 0x55c1ff85da950b) (w 0x3e8e151863282af 0x38aa54ac5651529 0x6245724e2b8476 0x1ebc6b9864695cb)) (q (w 0x24e26b9ce9d0f02 0x190c3bf4fa581d6 0x150c2c48e6c8c87 0xf144fc85630ac2) (w 0x209c3bf8af3079e 0x16d44f443cf8836 0x6b42ff45618b76 0xe6c1e745638352)))) (q (q (q (w 0x158c25388270ac2 0xf3e20d877f1526 0x15862a184770a05 0x35622c4cb890001) (w 0x38226acc96d059a 0x294443c4b7f96fe 0x39b62ae857694a3 0x5c248ec91d02fd)) (q (w 0x3040df4fa7818e 0x71c1544fa997ea 0x2a1c43c4fab8386 0x18546f28b429f5b) (w 0x120c2148c769687 0xb6a63bc9670902 0x12542cd4faf8186 0x3ece24684fc9f63))) (q (q (w 0x1eea64dc2a31935 0x30045c74fb58e6a 0x3ede20d8a50971f 0x150a7dcc55d1a89) (w 0x226c2538fbb8836 0x1a1a7dec893111e 0x11242114fbf9d9a 0x3f062438d448893)) (q (w 0x11c00e822714b1 0x1dfc4db893906a6 0x146c28e871a86a7 0x1e2e7da878a94b3) (w 0x13f27e1c05b0909 0x15bc6a24fc58a3e 0x2f5e5eb87ba9f8f 0xdc47df4fc9879a)))))) (q (q (q (q (q (w 0x120c2008c529f7f 0x34242a74fcb8902 0x24741c94d098a96 0x22143ce8ae69f9b) (w 0x90c1228bfd03e2 0x3f463a387ba9f9f 0x20da7d6cfad0bfd 0x3f4e2c285011cd6)) (q (w 0xaa27eac32917d1 0x2154c1bd0376 0x2d847044fd79682 0x3f6611089c096c3) (w 0xdd27edc2bb1221 0xaec0c183759372 0x36344e38b9c8307 0xe842fc88ca9373))) (q (q (w 0x137432e49c7873a 0x1e941b88fbf0d06 0xdb43494fdd9bca 0x3f7e0be8b5106a2) (w 0x24e4399872f1c61 0x382435186ed1fbe 0x10e412386109c63 0x1ec0408e309fbf)) (q (w 0xe541cb836f065a 0x36b27f0cde50e0a 0x10d47024dad8c2a 0x2f4e22c8bd29c0b) (w 0x2d527f1c0390239 0x6746834fe58a92 0x3f9e4d3859a9a0f 0x5fa7f4c13d02dd)))) (q (q (q (w 0xa6c6434937926e 0x298c2aa4feb8526 0x121472a4a638aa2 0x6cc1d283a3142e) (w 0x259250bc2d10e4e 0xa3c1498e55891a 0x25b4242878310ae 0xe941d1831b142e)) (q (w 0x22d250bc2d10366 0x384c4694fed890a 0x235446f88dd11b6 0x1e477484fe9fdf) (w 0x2ce43b58939139e 0x1fe441b88e10a3e 0xe544d78e2891c3 0x20fc5e28832935f))) (q (q (w 0x3fc628f87be9dd3 0x2edc4a289771065 0x13fa7f9c7e50a3e 0x1dac4e78f771b0a) (w 0x3fd614d8aa49b0b 0x120c21a8801090e 0x3614337851f090a 0x21443c8123146e)) (q (w 0x13c7618ff31272 0xc407e80f501aa 0x2a944a74ff7942e 0x28dc2438ec31b0a) (w 0xd747b9887914be 0x336c0278cc10526 0xb4c7fb800112da 0x3f407a831b01aa))))) (q (q (q (q (w 0x18547554cc1942e 0x12343cc86331ee7 0x269c43c8a371d86 0x1dac3ca8fef0f76) (w 0x336c2d882930bc2 0x29627fbc96d1432 0x39b43fd87e70d2e 0x23827fccb35025a)) (q (w 0x3fe2470c8f510ba 0x24e4470874f0922 0x3b0c03c87bb134e 0x3fcc3b589cf0d6a) (w 0x13c7fb80011d86 0xc6c06a83470562 0xc407e80f50036 0x238650b82d31982))) (q (q (w 0x3e7a50bccf30c61 0x117c6804cc1879a 0x340622c8eb888bf 0x3ae66098ac70201) (w 0x35da653cca711e5 0x13fa796ce411e5a 0x3fbc0278fc91416 0x1eec3b587470f2a)) (q (w 0x185e30b8c249417 0x52479a85070df1 0xe344194f35800e 0xa6c4d7438d9a2e) (w 0x23527f9c8371f3f 0x3fcc0428f9f9f3e 0xeec7ab865706d6 0x23841628d511aee)))) (q (q (q (w 0x3fca7fbc2d31c82 0x3e7a7f9c80506fe 0x5047f980851c5a 0xd940298f2c9ff3) (w 0x195c7cf836b1c5a 0x3fe47fb83649ff7 0x35dc1dd8e411eae 0x238432b82c51aa2)) (q (w 0x2147f94ff785a6 0x3fdc1ab80531e5a 0x3d5c32b8ff91ff6 0xb146a88d770776) (w 0x3d5e1698e4111c2 0x3c8465a81411bb5 0x3c3c4704ff78302 0xd941b58b409e1f))) (q (q (w 0x43c6bb86769ff3 0x19da7fdc317019a 0x40406884ef0a4e 0xc5c16282d11ff6) (w 0x23527fdc8e1000e 0x3b0c5a04ffd8aba 0x64a7ffc36506d6 0x3ffc0a4814119ca)) (q (w 0x282a0c9c51901f2 0x3ffe2d7814914e6 0x314c800cf451681 0xdac505854f0df2) (w 0x13247ff83651922 0x64c08085310a66 0x146477085df0b5e 0x64e000800701aa))))))))) (q (q (q (q (q (q (q (q (w 0x35dc7ab84ef1fed 0x3c3c00088e11c82 0x87410c809698a7 0x32d40a08d6700be) (w 0x359e2df81811e42 0x3c3c6b38ff90001 0x24e41c64d7791c2 0x359c6bb81230292)) (q (w 0x447080d50bc6 0x64c33b438d9e1e 0xb4416982b1071a 0x3c3c470831b062e) (w 0x345c730419398a6 0x214722438d9066 0x373c790438d871a 0x344462838d0302))) (q (q (w 0x3cd450580f90a4e 0x35433b85dd0a32 0x32d2068c5b10002 0x35121c6c181012e) (w 0x4040ce88c599ca 0x1e4424d83bb174e 0x14c525809b090e 0x32b400383ed00b6)) (q (w 0x17b410e8219071a 0x16fc338886f0bde 0x924029805b01a2 0x64c1ab835d047a) (w 0xac4787800118a6 0xc5c16282d105a6 0x18d204dc8e10636 0x2652068c5d104fe)))) (q (q (q (w 0x1e1455380d10aba 0x35141e18de50ed6 0x64e68b8d4481a3 0x17b465184f301a1) (w 0x24ac4378485090e 0xd7411e805b1b0e 0x23840098007058a 0x178c78780010136)) (q (w 0x3b3455040d18b7e 0x121c34f8ff8843b 0x50467249959a8a 0x26547fc8a0b8292) (w 0x26c47080d10002 0x24e47f940d19e1e 0x340475c86770cae 0xd945f381230d3e))) (q (q (w 0x1704009800701aa 0x265612484390c1a 0x32644ca835900b9 0x9d42d785df07c6) (w 0x92421c860d1dba 0xc6c18b82d105a6 0x3c3c000809b11c2 0x17c24e499581a2)) (q (w 0x2454240805d00ca 0x314c13886ca98a7 0x9c61ac809b11c2 0x1be464c8d511899) (w 0x23f42ae821c86b3 0x3dcc3414c4d91de 0x19dc32b8ecd0d0a 0x10dc2168c4d1d72))))) (q (q (q (q (w 0xc5c168836b04e2 0x3444708013000e 0x3f02138c09b132a 0x2312342c69f1416) (w 0x121c28486771e5a 0x361c242868d06b2 0xb141b2805300b6 0x16c42ee8007062e)) (q (w 0x26c4ca868501a2 0x346169831b11c2 0x346068835704e1 0x30b40b1817b0ced) (w 0x37547fd84371fee 0xd5c1c18d6718a6 0x3c3c009831705a6 0x17c04d81410302))) (q (q (w 0x23840688f21196a 0x13b4126857482c7 0x8f46c3846101f2 0x2f9c0ba8ecb02de) (w 0x50402f816306ca 0x3440c08f21196a 0xb1416882d31e1e 0x319204dc09b11c2)) (q (w 0x35ec3bf40d19eb2 0x58e420883d143e 0x93600381491779 0x3242138c46508fd) (w 0x914304431794e6 0x142614d863486b3 0x39ba462c55d0ad9 0xfec52b48e1867a)))) (q (q (q (w 0x2ef61dd8f5e932b 0x73c616c29b0db1 0x365a626c22106d6 0x3362629c20f14a6) (w 0x32660f88ccd000e 0x17c2651c4871289 0x281c6ef4cad97e6 0x25842424d0180ae)) (q (w 0xdd61ba86a492c3 0x5c2352cce51541 0x25841e04d518246 0x7e60fc84829acf) (w 0x1d326bbc63b1c51 0x27ca4c2c939130a 0x26c1924d7b8bae 0x130c07d85169b9f))) (q (q (w 0x314c1934ddf87c6 0x99c1698abd1b8e 0x37640608c431586 0xcc0188abe9b8f) (w 0x390633985de9c53 0x35b4722c79d1b75 0x35041c18d8e9cc3 0x24c4302897906d2)) (q (w 0x12147208e6114ea 0x1c169802f01fa 0x35067148d6d0012 0x334c6a483831cf9) (w 0x35b4302897906d2 0xb4c1938a7503d2 0x12147308dbb1c52 0xb4c6a0832703ea)))))) (q (q (q (q (q (w 0x1e72669ce291ada 0x36626a0cdbb1c82 0x294c720c267067a 0x2b940918ac31886) (w 0x44bd87051236 0x20cc0c48d4112da 0x3d407e87f511a6 0x35b41948e29157e)) (q (w 0x30dc1c1881495cb 0x366434d866f04be 0x1c19c8675067e 0x35b41948e29001a) (w 0x39146698ae503d2 0x35b46698ae503ea 0x2a246e381bc84bf 0x2ae419c866b1a9e))) (q (q (w 0x236445a825f05a6 0xdac6b8466f841e 0x16ac504885717f2 0xa6c1948b1b1bb2) (w 0xc6416989d70002 0x1c342d08d729413 0x9cc4f783911b76 0xb4c5fc823d06d6)) (q (w 0x2fa21c8c6570652 0x5b440a8833030a 0x414d88b51f0a 0x2b9612f82d313ae) (w 0x8fc61b827313dd 0xbec6a7839115ca 0x275c000829b1412 0xca418c820f0cde)))) (q (q (q (w 0xbee46c825f05a6 0xe466b582671a85 0x19be780877b0c8d 0x20cc2b281850d01) (w 0xda43bdce8111aa 0x237474f866f0442 0x1dec40a466f86d6 0x19bc11e838306d2)) (q (w 0x221446e8bf906d6 0x2c6c6ec85a10b56 0x40f581cf05a6 0x3a047cf466f83e2) (w 0xdac1c183691d4e 0xe4442b8bf9047a 0x19bc32b86611a9e 0x97c0f881eb0002))) (q (q (w 0xb4c17d832111b2 0x1dee54080008cdf 0x1c14504cdc1072a 0x20cc0c2817f1236) (w 0xda4091816d102a 0x3d8a540c0d505a6 0x20ca572c1811496 0x2b9442b896912ae)) (q (w 0x21ac598829b0db2 0x2a041108fcf0002 0xc840e7825f06d6 0x19be33782d305f6) (w 0x255e4ef8d4310ad 0xb4c17d83210cde 0x390454042fb84be 0x2ff44ab836b05ee))))) (q (q (q (q (w 0x97c16982fb157e 0x19ac6c78b1a85f7 0x19be5fc8bfd04ce 0x5fc78a8a95106d) (w 0x25ec38287071236 0x48c5fc836b0292 0xda4148800101aa 0x3c845fe832905a6)) (q (w 0xb4c33783690282 0x2ac414d80008cdf 0x1c144abc3950526 0x2a5654a87069503) (w 0x255a572cab10001 0x5fc78a8837152a 0xb4c7908a811236 0x5040918bf906d6))) (q (q (w 0x2b9a540c0d50292 0x1214346879d0a16 0x1bec2e18d4e952b 0x2a540f585d90ca2) (w 0x2cb4133805b090a 0xb4c3378a811586 0x35244a5466f97f2 0xb4c561826718a6)) (q (w 0x2ae2133c2f7041e 0x36ec2ec8d491512 0xbdc1338059090a 0x19bc1938321041e) (w 0x371a337c2d317f2 0xc842de81b50cd6 0xc846dd866f05a6 0xe9c57346fb85a6)))) (q (q (q (w 0x350c4a5c1b1036a 0x22145fe4a8192f2 0x1a32544cae71b76 0x7ac1278a958c0a) (w 0x35ac76b8bfd1f9e 0x371c17f83911a92 0x2a0454485bd036a 0x2a5255cc66f0df6)) (q (w 0xc642bc824f0b56 0x35ac1c882ff1572 0x16f476b81b51b8e 0x19bc37d8a811512) (w 0x310a12fc25f05f6 0xb4c190832704ce 0x1f0428f82e884cf 0x2b1c7f142fb8f7e))) (q (q (w 0x5243af4391867e 0x1bee4b384828cdf 0x19ba3afc3e514c9 0x373c18f466f828e) (w 0x9361268e5294cb 0x2a260f4833d14c9 0x9a2540cbf91501 0x3b4c3ce42698b82)) (q (w 0x2af254aca27097e 0x3d474b4ab9801e 0x2bae19b8aea957b 0x289255dc0091575) (w 0x3d3c34d4a258012 0x1176233845c8d37 0x2b52502ca051e99 0x3d3c5b24ad5876a))))))) (q (q (q (q (q (q (w 0x28467388a10965b 0x34e20abce7102ad 0x6a460141cd839a 0x62e0c58b3496cb) (w 0x134a0b0cf4f02c1 0x13cc7e944d3873e 0x128e1cf84a2966b 0x2ee21c8c3af0721)) (q (w 0xee456a43af8b76 0x2b560098e048773 0xe425dcc0071a01 0x3e4141439181ea) (w 0x1eae2ae87aa8507 0x243a601c52f1ab9 0xf0c2814c378826 0x334e0a48f4a9887))) (q (q (w 0x218a0aec15d01a5 0x2aa434d473d8e7a 0x31fc63283e3000e 0x14f40918de09553) (w 0x73c5324d018a86 0x100e2018d7a9a73 0x3bda6a0c6150f59 0x203a6a1c9451f8e)) (q (w 0x155c2b785511376 0x116421e4d4f8a6a 0x11660428f22887b 0x1fe2433c8670ca5) (w 0x13f42cd851f0aba 0x35c624f853e9ad7 0x224a082c6250209 0x5e26b9c7f901b6)))) (q (q (q (w 0x53e0a9814f00a2 0x5ca6bdc0850b11 0x8646384d8f9d5a 0x2f940004c6398c6) (w 0x1f3426d87d698e3 0x20dc26d882c9b33 0x371e0998fba9b77 0x19520a9ca7302a5)) (q (w 0x24e26e7c4c305ae 0x2146384dd981b6 0x381617082c29bc3 0x3c82714c3130622) (w 0x397a720c18102ea 0x3cc42cd4e4580ea 0x39be1958c489cc3 0x1f0a740c2a51695))) (q (q (w 0x36ee6dd8e978546 0x3dd274fc0f31e2d 0xa8c5064ea7925e 0x31607980c49d5b) (w 0x5ca75cc3711e8d 0xf34273414f829e 0x312419983969d9b 0x37e438c871b0372)) (q (w 0x18c42468e9c9da7 0x32742aa4edd8c6a 0xdc43014c9d8aa2 0x181c13486108c07) (w 0xc4c378850284d3 0x3b8651f84c68de3 0x3c3e44c80eb1079 0x3f2a5ecc43b17b1))))) (q (q (q (q (w 0x6d432a4f2d82f6 0x14442a787690172 0x256c25f8b550876 0xe40ae811e9e63) (w 0x5761c880f5067e 0x2434225839d12f9 0x3cd64858a0c8723 0x15dc27e848b0f91)) (q (w 0x12c12b8b649e8f 0x5627a5c351069e 0x93c4bc415987f2 0xa9c6614f4d97f2) (w 0x11945634f57854a 0x20c441d809f012e 0xec0908f570076 0xa247ab8ced018e))) (q (q (w 0x3b0c0c08f211076 0x35646be4f598386 0x31cc7ab83610e4e 0x9e44c18a7d17ce) (w 0x17d44b24983868e 0x354187838f0716 0xdc4ed869d022e 0x20ac393877f0ed6)) (q (w 0xac416282cb05de 0x20f22fac0cb0302 0x20cc2fd8a1f062a 0x16c43bf8fb71526) (w 0x16846374d59907e 0x20fc3bf8a930bf6 0x3d6474d898319e6 0x20dc3938d591e42)))) (q (q (q (w 0xd8c1108145027a 0x20fc67985f506c2 0x3d6474d8aaf1306 0x9da2facec31e42) (w 0x330c11b80670c42 0x260c0c085f51eae 0x9de7908f591d36 0x2ba2fac0c71fd1)) (q (w 0x377c53640af806e 0x161a4c1c2d50986 0xbe408c45878516 0x4a440742f9823e) (w 0x4a66cf88a7024e 0x204a536cd1302fd 0x8ac3004aaf830a 0x356619787f89a27))) (q (q (w 0xb7405f80b502e1 0x367e7438892816b 0xaaa6efc29b0c65 0x2c4a136c26d0132) (w 0x9c2e642ab8322 0x2c4e19f8b48804f 0x166c499851d0ad1 0x3a1e55180289693)) (q (w 0x1a4a670c00919c1 0xcac1968bbb1bce 0x37160728dc49777 0x173e10582030b9d) (w 0x379e45785a31159 0x3ec2673cce71135 0xf027acc9a70aae 0x114a7b1c9bd080e)))))) (q (q (q (q (q (w 0xcfc6f84f739326 0x313c68c83c09be3 0x12ec6008c18989f 0x335460089509a33) (w 0x3dd61db8d230972 0x129c7c2c1330a85 0x3eee76a86349f3f 0x294c0a28e9517d1)) (q (w 0xa3c14983290af2 0xd74018831c9f9f 0x11bc12f8c9d090a 0x299218ec1ef0522) (w 0xc727e7c1ef1f9e 0x6342098be90652 0x23e447e883b15c2 0xa4411087db1202))) (q (q (w 0x27ec0f7828f0526 0x11bc12f896f0b62 0x151c211431d9f9e 0x151e2dc844d04c6) (w 0x168c0f0837b103d 0x80c2a385fb0b6a 0x1b7c5778049034e 0xb9c43c8a871c12)) (q (w 0x1f74227808e8a8f 0x173c10484490846 0x12ac34b8a230e56 0xac432086450b76) (w 0x8842fb822d06c2 0x21e43b685470352 0x2fa4173877f0f26 0x36c41ce8a0d06d6)))) (q (q (q (w 0x12ac59e408f9d2a 0x173c1108a2306c2 0x21e43b685a315c2 0x343c104c77f0f26) (w 0x28341b58be905ce 0x113c039882e889f 0x1f3c10487dc889f 0xb9c6f18db1089e)) (q (w 0x2734506836b17d2 0x5146f18e95011e 0x23e43c8a870a6a 0xe840f082091b61) (w 0x3eb412a8de30b72 0xd94110824f0bfa 0x2fa450682e706d6 0x382436f8001060a))) (q (q (w 0x32d443c8a870ac6 0xc140478c9d0826 0x27ec3dd86ab0036 0x97c18e80010b62) (w 0x1e4574408f88de 0xa6c04742099272 0x46d5831d0002 0x74c6fd408f863a)) (q (w 0xdec36a87dd06ee 0x1a541f38f350536 0x1f643e787c50f82 0x38c039807914ea) (w 0x382449c86df1bc6 0x17cc000801b068e 0x32740a28e950246 0xa642ce4377886a))))) (q (q (q (q (w 0x3a541bb87c3100a 0x23c21a8c9d028a 0x11bc12f831d0002 0xc46528610811f) (w 0x29d464e85af0066 0x11bc12f84351302 0x2c0c2ab8c1c8533 0x20ec2d181911a8a)) (q (w 0xefc48088f911fa 0x47218ec879150e 0x350c07a8037067e 0x14642a58d5f09ca) (w 0xdde3dd89a709fa 0xcfc08e84ef0ced 0x2792227c0f5006e 0x13c2278ef51e12))) (q (q (w 0x2a1c28c8a890be2 0x1eec4d384fd10f2 0x178c22787fe89df 0x240c47388530a3e) (w 0x14641bb841309de 0x1eec4d3849909fa 0xc744b38de50f0a 0x97c2d889fb090e)) (q (w 0x4621bbc00d08de 0x344406684ef89be 0x3b0c79080f5006e 0xc744b383770302) (w 0x121c2d889fb001a 0x35121bbc46f04be 0x155c60085479e42 0x121c24c831d06ee)))) (q (q (q (w 0xa642d889fb001a 0x1b0a18ec46f04be 0x287c64e88790826 0x6447928145107e) (w 0xa642d889fb1e42 0x207a14cc46f04be 0xca45b4437786fe 0x24047831d0906)) (q (w 0x336c000408f800e 0x2fa4386829312f6 0x2404782991c12 0x121c14d8fba811f) (w 0x25bc0008a430bc6 0x97c5ab89fb0b62 0x2a242f8429988de 0x23fc6a388e2863b))) (q (q (w 0x152e2dd85b511da 0x2da424184090639 0x19da18ec2990ce6 0x28d451f82c50cca) (w 0x11bc12f8a8916e2 0x377a2fbcb690906 0xc742fb46658c26 0x23c4b0844312de)) (q (w 0xa640038b69090a 0x28641628b20863b 0x1c0f7896f0af2 0x8dc0e282ae858b) (w 0x7bc14882c5051e 0x242c65a8be8858b 0x23c18e8329058a 0x19dc28c8c54858b)))))))) (q (q (q (q (q (q (q (w 0x170c2df88ef1076 0x259c563844e863b 0x332c00681f912c2 0x1ea41db85f0889f) (w 0x17de08f811d033a 0x113c2fb853112bd 0xb1401b8ccb1512 0x340038f7d14ca)) (q (w 0xcfc5b480f50642 0xb16047833f063a 0x379473f87850cc9 0x258424284870886) (w 0x2da42d78d6f03f2 0x23c0038d6d14ca 0x2fa218ec0011512 0x1aae19486658536))) (q (q (w 0xb147618001063a 0x147c73642998532 0xb143fe88ef1d86 0xa6447287bb134e) (w 0x3b0c7ea4299811e 0x7bc1478a650526 0x3b1214cc2c50532 0xef428f8b9f164a)) (q (w 0x2c6c98c231a92 0xa641288cd9009e 0x7bc1478293000e 0x3ae434442c59d86) (w 0x3ae4756431d99ca 0x1aa17dc04f05f6 0xbec765888104e2 0x68c53a83851d0a)))) (q (q (q (w 0xb1410a8d7f16d2 0xa641288cd90012 0x7bc1478293000e 0x2440b7406b9d86) (w 0xa3c1578a5f012a 0xbcc1928e1b0386 0x33640f78339063e 0x9445b48a751d0a)) (q (w 0x1c035833903de 0xdd43f240918532 0xc7477b851f114a 0xa3c149804f0122) (w 0xac419280d51d86 0xce45b48a75063e 0x7bc14c825100d6 0x1ae0f78df1000e))) (q (q (w 0x15ea048c42b179d 0x47408f84ed02ca 0xcfc07a800d158e 0x18246c488fc82cb) (w 0x7242e088ab0496 0x1c2ab81650b7a 0x258401580010532 0x7d40fc84870066)) (q (w 0x5960358df103d2 0x23f4138c3711531 0x92c5b886090562 0x16f40e485c11156) (w 0x3d42fb844e858b 0xcc0f481f5067e 0x1cc6cc42fb8056 0x32dc325854f1b76))))) (q (q (q (q (w 0x28fc24e890b02ba 0x2dc417982dd05f6 0x4740b281f9090e 0xb14563811f0302) (w 0xa6400081f503d2 0xcc4b080070012 0x37c4015800d00d6 0x20aec33f01ea)) (q (w 0x121c60341658cca 0x57445281e9928a 0xdc41a841f98532 0x1f94104871a8533) (w 0x11543fd87e70fe2 0x379428d851d0a3e 0x1f945cb8a588413 0x11543fd87e70fe2))) (q (q (w 0x7a46f2851f0412 0x4027801b0712 0x5945a0815d00d6 0x7e6035800103f2) (w 0x1ac0fc832902c9 0x7e60048cbc80d7 0x826035867515ad 0x7a2035cf4900d5)) (q (w 0x170c2df86770a32 0x2b5a035c06b0412 0x1ac761815d0a5e 0x57627284ee80d7) (w 0xe61ed80390821 0x99a0f4c0fd1569 0x2b9c49880c1017a 0x51c78f420985a6)))) (q (q (q (w 0x2daa133c611036a 0x2e454e42c58872 0x1c7ae42f3817a 0xc760c2876285f7) (w 0x1a7c21680631f25 0x3bec33a8bda86eb 0x41498a548823 0xe4c4bd83971d72)) (q (w 0x12760f78cb2889f 0x3e2c0278d7b1a51 0x1d8c0a48a0b1032 0x26c5328815093a) (w 0x48c1698823100a 0x1ac3428762893b 0x2bba24ecf21093a 0x13b614d8b4112e6))) (q (q (w 0xdac6f58ead0f81 0x78c7be8b751a96 0x3c84276800103de 0x207404d82d1093a) (w 0xb4653281cf1026 0x90c0008f211899 0xb444ef8a6506d2 0x123434f8814893b)) (q (w 0x282c2c184ed890e 0x12740918f291e2a 0xb44190802f01aa 0x3bdc7bb449d94ca) (w 0x3be405c8c3b1e42 0x12743b188851466 0x29941688321005e 0x35143158fbe85a3)))))) (q (q (q (q (q (w 0xb44407849d97e2 0x2fbc39f8c3b1e42 0x7bc5588e5289df 0xe546e082930002) (w 0xd444a387051e42 0x204c19083250562 0x13bc168880f1d72 0x5fc40245f78246)) (q (w 0x1d8c4ab87051236 0x48c27782d11d72 0x335479085f701aa 0xa4c5f845f785a2) (w 0x1a043bd8e108d0b 0x298c410881919ca 0x17413a80630c1a 0x17dc79088051d72))) (q (q (w 0x2022031c2d1101e 0x2de441186898b46 0x1dee410881f0f3a 0x360c70f82b1133d) (w 0x37ac12380110ef6 0x3c8475c881d1afe 0x1dee11082d1101e 0x384440a892b1031)) (q (w 0x1dec000829b010a 0x3ae4409881d00c6 0x203c2fb8f21100a 0x2b34407406385a2) (w 0xa323bdcf2105a2 0x16c3bd80010d0a 0xb444078f2100c6 0x10ec7ac855080c7)))) (q (q (q (w 0x307c41088190e16 0x3bc415187891c22 0x203c75c80630f82 0x20142fb8f2105a2) (w 0x43428cda80c7 0x1d8c0358815010a 0x13bc790880500c6 0x1dfa031c2d1101e)) (q (w 0x4a45a788231396 0xd1c031880d1032 0x14bc56942d186e2 0x3e9440b44ef81e6) (w 0x203448f87e309de 0x13be168837100c6 0x13bc0918c3b0939 0x1baa277c2d1098a))) (q (q (w 0x203441182bb06e2 0x14bc4f145f780c6 0x36c07587e3009e 0x203427785f701aa) (w 0xa6c000829300c6 0x4bc37642d185a2 0xa3411086011382 0x416887630036)) (q (w 0xa4c14d82a1053e 0x2034408881b17e2 0x3c84402837100c6 0xa8414f8bca85a3) (w 0x25945708d8507fa 0x422988210d7e 0xdac16f82211682 0xd8c712836901d6))))) (q (q (q (q (w 0x30c2098823102e 0x30ec6308e011506 0x2034403855719ca 0x3514790880500c6) (w 0x30e168880f1e42 0x13be22986cb1869 0x29422fbc36b0439 0x18542fb8c730442)) (q (w 0x120420984ef1042 0xcb46fa44ef9992 0x2d045f4837d06f2 0x1f1c40b45f78536) (w 0x33942c883c31506 0x427784830aae 0x2044403881b0bee 0x20140518063101a))) (q (q (w 0x123440a84871e42 0x30e168880f0186 0x104c3dd87410a81 0x121c24688150902) (w 0x51c40c8ce50e9e 0x201479080c30246 0x2f22061c2d1101e 0x2dfc2b3849306f2)) (q (w 0x6647bb894507c2 0x146429787e3065e 0x203440888071036 0x293440a44ef80c6) (w 0x22fbc487091a 0x2fa4149829b19f6 0x3c8407b87e3065e 0x1d8c031880d0a2a)))) (q (q (q (w 0xc0464746858186 0x34e27280d30386 0x34c08e83e10fc5 0xc41ef802d1fd6) (w 0x18c40686850066 0xc06061876309de 0x13bc18083e90d09 0x33aa180c0c30ec6)) (q (w 0x25b440744ef848a 0x290c40a468583e6 0x2682365c487091a 0x19dc57a85e30d7e) (w 0x1214375c4e30826 0x204c40e8a4312ce 0x30c3b186cb093e 0x29d4263477b902a))) (q (q (w 0x1ea451f8a428f53 0x1f0415189651042 0x1b2c18088150ef6 0x20823bdc0c30ec6) (w 0x7cc3428feb12ca 0x1b2c3bd8e370002 0x1a1616880c30ec6 0x3ac365cfd10a05)) (q (w 0x20341e6849f100a 0x1dee180881700c6 0x20842418a751dc1 0x1f0477882a312ca) (w 0x1dec40a83010186 0x259a3d4c685103e 0x120c24284870dd6 0x207c3bd88150f52))))))) (q (q (q (q (q (w 0x127c409881d0d0a 0x139c57b8a588d0b 0x28342488747065a 0x1bae4b287bb17d2) (w 0x12042098af51341 0x1dee243848d102a 0x4741f383db01a5 0x24fc71b87e3102a)) (q (w 0x20844b680010ef6 0x201c40d8f210dd6 0xb44407880d1022 0xc0440b849f00c6) (w 0x3fac01680310786 0x30c3b186850066 0x121c58f881481a7 0x1bac27e8fb31042))) (q (q (w 0x139c7f589d10eae 0x201c40d83c30066 0x3c84031880d1022 0x146440b849f0ec6) (w 0x30c18080d318ae 0x12344af8814823b 0x32c440242d1903a 0xb4427e875713a2)) (q (w 0x34c28c84df023a 0x203424f8301102e 0xe5a069cf2100c6 0x205c19780df1f36) (w 0x203429885270fc6 0x205206fcf2100c6 0x1bcc06f895f176e 0x146427e87610e1a)))) (q (q (q (w 0x201206fcf21103a 0x1a8461d81230f42 0x18c40687bb1a8a 0x47640b80d31e42) (w 0x1d8c06f82d196aa 0x201206fc0d30186 0x203461d81231f4a 0xc060698f2100c6)) (q (w 0x30c3b180d305a1 0xb4628c8bb681a7 0x472069cf2101a6 0x37c069881507ca) (w 0x2962069c0c30ec6 0x3ddc5068be91c66 0x120c18080331fd6 0x12442fb8815102e))) (q (q (w 0x3c840698487091a 0x201c40d80c30ec6 0x18e031880d1022 0x1e944078b271541) (w 0x339430a8de51f7e 0x208424084370187 0x121c388869f1b0e 0x30c41040d380c6)) (q (w 0x16402d8439086e 0x3ae435240c380c6 0x45588a2b1256 0x3794149829b0f4a) (w 0x18c409881d12ca 0x339206fc0c301a6 0x3c846a285570aa2 0x382c6ef8bd0823b))))) (q (q (q (q (w 0x15c3068ecf0c26 0x20846f28785023a 0x34c03180c301be 0x478d880e8187) (w 0x37e2468d4481a7 0x47679080c3102a 0xc06149829b17a1 0x339421d882112ca)) (q (w 0x1234031805b023a 0x255a08ec0c3102a 0x15440a48f211d72 0x3824386855719ca) (w 0x12342a38063023a 0x34a031c0c3102a 0xca41cb897b173a 0x244c40a40c380c6))) (q (q (w 0x1c2c4d387990b36 0x18c194844f01a7 0x4745f28e94823b 0xa261448ea0823b) (w 0x1f8a2a3c063103a 0xd04091880d1bb2 0x1a160318a530672 0x3c84342811d0511)) (q (w 0x476031881d100a 0x1c2c4d389130b35 0xca44d4897b102a 0x3c8408e800100c6) (w 0xca40698392823b 0x3c8408e8eb900c6 0x2c6f0881481a7 0x207419c833d00d6)))) (q (w 0x52c402876300c6 0x155c672855118c2 0xd0c750411d81a6 0x1c143f1844f0682) (w 0xca449c8de501b6 0x33942a8812300c6 0x203479080d30aae 0x8ec805023a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(17,10847144907794660253719),(18,846849518089030855946956030024),(19,59485062437019639940397353020015870024),(20,1094496220117393614),(28,70125667467950870095929479),(31,896308694488260742),(39,1753174),(49,12349308956),(53,13893034119),(54,62871669612204502599942280),(56,7158178969948368552070),(59,71032767692543465094471831),(70,1089990971155439762),(71,8080637788417045225607),(72,71032730763038616022532234),(77,102816619585687),(80,310374242490502703344517289643383903584392),(87,53199119357155449502834823),(90,599229476797202399425694245004),(97,1441237651993919516),(98,64987511238522682488291475),(100,64383048328715367900954771),(104,8929264581400738447499),(105,111061144141852),(108,1012654900665982928595003260938),(111,6174662688),(129,117659959230615),(130,8670987648019868516524),(142,909812896367722524),(148,981886983817388059),(155,1338782645162543749576811622776838),(157,282277532887434866873424109578),(167,544759510679549847462585991314),(168,127001244287006),(169,8670987648018525937810),(171,8560329705974331482318),(172,25942769225122153660669548427196984680334556897306),(173,12214255649),(174,7859263322892843270280),(175,50583642456090),(176,69521389070625237620080840),(177,8929278100439849910302),(178,11677401120),(180,4482947375374922190413203466494088),(182,7600900817820719300686),(189,1026942225639678146),(191,1288047087694594070),(193,4243016879569862107161),(197,50033617788953),(199,193519952322577),(201,119852136398878),(203,10201727009),(210,80273610948643),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(219,1657522581810946093),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(230,1026919682832433320),(233,2089335797133173826439968242941962),(236,129204025663563),(238,1058472920455176331),(239,10847144907794660253702),(240,411078048925822023393198867443441444667426),(244,968389382498607239),(246,1040455772226789511),(251,819750800968704134),(252,8929061901823173116039),(253,1035927981128999046),(254,1035927981531652230),(260,8966135553199758074039),(269,65289669010057027776749704),(270,7181402172),(280,10994520702001000833034),(281,777516413555760094553181634604),(282,10994736881380184383498),(293,837765199746654346),(294,4462672393109643833860757866561670),(295,1053937981860438154),(296,1053944579131490442),(297,1053944579064422538),(303,133603213631566),(306,1053939631262097546),(307,581898014606079509675604263046),(308,1058470170803470504),(310,7674642767466340810888),(312,58827831918639),(314,1941645),(315,842269347316768798),(321,1089997568090759321),(324,564557182022306440692190380060),(325,347),(332,172627285393434),(340,7158133933400661246086),(341,50031738871839),(342,39216688545572550453213186462837874828),(351,11289668611578937106450),(352,11289920813158069854226),(353,282270278373146871828672757766),(354,1062978718568669323),(360,14563270688),(364,837769598330101906),(365,1089971177462849682),(366,1089973376486105234),(372,5905973277),(377,1058466322848080019),(378,73148572348830995663216790),(380,7969808679346279465096),(381,1035930730847658123),(384,1392689),(394,1040455772629491847),(395,1058470169796755595),(398,5756041752418271371295),(418,69823436044572409723961478),(425,1193225992035504769351963476334033625973735442),(426,1040449725315375251),(428,1062978719843836079),(442,936862535705043083),(443,126454307012669),(454,96766419599393),(456,55497419007054343473973257905663180870),(469,7707597932361278720592461202784322),(470,9003105606939157643476),(471,57491484122092335728539755907505143818),(476,118210990121095),(487,4243233072146943696927),(489,12027664488512367419398),(490,12027736546106405347334),(496,3691380761),(501,963883583378350214),(502,1035941177416278150),(503,127008761307337),(513,15637995687),(515,1058466323519627465),(517,53198934889711963091337350),(518,1094502817254269082),(519,455612715245090992391564951686),(520,133605092679827),(523,8929070911221921120426),(526,2842945),(529,12175256455500821782538),(530,12175328513094859710474),(531,555396320233986056471557229193251877568522),(542,1053962173599563979),(543,981897982156300426),(544,8634062630277010899082),(545,1053962173263995018),(546,1053962173398212746),(548,12175256457150223441930),(551,1441246998983802912),(553,1058448728716075162),(554,226504563097632),(555,1914089222441812010),(556,113252852047903),(558,1090001416650145997),(559,111611974221965),(565,1819518574713471015),(572,6369414462570566893675908771987500),(583,12482723873),(590,6174498848),(592,2028466291749516060052333485178886),(593,2332724718724998253256490438705158),(599,12470404365078758055954),(600,12470512453668838203410),(611,981902380739747986),(612,1089988771796639890),(613,1089990970819895442),(614,1089990970954113170),(617,2028471242300489109506482273075206),(621,409871550515642400),(627,1540279456911474758),(630,702646763349745692),(631,1058472918575865991),(634,129206509478033),(638,193519952724000),(639,1540279456911474710),(640,1540279456911376406),(641,1540278906820018198),(644,202317119488047),(647,118761685803158),(660,118211795427475),(661,1089990971021189321),(670,1558296054712647754),(671,1558296054712647706),(672,1558296054712582170),(673,1558295504352788506),(675,6899893027719110426652),(677,1666464917665529957),(681,986403780672307293),(688,856757873700759480692629520406),(689,199018785882147),(692,15052993575241854238749),(694,3394610784961363705887),(699,193520221224992),(700,8412557572458780418214),(702,7785373756),(703,1540278906819895321),(704,3813882065134531181969828853543102339344777250),(705,3394561215127013769238),(706,12618090910408166268998),(707,481935743771074586),(708,1040432681274490926),(709,599233709255209296722970951818),(710,12618090908207934595091),(711,31243321878943707634555287773012210295862385197087),(716,193520221225040),(717,193520221159456),(718,3221487645),(719,6973355699205608980554),(722,194620672491619),(723,194621209362531),(724,194621209395299),(726,175934545469472),(727,16242229475),(728,16242262243),(739,193520153657361),(740,129207784276011),(743,1612345298024603689),(756,1621353597059530792),(760,128108541313192),(762,56826413324833400894414988),(763,968359690851983388),(768,32989308600346),(769,486439341250707488),(775,1062978719843696715),(779,2211047596191724694479830755115018),(783,1058458625931321514),(784,130307832676497),(785,15906717868),(786,15906472108),(787,1058466873409659027),(801,63779392602162),(803,13356496664934795034666),(807,1099011915513651410),(814,1675403390463148084),(818,3758481440),(819,1441182120482701337),(822,517972787932479526),(823,8929210522808557289586),(832,481935741690437664),(834,6899897520863981068316),(836,63229100089386),(837,14351864145614343323654),(838,1035945575932575878),(839,14499438098204019736582),(840,14647012050793696149510),(841,14315123789751604543522),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,972895730300936330),(846,3449143),(847,114363102093451),(848,3514655),(849,3547451),(853,12415524896),(854,118477903405421912725274630),(856,73450656103665879947215002),(858,188030850195478),(859,3514653),(860,3357667741823068790806),(862,963869287847886934),(863,7181500496),(864,129207784661199),(865,233653402353738),(866,1058460275534569670),(867,14499591248083033849922),(868,193519885656144),(869,47834259308566),(870,10884029392041627942946),(872,3186987),(875,3350827),(876,2213825487468602114080),(878,3481903),(879,3547439),(880,3186995),(883,194070782279728),(884,114363101438023),(886,2028404386284037923462673126735878),(888,26297162157928486757777430),(889,3547447),(891,3350841),(892,986403780672577675),(893,8412670174545300701329),(894,129204361674891),(895,129361814882669232803545114),(896,11437373169657520209951),(897,80273610948675),(902,3547457),(903,73752592536779443454320793),(904,129206576603275),(905,3187015),(906,13892198475),(907,3219787),(908,14942313105852063088706),(909,15052993570294320398402),(910,3318087),(912,80273610948709),(914,3187019),(915,80273610948638),(916,2029353538183405707286),(918,1094503917571096746),(919,117570471193471488694116358),(921,30790016974870),(922,3514703),(924,3187027),(925,12618090910408166268950),(926,11437373169657520201759),(927,116010826260627),(928,3514715),(929,133604757135541),(931,3514711),(934,32989308665882),(935,50033148035103),(936,194067560792096),(938,1035908187906162790),(941,8412701696994047139994),(942,208923651825756),(943,986406529787338887),(945,702641815480746012),(948,873796744135131270),(949,420),(950,3481959),(955,35365286459720864111280180),(956,1044962121572802695),(958,127557845844085),(959,416),(961,1053922586415644778),(964,481929144553439249),(965,3948067152569081397327),(968,8412701700842472407194),(969,3416435),(970,3449203),(971,86441553801713007995387935),(972,193520221151264),(974,15705358563),(975,1504258906229694538),(976,10551929453568162258970),(977,64685206127272410331078795),(979,851282596369686674),(981,1040390343902224444),(982,486432744180809757),(984,1040450275608510671),(985,133056142303399),(986,1040456872678252694),(987,4381461043096104420541146531512456),(988,1103514963975757970),(989,428),(990,1090000867430719627),(995,396364600662482975),(996,1837523629790265410),(1002,127008761045161),(1008,1089950282311655455),(1012,684627416971264024),(1013,73449401725068867697614982),(1019,1094503917570875561),(1028,7181451306),(1029,8966104026902922125513),(1043,27506272499040244306853919),(1044,6752183951195412414550),(1057,972895731106570441),(1058,977398780709625990),(1060,819735405792378934),(1062,837749804301860922),(1064,972895727415115923),(1065,202317321011280),(1067,927821796849270862),(1068,4026990623),(1069,14315123807345938333762),(1071,981864992377716826),(1073,11437373169657520111647),(1075,9003105598140916899991),(1077,126455515504777),(1079,1026919683100868776),(1081,1072111691360620170398830813226),(1083,1504313882884890703),(1084,424),(1085,13208337187768711716937),(1086,827043686533867342118183862342),(1087,8296332496021207130562548075782162),(1089,990912328840200339),(1090,116009685147786),(1096,8634058125025498710151),(1106,963872585039945786),(1122,409875398806208543),(1136,1094501715594895529),(1156,1094495120471548102),(1158,1504246261309063238),(1159,183623744045126),(1160,32438948806682),(1162,13893189833),(1163,1035907085977903135),(1164,3383655),(1165,3383583),(1166,1445673074652561430),(1168,10551947470165694996502),(1169,100616656593031),(1170,113813212446865),(1171,1094477525197996179),(1172,1099011912359174291),(1173,8412701699742960730266),(1174,1094503917638443206),(1175,8412692696941886718105),(1176,8966135553199758000274),(1177,193519952723999),(1178,8486484160886587252763),(1179,1589788262728417302),(1180,17594266632214),(1181,1612413468148555846),(1182,3246987262537337356310),(1184,190221619118106),(1185,1338782651207984607975840436797446),(1186,5906235424),(1187,3383611),(1188,9664339998),(1189,73449143448125039587704966),(1190,35365286531782855188946978),(1191,1053925882802675799),(1192,1058466873409683663),(1193,8375664079363223412871),(1194,968389932254576791),(1196,118211393175687),(1197,1094495670428688586),(1198,282280554095039643588122443799),(1199,1026940026280861894),(1200,13893214406),(1201,13651108582383788974135),(1202,7181303856),(1203,8412670175645416308881),(1204,1094475876802961555),(1205,3547423),(1206,129205167055014),(1208,11142297321521979711530),(1210,1504253408134668358),(1211,13893156945),(1212,1094478076094898346),(1213,175925618925600),(1214,454634856505781752285016908601761049657410),(1215,409860003831472150),(1217,8966171580347039801491),(1218,55617339480852335115362330),(1219,108205613165563492789141574),(1220,68916594069877302637379729),(1221,1040450275608043655),(1222,120410416398475),(1223,8966135548799832473746),(1224,127006881996969),(1225,8965991420966902775942),(1226,31738066265497961972989986),(1227,8412710711340798976150),(1228,175925820325936),(1229,118211527385238),(1230,1040455773166362759),(1233,1044962122311065775),(1234,963850593868234838),(1235,3514721),(1237,70730204169238078947467402),(1238,3481935),(1239,522467588580966432),(1240,262466865186225991416331452422),(1241,3383643),(1242,2892123),(1243,3416379),(1244,4243016880121228558358),(1245,707150362641645626),(1246,1058466323519676623),(1247,1040449725382910154),(1248,3959832618),(1249,1396217593001721878),(1250,14765744323),(1251,199027308986435),(1252,100617260572822),(1253,15385678982215023157279),(1255,3449175),(1257,963870386218524806),(1258,96768768712843),(1259,1040432131183337622),(1260,188572150399007),(1261,3416445),(1262,16309330098),(1263,103366643826827),(1264,194067829227552),(1266,1089954680358510679),(1267,14430003350),(1268,63779392733266),(1269,8633918497494601515146),(1270,1040449725516931207),(1271,1094504467595583658),(1272,127005875372207),(1273,128108541313191),(1274,3383631),(1275,3246987288378746650656),(1276,3416411),(1277,1040455772629557383),(1278,68916704772863042170486978),(1279,108203104070562660382826534),(1280,121508719665298),(1281,1035945575462789254),(1282,1053963273782313099),(1283,127005875364010),(1284,175933269442592),(1285,102814740209757),(1286,4026925088),(1287,7785513052),(1288,8560329705974532849870),(1289,128653330300989),(1290,15503745190),(1291,1657453312712507422),(1292,1053962173465280650),(1293,1026938926433222791),(1294,1053905541636317214),(1296,8486470663288824971398),(1297,2170465435547780508135207559380998),(1298,8486488680436113793171),(1299,1094498968963571890),(1300,15369650290),(1301,102816149790859),(1302,8670987641972487217325),(1303,972895731307700371),(1304,4243215057748501389391),(1305,842274297670213779),(1307,3481969),(1308,2028466290842674116885172300431366),(1309,129206173802669),(1310,15906513068),(1311,14295900304),(1312,3383659),(1313,127007553347719),(1314,11585037195888474431514),(1315,120410080493651),(1316,11745411121),(1317,6494024117452704669832),(1318,118211460325511),(1319,8486484158686758821927),(1321,102816753819802),(1323,31738066224965565326655522),(1324,15052993573043837698114),(1325,6107627552),(1326,481935743032721456),(1327,114363102060679),(1328,14698438810),(1330,102816686727334),(1331,1094498968963571893),(1332,1058466323385409671),(1333,13208332681418425950255),(1334,27808651527870649867649046),(1335,3367548648892260790728930442054176270729756678),(1336,129206509420683),(1337,129207784136843),(1338,129207314800838),(1339,73450582456316567458594962),(1340,8929066404873044705419),(1341,11745411115),(1342,129205167063215),(1343,986406529451647123),(1344,8965964399369407094918),(1345,990912328974688403),(1346,11806974655902626807840),(1347,3481963),(1348,102816619503751),(1349,12685009069),(1350,11745444009),(1351,11585073225236054728730),(1352,13355924644558925160495),(1353,3416427),(1354,73450877604221746274427030),(1355,13355960682153647882282),(1356,481918149437308975),(1357,1414224295198384181),(1358,1058466323049865370),(1359,7416487435123968778406),(1360,208914390679612),(1361,1094495120404332698),(1362,202317320814640),(1363,3449191),(1364,571997215260460432665081200814),(1365,486432744248049696),(1366,8412710711340798935190),(1367,107212852961311),(1368,96768768565387),(1369,99517681959056),(1370,968389382498336903),(1371,1695939),(1372,134156727279763),(1373,8486470650642897944723),(1374,824242854582894622),(1375,1094477526070509718),(1376,100617260679225),(1377,1094477526070542490),(1378,120410483581133),(1379,1026940025743884441),(1380,133605831188693),(1381,96768768688167),(1382,3959808032),(1383,113812742299787),(1384,3023201),(1385,1094495120471548054),(1386,8670996659618042208395),(1387,972895730905047175),(1388,1094498968963555482),(1389,1058466322915647686),(1390,819734300642893855),(1391,819750799357165599),(1392,517972787932512298),(1393,120410617782426),(1394,96767426256942),(1395,1094498968359362743),(1397,100617461899411),(1398,1292583126337929242),(1399,26391433527334),(1400,127007486197895),(1401,481935743771099215),(1402,6107578442),(1403,1842027227269890082),(1404,127007620407462),(1405,8634067138824709456076),(1406,175925618802717),(1407,7505387856700126030729720984199195),(1408,73752592532275843088703636),(1409,199018786078794),(1410,1094495119531794579),(1411,12765628834200219279389),(1412,2150183023526277184971203076702218),(1413,50032946708506),(1414,564565645462391544464620978314),(1415,1040449725517127830),(1416,16617114724944771795730637837180223498),(1417,127005875183751),(1418,13356379571894910541922),(1419,468418345671458848),(1420,134155989614649),(1421,1099011914909311159),(1422,1441216206215749664),(1423,129207314809039),(1425,202317388111945),(1426,409875948562153504),(1428,202317388120143),(1429,7453250304037310570635),(1430,8486475169637500305608),(1431,8929075414271926919334),(1432,1035925232752582790),(1433,1044962121035858055),(1434,103371201177185291808202822),(1435,486439341317816352),(1436,5905842205),(1437,1044962122311327951),(1439,119856431841361),(1440,4026916896),(1441,7785504828),(1442,73450914556265487358607560),(1443,133605831123154),(1444,8276094658303894024842818558877725),(1445,129204428857483),(1446,12507189738243388162054),(1447,517946946456313882),(1448,117570471175457090184601610),(1449,7785504860),(1450,118761685926023),(1452,145657470096019569166547312004427082432546),(1453,113812741693515),(1454,1099005866924236953),(1455,6174736463),(1456,30239925518358),(1457,12175256455500821782571),(1458,262473513392659557448776220682),(1459,262473514573395310948597170186),(1462,8929215044004330766538),(1463,202317387915311),(1465,64684246671374755394920582),(1467,127008761110697),(1468,133605830877365),(1469,11812593707),(1470,86446239720617418101612566),(1471,4026990624),(1472,708167595791243854139286085654),(1473,129207784677578),(1474,129208119345182),(1475,129207784538314),(1476,1040432681274695830),(1477,193138595101796551330933850118),(1478,31737512876698645807292456),(1479,581900735316453022437379367069),(1480,1630361895557636173),(1481,1711412392648646685),(1482,113261911916591),(1483,123615100291544634567647238),(1484,32946327961798488759795746),(1485,2068998919981883390543564107759622),(1486,175925820325920),(1487,1058470171944542412),(1488,118761684885527),(1489,208914994782300),(1490,193519952330781),(1491,8929206035155875692742),(1492,127008761372873),(1493,1711543786435682336),(1494,824258249557745814),(1495,1094503917571096749),(1496,8966176086144348250251),(1497,1040450275608436886),(1498,972895730301067417),(1499,5906227232),(1500,7896138809287613046923),(1501,7870322672225898957079418149060642),(1502,8634058128326718439562),(1503,127557845295161),(1504,1058466873409495179),(1505,1058466873409249419),(1506,202317321011279),(1507,122407096840658888262115334),(1508,247613398287984797593985490978),(1509,31738066224962816010682402),(1510,1441184319908610073),(1511,8670987639222433071242),(1512,11812552750),(1513,923349534779777160),(1514,14160715850),(1515,48384350666774),(1516,8966176086146227085451),(1518,12618469225971206258775),(1519,1040450275608019079),(1520,8929066404872709161106),(1521,11437787517865735675935),(1522,102816082665617),(1523,1058449279075721355),(1524,3758489632),(1525,63475173277808086433841299),(1526,13893156939),(1528,3959816224),(1529,15637799081),(1530,133604757168309),(1531,113812741775442),(1532,1094478076094898315),(1533,1035941169831927838),(1534,1094477526137757862),(1535,534854176828936409132123234440),(1536,8412710713539151020189),(1537,1094495120403931271),(1538,117659959230487),(1540,873794544776331398),(1541,1049465722005741770),(1542,8560329705972183711912),(1543,8929061901822569136274),(1544,3506207),(1545,1026940026482163906),(1546,71032730754029767500349595),(1547,102816485294234),(1548,990912328638898323),(1549,118209782366361),(1551,175925820260384),(1552,1058470171944280203),(1553,837768498281513018),(1554,247605539200129040543652315146),(1555,601707776203323071161389383848),(1556,133605831155925),(1557,842273746773524627),(1558,270241818984366112),(1559,65288746528717261354746001),(1560,7969754636150751019153),(1561,927841588460568607),(1562,1058449279075868826),(1563,183632065585222),(1564,1094498968963309715),(1565,115459191160925),(1566,130306826453197),(1567,8523413684433464967302),(1568,1824012830908153922),(1569,1540340479806816278),(1570,15906611372),(1571,1414224295265525786),(1572,1842027226665984034),(1573,52174511276858908223245567086349860904),(1575,73450914551760238665105602),(1576,133605831139541),(1577,68915671633577930871070874),(1579,981904030141407378),(1580,1035927981598785670),(1581,32039412254177977467813894),(1582,109413152407687),(1583,124807925784691),(1584,120960977551507),(1585,1040455770481967273),(1586,1040455773166624934),(1587,71032730812578762820239498),(1588,1094478076094660755),(1589,66196547657538609962229900),(1590,601707171482019217629267410998),(1591,133605830910133),(1592,102815948218414),(1593,103366643761299),(1594,62871780391747587306209334),(1595,69823878784447326914625681),(1596,968382783818088598),(1597,601708682971479263127449272524),(1598,11745443879),(1599,69823804979453883109982342),(1600,128105386918038),(1601,11031603344631304355874),(1602,986403780672282771),(1603,11812519982),(1604,11437499272096421175334),(1605,125908511481958),(1606,121509928059024),(1607,9003047054645235482792),(1608,1058470169796755610),(1609,1040455769877831815),(1610,202324166148144),(1611,208922041884779),(1612,571996610354788220889556443309),(1613,24696938513),(1614,8929210537655118545042),(1615,129207314800711),(1616,1414162722278776874),(1617,14026473504),(1619,916146359274931756155043266610),(1620,129207784546474),(1621,1053962173465305226),(1622,128108541313199),(1623,7674773372952831393839),(1624,12617969311018801094687),(1625,11677589535),(1626,1179681),(1628,13826023471),(1629,163425616307353245215308726278),(1631,8412539555311223431340),(1632,103367400792108542871592982),(1633,98967590600734),(1634,824256600088977543),(1635,101716638163113),(1636,102816082665626),(1638,8523413693231168536710),(1639,1094503917571063974),(1640,1094503917638443174),(1641,986391134678147211),(1643,995415378779332754),(1645,100617126535303),(1646,981886983817895994),(1647,12322906976431257542726),(1648,8966153565948462940307),(1649,968374537145409671),(1650,14631010397),(1651,8634112154473641828406),(1652,96768768680071),(1653,127005338452103),(1654,6899893028269067485214),(1655,1058470170803527855),(1656,1058448728514551943),(1657,15704367134),(1658,7969961829223346929810),(1659,127005405601927),(1660,788223404620783751),(1662,113261912137782),(1663,990912328102027403),(1664,856711332602670283501880361034),(1665,129758144512139),(1666,120410617364573),(1667,65289410557456870878118033),(1668,8117553796211801292946),(1669,202317321011248),(1670,1364638521352568854),(1672,990912328639144093),(1673,481918149437284378),(1674,13355929156955920621615),(1675,14630494238),(1676,68916852351314832554958995),(1677,16616688732437931716369072554770653190),(1678,65288783476248604570755208),(1679,61662374952286191237669000),(1680,13208386729564038815782),(1681,8670996655768946098330),(1682,108202698242195238399959087),(1683,103916131229846),(1685,481935742965612576),(1686,70730646931632093517660294),(1687,8707921672960638042284),(1688,71032915171921012888821894),(1689,1053967119656853683),(1690,129207314800841),(1691,129207784276138),(1692,102816686727207),(1693,1058472370632253579),(1694,8634098664021563957402),(1695,13355924648408021327914),(1696,481929144553439261),(1697,963856092365455392),(1698,6174670880),(1700,124806650757288),(1701,8412557571359201657000),(1702,1026919682631073959),(1703,8080583733673087180858),(1704,8117288054694178029595),(1705,1089990967061004381),(1706,108211921663782136115421222),(1707,7859263338288086687922),(1708,981868287690743863),(1709,1099011914909573335),(1710,1094495120471548039),(1711,990912328102273181),(1712,208914390679581),(1713,1058466323049701515),(1714,1058467422024335530),(1715,8412670174545434951874),(1716,6899906541816393212043),(1717,12987489696179013943328),(1718,1094477526137757831),(1719,68915671629080378624761991),(1720,1558361475721682970),(1721,8043600154838469697559),(1722,8707921672962785812686),(1723,14020043460009756426291),(1724,846779546565165203),(1726,129207784317098),(1727,100617059377297),(1728,968375087236792467),(1729,1040432681274720431),(1730,8080367507011749019670),(1731,114363102224523),(1733,1067482319471222954),(1734,11437499272096421175318),(1735,66497783078335928956305556),(1736,1094495120404078731),(1738,846779546028318867),(1739,1026919682631098536),(1741,8486430115490425069607),(1742,828762948898177171),(1743,8043618185727237677083),(1744,11677196305),(1745,8523382168583667310797),(1746,69518842685763405895426071),(1747,810742502202146832),(1748,1035926881885814886),(1750,199025228603434),(1751,119856431841327),(1753,8966144560948835467414),(1754,1094495120404390089),(1755,129205167055017),(1756,8966176086144348250259),(1757,8043618164838261587998),(1758,133604757151922),(1759,14942159963120948469778),(1760,175925887361056),(1761,14832845001),(1762,11437373171306787553299),(1763,104576031409769848825667615),(1764,102816485187731),(1765,7932973744041330139274),(1766,101716973510795),(1767,1094498968694907027),(1768,101716705263788),(1769,1630361895557357615),(1770,7674629255567074533516),(1771,8929282574356623278138),(1773,66496823744058005491163275),(1774,118761685672083),(1775,202317387923503),(1778,413),(1779,8634112156672665083962),(1780,15052993573043099418649),(1781,96218878451851),(1782,950361788171845811),(1783,7158178974346951868550),(1785,16617155269953008834235702854218358790),(1787,129207784399023),(1788,247614909629780805311978291224),(1789,747805852612901954708832616486),(1790,1630397080600928330),(1791,6863017558368784269427),(1792,1094495670428459155),(1793,73450914551752541345202310),(1794,282270278373169389826809610246),(1795,1094498968963342483),(1796,432),(1797,129206173704365),(1798,1414189110826254383),(1799,556754126814229462107722296951594960650274),(1801,111829881547431942942285874),(1802,65289410679054060817121425),(1803,66497856761726133561598091),(1804,127005875372078),(1805,103916131229862),(1806,119860592590929),(1807,1441278886632980512),(1808,8929061902373466005673),(1809,65289705903524282327285908),(1811,1825580289944514897476308764278790),(1812,51509897194785923004818461721001803782),(1813,129204361732241),(1814,113260167282749),(1815,108202661326189092844003375),(1816,136123914096138964260731154650880609959942),(1818,1825612478804273427332050008104978),(1820,968375087236817043),(1821,13825605713),(1822,1022419930287661190),(1823,122407096840666035289055259),(1824,990895282450432033),(1825,8633567165039774171176),(1826,981863889845739551),(1827,1585317101915709472),(1828,113262180384815),(1829,68916815309192502525001883),(1830,70126220951324129169359015),(1831,1012654900665982928595003195398),(1832,1062978719373934731),(1833,7158165463545855164550),(1834,7181295664),(1835,68916852234211894783967389),(1836,486439342592876576),(1837,486445940535320608),(1838,8929061901823307538601),(1839,119856431865872),(1840,3394610781114079641626),(1841,927843781712404511),(1842,1630361895557619791),(1843,8929264565456276480169),(1844,117657945956491),(1845,8043744286519219970071),(1846,193520154116128),(1847,15089887043596923052066),(1848,15571148995),(1849,233653469511728),(1850,7674768860558251925640),(1851,12027736552154121953286),(1852,16241279009),(1853,846779545893945483),(1854,119857237680263),(1856,1058442131310518411),(1857,30226576909058900492615714),(1859,8966113033551817031834),(1860,7674750846159474008204),(1861,66498483964537087903039633),(1862,65288783476248604570755222),(1863,289712427452832603640900894772),(1864,7674566196924947456136),(1865,310372248648528833011484091986929035346056),(1867,9664077854),(1868,13208332681419566997542),(1869,851283145185796126),(1870,128656685768782),(1871,64986551913254707258335368),(1872,810742502202245148),(1873,7859141725703172726934),(1874,101716369547294),(1875,4624921765511848427887129443590280),(1876,111829881506892948957519927),(1877,128657491050589),(1878,4026794001),(1879,435803256654173686345596190750),(1880,1053944579131260967),(1881,1026919682966642856),(1882,108203104088588605979025455),(1883,126450682945583),(1884,12483526717),(1885,1053921484755820575),(1886,73450656238788712510881960),(1887,1288061931101593622),(1888,129207985717422),(1889,1245217),(1891,113260167405646),(1892,14020579451587936239676),(1894,12618036865563303231567),(1896,8154384211972057038987),(1897,3568255359501074026361102250323000474680442912),(1898,369),(1899,1022435325195247754),(1900,8117553796212875042955),(1901,1040450275608486038),(1902,1657453319558070320),(1903,1103514962096447634),(1905,71032730817082911062605962),(1906,3959767066),(1907,11878760480),(1908,1657453319558070302),(1909,581900130890490747562029564038),(1910,8929282601847367581901),(1911,66196326490279354777616518),(1913,13288734801),(1914,1053959970750283865),(1918,1058452574858985606),(1919,986407080079843475),(1920,166029410254886),(1921,7158187966700585042054),(1922,481917599077490714),(1923,129206509232267),(1925,133053390143549),(1926,8929174493463661822102),(1927,1035927976699158551),(1928,932356187030601873),(1929,58639839069354975732777094),(1930,842258351797813276),(1931,55616380669045303061651592),(1932,175925014822941),(1934,56825306493165181198278796),(1936,1277985),(1937,13825064993),(1938,15435874337),(1939,80273610948641),(1940,102814740168737),(1941,66497856869826268782346380),(1942,1026942225639661762),(1943,203417369329699),(1944,73450914502215694894686402),(1945,129207784300683),(1947,569517102945257196904988704902),(1948,12415631391),(1949,133605830647955),(1950,120410617757789),(1951,104580717400684026562592794),(1952,109412029908202684592807978),(1953,228704593240096),(1954,1876001),(1955,123323420558928413895180320),(1957,52174349017582079009859655311515041832),(1958,73450877464594764998754476),(1959,14497276099),(1960,7453326872378002735243),(1961,990912328303599755),(1962,202317388120111),(1963,810745251450986526),(1965,8929210537655454359691),(1967,8634058125027982229642),(1968,133603750527158),(1969,71032804604064704868483266),(1970,13356496605560697380894),(1971,190221619183690),(1972,126039150752886889338339354),(1973,12765561280206010277919),(1974,27808651527885493341773846),(1975,14630469665),(1976,15704342561),(1977,601709890642776143012215996550),(1978,4929207434422672393067065496780935),(1979,6174736416),(1980,13825089566),(1981,175925887434799),(1982,58639802162356030840946826),(1983,8671005645374336917638),(1984,1040455772025577647),(1985,8486322008206566809616),(1986,12765556771658043711519),(1987,8523368657782637453447),(1988,8633859946850014077069),(1989,517964540790104090),(1990,73449401725068868234485894),(1991,12765664862997775466522),(1992,1026922431410167961),(1994,986402681496109195),(1995,12765664863547799822362),(1996,14497112150),(1998,1292566082363932698),(1999,104576326557677776622018591),(2000,371),(2001,202317387923473),(2002,391843406298734618),(2003,66496823744058005826723980),(2004,73449401720561968193028230),(2005,12148154542),(2006,58830449360938),(2007,1089987120515678387),(2008,193520220766225),(2009,193519952715808),(2010,335),(2011,486447589735653418),(2012,6107562016),(2013,6979977264),(2014,7018293144695921571928420030791706),(2015,7248511035),(2016,14026506272),(2017,113812742430859),(2018,1585314902959194137),(2019,5368971293),(2020,463919145969901590),(2021,1026942225639669967),(2022,2213861508018545573910),(2024,343),(2026,12415533088),(2027,11677433888),(2028,11476099122),(2029,517946396431958042),(2030,1675401740792848436),(2031,1058470171138973835),(2032,2028436574840827119644608366379039),(2034,8080646800015419990151),(2035,235851418828832),(2037,1359921),(2038,111063963557966),(2039,7505090787060779112545627602010162),(2040,684626314170916880),(2042,202317320814639),(2043,990894732291956769),(2046,119860592615502),(2048,15368421423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c547895b1045 0x1abc6f48a5901de 0x7405380050d2e 0x269c0bf83511266) (w 0x1c14385891b128e 0x201475c880f0186 0x206c021814909da 0x48c2b58811100e)) (q (w 0x34c2ab8ce50aa2 0xa8c5f440c39e42 0x3c84061811d0f82 0x2032061c0630652) (w 0x205c40a808f1f4a 0x1a145f2828881a7 0x1d43e080850002 0x39f42a48b5501a6))) (q (q (w 0x20140318675103a 0x339473040ef8186 0x3bc3b181471032 0x3be06180590826) (w 0x51c40c828b1281 0x34a08ec0c30826 0x4740a687630bee 0x30c02c80ef091a)) (q (w 0x331c75040c3900a 0x25ec22782930002 0x18c194870d072e 0x18c0618a531c12) (w 0x294c66485468187 0x18c79080c30246 0x3c84031832902ca 0x18c1948b7e8187)))) (q (q (q (w 0x18e79080c31d72 0x324a061c1c31565 0x1cf41cb40d3805e 0x7e2077c70d0de6) (w 0x362c304411d81ea 0x113e334864e8513 0x2432276c2a30fbd 0x3caa2a3c75713ea)) (q (w 0x216cc2d90f4e 0x322c6b345f784a2 0x26d429e464f87c6 0x1ec425a864e8ceb) (w 0x1a9643386768d0b 0x24c2357c4bf1a11 0x34fc43446eb8592 0x166a39ec1a9035a))) (q (q (w 0x1e6c7ee46e78dce 0x270462486390ef7 0x2a1c30a8ca10bf6 0x2d0c70486a310f2) (w 0x31243bd47a786e2 0x18e474786308ef7 0x32842fd89c10f4e 0x1a8c43c8a87146e)) (q (w 0xdc45a184dd1c12 0x18e630a8fbf08a2 0x114431c83fb16b1 0x26644b28631065a) (w 0x38243868879146e 0x3efc1b88b4309ba 0x1bc39746398c2a 0x2f3468d472f82fe))))) (q (q (q (q (w 0x184c0c28b368f4f 0x354c3de837f1082 0x38f40da866f1046 0xd9463985af09de) (w 0x48c49c4185848a 0x19be23a894489df 0x3b4a3d4cad51dc5 0x148c382845506fa)) (q (w 0x3794198852113ca 0xa6c3328b411eee 0x221c47f88cf10da 0x9323e0c8030332) (w 0x2bbc03582211af2 0x29945b781cf11be 0xa6c2ab88d10cfe 0x221c43c8a3706d6))) (q (q (w 0x93456688b0849b 0x2d041f08329113a 0x664443829b0cca 0x1992126c7c11006) (w 0x66444387c1865e 0x66452d47db9006 0x34e4780481391ea 0x3b4c1b782591162)) (q (w 0xcc436e870508aa 0x2d0443c8de50652 0x233c436829b0cca 0x14840cc888711fe) (w 0x200c40989e50a46 0x9363ed889d049a 0x25142ac848b0e35 0x269c7238de91eee)))) (q (q (q (w 0xccc5f445218f76 0x3e241b247db852e 0x200e0ce814502ea 0x259c01e851902d1) (w 0x155c2b88c011eee 0x5140ce8d231006 0x5a41bf882282d3 0xca412688d11202)) (q (w 0x237c3328b4106d6 0x3c2c4438e79010a 0x5a64438e791682 0x200e49c80a90a85) (w 0x227447587b50505 0x24e406a80e101c6 0x93473c8901025a 0x31c154481391ea))) (q (q (w 0x1464090809f0072 0x15641e08f77007a 0x1c6c034805f099e 0x67424985e31baa) (w 0x98c4118ddf0c62 0x23fc467825506f6 0x2d0412688d11202 0x379422a8879146e)) (q (w 0x221c33283290536 0x13645d140399cf2 0x37ec1fc8a591da6 0x39b4155855d0e9e) (w 0x269c01c81b90406 0x276c43c86dd0f76 0x379422a87050efe 0x23d43328b4105ce)))))) (q (q (q (q (q (w 0x1b5403f80790d2e 0x237c0b488131b7e 0x39e414d88cf010a 0xe6436888711fe) (w 0x251426783fd10b5 0xe424389671f76 0x237c0b488130d16 0x1154042807900fe)) (q (w 0x233c436829b1bca 0x221c468890111fe 0x4b440140399cf2 0x25020b4c7bb0e82) (w 0xe43f0424d8826 0x1adc0ac4039910e 0x1eec59c8fc716fe 0xe442042ab8ade))) (q (q (w 0xdee33f8a0c8073 0x2dfa3f0c36b1419 0x12347e34803865e 0x32c1a083029027) (w 0x12a40718560902f 0xbbe17789d68953 0x1586242805b1431 0x280c346805b1955)) (q (w 0x20ee73c8fb89037 0x2dfa420ce4f1bd1 0x312457b8b4305d6 0x22061fe87c910cf) (w 0x81c4678d45128a 0x37943c28aa50d7e 0x21b447f8e79120e 0x6e41b988b0910f)))) (q (q (q (w 0x18a4341825d14fa 0xe447f886d040e 0x9761bd8632840f 0xdce6f287851cf2) (w 0x81c33e8b1d0eed 0x37943d2870506e6 0x15ac443894509ae 0x39e46a288cf1882)) (q (w 0x8cc6eb420791fe 0x39e413c8b7f05c2 0xe42f9877f136e 0x19fc13082339892) (w 0x1b54103862f0c6a 0x233c4368c410f92 0x35146f2878511fe 0xd12103c8871cf2))) (q (q (w 0x173446f890519ee 0x1d9c39585a910fa 0x8ca1b9c03911a2 0x19fc13083730dae) (w 0xff4475862f0c6a 0x2f0c103851d07ea 0x21b47e3856b1046 0x1e143b58aa711fe)) (q (w 0x146443c89ad1bca 0x39e46a28557128a 0x20ec47a88870be6 0x2a145ce88b0840f) (w 0x972119ce790072 0x39e46a282070526 0x37da103cde50f0a 0xeac30a8907030a))))) (q (q (q (q (w 0xe447f88cf08aa 0x22c4506836b0f4a 0x39e46f28705183e 0x616103859107f2) (w 0x30d41b28dfd120d 0x19fc6af81450826 0x296c7bb88f50aae 0x307c41188b1030a)) (q (w 0x3794382803906fe 0x28341b58879150e 0x120c46f41859cf2 0x22c212ec487091a) (w 0x37dc44e832b0ef6 0x241448381f10466 0x1ecc11085d10bfa 0xa3c1468413039e))) (q (q (w 0x97446f83c30902 0xa4c246862b0c5a 0xe447f886d030a 0x3794382876b154e) (w 0x81c2438879150e 0x307c20e89408073 0x86410685de830b 0x8667e1828c840f)) (q (w 0x24e45bf83490e65 0x9760918ee48467 0x8842a88c9706c9 0x185458185fb0826) (w 0x13ac270865284c3 0xdee7da8cde86e7 0x1076151818d17e1 0x14fa316cccf0071)))) (q (q (q (w 0x191227bc59309ee 0x156c42d47b38156 0x259c4fe455b8ab2 0x322413d834e9047) (w 0x304c63d427b8576 0xe241dc5730ae2 0x272c01c486d944e 0xea41d28cee910f)) (q (w 0x195632a8038913b 0xd3a458c49f1a19 0x18f432a46ed8dda 0x1772467c49f0b42) (w 0x249c01c48d19c9a 0x238e670803891bf 0x360c4f882c91ead 0x228c0c1881491cb))) (q (q (w 0x60e41987f5111e 0x12a214cc1330531 0xe046a444a9825a 0xaec1958f4a91cf) (w 0x61c6a048eb840a 0x10dc6008ed891eb 0xaec1408b6091f3 0x18dc20b48ff9fb6)) (q (w 0x24064f78038882f 0xb7225fc4bf0071 0xb2401c42dd8c6e 0xb3616680388593) (w 0xe2167c2cf0071 0x194401c46618cc2 0x194e32980388ca3 0xe22d5c5ab0071))))))) (q (q (q (q (q (q (w 0x18dc2d849059326 0x192632480388b63 0xb6a326c64d0071 0x18dc26542db8c6e) (w 0x12d625a80388997 0xe225cc4b90071 0x18dc26444bd897a 0x133631b84cc8993)) (q (w 0xe2262c4c50071 0x192c01c44c38986 0xb4e16980388c97 0xe232fc65f0071) (w 0xb5401c42d785ae 0x1ef631b87bc85ab 0x1ee2483caa30071 0x18dc2d747b98c6e))) (q (q (w 0x242e57380388b5f 0xe2489cad90071 0x1d0c01c491f957e 0x249e31b8ba68e87) (w 0xe2496c92d0071 0x314401c49339592 0x24264848038927f 0xe24abc63716d9)) (q (w 0x2c1401c43ad875a 0x25ce614803892df 0x14aa405c80b0071 0x29dc01c452b8c6e) (w 0x264e53380389303 0xe24cfc637181d 0x18dc53c49a198de 0x26d663680389353)))) (q (q (q (w 0xe24e5cc690071 0x2d1401c49299252 0x27466ae8038939b 0xe24f1cd5b0071) (w 0x2c6c01c49e59ada 0x25e64bc803893df 0xe24fecbfd0071 0x263c01c4a1f97ea)) (q (w 0x289e6c88038931f 0xe251acad30071 0x36d401c440d881a 0x29566d9803894a3) (w 0xe2531cdb90071 0x2ae401c4a679c0e 0x29e65bc803894ef 0xe2498c9310071))) (q (q (w 0x380401c472d8e5a 0x25a64b4803894fb 0xe23fbc7f70071 0x18dc5974a85975e) (w 0x2a8e31b8eec951f 0x3882559c6371ccd 0x30e401c4ab98c6e 0x117631b845c957f)) (q (w 0x3d6a564c6371e19 0x3cec01c4ad38c6e 0xa6014803895ab 0xe23f5c7eb0071) (w 0x2fe401c495b92b6 0x2b9e7c6803895b3 0xe2358c6b10071 0x3d8401c4ae998f6))))) (q (q (q (q (w 0x2b0e5618038960b 0x162a58dc6371cb9 0x18dc17a458b8c6e 0xa0e31b828285eb) (w 0xe258ecebd0071 0x309c01c4b219b7a 0x2cbe7d48038964f 0xe259bccd10071)) (q (w 0x238401c425f84be 0x2cf631b8fee91c3 0xe24a5c94b0071 0x18dc5f04a819502) (w 0x23631b808c968b 0xe254aca950071 0x18dc0b14b579806 0x34631b80d082c7))) (q (q (w 0xe24eec9dd0071 0x18dc64e4b47968e 0x2d86798803896b3 0xe25b4ce870071) (w 0x2f6401c4b6b9e9a 0x2d631b80b496db 0xe24c1c9830071 0x1abc01c4b719b9e)) (q (w 0x1bae37580388d5f 0x152a5bacc4f0071 0x18dc0fc454b8c6e 0x1a96352803883f3) (w 0xe208ec6370239 0x3dcc01c46858d0a 0x2e9e5d8803896f3 0x3eba5d7c6371dbd)))) (q (q (q (w 0x104401c46378c6e 0x82610480388823 0xe25d8cf750071 0x380c01c444f889e) (w 0xdce1b9803897b3 0xe241dc83b0071 0xff431a403991ca 0x2aac3848b99146e)) (q (w 0x14cc70a48e5872a 0x23cc1158f0097b7 0x304c1a24be1914e 0x2f9600780170012) (w 0x2fbe4e5807106c9 0x11022c3c5650b0d 0x146433b4bf5897e 0xa9c152801097f3))) (q (q (w 0x300e3518c4697fb 0x115a603c2bb0e65 0x237422bc8790b46 0x275c7354c0f91b6) (w 0x19b44564c1d81aa 0x25243194c27915e 0x7c45f080009853 0x26543184be1839e)) (q (w 0x124c5e449958c66 0x27de24689f69793 0x20aa61acbb71145 0x2edc4474c39830e) (w 0x146461c8b38988f 0x1ec2514b39901a 0x31367e8873a9873 0x1662627c0491f1d)))))) (q (q (q (q (q (w 0x9ac1c24c518eae 0x31561b88b7e870b 0xc02634c88902b6 0x2fc43008c6d8442) (w 0x10bc6af4c6f86e2 0x31ee2d58df698e7 0xeaa33cc6791a89 0x1e946a28f770926)) (q (w 0x82c7414c939bca 0x324c31983fb87f6 0x28345f484550c62 0x1902649cde50f0a) (w 0x3f9c3854c97860e 0xc3c011830c8e17 0x340098f268047 0x327600b8ea6861f))) (q (q (w 0x1c22650c1871031 0x32966e0829b1ce6 0x21b456a80bb14a9 0x223460940bb9302) (w 0x260625f8ae3112e 0x56c24685470b35 0x242440583c3111e 0xf042ab84131302)) (q (w 0x244c2a7890715c6 0x225c3ce84bf111a 0x20ac49b8ba48a8f 0x34442a7880d0246) (w 0x12fc28b80d502b6 0x225c05d89090a32 0x21246b18546926f 0x2b8c60989d115d2)))) (q (q (q (w 0x21b416b84bf111a 0x26216bc8970176 0x2ad40168c33033e 0x56c0bf80d50a2e) (w 0x15dc3ab891b1056 0x11a44e88b570a32 0x5242bd89b508c2 0x56c16b8123028a)) (q (w 0x155c44b80bb097e 0x27dc447402d9266 0x26d44e883e50a32 0x24dc20981490786) (w 0x2ec016895b0a9e 0xb625f889702b6 0xfa43ce842f1825 0x12fc44b888d0a2e))) (q (q (w 0xb5e4e8895b005a 0x3540ad89391055 0x12fc2a7812305ae 0x2e54128887085af) (w 0xf04214842f152a 0x28d4329840109d2 0x29f405c80bf0a2e 0x153c02c82d71092)) (q (w 0x12fc44b888d12b6 0x56c28c8c4685af 0x223444b8f2c8803 0x20aa200c40105ae) (w 0x48c63a84870b06 0x56c3d8879d153a 0xb5c2ab802d097e 0x100451a80d513a2))))) (q (q (q (q (w 0x155c0ad80de805b 0xb6016888f05ae 0xb5e28c815b1945 0xb5c5218c191091) (w 0x225c1e084df11f2 0x3ddc2ab8b39111a 0x108a16bc15b0a32 0x339c22b85f9045e)) (q (w 0x344444482d71132 0x14d459c83c109be 0x22347b1889b0c2a 0x1dfc5498557112e) (w 0x159c249885b0e4a 0x56c4a28f7708a2 0x222c44a846f0a32 0x115c5b185f885af))) (q (q (w 0x185444d889919ce 0xfc41f7885b0e4a 0x226c447888b112a 0x223c7b182d70b62) (w 0x1dfc549894508a2 0x3ddc2b3888d112e 0x56c28c8a5b1126 0x14640ad8945091a)) (q (w 0x96253802485af 0x224c16b8ac5188d 0x56c4a2848714b6 0x50c42442d78a32) (w 0x2fcc0e64401827e 0x115e0ad8c468847 0xc42234c4a70c85 0x190a274c8931ab2)))) (q (q (q (w 0x129c5a78f8b0cfa 0x104c48645478576 0x1c9612d82348cfb 0x28a2438c3291309) (w 0x23e60e589dd1bda 0x1272499c0fd03f1 0x24de455855d1e8a 0xc843fe832f112d)) (q (w 0x1304283852f05ba 0x155c194854f0cee 0x170c7a2849d173a 0x379438281cb0b7e) (w 0x66463749819156 0x225c1588c1b0ffa 0x26040918b4f0e9a 0x24dc47788ab06e2))) (q (q (w 0x219c59187c8926f 0x230443085b30c2a 0x21dc46c49818542 0x260447e8b9f04d2) (w 0x127460f855d11de 0x1cd445583bd0b7a 0x3d140e581c50f76 0x1e1449b86bd077b)) (q (w 0x7146d48de50e0a 0x270243bc1cb0392 0x72445585c98b92 0x268c44b82bb0b7a) (w 0x22ac2df85bd1d82 0x2fe427e493790ee 0xc347a28bc90652 0x225c0e782bb0c72)))))))) (q (q (q (q (q (q (q (w 0x170c2de89a30bba 0x230443085bf0b66 0x159c3dd89a710ee 0x38243798b430cb6) (w 0xdc449b88fd043a 0x400400048779156 0x22ac1b88877126f 0x268c1de8da890ef)) (q (w 0x1af41588a990002 0x23bc4f188f913ba 0x37942ae87050f0a 0x16fc2e185bd043a) (w 0x7240e581c506e2 0x17221dec8771156 0xef447e89dd0562 0x22ac0e485bd10ee))) (q (q (w 0x2f141508880877b 0x16cc72a8bb70f32 0x37943c288c110c2 0x18c41058af68b93) (w 0x26043e48a0d17d2 0x2c8c46088610b66 0x21de30a8de50f0a 0xdf426c84911da5)) (q (w 0x2d4c7bb859b1756 0x322c5918877043a 0x16cc30a85c911b2 0x3d1427988c110c2) (w 0x7146618c11134e 0x1e1438281c90396 0xd6447e8de50f4a 0x17261de85c10b7a)))) (q (q (q (w 0x16fc2e18bf91eed 0x47a286650652 0xfec31848778b92 0x21842d9867f1bbe) (w 0x19945a0829b1182 0x46f287851e8a 0x25121fdc8770b92 0xbac5e48c4914b2)) (q (w 0x21842d98b7f141a 0x159c1fd86bd1182 0x72c0e481c50ad6 0xd6447e8b431e8a) (w 0x24dc1de85c10b7a 0xd6624a8fa285d7 0x1af428f80dd1b09 0x330c7a2814507f6))) (q (q (w 0x1574477856f103a 0x72c0e481c5077a 0x225c1c48be28b83 0x13244f78c9313ba) (w 0x6740b980c71a22 0xd646d385c10ffa 0xdac33f8f451986 0x38243c286f305d6)) (q (w 0x23bc40e81451bca 0x16f42ab855d0ade 0x21842d983bf0b86 0xfec35e83bd1182) (w 0xbae0e281cb0392 0x2eac33b8bc91fa9 0x1c143d285190a36 0x170c6f28f771a8a))))) (q (q (q (q (w 0x230443085bf0b66 0x72c0e483fb0d7a 0x7167a282eb038a 0x13320e4c06b0e4d) (w 0x72e237825f15a6 0x138c33b85e30d7d 0xf0c241848712ce 0x273c27f85030a32)) (q (w 0xe9c69d883f0ed6 0xbae0e28835093e 0x32d43e184870f11 0x273c28183c30906) (w 0xbac69d883f0ed6 0x20d424f80d5067e 0x2f455e81cb105a 0xbac73481c885d7))) (q (q (w 0xe451f41c9817a 0xedc55e87a3067e 0x72405e84cd098e 0x18c4439878e8073) (w 0x178c30a83710536 0x4115833f0cee 0x1334271803902a2 0x20b40e48c57098e)) (q (w 0xe605e8abd0396 0x40605e806b0201 0x1dac24289cf1885 0x127c06a8039086e) (w 0xe60808abd106a 0x10e40e4c965107d 0x1c9c2858977090a 0xe428380bd15ae)))) (q (q (q (w 0xef633a859a85d7 0xa4c14d82190001 0x2b5c393850b05d6 0xe605e80390a0e) (w 0x2e0410cc13315d9 0xe5a175c7d70f9a 0x1c14511827d0662 0x1f6c0b48fad00fe)) (q (w 0x1f7c12f85a31bca 0x10dc21c87d705d6 0x1f3c3df80190fba 0x1cc209846f0fb2) (w 0x2be4342427d893e 0xbaa1dfc5c501a2 0xefc18d807306d2 0xd1421b805b00b2))) (q (q (w 0x104c24f83a704fa 0x3e42428483032e 0x2f401c850715ae 0x864490427d81aa) (w 0x28341b5835f0f9a 0x68c68042198fae 0xa2c24f85430252 0xccc03787a68347)) (q (w 0x1c344b5839702fe 0x1fe4453836f1c12 0x68c45d885d11da 0x68e0cb836b06be) (w 0x1540d181971419 0xa4c148831b0432 0x10dc02d8059051a 0x141c56b83a71812)))))) (q (q (q (q (q (w 0x65c13e8001017a 0xe4242841301f2 0x5920d1c0d5093e 0x2b5c1d383291812) (w 0x1fa40c480bd0a0e 0x141c56b8039017a 0x3b0c332416581f2 0xca407c82910002)) (q (w 0x12140b2805b0632 0x8662f1850882cb 0x46f287850cee 0x138c24385070522) (w 0xa364f9867684fb 0x1b7c4d98f6717c1 0xda4284878f0f0a 0x281c59d80010bc6))) (q (q (w 0x127c13e831b051a 0x16c427184870a0e 0x120c4b38499096a 0x68c0b28413074e) (w 0x16402d8439086e 0x59472981c5090a 0x2f41d3850715ae 0x2d72080c10102cb)) (q (w 0x259c24c84e30be2 0x6ec03980190906 0x257a00cc1c5074e 0x3024000801909be) (w 0x2f41d3810101ea 0x3d7a00cc1c50072 0x131c26683bb0c5a 0x2be425c83c08203)))) (q (q (q (w 0x29d452f89610b62 0x68e0e285e1074e 0x642f081b50202 0x664428165017a) (w 0x40602a805902e1 0x604790827d890a 0x263466b84c709ca 0xc6618d8930851b)) (q (w 0x133450382910f3a 0x16c21c80bd02ca 0x291440c43458032 0x27e42a188f3114e) (w 0x2df409486bb136e 0x67403982ea86bf 0xd14000835f0202 0x127c06a84130872))) (q (q (w 0x335c01c8e69051a 0x640e584c709ca 0xe624280bd02ca 0xe20b2c1c51311) (w 0x376a00cc019131a 0x1b2c0274039833a 0x142c1e180d5093e 0x3ad43ef40198032)) (q (w 0x15e20e5c7cb0fba 0x32b433b82510682 0xb6a146c1c5000e 0x2d144f5824f038e) (w 0x363c790897a849f 0x19dc19481110682 0xa34000824f0432 0x38246f2870d0f0a))))) (q (q (q (q (w 0x13243dc83b709ca 0x121c53a802f000e 0x12142a2854914be 0x25841d38103158e) (w 0x6405e81070062 0x33cc6494111838a 0x86641c882f104a 0xa6c10c89651d75)) (q (w 0xd8a10cccb50002 0xca41b586770c96 0x2fc45f48ead115e 0x2592127c7df09da) (w 0x93c243802f1492 0x259c2048cb50432 0x2b1c08884b90782 0x258453a8103074e))) (q (q (w 0x12142a48a5f090e 0x6405e81070062 0xc401781a3038a 0x40e00c80bd020e) (w 0x121424384130779 0x20da088c03114be 0x276427f41a395ea 0x178c74186e68433)) (q (w 0xcac196867711ca 0x3fac28e8be90652 0x23b44498f6f0432 0x35457a88bb10ba) (w 0x104c52f8487005e 0x104c0d18031090a 0xc4027849f090a 0x315c26384e3099e)))) (q (q (q (w 0x6405e81070206 0x68e1d386fa8207 0x71408184b50a16 0x121421c8efc8433) (w 0x142c05e83a701ee 0x1574088424f8206 0x40cb8daf051b 0x93c07f8219093e)) (q (w 0x216a175c0bd0032 0x217447688a70e5e 0x1a842ae856b1176 0x1eec4a284d71cbe) (w 0x3540c983459a8a 0xfc42438219032e 0x12d428589610782 0x33c40818a4d074e))) (q (q (w 0x6412780ff05d6 0x44210cc1c5017a 0x167a088c8371a2e 0x18441b386130826) (w 0x3db4091884d0c12 0x1da442f855d14da 0x3dc6e58727036a 0x2f424f83a701aa)) (q (w 0x37cc453424f8206 0x22ec42e88ed0ff2 0x35144a2828d0ad6 0xa3600d80d51272) (w 0x38243798a4f09d1 0xa3467880010e9e 0x444526848701aa 0x2f400c824f01fe))))))) (q (q (q (q (q (q (w 0x18ba088c49f0206 0x37944f487850cf2 0x31942ef85a10bc6 0x221410c849f0222) (w 0x93c07f8a4d090e 0x40c28580bd0032 0x3b0c07b8f268223 0x29c405e81030222)) (q (w 0x142c53a81030a16 0x255408141118206 0x178c3be89e88433 0x1cc3ef81cb0b46) (w 0x75c4e1876b154e 0x245c56f8e090de6 0x141c24f80d50002 0xb9405589428397))) (q (q (w 0x27a43228aff008a 0x226c673801b1272 0x211c445884902b6 0x1dfc549876b0f2a) (w 0xa3653d85fe849f 0x389c34b85691f61 0xaec14688cb0fbe 0x19142dd81ab057a)) (q (w 0x1e546f2875713d2 0xa363bf8a930ed6 0xbae147829307c1 0xbac3ff435f9002) (w 0x114146835f0b46 0x6c07b81971272 0xa362d88c6501aa 0x93c14681b10521)))) (q (q (q (w 0x2f424f80d50396 0xf041f884130a6a 0x31941d384b30852 0x16c410c8437110a) (w 0x40c25f80190222 0x12cc28586fb038a 0x72e0e28103074e 0xaec1108b451059)) (q (w 0x1e5454986450bfe 0x20f43b5877f143a 0x31940e5882b107e 0x104c2a48437110a) (w 0x127c25f85b10432 0x4440818019017a 0x86668b8b528397 0xa42127c50b1431))) (q (q (w 0x127c5fb428d8ac2 0x72c081850b106e 0xd7e2b08c5885d7 0x7f21dec1291271) (w 0x7f601789a918fe 0xe40fe8f210779 0x120c51f848500b2 0x35434d802f01fe)) (q (w 0x16c405e82eb0032 0x249c27084e50222 0x72c08185070a16 0x6040808f2083fb) (w 0x2e0401c8b7c8203 0x14fc47f8cdc877b 0x56c13e81291942 0x1d0456783bd0302))))) (q (q (q (q (w 0xa3400087bb0d42 0x127c06a800701fe 0x138427280bd05d6 0x72c283850b124e) (w 0x64088810303fa 0x142c5de892683fb 0x44413ec1030a0e 0x9f20fec1cb03fa)) (q (w 0x2d1213ec1110396 0x121449c812300b6 0x13840fe827d1fee 0x2f406a892709ca) (w 0x72c28585070032 0x38a20fec2eb0206 0x1cc03f87cf1f06 0x10c17d800115be))) (q (q (w 0x382449c86f3068e 0x68e0e281a284fb 0x102459d864d06d1 0x1714242868500b6) (w 0x9f456783a70906 0xbac28380d50346 0x40c28581fd096a 0xd7c00041a38032)) (q (w 0x1c3dd86a11702 0x193c1f8834484fb 0x121c4b3827d0b8a 0x120c0e284b5074e) (w 0x4440e580d50346 0x40c28581fd05d6 0x259c65a40198032 0xe9c08181fd096a)))) (q (q (q (w 0xf0200cc1c50032 0x59421680551d12 0x142c00c848280ab 0x259c02a40198206) (w 0x4441274055838a 0x6608180190396 0x171a081c1d70e51 0x44624a8aa515a2)) (q (w 0x5d20b2c4cb0051 0x592032c0651da2 0x255a0d1c3bb0ae6 0xf020e5c3bb085e) (w 0x71449741fd838a 0x9f60e28996849f 0x257a146c1c51619 0x71400a42eb838a))) (q (q (w 0x460e28010802b 0x304a005c1c50015 0x7140bd4345838a 0xd7e0e28c0082f7) (w 0x286a1dec1c5158d 0x7143da43bf838a 0xfee0e287908783 0x21ba204c1c51255)) (q (w 0x7146a5442d838a 0x13260e28d6e8933 0x2952266c1c51559 0x71472544df838a) (w 0x13960e28d9689c7 0x1ac2274c1c50eb5 0x7145744507838a 0x15e60e28f908a13)))))) (q (q (q (q (q (w 0x732050c1c50141 0x71458e41cd838a 0x16ce0e28e928b3f 0x395a2dec1c5164d) (w 0x7145c745bf838a 0x170e0e28fca8b83 0x259a2e4c1c51d65 0x71465f45f1838a)) (q (w 0x192e0e28d4c8bff 0x2aa233ac1c518a5 0x71463b4679838a 0x1a6e0e28d228d0b) (w 0x1ea2358c1c516e9 0x71468c46bb838a 0x1bee0e28bb08d7b 0x20ea394c1c51ec5))) (q (q (w 0x7145f2472f838a 0x1d6e0e28bfc8e9f 0x208a3c4c1c51939 0x71405d4791838a) (w 0x7160e284228177 0x13a211c0cb02dd 0x2d3425847a38782 0x3f2436584d1015a)) (q (w 0x24e40228081079a 0x283426e894c8963 0x13765a1821d16fe 0x299213bc2771969) (w 0x1ea60e383390992 0x1ad23dac30b17d1 0x3b6a35ac8b701d6 0x20ba3d8c7b10032)))) (q (q (q (w 0xd143d847b9810a 0xe7c1d089628f7f 0x1ff604288b28fbb 0x20761cf839d1f09) (w 0x3d9a411caf51175 0x22ea41dc39f073a 0x25b434d889f0f2e 0x3ac1cc817f0246)) (q (w 0x9f406a858290c3 0x21ce40e882e90df 0x29aa43bcc7d0ba5 0x21e2440c3a10736) (w 0x64441746c38d86 0x1fc47618666910b 0x220446387b10a5e 0x273c55388b30d6a))) (q (q (w 0x3794382876b010a 0x2c22333c875105e 0x16ac360488184b2 0x22ae7da890e912f) (w 0x1aea3eecfa10fb9 0x25841a248c18b56 0x19e246cc7b107c6 0x19e62d587b112e6)) (q (w 0x1a7c0c384871f8d 0xbcc1af814b1022 0x28d44058b61153a 0x20720c3c399097e) (w 0x202e45d828b8516 0xefa0c3c89f030e 0x2e4428481d99e2 0xbec40e8b790e06))))) (q (q (q (q (w 0x199c1828399030e 0xf944e88a18830f 0xc1417d8b710e06 0x202a428c79d0cce) (w 0x2144405c89f0176 0x61e18281870f3a 0x1c0c428c3e505d5 0x202c17d8b7112e6)) (q (w 0x61c33383050f3a 0x30433486529017 0x20745bc8703120a 0x199c182839905f6) (w 0x37943ab818e903b 0xf5c0fe84f50f9e 0x14641cc80b90a2e 0x2a7426181871016))) (q (q (w 0xa2c45d89bd0986 0x61c405881d113e 0xb1453487028f9f 0x1ca43e784bf187a) (w 0x207444f828b1176 0x199c1cc81871016 0x1d044394187905e 0x2c0c465428b8f76)) (q (w 0xe744428861058b 0x73c41786670742 0x25ac3b68a870ba6 0x20bc35a87490e8a) (w 0xe841cd8187116e 0x185c7d64187918e 0xad46fb88cb138e 0x2a1c2e686450bce)))) (q (q (q (w 0x1dac43c8aa70f2a 0xe841ce839b068e 0x9e41cf8003117e 0x1f7444f40038cce) (w 0x61c2d780030c2f 0xe6c4554003918e 0xc4598187873a 0x150c0a488ba8007)) (q (w 0x114c67581230e06 0x114e1cf839d048a 0x114c361c6c31195 0x1d0400183a1073a) (w 0x1912229c6670f76 0x114c15887299f42 0x114e30b839f0742 0x1d1c30bc6b5105d))) (q (q (w 0x25843a746b58f76 0xc22986b507c6 0x114c48788b288a7 0x1eec39a839d0736) (w 0x22ec05d861688a7 0x1eec3a0874710e6 0x114c63d889f0b56 0x1b0c18286670006)) (q (w 0x232a001c3a1073a 0x2c0c0f5864b150a 0xb2416a83251dde 0x1fc403589c9067e) (w 0x273c06a84e70a3e 0x21e43b586cb150e 0xe7c1d0839d0736 0x1fc2229c0031116))))))))) (q (q (q (q (q (q (q (q (w 0x73c28f8325067e 0x273c06a85d309ce 0x21e43b586cb0eda 0x61c4598453118e) (w 0x222c1cf83a10736 0x2d1a229c8b70006 0x10ec13446178972 0x16ac55f8b770e06)) (q (w 0x222c25f874313da 0x3afc40846678006 0x2e9c5b6882f113e 0x12fc510870301aa) (w 0x1ad6001888b144a 0x14643f8819913ed 0xe741cd89d116ae 0x1ad4162419988a6))) (q (q (w 0x25ac23784530742 0x243c3988a930e6e 0x6660cc839b073a 0xe840cc86670589) (w 0x243c3988a9308a6 0x21ba0ccc39b073a 0x2c7c162c557090e 0x2a74091882f0322)) (q (w 0x22cc22984bf12a2 0xb147ca46678332 0x1440a1882f1e42 0x10dc50289070246) (w 0x199c4c181e90e06 0x114c25f81991166 0x3142028c0031116 0x66641d855d1366)))) (q (q (q (w 0xe741cd88ab04bd 0x227a0f4c0031116 0x14445d81e90516 0xe7c1d0872880a3) (w 0xb1615881e980a2 0xd241948a65113d 0x20bc0c88a0d17d2 0x2a9c2e981cf03d2)) (q (w 0xe84001888b0ed6 0x21d21a4c8c70736 0xd24149827f051e 0x24e455385d3039e) (w 0x6441d0839b0ed6 0xd2606a88c7105e 0x1dac1588aa7130d 0xe6c463834903d2))) (q (q (w 0xd26001888b0742 0x29d462f86ab0645 0x222c417819100a2 0x22ec0f482b10006) (w 0x13bc54e43238516 0x64419180d50032 0x1aec14588bb105e 0x227c13c828b1176)) (q (w 0x10bc146854e8517 0x20bc14587fc851b 0x1ec40bd89be8517 0x1cfc51d86748647) (w 0x2d6478982671856 0x1544191808f15a6 0x222c0288399153a 0x1c0a047c4350006))))) (q (q (q (q (w 0x23c0a4814700d6 0xc44587b91166 0x3c4a047c28b0692 0x23c411426797ce) (w 0xd22047c39f073a 0x3f407d870303ba 0x22da0eec0031116 0xe7c1cd81dd0d96)) (q (w 0x23c06a87b91166 0xe7c1cd86ca811f 0x121c0cc88ba83bb 0x1c0c28c8483131a) (w 0x22dc07d87b107c6 0x222c4fd80d503ba 0x23c2d883490006 0xf041a4408f80a2))) (q (q (w 0xac44e487f08333 0x22dc0ee81e901ba 0x222c417808f0332 0x23e41787fd0006) (w 0x23c43a82c513ad 0x376001888b0692 0x22dc63280d11dad 0x22cc06e80d503ba)) (q (w 0x23c43a81f1030e 0xd24001888b00a2 0x1ea454484e48007 0x23e25e8b4680a3) (w 0x362068c57b15f5 0x141a06cc00301ae 0x2a2400540dd91ce 0x2b0406a8fcc830f)))) (q (q (q (w 0x1fa40d788290312 0x24c460d83a709e6 0x48c71e87270caa 0xb4c0a08145027a) (w 0xdac1c08383030e 0xa94143419992f2 0xa8c0c68be8835f 0xf0c24f8512831b)) (q (w 0x6c20eec5cd0c8a 0x7a6124823f0992 0x52a145c4b303f9 0x32ca0a5c55118c2) (w 0xb1642b87271812 0x1b21a4ceb71b35 0x305c0e6406d833e 0xe661228db71992))) (q (q (w 0x241a1cdc4c30361 0x12dc064439d886a 0x15d427084cc8193 0xe867ce817e873f) (w 0x3812229c4d309fd 0x1e841898863008a 0x12de001896b0de6 0xc3a264c5ed166d)) (q (w 0x25246dd4513802e 0x35ac24a8ff08ccf 0x19d66f2875714b6 0x1aae0cd87511f61) (w 0xf0c1f187c7009d 0x1b0e65481fc8d6b 0x279c0fe86b11765 0x14445ef839a8e07)))))) (q (q (q (q (q (w 0x19c4496439b93ce 0x3872394cbdf07d2 0x1cde7bb89450abe 0x1ac438184b50a21) (w 0x29e400846b193ce 0x32ba381c5ab16ee 0x44264820d0422 0x3c8475c8ca4841b)) (q (w 0x303432885e305b2 0x1c0c10681c30cc2 0x181c000861308c6 0x90412483c116d2) (w 0x29cc0298433048e 0x16ac3588ca9001e 0xe6c261844e841b 0x1ca44f3820d0362))) (q (q (w 0x8362d586b11952 0xc041807d0d15 0x1fc13f84b68423 0xb660758e0917d2) (w 0xe6e0018e3f02fd 0x11409680211735 0x313449c86cb0a3a 0x61a227c003094e)) (q (w 0x3a6443241878f52 0x156a264c1a7035a 0x3ddc245807b16a2 0xdea358c003128a) (w 0xc2c8855b07ea 0x1c0e0018b108b23 0xe623a1cd9d1bfd 0x1c423a2c7a10246)))) (q (q (q (w 0xfa431647498be2 0x14f2394c729005e 0x14bc3d8474f89a2 0xe0c11f84168ea3) (w 0x7d407e8c788f73 0x16464847c787d2 0x1f3e124872d0b56 0x312a18bc249062d)) (q (w 0x1a8c1ca8393040a 0x19bc5eb47dd8e1a 0x11ac0ed86948cdf 0xc07587010626) (w 0x1fa6209840888d7 0x26e23f8c2bb1381 0x62619780db0312 0x7f2266c0f30999))) (q (q (w 0xd7c2a781cb0976 0x269c37f41cb802e 0x3c416a89c88dff 0x202e07985108ffb) (w 0x288a408c4c30189 0xc348481d8006 0x1600180048d23 0x1a5a34ac0030d29)) (q (w 0xc38c46978006 0x208e001885a8e33 0x1b1a38dc0030e35 0xc34546c78006) (w 0x1a3e001868e8d17 0xeaa414c00310fd 0xc3bb43ab8006 0x163e001858e8eef))))) (q (q (q (q (w 0x2e62417c00312f9 0xc5e3483b8006 0x21860018b9690b7 0x74a431c0031975) (w 0xc62041d38006 0x21ce0018a6e90df 0x1f222c0c0030b01 0xc21347c98006)) (q (w 0x21d60018dbe884f 0x15a243fc00316a1 0xc71345698006 0xb0e00182c2910b) (w 0x4da445c0031c69 0xc6f441378006 0xd4e0018352913f 0x3f82455c0031c61))) (q (q (w 0xc6fc48b38006 0x22ee0018a58916f 0x2f2245fc0031715 0xc0ac48c78006) (w 0x232e0018f4682b3 0x18e2472c0031691 0xc29046398006 0x1e9e00187a68a43)) (q (w 0x3a0a155c0030555 0xc37648e78006 0x156e001855a8ddb 0x12c2420c0031081) (w 0x66456140038006 0x12c652480008333 0x1ee20b2c16519ad 0x3d5c67647b9838e)))) (q (q (q (w 0x1ec40468b0e91df 0x7e60fc800091f3 0x10de21b80130811 0x23f600e80e30d2d) (w 0x3ae47eb8ee71561 0x2c6c15748ff9e42 0x23fe47f8436855f 0x23fe47f8143086d)) (q (w 0x10de47f8149086d 0x226c44488f51019 0x23fe78c880491eb 0x3baa483cfc71009) (w 0x10dc0da84370c4e 0x1ec34b491798c2 0x24b625f854e9257 0x2ea497c68b1045))) (q (q (w 0x96c431493796e2 0x17e620d8d3f0bf2 0xc824a1c14309d1 0x253616989e51502) (w 0x134a4a8c9751175 0x222a4aac3f308a2 0x255e66083cd0b1a 0x91c79985a110ed)) (q (w 0xd3c025835090ef 0x1d34184893892bf 0x259e345869292c7 0x4824b9c5ab131d) (w 0x9a24bec343077a 0x91461f49819a92 0x261e58281b0930b 0x13a4c4c0eb1061))))))) (q (q (q (q (q (q (w 0xc4c06a898913ce 0x213415d876b0d3a 0x6c41d185e1039e 0x2f3c1294989836a) (w 0x6d44c4888d1f02 0x26260d883a50746 0x3e041298a850495 0xe8c0da8989130e)) (q (w 0x3fb2129c1b1074a 0x3e0400083a5010a 0x6c439381b50746 0x32c19b8302930f) (w 0x8dc109864a8607 0xe8c61f8e710bc2 0x27140a2857a8427 0x94c1d883b314c2))) (q (q (w 0x185472d43b18362 0x262616686548767 0x18f44f380d50625 0x1dac7d689a50d3a) (w 0x106c4c483cf15e6 0x1e0c0e78ab710ae 0x8844c282130bc2 0x6c41d183a7036a)) (q (w 0x15744c3884904a6 0x6c441883b110be 0x455b8cb88427 0x2adc45a43b18362) (w 0x164c7c5463d8362 0x21340998ee4930b 0x2a1c7a088cd048a 0xec40d8822110f2)))) (q (q (q (w 0x217c10987550c7a 0xd5c0878172930f 0x19547a78a2106ba 0x3f221abc3a70052) (w 0xd5c4d280eb1176 0x1a5c29087f3033a 0x106c58381690ec6 0x252c44e88490f06)) (q (w 0x11bc0da8721034a 0x1eec4d38e470e82 0x84c3aa81b10762 0x143a109c85f0c7a) (w 0x1e5c35889a50a32 0xb8c00286e30582 0x244430080d5014e 0x84c426813312fe))) (q (q (w 0x69411087bb0d42 0x6c442f863d0e42 0x20403d87d1130e 0x20c40d8863d00ea) (w 0xc3c0d842138362 0xaac50642138426 0x6943b182ab86fe 0xd5e0d8830f0e42)) (q (w 0x14d41ab89bb14c1 0xd5e0d88213068e 0x84c1ab812314c1 0x97453043578362) (w 0x213411081b10426 0x73c33641b186ae 0x9761238e508427 0x295a1abc3fd116d))))) (q (q (q (q (w 0xe5c7d982e707fa 0xec63828757072a 0x562177c2ef1711 0x351442c8a0d0d6e) (w 0x26c20accc111eee 0x25040af8049095a 0x1eec3a088551ffa 0x18cc13183b0895b)) (q (w 0x35c34a42638c6a 0x143e715800081af 0x841fa868b0ab5 0x1ec0968539121a) (w 0x14e634786ac8a43 0xbe2300c2a51969 0x2a7217cc0f7006e 0x194a31ec4c1027e))) (q (q (w 0x1c7a167c2cf0cc2 0x12cc27846ad8d1e 0x7f2278c55719ca 0x10c427446b187ba) (w 0x1b8e43781b88d6f 0x23628a808d0a2d 0x1c7e04f8465012d 0x340c08e75049d)) (q (w 0x3b0c65a80371e42 0x2c1ef821a8ec7 0x34034806703fa 0x46408f80cd0132) (w 0x3dc01b876305f2 0x6047618f21196a 0xf7e310846c8437 0x188665a80371d85)))) (q (q (q (w 0xa3c14882150b91 0x187c4b28f708ec7 0xa4c10a8dd10b92 0x2f4c019871f0ec6) (w 0x3341dc851503fa 0x60417c811f0232 0x188410d8487001a 0x3b0c07b8cb51e42)) (q (w 0x153207bcec30a5e 0x3c9a08cc4c1027e 0x3c8407b811919fe 0x17c7ec805c8233) (w 0x123c15d8cb51e42 0x26202ec0f71e4e 0x1740ad80f91336 0xd7c01e805f0302))) (q (q (w 0x2da465a8ec3061e 0x3c9c0a18119086e 0x341a02ecf2101ee 0x3cc063835f049e) (w 0x4642b9805d002e 0x17665a8f211d86 0xe40ba80cb0709 0x1514286411980be)) (q (w 0x26404b83ff0232 0x31ac12781fd007a 0x3b0c0c0805f0862 0x86e1d28cb51e42) (w 0x15cc1af803d0f11 0x5cc1788d8e85f3 0x31c26080c505f2 0x3dc0c0821b1e4e)))))) (q (q (q (q (q (w 0xe9465a8f211d86 0x50c09f8f26818b 0x3dc790805d018a 0x3162f8848080bb) (w 0x301a0b9cacb0001 0x14f210dcb4f0716 0x1cc44fc8dc71a2e 0x132a178ccdf0836)) (q (w 0xeec23084651f4e 0x33401c8f2685f3 0xbe40fe839f145e 0x32d479080f70302) (w 0x126a187cec301f2 0xc3c06084cb0776 0x121c1788f71041a 0x3c8c02e8f6f091e))) (q (q (w 0x3dc1f683a30786 0x127c76180f907fe 0x121c1bd42f18a0a 0xf0c791805d1ede) (w 0x267c16380b4861f 0x8346ba85d9064e 0x1194231830f1ee2 0xbc4288827d049e)) (q (w 0x3c84761818101f2 0x3dc1f683a300ba 0x14bc76140b587fe 0xbc6231849a84fb) (w 0xe408c810d0719 0x35d43de849b08c2 0x3c8402f8ec30302 0x142c7938973196a)))) (q (q (q (w 0x17405a82f101e6 0x3b0c1ff80f707da 0xbe406084ca8073 0x1444106849b0776) (w 0x3c8476181810072 0x9f41ff80f707da 0xdec7b8403980ba 0x1747b784870072)) (q (w 0x143201cc3c31e46 0x354410d40b5896a 0x145428680d509c2 0xbc606680b50302) (w 0x1d6c0498dcd1a39 0x7ec4808f7085f3 0x15c2a182870836 0x126c0b884630246))) (q (q (w 0x25c01d803d021a 0x3c8c761818105f2 0xa1e65a8f2100be 0x166430d84d906ad) (w 0x2dbc2be829b1f76 0x404288391a2e 0x1e143a08371050e 0x13cc6f287bb0eae)) (q (w 0x4247918f6f090e 0x3dc7938ec3176a 0x249c24f8515091e 0xe413e850d02ca) (w 0x3c9c02f82f100ba 0x123c65a8f2101ee 0xe413e8bb502b6 0x3cc28a41659d86))))) (q (q (q (q (w 0x3b0c01c827d02ca 0xfd449d8d028073 0x186c2cc88b70bca 0x269c553861319e6) (w 0x20e43dd876b1f7e 0x6442948d171e4e 0x133c08480f709e6 0x93c76187b11e4a)) (q (w 0x123c28984970be2 0x121c02e8ec3196a 0xdc468940398072 0x7f40608e8a82cb) (w 0x3cc06385290a22 0xbc61c2809c850f 0x3eac17cc05f029e 0x14540fd810d0522))) (q (q (w 0x1a7c02b83ed176a 0xec01e809d0232 0x3b0c297805d1d22 0x3c8407b8f2700be) (w 0x7ee0c08039196a 0xec2758115191d 0xdd474881fd073e 0x3c9c0fd8dc302c2)) (q (w 0x32d4790805d01ee 0xe4761852f0a26 0x116c49241158302 0x341c0fe83ed050e) (w 0x3cc06385290a2a 0x32d4289852f022a 0x3dc0c08ec31e42 0x5bc17b82f0822b)))) (q (q (q (w 0x604288811b0182 0x14bc06380f30072 0x14a400b81fd00d2 0x5842968d0682c3) (w 0x3c8465a80c701e6 0xbd4201899e82c3 0x7ee07c8bb5067e 0x123c5a7828782b6)) (q (w 0x1743d8802902c2 0xdc47b78133022a 0x243a17ac05d091e 0x183445b841307ea) (w 0x184c30d87350cb2 0x1eec2be8b5f0442 0xdc415d89c11f7e 0x20e43d58f71050e))) (q (q (w 0x123c084837105ea 0x155c0b08f231ede 0x13cc02e87b10052 0x4342884109822a) (w 0x43606684cb1d22 0x46c0a782f705f1 0x3e428884cb019a 0x3c8401c805d0302)) (q (w 0x3dc0b08f27196a 0xdac5a742878212 0x4340b8814f0246 0x123c01c805d0302) (w 0x3dc0b08f2700be 0x56c0848cb51e42 0x2c0405a410d850e 0x2d41ef81fc816b)))))))) (q (q (q (q (q (q (q (w 0x4417f82f70236 0x1cb401d803d04d6 0x53c02b8099013a 0xe40c081710202) (w 0x45402e84f31f32 0x3dc0b08f2700be 0x4340848cb51e42 0xe40c082f0816b)) (q (w 0x3dc0b08f2700be 0x3c8405a80cb196a 0x7f413782ac8203 0x27401d803d0022) (w 0x32c06681010132 0x3c9c02f8109016a 0x13cc7cc8f21196a 0xe402e80f70302))) (q (q (w 0xe6761852f02c2 0x3c9c01e8a511d21 0x24b457184cd06be 0x3dc0c08145097e) (w 0x144c65a8f211d86 0xa40ba405d8072 0x6040a0874900be 0x31c408409d8072)) (q (w 0x3dc7938905027a 0x144c7908ec30072 0x32d45958f20816b 0xffc5ea850c8203) (w 0x10cc12781fd0132 0x4401d81010826 0x60404e83830702 0x1747b785131d86)))) (q (q (q (w 0x5041248cb500be 0x27601c8f21016a 0xa41c184391ac9 0x2740668ff702de) (w 0x17476181810492 0x2d402f80390282 0xe204eccb51e42 0x3c8405a805f1ea2)) (q (w 0xe040b74101996a 0x345c52e41098196 0xa4720808506d6 0x16cc06685f11e46) (w 0x2641498215090e 0x4008803b1496 0x174289823d0486 0x17c084809d1ee2))) (q (q (w 0x3c8405a8141196a 0x4360c080391d86 0x8542f880cd0b65 0xec04c8097087a) (w 0x1541eb81fc812f 0x5bc0328029019a 0x25c008838302ea 0x274084810d0202)) (q (w 0x17405a814100be 0x3c8476180390302 0x39ea02ac513196a 0xe0c2fa8f270282) (w 0xe407b818100ce 0x17665a8f211d86 0x5040078b4500a9 0x30ba02ac0391e42))))) (q (q (q (q (w 0x174008805501f2 0x9f40c08ec3196a 0x3b0c79081410212 0x259202ac1810072) (w 0x3dc404c8293090e 0xec02a82491496 0x6040a081090022 0x32d47908ec30072)) (q (w 0x854050401180ba 0x5c400a803b1d3e 0x4f407980c70212 0x3dc0c080111e4e) (w 0x32d47908ec30072 0x322008c05d0a26 0xec0fe80150596 0x4f407980c71a0e))) (q (q (w 0x1a4793824f0f12 0x144c02e801100be 0x6047618f21196a 0x26aa008c03901ee) (w 0xe60038a4307ce 0x15649c8ba102bd 0x22ec28083f309f9 0x361202ec56b0f92)) (q (w 0x20443040658246 0x1bcc7588312812f 0x4c45b3409d9c12 0x2d609689388143) (w 0x32600f80210cd9 0x3de025804d1f59 0x206207cc2bb0625 0x13e4414410185d2)))) (q (q (q (w 0x36dc000410981c6 0x45611b8000821b 0x20a7ccc90001 0xc47841619322) (w 0xdc4401417190ba 0xc4c15888ce82eb 0xe6211bc1d71c5e 0x211ec001028a)) (q (w 0xe64000424f8e8a 0x3741c1850684df 0x9f663d800081bb 0x84022845108a5) (w 0x24e47bb874707e6 0x23b44a287bb17ae 0x2552143cc4d10ba 0x3ddc4a288d710aa))) (q (q (w 0x24e402280210cde 0x2f5c3dd874709fe 0xba61b88e1e855b 0x17217acacd0001) (w 0x14dc42e88ed0d2e 0x2b402289a71eee 0x1404010893909fe 0x22fa17bc7bb0e8e)) (q (w 0x239c40142f98042 0x94389855a861f 0x25143a3858507e6 0x20da012c7bb1eee) (w 0x20d441e88331462 0xd5e39c8822864f 0xe661568bfb17ad 0x25d42458c391d99)))))) (q (q (q (q (q (w 0x251407489cf135a 0x3f243b588791eee 0xbbc3b1439f879a 0x1b3a177c1f11712) (w 0x229a0efc1df0d2a 0x3e3a1dcc2bb094e 0x1eec3a08b0b18b6 0xe261c488ea8777)) (q (w 0x3e21a0c3411d19 0x25d42c740f981d6 0xf5e3cc848d079a 0x1a2c45f855b1f61) (w 0x2c2c47e88ba87bf 0x223a012c025089e 0x22540758847073e 0x3c3c22743ed81d6))) (q (q (w 0xfce41e886511e2 0x1e621ffcbb711b5 0xe62201c10912a2 0x16dc411439987da) (w 0x168c04085cd0d16 0xf5c4ba858d083e 0x13243cc83cd0f3e 0x107e22a84a287db)) (q (w 0x20dc3eb841d114d 0x10f626c8a388863 0x1c145f883891739 0xe263bf89b71bca) (w 0x114644d83cf1125 0x92229cacd0711 0x1eec3a08d9f189e 0x129c3bf87931e5e)))) (q (q (q (w 0x94075844e804b 0x1dfc3c9854b1e5e 0x3332012c04f094e 0x1e847de400b8016) (w 0x11961b884dc88c7 0x122e68b83710439 0x241a24bcd170939 0x119444d44cb9ef2)) (q (w 0x133644a88471112 0xb54078813f17d5 0x1b3401144e1898a 0x42608488ba8047) (w 0x13ae2d486970ecd 0x150227cc2b10619 0xbba280cd4508e6 0x1402282c93901aa))) (q (q (w 0x83402745018aba 0xe52294c0d501d6 0x21d4372452d8e1a 0xb0617180a70582) (w 0x10e43758a851301 0x281a171c5ab001e 0x229bc3e30ac2 0x1dc50345058a0a)) (q (w 0x214282407785de 0x1eec3a085008a0b 0x30c6ff45018266 0x419481f113e2) (w 0x15163e68073031a 0x22a6c7b1009d 0xec431a455b85de 0x392400043b1891a))))) (q (q (q (q (w 0x16dc2dc86308b1f 0x35407587a28b67 0x39a470d84228beb 0xbbc3ad805700be) (w 0x7c41478251140e 0x12242b5859a851f 0x187e44f88ca8847 0x188621183310d32)) (q (w 0x2122366c6950da9 0xf74260835f1786 0x223428a8bdf0a22 0x2f0c14684e887bb) (w 0x218421188ba851b 0x379449c80810eae 0x204455466f8cde 0x22cc14f82a100f6))) (q (q (w 0x2cdc539840c8d9f 0x1ca4436831b0ed2 0x1a6a18dc5ab041a 0xf64788440d8246) (w 0x57601b815c8dcb 0xa2a375cf810001 0xa2e0a1854f0d6e 0x942285c50b1591)) (q (w 0x2ca202dca0700b6 0x270235bc5b70b72 0x1d0c72947138356 0x289c128471f83e2) (w 0x392400081f1140e 0x6cc0da886c8e63 0x1d1626f804e8e73 0x3c02032c0651271)))) (q (q (q (w 0x13847934749834e 0x1e2604b893889c3 0x13a3cbc34d0625 0x38c1dd47a3925a) (w 0x1a9c38b84248777 0x109645f808902d2 0x3e7c071844b18b5 0x1aaa225c01d1f16)) (q (w 0x5a445f46ab8546 0x286424280430826 0x208a3d5c46f04f2 0x1ef60b4868b094a) (w 0x276c14c8d771ed5 0x1c1438389471366 0x29a442647d186e2 0x7e231ec4370c7a))) (q (q (w 0x18642fd41f981ea 0x2c8c3e44619844e 0x200e43386150fe7 0x1d3405382b706a5) (w 0x14843cc43539272 0xb243b14811891a 0x1d1240ccce3064a 0x20623a2c0d501d6)) (q (w 0x22aa07ec0fd03de 0x22cc03d82a1053e 0x218635087ba9033 0x6ca459c2c91759) (w 0x6c2465c655140a 0x155c5b048cf9842 0x23ae7d987990a32 0x2832438c87116fd))))))) (q (q (w 0x146402a48fd86fa 0x1a0a480c55d14b6 0x222a341c5bb0b72 0x1c1a055c7330156) (w 0x78c216488b910e 0x244619083250592 0x13c493c40d0f41 0x15040ec86869277)) (w 0xecc21d1ee2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,2312449737668424247267662166745110),(2,1805962143481282566),(5,571996610354788217590283305126),(8,1761313),(10,98967590600851),(12,14161666199),(17,421967084667289578646179748031015021772834),(18,36225803781362843976263949142540419103),(19,59485062437019639940397353020015870024),(20,995415378846400626),(22,986406528108871734),(28,8634116677870652891271),(31,896308694488260742),(39,1753174),(40,842273747176349831),(42,65289926773522866186215450),(45,70730683757550851753107622),(46,1010265470147019749198259290134),(49,1277980),(50,8080070268882895757334),(53,13893034119),(54,62871669594187905067204744),(56,7158178969948368552070),(59,8671010170966411501743),(70,8043748798918967836787),(71,124259109331058),(72,71032730763038616022532234),(75,15089792469102850465819),(77,102816619585687),(78,70729023424457031457062934),(80,17614299410440977953203345825040949275),(85,14955417406556963600005025497440542742),(87,53199119357155449502834823),(90,409845160357314579),(93,8338914727845095194738),(97,12148154512),(98,954876934013599889),(100,63229100089351),(104,70730241076238675053478044),(105,127008760848519),(107,122404993754203550075928582),(108,15089589791725851959306),(110,68613440133636077340803186),(111,6174662688),(119,15975272211790069760031),(123,58830448975883),(124,93695994163116321102151711),(126,968374536943755378),(128,981870486714253360),(129,3800277003004343951382),(130,8670987648019868516524),(132,55497297285360226941985524556241297431),(134,129205167005742),(136,481935191129194513),(138,102815948431406),(140,4462590679998852837931399955751051),(142,6863013050369298194547),(148,981886983817388059),(155,143611321533501596293037899782),(157,282277532887434866873424109578),(165,8117553791813754781834),(167,102815948292142),(168,127001244287006),(169,8670987648018525937810),(171,8560329705974331482318),(172,247615815364689620277586534426),(173,12214255649),(174,64383085141138172070207623),(175,50583642456090),(176,127006881947694),(177,8634112118189757710366),(178,58827831894042),(180,409868250168680467),(182,7600900817820719300686),(184,4665493985154719288114523450630166),(185,96768432128039),(186,32439284269081),(189,121510599205058),(191,1288047087694594070),(193,62266542718689726740455502),(194,3357640720226378317850),(195,102816619528327),(196,517946396431867929),(197,50033617788953),(198,3758350353),(199,193519952322577),(201,119852136398878),(203,10201727009),(204,842273747042017394),(209,66801084584032741841150098),(210,80273610948643),(215,788225053955506321),(216,94018043199622),(217,873796743799586950),(218,124804368777350),(219,1657522581810946093),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(226,128105185665196),(228,128648229552158),(229,581898015048859899945064489075),(230,98967791960232),(233,255045873156951779398740230154),(236,940939008212593040605717995546),(238,61484056442545548688442607980019204146),(239,252553672137058329290067755014),(240,411078048925822023393198867443441444667426),(244,581890458266291085233161035922),(246,1040455772226789511),(251,819750800968704134),(252,6863013038273462165550),(253,65289927196911816815034483),(254,116561924391106),(259,127006882013353),(260,8338910223695779127410),(262,1058472920454709362),(264,1751943688910815250),(265,752164366870962246),(268,119854552932382),(269,4243016879569996300310),(270,7181402172),(280,10994520702001000833034),(281,2176968032515577339926),(282,10994736881380184383498),(283,7261870192064704909931283600498710),(286,1058466321505951790),(293,837765199746654346),(294,190229135450138),(295,708172733762614003680923615263),(296,1053944579131490442),(297,8523233525602546958470),(302,1062978719373975691),(303,102816619053134),(304,114861309292490270379434082),(305,8357263911403962489591339656953888),(306,1053939631262097546),(307,581890458303198084178522620038),(308,1058470170803470504),(310,7674642767466340810888),(311,129205166882862),(312,58827831918639),(314,1941645),(315,102816081518622),(317,6369444173129812637842476311650351),(318,1058472918575366190),(321,1035946124077375603),(323,65890700316498841330507798),(324,129207784415402),(325,66499000721092773460287627),(326,581898317464849825274986209434),(327,4746655840237035087323690811236497),(332,1414180314733232159),(340,7158133933400661246086),(341,450378656582443034),(342,7600454922966447415318),(343,56221802917644587175641203),(351,11289668611578937106450),(352,282268767068293895154347270167),(353,34456525915544701768908806),(354,927848185665241222),(356,100617462112370),(358,102816485367922),(359,115460868825202),(360,14563270688),(361,102816619585650),(362,100617327632498),(363,119309226369078),(364,282276625233717865230715060255),(365,819754100241612915),(366,837768498751094899),(369,4766938251050645703121184612245618),(372,1441278886632972320),(373,119311240388806),(375,127005875363990),(376,62871116326989076771250316),(377,1058466322848080019),(378,11677425696),(379,8043176780735476654102),(380,23576673127328011427905546),(381,1035930730847658123),(384,1392689),(385,73751411796522344006262937),(391,247616118038960961694332092441),(394,1040455772629491847),(395,129207784398987),(396,559614792110191595643278082162),(397,71032915284528046741577842),(398,5756041752418271371295),(401,8523391175782854901954),(403,69521278372140892583297054),(416,7969808679346547925142),(418,119311441690818),(420,8486430115492035682343),(425,19109822904841900322993826641530314778),(426,1040449725315375251),(427,1526775254897754184),(428,24696946705),(431,995415927595483293),(441,121510330515570),(442,936862535705043083),(443,126454307012669),(445,481935193277063238),(450,103916332548273),(452,34760528474056617219178528),(454,96766419599393),(456,55497419007054343473973257905663180870),(460,4665464295146437781702852850483231),(461,1002817873374779577945752330262),(462,8670956121173276180594),(463,2332732150294427396269865938714655),(464,18136064199188913963876374),(469,940868888227695156322321924168),(470,9003029041347177382002),(471,57491484122092335728539755907505143818),(472,1020173817310049494199494262816),(473,481942340907950112),(476,65893319875754501448589363),(477,156547502900490542402913964823707813863430),(478,119310703411353),(479,118211392749703),(480,127008023109782),(487,4243233072146943696927),(489,12027664488512367419398),(490,12027736546106405347334),(491,3925396716716939080327383437443261832722907167),(494,4766938251352950981029383269171254),(495,479134189820521082345635279412354424586246),(496,3691380761),(501,963883583378350214),(502,267919560966108545567843638117281885620372234077208607),(503,127008761307337),(505,569518311243576736611975151648),(509,986403230916870298),(511,1035941170838700064),(512,8080493645739030790198),(513,3925385788800751343889395161376254756064059415),(515,1058466323519627465),(516,986402131405193370),(517,53198934889711963091337350),(518,1058466322848432155),(519,455612715245090992391564951686),(520,118209782112370),(523,6936818044912748806259),(526,3959676945),(527,560804450366602382973184348178248628256774),(529,193519348719648),(530,144294845125146091801228233523530016309254),(531,67797402372312751034125638329254379530),(534,98968060395688),(536,119859250856026),(539,14698537099),(542,19441987904646748472609581715368853510),(543,981897982156300426),(544,8634062630277010899082),(545,1053962173263995018),(546,1053962173398212746),(548,12175256457150223441930),(549,470969905621178990970224987485254044565527),(551,2332729671694228797331117286088726),(552,579421831557859770564293869599),(553,4243228573493239406624),(554,226504563097632),(555,113261912195126),(556,113252852047903),(558,1067473522573025395),(559,111611974221965),(561,470998320466051795553780915749505871372314),(562,4206339588945447501856),(564,522480784801194034),(565,421969577030705656456758333513648002187274),(572,6369414462570566893675908771987500),(581,119853948559390),(583,12482723873),(587,119850727112734),(588,842273747646120104),(590,6174498848),(592,2028466291749516060052333485178886),(593,2332724718724998253256490438705158),(596,104584701379487241093767187),(598,4422075359652778162628426561961990),(599,12470404365078758055954),(600,11140472878),(602,118211795902578),(603,71946777681972486200700469567958466566),(604,120410819158130),(606,117112149532786),(607,120410953375858),(609,118211661160562),(610,120410684416114),(611,981902380739747986),(612,1612415116274950179),(613,113260166905886),(614,8633913996089970049056),(617,2028471242300489109506482273075206),(621,409871550515642400),(622,4206339588945514610720),(623,986406526230118514),(624,542273051356210695453641949217),(625,8043591158639566749851),(626,98967590625448),(627,1540279456911474758),(628,986399382491603098),(629,34458297014635613919461382),(630,128652524994609),(631,85214298890262),(632,73752444958323250526584925),(634,129206509478033),(635,104575441104955036557066263),(636,1396214294534086694),(638,193519952724000),(639,1540279456911474710),(640,409871000759697439),(641,1540278906820018198),(642,8523219964218478682138),(643,6936818041063652671602),(644,69823546729544850863652978),(645,64987548226604016281632883),(647,129204227285038),(649,1597473),(656,55497297295264956514134079960275738651),(660,8671010108833265868823),(661,981902930159935603),(662,238048294338592),(667,70730683825120790692946095),(668,212942008510136900825406062598),(670,1558296054712647754),(671,1558296054712647706),(673,1558295504352788506),(674,69822329095778159156477983),(675,4243161012352003268634),(677,1666451723256750181),(678,127008090218582),(681,986403780672307293),(685,127005875159086),(688,1053962173465280683),(689,199018785882147),(692,1837523629790265373),(694,3394610784961363705887),(699,193520221224992),(700,101716369694873),(702,7785373756),(703,1540278906819895321),(704,465561775529117575924051373723523234783266),(705,3394561215127013769238),(706,12618090910408166268998),(707,481935193209544730),(708,1040432681274490926),(709,579422134970316159343226077299),(710,12618090908207934595091),(711,113262181335098),(712,117269752556261899925921871),(716,193520221225040),(717,193520221159456),(718,3221487645),(719,8043744285425212391538),(722,194620672491619),(723,194621209362531),(724,194621209395299),(725,129208120270962),(726,175934545469472),(727,15436898419),(728,15705333875),(729,24696889392),(734,68312352552529565769334898),(735,8080516178031825715357),(736,71032472508618835846717597),(737,121510599196879),(739,193520153657361),(740,98967926169768),(743,1612345298024603689),(756,1621353597059530792),(760,954878033860771985),(762,1040445317067300887),(763,1053944578527281198),(764,60149737269758787654810196241998233606),(767,824257699667894444),(768,97318524526625),(769,486439341250707488),(775,1062978719843696715),(779,124259512524914),(780,1630361895557357613),(783,123323420558923465891250201),(784,7139655792371633129678117485674521),(785,15906717868),(786,15906472108),(787,1058466873409659027),(790,1058472919313989746),(795,950359589014364275),(796,32342455289248690408390690),(798,71032472544651480619262010),(801,63779392602162),(803,13356496664934795034666),(804,134705409581170),(805,98967590600871),(806,124808731189362),(807,69823399137573463825858662),(808,134155586650226),(809,134154512908402),(810,124258908258418),(814,1675403390463148084),(815,16443416690),(816,16443154546),(818,3758481440),(819,981886983012089886),(822,517972787932479526),(823,247614304908503967882344128534),(826,8043465042451669639200),(828,71032915266509249380204658),(830,1504313881341321286),(832,481935741690437664),(833,25502195772),(834,8523382166934332653713),(836,63229100089386),(837,1751918947952836614),(838,1035945575932575878),(839,1769933346462318598),(840,1787947744971800582),(841,14315123789751604543522),(842,1823976541990764550),(843,1841990940500246534),(844,15089887040847405711394),(845,1058466322848432282),(846,3449143),(847,114363102093451),(848,3514655),(849,3547451),(850,73753035258635561605455986),(853,6174474257),(854,1472695771055865862),(855,66499000721085074328666226),(856,8523364152535621886146),(858,8523328116583991533599),(859,24696889423),(860,3357667741823068790806),(861,8670987648569691291822),(862,8080633280969596706963),(863,7181500496),(864,129207784661199),(865,8670987644720930898090),(866,1058460275534569670),(867,1769969634775760968),(868,193519885656144),(869,47834259308566),(870,1346594981489491974),(871,30226060341671992343396383),(872,3186987),(875,3350827),(876,2213825487468602114080),(878,3481903),(879,3547439),(880,3186995),(881,30226576909051202770370594),(882,1040445326933696657),(883,468424944150511648),(884,114363101438023),(885,1040455772025577518),(886,52174227224088951577941800193437548550),(888,26297162157928486757777430),(889,3547447),(891,3350841),(892,986403780672577675),(893,581898015011997957338149478514),(894,129204361674891),(895,106694455764894935777804314),(896,11437373169657520209951),(897,2028456387322359838346022978994186),(901,176477790928928),(902,3547457),(903,73752592536779443454320793),(904,129206576603275),(905,3959767075),(906,13892198475),(907,3219787),(908,1824012830304206920),(909,1837523629186318408),(910,3318087),(911,4685716995400618433632805984452723),(912,80273610948709),(914,10994750418568285085706),(915,80273610948638),(916,1058472920454586482),(918,1058472919582457970),(919,69823620530031943375626354),(920,4746655841749262376587092720238650),(921,30790016974870),(922,3514703),(923,981897974370271261),(924,66196621597631243743182962),(925,12618090910408166268950),(926,1630431714076123171),(927,116010826260627),(928,3514715),(929,6863017558367844589683),(930,8080367521303252688919),(931,3514711),(932,166029410254883),(934,32989308665882),(935,12765561280206480253002),(936,127008023109785),(938,1035908187906162790),(941,810745251450986635),(942,208923651825756),(943,986406529787338887),(945,101716906598566),(948,873796744135131270),(949,420),(950,3481959),(955,4317051569790144544820),(956,1044962121572802695),(957,34458370806129254562406434),(958,127557845844085),(959,416),(961,1053922586415644778),(964,123615579906890551083130902),(965,3948067152569081397327),(968,7933054828629255012497),(969,3416435),(970,3449203),(971,93693927983656080322551830),(972,193520221151264),(974,15705358563),(975,1504258906229694538),(976,10551929453568162258970),(977,990912324880449622),(979,435578046205519662110949182453532078579718),(980,102816619602055),(981,318540521099832605864570118345891883646982),(982,486432744180809757),(984,127008090284239),(985,13651108582383788711955),(986,247724370401951767),(987,4381461043096104420541146531512456),(988,8670811987840976789619),(989,428),(990,1282428976983931286263464048971205446595592198),(991,1040449725315776706),(992,30239724142617),(995,127008022913159),(996,224307083714632),(999,1058472918575571058),(1000,11843327659862322012191),(1002,127008761045161),(1005,25841274978329),(1006,8782565638935489725668479102959648),(1008,12683968544),(1012,986402130867994699),(1013,58639839069350577887559794),(1016,63225878470698),(1017,15054200548190407393373),(1019,1058472917770510450),(1022,100615582802034),(1025,7464191684445751410144566109814816),(1028,7181451306),(1029,972895731106128019),(1032,58492806386959432269037645012521967643),(1033,5301862429),(1035,9002857884217955819673),(1036,247611886318976961277103169542),(1037,579425459663930110100767072390),(1038,264949393471234821048244518918),(1041,1747451636638908488),(1043,27506272499040244306853919),(1044,1012735900393213761052850970642),(1047,55497419007053436558229603100800909382),(1053,4021768550023289962530),(1056,2028461336663004930983957629059078),(1057,972895731106570441),(1058,977398780709625990),(1060,819735405792378934),(1062,837749804301860922),(1064,977399330868158599),(1065,202317321011280),(1067,927821796849270862),(1068,4026990623),(1069,14942272545964605792262),(1071,981864992377716826),(1072,287),(1073,17531121683048928624328710),(1075,123616613109214510414315552),(1077,126455515504777),(1078,1017933926738837618),(1079,222657816272968),(1080,6751778579393078878234),(1081,411077715827796721407849408258558233034758),(1082,1823983689890258962),(1083,13208927198905067429958),(1084,424),(1085,13208337187768711716937),(1086,827043686533867342118183862342),(1087,14351814606019314769930),(1088,2150183024433192946639856491315210),(1089,990912328840200339),(1090,222846737750257574251306500102),(1091,15385098017863092363295),(1093,11843323155710858453023),(1096,8634058125025498710151),(1099,1058472920723611762),(1102,129205704024239),(1103,1837523629521862681),(1106,963872585039945786),(1109,16616546745664767841152858179516841990),(1112,1364706691409035286),(1113,824258247879999602),(1115,30226429398166602210934808),(1117,1837523629521952844),(1119,23575750736072334194589702),(1120,71032915284523648158122098),(1122,409875398806208543),(1123,3689727161644320432162),(1125,4746643462651248569659384772214898),(1127,71032730817065317869699206),(1128,8560329705972183736494),(1132,127008023109826),(1135,842266599142613106),(1136,1040434330542088306),(1137,8486470661086043594866),(1138,1010265461218737063577163915293),(1139,3689767689093768347682),(1141,871580820129452357857944657952),(1143,6899893027717365506078),(1146,70729023455992126131060767),(1148,69823509831548701609443443),(1150,3221594144),(1151,1441237645819904030),(1152,968323949811458074),(1154,7158178972145177116786),(1155,85767275937822),(1156,986407080079966322),(1157,1017928977057505394),(1158,1504246261309063238),(1159,183623744045126),(1160,6789226074075735179378),(1161,1017933926604423282),(1162,13893189833),(1163,8670960626971927199878),(1164,3383655),(1165,3383583),(1166,1445673074652561430),(1167,842273746773524594),(1168,10551947470165694996502),(1169,100616656593031),(1170,113813212446865),(1171,5801351044659168319671739682652191),(1172,1098981675721973874),(1173,15089792455358753685510),(1174,990912328974418034),(1175,247613398103517339262421909510),(1176,8338910223695174844530),(1177,7932937721842857205875),(1178,8486484160886587252763),(1179,8338914727844826472562),(1180,17594266632214),(1181,5801351044659426632694390644277279),(1182,3246987262537337356310),(1183,124259244089458),(1184,190221619118106),(1185,986399382491603083),(1186,5906235424),(1188,9664339998),(1189,56524034345510701504708722),(1190,846779546632380530),(1191,1053925882802675799),(1193,8375664079363223412871),(1195,465525387689586840804952077868457921830934),(1196,118211393175687),(1197,990912328974811250),(1198,282280554095039643588122443799),(1199,1414163272303001611),(1200,13893214406),(1201,18136064266755552825303066),(1202,7181303856),(1203,247603725516224686323537100806),(1204,828762947018973298),(1205,3547423),(1206,129205167055014),(1207,986399381619105906),(1208,11142297321521979711530),(1210,1504253408134668358),(1211,13893156945),(1212,846779546565165170),(1213,175925618925600),(1214,61662374898242995440746632),(1215,409860003831472150),(1217,8634044614227690414194),(1218,4243161013453393764378),(1221,1040450275608043655),(1225,1017933926738862194),(1226,911156513674562002119505051682),(1228,175925820325936),(1230,1040455773166362759),(1232,124257364779122),(1233,1044962122311065775),(1235,3514721),(1236,6899902034917157068915),(1238,3481935),(1239,522467588580966432),(1241,3383643),(1243,3416379),(1245,707150362641645626),(1248,3959832618),(1250,14765744323),(1252,100617260572822),(1253,846779544618819698),(1254,71032952232058840738758770),(1255,3449175),(1256,986407080079450226),(1257,963870386218524806),(1258,96768768712843),(1259,1040432131183337622),(1261,3416445),(1263,103366643826827),(1264,194067829227552),(1265,1099002568590942322),(1267,14430003350),(1268,63779392733266),(1269,8633918497494601515146),(1272,127005875372207),(1274,3383631),(1276,3416411),(1278,842274297670320242),(1279,108203104070562660382826534),(1280,121508719665298),(1281,1035945575462789254),(1283,127005875364010),(1284,175933269442592),(1285,102814740209757),(1286,4026925088),(1287,7785513052),(1288,8560329705974532849870),(1289,128653330300989),(1290,15503745190),(1291,1657453312712507422),(1292,1053962173465280650),(1294,1053905541636317214),(1295,115461271756914),(1298,8486488680436113793171),(1301,102816149790859),(1302,8670987641972487217325),(1305,842274297670213779),(1306,986407080079573106),(1307,3481969),(1310,15906513068),(1311,14295900304),(1312,3383659),(1313,127007553347719),(1315,120410080493651),(1318,118211460325511),(1319,8486484158686758821927),(1321,102816753819802),(1325,6107627552),(1329,8670956105778502721650),(1330,102816686727334),(1331,1017933924859535474),(1332,1058466323385409671),(1333,13208332681418425950255),(1337,129207784136843),(1338,129207314800838),(1339,134150553231474),(1340,124257096343666),(1341,11745411115),(1343,986406529451647123),(1345,990912328974688403),(1347,3481963),(1348,102816619503751),(1349,12685009069),(1350,11745444009),(1351,6973707030560253460595),(1352,13355924644558925160495),(1353,3416427),(1355,13355960682153647882282),(1357,1414224295198384181),(1358,1058466323049865370),(1359,7416487435123968778406),(1360,208914390679612),(1361,8670987648570161209459),(1363,3449191),(1365,486432744248049696),(1367,107212852961311),(1369,8523233532751855820915),(1371,1695939),(1372,6863017558368448749683),(1373,8486470650642897944723),(1374,824242854582894622),(1375,1017933924591100018),(1377,842273747041992818),(1382,3959808032),(1386,124255217016946),(1388,846779546564911218),(1389,1058466322915647686),(1390,819734300642893855),(1392,517972787932512298),(1393,120410617782426),(1394,96767426256942),(1395,58639839069354975934070898),(1397,100617461899411),(1399,26391433527334),(1400,127007486197895),(1402,6107578442),(1403,1842027227269890082),(1406,175925618802717),(1407,7505387856700126030729720984199195),(1409,199018786078794),(1410,107214867447922),(1413,50032946708506),(1417,127005875183751),(1418,13356379571894910541922),(1419,468418345671458848),(1420,134155989614649),(1423,129207314809039),(1424,115461137514610),(1425,202317388111945),(1426,409875948562153504),(1430,8486475169637500305608),(1431,58639802148829836312887410),(1432,1035925232752582790),(1433,1044962121035858055),(1434,103371201177185291808202822),(1435,1058473471284396146),(1438,7505070978810781986970028349177906),(1439,119856431841361),(1440,4026916896),(1441,7785504828),(1445,129204428857483),(1447,517946946456313882),(1449,7785504860),(1450,118761685926023),(1451,986406526162886770),(1452,8080637785666051260531),(1453,113812741693515),(1455,6174736463),(1458,262473513392659557448776220682),(1459,262473514573395310948597170186),(1461,70729097265501268822294642),(1463,202317387915311),(1464,1017931725836279922),(1465,64684246671374755394920582),(1467,127008761110697),(1469,11812593707),(1471,4026990624),(1473,129207784677578),(1474,129208119345182),(1475,129207784538314),(1478,31737512876698645807292456),(1480,1630361895557636173),(1481,1711412392648646685),(1482,113261911916591),(1486,175925820325920),(1489,208914994782300),(1491,8670956105778502656114),(1492,127008761372873),(1493,1711543786435682336),(1495,1103484175300837491),(1499,5906227232),(1500,7896138809287613046923),(1501,7870322672225898957079418149060642),(1503,127557845295161),(1504,1058466873409495179),(1505,1058466873409249419),(1506,202317321011279),(1509,31738066224962816010682402),(1510,1441184319908610073),(1512,11812552750),(1513,923349534779777160),(1515,48384350666774),(1516,71032915262005098922950770),(1517,7416419864085382987921),(1518,12618469225971206258775),(1519,1040450275608019079),(1524,3758489632),(1526,13893156939),(1527,58639839069350577686233202),(1528,3959816224),(1530,70730241089747271422132338),(1532,134155989352537),(1533,1035941169831927838),(1535,534854176828936409132123234440),(1537,1950152650922614810),(1538,117659959230487),(1540,873794544776331398),(1541,1049465722005741770),(1542,8560329705972183711912),(1543,70730646877534465519370282),(1546,71032730754029767500349595),(1547,102816485294234),(1550,571994192503022884788084400151),(1551,175925820260384),(1552,1058470171944280203),(1553,837768498281513018),(1554,247605539200129040543652315146),(1555,70730646787462470421659686),(1556,1657403834957692958),(1558,270241818984366112),(1560,7969754636150751019153),(1562,927843783725760544),(1563,183632065585222),(1565,115459191160925),(1566,130306826453197),(1567,8523413684433464967302),(1570,15906611372),(1572,1842027226665984034),(1573,52174511276858908223245567086349860904),(1578,3959881760),(1580,1035927981598785670),(1582,109413152407687),(1583,124807925784691),(1584,120960977551507),(1585,1040455770481967273),(1586,1040455773166624934),(1587,71032730812578762820239498),(1588,102266795655222),(1590,401451),(1592,102815948218414),(1593,8670960626971792859293),(1600,128105386918038),(1601,11031603344631304355874),(1602,986403780672282771),(1603,11812519982),(1604,11437499272096421175334),(1606,121509928059024),(1608,1058470169796755610),(1610,202324166148144),(1611,111829918476946136319320103),(1612,571996610354788220889556443309),(1613,24696938513),(1615,129207314800711),(1617,14026473504),(1619,916146359274931756155043266610),(1620,129207784546474),(1624,12617969311018801094687),(1625,11677589535),(1626,1179681),(1628,13826023471),(1632,103367400792108542871592982),(1633,98967590600734),(1634,824256600088977543),(1638,8523413693231168536710),(1641,986391134678147211),(1645,100617126535303),(1649,968374537145409671),(1650,14631010397),(1651,8634112154473641828406),(1652,96768768680071),(1653,127005338452103),(1657,15704367134),(1658,7969961829223346929810),(1659,127005405601927),(1660,788223404620783751),(1662,113261912137782),(1665,129758144512139),(1666,120410617364573),(1669,202317321011248),(1672,990912328639144093),(1673,481918149437284378),(1674,13355929156955920621615),(1675,14630494238),(1679,61662374952286191237669000),(1680,13208386729564038815782),(1682,108202698242195238399959087),(1683,103916131229846),(1685,481935742965612576),(1686,70730646931632093517660294),(1687,8707921672960638042284),(1688,71032915171921012888821894),(1689,1053967119656853683),(1690,129207314800841),(1691,129207784276138),(1693,1058472370632253579),(1694,8634098664021563957402),(1697,963856092365455392),(1698,6174670880),(1700,124806650757288),(1703,8080583733673087180858),(1706,108211921663782136115421222),(1707,7859263338288086687922),(1711,990912328102273181),(1712,208914390679581),(1713,1058466323049701515),(1716,6899906541816393212043),(1717,12987489696179013943328),(1720,1558361475721682970),(1721,8043600154838469697559),(1724,846779546565165203),(1726,129207784317098),(1727,100617059377297),(1728,968375087236792467),(1729,1040432681274720431),(1730,8080367507011749019670),(1731,114363102224523),(1734,11437499272096421175318),(1735,66497783078335928956305556),(1738,846779546028318867),(1741,8486430115490425069607),(1742,828762948898177171),(1744,11677196305),(1745,8523382168583667310797),(1746,69518842685763405895426071),(1750,199025228603434),(1760,175925887361056),(1762,11437373171306787553299),(1764,102816485187731),(1765,7932973744041330139274),(1769,1630361895557357615),(1770,7674629255567074533516),(1774,118761685672083),(1775,202317387923503),(1778,413),(1779,8634112156672665083962),(1781,96218878451851),(1783,7158178974346951868550),(1787,129207784399023),(1789,747805852612901954708832616486),(1791,6863017558368784269427),(1796,432),(1797,129206173704365),(1798,1414189110826254383),(1799,556754126814229462107722296951594960650274),(1801,111829881547431942942285874),(1803,66497856761726133561598091),(1804,127005875372078),(1806,119860592590929),(1807,1441278886632980512),(1809,65289705903524282327285908),(1813,129204361732241),(1814,113260167282749),(1815,108202661326189092844003375),(1820,968375087236817043),(1821,13825605713),(1822,1022419930287661190),(1824,990895282450432033),(1825,8633567165039774171176),(1826,981863889845739551),(1827,1585317101915709472),(1828,113262180384815),(1833,7158165463545855164550),(1834,7181295664),(1836,486439342592876576),(1841,927843781712404511),(1842,1630361895557619791),(1844,117657945956491),(1845,8043744286519219970071),(1846,193520154116128),(1847,15089887043596923052066),(1851,12027736552154121953286),(1856,1058442131310518411),(1867,9664077854),(1869,851283145185796126),(1870,128656685768782),(1873,7859141725703172726934),(1874,101716369547294),(1876,111829881506892948957519927),(1877,128657491050589),(1878,4026794001),(1879,435803256654173686345596190750),(1882,108203104088588605979025455),(1884,12483526717),(1889,1245217),(1891,113260167405646),(1892,14020579451587936239676),(1898,369),(1899,1022435325195247754),(1902,1657453319558070320),(1908,1657453319558070302),(1911,66196326490279354777616518),(1913,13288734801),(1914,1053959970750283865),(1918,1058452574858985606),(1919,986407080079843475),(1920,166029410254886),(1921,7158187966700585042054),(1922,481917599077490714),(1923,129206509232267),(1927,1035927976699158551),(1929,58639839069354975732777094),(1930,842258351797813276),(1931,55616380669045303061651592),(1932,175925014822941),(1934,56825306493165181198278796),(1936,1277985),(1937,13825064993),(1938,15435874337),(1939,80273610948641),(1940,102814740168737),(1943,203417369329699),(1945,129207784300683),(1947,569517102945257196904988704902),(1948,12415631391),(1950,120410617757789),(1951,104580717400684026562592794),(1953,228704593240096),(1957,52174349017582079009859655311515041832),(1959,14497276099),(1961,990912328303599755),(1962,202317388120111),(1970,13356496605560697380894),(1972,126039150752886889338339354),(1975,14630469665),(1976,15704342561),(1979,6174736416),(1980,13825089566),(1981,175925887434799),(1982,58639802162356030840946826),(1983,8671005645374336917638),(1984,1040455772025577647),(1987,8523368657782637453447),(1988,8633859946850014077069),(1989,517964540790104090),(1991,12765664862997775466522),(1995,12765664863547799822362),(1996,14497112150),(1999,104576326557677776622018591),(2005,12148154542),(2008,193520220766225),(2009,193519952715808),(2011,486447589735653418),(2012,6107562016),(2013,6979977264),(2015,7248511035),(2016,14026506272),(2018,1585314902959194137),(2019,5368971293),(2020,463919145969901590),(2024,343),(2029,517946396431958042),(2031,1058470171138973835),(2034,8080646800015419990151),(2037,1359921),(2040,684626314170916880),(2042,202317320814639),(2046,119860592615502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ff20aec15d1e4d 0x1ada2a0cd451c8a 0x1b3c44949479daa 0x387a4aac85d12a3) (w 0x228c7fe83710fa2 0xe5a3e8ce1d091a 0xdc445343978542 0x37943828e1f1f72)) (q (w 0xa623e8c7d112e7 0x123435188a30576 0x260667e8e1d1c12 0x35c24c3cfb9114d) (w 0xb5c3ab85111366 0x2d3c027859b01aa 0x4cc462855d0d72 0x251c1b889551313))) (q (q (w 0xdc44c44955930e 0x26044c3895511aa 0x123445147d18fa2 0xdc44458e1e92ab) (w 0x21f24c0ce1d12aa 0x1b1c1fa83fd10a6 0x26044b946c78e2e 0x3ff424e47178fa2)) (q (w 0x140670e89550a02 0x3ee21cbc32d072d 0x254446a45018a02 0x1404453885d11da) (w 0x38e238bc7170a03 0x35437f48538672 0x4bc09581d28dff 0x238e07d88e292a3)))) (q (q (q (w 0x4a60918d8f0251 0x1ae24b9c9551f71 0x1ae624687990dfe 0x26064b981331201) (w 0xf440b4807b0d15 0xdec6a2841b0b22 0x228c4aa88af128a 0xf46454884b115a)) (q (w 0x1c0c34b88bb0b09 0x12400e80e30896 0x3e7c4bf8b0b0ab2 0x17cc4b981330ada) (w 0x3cbc3dd87410e8e 0x112e253876b0f2a 0x22ec1ff83c90b09 0x7407186970e36))) (q (q (w 0x25fc58585590092 0xf44099856d1f3e 0x1e542a58f2f0896 0x1eec3b587470e82) (w 0x1c5c4c0804f094e 0xfd441487888793 0x4ac3108525084e 0xa8414f874b025e)) (q (w 0x2e7421186c710e2 0x23b442e837117e2 0x1cd44a28d4509ae 0x17cc1eb85f30f76) (w 0x37943c287570e0a 0x21743dd87470e6a 0x2e742f18bbe87a3 0xffe1b886bf1686))))) (q (q (q (q (w 0xfb6027851d07d9 0x14641e883ff11e5 0x23546f289450e0a 0xf2445388f11c3a) (w 0x1d642cd43c98e2e 0x12341b8855d110e 0x3bf4123830087a3 0x221c38380fd183e)) (q (w 0x238c1e888b506e2 0xdc44458c1e87a3 0xf461e880010536 0x25cc1e888c5009d) (w 0x17fa1e8c3c90e2e 0x1ae2225c75b1bd6 0x25cc09983710aba 0xa64170895c8ab3))) (q (q (w 0x25ac3518b9d1242 0x1ebc150829f0e1a 0xdc474e8aa10c06 0x156446e88d71ffa) (w 0xf241e88973060a 0x336c5a5885e8533 0x1d843868c1f0526 0xc0458b43d18f32)) (q (w 0x19dc76b85e3048e 0x71c33083391222 0x38ac6bf81cc8ab3 0x1d43eb85590adb) (w 0x27d404b84268ab3 0x156428c8fb30eae 0x17cc476885d025e 0x109e2ac88d4812f)))) (q (q (q (w 0x14647d986ff1279 0x38744788097084e 0xf442b3856b06e2 0x217a04bc8d511c6) (w 0x238c04b8f3301fa 0x3f60be8870812f 0x25c027817106e2 0x23540428001114e)) (q (w 0x25c23288f2812f 0xa64453885d11da 0x261a04bc7170792 0x25c280429992aa) (w 0xf264a38818812f 0x1dc50380fb119d 0x3924000893305de 0x154c1d94077812e))) (q (q (w 0x9442f1850b00ae 0x268c7c08a0700b6 0x16c4724800103e2 0x25c4518077115e) (w 0x1c7c0ce811880ef 0xcfc08e89f11d72 0x155c45280011c3e 0x251473187050246)) (q (w 0x379428285451a8a 0x255445188a100ee 0x228418d873080ef 0x464c8c2281f7) (w 0x16ac5bb8e6314f2 0x34f433083028233 0x112c1b58eb9199a 0x2aac0038e6900ae)))))) (q (q (q (q (q (w 0x16c7f582510f9a 0x7c403a82ef140e 0x46445786151146 0x1dc2c7895501f6) (w 0x2e0c2a84057812e 0x1c14174805680ef 0x196c46340579bca 0xc464040fb8ace)) (q (w 0x3bf40fa8b370c5a 0x2afc53c82690876 0x119208cc5ab16ee 0x47646e88d710aa) (w 0x23dc1b880fd0cdd 0x3f63b58aa70992 0x1a5a174c8bb073d 0x24e404084d30f66))) (q (q (w 0x379c5c8889f01b2 0x10c6108523115e 0x24cc0fd884d0fde 0x212c45485af144a) (w 0x25544a285191a8a 0x2a4c1f6876b0f2a 0x1d5c39a8747154e 0x1dac3bf800109ae)) (q (w 0x35144a28de50f76 0x14d445689551cc6 0xbbe19e8ab881b3 0x148c5f88c490f91) (w 0xffc4348801179a 0x2edc35b851903f6 0x37943c28705091a 0x308477e41fb81be)))) (q (q (q (w 0x28942d7893303f6 0x32cc04b805701b2 0x108c34182e883f7 0x20403d869706e2) (w 0x1e943ab83cd0b1a 0xc0e3dd87471bca 0x1dac55384c901fa 0x25c06c81fb009e)) (q (w 0x4ac45f40d980ae 0x3241b8841d10e2 0x215c0218c2111ba 0x236c2d782791266) (w 0x7ee51288551146 0x1e9c0dc80d71271 0x1e4199836d06de 0x19945a087f500fe))) (q (q (w 0x25c0fd80010506 0x3794382885511ae 0x32470740d79146 0x4ac0be88bf00ba) (w 0x1274438829f025e 0x9e41b88bf1083a 0x37943ab885511ae 0x1eec3a388a311b6)) (q (w 0x35c0278e090d46 0x228c17a805701b2 0xb447cc40d781b2 0x22d4450884f0606) (w 0x35e02b80d71192 0x155c3ce89d11195 0x2edc3cc88eb0a32 0x35c02b88e3097e))))) (q (q (q (q (w 0x3666f28757012e 0x25d407188291175 0xc2018bb683f7 0x22a44568955079a) (w 0x1eec39a8de50eae 0xa0e3b58aa70992 0x3f41e681fb0005 0x12345db87990d6e)) (q (w 0x36402784c90506 0x1d5c3c28735154e 0x14d46f287bb0ed6 0xe04b80d700ae) (w 0x155c1b88d2b1199 0x22844e281b10c22 0x340098017074a 0xe04b80030752))) (q (q (w 0xa7c0008b7b0fb9 0xdc45f88acd0526 0xc46b88a31c12 0x1a22001c30501ae) (w 0x24e202bcbf118da 0x122447240ab8156 0x1ec4ab86970946 0x20428e858d0d96)) (q (w 0xe641e680eb0f42 0x212c45688a31112 0x1a846f287571152 0xe2206bc7bb0e8e) (w 0x14bc07f40d991f6 0x3400b89e71e9e 0xdc4341866e81fb 0x7ee6f287a501d6)))) (q (q (q (w 0x22ec2c680e91255 0xe641e684230cde 0x13240fd8899112a 0x1eec3a38de50eae) (w 0x2832168c76b154e 0x98e6f2878504c6 0x6c217ac0810791 0xa441238605190a)) (q (w 0x14445aa850d18be 0x3a0431243038b62 0x17ac3bc81b504ba 0x494601431b83fa) (w 0x1e64406860d0ec2 0x223c2ab81a308ce 0xbc53d83a0824b 0x48c1ee840101aa))) (q (q (w 0x1eb4309825c8347 0x15440d1880d0296 0x12cc18d842f024a 0xdc407e83030982) (w 0xb5c67e80750f96 0x4962d88889111e 0x1041af849b00d9 0x2e4079854f15c6)) (q (w 0x308477e84c10a22 0x153c26088488083 0x23d41af84010516 0x2ea43ea899d0082) (w 0x1f2c0428001024a 0x223c16b8cfd00ea 0x1b600180fd012e 0xc0c67b84c10369))))))) (q (q (q (q (q (q (w 0x203c2ab82931786 0x14643cc82630002 0x30d44aa8e631026 0x37943ab85c51096) (w 0x2c6411940f38b62 0x144428680d50baa 0x15dc2178f3c824b 0x127c0928519068a)) (q (w 0xaec32086450cae 0x1dac3ca8de50eae 0x228a092c5b10b42 0x3ce07e812501e6) (w 0x22bc35f83fd0bd1 0x1b1c5d487730082 0x42b387d5133a 0x108c28c83970f32))) (q (q (w 0x30d44aa8e630f9a 0x3f42e285351152 0x37943c287570e0a 0xc07987bb0e6a) (w 0x1060368075012e 0x3ce2f9894708a5 0x6a40d6880910d1 0x3cc0d1c2f5024b)) (q (w 0xffa020c06d0082 0x1fd4195852f118e 0x12745f88b9d0ace 0x228c42a818908a6) (w 0x3794382804111ae 0x108c084404180da 0x211c22b8cfd0cde 0x1d5c44788951112)))) (q (q (q (w 0x1b63dd87351bca 0x98c0558e6f1175 0x212c4aa88130846 0x3ac6f287571152) (w 0x3e40d381fa8157 0xab43b5869d0156 0x7c45f40f381d6 0x2b3409583711d5a)) (q (w 0x3cc451885501f2 0x1a7403687a1008a 0x13c3dd876b0d42 0x25c29a85c50082) (w 0x48c14640418006 0x149415b83f10e9a 0x1d2c310889b066a 0x20342ab829f0dea))) (q (q (w 0x159c363820507fe 0x204c24e8bf10846 0x115c6348cfd06e2 0x2254444884705ae) (w 0x1d5c3828535111e 0x1eec39a8de50f0a 0x2c8c45b410989e6 0x181c49c861301b6)) (q (w 0x2cb414685490246 0x14642798de50f0a 0x135c18788b68313 0x1afc0c488ae83f7) (w 0x135c0fd83f10bca 0xe5c3cc880f0aae 0x30d44aa88130846 0x1c14454884b115a))))) (q (q (q (q (w 0x4242798de50eae 0xffc22941898b5e 0x2edc28c8de50e0a 0x62424689470517) (w 0x219c3f941898212 0x2fc41cb8802851b 0x215422982b7893a 0x62446d88d71146)) (q (w 0x37943c287050212 0x62675688be8213 0x366c022812b06e2 0x3e43d08855003e) (w 0x13c06b806d05a2 0x1dac350869d0212 0xc04b80410f76 0x160c2ab86ae8083))) (q (q (w 0x2b8c09189bb0172 0x1754352865f0a12 0x28d44e8890901aa 0x35e05d84bf0a6a) (w 0x2b8c06d81231279 0x146429783450fde 0x12fc582895501ae 0x16ac0d140d7805a)) (q (w 0x2ec2d580d7023a 0x1040018097005a 0x1b6036804e8177 0x1adc40c81a90e25) (w 0x37943c280810156 0x1274737805c8157 0x228c42a823317e2 0x1d5c3a380ab11ae)))) (q (q (q (w 0x3ac0328de50f76 0x171405d804f00da 0x2ae00180970a6a 0x77a036c02d00d9) (w 0x387205dc203034e 0x35ca06bc4fd1cda 0x36e28c852f14b6 0x144428a84b30d61)) (q (w 0x4ac05d83128213 0x251205dc2bb1b1a 0x193a08ec6b512ee 0x2adc2e287b10a4e) (w 0x643b486548347 0x80e176877683bf 0x13c119c52b0345 0x3a8c175811e85a3))) (q (q (w 0x178461f802f0056 0x65c05b8e228057 0x101c3728a9d15b6 0x6041af813f07b2) (w 0x154a017c2f3086a 0x104c3228aa1093e 0x1a24581834d0696 0x2de091889919ce)) (q (w 0x4fe2428c5d18b1 0x2a417685e712cd 0xd44322864103ba 0x1a8c3b58795154e) (w 0xeaa0cbc0d51c12 0x15ac1ab41dd8922 0x13542358aa1095e 0x329c32286190696)))))) (q (q (q (q (q (w 0x1e9415d85a30d12 0x2a4c3b587950d3a 0x2174095812f0efe 0x1854591813311da) (w 0x23c2095cde50f0a 0x36c0cb42eb9202 0x96411786410b76 0x2d3c15d8fdb0b46)) (q (w 0x24e4073876b0f2a 0x1e647d8808881b7 0x1a4434b86a90f92 0x65e48088d48113) (w 0x174a0d6c1ad09d5 0x1bec501422f993e 0x2adc69a8a7503fa 0xbd6420853885e7))) (q (q (w 0x3c1468982c11271 0x3ec41fb85688583 0x1a5c4428c271a42 0x94415e81cf117e) (w 0x22a429a8437013a 0x2a9c6f287571096 0x379c07b82790ed6 0x11bc45688af0192)) (q (w 0x229c14187a281ef 0x2edc3cc88110aae 0x1d5c42588a91146 0x48c3dd87351bca) (w 0x38435683d284a3 0x2072073c0eb01ce 0xc4c03f82bd056a 0xb0a141c76b0d3a)))) (q (q (q (w 0x12840af42c385c2 0x25042ae8b230832 0x1d046f287850c2a 0xb0c18842e18f76) (w 0x1140eb807f0626 0xb0e4b586f302fe 0x21e043868f0d4d 0x1140528303803a)) (q (w 0xc3e38a8fb8814b 0x2bd218dc7e90bf9 0x171c3e64333894e 0x323448b434b914e) (w 0xa7614e8110869b 0x1e641e686b70721 0xd4628e851b091a 0x202a1abcf790325))) (q (q (w 0xd4402743918982 0x8dc365439991d6 0x1f46e281ad01da 0x17cc0eb83cd1c5e) (w 0x1dac5538e090de6 0xe941d48610873f 0x5c00680130362 0xd36578834c8767)) (q (w 0x52a1e4c5a50c89 0x183a0a5c435086e 0x78c00043d18c26 0x7de13c81f683c7) (w 0x2123c2470001 0x914000423b8476 0x7be0f78000848b 0x20f9c1f30001))))) (q (q (q (q (w 0x9e412541e583ca 0xa4614880008497 0x2121c2430001 0x79c00041f183e2) (w 0xa9e153800083cf 0x2152c2a50001 0x8e40004285850a 0xf4e51580008473)) (q (w 0x21eeca2d0001 0x1bf400043ed9516 0x100e54680008803 0x3052203c2791819) (w 0x254c000442784f2 0x122662c800088cf 0x224dcc090001 0x9e461f44af9352))) (q (q (w 0x134e67c80008967 0x226accc50001 0x23bc00044eb92da 0x1406671800089fb) (w 0x2282ca070001 0x3654000450999d2 0x148e13c8dd48a17 0x2292c2791a5d)) (q (w 0x35fc00045278fee 0x14e613c8aba8a57 0x22a2c2790d75 0x9e459845499e0e) (w 0x156613c886a8aa7 0x22b4c7eb0001 0x1f5400045078a0e 0x163e13c89ea8b0b)))) (q (q (q (w 0x22d2c99d0001 0x3e1c00045c799ee 0x184613c8f888c1f 0x2316c7790001) (w 0x734000464f9efa 0x19564eb8000839b 0x3eaa337cfdf0001 0x9e4132468f84f2)) (q (w 0xaa613c82a884cb 0x2353cceb0001 0x2ee400046a999a6 0x17fe2ff80008d5b) (w 0x2357cd830001 0x9e45b546b19a62 0x9b613c826c8d6b 0x235ccc630001))) (q (q (w 0x37dc00042fb85f6 0x24613c80908d77 0x2363c27911a1 0x1c400046f5913a) (w 0x1bee60e800080e3 0x20e2c1c50001 0x1d6c0004315862a 0x1bfe4ea80008dfb)) (q (w 0x2381cbef0001 0x9e433c427784ee 0x37606e80008cf3 0x20d7c1af0001) (w 0x9e46d047139efe 0xabe15780008e2f 0x2398c7630001 0x974000409d813a)))))))) (q (q (q (q (q (q (q (w 0x1806300800084bb 0x23a5c8770001 0x9e446040f781ee 0x15b62b680008eb3) (w 0x2177c2ef0001 0x16c000475b8f56 0x1c7e38f800080b7 0x209fc13f0001)) (q (w 0x112c00045378a6e 0x614780008897 0x13a015c2790055 0x352400542798022) (w 0x168475485aa8017 0x1d8e7cb804e851f 0x153628c851f0a99 0x1da665a84f505e5))) (q (q (w 0xa423b9c5a1045d 0x841ef4779839e 0x147409684a70d96 0x11434d8287114e) (w 0x20b43d080eb0246 0x37943ab884b1152 0x13c2378e0912d6 0xd046188cc287bf)) (q (w 0x25c402388808f13 0x19023d1c84b115a 0x1b322dac5bb0b6a 0x6a412c8235014e) (w 0xc341888047003a 0x16ee0eb89711912 0xaa609080c70551 0x16ee14d85bb1ef5)))) (q (q (q (w 0x2d041cb832b0f45 0x1c1445486650536 0x1b3670486df1bca 0x261c3c884cf118d) (w 0xde43e6863d09ea 0x21645f4818d101e 0x2284454884b15fa 0x10920c6cde50e0a)) (q (w 0x261c45384950922 0x24e409180450d36 0x212c2f9830b03b6 0x109623788ad1142) (w 0x174432185e30ef9 0x145428883c3093e 0x3824379831301aa 0x22da28ac76b154e))) (q (q (w 0x13d43c88a5b099e 0xd2c45384930922 0x24e4091869b130e 0x14bc21285150612) (w 0x634194832f0fde 0x20b402083df09e6 0x1eec4d388a11152 0x16d41c4418d915a)) (q (w 0xf7e3b587950713 0x634212c2bb0be6 0x63456686cc831b 0x8841e8418d8be6) (w 0x345c4e08af51f7e 0x3dbc25385470266 0x39021e8c2bb04f2 0x184c13a8fbf0aae))))) (q (q (q (q (w 0x88409186090512 0xaec1b889c1169e 0x6360c685af091e 0xf2213ac2210911) (w 0x1a4c34587670956 0xaec1ef43c98d32 0x3b44af868a87bf 0x133e5dd83131b8a)) (q (w 0x203c0918d4f02b1 0x18f41ce8a691d72 0x24ec21a88a91096 0x1a840c68305160a) (w 0x104c3a741598f76 0x2eac24083ab1076 0x157424384930922 0x5644538fb914b6))) (q (q (w 0x1d04454884b031a 0x1c141cb87a50f76 0x23ac02741599bca 0x228c12882990f42) (w 0x1eec35089a702b2 0x6341828b05105a 0x946206896282b3 0xc1c128822f1079)) (q (w 0x1a0c102832b1e96 0x16841b88bf1173a 0x1e9438285f30d82 0x2a9c70486a31bca) (w 0x842e8422f8ed6 0x1dec45f862904a3 0x258c02289351d5a 0x1a0c5f8876b154e)))) (q (q (q (w 0x2e7419587a506e2 0xae424b8de50e0a 0xcac7a581ab060e 0x2fc45ce8683040a) (w 0x17cc237822f06e2 0x5640c68305160a 0x1a8c6f287a50e0a 0x94446d422f9c12)) (q (w 0x1dec36788bf0c52 0x2fc43b58aa7083a 0x4bc19587a50d06 0x37943828b9d12c6) (w 0xae418381ab06e2 0x3824351832b1e96 0x1c145ce8bf1040a 0xdc46f287a50d06))) (q (q (w 0x23ac02e804e84a3 0x9444198c49093a 0xcac7a581ab0612 0x2fc45ce8683040a) (w 0x1d5c38285f306e2 0x38243518de50f4a 0xd5a0d5c7bb0e8e 0x8bc0d58205812e)) (q (w 0x5640c68305160a 0x6ac56681588357 0x6ae008876882b3 0x194c79380370f6d) (w 0x143c3c4801914ee 0xdc40c8857d0cae 0x3b0c7b784f5077a 0x2c14790848f196a)))))) (q (q (q (q (q (w 0x6ac0088d3b0302 0x6ae182818d02b2 0x14747df861b105d 0x3de436485810b26) (w 0x1a0c13c83cd0322 0x1d5c2f9853506e2 0x1d1c39a8de50f4a 0x3c8c2648f250f76)) (q (w 0x8be13c876b154e 0x14743068a9b0eed 0x1b2420984150c26 0x15f43cf8fbf16be) (w 0x9e40c88d171ef2 0x38243518de50eae 0x3dbc1b887bb0e6a 0x3c942478f23045e))) (q (q (w 0x6ae0d58159031a 0x762117c7730a89 0x88411483030f2e 0x64468b88251e02) (w 0x75c6e28cb50116 0x8bc1b88f6f04f2 0x123c0eb839f1e46 0x56413c818d1e4a)) (q (w 0x1bcc36f8de50f4a 0x2a9c3dd87411c12 0xe220acc1ab0ed6 0x14745b3418d8576) (w 0x4e400286b28357 0x1d344af80e501da 0x1670486a30e66 0x12e429883730e1d)))) (q (q (q (w 0x69c01141398cbe 0x32241b7836d0402 0x38243798b7f17d2 0xaec3b587950b6a) (w 0xbe01786268047 0x1bcc351827b1331 0xc4a0ecc3710e1a 0xf220eac0ed03aa)) (q (w 0x76470442018446 0x8be633872c8447 0x52a107c20f0c95 0x10431e84350646) (w 0x5641d985c50046 0x56411987d08047 0x19041dc89e88297 0x37a119c76b0f2a))) (q (q (w 0x2c435e818309e2 0x42477e86631b96 0x2ea41a285a503fa 0x2c636083b30022) (w 0x171441680f31145 0x17cc0c680df82b2 0x22ea079c76b0f2a 0x255413184231892)) (q (w 0x212c4548c351146 0x17cc1ef8de50eae 0x139416f86c10b8a 0x13c0ac8d370b0a) (w 0x60c3f8848e8307 0x161427280b10442 0x34dc31285251a06 0x94a058c30502b2))))) (q (q (q (q (w 0x318453984270b4a 0x32a455180771706 0x2c60ac80b1085e 0x20b43f7832f0045) (w 0x48c52340238022 0x1e5415d8fdb0c8a 0x372c01181838ed6 0x16841d982210c0a)) (q (w 0x636020882c8047 0x127c33b85d50a19 0x190432283290cae 0x1bcc2d082bb1b1a) (w 0x9463b587951c12 0x228c4aa830104c5 0x171401182511096 0x3543df80110162))) (q (q (w 0x9741d983450212 0x98a011c62502b2 0x212c45189550536 0x42406a802304a2) (w 0x171400887bf068a 0x8e05881590766 0xecc416848f124d 0x10d430682210306)) (q (w 0x37a084ce0912d6 0x18140c140df891e 0xc4a0c1c5a10442 0x104c48784fb0ef2) (w 0x3cc79181830c1a 0x14d406f82bb0c8a 0x1eec39a8e090de6 0x1684084876b0f2a)))) (q (q (q (w 0x10d4125860c81e7 0x186c2514109886e 0x1f41e28ddf104a 0x3c8c487848d010a) (w 0x16d43068413159a 0xaec0c181d50c8a 0x1e142d0853501be 0x1cd470486f31bca)) (q (w 0x4243b587950f76 0x37e02780b101e6 0x37a079c02f1e41 0x632011c6250046) (w 0x13d41a64109891e 0x92e0ac8023085e 0x37c00881830319 0x10bc058860d0496))) (q (q (w 0xaec0c640df8046 0x127c3b587950c8a 0x28f461e80111b46 0x16840ac80df08ba) (w 0x229a011c0230162 0xa3c7b740b18666 0x56421280df87a2 0x19da0c1c76b0f2a)) (q (w 0x15e411986571816 0x18343f785a1077a 0x129c209857f0c0e 0x1d1c0c188a70162) (w 0x13c31280230f76 0x60e0ac83b30f7e 0x8c119c4250531 0x37c13c424b8306))))))) (q (q (q (q (q (q (w 0x56406fc76b0f2a 0x92c084802304a3 0x1bc42d41838306 0x6e441685f50b06) (w 0xcb4386839506fa 0x1aac15187610656 0x1f342ae834b092a 0x56442588a9114e)) (q (w 0x60c27a842500df 0x60c27a8cb50046 0x8cc12881088307 0x920c1c0230306) (w 0xc14453882d0296 0x11bc56681590b8a 0x1e542da84528297 0x123a119c2bb0ed6))) (q (q (w 0x80206fc15901be 0xcb41a7895f0352 0x16d4111838b0656 0x1bcc351879503aa) (w 0xaec13c8e090ed6 0x52e06f814a8403 0x92e0a58acd0531 0x1dd46fd81d10bd1)) (q (w 0x147445d87190dae 0x16647dd84150c3a 0xa6c2ae8b6f0d92 0x229c45189550162) (w 0x4413c854b0402 0x1e1436f87950496 0x3794704876b0eae 0x17142f981830296)))) (q (q (q (w 0x2f42011c02302b2 0x8c11d84351c16 0x1bc1528bd08163 0x109405880230476) (w 0x37ec33d8c968163 0x1b7c3ca86d1132a 0x38243b586930f0a 0x2d04195832d1bca)) (q (w 0x212c45486650536 0x2b340ac85c50be6 0x2c40a585450b42 0x21f2058c02304aa) (w 0x52e395871b07ea 0x2c40c68acd0849 0x2bc407981bc8163 0x2c421a84370766))) (q (q (w 0x2d92079c1590046 0x14025832b065a 0x20e41b889c10e9a 0x14d413c85f3104a) (w 0xf22025c191032a 0x257c2da834f0352 0xe2c195832d03aa 0x88c37986a30f2a)) (q (w 0x17cc0258e090ed6 0x171408482bb04f2 0x564058802304aa 0x37c058402381e6) (w 0x23c0fe40238046 0x19bc037884d09ea 0xc143608b05062a 0x56401185ab07de))))) (q (q (q (q (w 0x124457b871a8097 0x2d0428d851d065a 0x13c17b82d91f72 0x22a4453804b0cf2) (w 0x16ac36085291096 0x12e18281590046 0x23c2de83dd03f9 0x19bc77e81df041a)) (q (w 0xfbc3608527062a 0x12c566806f8b56 0x17cc0a88305160a 0x54405581590046) (w 0x12e0ac80230be6 0x3c047809103f9 0x17cc0c88150801f 0x8e02581590046))) (q (q (w 0x20b407580f70f41 0x13c0118e0912d6 0x641a2850c8097 0x23e1df83e50ebe) (w 0x22b445782750d11 0x2460478023060a 0x1d540d282b70f05 0x2ae6f287850e0a)) (q (w 0x1ffa058c52f0721 0x5d45f88fbf051a 0x1c1406c83970c2a 0xaec2da8de50f0a) (w 0x2c4092876b0f2a 0x24415d85b50156 0x1e5418280fd011e 0x24621b80230ed6)))) (q (q (q (w 0x89c54b404b8096 0x1a3445580bb0826 0x1e8407c812f003e 0x3824379896b01d6) (w 0x16d4027877f1526 0x2ae3b587950576 0x196c30c8b230dc5 0x28740b18cf3093a)) (q (w 0x168c30c40df907a 0x1e8409780bb1156 0x3824379896b01d6 0xaec2da877f1526) (w 0xe5c06f876b0f2a 0x37943c28705024a 0xaec2da877f1526 0x2ee06c876b0f2a))) (q (q (w 0xaec05d80ed0139 0x10dc048804f0096 0x3de4145404b8046 0xaec2da80411066) (w 0x1dac3ca804b0212 0x24638a8b028097 0x2a4c6f388af130e 0x27602580230efe)) (q (w 0x494182812b01b5 0x24d417540db8046 0x2ea06dc0db01bf 0x36c02780ab0036) (w 0x1c1406c8125072e 0x27402580231bca 0x814025809d092e 0x4bc10d404b8096)))))) (q (q (q (q (q (w 0x3ac07c81a708d6 0xaec13c8e090de6 0x18e41c78004813b 0x196c04e882506e2) (w 0x3aa43bf8a930c32 0x191425585b50c82 0xaec3b587950b46 0x123c790815504f2)) (q (w 0x8c0258f711e4a 0x121c23f88a28097 0x3fd41e1841308ee 0x379c4578a6b1606) (w 0x2a9c6f28785115a 0x8c3bf8a930ed6 0x2b34025409d8096 0xaec13840ab813a))) (q (q (w 0x75c26782788177 0x240c05581d906e2 0xaec2da80bb10d2 0x1a8c3ca804b013a) (w 0x38243b586df0de6 0x68c0c6404b8046 0x239c5a1409d8096 0xc4c365863b16a6)) (q (w 0x28c45f801f0042 0x229c28e8437109a 0x1e84227811d008a 0xc5404e804f01d6) (w 0x42464d846f07de 0x25ac3c285c50b62 0x22a44258e090de6 0x37943828397115e)))) (q (q (q (w 0x7e025882d0046 0x270204ec3fd0f91 0x7c15d8bf118da 0x1429a848a803f) (w 0x196c31c838f0e02 0x382437982791686 0x5543b587950b6a 0x27040d483711e42)) (q (w 0x123c0118f710576 0x6a43a4401f803e 0x18541be89948157 0x25ec5a0832b0177) (w 0x171442588af0536 0x37943c287050096 0x8ca025c023003e 0x7c02582bb04e2))) (q (q (w 0x3dc206cc48f0097 0x7c011804b04e2 0x197200fc0d90576 0x12e5a98f7709b2) (w 0x124c4a283fd0d7d 0x2bdc3cd804b11ce 0x22a442584dd06f2 0x22bc6f28705072e)) (q (w 0x21ca06cc01f0046 0x1e144ca40db81c2 0x2d046f2832b06fa 0x3dda079c29b0cca) (w 0xcb43d288e70756 0x2d046f284930922 0x185414d89650cca 0x36624780d881ef))))) (q (q (q (q (w 0x15c429884b90e1d 0x174207cc6850cbe 0x18a448181db0796 0x159c5b286ed1c86) (w 0x127414f877b08ca 0x2a9c70486a3024a 0xdc43418bf10ed6 0x2e74196832b0f4a)) (q (w 0x3552095cde50e0a 0x18a43b38903060e 0x1dec624846512be 0x382435181250256) (w 0x1a0c5f8876b154e 0x2e7419587a506e2 0x36400f8de50e0a 0x52c74e412b8046))) (q (q (w 0x20043ef894501f2 0x18ac4668eab1042 0x15bc2b3855d0ad6 0x3ab43bd8c4908ca) (w 0x1cd45f88125093a 0x37943d286830f76 0x5d45bf832b06e2 0xdc40958023003e)) (q (w 0x2b3406c412b81b2 0xacc002412b8256 0x15744b2838f0ef6 0x49430a821d0b2a) (w 0xdc434181950322 0x3dc413c8de50f4a 0x4ac011801f01b2 0x209441c8464800b)))) (q (q (q (w 0xf640fe401f907e 0x3660f98b328047 0x1272092c4971059 0x1444488930aba) (w 0x4be2d786c10257 0xce41638d811149 0x213452d856d15d6 0x1d5c03588a70696)) (q (w 0x35f45e841519bca 0x126c42980150476 0x15242d7806b156e 0x2bac4638d6a82b3) (w 0x12742b6856705be 0x3e7c42e843117e2 0x13c2a5868d0826 0x54455b849b02b2))) (q (q (w 0x4944fc87930eae 0xbbc035877f1bca 0x4bc2a485af0d82 0x2dc2e78352824b) (w 0x20ac0958c6906e2 0x339c44d8895108e 0x222444c8de50f4a 0x1dac3ca8aa7000a)) (q (w 0x2de092877f1526 0x2fc424e85cf0519 0x2bfc7c7412f8c2a 0x1dac3ca87bb0e82) (w 0x566253877f1526 0x2f4424082931929 0x1a2458182210826 0x22bc4568de70c2a))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc5498de50f0a 0x10a4651848082c7 0x126c77f8519068a 0x2adc05b806b086e) (w 0x60e755849c82eb 0x5d406f805780ae 0x153a06fc12502c6 0x155c19481230e7e)) (q (w 0xdc424e8b9d10e2 0x10dc24d8de50e0a 0x23c20bacab700d6 0x104c7cf817500ae) (w 0x1eec3a0806b0d1a 0x13c09280b702c6 0x4bc62a405781be 0x209441c883f143a))) (q (q (w 0x2a9c0b18057107a 0x4946f2876b0f0a 0x1f2c49282f280af 0x4ac20e802d086a) (w 0x14415888900ae 0xb60028057099a 0x312a05bc54902a1 0xa8414f83010442)) (q (w 0xdc43418bf1173a 0x382438287a50d46 0x10d405b80051bca 0x152477e84110d1a) (w 0x2adc016806b00ae 0x10dc55f849a816f 0x2c8c0ee40df956e 0x18542ae8fb914b6)))) (q (q (q (w 0x22a445788ad114e 0x4966f287a50f0a 0xa4c37e81110f99 0x4be37f85fe8257) (w 0x4ae457812b114d 0x5464798c9b0fad 0x2a8422683f9075d 0x2c9426d89af0c06)) (q (w 0x5442ae8133030a 0x1c244d989db146e 0x307c1b887050e0e 0x4ac333804308de) (w 0x126c09782930dfa 0x37c53c8ab71306 0x15c05b879d00d6 0xdc43414043805a))) (q (q (w 0x158c6f287a508ca 0x4940c1877f1526 0x37c021868d0826 0xb403580b70f3a) (w 0x3f0458f402d80ae 0x10e21a89170aae 0x2d0a02bc43515e2 0x2fc424e83ff01f6)) (q (w 0x226c6f2870506e2 0xb5c44a884700ae 0x15c012889280af 0x222416b882b0f62) (w 0xb42e2846f000a 0x172419c871e804b 0xbbc2828c87048e 0x9403581f1142a))))) (q (q (q (q (w 0x14c40904057805a 0xcfc0678093012a 0x39a42e482af0be2 0x17dc64382391b0e) (w 0x2854177855b0a0a 0x15c0f885b118ca 0x1332012c02d004a 0xb4012888d00de)) (q (w 0x2c843574057800a 0x195204ac2d5098a 0x2540da81b303be 0x7c450a806b086e) (w 0x124428d8202812b 0x296c26e8b5307f2 0x22bc453855d1f72 0xe8205bc84b1152))) (q (q (w 0x44c09481771d72 0x323432486a5021e 0xe140e285850cce 0x1abc164842d0dfa) (w 0x1ab40298e69067e 0x35400c82210472 0x141464385f700b6 0x14dc02780b70ab6)) (q (w 0x7c450a806f012a 0x96012802d00ae 0x3b0c7938aeb0ad9 0x4469d806b196a) (w 0xb6002802502b6 0xa4457586010c95 0x3dbc1108eef17a2 0x1a34209815915c2)))) (q (q (q (w 0x3b0c792833f0b46 0x14e13c806b0022 0x1bfc5e8881b1431 0x37c53c81cd0c02) (w 0x1e7465a852b00a6 0x123c008802d1ee2 0x14012815b00d6 0x15b419b86b0805b)) (q (w 0x28540358cb51d86 0x4790405383e2 0x14c0088181196a 0x94016800502b6) (w 0x96566882c8003 0x14444815b1599 0x121c374402d8002 0x15e566800080a7))) (q (q (w 0x2bd434584d11045 0x120442684130146 0x3ee41fc84870e22 0x16e454884b14b6) (w 0x379422a807f00f2 0x1ac41688a70536 0x42d78545005a 0xe74179406f80ae)) (q (w 0x13d402d88a71376 0x1f3475c807f00f2 0x379438b8b4108aa 0xa6c416802d00d6) (w 0x16e02b806f0002 0x113c03f817d0775 0x11bc425882d114e 0x1ac021406f8002)))))) (q (q (q (q (q (w 0x1bc1684043805a 0x10c02d85c50be6 0x6cc498404380ae 0x9a421584390f7e) (w 0x2ddc1f78a79001e 0x10c2d587590766 0xb4035800100b6 0x17c436281fc8087)) (q (w 0x31c751803d1e6e 0x34ec79380f11e2e 0x3c84008818100d6 0x3b0c19f8cb50a26) (w 0x10dc01781b480b7 0x3c8403580010a8a 0xbe016805b0a26 0x1662037c1910085))) (q (q (w 0x4d45b384930a3a 0x3e2c32c844d134e 0x15f457a8fbf0f76 0xdc403788391a2e) (w 0x9e42f9846f094e 0x10c0178f6f091e 0x3c1718f2680df 0x1bc2d58b7707de)) (q (w 0x4289805b005e 0x10c008802d00d6 0x28c03f881c801f 0x379c42685cf0d12) (w 0x2a9c45488af115a 0x19945a082e70ed6 0x940008acd0002 0xb4035800f0002)))) (q (q (q (w 0x196438c402f886e 0x283c59184910372 0xb9c2e7855d044a 0x1a2430a8ff51682) (w 0x22b46f38665114e 0x2b3405588a9115e 0x1dac3c286df154e 0x40078de51c12)) (q (w 0xdbc4a8402f805e 0x8ac1608aef06da 0x694390829b1682 0x2afc3c1884d0eaa) (w 0x40358005086e 0x2b3409240438f3a 0x15da021c0010086 0x269c4ed805b8756))) (q (q (w 0x1e343c384930922 0x14fa037c6310dce 0x246c4d9839b0152 0x25603f885b10ea) (w 0x1d5c3d2845500b5 0x17940dc809500b7 0xdf41bc806f0bce 0x3c021802c80df)) (q (w 0xbe0008025005e 0x113a021c2e70175 0x10c332409582fa 0x17144578e1f0536) (w 0x2ac6f287850e0a 0x15c0008e090dbe 0xbe016800f005e 0x17c424183750045))))) (q (q (q (q (w 0x8ac34440238026 0x4007848f1ee2 0x3a8c0624057805e 0x1ac21b8f2701e2) (w 0xcfc65a85130302 0x4cc0b240b79d86 0x3dc424780011ede 0x2da05dc02f001e)) (q (w 0x1dfc54980bb1b5a 0x3dc4115802d1e42 0xbc2478001001e 0x3b0c21b84e0816f) (w 0xbc02b8f248177 0x17742f18a1680af 0x2bbc3c281cf00ae 0x8ac14d85b11bca))) (q (q (w 0x20b4000800f107e 0x122c41f4001816e 0x40358f210176 0x20b4007802f005a) (w 0x130c1674001816e 0x14020882a801f 0x1b5c23c402d8002 0xa8414f814b0d32)) (q (w 0x26b44db84d70ad6 0x25146a28bf11f72 0xdc424688790efe 0xc41288391066) (w 0xb42f98001031a 0x20ac0368096805f 0xe62020c001000a 0x2edc51b89ad0eae)))) (q (q (q (w 0x14d42f988791bca 0x20f400088330766 0x40018357170a 0x422017c02f0082) (w 0x15e000802f159a 0x15c02080030049 0x272012c001005e 0x20945db86bf10ce)) (q (w 0x2aac150848d1072 0x63467983711a56 0xc419848d107e 0xb60168001004a) (w 0xb402080010005 0xc00f882c8007 0xcd2001c02d004a 0x98c45d85e70dee))) (q (q (w 0x12345db8fbb1f8a 0x19945a082e708aa 0xa6c6f287850b66 0x9619c8730803f) (w 0x16ac08c831917b1 0xbe7b28836805b 0x9e479283cd0e95 0x2f6c11d86c28083)) (q (w 0x31c57580151d46 0x6040208f2701e2 0x1db419f8f211e46 0xbbc2d7800110f2) (w 0x3b0c002815b03f2 0x2fe47e440158006 0x1d0c2f180d5175e 0x73c2e68325063e))))))) (q (q (q (q (q (q (w 0x547b8866d0b46 0x3c8c1e68ec3067e 0x9e479288790eda 0x14001815b0002) (w 0x3d40f78324802b 0x1ff43a58f268083 0x15e761833f0082 0x1047938a790895)) (q (w 0x15c3ce8ec3067e 0x3c8c1e688790eda 0x56c0008f2504f2 0x544b48003000a) (w 0xc0ad8ec3067e 0x154c1c64015800a 0x15547b740578ab2 0xdc43a681230a76))) (q (q (w 0x35415886cb093e 0x3b0c19f8325063e 0x1b62098279079a 0x3dc4305861316dd) (w 0x174c110822b0b42 0x3c8c1e6848f1e02 0x1b204bc2790002 0x1e7c2098097039e)) (q (w 0x1b744d6876d002a 0x123c7928879146e 0xc0ad82791e46 0xa00ac001000a) (w 0x1004699406d996a 0xa9c07881b30016 0x1abc0208ccd0c02 0x40f88e190b12)))) (q (q (q (w 0xcfc03680150022 0x14001815b1d86 0x129c0a18f6e8017 0xac4322805f02de) (w 0x1d0c2d081b50196 0x33345478dff063e 0x3c8400881810002 0x3b0c5898279067e)) (q (w 0x148a04bc00502b6 0x32c1a0817902f6 0xc8416e81c71a4e 0xc0ad833f0302) (w 0x128a04ec05f000a 0x2e343658bd70a3a 0x1b247dd861b0416 0x2140418f7916de))) (q (q (w 0x35414d85b31332 0x1c147908f27013a 0x2c4c6f287850eae 0x6a4002815b1d86) (w 0x25c0e78f010452 0x1b400a876b0f2a 0x3c8c13c88790dba 0xc247800b0002)) (q (w 0x363c23082f0812f 0x2fc0fe80671e3a 0x3a8c1908bdb085a 0x25c07880c715d6) (w 0x545598f210302 0x56c761833f00da 0x3902033c0050006 0x10cc75182890aea))))) (q (q (q (q (w 0x3c9c0a980610482 0x1ff42cf8269005a 0x4642d581eb14f2 0x440c0800117b2) (w 0x2c4c7908067067e 0x56c03680151d86 0x3832016c0050006 0x168468a87810d46)) (q (w 0x3334158848f1ee2 0xcfc0008011063e 0x3dc430a8b130016 0x3b0c0368015005a) (w 0x186001800502b6 0x14cc2ab875d0ced 0x50c4a185510bd6 0x3dbc2098abf1e4e))) (q (q (w 0x374c54885fd0b42 0x3c0436d8a9313b6 0x8ac30a8061039e 0x123c589802d1ee2) (w 0x2c19f80011e46 0x1b400a8f2100ce 0xc002815b1d86 0x428980028003)) (q (w 0xe211861e8003 0x2002c3470001 0x9bc000400b8e26 0xa4c2ce8062802b) (w 0x91400a8bd1028a 0x8f4790402d8002 0x207a016c001005a 0x18634488db1026)))) (q (q (q (w 0xda425786370881 0x210a033c001182e 0x1304214835f068a 0x23c0388a7f1506) (w 0xf6c5b9406d8002 0x6742418121023e 0x25e1db85f1007a 0x28347d8867f06b1)) (q (w 0x1e143ab84ed0fbe 0x64751409d9bca 0x25c1af81fd1a22 0x10242bc8429033a) (w 0x3ac03285191dea 0x4540a2806d009e 0x1b6000883f1136 0x20845068b931f8d))) (q (q (w 0x1e9404e806d1426 0x185418d406d9bca 0x20f204bc879150e 0x51404b40b78d12) (w 0x358205dc0010442 0x18c0388a830aae 0x46f287a5011e 0x48c7878938817f)) (q (w 0x2fc02780970d12 0x1b405b80bb0442 0x3c92036c221005a 0x1b404bcf710d12) (w 0x2036c221005a 0xb3400040b78596 0x2fe1c080008177 0x2063c23f0001)))))) (q (q (q (q (q (w 0x91400040cf8492 0x3ee482800081bf 0x2084c1490001 0x514000410f828e) (w 0x4661ae80008227 0x2092c1410001 0xd840004129827a 0x4be1b280008257)) (q (w 0x2099c3670001 0xda4000413586c6 0x5060028234827b 0x8c20a1c005057d) (w 0xb4c0004145800a 0x45608a8000828f 0x20a4c2430001 0xd6c000414b8706))) (q (q (w 0x566519800082a7 0x20b1c3d30001 0x277c00041659216 0x5de48f800082eb) (w 0x20bccbc10001 0x119c000418392de 0x63646f8000830b 0x20cecc910001)) (q (w 0x268400041a38df2 0x6ce0028862834b 0x20e2c9cb0001 0x13ac00041d59252) (w 0x53e0a7800083b3 0x20eecd110001 0x13f400041df94a6 0x80624c800083f3)))) (q (q (q (w 0x3092101cd630001 0x25e40004205800a 0x8364fe80008417 0x210dc0051bf5) (w 0x35e40004223943e 0x89e2858000844b 0x2114cdc90001 0x298c000422b9ad2)) (q (w 0x8ce53380008463 0x209dc0050275 0x1409b423598e2 0x8e674d8000826f) (w 0x211dc5390001 0x3c54000423d9ea6 0x9067948000847f 0x2121cf130001))) (q (q (w 0x15a4000416d82da 0x91e71e8000848b 0x2124cad90001 0x141c000424b95ce) (w 0x94e2c7800084a3 0x212ecd5f0001 0x193c000426f9586 0x9d620b800084e3)) (q (w 0x213dc5bf0001 0x17040004289965e 0x43608680008517 0x212fc25f0001) (w 0x2384000428d8d52 0xa665448000851f 0x214fca650001 0x252c000409b8136))))) (q (q (q (q (w 0xa8e50580008543 0x2157c6b50001 0x2e9c00042b396e2 0xae617d8000856f) (w 0x215dc6bb0001 0x98400042098412 0xafe60b800084c3 0x2160c6f50001)) (q (w 0x14392407180e2 0xb263818000858f 0x2165cc730001 0x1ea4000427784ee) (w 0x9f613e8000859b 0x2167cdef0001 0x374000405180a2 0x61e0c3800081bb))) (q (q (w 0x20ccc1990001 0x29fc00041e983d2 0xb4e00284b685a3 0x216ac00505b1) (w 0x93c000426784ce 0xb663dc8000849f 0x216ec7cf0001 0x142fc42df862e)) (q (w 0x64a6800085c7 0x19f2002c0050585 0x20840fd825d078e 0x12342ab8fc70846) (w 0xe5c1eb8bb70f32 0x20fc46e890311f6 0x1c1429a889b10d2 0x21e44d68de50eae)))) (q (q (q (w 0x1b401687bb0e8e 0x104c2ab825c8587 0x185460785fd0f32 0x2a1c6f2875700c2) (w 0xb4161806190f2 0x88404b806d0442 0x100c0e6406d805a 0x62642a8188812f)) (q (w 0x97612b82591419 0x29c0548ce70c89 0x9740d940a781c2 0x52c04b40a9808e) (w 0x44c15f812f0367 0xb0e047848884bb 0x53e15f814f012d 0x3582177c7a10246))) (q (q (w 0xbbc44d880d0ade 0x1e9412e82c3009e 0x1b4704896b1bca 0x104c09f425d805a) (w 0x20fc2d18b030587 0x21e4543825d107a 0x237212ec02d00da 0x182178c8211026)) (q (w 0x7408982f10152 0x19c0918939014e 0x44c265876b0f2a 0xb4036825d00ce) (w 0x44c2d1826080c3 0x1847b88f211e4a 0x379443c87a5150e 0x34146a24061805a)))))))) (q (q (q (q (q (q (w 0xf6c01a8ef30032 0x19e204842903fa 0x3546028669023d 0x44c49c86510342) (w 0x241a036c1230232 0x19c089806d1292 0x85c15382150c2e 0x6c4047850903ca)) (q (w 0x1e740d284e50466 0x52408a8061005a 0x21b408c8bf480cf 0x2a6153850880db) (w 0x856481835111b9 0x17f42e5847711b5 0xb4c10a861504c2 0x110424f86cb0042))) (q (q (w 0x3ac3d082ad0246 0x1e943c287570a6a 0x26b4704896b1bca 0x239a10ac879150e) (w 0x115c26e87990a3a 0x211c44a888f1136 0x1e642f288e6842f 0x20f441f8ee909ba)) (q (w 0x85441288391066 0x37943c28757042e 0x524036804f0442 0x4540d284e503fe) (w 0x18401680670f3a 0x21b404780fa80cf 0x8d43e5406d886e 0x23e44d8c9b012e)))) (q (q (q (w 0x7e467983011851 0x7e4177808e83f3 0x3794704878512d6 0x694119806d009e) (w 0x19c030802d0f3a 0x10b4202897c80db 0x7f40a581671212 0x3fc50080d1068a)) (q (w 0x137c4968ae3000e 0x23e25f812f17ea 0x42407d866913a1 0x278c4c98617011e) (w 0xb43ce893710da 0x23e036806700c2 0x1bcc07581730625 0x20e426e883e81a3))) (q (q (w 0x137444d4167904a 0x59c0688847112a 0x4f41b582b10b5a 0xaac40640d1825e) (w 0x132a0b9c847112a 0x48c08981730f42 0x3794382804f01a2 0x1b40478e0912d6)) (q (w 0x19e030802d00ce 0x6c42f781e5043d 0x17f4209818309d2 0xec30a8879150e) (w 0x32d40898579054e 0x5242728f211d86 0x6947b88221022a 0x8f41de811e80db))))) (q (q (q (q (w 0x134c2ab80fb020e 0x10b410e83430076 0x4f40c6836b0296 0x3b0c65a8113025e) (w 0x3dc40d2806d1e42 0x18403381810022 0xa42016c02d0f3a 0x78c14f406183de)) (q (w 0x102c7f84067867a 0x13c22f8f77092a 0xa142aa8c3b1a86 0x214c6ce873f033e) (w 0x139419c822915d6 0x4540288071021e 0x3c0a036c02d00ce 0xb3c095813d021e))) (q (q (w 0x19c13d843700d6 0x1c9c79c8e52811f 0x6bc71d8d4281a3 0x61c0f7850109aa) (w 0xa34087836b01a2 0x19c13d812b027a 0x23e016806d011e 0x2dfc194816304e1)) (q (w 0x26c097836b04d6 0xb3a04dc0670402 0x1b404d810900c2 0x6c2030c02d011e) (w 0x9ec0ac80410292 0x3b0c7908067067e 0x2832016c02d00c2 0x20e415540418962)))) (q (q (q (w 0x5cc3d08063104a 0x4d2030ce0912d6 0x2244643406d8fc2 0x26e3448898811f) (w 0x224a068c6b711ad 0x1c2083ccfd1f72 0x2a08fc2b3077e 0x2244148400b877e)) (q (w 0x39aa0b1c12b01f6 0x1eec49c87411f1e 0x217420f418d809e 0xf0c14986cb094e) (w 0x34b450c801b011e 0x3ac14380450a3a 0x1dac3ca854b1bca 0x2c2c45d818e833f))) (q (q (w 0x3a442388bf0d2e 0x1e840248e6b01c6 0x25ac027818d02fe 0x152c6f287571c12) (w 0x1482024c76b0f2a 0x12345db87990e7a 0x1eec39a8de50eae 0x1e140688879150e)) (q (w 0x88416140e99bca 0x23cc2d186891606 0xaec43c8a8711e2 0x27fc189418d8b5e) (w 0x22420981db15ea 0x124c43488fb0902 0x8847dc8689090e 0x28641e183e50912)))))) (w 0x382437982b902fa 0x21e43b68de50eae 0x4c409685af0576 0x89831a))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,103366442541170),(1,15054128486196711784473),(2,1072090532207275337998464704534),(5,71032878373021101960904750),(7,118209647894642),(8,1761313),(10,15771844654),(12,14161666199),(15,106388682215370253366738976),(17,1040448076047851659),(18,101717107851310),(19,59485062437019639940397353020015870024),(20,995415378846400626),(21,38386042715426895989053161125534965807),(22,126458535624750),(23,13356496671531864809502),(28,8634116677870652891271),(31,896308694488260742),(32,91263492014112),(33,111225123467178358839050274),(36,4422095186943246190086800101597210),(37,13724891060027473166368),(39,1753174),(40,100616858067079),(41,113804889907271),(42,65289926773522866186215450),(43,8486254452018971533345),(45,1020097050741959493914724794400),(46,1010265470147019749198259290134),(48,819740899927130138),(49,1277980),(50,8080070268882895757334),(51,12282306606),(53,13893034119),(54,97866870030368),(55,1271289495414594278983381691675456766593990687),(56,873792345753042990),(59,1058470171944501402),(67,23575307996200166655868934),(68,2564882459782178015769252361549157007760810011),(70,8043748798918967836787),(71,70730204160213833235882030),(72,1630416871743045713),(74,2332729671694228797331117286088731),(75,98967590617134),(77,8486321992267674861610),(78,128652524994592),(80,17614299410440977953203345825040949275),(82,2877845214380507193360),(83,916146359717950851494646571027),(84,92918464438318),(85,20267261987),(87,53199119357155449502834823),(88,120410952900755),(90,409845160357314579),(91,12148170899),(93,12148170866),(95,12685058205),(97,12148154512),(98,954876934013599889),(99,15772000427),(100,63229100089351),(103,15771984011),(104,24697749605),(105,127008760848519),(107,1585386929426989088),(108,1044962121035604014),(109,27586958524918756138235790225135642005888464773126),(110,8375578500523533156398),(111,15771983918),(115,193140409412957761349448032266),(116,70729760915885174003327003),(119,15975272211790069760031),(121,3984956117322979098656),(123,34458333912638907784380448),(124,571994494476295419116106424434),(125,873796743262683250),(126,14430003382),(128,981870486714253360),(129,3800277003004343951382),(130,8670987648019868516524),(131,981897980678684704),(132,14698111115),(134,15771967534),(135,14698111123),(136,481935191129194513),(137,14698127515),(138,11611234350),(140,12013887643),(142,8523328055558881411103),(143,559613885157622009434320289838),(146,10537361547),(148,10537361555),(149,12617924778),(151,12617859226),(153,103366039781530),(154,12617924762),(155,10276976397484404739489798),(156,8080633268872485740658),(157,34457706651298199509360650),(158,11946770586),(159,8486434630092149047342),(160,1342130966025822218),(161,1378131176279400466),(162,1342097980676988938),(163,12282388594),(164,11476754478),(165,12684992669),(167,11409768494),(168,1657453320363704410),(169,12684976283),(171,8560329705974331482318),(172,101167351931027),(173,12214255649),(174,4320675704637062394668712251703329),(175,50583642456090),(176,127006881947694),(177,4746623651680688653531369612132398),(178,124258908299378),(179,1053904988994273310),(180,409868250168680467),(182,927827845304074318),(184,4665493985154719288114523450630166),(185,819740897712537626),(186,12617924747),(187,100616455241842),(188,129207382007947),(189,121510599205058),(191,1288047087694594070),(193,120410080436338),(194,1022413883913068590),(195,12282331271),(196,510054872452875630548745273350),(197,50033617788953),(198,69521278340602501052186670),(201,119852136398878),(203,65894390196733391468224538),(204,100616723734642),(206,129207784259738),(207,21377026328424071203136248092305666069043410624539),(209,120410617757835),(210,15168086130),(213,2150183032896743739232967813849098),(214,4206335084793312657414),(216,94018043199622),(217,851279297029316654),(218,124804368777350),(219,1657522581810946093),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(223,873797843311214726),(226,103364428980338),(228,128648229552158),(229,581898015048859899945064489075),(230,98967590600750),(233,255045873156951779398740230154),(234,134153036259442),(236,15771942958),(238,120960977617053),(239,12416622746),(240,411078048925822023393198867443441444667426),(243,127004935774254),(244,71031550067823011547111570),(246,1040455772226789511),(248,127005875298350),(249,127004801294382),(251,819747502366441519),(253,16617236431783909718795807423451119648),(254,116561924391106),(256,100617327837352),(257,129207314825355),(258,30225064158939170161885194),(259,127006882013353),(260,1017933376915955826),(261,103366375325810),(262,101167352037490),(263,101716906573991),(264,1751943688910815250),(265,752164366870962246),(268,119854552932382),(269,91284894117780385517895718),(270,7181402172),(273,14094344306),(274,103366375325843),(275,103365704048686),(276,12147990675),(277,824258249020907659),(279,581901642269121693334019063922),(280,1058466321237434482),(281,124259511984242),(282,11611021358),(283,7261870192064704909931283600498710),(284,103915124400158),(285,1035946124077326383),(287,85221479530524),(288,10402971681),(289,7158183477944901517446),(290,7158183463649907982382),(291,124805107114118),(292,103366375071858),(293,7158183477945102811250),(294,190229135450138),(295,86446866464004036719018015),(296,846769099258085422),(297,1053940179675463727),(303,12281856078),(305,3763496122440868970528),(306,1053939631060500527),(307,71031550085837409116962950),(308,1058470170803470504),(310,7674642766915712385071),(311,100616723710066),(314,846776797584769139),(315,3087278110),(316,704545),(318,129208119345198),(321,19109822904840388723010964683852341270),(324,7158151937353273360498),(325,8670956116774760235165),(327,127005875314802),(328,11409866798),(332,12282306695),(334,481935191062085649),(335,12349530278),(336,6752278526787587194994),(337,10403012701),(338,97318390079534),(339,97318121644078),(340,294036202530990262850913712116798265016367),(341,450378656582443034),(342,7600454922966447415318),(343,8633923003842873409583),(345,124259243548786),(347,1058466321237368946),(348,126456052146222),(349,15772434478),(351,12148097178),(352,15772180526),(354,927848185665241222),(355,1342132619454013450),(356,7158183462000640540718),(357,1058466873409642653),(358,12282404999),(359,873798945037435014),(360,120410953302163),(361,8782565635006296249892509514383366),(362,34457595844717575797997599),(363,119309226369078),(364,1058445979601313907),(365,819754100241612915),(366,129208119550066),(367,15772434571),(368,2170472873465324713317990637060102),(369,7342497225312352008637223834566662),(372,67792960517181003908560911346530779167),(373,69521278376587312035520538),(378,136127736174303901696204015106241329184774),(380,23576673127328011427905546),(385,23575307996202915569205258),(391,113805560995872),(394,1040455772629164078),(398,5756041752418271371295),(403,69521278372140892583297054),(418,119311441690818),(420,8486430115492035682343),(424,61151628041262602118852817595830755360),(426,1040449725315375251),(427,119860592115742),(428,24696946705),(431,995415927595483293),(443,126454307012669),(445,481935193277063238),(454,96766419599393),(459,175925551767584),(461,1002817873374779577945752330262),(469,940868888227695156322321924168),(470,9003029041347177382002),(472,1020173817310049494199494262816),(478,119310703411353),(480,127008023109782),(487,4243233072146943696927),(490,12027736546106405347334),(496,3691380761),(501,963883583378350214),(502,12684992558),(503,127008761307337),(505,569518311243576736611975151648),(509,986403230916870298),(515,8560329705972183662639),(516,986402131405193370),(519,455612715245090992391564951686),(529,193519348719648),(534,98968060395688),(539,14698537099),(542,19441987904646748472609581715368853510),(543,981897982156300426),(544,8634062630277010899082),(545,1053962173263995018),(546,1053962173398212746),(548,12175256457150223441930),(552,579421831557859770564293869599),(554,226504563097632),(556,113252852047903),(561,470998320466051795553780915749505871372314),(564,522480784801194034),(589,873778601320824878),(592,2028466291749516060052333485178886),(596,104584701379487241093767187),(598,4422075359652778162628426561961990),(601,8523413684433464639535),(602,118211795902578),(606,117112149532786),(607,120410953375858),(609,118211661160562),(610,120410684416114),(611,981902380739747986),(618,824256598612434990),(622,4206339588945514610720),(625,8043591158639566749851),(626,98967590625448),(627,1540279456911474758),(628,986399382491603098),(631,85214298890262),(634,129206509478033),(635,104575441104955036557066263),(636,1396214294534086694),(639,1540279456911474710),(641,1540278906820018198),(657,7674620241769743351855),(662,238048294338592),(670,1558296054712647754),(671,1558296054712647706),(672,8043708236830808997919),(673,1558295504352788506),(677,1666451723256750181),(678,127007485272089),(681,1035925232282550319),(684,126455045496879),(688,1053962173465280683),(700,101716369694873),(705,3394561215127013769238),(706,127008760995886),(707,481935193209544730),(709,579422134970316159343226077299),(710,12618090908207934595091),(712,117269752556261899925921871),(716,193520221225040),(717,193520221159456),(722,1040455773166034990),(723,194621209362531),(724,194621209395299),(725,129208120270962),(727,15436898419),(728,15705333875),(729,24696889392),(733,6491138687271034080913202864381999),(737,121510599196879),(739,127005405274158),(743,1612345298024603689),(775,8523368657782637125678),(776,8633846428353745231919),(779,124259512524914),(783,123323420558923465891250201),(784,7139655792371633129678117485674521),(785,15906717868),(790,1044962121572474926),(801,63779392602162),(803,13356496664934795034666),(805,98967590600871),(806,124808731189362),(809,134154512908402),(816,16443154546),(818,3758481440),(822,517972787932479526),(826,8043465042451669639200),(832,481935741690437664),(836,63229100089386),(837,1751918947952836614),(839,12148154415),(840,1787947744971800582),(841,14315123789751604543522),(842,1823976541990764550),(843,1841990940500246534),(845,1058466322848432282),(846,3449143),(847,114363102093451),(848,3514655),(851,127005002620974),(854,7896138809286270738478),(860,1040455770146414638),(864,129207784661199),(867,8560329705972183736367),(868,193519885656144),(869,47834259308566),(872,3186987),(875,3350827),(876,2213825487468602114080),(878,3481903),(879,3547439),(880,3186995),(882,1040445326933696657),(885,1040455772025577518),(888,26297162157928486757777430),(893,571994192503022838055887429655),(901,176477790928928),(902,3547457),(904,129206576603275),(908,1824012830304206920),(909,1837523629186318408),(910,3318087),(915,80273610948638),(916,1058472920454586482),(919,69823620530031943375626354),(922,3514703),(923,981897974370271261),(924,66196621597631243743182962),(925,12618090910408166268950),(926,1630431714076123171),(928,3514715),(930,8080367521303252688919),(931,3514711),(936,127008023109785),(938,1035908187906162790),(941,318540521099832580475467699472045355171846),(945,12766110732555360362522),(949,420),(950,3481959),(959,416),(964,534842086685192960662194757662),(965,3948067152569081397327),(970,3449203),(972,193520221151264),(974,15705358563),(976,10551929453568162258970),(984,127008090284239),(986,247724370401951767),(989,428),(990,1282428976983931286263464048971205446595592198),(992,30239724142617),(995,127008022913159),(1005,25841274978329),(1008,12683968544),(1029,972895731106128019),(1035,9002857884217955819673),(1041,1747451636638908488),(1043,27506272499040244306853919),(1044,1012735900393213761052850970642),(1058,977398780709625990),(1064,977399330868158599),(1065,118209782390931),(1067,927821796849270862),(1069,14942272545964605792262),(1072,287),(1078,1017933926738837618),(1079,222657816272968),(1081,411077715827796721407849408258558233034758),(1082,1823983689890258962),(1084,424),(1085,13208337187768711716937),(1087,14351814606019314769930),(1089,990912328840200339),(1099,1058472920723611762),(1112,1364706691409035286),(1113,824258247879999602),(1117,1837523629521952844),(1123,3689727161644320432162),(1125,4746643462651248569659384772214898),(1132,127008023109826),(1137,8486470661088258187378),(1139,3689767689093768347682),(1148,69823509831548701609443443),(1150,3221594144),(1151,1441237645819904030),(1152,968323949811458074),(1158,1504246261309063238),(1159,183623744045126),(1161,1017933926604423282),(1162,13893189833),(1164,3383655),(1165,3383583),(1166,1445673074652561430),(1169,100616656593031),(1174,990912328974418034),(1175,247613398103517339262421909510),(1180,17594266632214),(1183,124259244089458),(1186,5906235424),(1191,1053925882802675799),(1196,118211393175687),(1197,990912328974811250),(1200,13893214406),(1202,7181303856),(1205,3547423),(1208,11142297321521979711530),(1213,175925618925600),(1218,4243161013453393764378),(1221,1040450275608043655),(1226,911156513674562002119505051682),(1235,3514721),(1238,3481935),(1250,14765744323),(1252,100617260572822),(1254,71032952232058840738758770),(1255,3449175),(1257,963870386218524806),(1261,3416445),(1264,194067829227552),(1276,3416411),(1284,175933269442592),(1286,4026925088),(1287,7785513052),(1288,8560329705974532849870),(1289,128653330300989),(1292,1053962173465280650),(1294,1053905541636317214),(1311,14295900304),(1312,3383659),(1313,127007553347719),(1318,118211460325511),(1319,8486484158686758821927),(1325,6107627552),(1338,129207314800838),(1347,3481963),(1353,3416427),(1359,7416487435123968778406),(1363,3449191),(1367,107212852961311),(1371,1695939),(1374,824242854582894622),(1386,124255217016946),(1390,819734300642893855),(1394,96767426256942),(1399,26391433527334),(1402,6107578442),(1403,1842027227269890082),(1409,199018786078794),(1417,127005875183751),(1418,13356379571894910541922),(1423,129207314809039),(1424,115461137514610),(1425,202317388111945),(1434,103371201177185291808202822),(1438,7505070978810781986970028349177906),(1439,119856431841361),(1440,4026916896),(1449,7785504860),(1450,118761685926023),(1451,986406526162886770),(1452,8080637785666051260531),(1453,113812741693515),(1459,262473514573395310948597170186),(1463,202317387915311),(1471,4026990624),(1474,129208119345182),(1475,129207784538314),(1478,31737512876698645807292456),(1482,113261911916591),(1489,208914994782300),(1493,1711543786435682336),(1499,5906227232),(1506,202317321011279),(1509,31738066224962816010682402),(1512,11812552750),(1513,923349534779777160),(1518,12618469225971206258775),(1519,1040450275608019079),(1524,3758489632),(1526,13893156939),(1533,1035941169831927838),(1535,534854176828936409132123234440),(1538,117659959230487),(1543,70730646877534465519370282),(1558,270241818984366112),(1563,183632065585222),(1565,115459191160925),(1570,15906611372),(1583,124807925784691),(1601,11031603344631304355874),(1603,11812519982),(1620,129207784546474),(1624,12617969311018801094687),(1626,1179681),(1628,13826023471),(1632,103367400792108542871592982),(1650,14631010397),(1651,8634112154473641828406),(1657,15704367134),(1658,7969961829223346929810),(1669,202317321011248),(1675,14630494238),(1679,61662374952286191237669000),(1682,108202698242195238399959087),(1686,70730646931632093517660294),(1690,129207314800841),(1697,963856092365455392),(1698,6174670880),(1700,124806650757288),(1707,7859263338288086687922),(1721,8043600154838469697559),(1730,8080367507011749019670),(1746,69518842685763405895426071),(1760,175925887361056),(1774,118761685672083),(1775,202317387923503),(1778,413),(1796,432),(1801,111829881547431942942285874),(1803,66497856761726133561598091),(1806,119860592590929),(1814,113260167282749),(1815,108202661326189092844003375),(1821,13825605713),(1825,8633567165039774171176),(1827,1585317101915709472),(1833,7158165463545855164550),(1834,7181295664),(1836,486439342592876576),(1842,1630361895557619791),(1845,8043744286519219970071),(1846,193520154116128),(1851,12027736552154121953286),(1867,9664077854),(1870,128656685768782),(1874,101716369547294),(1877,128657491050589),(1879,435803256654173686345596190750),(1882,108203104088588605979025455),(1889,1245217),(1891,113260167405646),(1892,14020579451587936239676),(1902,1657453319558070320),(1908,1657453319558070302),(1918,1058452574858985606),(1920,166029410254886),(1932,175925014822941),(1936,1277985),(1937,13825064993),(1938,15435874337),(1939,80273610948641),(1943,203417369329699),(1951,104580717400684026562592794),(1953,228704593240096),(1962,202317388120111),(1972,126039150752886889338339354),(1975,14630469665),(1976,15704342561),(1979,6174736416),(1980,13825089566),(1989,517964540790104090),(1995,12765664863547799822362),(2009,193519952715808),(2011,486447589735653418),(2012,6107562016),(2013,6979977264),(2024,343),(2034,8080646800015419990151),(2042,202317320814639),(2046,119860592615502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577099 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29343aa8ddd0269 0x1a1c243851906d6 0x18547dc8a5b0aba 0x63e6f287a51206) (w 0x226c673830f1605 0x2a1c15c818f0112 0x6342d782bb10f2 0x208a044c18d1202)) (q (w 0xb940a184190dc2 0x2c0c31f851d0a36 0x226c6738a5b1c26 0xfcc253819f025a) (w 0x224027854b0092 0x2a1c15c846f031a 0xaec3b5879510f2 0x121c58a40898b5e))) (q (q (w 0x64c41f8cf3143a 0xaec43c8a87107a 0x240402441438b5e 0x50c0c680890246) (w 0x39aa044c46f005a 0x354005813f049a 0x37c3bf893913f2 0x91c01981d88017)) (q (w 0xaac24388050906 0x2c41288390326 0x37c0a782bb0246 0x21445aa400b805a) (w 0xacc08f81bb0032 0x4540d284e5127e 0x5440548d2c8067 0x47e6f287850572)))) (q (q (q (w 0x111c0d385b30941 0x110c16982930d96 0x120400d808f0786 0x38240758d2d1432) (w 0xeaa047cde50f0a 0x225444d84910c2a 0x1e84098808e827f 0x1574243851d027e)) (q (w 0x25ac08f8fb914b6 0xae43bf8e0913b6 0x4542728033009e 0xce3ce81a50572) (w 0x58c56a81b30299 0xeaa047c1a5029e 0x3ddc248849313b6 0x345c0c98cf30efe))) (q (q (w 0x1e7404780331072 0xb415c80890016 0x208c36881448017 0x39542b38b2304ae) (w 0x1e6403d86890c2a 0x23b447888f30846 0x37943c2875711aa 0x22674e8c0e8067)) (q (w 0x179c013408f891a 0x9641768659040a 0x3b2450785a3004f 0x124446d8e9d11ba) (w 0x16bc15d80d101d2 0x1db46f287a50f0a 0x4c42ae8fb910f2 0x4fe2798901023f))))) (q (q (q (q (w 0x14f4281847305f1 0x129c075812d0262 0x6a409f804f08c6 0x157424a83f9011e) (w 0x1d0406b80331f72 0x41c4b587570e8e 0xaec7048de50f76 0x21ea047c5af06ae)) (q (w 0x108c3cc81fb07fa 0x1d5c46a885d11e2 0x1c341cb88790eda 0x37943c280d11c12) (w 0x24040918014825b 0x37943ab80d7025a 0x41c27982bb0b42 0x3eca00ac02d0016))) (q (q (w 0x218412740d786a2 0xb40838015009e 0x179c0fd40158016 0x108c30a8bc51646) (w 0x23c44798bb70f32 0x13cc3ab88d510ba 0x4b66f2878501a2 0x4c62488e9d0755)) (q (w 0x3ee42ae83f9091a 0x1d5c068812d1cda 0x4b66f287a50f0a 0x4c209fc17111a9) (w 0x3440748fb90aba 0x4fc6f287a50f0a 0x1e8407582ad0a3a 0x38244b5812d009e)))) (q (q (q (w 0x23c1ab8015020e 0x9da005c02d0016 0x84a005c00b0322 0x3aac3cc40158786) (w 0x4a40df408f91ba 0x54148412d824a 0x1a242098221090a 0x23c447985a31606)) (q (w 0x4c657b8a0c802b 0x174438d88c70bce 0xa7c57a81cf094a 0x120c19c84130786) (w 0x124424981cd0902 0x35145d58235090e 0x240c47d8eab013a 0x3824386806710d2))) (q (q (w 0x2a1c00a876d0f4a 0x16bc15d8de510f2 0x49c403875a813b 0x19b449c83c30192) (w 0x1c40e780d50456 0x214c14f83211ca6 0x8d40e682010672 0x32603580670116)) (q (w 0x108420c8493004d 0x3ee4344821d1746 0x37943d2855d1606 0x168c43c8a870eda) (w 0x16e41ac87d8804f 0x11bc27980c9004e 0x4f2064cde50f0a 0x34b410081490d5a)))))) (q (q (q (q (q (w 0x4fe0358067046a 0x8841b581230265 0x874158815f0287 0x384c253855d0d12) (w 0x11bc064854b004e 0x2a1c00a876b0f2a 0x2742d782bb10f2 0x231c4ca8be8804f)) (q (w 0x2e8c5d5837d0cb2 0x15747dc8615043a 0x274013886511ee 0x1e143d28a87002a) (w 0x38246f288790e1a 0x166a00ac5af0576 0x20f450e8d170122 0x27400a8757150e))) (q (q (w 0x16bc15d8de510f2 0x4409f8cb4802b 0x2c2d782bb002a 0x1440384015805a) (w 0x12a44144027822a 0x391c1e68cc105d2 0x23cc46e88e9091a 0x1cd43ab88691206)) (q (w 0x3443dd87410e8e 0x47a028cde50f0a 0x3a7404489011646 0x39946f2878509e6) (w 0xcc43c8a870b46 0x23e6f28757011e 0x23c46d80e905d5 0x3e5a047c3570066)))) (q (q (q (w 0x2241588ec90286 0x2264698b3d1ffa 0x5a439e80210d15 0xdec03d87990b22) (w 0x2242468bb70836 0x1d04543879501a2 0xcc3ab87850f4a 0x21e43b5808f00a2)) (q (w 0xb41ab8de50f76 0xce2d782bb002a 0xf34253841b104d 0x3c947b78f2304ee) (w 0x5401982791ee2 0x5601685af0576 0x1e643b0870d1411 0x82c0cc836b19ca))) (q (q (w 0x3d0a019c25f01be 0x48c1b58ce51ed2 0x9c137820b0332 0x8240b288e3093e) (w 0x11bc01680330f3a 0x9e005801504be 0x82426a824701b9 0x9c0088ec31e42)) (q (w 0x2c0338015028e 0x157c7c5400b805a 0x9e1358bd0802b 0x37c03884c10881) (w 0x20dc6798fb6805b 0x226a019c83f1066 0x2a427240518136 0x4ba033c11500e2))))) (q (q (q (q (w 0x7449c40898442 0x1061b58040803b 0x2fc325408f826a 0x79c14840918296) (w 0x321c2eb85608137 0x16942c5409d81be 0x16c40a4800b00e2 0x114444740c981be)) (q (w 0x2034093858681a3 0x20ac44d888f1126 0x4fe00a8836823f 0x3ac37d80151019) (w 0x61200ac04f1272 0x49477e41438526 0x30428b41458252 0x30ec6a241518172))) (q (q (w 0x258424381fd0976 0x8a42ed809d0906 0xfbc08a858509ca 0x57e06f85b10016) (w 0x19dc0fe85c31105 0x10242eb847b0852 0xbfc0ef800b190e 0x139403880b7026a)) (q (w 0x2c1f781150b0a 0x14647e88b3482c7 0x27433b4165809e 0xf0c1f1816302ca) (w 0x4d417f81df02be 0x16142728071016e 0x45400580df0b62 0x5f40758172813b)))) (q (q (q (w 0x58e2dc88ba82bf 0x58c0c484750c5d 0x24e401080450d2e 0x1d1c0af86cb09fe) (w 0x3ba46f287850f76 0x178c2f581fd088e 0x866f287850016 0x3cbc0108a110ced)) (q (w 0x12ec027876b0f2a 0x524220802d093e 0xdac11481df0146 0x1c405b813505fe) (w 0x2c2d8858509ca 0x8606f809d022a 0x387428c812700a9 0x8840198d450e6e))) (q (q (w 0x49c70e402d81be 0xb400a81279a8a 0x2740108ce50066 0x2dc110822900c6) (w 0x16c42c284e500e2 0x8608a800b01be 0x139403880b700d9 0x8414981150b0a)) (q (w 0x8600580df0b62 0xa4c6f287851db9 0x342c479406d81be 0x34407586cb094e) (w 0xf0c6f280330f0a 0x32402782930bc6 0x16942e385dd0bc2 0x2c00481f3062a))))))) (q (q (q (q (q (q (w 0x27606f85b10442 0x161427282291e41 0x45400580df0b62 0x8604e80710042) (w 0x169404ec061009d 0x16c4089810f00e2 0x2c010812301be 0x17742f1806c816f)) (q (w 0x16c40f983150b8e 0x5409f406d81be 0xd540164015809e 0x4b40318ce5002a) (w 0x139405b806d00e2 0x45406f85b10b0a 0x2c01081190246 0x32c0698116802b))) (q (q (w 0x32d40968579006e 0x540c08f211d86 0x16c42c284e50042 0x5600580df022a) (w 0x1d4407f4021829e 0x4443e1402d91f2 0x1b674b883f106e 0x51413a83ed070d)) (q (w 0xe1a05bc021002a 0x43c0848275037a 0x49424d40c98226 0xb2065c0210252) (w 0xfb413a402d86aa 0x1ae406480cb09c6 0x5400580b70b62 0x4240df40b78042)))) (q (q (q (w 0x12441b40cb821e 0xb40278ce51f16 0x11bc05b812d0196 0xb601081230016) (w 0x3522024c0cb0191 0xaec13a810d004e 0x4941624027802a 0x1f144ca40b78252)) (q (w 0x284c19580750c2a 0xa4c5068be91c5a 0x1e1412a8bd1046a 0x159479f40759bca) (w 0x1d4064c837100a 0x138c08f87bb0e82 0x9c2d886b9016e 0xb4091800b0b8a))) (q (q (w 0x9e00a80210092 0x76462f81510119 0x1d6091893901aa 0x1d44fc87631cd5) (w 0x48c1ab877f1272 0x387203acce50576 0x48c6728d451202 0x1d0406487a1009e)) (q (w 0x48c08f87bb0d42 0x124013812d00ea 0x9e00a8021005a 0x32d4016c235012d) (w 0x2c00a86a7004e 0x840968f208093 0x5435380270092 0xa9c64340158016))))) (q (q (q (q (w 0x5402082c88043 0x2c08a84e503ce 0x106326808e804f 0x12671d854100d9) (w 0x2a402480410881 0x5840f3802707ce 0x4540a484e50b0a 0x53c005801504fa)) (q (w 0x46c6028938804f 0x684590866900da 0x30405981d5021e 0x84038824513a6) (w 0x54c09180d907c6 0x9f408c85ed03ce 0x860058161002a 0xfac02482a7153d))) (q (q (w 0x43c59086690a22 0x1c405c80c103aa 0x58408c815304fa 0x54010800b03ce) (w 0x12408980608083 0x10405483e9009e 0x45427281610042 0x48c005801504fa)) (q (w 0x52c1224021804e 0x2ffc60285828083 0xfc1d686690cd6 0x12142438a3f0bb2) (w 0x16434f82a300da 0x89c0de82910212 0x1040d088d907da 0x1a9c01680970382)))) (q (q (q (w 0x48c005801504fa 0x10b2016c021004e 0x2c1c3812b0136 0x166c1bf89e0807f) (w 0x38ec113849b0546 0x2f4414982a504d6 0x9c05b8063007e 0x84353802d0042)) (q (w 0x16842c240218016 0x10411084e50bf6 0xa42013c00b029e 0x2c00481f300ce) (w 0x2412080268013 0x3dc430a8879150e 0x9f40108f21196a 0x1d4a004c00b002a))) (q (q (w 0x1464080853d0a5a 0x104c64386770526 0x158406285d90baa 0xafc24f827d0cc2) (w 0x12f4128836b03be 0x37411184c519ca 0x5400481a50386 0x19d459f40218016)) (q (w 0x13c0d0840f1a86 0x840938060804f 0x13c672802702ce 0x6d400784c5017a) (w 0x5240ef822304fa 0x94417e836b057e 0x6940e180dd00c6 0x3e00580150012)))))) (q (q (q (q (q (w 0x6401a80930185 0x7cc1f38c871486 0x50c3f082508043 0x6940e182bf001e) (w 0xe52007c0150012 0xa4c1b58f690e0e 0x32c57281750546 0x48c24f80bb0512)) (q (w 0xbc32340278446 0x1e144b58a4102fe 0x35424386350f1e 0x7f45ef806908da) (w 0xa42f185eb0ce2 0x1c222862d096a 0xb600585c70526 0x3824083832901dd))) (q (q (w 0x13c2638d570066 0x19c4061860e805f 0x884017862d005a 0x2ec05f81130256) (w 0x6942d081c70c46 0x9c01080c10246 0x24111827d001e 0x272010c0150016)) (q (w 0x1c010814d097e 0x3c09180c1004e 0x5413e80090446 0x2fc40b40078016) (w 0x19840038f211d86 0x1e00a80090176 0x1c0f88025053d 0x5bc79040078016)))) (q (q (q (w 0x25c41a440098302 0x86a005c29b1e02 0xb1a007c2591906 0x6e200ac25b1906) (w 0x24e41be88f110b6 0x25c400587b50d82 0x1c141cb8b4115de 0x16cc03f86650656)) (q (w 0x2ac6f287850536 0x224010c8790dba 0x962d78b4106d6 0x124420987bd0a79) (w 0x2e1c7dc855d0926 0x2e5436084f51126 0x1cc3e5807f00f2 0x16bc0128847112a))) (q (q (w 0x502012c7bb0e82 0x1a4c02380278da2 0xe5c780837d06f2 0x20f441581d71682) (w 0x1b7401288251072 0x17cc6f288790e0a 0xb60218902804b 0xdac016808912e1)) (q (w 0xa6c5a086650156 0x21e436e8de50f0a 0x19b40298b94805f 0x226c7fa8b030502) (w 0xbc44c8ce700a2 0x37943c2877f1526 0x104c23f8832805f 0xba019c48708e2))))) (q (q (q (q (w 0xcac1864025804a 0x94003402f856a 0x377c2ca8686804b 0xe2c1968047002a) (w 0x75c2dd802f1e02 0x6444128839107a 0x1dfc4ed815b0be6 0x1b746f287850e0a)) (q (w 0x1c3b5869d10f2 0xf0c5ad8bfa806b 0x75c3368ff51606 0x64441e883f143a) (w 0x37945498785006a 0x56c13c80070efe 0x9c3494025804a 0xcb40078f00804f))) (q (q (w 0x3e14d8b4112f6 0x179c04280e70505 0xfdc2db822d0352 0x19b443c876d1d6a) (w 0x1e4013403583ae 0x3c042d98259006a 0x2d044bd80ab065a 0x37943c287050536)) (q (w 0x9e0eb88790dba 0x86a01ac1d715dd 0x1a6c5ca403f8daa 0x8dc2814041800e) (w 0xe5c1bc80148093 0x23dc5a080f30042 0x379438285f310ca 0xdf414d803e8043)))) (q (q (q (w 0x17cc0558b4110ea 0x24e407088790dba 0x8400381d70246 0x1c01285af00f2) (w 0x75c017800e8043 0x844128839107a 0x1b746f287050be6 0x1c3b5869d10f2)) (q (w 0x224c1268b868043 0x2e5456e86c109ea 0x1eec3a080211056 0x9409185af000e) (w 0xcac18588728043 0x25ec6e0829b072e 0x14e43288f7007f 0x1cd44d3878501ad))) (q (q (w 0x3794382805280b3 0x1c00e88790dba 0x9a029c1231272 0x29c02981d7005e) (w 0x1a7401281231272 0x1c010876b0f2a 0x2c0c0198ff4804f 0x28740eb866d0786)) (q (w 0x1e14013883d107e 0x8443c8a871bca 0xb9c4394027800e 0x2d0414d82810b9e) (w 0x3794382805112f6 0x1dac5538e090dbe 0x226444a884719ce 0x20ac49c801d014e)))))))) (q (q (q (q (q (q (q (w 0x48c3b58795004e 0x7600380250042 0x13c1e088d7007d 0x24e43d080d501c2) (w 0x3794382808500fe 0x382436f80ab12d6 0x1dd40db81b88043 0x10ec067860c804f)) (q (w 0x163473b8cb0805f 0x9c38e88750956 0x1b7c3c280ab0b66 0x3794196832b0e8e) (w 0x19945a087bb1c12 0x1a019c07f0536 0x2b4321403f972a 0x6e40078875060e))) (q (q (w 0x1874196832b0cf6 0x19945a0870d0dbe 0x1714704802101e6 0x74042885511ae) (w 0xec2010c0070be6 0x17146e0829b06fa 0x1e140038833104a 0x746f28e090e1a)) (q (w 0x3a7407940218042 0x742e2808510aa 0x3ca028c021000e 0x74029c5c519e6) (w 0x1c02888250042 0x14600e88d90043 0x13c003846f0065 0x7401085c500a2)))) (q (q (q (w 0x296c53a88368067 0x1461f187b10a32 0x1c3447f89150515 0x10d401980071c12) (w 0xc1c23440618042 0x19941bc867b001e 0x1b7c38680f31b82 0x20d403088371c12)) (q (w 0x842e2800700a2 0xcc00e8839104a 0x209402940218be6 0x1c0198021003a) (w 0x2032019c03f0043 0x3c6401fc0410226 0x1060038e090e1a 0x3e2c28d80a10a79))) (q (q (w 0x296c25383f90922 0x1044498fb90aba 0x1d0423788951056 0xcc3d8804f0f76) (w 0x17cc01082d7003a 0x25ec0218b408067 0x1e14704870d0536 0x211c2e280419bca)) (q (w 0x7400380331136 0x214003401d8042 0xce0b682668043 0xbc09782731889) (w 0x1460bc8109019e 0x44c14f81f50485 0x2d0440a832906d6 0x1c340428f190cca))))) (q (q (q (q (w 0x14400e80071c12 0xdac0198e2c80a3 0x1f1c00380851682 0xcf40f5829e8067) (w 0xce019801c80a7 0x235403f80950959 0x379414d801f08aa 0x1b7c05587bb134e)) (q (w 0x144019804f1c12 0x17142f98007060a 0x1714131401f803a 0xa6c4198f79104a) (w 0x10fa00fc007003e 0x67465483451fca 0xb340c38269018e 0xce16f8efd0532))) (q (q (w 0xca028caf70c3d 0x1c00f823b0b5e 0x38c49c4033803a 0x4bc36981230d22) (w 0x2bbc11082590282 0x234c0e7807900fe 0xca41b58085053e 0x17cc3328b410536)) (q (w 0x1c70486df0156 0x239a019c033003a 0x3eec6a285e707fa 0x20947bc8b41176e) (w 0x7c41e88331072 0x7e00380330536 0x19945a087850085 0xa6c46e80339bca)))) (q (q (q (w 0x1c2e2808510aa 0x196438d4061803e 0x173c4738af716a6 0x168c22a8aa70926) (w 0x1dac3328b4112ca 0x235c42a88dd1bca 0x18414d808511b6 0x3952030c01f000e)) (q (w 0x20cc41f80070536 0x2dfa00fc01f00c2 0x269c211862100a2 0x2bdc1c940518f76) (w 0xc14a82970c42 0x3d52001c7050eae 0x22ea030c5b70b72 0x19fc1638f770dae))) (q (q (w 0x23a44ca81e10c36 0xa6c173804306fa 0x382436f86651682 0x1c6f2878500c2) (w 0x394c092812e8087 0x3c04110822500c6 0xca41b5829f039e 0x1c3328b411e32)) (q (w 0x382436f870d00d6 0x94a00ec01d003e 0x7e0038437059e 0x19e00384590039) (w 0x13a2036c33f053d 0x572038c1130dca 0x7f40ee84bb0032 0x32d421b818106be)))))) (q (q (q (q (q (w 0x16c41f78ec31e42 0x6603884350852 0x747908cb500ce 0x1b04035801e80e3) (w 0x44c03885af004a 0x7e033801d1e42 0x1c6063814b0265 0x2fc33b85ed1a91)) (q (w 0xac409e81350af2 0x168431f86450cae 0xac33985da80eb 0x1e540c082d900ea) (w 0x129c36583c30ed6 0x2fb42a1402b84f2 0x12ca03ac7bb0e82 0x48c01585b10072))) (q (q (w 0x1b2c28c83c300ea 0x19c0ad80eb1962 0x129c7618f21196a 0x1c3dd87471ede) (w 0xae00f801d04f2 0x17c09280cd0011 0x5640488f270046 0x1ac029833f00da)) (q (w 0x3c8465a80670056 0x1d2004c01d1d86 0xe32011c6cb0786 0xae2ac855300be) (w 0x9407581230045 0x129c004806702b6 0x7413c801f1ede 0x5640158e52803f)))) (q (q (q (w 0x7c035833f00da 0x32d40048067000e 0x2600e8ec31e42 0x72c10883f11045) (w 0x352200fc1130146 0x27c363826d040e 0x1c40ff864a8047 0xb6c1e18b8d0bbe)) (q (w 0x104c5e98d1f121e 0x7c3938b59006e 0x7413c80110302 0x1c0048839104a) (w 0x186c01785e30226 0x1e143648b6f0c26 0x3eec41f8735134e 0x9e472a87bb1bca))) (q (q (w 0x747618f21196a 0x7e00380090536 0x24341f882bd0879 0xfac31f864509ce) (w 0x101c2ef85a10786 0x1d1c39a84a703ee 0xae3b587950f76 0x27c422805f0551)) (q (w 0x60400380230a46 0x345c7c5402f8022 0x168432282bd026e 0x129c412801102ae) (w 0x1dac3ca8009106e 0xba02fc01d04f2 0x70c0e083430076 0x20e441280110056))))) (q (q (q (q (w 0x20dc7618f21196a 0x178c03e808300be 0x7c14d82791f76 0x1c0ad88331ef2) (w 0xae004801d032a 0x8c1de80310f11 0x264347826d00d2 0x17c0158037013e)) (q (w 0x3b0c7908cb50302 0x20c03e815b032a 0x7400f8fbb0bc6 0x24419829b1ef2) (w 0x99c0e4401f800e 0x14c58982390482 0x1c14d8ec31e42 0x3de400e801f0047))) (q (q (w 0x2614193401f8012 0x440918113106e 0x7a40ce401184f2 0x5640e7866d107e) (w 0x20f42d7833f00da 0x32d2015c0250012 0x6600e8f210032 0x1b242cc861b0355)) (q (w 0x2f7423e402f8c66 0x13401784870b2e 0x345c57a853f0826 0x1d1c14d88390be6) (w 0x1e143dd89a70e82 0x129c23780071bca 0x9e40048019106e 0x108429e402f803a)))) (q (q (q (w 0x3b42c984f7026e 0xf0c2818b3501ca 0x16c441f80390966 0x32d4412815b005e) (w 0x1eec3a08747032a 0x6441b84a7000e 0xbe00e82790012 0x165c29f80a50e75)) (q (w 0x129c01780231a2e 0x66c4128019106e 0x1eec3a087470012 0x7c237801d04f2) (w 0x2fec008802a8033 0x747618f2104f2 0x1cea008c0190012 0x3e5c043859301ca))) (q (q (w 0x90402388370036 0x9401a81230226 0x66c790882502b6 0x1eec3a087470536) (w 0x20f400e8279000e 0x4423780090032 0x15642a98eae803f 0x60419f806d02b2)) (q (w 0x1ac7618f21196a 0x1c00c8011003e 0x1a02004c009003a 0x1f8a008c56f06fe) (w 0x664bd832f1e32 0xb4200ec3cd0091 0x8412f401f886a 0x1470440238012))))))) (q (q (q (q (q (q (w 0x1fd41f0888e804b 0xae003829b0042 0x20946f2800307c1 0x1f94419882b1072) (w 0xae0038ec30056 0x1f6c00188fd00a1 0x8c41288390fca 0x2412f80071bca)) (q (w 0x2512001cec30056 0x7b4272402b8a3e 0x10bc06381b103fa 0x6740d282331226) (w 0x242d582dd00ee 0xed42f689cc805f 0x694063810509ca 0x16ac16e822f0b56))) (q (q (w 0xd646c80028063 0xa6c2a687e70065 0xce02785c5129e 0x1c004832f05a9) (w 0x13c0198064806f 0xce0038009112e 0xee3f287c11055 0x97c01a8c050066)) (q (w 0x1c004800308de 0x200430a80f28067 0x12600380370fce 0x186c03f8079125d) (w 0x3ee405a83f90a36 0x1f9c3fc8a5b01e6 0xde00380370ff6 0xdc3f6818b1125)))) (q (q (q (w 0x301402785c5170a 0x11bc12f80350066 0x10a019c0090006 0x2ac01d804900f2) (w 0x13c0198e090dbe 0x11bc12f8007006a 0xce2e280090006 0xfec00c81231239)) (q (w 0x10d458f80070516 0xaa00cc0031a6a 0x2c7c00c87ed090e 0x3bf44ac8c05009e) (w 0x97c21a84370306 0x66001800908de 0x1f9441581031079 0x3bf44ac8c050032))) (q (q (w 0x11bc12f84350306 0x1c00184370012 0x5ec4ad40198066 0xd141f2842908fe) (w 0xacc4368cf501f6 0x24237825f097e 0x94024402b886e 0x12a01ac009000e)) (q (w 0x6e43cd85e510de 0xcc41be8af71eaa 0x19943ed8b410f0a 0x226444d86151bca) (w 0xd442388950fda 0xac0278c050076 0x97c00380190f3a 0xcc004800308de))))) (q (q (q (q (w 0x1f0401287fe8033 0x21ca015c009000e 0x1e4198837d03a6 0x2d0405a86df00fe) (w 0x224c70487db0cca 0x211c44a87ed1132 0xae003829b0056 0x3694070832d10e5)) (q (w 0x42c52d403585ce 0x18405580350fda 0x35cc3c286df00fe 0x379470486651682) (w 0xc237825f0056 0xec003829b0012 0xc237825f000e 0x3b0c00c80330012))) (q (q (w 0x21400288da8007 0x1600380091c12 0x3bf200cc01d000d 0x10dc21a801f12b2) (w 0x240128006803b 0x963888efc803f 0xae3b7891900b1 0x1ce2019c5730595)) (q (w 0x2d5c25f80b10406 0x3a01ac0090006 0xde36e87050656 0x1e8448d87051e31) (w 0x44c5ca8063000e 0x245c2802f0246 0xbe01a804f000e 0xee02780eb0009)))) (q (q (q (w 0xbc01a8007172a 0x396416386d88087 0x1f443786d715ee 0x17942f387650ece) (w 0x38bc14d8d250b52 0x20f441981d70056 0x10c41288391056 0x2401a804f005e)) (q (w 0xae00385350be6 0xbe07584ef0d35 0xd62b7870b1e31 0x1c027802f007e) (w 0x10d42408487003a 0x44c34d401d8056 0x7401a8805005f 0x10d40038481090e))) (q (q (w 0x3d477e401d8056 0x240a380031392 0x2400e8231056e 0x140be8196803b) (w 0x1c5ca8007010a 0xec083400586ae 0xd60138dc08057 0x21e433281d7006d)) (q (w 0x3bf201bc83d1bca 0x242d587290566 0x2ac38c80268077 0x1b7428e851b00c2) (w 0xcb4195878508aa 0x2d046f28879023a 0xfe2e2829b0cca 0xc40278b85000e)))))) (q (q (q (q (q (w 0xc600482dd0076 0x22ec0f086d7058d 0xb9c1be807900b6 0x2d0436e84930922) (w 0x3ee452d829b0cca 0x224c2ae8de510f2 0x1c0188847112a 0x13c5c285c50be6)) (q (w 0x7400482dd0076 0x293c1cd80268063 0x2ac007830b03ae 0x1b74196832b00c2) (w 0x2d0435087050f0a 0x1eec6f288790cca 0x92007c0070be6 0x48c526836b038a))) (q (q (w 0x3ee402a84871682 0x1400788930aba 0x2400e80030a5e 0xaa002c0070062) (w 0x3e0028031003a 0x2194478839b0069 0x1e14196832b11ee 0xb5400f86a10e0a)) (q (w 0x2407587bb1bca 0x128457a4025800e 0x146c03f807916ce 0x3ee452d84930922) (w 0x9442388951126 0x14027800f08de 0x1c018801d0be6 0x20e401b882a800b)))) (q (q (q (w 0x1c0188005104a 0x8c1ab40058be6 0x24002825f08de 0x130c4054005803a) (w 0x3c82007c0090006 0x1200ec005005e 0x22c400540258322 0x4f40b5822103ba)) (q (w 0x7f401e8121026a 0xef408980070272 0x2e145fd80030066 0x30dc2aa400b8012) (w 0x1bc4377849f135a 0x3a9400540278626 0xc01382b100e2 0x44c003883d03ae))) (q (q (w 0x2e0048b8517f6 0x1b543b886df0435 0x6b434a82551c5e 0x2c06a80e50f12) (w 0x17cc14d807d0106 0x75c41282790302 0x1c0ad8b85107a 0x147908033077a)) (q (w 0x7479180030012 0x2e0128005196a 0x38bc04180e50359 0x6600480070032) (w 0xcac1c580150d0d 0x3941814015865a 0x11c00c80150622 0x1c0eb82791e02))))) (q (q (q (q (w 0x1a744e78aa70dba 0x1dfc3b5887913b6 0x22c2f9800b1a2e 0x2094002815b196a) (w 0x945c2883d1072 0x3d4150400b8012 0x56001800901e2 0x5dc19088b3041d)) (q (w 0x66406780c7002a 0x2c0018009028e 0x24b2002c0051e42 0x2e08980090e5e) (w 0x23747168ec70d01 0x1c00187510042 0x283401f8e2c802b 0x382403f82d304fe))) (q (q (w 0x5402780eb010a 0x1c8a00cc0070012 0xb4c1ea827f0262 0x1fc36580610156) (w 0x11409d87850dba 0x382428e851b065a 0xb5449c8de510f2 0x14d400480851b0a)) (q (w 0x1c08981550b8a 0x13c00481130e8a 0x15ea005c0190016 0x3ec46581a308b6) (w 0x2d5c25f80b110da 0x6600486170006 0x7c38283771b81 0x6402780eb1bca)))) (q (q (q (w 0x6600580070f3a 0x7c43280411205 0x1c00c81130e8a 0x2e002800b0012) (w 0x1c03980f90f95 0x21444780030012 0x226c0038011101a 0x16c2f388e68023)) (q (w 0x25943c284931eaa 0xa6c30a84dd1bca 0x1444d8895108e 0x440048899000e) (w 0x16a005c0050016 0x146c0308e430536 0xcb4195878507f2 0xb546f28d451eee))) (q (q (w 0x1c0048015009e 0x460058ce5000a 0x1a043e9836b1c2d 0x235446e8857053a) (w 0xa40428ffd02da 0x14bc3a8800f1316 0x3e00380090006 0x351447984491605)) (q (w 0x1cac02e839b0b4e 0xdf457b81b90ece 0x2ac169827f141a 0x1a8403f807900c2) (w 0x1d5c3c289cf0dba 0x214196832b1526 0x1dac43c87bb1c12 0x3ac16a877f1bca))))))))) (q (q (q (q (q (w 0x1714004800f009e 0x2c0088005000e 0x75c06d801e801f 0x1fc03080ab005a) (w 0xcb419587850dba 0x19945a08de510f2 0x1400780070536 0x226c4238040801f)) (q (w 0x462e28007000a 0x157430a806f0d01 0x225442380090536 0x226c44c80071126) (w 0x14005800f0022 0x20e441280f68017 0x20fc4158009000e 0x8c005c0050016))) (q (q (w 0x1c1108c2c801f 0x8fa008c36b039e 0x4413781230556 0xcfc0368abd0002) (w 0x240a380031392 0x2c0078839104a 0x194a005c1910003 0x1c9c07d8657098a)) (q (w 0x165421b8a4316a6 0x247fa84871ef2 0x3dc40058de50f0a 0x3e0038001000a) (w 0xdac1c584f90265 0x3c042ca8221043a 0x1c6f287851fea 0x3c79281d70023)))) (q (q (q (w 0x1a747b88f210226 0x56c43c86dd0ed6 0x3e00280070002 0xe40e882410021) (w 0x3de4249837d1796 0x3fd410e8f5505da 0x32d42e28cf30432 0x3dc46f28785104a)) (q (w 0x21e436e876b0d3a 0x3c68b8005000e 0x56005800102b6 0x904116801b05c1) (w 0x3dc40088f010246 0x21e436e876b0d3a 0x75c002800104f2 0x3dbc00a8f25000e))) (q (q (w 0x2c4128839001e 0xa3a005c00102b6 0x994057400f8012 0x1c12482af0496) (w 0x4600481990006 0xcec00780570419 0x66430880031246 0x3c8400280070016)) (q (w 0xe0008cb50012 0xc04282390021 0x3c8465a800b04be 0x2400380010302) (w 0xe1d48001800a 0x2002c00d0001 0xe8c0004007874e 0x2e00980008013))))) (q (q (q (w 0x2006c0170001 0x213c000400f874a 0x4e46180008023 0x3f200accb90001) (w 0x2400180010dd6 0x3ac5578938802f 0x1bac44680171172 0x15540918113002a)) (q (w 0xc00480011062 0x169a001c007001e 0xb8c34b8767079e 0x2a4c254807b0102) (w 0x1eec3bf87470e82 0xb0400b88cd1172 0x20c400188bd002a 0x4400085c5116a))) (q (q (w 0x155c18e8d448007 0x142aa89c50226 0x3c000800b001a 0x21fc17a4005800e) (w 0x3a40bf81690b22 0x9e45db8d451c8e 0x1445e841b0f16 0x1a844d3807b0102)) (q (w 0x232445a848d0f76 0xb0446688310006 0x40098011002a 0xc55b80008007) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h7 h31 h32 h48 h55 h56 h59 h61 h62 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u60 := (R u124 Z3071 124)
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3935,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z971 18),(R u98 Z1827 98),Z2732⟩,⟨⟨(R u7 Z318 7),Z4027,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u7 Z1141 7),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R Z560 u79 79),Z4148,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u82 Z1334 82),(R Z2195 u59 59),Z3596⟩,⟨Z777,Z1532,(R u63 (R u48 Z2390 48) 63),Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,Z1872,(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z405,Z4052,Z405,Z405⟩,(R u56 (R u32 Z1200 32) 56),Z2065,Z3337⟩,⟨Z617,(R (R Z1390 u95 95) u123 123),(R u48 Z2236 48),Z3649⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 (R u1 Z1669 1) 34),Z2488,Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3978 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1059,Z1901,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,Z2103,Z3488⟩,⟨Z652,(R u124 Z1436 124),(R Z2300 u61 61),Z3718⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2586 82) 98),Z3896⟩⟩,⟨⟨⟨Z276,Z4002,Z276,Z276⟩,(R u18 Z1089 18),(R u98 Z1942 98),(R u124 Z2995 124)⟩,⟨⟨Z524,Z4114,Z524,Z524⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3553⟩,⟨Z704,(R (R Z1495 u95 95) u125 125),(R u62 Z2335 62),Z3764⟩,⟨Z941,Z1782,(R (R Z2646 u119 119) u123 123),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z984 18),(R u98 Z1837 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u7 Z323 7),Z4034,(R u7 Z323 7),(R u7 Z323 7)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2013 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z565,Z1344,Z2205,Z3617⟩,⟨(R u32 Z783 32),(R u32 Z1617 32),(R u63 Z2398 63),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3963 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z1880,(R u56 Z2872 56)⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1230 u96 96) u120 120),Z2077,Z3385⟩,⟨Z628,Z1394,Z2253,Z3665⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1695 65) 98),Z2513,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3984,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1069,(R u34 Z1906 34),Z2947⟩,⟨⟨Z489,Z4092,Z489,Z489⟩,Z1265,Z2114,Z3495⟩,⟨Z664,Z1453,Z2320,Z3724⟩,⟨(R u82 Z912 82),Z1754,Z2598,Z3900⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,(R u82 Z1109 82),(R u98 Z1949 98),(R u128 (R u124 Z3109 124) 128)⟩,⟨⟨Z530,Z4119,Z530,Z530⟩,(R u18 Z1302 18),(R u98 Z2157 98),Z3572⟩,⟨Z715,(R (R Z1499 u95 95) u125 125),(R u48 Z2342 48),Z3784⟩,⟨Z951,Z1792,(R Z2671 u60 60),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),Z1850,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z395,Z4039,Z395,Z395⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u56 (R u48 Z2025 48) 56),Z3321⟩,⟨Z597,(R (R Z1366 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u48 Z2446 48),Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3968 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,Z1887,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2089,Z3445⟩,⟨Z633,(R u32 Z1406 32),(R u124 Z2265 124),Z3682⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1731 98),Z2539,Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3991,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1074,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z509 u66 66),Z4098,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1273,(R u34 Z2119 34),Z3517⟩,⟨(R Z668 u79 79),(R (R Z1470 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨Z922,Z1765,(R (R Z2619 u55 55) u59 59),Z3905⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4017,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u82 Z1119 82),Z1959,(R u128 (R u124 Z3114 124) 128)⟩,⟨⟨Z541,Z4127,Z541,Z541⟩,(R u82 Z1319 82),Z2166,Z3578⟩,⟨Z719,(R u62 (R u32 Z1504 32) 62),Z2362,Z3792⟩,⟨Z961,Z1799,(R Z2696 u120 120),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3951,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1009 82),Z1860,(R u62 Z2762 62)⟩,⟨⟨(R Z401 u71 71),Z4044,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u32 Z1190 32),Z2044,Z3328⟩,⟨Z613,Z1375,Z2223,Z3639⟩,⟨(R u48 (R u32 Z796 32) 48),Z1659,(R (R u48 Z2456 48) u64 64),Z3848⟩⟩,⟨⟨⟨Z176,(R Z3973 u79 79),Z176,Z176⟩,Z1052,Z1894,Z2921⟩,⟨⟨(R u65 Z443 65),Z4082,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1247,Z2096,Z3460⟩,⟨Z640,(R u124 Z1424 124),Z2285,Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3884⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3995,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),(R u98 Z1932 98),(R u62 Z2971 62)⟩,⟨⟨Z517,Z4107,Z517,Z517⟩,Z1282,(R u34 Z2131 34),Z3536⟩,⟨Z694,Z1479,(R u48 Z2330 48),Z3759⟩,⟨Z936,Z1778,Z2636,Z3910⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4022,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1129,(R Z1979 u55 55),(R u62 Z3194 62)⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,(R u82 Z1328 82),Z2179,Z3589⟩,⟨Z723,(R u62 (R u32 Z1513 32) 62),(R (R Z2379 u112 112) u126 126),Z3801⟩,⟨Z966,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3937,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z972 18),(R u98 Z1828 98),Z2733⟩,⟨⟨(R u7 Z319 7),Z4028,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R Z561 u79 79),Z4153,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1337,(R Z2196 u59 59),Z3613⟩,⟨Z778,Z1534,(R u63 (R u48 Z2392 48) 63),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3958,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,Z1874,(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,(R u56 (R u32 Z1202 32) 56),Z2067,Z3339⟩,⟨Z618,(R Z1391 u123 123),(R u48 Z2241 48),Z3651⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 (R u65 Z1689 65) 98),Z2499,Z3868⟩⟩,⟨⟨⟨Z194,Z3981,Z194,Z194⟩,Z1063,Z1903,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4089,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1260,Z2106,Z3489⟩,⟨Z653,(R u124 Z1440 124),(R Z2302 u61 61),Z3719⟩,⟨(R u82 Z907 82),Z1746,(R u98 (R u82 Z2587 82) 98),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z277,Z4003,Z277,Z277⟩,(R u18 Z1094 18),(R u98 Z1943 98),(R u124 Z3007 124)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3559⟩,⟨Z707,(R (R Z1496 u95 95) u125 125),(R u62 Z2337 62),Z3765⟩,⟨Z948,Z1789,Z2647,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),(R u98 Z1838 98),(R Z2749 u119 119)⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,(R (R Z1178 u71 71) u119 119),(R u48 Z2016 48),Z3317⟩,⟨Z575,Z1349,Z2211,Z3618⟩,⟨(R u48 Z784 48),(R u32 Z1618 32),(R u63 Z2399 63),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3964 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,Z1881,(R u56 Z2875 56)⟩,⟨⟨(R u1 Z423 1),Z4058,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1232 u96 96) u120 120),Z2080,Z3397⟩,⟨Z630,(R u32 Z1395 32),(R u124 Z2257 124),Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1720 34),Z2525,Z3877⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3985,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1070,(R u34 Z1910 34),Z2948⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,Z1267,Z2115,Z3496⟩,⟨(R Z665 u79 79),Z1455,(R (R Z2323 u111 111) u125 125),Z3726⟩,⟨(R u82 Z914 82),Z1756,Z2610,Z3901⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4008,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),(R u98 Z1950 98),(R u128 (R u124 Z3110 124) 128)⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3574⟩,⟨Z716,Z1500,(R u62 (R u48 Z2343 48) 62),Z3787⟩,⟨Z952,Z1794,(R u124 Z2681 124),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3948,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1000 82),Z1852,Z2753⟩,⟨⟨Z398,Z4040,Z398,Z398⟩,Z1182,(R u56 (R u48 Z2028 48) 56),Z3323⟩,⟨Z598,(R (R Z1367 u31 31) u59 59),(R Z2220 u123 123),Z3633⟩,⟨(R u48 Z790 48),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u48 Z2448 48),Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3969 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,Z1888,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4079,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,Z2091,Z3446⟩,⟨Z634,(R u32 Z1411 32),(R u124 Z2269 124),Z3684⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1732 98),Z2541,Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3992,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1075,(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4103,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1274,(R u34 Z2122 34),Z3521⟩,⟨(R Z670 u79 79),(R (R Z1471 u31 31) u61 61),(R Z2327 u125 125),Z3741⟩,⟨Z924,Z1768,(R (R Z2620 u55 55) u59 59),Z3906⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4018,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1120 82),(R u7 Z1962 7),(R u128 (R u124 Z3115 124) 128)⟩,⟨⟨Z542,Z4128,Z542,Z542⟩,(R u82 Z1322 82),Z2170,Z3579⟩,⟨Z720,(R u62 Z1507 62),Z2364,Z3794⟩,⟨Z962,(R u34 Z1800 34),Z2700,Z3927⟩⟩⟩,⟨⟨⟨⟨Z88,Z3953,Z88,Z88⟩,(R u82 Z1011 82),Z1866,(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R Z402 u71 71),Z4045,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2058 u112 112) u120 120),Z3331⟩,⟨Z614,Z1381,(R u48 Z2224 48),Z3641⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 (R u1 Z1663 1) 34),(R (R u48 Z2458 48) u64 64),Z3849⟩⟩,⟨⟨⟨Z184,(R Z3974 u79 79),Z184,Z184⟩,Z1053,Z1898,Z2922⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,Z2097,Z3462⟩,⟨Z643,Z1428,Z2294,Z3703⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3996,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),(R u98 Z1936 98),(R u62 Z2972 62)⟩,⟨⟨Z518,Z4108,Z518,Z518⟩,Z1285,(R u34 Z2132 34),Z3538⟩,⟨Z695,Z1481,(R u48 Z2331 48),Z3761⟩,⟨Z937,Z1779,(R (R Z2641 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4023,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1130,Z1985,(R u62 Z3195 62)⟩,⟨⟨Z554,Z4143,Z554,Z554⟩,(R u82 Z1329 82),Z2185,Z3591⟩,⟨(R u7 Z729 7),(R u32 Z1514 32),(R (R Z2381 u112 112) u126 126),Z3803⟩,⟨Z967,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3940 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),(R u98 Z1829 98),Z2745⟩,⟨⟨(R u7 Z320 7),Z4029,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1156,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R Z563 u79 79),Z4155,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1341,Z2198,Z3614⟩,⟨(R u32 Z780 32),(R (R Z1548 u96 96) u126 126),(R u63 Z2394 63),Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3961 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1875,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1211,Z2070,Z3341⟩,⟨Z621,(R (R Z1392 u95 95) u123 123),(R Z2247 u60 60),Z3661⟩,⟨Z830,(R u98 (R u65 Z1692 65) 98),Z2511,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3982,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1064,Z1904,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,Z1262,Z2109,Z3491⟩,⟨Z654,(R Z1441 u96 96),Z2307,Z3721⟩,⟨(R u82 Z909 82),Z1751,Z2594,Z3898⟩⟩,⟨⟨⟨Z282,Z4005,Z282,Z282⟩,(R u82 Z1103 82),(R u98 Z1944 98),(R Z3016 u126 126)⟩,⟨⟨Z528,Z4117,Z528,Z528⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3560⟩,⟨Z710,(R (R Z1497 u95 95) u125 125),(R u62 Z2339 62),Z3773⟩,⟨Z949,Z1790,(R u56 Z2653 56),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z997 82),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u7 Z361 7),Z4037,(R u7 Z361 7),(R u7 Z361 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u56 (R u48 Z2019 48) 56),Z3318⟩,⟨Z593,(R (R Z1363 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨(R u32 Z785 32),(R u32 Z1620 32),(R u63 Z2401 63),Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3965 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z1882,(R u56 Z2878 56)⟩,⟨⟨(R u1 Z424 1),Z4059,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1233 u96 96) u120 120),Z2083,Z3424⟩,⟨Z631,(R u32 Z1399 32),Z2258,Z3671⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),Z2537,Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1071,(R u34 Z1911 34),Z2958⟩,⟨⟨Z498,Z4094,Z498,Z498⟩,Z1268,Z2116,Z3498⟩,⟨(R Z666 u79 79),Z1464,(R Z2324 u111 111),Z3733⟩,⟨(R u82 (R Z916 u66 66) 82),Z1763,(R (R Z2615 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4011,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),Z1955,(R u124 Z3111 124)⟩,⟨⟨Z532,Z4125,Z532,Z532⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3575⟩,⟨Z717,(R u32 Z1501 32),(R u48 Z2344 48),Z3789⟩,⟨Z953,Z1795,(R u124 Z2682 124),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),Z1854,(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z399,Z4042,Z399,Z399⟩,(R u32 Z1184 32),(R u56 (R u48 Z2031 48) 56),Z3325⟩,⟨Z599,Z1369,(R (R Z2221 u111 111) u123 123),Z3635⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u48 Z2450 48),Z3837⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3970 u79 79),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1048,Z1892,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4080,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1239,Z2093,Z3449⟩,⟨Z638,(R Z1418 u60 60),Z2276,Z3686⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,Z1277,(R u34 Z2125 34),Z3524⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3756⟩,⟨Z934,Z1769,Z2623,Z3907⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4020,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1121 82),(R u7 Z1965 7),(R u128 (R u124 Z3116 124) 128)⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R u82 Z1323 82),Z2172,Z3582⟩,⟨Z721,(R u62 Z1510 62),(R (R Z2376 u112 112) u126 126),Z3799⟩,⟨Z963,(R u34 Z1801 34),Z2706,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3954,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1012 82),Z1867,(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R Z403 u71 71),Z4047,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u56 Z1192 56),(R (R Z2063 u112 112) u120 120),Z3333⟩,⟨Z615,(R Z1388 u95 95),(R u48 Z2228 48),Z3642⟩,⟨Z814,(R u34 (R u1 Z1666 1) 34),(R (R u48 Z2459 48) u64 64),Z3854⟩⟩,⟨⟨⟨Z185,(R Z3975 u79 79),Z185,Z185⟩,Z1057,Z1899,Z2932⟩,⟨⟨(R u65 Z447 65),Z4084,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1251,Z2100,Z3465⟩,⟨Z650,(R u124 Z1429 124),(R Z2297 u61 61),Z3706⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3886⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3997,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1087 18),(R u98 Z1937 98),(R Z2989 u60 60)⟩,⟨⟨Z519,Z4109,Z519,Z519⟩,Z1286,(R u34 Z2134 34),Z3540⟩,⟨Z698,Z1490,(R u62 (R u48 Z2332 48) 62),Z3762⟩,⟨Z938,Z1780,(R (R Z2642 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4024,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1132 7),(R (R Z2005 u111 111) u119 119),(R u62 Z3196 62)⟩,⟨⟨Z558,Z4144,Z558,Z558⟩,(R u82 Z1331 82),(R Z2191 u59 59),Z3594⟩,⟨(R u7 Z735 7),(R u62 (R u32 Z1515 32) 62),(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨Z969,(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3941,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),(R u98 Z1836 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u7 Z322 7),Z4031,(R u7 Z322 7),(R u7 Z322 7)⟩,(R (R Z1176 u71 71) u95 95),Z2011,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R Z564 u79 79),Z4159,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1343,Z2200,Z3615⟩,⟨(R u48 Z781 48),(R (R Z1552 u96 96) u126 126),(R u63 Z2396 63),Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3962 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,Z1877,(R u56 Z2871 56)⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,Z2076,Z3384⟩,⟨Z622,(R (R Z1393 u95 95) u123 123),(R u124 Z2252 124),Z3663⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1694 65) 98),Z2512,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3983,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1065,Z1905,Z2946⟩,⟨⟨Z486,Z4091,Z486,Z486⟩,Z1264,Z2112,Z3493⟩,⟨Z663,Z1447,Z2311,Z3722⟩,⟨(R u82 Z910 82),Z1752,Z2597,Z3899⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R u128 (R u124 Z3108 124) 128)⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,(R u18 Z1299 18),(R u98 Z2154 98),Z3561⟩,⟨Z713,(R Z1498 u125 125),(R u62 (R u48 Z2341 48) 62),Z3774⟩,⟨Z950,Z1791,(R u56 Z2654 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u98 Z1840 98),(R Z2751 u125 125)⟩,⟨⟨Z379,Z4038,Z379,Z379⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u48 Z2020 48),Z3319⟩,⟨Z595,(R (R Z1364 u31 31) u59 59),(R Z2218 u111 111),Z3620⟩,⟨(R u48 Z786 48),(R u32 Z1623 32),(R u63 Z2402 63),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3967 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z1886,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4060,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1234 u96 96) u120 120),Z2086,Z3427⟩,⟨Z632,(R u32 Z1400 32),(R u124 Z2259 124),Z3680⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1730 98),Z2538,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3990,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1072,(R u34 Z1912 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z501,Z4097,Z501,Z501⟩,Z1271,Z2117,Z3505⟩,⟨(R Z667 u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z917,Z1764,(R (R Z2616 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4012,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u82 Z1115 82),Z1958,(R u124 Z3112 124)⟩,⟨⟨Z536,Z4126,Z536,Z536⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3577⟩,⟨Z718,(R u32 Z1502 32),(R u62 (R u48 Z2345 48) 62),Z3791⟩,⟨Z960,Z1796,(R u124 Z2693 124),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1008 82),Z1855,(R u56 Z2757 56)⟩,⟨⟨(R Z400 u71 71),Z4043,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u32 Z1187 32),Z2041,Z3327⟩,⟨Z612,Z1370,(R (R Z2222 u111 111) u123 123),Z3637⟩,⟨(R u48 Z795 48),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u48 Z2453 48),Z3847⟩⟩,⟨⟨⟨Z172,(R Z3971 u79 79),Z172,Z172⟩,Z1051,Z1893,Z2912⟩,⟨⟨(R u65 Z441 65),Z4081,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1242,Z2094,Z3456⟩,⟨Z639,Z1423,Z2283,Z3688⟩,⟨(R u18 Z890 18),(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3883⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3994,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z1929,Z2965⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,Z1280,(R u34 Z2128 34),Z3525⟩,⟨Z685,Z1478,Z2329,Z3758⟩,⟨Z935,Z1777,Z2630,Z3908⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4021,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1126,(R u7 Z1971 7),(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,(R u82 Z1325 82),Z2174,Z3587⟩,⟨Z722,(R u32 Z1512 32),(R (R Z2378 u112 112) u126 126),Z3800⟩,⟨Z964,(R u34 Z1802 34),Z2719,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1021,Z1868,Z2789⟩,⟨⟨(R Z404 u71 71),Z4051,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u56 (R u32 Z1197 32) 56),Z2064,Z3335⟩,⟨Z616,(R (R Z1389 u95 95) u123 123),(R u48 Z2230 48),Z3644⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 (R u1 Z1668 1) 34),(R (R u48 Z2460 48) u64 64),Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3976 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1058,Z1900,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4087,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,Z2102,Z3467⟩,⟨Z651,(R u124 Z1430 124),(R Z2299 u61 61),Z3716⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3895⟩⟩,⟨⟨⟨Z275,Z3998,Z275,Z275⟩,(R u18 Z1088 18),(R u98 Z1938 98),(R u124 Z2994 124)⟩,⟨⟨Z522,Z4111,Z522,Z522⟩,Z1288,(R u98 Z2145 98),Z3543⟩,⟨Z701,(R Z1494 u95 95),(R u48 Z2333 48),Z3763⟩,⟨Z940,Z1781,(R (R Z2645 u119 119) u123 123),Z3913⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4026,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u7 Z1135 7),(R (R Z2006 u71 71) u111 111),(R u62 Z3197 62)⟩,⟨⟨(R Z559 u79 79),Z4147,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1332 82),(R Z2193 u59 59),Z3595⟩,⟨(R Z747 u31 31),(R u62 (R u32 Z1516 32) 62),(R u63 (R u48 Z2388 48) 63),Z3808⟩,⟨Z970,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
