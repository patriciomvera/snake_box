import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (lf 2113546) (lf 14564352199) (lf 2113546) (lf 2113546)) (node (lf 12081004712) (lf 196819561496646) (lf 12081004712) (lf 12081004712)) (node (lf 1466419) (lf 14020102025498824900668) (lf 1466419) (lf 1466419)) (node (lf 120410416455883) (lf 3514795) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 13624500363) (lf 121510733439131) (lf 13624500363) (lf 13624500363)) (node (lf 58827831894059) (lf 130307900137643) (lf 58827831894059) (lf 58827831894059)) (node (lf 170428060811302) (lf 3293443) (lf 170428060811302) (lf 170428060811302)) (node (lf 15906480331) (lf 3375481) (lf 15906480331) (lf 15906480331))) (node (node (lf 14161436819) (lf 105181121517887267174711324) (lf 14161436819) (lf 14161436819)) (node (lf 11879686315) (lf 1135037413930401964) (lf 11879686315) (lf 11879686315)) (node (lf 11658900734476825231388) (lf 3457327) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 53331750412361) (lf 119856431841296) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 121506840682651) (lf 6510338127) (lf 121506840682651) (lf 121506840682651)) (node (lf 1450033) (lf 203417436438578) (lf 1450033) (lf 1450033)) (node (lf 13893165191) (lf 3211591) (lf 13893165191) (lf 13893165191)) (node (lf 132506252353681) (lf 123155772080156) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 11208351879) (lf 14497235142) (lf 11208351879) (lf 11208351879)) (node (lf 385063) (lf 1908841) (lf 385063) (lf 385063)) (node (lf 102816485367955) (lf 16980476124) (lf 102816485367955) (lf 102816485367955)) (node (lf 981897982156300426) (lf 3457387) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 5301739535) (lf 120960977551514) (lf 5301739535) (lf 5301739535)) (node (lf 10994736874783114616842) (lf 1941613) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12416614568) (lf 3482023) (lf 12416614568) (lf 12416614568)) (node (lf 1695823) (lf 3375485) (lf 1695823) (lf 1695823))) (node (node (lf 6107144219) (lf 139103053766869) (lf 6107144219) (lf 6107144219)) (node (lf 25841409253391) (lf 13577380161132188991568) (lf 25841409253391) (lf 25841409253391)) (node (lf 1441952) (lf 3522871) (lf 1441952) (lf 1441952)) (node (lf 62128917192781) (lf 138548129792016) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 221199) (lf 778319) (lf 221199) (lf 221199)) (node (lf 11879702701) (lf 958549) (lf 11879702701) (lf 11879702701)) (node (lf 7047028807) (lf 3490127) (lf 7047028807) (lf 7047028807)) (node (lf 185823505580115) (lf 131953878499386) (lf 185823505580115) (lf 185823505580115)))) (node (node (node (lf 5033287691) (lf 15101272277) (lf 5033287691) (lf 5033287691)) (node (lf 11879653543) (lf 860201) (lf 11879653543) (lf 11879653543)) (node (lf 7852204085) (lf 8658067553) (lf 7852204085) (lf 7852204085)) (node (lf 5436448843) (lf 3375473) (lf 5436448843) (lf 5436448843))) (node (node (lf 5301985295) (lf 53332555817037) (lf 5301985295) (lf 5301985295)) (node (lf 129205167055019) (lf 68727060930637) (lf 129205167055019) (lf 129205167055019)) (node (lf 1414162721943142426) (lf 3490077) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 114912858300615) (lf 3383707) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 6107389979) (lf 123709890928797) (lf 6107389979) (lf 6107389979)) (node (lf 1360112928808026126) (lf 132507057660081) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1679561) (lf 3522875) (lf 1679561) (lf 1679561)) (node (lf 123709085573325) (lf 1687630) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 6509830161) (lf 106390194929471084095537232) (lf 6509830161) (lf 6509830161)) (node (lf 11879702673) (lf 7852597337) (lf 11879702673) (lf 11879702673)) (node (lf 14564335817) (lf 3342675) (lf 14564335817) (lf 14564335817)) (node (lf 5973385299) (lf 131955220676686) (lf 5973385299) (lf 5973385299)))) (node (node (node (lf 11476787339) (lf 12765570287955625000986) (lf 11476787339) (lf 11476787339)) (node (lf 15637881001) (lf 1925227) (lf 15637881001) (lf 15637881001)) (node (lf 16443187381) (lf 3162371) (lf 16443187381) (lf 16443187381)) (node (lf 5436448781) (lf 3391859) (lf 5436448781) (lf 5436448781))) (node (node (lf 1187857) (lf 53332555767837) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204810) (lf 132507057873101) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12550750362) (lf 3178789) (lf 12550750362) (lf 12550750362)) (node (lf 114363102445710) (lf 3506559) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 120409073868947) (lf 139103053717661) (lf 120409073868947) (lf 120409073868947)) (node (lf 96768768688294) (lf 132506722107568) (lf 96768768688294) (lf 96768768688294)) (node (lf 1630279) (lf 3178821) (lf 1630279) (lf 1630279)) (node (lf 132506252353743) (lf 1966192) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 160532187676712) (lf 123709823844560) (lf 160532187676712) (lf 160532187676712)) (node (lf 11879653521) (lf 1693423835615526968) (lf 11879653521) (lf 11879653521)) (node (lf 50033081294923) (lf 3244381) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852433429) (lf 131956428636256) (lf 7852433429) (lf 7852433429))))) (node (node (node (node (lf 1204359) (lf 1777875) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 196819561496614) (lf 1368103) (lf 1368103)) (node (lf 3959857203) (lf 14020102025498824769596) (lf 3959857203) (lf 3959857203)) (node (lf 129206509478091) (lf 3424615) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 1171471) (lf 121510733373595) (lf 1171471) (lf 1171471)) (node (lf 58827026554891) (lf 15839617226) (lf 58827026554891) (lf 58827026554891)) (node (lf 1515577) (lf 3326211) (lf 1515577) (lf 1515577)) (node (lf 14832771277) (lf 3449251) (lf 14832771277) (lf 14832771277))) (node (node (lf 1269787) (lf 123709890978005) (lf 1269787) (lf 1269787)) (node (lf 15906218155) (lf 1135039063399170220) (lf 15906218155) (lf 15906218155)) (node (lf 12349472928) (lf 3522863) (lf 12349472928) (lf 12349472928)) (node (lf 62128917192783) (lf 123154966773776) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 121506572230797) (lf 794719) (lf 121506572230797) (lf 121506572230797)) (node (lf 26941189365777) (lf 203416228479026) (lf 26941189365777) (lf 26941189365777)) (node (lf 1646665) (lf 3342663) (lf 1646665) (lf 1646665)) (node (lf 8265082710607389065360) (lf 131951865233436) (lf 8265082710607389065360) (lf 8265082710607389065360)))) (node (node (node (lf 110510650499207) (lf 1777753) (lf 110510650499207) (lf 110510650499207)) (node (lf 96218610196615) (lf 925801) (lf 96218610196615) (lf 96218610196615)) (node (lf 12081062034) (lf 25636634718) (lf 12081062034) (lf 12081062034)) (node (lf 1053955576194228362) (lf 3506539) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 43433863553039) (lf 120410617757850) (lf 43433863553039) (lf 43433863553039)) (node (lf 102816082665643) (lf 68727060930667) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531963) (lf 3514795) (lf 1531963) (lf 1531963)) (node (lf 44535523139599) (lf 3391869) (lf 44535523139599) (lf 44535523139599))) (node (node (lf 50031738724379) (lf 139103053766861) (lf 50031738724379) (lf 50031738724379)) (node (lf 1360113478899417126) (lf 13577380161132188991536) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 12349472928) (lf 3359035) (lf 12349472928) (lf 12349472928)) (node (lf 62128917192777) (lf 1277980) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1288081172622163982) (lf 1843297) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 132503030849709) (lf 139104664330421) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973352521) (lf 3539279) (lf 5973352521) (lf 5973352521)) (node (lf 14698586323) (lf 119860592590926) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 2885902347) (lf 15101272265) (lf 2885902347) (lf 2885902347)) (node (lf 15637749927) (lf 7584161865) (lf 15637749927) (lf 15637749927)) (node (lf 7852236853) (lf 1056881) (lf 7852236853) (lf 7852236853)) (node (lf 6241755211) (lf 3457393) (lf 6241755211) (lf 6241755211))) (node (node (lf 113811198713999) (lf 68725987057755) (lf 113811198713999) (lf 113811198713999)) (node (lf 129205167022219) (lf 68727060930605) (lf 129205167022219) (lf 129205167022219)) (node (lf 102816351084699) (lf 3473695) (lf 102816351084699) (lf 102816351084699)) (node (lf 113813078204559) (lf 3408255) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 102814874558611) (lf 139103322218701) (lf 102814874558611) (lf 102814874558611)) (node (lf 97318524510375) (lf 132506990739664) (lf 97318524510375) (lf 97318524510375)) (node (lf 1745097) (lf 3178813) (lf 1745097) (lf 1745097)) (node (lf 132505178595533) (lf 1785946) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 10805813393) (lf 106390194929471084095537184) (lf 10805813393) (lf 10805813393)) (node (lf 16174686383) (lf 1693423836420964440) (lf 16174686383) (lf 16174686383)) (node (lf 15638077641) (lf 3391835) (lf 15638077641) (lf 15638077641)) (node (lf 6241820755) (lf 138552290541646) (lf 6241820755) (lf 6241820755)))) (node (node (node (lf 13624270987) (lf 12765570287955624935450) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 1630362445917470794) (lf 1400875) (lf 1400875)) (node (lf 3825623079) (lf 3187075) (lf 3825623079) (lf 3825623079)) (node (lf 7315628109) (lf 3424627) (lf 7315628109) (lf 7315628109))) (node (node (lf 7674566190327676371080) (lf 68725987057741) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288703019) (lf 139104127639757) (lf 3288703019) (lf 3288703019)) (node (lf 68723570860085) (lf 3309861) (lf 68723570860085) (lf 68723570860085)) (node (lf 113813011087502) (lf 3539327) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 981870491076804746) (lf 139103053652125) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96768768688270) (lf 6644457523) (lf 96768768688270) (lf 96768768688270)) (node (lf 179225630408775) (lf 3195205) (lf 179225630408775) (lf 179225630408775)) (node (lf 132505178595473) (lf 2064508) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 1417385) (lf 123709823844512) (lf 1417385) (lf 1417385)) (node (lf 16174686377) (lf 2072701) (lf 16174686377) (lf 16174686377)) (node (lf 58829979639883) (lf 3318163) (lf 58829979639883) (lf 58829979639883)) (node (lf 14832804051) (lf 138553498501216) (lf 14832804051) (lf 14832804051))))) (node (node (node (node (lf 1204363) (lf 1777863) (lf 1204363) (lf 1204363)) (node (lf 3154452519) (lf 196819561267238) (lf 3154452519) (lf 3154452519)) (node (lf 434227) (lf 16980541676) (lf 434227) (lf 434227)) (node (lf 129207314784459) (lf 3457383) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 1140973579) (lf 120960977617098) (lf 1140973579) (lf 1140973579)) (node (lf 58827831861259) (lf 15839617194) (lf 58827831861259) (lf 58827831861259)) (node (lf 466997) (lf 3350935) (lf 466997) (lf 466997)) (node (lf 15906513101) (lf 3187075) (lf 15906513101) (lf 15906513101))) (node (node (lf 1946378251) (lf 123709890977997) (lf 1946378251) (lf 1946378251)) (node (lf 15906250925) (lf 1974385) (lf 15906250925) (lf 15906250925)) (node (lf 1507504) (lf 3424567) (lf 1507504) (lf 1507504)) (node (lf 53331750412305) (lf 128652524994576) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 270363) (lf 6376087631) (lf 270363) (lf 270363)) (node (lf 62125695688745) (lf 2007157) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436416071) (lf 3342667) (lf 5436416071) (lf 5436416071)) (node (lf 1728595) (lf 119859250413626) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1006739467) (lf 6510288981) (lf 1006739467) (lf 1006739467)) (node (lf 11275657350) (lf 7584161833) (lf 11275657350) (lf 11275657350)) (node (lf 1482805) (lf 1056893) (lf 1482805) (lf 1482805)) (node (lf 1053962173263995018) (lf 3244397) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 3154239499) (lf 1810525) (lf 3154239499) (lf 3154239499)) (node (lf 129204361732267) (lf 68726792478797) (lf 129204361732267) (lf 129204361732267)) (node (lf 1414163272303001642) (lf 3547567) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 43435743043599) (lf 3416479) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 3959644171) (lf 139103053766813) (lf 3959644171) (lf 3959644171)) (node (lf 1360113478899417102) (lf 13577380161132188794928) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 630857) (lf 3391803) (lf 630857) (lf 630857)) (node (lf 62128917192721) (lf 1425454) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1318945) (lf 53332555800609) (lf 1318945) (lf 1318945)) (node (lf 11879702697) (lf 16443408564) (lf 11879702697) (lf 11879702697)) (node (lf 14027399367) (lf 3244369) (lf 14027399367) (lf 14027399367)) (node (lf 14698569875) (lf 123159127523406) (lf 14698569875) (lf 14698569875)))) (node (node (node (lf 5033385995) (lf 1794139) (lf 5033385995) (lf 5033385995)) (node (lf 12416589993) (lf 7584161833) (lf 12416589993) (lf 12416589993)) (node (lf 12416622771) (lf 1056865) (lf 12416622771) (lf 12416622771)) (node (lf 6241787981) (lf 3482023) (lf 6241787981) (lf 6241787981))) (node (node (lf 113811198697607) (lf 53332555816989) (lf 113811198697607) (lf 113811198697607)) (node (lf 837765199746654346) (lf 13429788191944845393964) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12550815914) (lf 3490079) (lf 12550815914) (lf 12550815914)) (node (lf 114363102478534) (lf 3441023) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 102814874558603) (lf 123709890863261) (lf 102814874558603) (lf 102814874558603)) (node (lf 97318524510351) (lf 132506990739632) (lf 97318524510351) (lf 97318524510351)) (node (lf 1745101) (lf 3350935) (lf 1745101) (lf 1745101)) (node (lf 123709085573321) (lf 1835104) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 15100813469) (lf 106390194929471084095471648) (lf 15100813469) (lf 15100813469)) (node (lf 11879686289) (lf 1693423836420964408) (lf 11879686289) (lf 11879686289)) (node (lf 15638143177) (lf 3473755) (lf 15638143177) (lf 15638143177)) (node (lf 7852433491) (lf 123159932829786) (lf 7852433491) (lf 7852433491)))) (node (node (node (lf 11476885643) (lf 12765570287405265141786) (lf 11476885643) (lf 11476885643)) (node (lf 32438747504683) (lf 1630362445917470762) (lf 32438747504683) (lf 32438747504683)) (node (lf 466983) (lf 3195139) (lf 466983) (lf 466983)) (node (lf 14027432139) (lf 3506547) (lf 14027432139) (lf 14027432139))) (node (node (lf 12013756563) (lf 53332555702301) (lf 12013756563) (lf 12013756563)) (node (lf 4094009387) (lf 139104396091597) (lf 4094009387) (lf 4094009387)) (node (lf 68723570860077) (lf 3326245) (lf 68723570860077) (lf 68723570860077)) (node (lf 1712209) (lf 1179664) (lf 1712209) (lf 1712209))) (node (node (lf 85837127663781805736280084) (lf 8265136760400524181660) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96768768655502) (lf 203417436569682) (lf 96768768655502) (lf 96768768655502)) (node (lf 13893181639) (lf 3227973) (lf 13893181639) (lf 13893181639)) (node (lf 132506252353741) (lf 102265050841116) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1482921) (lf 123709555343520) (lf 1482921) (lf 1482921)) (node (lf 16174686353) (lf 68727329235005) (lf 16174686353) (lf 16174686353)) (node (lf 50033081278475) (lf 3375457) (lf 50033081278475) (lf 50033081278475)) (node (lf 14832836821) (lf 131957099724906) (lf 14832836821) (lf 14832836821))))) (node (node (node (node (lf 9799024774) (lf 1728711) (lf 9799024774) (lf 9799024774)) (node (lf 335911) (lf 196819158614054) (lf 335911) (lf 335911)) (node (lf 483379) (lf 16980541660) (lf 483379) (lf 483379)) (node (lf 129207314800843) (lf 3391851) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 3154255887) (lf 120960977617050) (lf 3154255887) (lf 3154255887)) (node (lf 10994520702001000833034) (lf 15772237994) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 466985) (lf 3449251) (lf 466985) (lf 466985)) (node (lf 15906611405) (lf 3219847) (lf 15906611405) (lf 15906611405))) (node (node (lf 3959660571) (lf 139103322218715) (lf 3959660571) (lf 3959660571)) (node (lf 1433647) (lf 62129722695761) (lf 1433647) (lf 1433647)) (node (lf 1507488) (lf 3506487) (lf 1507488) (lf 1507488)) (node (lf 62127843434513) (lf 131951059927056) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 270351) (lf 778331) (lf 270351) (lf 270351)) (node (lf 62125695688721) (lf 1024117) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973286983) (lf 3457359) (lf 5973286983) (lf 5973286983)) (node (lf 6107603027) (lf 123157785346106) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 2885804043) (lf 6510288969) (lf 2885804043) (lf 2885804043)) (node (lf 3825606697) (lf 860233) (lf 3825606697) (lf 3825606697)) (node (lf 4094107701) (lf 8658067569) (lf 4094107701) (lf 4094107701)) (node (lf 1679437) (lf 3285391) (lf 1679437) (lf 1679437))) (node (node (lf 5301723147) (lf 53332555817045) (lf 5301723147) (lf 5301723147)) (node (lf 102816082649227) (lf 68726792478765) (lf 102816082649227) (lf 102816082649227)) (node (lf 1414163272303001626) (lf 3383707) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12322848423588720623630) (lf 3359103) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 6107127819) (lf 139103322218709) (lf 6107127819) (lf 6107127819)) (node (lf 1360113478899384334) (lf 13577380161131920359472) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 178126521466952) (lf 3506491) (lf 178126521466952) (lf 178126521466952)) (node (lf 101553901283135817486237712) (lf 1523770) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 6509830173) (lf 53332287299617) (lf 6509830173) (lf 6509830173)) (node (lf 132503030849705) (lf 8658002025) (lf 132503030849705) (lf 132503030849705)) (node (lf 15638012103) (lf 3277139) (lf 15638012103) (lf 15638012103)) (node (lf 119860996235410) (lf 128656685744206) (lf 119860996235410) (lf 119860996235410)))) (node (node (node (lf 10403045515) (lf 12765570287955625001034) (lf 10403045515) (lf 10403045515)) (node (lf 15637815465) (lf 15638003880) (lf 15637815465) (lf 15637815465)) (node (lf 16443154611) (lf 8657969249) (lf 16443154611) (lf 16443154611)) (node (lf 7315529805) (lf 3539313) (lf 7315529805) (lf 7315529805))) (node (node (lf 927820697673220230) (lf 68725987057749) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1053937981860438154) (lf 139104396091627) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12550815898) (lf 3522847) (lf 12550815898) (lf 12550815898)) (node (lf 114363102478478) (lf 3473791) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 120409073885339) (lf 139103322218653) (lf 120409073885339) (lf 120409073885339)) (node (lf 792729753094504590) (lf 132506990543024) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14228750536) (lf 3547567) (lf 14228750536) (lf 14228750536)) (node (lf 132505178595529) (lf 1917034) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 15100813457) (lf 106390194929471083827036192) (lf 15100813457) (lf 15100813457)) (node (lf 16174686381) (lf 1693423836420833336) (lf 16174686381) (lf 16174686381)) (node (lf 1663051) (lf 3490139) (lf 1663051) (lf 1663051)) (node (lf 7852466261) (lf 131956025983066) (lf 7852466261) (lf 7852466261)))) (node (node (node (lf 13624369291) (lf 121510733439179) (lf 13624369291) (lf 13624369291)) (node (lf 32438747488267) (lf 1630361895557480490) (lf 32438747488267) (lf 32438747488267)) (node (lf 417831) (lf 3260675) (lf 417831) (lf 417831)) (node (lf 14832738507) (lf 3252619) (lf 14832738507) (lf 14832738507))) (node (node (lf 14161240211) (lf 68725987057693) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 1080994218401956012) (lf 7315267629) (lf 7315267629)) (node (lf 68723570860061) (lf 3309867) (lf 68723570860061) (lf 68723570860061)) (node (lf 53331750412365) (lf 113259361976336) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 85837127663781805736280076) (lf 6510338139) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96218677297294) (lf 203417436569650) (lf 96218677297294) (lf 96218677297294)) (node (lf 13490512007) (lf 3342661) (lf 13490512007) (lf 13490512007)) (node (lf 132506252353737) (lf 119857237147676) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 1482925) (lf 876643) (lf 1482925) (lf 1482925)) (node (lf 8855234388183685070992) (lf 14020102025498824900700) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12175328519691929477130) (lf 3490145) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16443482325) (lf 138554572243056) (lf 16443482325) (lf 16443482325))))))
set_option maxRecDepth 65536 in
private def p2500260 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6da200c17102ad 0xf9a201c1bb02da 0x98c13b43e780a2 0x101e14582f2880b) (w 0xcbe19783af0615 0xdf41d7c3b1075d 0x9dc205c30b0813 0xd2e1d8834a881b)) (q (w 0xa1c1c2c3290709 0xebe1d783a08763 0xcda203c4070616 0xe7c1c64337865a) (w 0xad60a782b506ba 0x32a1c6c0b101bd 0xee4185440f8112 0xd041ca83328823))) (q (q (w 0x10560b782968827 0xb4a209c41300d5 0x76413e4417856e 0xdfe1c0837e8833) (w 0x9f21b3c39506cd 0xe041b4441b83be 0xc9e193834486d3 0xcf40a7832506bd)) (q (w 0x9140ea8156864b 0xd161da830a867b 0x94e129824f02ad 0x55a1dac3290681) (w 0xcb41cb441d83a2 0xe541db4397859e 0x33c1a0c30b0682 0x10861968342883f)))) (q (q (q (w 0xcd2125c24b02ad 0xd640a7432b8656 0x109607981448847 0x6e21b9c3ad06e5) (w 0xd9c199442782ba 0xa1614582848667 0xb5c16a8173052d 0xcd41c083b88853)) (q (w 0x5c40ba82d8866b 0xca619483928773 0xe4e03d807f0251 0x42a215c1e50411) (w 0x10b609a8139007a 0xb021cdc3a30735 0x10be16c82d5034a 0x67c0c540998132))) (q (q (w 0xf520c5c2270456 0xe8417c443184c6 0x10ce08a813685f3 0xce41d2c3a50631) (w 0x28c21ac0790002 0xe661d683988147 0xc6618d83190001 0xb0c18dc1d702ad)) (q (w 0x81c0f581a7036a 0xd4221bc22b0452 0x8fc17f432d865a 0x7400f82a686a3) (w 0xa8c06184368873 0x78a21bc187054e 0x78e16a82d702e6 0x6600c801b054d))))) (q (q (q (q (w 0xa9217cc28b05f1 0x734167443b856e 0x926124824a887b 0x7b602c81ed0455) (w 0x89a125c117060d 0x574124443f80b2 0xe22220c1bb044a 0x24406d4443872a)) (q (w 0x6ec10384408123 0xe1e1d68386840f 0xc22220c2d1057d 0xb9c1f944458552) (w 0xcf6121833c888f 0xb32224c1d904f1 0xe8c1c1444b81c2 0xe8e12282248707))) (q (q (w 0xa5a226c15d0369 0x25e16982d7012e 0x113e108821302ad 0x87e0cf821f0412) (w 0xd0a0eac1d50839 0xe941ac4343872e 0x4a21acc14f0002 0xe5e0a48147012a)) (q (w 0x1e20efc1df02ad 0xebc17b4325864a 0xe9617382f78616 0xeca1d7c40b04e5) (w 0x1076185821706e6 0x5e60bc817d06b1 0xc2a0bec1a70581 0x7740ef43b7876e)))) (q (q (q (w 0x5ec024821a83bb 0xe241ca837483bf 0xe260bd829f042e 0x37a1cac2330435) (w 0xcd403540918122 0xe041ce43358616 0xa8a1cec37705ba 0x70413b42bb8576)) (q (w 0xece1d9830a84ef 0xeae1d583ad875a 0xbfa228c233075d 0xd7c0a743ab8756) (w 0x114e0de827886bf 0xeea22ac253060d 0x115e1858131065a 0xa021a4c3570691))) (q (q (w 0xd740a743578516 0xd361d6834c86bb 0x86a1d1c1850745 0x99c18543ad80a2) (w 0x2fe05f82b488b3 0xdda15ac40b04e9 0x840c443778702 0x4ba22dc2a50546)) (q (w 0x102413a434d869a 0x1aa204c23308b2 0x97c1ca44598052 0x114612f8450872b) (w 0x2204c2630811 0xc8c00043218642 0xc7618e80008647 0x1e2000c31f0001)))))) (q (q (q (q (q (w 0xcec03c431f8672 0x53e1ad814e80f3 0xcc2185c3bb0615 0xe9c18e43318702) (w 0x53e1d3814e863b 0x219cc39f06b9 0xdec1904001871e 0xc8e1aa83228643)) (q (w 0x1102049c0930829 0xc4422841a5834a 0xd5618884088677 0xc921adc17b0839) (w 0x2da1aec28f0522 0xaf404b437b803a 0x6d400d818c8703 0x48c0a2438f8372))) (q (q (w 0x10c0f28226873f 0xeee0708148874f 0xb0a204c2a90895 0x3841cf44158186) (w 0x10760048006873f 0xcd2220c2b708b5 0xac419243358052 0xe7410b42b18566)) (q (w 0x96412d81568567 0x96e14582f484b3 0x5221cec2ab05fd 0x5b4169444b81fa) (w 0x5cc16a42d382de 0x1cc0a4417385ae 0xce41bc824085ab 0xae40c282a28483)))) (q (q (q (w 0x52e07e814a86f3 0xb24167819b017d 0xb9c1ce40bf8516 0x5c40ba8416873b) (w 0x2cc02a813882e3 0x2ce14582ce80ab 0x10520bac2bd0611 0xaf615182a7034e)) (q (w 0x10060fe81a30801 0xb720c2c1850575 0x5e215dc3450736 0x68c0ab417983ce) (w 0x2d606180b4882b 0xa0a0a7c14f06c1 0xbd2148c291010e 0x1cc0a3411b8236))) (q (q (w 0xc6e0e9831a88a3 0xafa0ebc1d70899 0xcbc17c444d82aa 0x11760d0809685f3) (w 0x87e0ae821f0369 0xc1222fc3690715 0x3840a24461818a 0x12e025821888c7)) (q (w 0xa4e14982950561 0x55a14ac04d0645 0x4e2128c25504a2 0x2c409c425580ae) (w 0x119603681488563 0xa9c15281a10311 0x119e07a81488313 0x4d2178c2f105fd))))) (q (q (q (q (w 0x1aa234c139007a 0x89a235c04904ce 0x45c085446d8492 0xd0e1a180ce88df) (w 0x8ac11481fb0829 0x2d4151416d82da 0x5b40db40b5854e 0x53c0ad416d8376)) (q (w 0xb861cc82e0829f 0x482065c4210195 0x3dc0a24399820e 0x40c09d812c882b) (w 0x4ee13f82de8207 0x11c615281a1054d 0x11ce0188027077d 0x107a1a0c34101a1))) (q (q (w 0x11c1f1441f8112 0x8fc13943e387d2 0x11de18782c888eb 0xcfa23cc1c3035d) (w 0x29e053833f8642 0x3b607680e90101 0x36c06c80170839 0x107609c8469002f)) (q (w 0x7ee11081fb03dd 0xc2418281ff05d9 0x11ee08a81348443 0x11f60e281cd07e1) (w 0x2c423fc1a7057d 0x46423d8307060a 0x62605881888903 0xc1a241c0b1054d)))) (q (q (q (w 0x46423fc30508fe 0x12062408146890b 0x68c129824904b9 0x9d20d1c1ff04b2) (w 0xa2c16541ff8386 0xc140d1830884bb 0x121e0ee82788347 0xec613f83b1076d)) (q (w 0xc8a244c0e90289 0x55a245c35f005a 0x3140d242eb85d6 0xfe01f81fa834b) (w 0x77a0fdc2670759 0x9a422c41df84ca 0x7fe18b81fe875b 0x101a22cc07f0901))) (q (q (w 0xc341d244078626 0xe261328388874b 0x7fa23cc26108f1 0xc4c1ce41ff84c2) (w 0xd6e132835a873b 0x2fa240c1510881 0x30c15f40bf8626 0xe4e1c98144891b)) (q (w 0x63600f82230319 0x2e2247c27f0505 0x8615080210186 0x2e614b81510581) (w 0x71e1e181c707d9 0xa5e15284710585 0x1072160c17b053d 0xdec09b42c38162))))))) (q (q (q (q (q (q (w 0x11c617383fe86f7 0x11a409c801f00b5 0x1160228322803f 0xbb202dc07f0909) (w 0xbb623f8221089a 0x10ba191c223003d 0x5dc11540b98172 0x5e02c8016889b)) (q (w 0x914121821f02ad 0x99c1e9421f8862 0x91210fc21f048b 0x87e218821f067a) (w 0x87c133c26907a1 0x14402383de843f 0x32e065830a867b 0x3721efc0f10291))) (q (q (w 0x8dc1af408b8116 0x83c13b42378476 0x9c6178827084ef 0xc62178c4430539) (w 0x3cc0a44485809a 0x7e40b583588923 0x9d41818199001a 0x17c02e806b04e6)) (q (w 0xcc4195837f0752 0x8fc097834f0696 0xc44131813f008e 0x17607882d4801b) (w 0x12a02fc1150849 0x20c090404b846a 0x666083834c822b 0x96a0fcc119060d)))) (q (q (q (w 0x69c0ab425b8626 0x4820d3c2d70772 0x342131c127010a 0xadc16b40d180d2) (w 0x69e0fe81a685ab 0x5b20fec25304f5 0x661538019003a 0xf1a00ec1190609)) (q (w 0x5b623e83bf0386 0x11ac0f881910915 0x5ac19b82190436 0xad418583af06e6) (w 0x5ae02482350766 0xd7a182c37b0269 0x11aa11cc23d0472 0x64410d423d8656))) (q (q (w 0x8c41d982b506e6 0xee0de803a8663 0x5e610d81790431 0x8661f782ab07e1) (w 0x3fa10dc089091d 0xeb203ec07d00fe 0x3d404040ff808e 0xf2a07ac071077a)) (q (w 0x70c206434b80de 0xf440e283bc86e7 0x8cc1ed41c584ea 0x70c1ec4233838a) (w 0xdee205827507a2 0xfca038c0710779 0x61c05a43bf8432 0x102e039844a816b))))) (q (q (q (q (w 0x119a119c23307a5 0x118423f446b80e6 0xf7402483e488c3 0xf1c155825c87bb) (w 0x4ea12ec3c9078a 0x3321e2c3fd08e2 0x67c0c643c98826 0x12e12f804a831b)) (q (w 0xd420cfc26104ed 0x1bc00642618622 0x9de1918138801b 0x9c2134c2690669) (w 0x97c0b54271862a 0x67e18a819e82d7 0x5aa0bcc26502f1 0x30c040416b80de))) (q (q (w 0xc1c0ba82ea8187 0x15c09b41758492 0x996116845284bf 0x10a2121c24303b9) (w 0x12441e640b98172 0xc8e1d683c685d7 0x976145843d04b9 0x55a19ac24d044d)) (q (w 0x54422e43518702 0xd420a8c38f036a 0xb020e9c15503a6 0x6c0dc438184fe) (w 0x84410983508037 0xe3e05883cc86a3 0x80e22782030745 0x6062188181089d)))) (q (q (q (w 0x60411282010369 0x606218827904ce 0x822100c44f0861 0x74410082250362) (w 0x74613384310302 0x6040e881eb03a9 0x60612282670862 0x113a0c1c183089d)) (q (w 0x112410980970572 0x60c10281b483a3 0x60610f81808307 0xcba07bc0f70101) (w 0x60420841b58302 0x1c603883d48403 0xd02102c181075d 0xad210fc1810112))) (q (q (w 0x70c1fb42458302 0xadc0b9426787d6 0x1b41ef8070856b 0x22e077808a8573) (w 0xfcc1f782190539 0xcbe05780068433 0xc921a0c1810689 0x6041bd4345841a)) (q (w 0x11fc230839286f7 0x3de07d80f68747 0x1aa07dc18104e5 0x60410b406b8302) (w 0x9ce0c08274842f 0x6ba10ec1810439 0x6041d241af8302 0xbde0c082f684eb)))))) (q (q (q (q (q (w 0xeca185c1810615 0x6041db43a58302 0xace0c082b2875f 0x10321d9c18108ad) (w 0x6041d843b78302 0xaee0c082ba8763 0xeaa1efc181080d 0x6041a643ab8302)) (q (w 0x9c60c08270869b 0x107a065c1810195 0x60419843e58302 0x7160c081c48663) (w 0xf220ccc1810331 0x60417c43c98302 0xfae0c0847485f3 0xdca119c1810465))) (q (q (w 0x8f410041818302 0x36c004808c847b 0xdce023806a8013 0x2421f7c3370615) (w 0x2841d943f38162 0xdac19b806a880f 0xdae0bb8043035e 0x362206c47b0859)) (q (w 0x37c1e640098012 0x7f620d81fc81bf 0x1046123848104a5 0xcce0d783330759) (w 0x896112836b08d9 0x1aa1b5c04300d5 0xadc0d143ad804e 0xa8c0ce845a8827)))) (q (q (q (w 0xa8e17083a4833b 0x1072170c1db05ad 0xea20fc0b101e6 0x3a420e403b8046) (w 0x110c1d744298156 0xc1406083928863 0xb0a060c101026a 0x73413940c5818a)) (q (w 0x11fc08b82ec8587 0x7411043058156 0x10f6168841c8443 0x1aa022c04500d5) (w 0x3cc1e643ef87de 0x115e01583e488a7 0xcca22dc02300d5 0x8fc12243338052))) (q (q (w 0xb9c1d5423f8622 0x5b40bd833288bb 0xcce1e383fd07e2 0xa7a02dc05b05d9) (w 0x1441f4429f8862 0x41c1d942ed87ee 0x52422c807c878f 0x103404a80c280fb)) (q (w 0x5240a3807d0442 0x9c07383e480fb 0x660c38018812b 0x202061c401034d) (w 0x71c1fc41a781d6 0x2c4152416d82da 0x5940b482c88443 0x92c030827682cb))))) (q (q (q (q (w 0x68a030c1350272 0x69620181b7034a 0x63418481a10919 0x3b408b8137034a) (w 0x10a4058847f01ba 0x54c0f5846c81db 0x63618883ea822f 0x8820d2c3170585)) (q (w 0x7640e840c5818a 0x97618a825c83a3 0x892161c0b10609 0xc4c17c42258492) (w 0xb26186845c8493 0x5aa0c0c3170301 0x1d413d416b862a 0x87416d82c085f3))) (q (q (w 0x52e03b814a843b 0x22160c33307ed 0x1401b40ad815a 0x10240a240058006) (w 0x11e40e340378612 0x117c0d741c7835e 0x3bc0d342db8536 0xb2c0e183be81df)) (q (w 0x22406f41a7859e 0x70411b42cb8106 0x75a11bc0fb080a 0x6e0ae831b0036) (w 0xf72182c2ab08ed 0x53c1404317867a 0x91c10182788637 0x31606282968407)))) (q (q (q (w 0x312199c0d90799 0x6405a40c58162 0x10b403084588033 0x104a05ac0b10906) (w 0x68c16b433d856a 0xcf416a417382e6 0x37404981b88347 0x106c128409385b2)) (q (w 0x121c0dc841081bb 0x105c0b880d502de 0x5be0a982d50876 0x5920b8c18307a1) (w 0xc6c1ab8253088a 0xba41c8838507b6 0xf7c0da83af05ce 0x84c10583130516))) (q (q (w 0xd720b2c44f031e 0xc0414e810f017a 0xe841d4844305e6 0xaec0da83af03e6) (w 0xb9c18682750592 0x74c04b83db0552 0xf620c1c27f031e 0x82c13f818302ca)) (q (w 0xf440ea844f0426 0x7540b883d70422 0xf6a0b2c21107a2 0xf7c17282e708aa) (w 0x5c61ec82130416 0x8440b881dd06a1 0x3cc22b83cc8307 0x52c1de814501c2)))))))) (q (q (q (q (q (q (q (w 0x59410582f70246 0x60c1ed830d02e2 0x5960c183db05ce 0xf9410f80e30145) (w 0x28e0a583bd0056 0x6c0eb80b704ed 0x5f403a809702a6 0xf44224841903b2)) (q (w 0xc340b283cd0146 0x49409383d707b6 0x48c2128123082a 0x3cc1c9842e8037) (w 0x2240608120812f 0xbd41448097079a 0x6d41a483a10036 0xf6c173830d0616))) (q (q (w 0x8b421e82788037 0x88417382a90756 0xf6c18681650162 0x26c0bb82a6812f) (w 0xef4015821f035e 0x9e41e881bd03c2 0xebc1b3816503a2 0x90c0ec819c8057)) (q (w 0x26c20780e105ae 0x8b417f82a9054a 0x6d421083a90056 0xf341ed830d0616) (w 0x6c1ed82e7012e 0xf2c03a80dc8037 0x5941168303027e 0xf2c07f83bc8057)))) (q (q (q (w 0xbe4036807707a2 0xea4015827b0892 0x59418581b5066e 0x6c1e783db061a) (w 0x77a00dc3db05ce 0xaa414d838b06ee 0x95c1e5822d05a6 0x12041eb817b04fe)) (q (w 0x91c1e983d104a6 0xae00d8165090e 0xa0c03b80050595 0xdd4177809b070a) (w 0x85c159838906b6 0x5ec13f81e503de 0x12041eb802b0412 0x94c11681fd07a2))) (q (q (w 0x594243824707a6 0x1241e440058036 0x8c04d80e1079a 0xadc15282b502de) (w 0x140ae81510372 0x91c12b83d30796 0x1b40ee848704a6 0x160b2801b03fa)) (q (w 0x9fc0bd844505b5 0x5541e9844107ae 0x7841de8029037a 0x93c22483d104f2) (w 0xae0b2801b000a 0xa401581eb0449 0x6f40a981fd00da 0x7841de844907a2))))) (q (q (q (q (w 0x6c002824f04f2 0xc4c059400582ca 0xc14132839c8037 0xb9408d82de8057) (w 0x123c01583db0746 0xe841d483850736 0x6d41d783410722 0xc4c0b283d704fe)) (q (w 0xae00283d90516 0xd0c1e981bd0405 0x9c0738089047a 0x1b403a83cd0796) (w 0xe4189807d016a 0xac00283d90516 0x31404a83cc8073 0xf64189802b0072))) (q (q (w 0xeec00d402b800a 0x6e0de81b50722 0xc4c0b2807704fa 0xef201cc00507b2) (w 0xd32015c0390056 0x6a01cc30f027e 0x6e00283d90626 0x8c04d80910011)) (q (w 0x11c1b983cd078e 0x1dc1e583bd01ce 0x38400d806d00ea 0xc2c1c88337059e) (w 0xf3c0de828b036a 0x141ec83130056 0x94c01184268037 0xe419b83db06e6)))) (q (q (q (w 0x9e418981070616 0x1d41e5804700da 0x6c01583cf04fa 0xe600283d902ca) (w 0x11c01c826907a1 0x1d403b83cb077a 0xc4c00d827d00da 0x141ec802b079e)) (q (w 0x8c4211400582ca 0xe9c151401b845e 0x3d2015c107078e 0x51c0a4811901f2) (w 0xa4c138403980da 0xbd4137826d041a 0xe841be82e704ea 0x12618881b50752))) (q (q (w 0x1c166800b0075 0xaa412c8063019a 0xc1c02a809b00a6 0x11ec0708433003a) (w 0xe41e6847f07b2 0x112c0a38149072e 0xd2c03882b908ce 0x2e1ea831500da)) (q (w 0x11ba00ec31507a9 0xe8c09a8139007a 0x8c0dc84728073 0xf612382268077) (w 0xc2c00ec0050039 0x7401883ee80a7 0x18e00e820080ab 0x3ea018c03107a1)))))) (q (q (q (q (q (w 0x741794075803a 0x1f600e827280ef 0x6d2048c01d0409 0x741a04095803a) (w 0x28e00e83a4812f 0xeca058c01d075d 0x741db40b3803a 0x2de00e83b0816b)) (q (w 0x32a060c01d0489 0x741f240cb803a 0x37600e8330819b 0x662071c01d0389) (w 0x7411940e7803a 0x3ee00e821e81eb 0xa7a07fc01d078d 0x741514119803a))) (q (q (w 0x49600e837a8237 0x8da093c01d080d 0x740d3413f803a 0xde00e8036828f) (w 0x87200ec01d0055 0x1ec04c402b82f6 0x2c413f82f08133 0x546145848e8297)) (q (w 0x822093c107024d 0x2ac004403f807e 0x8b401b400980f6 0x54e05880c10652) (w 0xc7c04280e5019d 0xe62033c0670632 0x27c033810f0112 0x19407380ff013a)))) (q (q (q (w 0x19602984210692 0x38a033c09b0295 0xaac0a54085845a 0x26604c80b8819f) (w 0x96a033c2a900cd 0xa40e340e385ce 0x1aa014c3ed0786 0x10aa017c02f009e)) (q (w 0x13e14082e302b2 0x232072c187040d 0x42a046c38d07e6 0x1ec05641558496) (w 0xa040b38076815b 0x9fc1fe4077851e 0xbc01281ce82bb 0x6c19c831906da))) (q (q (w 0xb1412e401b845e 0x79c1078358804b 0x1d403e81910022 0xdfc03581fb0096) (w 0x4611a832b06ee 0x51406c81230229 0xd1c1a781310136 0x64c060402f820e)) (q (w 0x18c1b481bf035e 0x1ac00d81788097 0xcac0df81c10386 0x119200dc06306ee) (w 0xd2c235808101f2 0x1c203ac26b00e2 0x3e6135834b08a2 0x1941e680f108c9))))) (q (q (q (q (w 0xf62032c26b00e2 0xd2c03880650816 0x2c1ed406584d6 0x14c02483910842) (w 0xf3c20583d9012a 0x43407c812300ca 0x9ac038834b00ea 0x12600283d48017)) (q (w 0x19604e809f0869 0x122038c31d06c1 0x35c1e6400b8016 0xce01983cc80eb) (w 0x4e00980150231 0xf8200ac0ab0799 0xac41e640ab849a 0x3e619d83da81af))) (q (q (w 0xfd2056c0e90159 0x3ac00440e987ce 0x2d60e580b48013 0x1f60df823b00f9) (w 0x4fa054c33f0151 0x1f40cf835f041a 0x67c10680be81d7 0x4360e1818103fe)) (q (w 0xf601e833507c1 0x2fa055c2470155 0xfc205fc14d032a 0x6e13382ed0036) (w 0xf5208ac2bd0451 0x3e610583d301f2 0x361ed800d0795 0x342098c2e50235)))) (q (q (q (w 0x108405081270112 0x93418440a180a6 0xf3405083d681a3 0x44c1468434824f) (w 0xe0c09782df009e 0x14c19680970736 0xb7c0fa81e8809f 0x4fe13f812f85c6)) (q (w 0x25c1cd829506e2 0x5361eb810700a2 0x294000836f027d 0xe6c10a810701fe) (w 0x3e4027413f812e 0x3fc13f80bd014a 0x13e1eb80e7020e 0x5dc0de81b70035))) (q (q (w 0xffc1fb839506aa 0x1ac011813f009e 0xcac1ea83d7029a 0xc6a00dc06306ee) (w 0x3040ff8197058e 0x58c0bb822d0536 0x7d4236822b044e 0x9fc17182df03ca)) (q (w 0xe0c04a837d020e 0x28c1c380970736 0x4a4244404f8086 0x68415f807f00f6) (w 0xf8c12680d10452 0x96a027c043009e 0xc1c01b82e50246 0xf040e681a5045a))))))) (q (q (q (q (q (q (w 0x13c176831700ba 0xe841c8837d00a2 0x440974037812a 0x44c1a9836f0282) (w 0x29416f83190002 0x41c07f827f017a 0x18c04b839b01ce 0xf5c00d82fb006e)) (q (w 0x6005812707aa 0x4618381e50261 0x8b400e82fd07b5 0x41c04d812d024a) (w 0x2b414b8053065a 0x40218115030e 0x30200dc05107a6 0x7dc21181c9017e))) (q (q (w 0xa1408e825b0492 0xc6414a836302b6 0xdf417d804d021a 0xe0c04a83a10722) (w 0x58c1ec8299012e 0x614021811702ae 0x1441e980010036 0x48c04383988037)) (q (w 0x4f40a18485063e 0x40c09680f100e6 0x5dc0c3809b0052 0x10c1fd8115052e) (w 0x41c02383e107f2 0x2ac008803c803b 0x10c0568107003a 0xc9c0318369008e)))) (q (q (q (w 0x3a4029832d012e 0x2a2008c0010036 0x39c07f800f017a 0x18c007c32b00d6) (w 0x4400080c70532 0x5fc23c83d88023 0xf44025829506ca 0x134031836900d2)) (q (w 0x400c82150532 0x1541e8401b8022 0xf3400080190036 0x1441e940018022) (w 0x6e131831e8033 0xe64087826300c9 0x1ac07380ff0192 0xf3408380010032))) (q (q (w 0x25c19380630656 0x2d2000c0490022 0x2c0004011841e 0x36c04d80b28003) (w 0xbc195806b0046 0x40798107029a 0x6405083cc8033 0x214114401987ae)) (q (w 0xe6404180d90042 0x10dc0f184250246 0xf4c07983790346 0x14402180190002) (w 0x25c193809506fa 0x41c02e800c803b 0x3cc00c801d0346 0x3c017400d8002))))) (q (q (q (q (w 0x3cc06380190532 0x242000c00d0002 0x46c0f481f103e6 0x27404780790222) (w 0x22407d80cd0732 0x1a414a832106e2 0xc9c0268051020e 0x6a006c3cd012e)) (q (w 0xc640648399021e 0xc9c04f809d00d6 0x25c07f80e70656 0xf34006810700c6) (w 0xf3c00583d50002 0x36038815a8003 0xf32000c0050001 0x111c09d400f884a))) (q (q (w 0x79422681188033 0x6e04b839b05c6 0xf3200ec0f10799 0x2bc1e64021806a) (w 0xbe06a83cc8053 0xf3201ac0d30799 0x10741e6403788b2 0x11e0c483cc807b)) (q (w 0xf3200bc0170799 0x107c1e6404b80be 0x13e16183cc809b 0xf32028c08b0799) (w 0x3bc1e6405d81da 0x19606283cc80bf 0xf32034c0930799 0x241e64071865e)))) (q (q (q (w 0x1e604683cc8013 0x203dc2af0649 0xdac09c40858256 0x1e4011800b0002) (w 0x4d203cc001071e 0xc09c822302aa 0xe3c153806500f2 0x1e602983370002)) (q (w 0x5b40a9832307e1 0xbc00e803500ba 0x16c09b81450086 0x2c1ea8015009e) (w 0x401c80158002 0x6b40228238805f 0xcdc017403583fe 0x13e03c803980a6))) (q (q (w 0x97c080827f0035 0x1a00dc00100ae 0x5640dd81ed0042 0x9fc08c835702ee) (w 0xa404d80b1070a 0x1dc1a240218002 0xa4408282ad055e 0xf140a58471031a)) (q (w 0xf2c01083ff02ba 0xdf41eb83d50036 0x2c41c280950742 0x2c04d80970736) (w 0x46401a83568043 0x2541be827f0432 0x110c1c28053066e 0x11201ac0110162)))))) (q (q (q (q (q (w 0x3ac11f81190356 0xd41f883ff02ba 0x14c19b809506fa 0x6c1e5806f006b) (w 0x8404d83d707aa 0xcc07080248037 0x54404180df0666 0x2541c883d90043)) (q (w 0x2019c0b1070a 0x4c053404584aa 0x2ec03a802300d6 0x5440a3808301c2) (w 0x2541c8827f0516 0x2c41c28053066e 0x1ea009c035010a 0xa440828261041a))) (q (q (w 0x11c403e819f031a 0xfc41ff815d078a 0x2541d4837d0026 0x25c1cd80b1070a) (w 0x1141e5806f0027 0x6c1eb83d50066 0x200dc079009e 0x42400040338272)) (q (w 0x13e1c78000808b 0x202bc0590001 0x4dc00040598266 0xa6014800080b7) (w 0x202ec43f0001 0xdc000406f88d2 0xf601e8000806f 0x2023c0470001)))) (q (q (q (w 0x7c000407588f6 0x1e60f68000803f 0x200bc0170001 0x10b4000407b881a) (w 0x20e06b800080fb 0x2026c04d0001 0x194000406180c2 0x1c6038800080cb)) (q (w 0x2e2000c0090001 0xfc0fc400988a6 0x57c229800f0772 0xa402b800702ea) (w 0x116c028403f8036 0x401f808100a3 0x1c02983370036 0xfe021802900ae))) (q (q (w 0x24029833700a1 0x1c00d8001007e 0x13c021802900ae 0x6c4034400980b6) (w 0x17c06182090366 0x11403c805d0316 0xa400d80710082 0xa6027800900b2)) (q (w 0xa4001804b0215 0x5a001c0090036 0xc00d803308a6 0xc03682ea8007) (w 0x20c01c40038036 0x5e06783da8013 0x4041e2809b07ae 0x19404b839b00b6))))) (q (q (q (q (w 0x5c1ec40098012 0x5e03283d70136 0x66c15583810481 0x7fc008814b041a) (w 0xdf41e280190302 0xe6c0588443012a 0x1cc07a4011812e 0x2600480328033)) (q (w 0x5e00b804f0071 0xa9c03e8061006d 0x7c40a7401b80ca 0xb7408f82870676) (w 0x5741ff80dd00ee 0x841fb8471078a 0x6a402183d7005e 0xe841c88053066e))) (q (q (w 0xe6c0588385012a 0x2400b801b012e 0xfda00bc00b0006 0x4408f802b02a2) (w 0xf5c0a58035077e 0xcdc0048043002a 0xe14031837700a6 0x5c00180b10886)) (q (w 0x11a008c04f0136 0x9416040158872 0x640a480e1003a 0xe441be80130796) (w 0x10c1eb802f012a 0x540088053066e 0x2c0018009002e 0x26026800387aa)))) (q (q (q (w 0xf5c0b980670079 0x46001800908a6 0x42298099001d 0x1400480110006) (w 0xf2c0b583d28003 0x32c1cf81208007 0x40404b83270112 0xcc000809b00b6)) (q (w 0xed4231840e800b 0x5a400640098162 0x3e04480ca801b 0xb840ed82a1036d) (w 0xb440b0803a8023 0x1c0a2803101fa 0x26c152807500de 0x1421c800f019a))) (q (q (w 0x441de40078002 0x8c02a802707a2 0x1ec04d80fb0023 0x400380e1028a) (w 0x42003c0050086 0x1ac003807d01ee 0x10c00080630656 0x38c1ed4007800a)) (q (w 0x22008c12307b2 0x4403f82970136 0x400380950742 0x38400881448013) (w 0xe8403e809b001e 0x40038009012a 0xa9c228801e800f 0xc024400980f6))))))))) (q (q (w 0x3c070814900e6 0x3941de80090136 0xcac1d6806b0046 0x1c002804300c6) (w 0x402a83d10002 0x2da001c0050086 0x2241eb821b001a 0x15400080b1070a)) (w 0x18c195806b005a 0x400280030086 0x16 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2500260 : (runProg 5 (evenMask 217) (s2500260,get4 s2500260 0) p2500260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h15 h27 h31 h55 h59 h61 h76 h79 h94 h95 h96 h97 h123 h124 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u27 (R u15 (R u11 Z518 11) 15) 27)
  have u9 := (R u27 (R u15 (R u11 Z524 11) 15) 27)
  have u3 := (R u27 (R u15 (R u11 Z529 11) 15) 27)
  have u43 := (R u27 (R u15 (R u11 Z531 11) 15) 27)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u107 := (R (R (R Z3929 u12 12) u43 43) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u60 := (R (R (R Z3938 u12 12) u76 76) u124 124)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u51 := (R (R (R Z3934 u12 12) u76 76) u115 115)
  have u57 := (R (R (R Z3937 u12 12) u76 76) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R u107 Z2198 107),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R u51 Z2615 51) u55 55) u59 59),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R Z3199 u61 61),Z1235,Z1235⟩,⟨Z1880,Z3763,Z1880,Z1880⟩⟩,⟨⟨(R u65 Z239 65),Z2309,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1038,Z2736,Z1038,Z1038⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3325,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R u98 Z1937 98),Z3858,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2354,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1103 82),(R Z2804 u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1526 u32 32),Z3540,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2016,Z3908,Z2016,Z2016⟩⟩,⟨⟨Z701,(R u63 Z2390 63),Z701,Z701⟩,⟨Z1182,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1182,Z1182⟩,⟨(R u107 Z1790 107),Z3644,(R u107 Z1790 107),(R u107 Z1790 107)⟩,⟨Z2057,Z3952,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u107 (R Z2218 u75 75) 107) u111 111),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u51 (R u27 Z935 27) 51),Z2647,(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨Z1267,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1267,Z1267⟩,⟨(R Z1900 u97 97),Z3806,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z2326 u111 111) u125 125),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1046 u17 17),Z2753,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),Z3335,(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩,⟨Z1958,Z3873,Z1958,Z1958⟩⟩,⟨⟨(R u15 Z622 15),Z2361,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1141,(R Z2880 u55 55),Z1141,Z1141⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z3579,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,⟨Z2025,Z3917,Z2025,Z2025⟩⟩,⟨⟨(R u15 (R u11 Z735 11) 15),(R u63 (R u15 Z2402 15) 63),(R u15 (R u11 Z735 11) 15),(R u15 (R u11 Z735 11) 15)⟩,⟨(R u96 Z1210 96),(R u60 (R u57 Z2968 57) 60),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u34 Z1802 34),Z3686,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨(R (R (R Z2086 u9 9) u33 33) u43 43),Z4061,(R (R (R Z2086 u9 9) u33 33) u43 43),(R (R (R Z2086 u9 9) u33 33) u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u107 Z2250 107),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u82 Z997 82),(R u60 (R u51 Z2656 51) 60),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1303 18),(R u63 Z3267 63),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u34 Z1906 34),Z3826,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u15 Z320 15),Z2331,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1064,Z2767,Z1064,Z1064⟩,⟨(R (R Z1473 u31 31) u61 61),Z3456,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z1985,Z3881,Z1985,Z1985⟩⟩,⟨⟨(R u15 Z634 15),Z2368,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2901,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u98 Z1735 98),Z3596,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2039,(R (R Z3928 u12 12) u76 76),Z2039,Z2039⟩⟩,⟨⟨(R u15 Z786 15),Z2456,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u96 Z1216 96),(R u60 Z3085 60),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u98 Z1836 98),Z3706,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨(R u34 Z2119 34),Z4110,(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z2299 u61 61),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1011 82),Z2700,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z3317,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1918 34),Z3835,(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩,⟨⟨Z353,Z2342,Z353,Z353⟩,⟨(R Z1074 u81 81),Z2782,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3488,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2009 u111 111) u119 119),Z3885,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨Z663,Z2374,Z663,Z663⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1746,Z3632,Z1746,Z1746⟩,⟨Z2045,(R (R Z3936 u12 12) u76 76),Z2045,Z2045⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2482 u111 111) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1225 96),(R u60 (R Z3096 u59 59) 60),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1854,Z3745,Z1854,Z1854⟩,⟨(R u34 Z2137 34),Z4137,(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 (R u107 Z2199 107) 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R (R u51 Z2616 51) u55 55) u59 59),Z917,Z917⟩,⟨(R u27 Z1236 27),(R Z3200 u61 61),(R u27 Z1236 27),(R u27 Z1236 27)⟩,⟨Z1881,Z3787,Z1881,Z1881⟩⟩,⟨⟨Z300,Z2311,Z300,Z300⟩,⟨Z1039,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1039,Z1039⟩,⟨Z1394,Z3327,Z1394,Z1394⟩,⟨(R u98 Z1942 98),Z3861,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z618,Z2356,Z618,Z618⟩,⟨(R u82 Z1109 82),(R Z2805 u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z3543,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2019,Z3909,Z2019,Z2019⟩⟩,⟨⟨Z706,(R u63 (R u15 Z2392 15) 63),Z706,Z706⟩,⟨Z1185,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1185,Z1185⟩,⟨Z1799,Z3651,Z1799,Z1799⟩,⟨Z2059,Z3957,Z2059,Z2059⟩⟩⟩,⟨⟨⟨Z174,Z2223,Z174,Z174⟩,⟨Z949,(R u60 (R u51 Z2652 51) 60),Z949,Z949⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩,⟨(R Z1901 u97 97),Z3808,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨Z310,(R (R Z2328 u111 111) u125 125),Z310,Z310⟩,⟨Z1051,Z2755,Z1051,Z1051⟩,⟨Z1447,Z3337,Z1447,Z1447⟩,⟨Z1962,Z3874,Z1962,Z1962⟩⟩,⟨⟨Z628,Z2363,Z628,Z628⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2881 u55 55),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3589,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2028,(R (R Z3918 u12 12) u76 76),Z2028,Z2028⟩⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z2435,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,⟨Z1212,Z3010,Z1212,Z1212⟩,⟨(R u34 Z1810 34),Z3688,(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨(R u107 Z2091 107),Z4104,(R u107 Z2091 107),(R u107 Z2091 107)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u107 Z2254 107),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z1000 82),(R u60 Z2664 60),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),(R u63 (R u60 Z3269 60) 63),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u34 Z1910 34),Z3829,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z336,Z2332,Z336,Z336⟩,⟨Z1069,Z2768,Z1069,Z1069⟩,⟨Z1490,Z3464,Z1490,Z1490⟩,⟨Z1997,Z3882,Z1997,Z1997⟩⟩,⟨⟨Z650,Z2369,Z650,Z650⟩,⟨Z1156,(R (R Z2906 u119 119) u128 128),Z1156,Z1156⟩,⟨(R u98 Z1736 98),Z3598,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2040,(R (R Z3930 u12 12) u76 76),Z2040,Z2040⟩⟩,⟨⟨(R u96 Z817 96),Z2458,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1217 96),(R u60 (R Z3092 u59 59) 60),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u98 Z1837 98),Z3735,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R u34 Z2122 34),Z4113,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z2300 u61 61),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1023,(R (R Z2721 u55 55) u61 61),Z1023,Z1023⟩,⟨(R u27 Z1343 27),Z3318,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u34 Z1922 34),Z3837,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z401,Z2343,Z401,Z401⟩,⟨(R u18 Z1077 18),Z2787,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1507,Z3495,Z1507,Z1507⟩,⟨(R (R Z2010 u111 111) u119 119),Z3886,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨(R Z666 u79 79),Z2375,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u57 Z2932 57),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1768 u3 3) u33 33) u43 43),Z3633,(R (R (R Z1768 u3 3) u33 33) u43 43),(R (R (R Z1768 u3 3) u33 33) u43 43)⟩,⟨Z2047,(R (R Z3939 u12 12) u76 76),Z2047,Z2047⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z2484 u111 111) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 Z1226 96),Z3177,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1866,Z3756,Z1866,Z1866⟩,⟨(R u98 Z2148 98),Z4140,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u123 (R u107 Z2204 107) 123),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z922 27),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1886,Z3789,Z1886,Z1886⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z2323 u111 111) u125 125),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1043,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1043,Z1043⟩,⟨(R u60 (R u27 Z1398 27) 60),Z3328,(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩,⟨(R u98 Z1943 98),Z3866,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u15 Z620 15),Z2357,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u82 Z1115 82),Z2859,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z3575,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,⟨Z2020,Z3913,Z2020,Z2020⟩⟩,⟨⟨(R u15 (R u11 Z725 11) 15),(R u63 Z2396 63),(R u15 (R u11 Z725 11) 15),(R u15 (R u11 Z725 11) 15)⟩,⟨Z1189,Z2965,Z1189,Z1189⟩,⟨(R u34 Z1800 34),Z3670,(R u34 Z1800 34),(R u34 Z1800 34)⟩,⟨Z2064,Z4055,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u60 Z2235 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R u51 Z2654 51),(R (R (R Z967 u81 81) u91 91) u115 115),(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1288,(R u63 (R u60 Z3265 60) 63),Z1288,Z1288⟩,⟨(R Z1903 u97 97),Z3813,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨(R u15 Z314 15),Z2329,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1053,Z2761,Z1053,Z1053⟩,⟨(R (R Z1469 u31 31) u61 61),Z3339,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z1971,Z3875,Z1971,Z1971⟩⟩,⟨⟨(R u15 Z632 15),Z2365,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2883 u55 55),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u34 Z1719 34),Z3591,(R u34 Z1719 34),(R u34 Z1719 34)⟩,⟨Z2031,(R (R Z3922 u12 12) u76 76),Z2031,Z2031⟩⟩,⟨⟨Z777,Z2448,Z777,Z777⟩,⟨(R u96 Z1213 96),(R (R (R Z3015 u114 114) u121 121) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u98 Z1826 98),Z3691,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨(R u107 Z2103 107),Z4105,(R u107 Z2103 107),(R u107 Z2103 107)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2276,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u82 Z1007 82),(R u60 Z2665 60),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R u63 (R u60 Z3270 60) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z1916 34),Z3830,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z345,Z2333,Z345,Z345⟩,⟨(R Z1070 u81 81),(R Z2778 u50 50),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3465,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3883,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z652,Z2370,Z652,Z652⟩,⟨Z1158,(R (R Z2907 u119 119) u128 128),Z1158,Z1158⟩,⟨(R u98 Z1739 98),Z3613,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2042,(R (R Z3931 u12 12) u76 76),Z2042,Z2042⟩⟩,⟨⟨(R u96 Z819 96),Z2459,(R u96 Z819 96),(R u96 Z819 96)⟩,⟨(R u96 Z1222 96),(R u60 (R Z3093 u59 59) 60),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u98 Z1839 98),Z3738,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R u34 Z2125 34),Z4124,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z2302 u61 61),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1025,(R (R Z2722 u55 55) u61 61),Z1025,Z1025⟩,⟨(R u27 (R u11 Z1349 11) 27),Z3319,(R u27 (R u11 Z1349 11) 27),(R u27 (R u11 Z1349 11) 27)⟩,⟨(R u98 Z1932 98),Z3840,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2344,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z1081 18),Z2793,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1509,Z3496,Z1509,Z1509⟩,⟨Z2011,(R (R Z3895 u12 12) u76 76),Z2011,Z2011⟩⟩,⟨⟨Z694,Z2377,Z694,Z694⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u107 Z1777 107),Z3635,(R u107 Z1777 107),(R u107 Z1777 107)⟩,⟨Z2051,Z3945,Z2051,Z2051⟩⟩,⟨⟨(R u82 Z907 82),(R (R Z2486 u111 111) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u96 Z1228 96),Z3196,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1867,Z3758,Z1867,Z1867⟩,⟨(R u98 Z2154 98),Z4158,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u123 (R u107 Z2210 107) 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u51 (R u27 Z926 27) 51),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u51 (R u27 Z926 27) 51),(R u51 (R u27 Z926 27) 51)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1892,Z3803,Z1892,Z1892⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z2325 u111 111) u125 125),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1044 u17 17),(R (R (R Z2752 u113 113) u119 119) u125 125),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u60 (R u27 Z1403 27) 60),Z3333,(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩,⟨(R u98 Z1948 98),Z3868,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u15 Z621 15),Z2358,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1129,Z2871,Z1129,Z1129⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z3578,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨Z2021,Z3914,Z2021,Z2021⟩⟩,⟨⟨(R u15 (R u11 Z729 11) 15),(R u63 (R u15 Z2398 15) 63),(R u15 (R u11 Z729 11) 15),(R u15 (R u11 Z729 11) 15)⟩,⟨Z1192,(R u60 (R u57 Z2966 57) 60),Z1192,Z1192⟩,⟨(R u34 Z1801 34),Z3684,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨(R u57 Z2070 57),Z4056,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u60 Z2240 60),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z981 18),(R u60 (R u51 Z2655 51) 60),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u18 Z1299 18),(R u63 Z3266 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1905,Z3823,Z1905,Z1905⟩⟩,⟨⟨(R u15 Z315 15),Z2330,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1063,Z2762,Z1063,Z1063⟩,⟨(R (R Z1470 u31 31) u61 61),Z3341,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z1982 u55 55),Z3880,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨(R u15 Z633 15),Z2367,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2884 u55 55),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3595,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2034,(R (R Z3924 u12 12) u76 76),Z2034,Z2034⟩⟩,⟨⟨(R u15 Z781 15),Z2453,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1215,(R u60 Z3082 60),Z1215,Z1215⟩,⟨(R u98 Z1828 98),Z3703,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R (R Z2115 u97 97) u121 121),Z4109,(R (R Z2115 u97 97) u121 121),(R (R Z2115 u97 97) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z2297 u61 61),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z1009 82),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),(R u63 Z3272 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1917 34),Z3832,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨(R Z348 u79 79),Z2341,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R Z1072 u81 81),Z2781,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3467,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2008 u111 111) u119 119),Z3884,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z654,Z2371,Z654,Z654⟩,⟨(R Z1176 u95 95),(R (R Z2909 u119 119) u128 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3620,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2043,(R (R Z3935 u12 12) u76 76),Z2043,Z2043⟩⟩,⟨⟨(R u96 Z823 96),Z2460,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1223 96),(R u60 (R Z3094 u59 59) 60),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1852,Z3739,Z1852,Z1852⟩,⟨(R u34 Z2131 34),Z4129,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z2307,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1037,(R (R Z2726 u55 55) u61 61),Z1037,Z1037⟩,⟨(R u27 (R u11 Z1355 11) 27),Z3323,(R u27 (R u11 Z1355 11) 27),(R u27 (R u11 Z1355 11) 27)⟩,⟨(R u98 Z1936 98),Z3854,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2345,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1089 18),(R Z2802 u114 114),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1510,Z3524,Z1510,Z1510⟩,⟨Z2013,Z3906,Z2013,Z2013⟩⟩,⟨⟨Z695,(R u63 Z2385 63),Z695,Z695⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u107 Z1781 107),Z3641,(R u107 Z1781 107),(R u107 Z1781 107)⟩,⟨Z2054,Z3951,Z2054,Z2054⟩⟩,⟨⟨(R u82 Z910 82),(R u57 (R u51 Z2499 51) 57),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1231,(R Z3198 u61 61),Z1231,Z1231⟩,⟨(R Z1877 u33 33),Z3762,(R Z1877 u33 33),(R Z1877 u33 33)⟩,⟨(R u98 Z2160 98),Z4164,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2500260 ok2500260)
