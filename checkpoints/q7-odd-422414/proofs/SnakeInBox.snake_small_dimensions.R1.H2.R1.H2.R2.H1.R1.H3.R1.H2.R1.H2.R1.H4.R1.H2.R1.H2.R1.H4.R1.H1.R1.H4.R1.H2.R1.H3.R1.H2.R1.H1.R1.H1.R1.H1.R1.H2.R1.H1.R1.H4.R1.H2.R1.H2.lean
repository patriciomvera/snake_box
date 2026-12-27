import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2532280 : Store4 := (node (node (node (node (node (lf 548871) (lf 581699) (lf 3285391) (lf 16644874360)) (node (lf 12282159251) (lf 1712329) (lf 3539291) (lf 12282159251)) (node (lf 12416589993) (lf 51133398294557) (lf 16643981328) (lf 12416589993)) (node (lf 16443220149) (lf 15906709713) (lf 16241279022) (lf 16443220149))) (node (node (lf 10134610055) (lf 56630151028807) (lf 3359023) (lf 10134610055)) (node (lf 12550627475) (lf 133605361344659) (lf 3178861) (lf 12550627475)) (node (lf 7315267629) (lf 14832836817) (lf 16241279000) (lf 7315267629)) (node (lf 31339772813337) (lf 68727597867061) (lf 12482887738) (lf 31339772813337))) (node (node (lf 9597722763) (lf 15638077641) (lf 3506491) (lf 9597722763)) (node (lf 1400995) (lf 12617996333166656897046) (lf 3424633) (lf 1400995)) (node (lf 3288719377) (lf 2007269) (lf 16643981340) (lf 3288719377)) (node (lf 1414163272303001642) (lf 13872528070710125199448) (lf 868419) (lf 1414163272303001642))) (node (node (lf 5570453523) (lf 14832738507) (lf 3440975) (lf 5570453523)) (node (lf 30239724199943) (lf 136903762043081) (lf 3506559) (lf 30239724199943)) (node (lf 133603213615283) (lf 1630362445917470794) (lf 1335402) (lf 133603213615283)) (node (lf 68723570860077) (lf 14020102025498824769596) (lf 14362165334) (lf 68723570860077)))) (node (node (node (lf 1204359) (lf 598083) (lf 3449251) (lf 16643981414)) (node (lf 14429642887) (lf 63227623530515) (lf 3359079) (lf 14429642887)) (node (lf 1400875) (lf 68725718491165) (lf 1335320) (lf 1400875)) (node (lf 1396146674501828630) (lf 1666395641519816754) (lf 12214362166) (lf 1396146674501828630))) (node (node (lf 13355901063) (lf 56630151012359) (lf 3506479) (lf 13355901063)) (node (lf 14698373275) (lf 1744981) (lf 3482023) (lf 14698373275)) (node (lf 12685025453) (lf 14765719760) (lf 1335324) (lf 12685025453)) (node (lf 66524279136281) (lf 136905641320661) (lf 15369453626) (lf 66524279136281))) (node (node (lf 11476885643) (lf 1663051) (lf 3408193) (lf 11476885643)) (node (lf 1384611) (lf 119311441748119) (lf 3187075) (lf 1384611)) (node (lf 1466419) (lf 1612345848116297766) (lf 12214255651) (lf 1466419)) (node (lf 103916399648923) (lf 13872528070709319761976) (lf 14630469710) (lf 103916399648923))) (node (node (lf 12013723795) (lf 15906611405) (lf 3277139) (lf 12013723795)) (node (lf 100616656707719) (lf 1794139) (lf 1335312) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 1941613) (lf 16644333688) (lf 6863008549520194945170)) (node (lf 8389107741) (lf 139104597410012) (lf 14630559834) (lf 8389107741)))) (node (node (node (lf 1335443) (lf 1745097) (lf 3383707) (lf 16912449642)) (node (lf 48932092846103) (lf 102157552558725185994768402) (lf 3211625) (lf 48932092846103)) (node (lf 58827831894059) (lf 139103053766869) (lf 548888) (lf 58827831894059)) (node (lf 100617327796375) (lf 134156727894226) (lf 12214640694) (lf 100617327796375))) (node (node (lf 40133852274697) (lf 1646665) (lf 3359031) (lf 40133852274697)) (node (lf 1269911) (lf 14832804051) (lf 3473779) (lf 1269911)) (node (lf 26941189349391) (lf 1876069) (lf 639004) (lf 26941189349391)) (node (lf 8120639529) (lf 139104933028053) (lf 136351925076026) (lf 8120639529))) (node (node (lf 43433863553039) (lf 58829979607051) (lf 3522881) (lf 43433863553039)) (node (lf 1876137) (lf 118211594469526) (lf 3416479) (lf 1876137)) (node (lf 63225475784723) (lf 66527500755017) (lf 639011) (lf 63225475784723)) (node (lf 846779546229620890) (lf 136904835801273) (lf 868430) (lf 846779546229620890))) (node (node (lf 14161436819) (lf 12322848423588720623686) (lf 3473751) (lf 14161436819)) (node (lf 3825541159) (lf 12765570287405265141786) (lf 638992) (lf 3825541159)) (node (lf 7852171315) (lf 16980484301) (lf 548910) (lf 7852171315)) (node (lf 103916332548268) (lf 1139544861982818492) (lf 133055537627226) (lf 103916332548268)))) (node (node (node (lf 2617368583) (lf 1876181) (lf 3195173) (lf 2617368583)) (node (lf 32437539397651) (lf 120410819158163) (lf 3359083) (lf 32437539397651)) (node (lf 1417261) (lf 1135028616763703500) (lf 827416) (lf 1417261)) (node (lf 101167352037526) (lf 133605831098546) (lf 133053121708086) (lf 101167352037526))) (node (node (lf 1812062219) (lf 14027399367) (lf 3522871) (lf 1812062219)) (node (lf 352291) (lf 16443482325) (lf 3309941) (lf 352291)) (node (lf 1360112928808026126) (lf 958565) (lf 1875996) (lf 1360112928808026126)) (node (lf 101717040857256) (lf 9298262528114529304756) (lf 14630469699) (lf 101717040857256))) (node (node (lf 44533509398543) (lf 5436448843) (lf 3260741) (lf 44533509398543)) (node (lf 1026919682631073954) (lf 14564384981) (lf 3383707) (lf 1026919682631073954)) (node (lf 92487031301390908245950482) (lf 16712016073) (lf 14630469667) (lf 92487031301390908245950482)) (node (lf 4094124077) (lf 136904768684216) (lf 119861129461846) (lf 4094124077))) (node (node (lf 1237015) (lf 1712209) (lf 3391835) (lf 1237015)) (node (lf 7046897705) (lf 120960977617050) (lf 1875984) (lf 7046897705)) (node (lf 12685058227) (lf 1941713) (lf 827438) (lf 12685058227)) (node (lf 1441222253529727024) (lf 1056893) (lf 1876074) (lf 1441222253529727024))))) (node (node (node (node (lf 548875) (lf 614467) (lf 3293443) (lf 16913309820)) (node (lf 14429642899) (lf 1728595) (lf 3318163) (lf 14429642899)) (node (lf 12416524425) (lf 51133398229021) (lf 16912449552) (lf 12416524425)) (node (lf 1499191) (lf 129757943038128) (lf 16643981358) (lf 1499191))) (node (node (lf 11208351879) (lf 56630687899719) (lf 3408175) (lf 11208351879)) (node (lf 14698111123) (lf 981902380739747986) (lf 3244397) (lf 14698111123)) (node (lf 11879686315) (lf 1810649) (lf 16643981336) (lf 11879686315)) (node (lf 3825655849) (lf 112434676543674628493180980) (lf 117660227125306) (lf 3825655849))) (node (node (lf 11476770955) (lf 15638143177) (lf 3522875) (lf 11476770955)) (node (lf 1466531) (lf 12617969311018801217558) (lf 3449251) (lf 1466531)) (node (lf 3288702993) (lf 57731273482279) (lf 16912449564) (lf 3288702993)) (node (lf 1414163272303001626) (lf 13872528070710125199416) (lf 16241279043) (lf 1414163272303001626))) (node (node (lf 82814444134824463330082835) (lf 15906480331) (lf 3457359) (lf 82814444134824463330082835)) (node (lf 56628540203047) (lf 16711885013) (lf 3539327) (lf 56628540203047)) (node (lf 102816619585683) (lf 1630362445917470762) (lf 16241279011) (lf 102816619585683)) (node (lf 68723570860061) (lf 14020102025498287898684) (lf 133055269191766) (lf 68723570860061)))) (node (node (node (lf 1335431) (lf 630851) (lf 3482023) (lf 16912449638)) (node (lf 14429905047) (lf 63228026216531) (lf 3424615) (lf 14429905047)) (node (lf 32438747504683) (lf 14832853205) (lf 376856) (lf 32438747504683)) (node (lf 1396146674501730326) (lf 1666395641519685682) (lf 12214452278) (lf 1396146674501730326))) (node (node (lf 13356032135) (lf 118210990497927) (lf 3522863) (lf 13356032135)) (node (lf 120409073868947) (lf 6241820755) (lf 3359091) (lf 120409073868947)) (node (lf 15906250925) (lf 63229100089443) (lf 376860) (lf 15906250925)) (node (lf 3825639449) (lf 136905641320629) (lf 12483084346) (lf 3825639449))) (node (node (lf 13624369291) (lf 50033081294923) (lf 3440961) (lf 13624369291)) (node (lf 1482915) (lf 118761685926086) (lf 3219847) (lf 1482915)) (node (lf 32439284441139) (lf 1612345848116068390) (lf 12215148598) (lf 32439284441139)) (node (lf 103366643826858) (lf 136905641238745) (lf 827470) (lf 103366643826858))) (node (node (lf 14161207443) (lf 8707854109071898132620) (lf 3359063) (lf 14161207443)) (node (lf 92370185240710) (lf 12765570287955625001034) (lf 376848) (lf 92370185240710)) (node (lf 8929043885775664726162) (lf 68726792478797) (lf 16912769148) (lf 8929043885775664726162)) (node (lf 95509714816837451367415836) (lf 139104597409980) (lf 15369715802) (lf 95509714816837451367415836)))) (node (node (node (lf 89070240874630) (lf 1876169) (lf 3522835) (lf 136355683172466)) (node (lf 10330573028832560988180) (lf 120410953392339) (lf 3228009) (lf 10330573028832560988180)) (node (lf 58827026554891) (lf 139103053766861) (lf 639000) (lf 58827026554891)) (node (lf 828762948696850582) (lf 134156727894194) (lf 15369420854) (lf 828762948696850582))) (node (node (lf 11275411590) (lf 5436416071) (lf 3408183) (lf 11275411590)) (node (lf 1269903) (lf 16443416787) (lf 3506547) (lf 1269903)) (node (lf 1360113478899417126) (lf 827491) (lf 14362001436) (lf 1360113478899417126)) (node (lf 8120639513) (lf 139104933028021) (lf 138550948364346) (lf 8120639513))) (node (node (lf 43433863536651) (lf 120410282221707) (lf 3547567) (lf 43433863536651)) (node (lf 1482925) (lf 1777753) (lf 3441021) (lf 1482925)) (node (lf 32439284424723) (lf 66527500754985) (lf 1335374) (lf 32439284424723)) (node (lf 102816283967642) (lf 136905574121688) (lf 16241279054) (lf 102816283967642))) (node (node (lf 15944596496403) (lf 12322848423588720623630) (lf 3490135) (lf 15944596496403)) (node (lf 7046766631) (lf 121510733439131) (lf 14362001424) (lf 7046766631)) (node (lf 7852204085) (lf 16980484269) (lf 639022) (lf 7852204085)) (node (lf 138551150149804) (lf 1056863) (lf 136354072559706) (lf 138551150149804)))) (node (node (node (lf 4764852231) (lf 125358554317000) (lf 3260709) (lf 4764852231)) (node (lf 50029725442067) (lf 133605361377491) (lf 3391851) (lf 50029725442067)) (node (lf 4094009387) (lf 6376087639) (lf 1875992) (lf 4094009387)) (node (lf 100617260679318) (lf 2007157) (lf 136351656640566) (lf 100617260679318))) (node (node (lf 2885804043) (lf 14564270279) (lf 3359035) (lf 2885804043)) (node (lf 417827) (lf 9003002018649834406036) (lf 3342709) (lf 417827)) (node (lf 1450033) (lf 1876195) (lf 835612) (lf 1450033)) (node (lf 136351858458792) (lf 9298276040562678857908) (lf 827459) (lf 136351858458792))) (node (node (lf 3422740499) (lf 7315497035) (lf 3293509) (lf 3422740499)) (node (lf 1368103) (lf 136903762043093) (lf 3408255) (lf 1368103)) (node (lf 92487031319405306755432466) (lf 16712016041) (lf 14631067738) (lf 92487031319405306755432466)) (node (lf 4094124061) (lf 2072701) (lf 14362124374) (lf 4094124061))) (node (node (lf 47830433718291) (lf 44535523155985) (lf 3440987) (lf 47830433718291)) (node (lf 11879653543) (lf 120960977551514) (lf 835600) (lf 11879653543)) (node (lf 16443154611) (lf 1941681) (lf 1876014) (lf 16443154611)) (node (lf 175930450870328) (lf 1056889) (lf 16241279077) (lf 175930450870328))))) (node (node (node (node (lf 9518817198302440800262) (lf 680003) (lf 3350935) (lf 868454)) (node (lf 118209782145171) (lf 50033618231379) (lf 3514795) (lf 118209782145171)) (node (lf 15637881001) (lf 68725718605853) (lf 229400) (lf 15637881001)) (node (lf 31339772796967) (lf 1990771) (lf 16912449582) (lf 31339772796967))) (node (node (lf 13355835527) (lf 56630687948871) (lf 3440943) (lf 13355835527)) (node (lf 12550627467) (lf 1089988771796639890) (lf 3342701) (lf 12550627467)) (node (lf 12684992683) (lf 1810641) (lf 16912449560) (lf 12684992683)) (node (lf 3825655833) (lf 112434676557187076642734132) (lf 119859250413626) (lf 3825655833))) (node (node (lf 11476787339) (lf 14564270217) (lf 3277117) (lf 11476787339)) (node (lf 1859747) (lf 12617996333166656798742) (lf 3506553) (lf 1859747)) (node (lf 3288670225) (lf 56631493189671) (lf 376867) (lf 3288670225)) (node (lf 1414163272302936090) (lf 13872528070710125068344) (lf 16643981379) (lf 1414163272302936090))) (node (node (lf 12013707411) (lf 14832771277) (lf 3490127) (lf 12013707411)) (node (lf 56628003266567) (lf 16711885001) (lf 196624) (lf 56628003266567)) (node (lf 133603213631667) (lf 1630362445917274154) (lf 16241680498) (lf 133603213631667)) (node (lf 4094074909) (lf 139104664527069) (lf 136353804124246) (lf 4094074909)))) (node (node (node (lf 1204363) (lf 11953940565911115726914) (lf 3514795) (lf 16241279082)) (node (lf 118209782145159) (lf 50033618214931) (lf 3457383) (lf 118209782145159)) (node (lf 58827026571307) (lf 14832853197) (lf 12214255640) (lf 58827026571307)) (node (lf 1396146124410372118) (lf 1666395090623021106) (lf 117659958689846) (lf 1396146124410372118))) (node (node (lf 7305658333200028598407) (lf 13423403142) (lf 3162419) (lf 7305658333200028598407)) (node (lf 120409073868939) (lf 7852433491) (lf 3391859) (lf 120409073868939)) (node (lf 15906349229) (lf 106994141352965631956762658) (lf 12214255644) (lf 15906349229)) (node (lf 8120639541) (lf 139104664576213) (lf 12483117114) (lf 8120639541))) (node (node (lf 13624500363) (lf 58829979639883) (lf 3473729) (lf 13624500363)) (node (lf 1417385) (lf 118761685926038) (lf 3375485) (lf 1417385)) (node (lf 63225610018867) (lf 1612345298024710182) (lf 12482723875) (lf 63225610018867)) (node (lf 103366643826842) (lf 136905641238713) (lf 1876046) (lf 103366643826842))) (node (node (lf 12013756563) (lf 44535523139599) (lf 3408215) (lf 12013756563)) (node (lf 1384489) (lf 12765570287955625000986) (lf 12214255632) (lf 1384489)) (node (lf 8929061900174174208146) (lf 68726792478765) (lf 12214255662) (lf 8929061900174174208146)) (node (lf 139100906021045) (lf 139104597278908) (lf 14630568026) (lf 139100906021045)))) (node (node (node (lf 1105927) (lf 1745101) (lf 3424537) (lf 138554706460786)) (node (lf 10330573028832560988168) (lf 133605092925651) (lf 3309929) (lf 10330573028832560988168)) (node (lf 102815948431499) (lf 16980353237) (lf 14362001432) (lf 102815948431499)) (node (lf 101167352135846) (lf 134156727763122) (lf 12214648886) (lf 101167352135846))) (node (node (lf 13422895238) (lf 7047028807) (lf 3424567) (lf 13422895238)) (node (lf 10335993998) (lf 14832836821) (lf 3539315) (lf 10335993998)) (node (lf 1360113478899417102) (lf 860261) (lf 14630469660) (lf 1360113478899417102)) (node (lf 136901614297269) (lf 9298276040563618513076) (lf 639043) (lf 136901614297269))) (node (node (lf 43433863536647) (lf 13691871370) (lf 3178821) (lf 43433863536647)) (node (lf 1876141) (lf 66526426882073) (lf 3539325) (lf 1876141)) (node (lf 63225878470707) (lf 13282128667113555558440) (lf 14362001443) (lf 63225878470707)) (node (lf 1548349) (lf 136905574121656) (lf 16643981390) (lf 1548349))) (node (node (lf 29139004497941) (lf 12322848423588720590862) (lf 3539287) (lf 29139004497941)) (node (lf 3825606697) (lf 120960977617098) (lf 14630469648) (lf 3825606697)) (node (lf 7852236853) (lf 139104127393965) (lf 14362001454) (lf 7852236853)) (node (lf 4094107697) (lf 25636634718) (lf 138553095848026) (lf 4094107697)))) (node (node (node (lf 4764917767) (lf 1630279) (lf 3309861) (lf 4764917767)) (node (lf 50029725442059) (lf 120410953375891) (lf 3457387) (lf 50029725442059)) (node (lf 7315234859) (lf 6376087631) (lf 835608) (lf 7315234859)) (node (lf 1515577) (lf 68727597867123) (lf 138550679928886) (lf 1515577))) (node (node (lf 5033287691) (lf 15638012103) (lf 3391803) (lf 5033287691)) (node (lf 811043) (lf 1761367) (lf 3252619) (lf 811043)) (node (lf 3288719405) (lf 1908965) (lf 868380) (lf 3288719405)) (node (lf 1531963) (lf 2039929) (lf 1876035) (lf 1531963))) (node (node (lf 3422773267) (lf 7315529805) (lf 3342661) (lf 3422773267)) (node (lf 30239724216359) (lf 14564384969) (lf 3441023) (lf 30239724216359)) (node (lf 102816619602099) (lf 1117020815994978472) (lf 835619) (lf 102816619602099)) (node (lf 8389107771) (lf 68727329366109) (lf 15369683030) (lf 8389107771))) (node (node (lf 47832447000599) (lf 44535523123217) (lf 3473755) (lf 47832447000599)) (node (lf 12416524455) (lf 120410617757850) (lf 868368) (lf 12416524455)) (node (lf 12685090997) (lf 1908945) (lf 835630) (lf 12685090997)) (node (lf 175930450870320) (lf 3162371) (lf 16242221170) (lf 175930450870320))))) (node (node (node (node (lf 1138823) (lf 811075) (lf 3416479) (lf 16241279078)) (node (lf 12282159239) (lf 63228026200147) (lf 3309923) (lf 12282159239)) (node (lf 8560118009301034123400) (lf 68725718556701) (lf 286744) (lf 8560118009301034123400)) (node (lf 1396146674501828646) (lf 1666395641519816786) (lf 102266795671606) (lf 1396146674501828646))) (node (node (lf 11208417415) (lf 47834057990151) (lf 3457327) (lf 11208417415)) (node (lf 14698111115) (lf 1089990970819895442) (lf 3285391) (lf 14698111115)) (node (lf 15906218155) (lf 1777873) (lf 286748) (lf 15906218155)) (node (lf 8120639543) (lf 139104933028083) (lf 12483076154) (lf 8120639543))) (node (node (lf 13624270987) (lf 8560262142083443769480) (lf 3375425) (lf 13624270987)) (node (lf 10773348927599370633250) (lf 12617996332616565440534) (lf 3539321) (lf 10773348927599370633250)) (node (lf 11879678120) (lf 1612345848116297798) (lf 1335342) (lf 11879678120)) (node (lf 103916399648939) (lf 13872496542763149099064) (lf 14362001486) (lf 103916399648939))) (node (node (lf 10403111059) (lf 15906513101) (lf 3539279) (lf 10403111059)) (node (lf 56628540137479) (lf 1117012018962530504) (lf 229392) (lf 56628540137479)) (node (lf 133602945163411) (lf 1630361895557480490) (lf 16643981347) (lf 133602945163411)) (node (lf 8389107765) (lf 139104664395965) (lf 138552827412566) (lf 8389107765)))) (node (node (node (lf 1335435) (lf 1679561) (lf 3547567) (lf 16643981418)) (node (lf 963870385950048390) (lf 63228026183699) (lf 3506535) (lf 963870385950048390)) (node (lf 32438747488267) (lf 16980353243) (lf 12482723864) (lf 32438747488267)) (node (lf 101717107957911) (lf 134706483585203) (lf 119858981978166) (lf 101717107957911))) (node (node (lf 22541666230281) (lf 14362927238) (lf 3277107) (lf 22541666230281)) (node (lf 981886983751221386) (lf 14564368595) (lf 3424627) (lf 981886983751221386)) (node (lf 26941189349415) (lf 15302680738) (lf 12482723868) (lf 26941189349415)) (node (lf 3825541145) (lf 139104664576181) (lf 133053390143546) (lf 3825541145))) (node (node (lf 1171471) (lf 50033081278475) (lf 3506497) (lf 1171471)) (node (lf 1482921) (lf 118761685827734) (lf 3391869) (lf 1482921)) (node (lf 63225878454323) (lf 1908841) (lf 548899) (lf 63225878454323)) (node (lf 103366643761306) (lf 136905641107641) (lf 835662) (lf 103366643761306))) (node (node (lf 14161240211) (lf 52232104534087) (lf 3424599) (lf 14161240211)) (node (lf 3288670247) (lf 12765570287955624935450) (lf 12482723856) (lf 3288670247)) (node (lf 3825639475) (lf 13429788191944442740780) (lf 12482723886) (lf 3825639475)) (node (lf 139100906021037) (lf 139104060407996) (lf 14630600794) (lf 139100906021037)))) (node (node (node (lf 1543626759) (lf 1876173) (lf 3178789) (lf 138555109113976)) (node (lf 1269787) (lf 133605361361107) (lf 3342697) (lf 1269787)) (node (lf 94569476931722) (lf 16980353229) (lf 14630469656) (lf 94569476931722)) (node (lf 101167352135830) (lf 1099011914909499570) (lf 12214681654) (lf 101167352135830))) (node (node (lf 1138699) (lf 7047094345) (lf 3473719) (lf 1138699)) (node (lf 319523) (lf 16443449557) (lf 3277173) (lf 319523)) (node (lf 1360113478899384334) (lf 893029) (lf 827420) (lf 1360113478899384334)) (node (lf 136901614297257) (lf 9150688575524852891828) (lf 14362001475) (lf 136901614297257))) (node (node (lf 9597698182) (lf 1679437) (lf 3227973) (lf 9597698182)) (node (lf 1876149) (lf 66526426767385) (lf 3359103) (lf 1876149)) (node (lf 63225610002451) (lf 13282196222757233557544) (lf 14362632278) (lf 63225610002451)) (node (lf 4094124085) (lf 136905573990584) (lf 16912449614) (lf 4094124085))) (node (node (lf 12080816274) (lf 12322848423038629232654) (lf 3359067) (lf 12080816274)) (node (lf 7046832169) (lf 990912328639266970) (lf 827408) (lf 7046832169)) (node (lf 12416622771) (lf 1135037413527748780) (lf 14630469678) (lf 12416622771)) (node (lf 175925887434800) (lf 8658067577) (lf 1876070) (lf 175925887434800)))) (node (node (node (lf 9597689991) (lf 47834058006599) (lf 3326245) (lf 9597689991)) (node (lf 50031738724379) (lf 133605092909203) (lf 3539307) (lf 50031738724379)) (node (lf 4094042157) (lf 6376054863) (lf 868376) (lf 4094042157)) (node (lf 3825655861) (lf 66528306159701) (lf 12482797626) (lf 3825655861))) (node (node (lf 2885902347) (lf 14564335817) (lf 3473723) (lf 2885902347)) (node (lf 1368227) (lf 12617996333166656897094) (lf 3375481) (lf 1368227)) (node (lf 3288719401) (lf 1941733) (lf 16241279004) (lf 3288719401)) (node (lf 33539064487979) (lf 66528306077785) (lf 835651) (lf 33539064487979))) (node (node (lf 5570256915) (lf 14027432139) (lf 3408207) (lf 5570256915)) (node (lf 56628003282983) (lf 16711885015) (lf 3473791) (lf 56628003282983)) (node (lf 133602945179827) (lf 58830516477995) (lf 1335398) (lf 133602945179827)) (node (lf 68723570860085) (lf 14020102025498824900668) (lf 14362132566) (lf 68723570860085))) (node (node (lf 47832446984211) (lf 1712333) (lf 3490139) (lf 47832446984211)) (node (lf 15637749927) (lf 1810525) (lf 16241278992) (lf 15637749927)) (node (lf 16443187381) (lf 1712305) (lf 868398) (lf 16443187381)) (node (lf 175930450837552) (lf 3187075) (lf 16643981413) (lf 175930450837552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a30cc29b0595 0x86a30dc201040e 0x1364244461d847e 0x109230fc4470913) (w 0x136422346218986 0x114620784508c47 0x1302312c0970399 0x18a622586278986)) (q (w 0xfd2315c4d90841 0x135a316c41109ae 0x136421d462f89b2 0x18c6205848c8877) (w 0x3f40cb4633869a 0x18be31784be8c6b 0x65a210c6230841 0x97c30e4637833a))) (q (q (w 0x18ee07181328c73 0xfd231ec1650395 0x36c0cd463f89c2 0x190e08881348c83) (w 0x56420b84c90859 0x22c05a4159818e 0x19160d38186885b 0xeea323c1dd03f1)) (q (w 0x754312464982fe 0x192e0bb81688c4b 0x4a326c43b088d 0x1044266464f8aae) (w 0x194625484628823 0x10d2232c48508c9 0x134422446538812 0x195e0fe8655899e)))) (q (q (q (w 0x110232cc4d908ed 0x134421e440d881a 0x1036206847e8cb7 0x4a2adc55b0025) (w 0x101422e465d8ad6 0xfd222ec41f041a 0xc5410d44dd89ba 0xc7c2ec465f862e)) (q (w 0x102c2134661863a 0x113622681370cc7 0xcfc1a081f107d5 0x10c2332c0d501ae) (w 0x18a41e2443189b2 0x199e21884468c53 0xd041f446698316 0x130c237466b867e))) (q (q (w 0x152e2a5801288df 0xfd421384a909bd 0x10aa336c137084f 0x11d409b842b881e) (w 0x19c623784608cdf 0x19ce2c681a70bc9 0x133a33ac3130435 0x188c235467789a2)) (q (w 0x56c200842e88d7 0x155c06c415b8836 0xd041f544018bba 0x15ac06c442f867e) (w 0x101420f45578c06 0xe9c1eb4405818e 0x15ae1a08392883f 0x19e60e680490395))))) (q (q (q (q (w 0x66a33dc0a90169 0x156a33ec0bf0186 0x19fe05480a50142 0x11e2340c3a70725) (w 0x1a16236868389a2 0x86c343c27f0651 0xf641d883590cbe 0xfec2f2468987ae)) (q (w 0xd2c31884708d17 0x10d631084348d1b 0x1886303828b0bd9 0x1a3e0ee81db0a85) (w 0xfd40fe862309ad 0x14ea349c1e90d23 0x16ba34ac5ab03b6 0x161234bc53f03b6))) (q (q (w 0x4a34cc52b03d2 0x19f400945478a8e 0x154e2a980128cfb 0x1a6e19d83410721) (w 0x1382075c0bf01d5 0xd041ea44e1890a 0x136424c469d867a 0x78c08881c48933)) (q (w 0x1a860a081fe8d3f 0xfcc0a0844d03fd 0x12be26184ae8d47 0x111c352c4d90955) (w 0xbf413082548d4f 0x4040a346a985f2 0x1ab632a81fa8d57 0x38c35146af87c2)))) (q (q (q (w 0x1ace26884328d63 0x12aa35ac1490395 0x102426944118822 0x732255c4c107c2) (w 0x70a260c17702fa 0x1ade0fd84d38c9a 0x7340e98125022d 0x132626483fc8d73)) (q (w 0x1aee0638005082e 0x12b235ec10d0226 0x1a9425f44ad89a2 0x1b0608881388d7f) (w 0x7f2361c1a50a29 0x774362c1350842 0x12363c3f30282 0xe2a1fec3ff07fa))) (q (q (w 0x134421143ff873a 0x148a365c43d0d93 0x712366c1a5034e 0x774326c1fb0c9a) (w 0x4442c146cf87e6 0x69c2b646d18b62 0x1b5605482f88da7 0x110a36bc04d03a5)) (q (w 0xe741f0440f881e 0x1b66071834c8887 0x7fa205c40b086d 0x76c35b46db834e) (w 0x7541f646b787e6 0x19d236fc39b0dbb 0xadc1db46758622 0x7ec33381888dc3)))))) (q (q (q (q (q (w 0x1b8e254849c8ccf 0x6041f4443f887e 0x102c24646e587de 0xfa40c083b68817) (w 0x5540e1448d87de 0xd9421f81c48dcf 0x134424d443f8222 0xa92375c4330dd3)) (q (w 0x103c0e046ed8566 0x1b26364849a8ddf 0x61a378c0a903a5 0xae41f746f381c6) (w 0x1bde1cd83c48deb 0x175a37cc34f068d 0x30435c46fb873a 0x8ec11646b983a6))) (q (q (w 0xd3237ec2d1059a 0x126c245836704de 0x108c21284070812 0x9be19581110272) (w 0x122a203c29b05f9 0x18d407544098986 0x126e186821a8917 0x18d6013802b05a1)) (q (w 0xb3a37fc2b50435 0x98417c47018056 0x1c1605180b48e07 0x1c1e16c82dd0435) (w 0x11e2384c2e50435 0x3340dd46b38d66 0xf1435f838a8e17 0x5fc1dc46bf873a)))) (q (q (q (w 0x126a386c3d307b2 0xb541e2470f8616 0x4040dc4711873a 0xd2c205818a8e27) (w 0x1c560bb81b88817 0x4a38bc48b0335 0xc742f545098a12 0x10d40c547198b9a)) (q (w 0x142648454886b 0x6041dd4455841a 0xc742f944c987ce 0x324009471b8baa) (w 0x156c18e85528193 0x1c7e140821a8e3b 0x1c861e983410e19 0x1c8e2c7831d0b15))) (q (q (w 0x1c96289831d0a2d 0x171a393c1650335 0x198633085c90636 0x1732394c19d0329) (w 0x193a395c5dd063e 0x74a396c553063e 0x1174063472f82ca 0x1cc615b83e888bb)) (q (w 0x1cce13f83790436 0x1cd62e8831f0bc1 0x1cde279831f09e1 0x1ce62b9831f0ae9) (w 0x14ca39dc3a707d1 0x1ce239ec5d9013e 0x15ca39fc7370282 0x15da3a0c4f10282))))) (q (q (q (q (w 0x142a3a1c5750636 0x14723a2c56d034a 0x1d140d2874781c6 0xcba3a2c189031a) (w 0xa6c166432f8676 0x1d2e15c83908e93 0xfb2269c4d303f9 0x4141eb474d861e)) (q (w 0x8ec166474f87a6 0x56c063475185a2 0x1c0e38182fc82b7 0xf123a9c1650731) (w 0xe74317c3f50c5e 0x1d5e34184da8eab 0x11523acc3f505d6 0xb32125c24b049e))) (q (q (w 0x12c12a424f85be 0x7ea3adc2f905ea 0xeda3aec3f903d2 0x7ea3afc17b071e) (w 0xdda314c3fb0c52 0x2a40e6437784d2 0xa3414284548ec3 0x1c2617187088ec7)) (q (w 0x11f238fc27f0e3d 0xd9c175849d0952 0x1214259449d849a 0xe4a3b2c47f070e) (w 0x7540e7476782ca 0x1dae07d80ea8ed3 0x13861fa84e108e5 0x136a3b6c4db07e9)))) (q (q (q (w 0x133e1fa84cf09a2 0xf8a3b7c2790651 0xe041e947718caa 0x11ce24284728ee7) (w 0x1d723bac08f0169 0x11c3ba477788a2 0x10e622984388eeb 0x1de61fa818909c6)) (q (w 0xb323bdc1e30a55 0x70a014c2cb0052 0x137c1fa477d83c6 0xb2a254c4a909bf) (w 0xf623bfc029045a 0xb7c1944781836e 0x1e1601380ea8f07 0x1e123c3c195032e))) (q (q (w 0x1e160ca8197019e 0xca23c4c2e70651 0x86c133c26904ce 0x142a3c5c29505be) (w 0x115c106478d8366 0x10f4268876c88af 0x7323c7c1c5087b 0xacc1e947918302)) (q (w 0x116e22d820c8f27 0xe441cc817b0775 0x1e5e0d981fa8f2b 0xd5a3ccc6d303f5) (w 0x1e6e1a3834d01e6 0x11fa3cec2df0efd 0x2b417e447f890a 0x11de3118476890b))))))) (q (q (q (q (q (q (w 0xfa2311c31507d1 0xb643bf43118622 0x10f621e81c28f3f 0x16143d0c3ad0c45) (w 0x5943cc47a387ee 0x118e25484628f33 0x12a61fa875705d9 0x9c23abc65f07d1)) (q (w 0x25c25447a5844a 0x1ea60d986288f4f 0x27c2b786990f31 0x1344223847905da) (w 0xfd426b84db09b2 0x11e618b852b05fe 0x1346266869907c1 0xcba26bc4e1057d))) (q (q (w 0x30c0b6432f818a 0xede1a083b682db 0x5aa1dcc3410771 0x30408b416b8186) (w 0xed61a083b4822f 0x19220b4c0c302d1 0xd041dd44d98682 0xd7619e835c8777)) (q (w 0x1b8226dc0c30c95 0xd043af46498682 0x132615c84c88c97 0xe8a1aac33506a9) (w 0xcd41ab43a38672 0xe9619c83a486af 0xa421b7c33706dd 0x2f41964291840a)))) (q (q (q (w 0x56605d8158865b 0x92a35ec0b90d79 0xc84399424b8406 0x1cce10287628dc3) (w 0x1a4a344c69d0d11 0x100c002469387f2 0x18e2098062800b 0x31a201c417018d)) (q (w 0x106c06344138832 0x31e20e80c6882f 0xfd2106c4590419 0x130c20a43f589c6) (w 0x18e2298062882b 0x124a209c4cb0825 0x12f422b4419897a 0x105e25384168837))) (q (q (w 0x12106c4a70419 0x120c22d40058906 0x2fe05f8012883b 0x4a065c0cb0025) (w 0x30400940c5818a 0x30e06180128183 0x4a229c55f0025 0x14a400944578aca)) (q (w 0x116e2b4801288b3 0x4a241c5610025 0x2c06c401389d2 0x3e00780d88017) (w 0xcb2008c01101b1 0x192a06cc333040e 0xd04264432d8566 0x129e1fc86468927))))) (q (q (q (q (w 0x1e9225ec2810dc1 0x13262b984c3849a 0x1d0c265c4df0ca2 0x9e42bf85770aea) (w 0x160c3bf83f70afa 0xea415c83290b0a 0xcbc1c882b7075a 0x15d4265857e89c7)) (q (w 0x15f42bd821b052a 0x13a61bc87a28997 0x160c294c37d07a5 0xca413c84cb09d2) (w 0xa5415782b30e86 0x15ec10d84e30562 0x1a0c22f44cb8aee 0x132613c84c889c7))) (q (q (w 0xe42274c09f0ef9 0xc2c3ad455f865e 0x15ec10d84cb052e 0x158603883928997) (w 0x1596007800b0185 0x15861c885610545 0xca22b4c09f0d6d 0x15ca23cc27f08f2)) (q (w 0xa0c23c8647863a 0x7ec36e858488f3 0x1144369852b0eba 0x76c0fd464b87ea) (w 0x15bc29581b30dc3 0xfd4228864b02ca 0x11e4191850b0c8e 0x15dc265832f0726)))) (q (q (q (w 0x27c29544798abe 0x160a325c2ff05da 0x13a4295447988f2 0x1d623afc76d0cb6) (w 0xbfc2b98759849a 0xa0c323827f0652 0x15b23b1c57f0996 0x11cc160807d0e2e)) (q (w 0x2403580710c7e 0x15d43a182a30a16 0xa0c3b182d305be 0x132c10a84790abe) (w 0xdc43ab44798aee 0x15ec1fb87638b0a 0x1e661fc85848efb 0x1c4151878b0eae))) (q (q (w 0x1df42c182150af6 0x11e419783910726 0xc5c34344798996 0xcbc10a857b0f2a) (w 0x4ec0fe477d8996 0xf041a7878b8706 0xfd43168451097e 0xfbc0ea8573063a)) (q (w 0x1e5418b827f06e2 0x132c10a832f0af6 0x1df416985830736 0x11723bec57708f2) (w 0x1d121a8c35106a6 0x18b43a182cd00f2 0x13a42b781650ada 0x13542668439081e)))))) (q (q (q (q (q (w 0x5241d385850aee 0x11e43be832f0732 0xd4c0f483e086a7 0x16141cd82ff0a56) (w 0xd4e23c877d074e 0xc742ba84630985 0xca413c85730efe 0x15fc2bb857d06a6)) (q (w 0x9441b6836086a7 0x88c20e8733018e 0x3c40d080e7068a 0x1de40c682c5050a) (w 0x5942b6807d0582 0x15bc37484730872 0x1d7c3b6863f07ea 0xb7c2ba87430a16))) (q (q (w 0xe640a4835305a6 0xcbc2a285710af2 0x15dc26582570afa 0x1df41d385850afe) (w 0x21c3b540e788f2 0xf820d0c197032a 0x45a111c2ff0ef6 0x72c06982518092)) (q (w 0x197c24983bb039a 0x24035871686a7 0x1d1609281f289d3 0x1d7e006806f0d71) (w 0xd4a3b5c62d088d 0x191c31643538af6 0xd4c2b78223099a 0x8542bd865f0b0a)))) (q (q (q (w 0x1a1c1c7839b0aee 0xd4e265847901ce 0x1a0c1f0862505d9 0x15dc316876d099a) (w 0x189617f85850506 0x13543a0845103f9 0x189418e869907c2 0x189617f85850aee)) (q (w 0xc743bdc74103f9 0x133422886590c96 0x15bc11181e309aa 0xa0c2bb852b0c4a) (w 0xd4c1d386870b0a 0x39c1c7839b0996 0xb240cb422388f2 0xf14173819d0da6))) (q (q (w 0x160c169862d097e 0x15dc26582150c8e 0x11e4073838f0736 0x13a42b643538446) (w 0x18fc23982c100fa 0x15d43a182a30a16 0x88c169835305be 0x8540738283071e)) (q (w 0x160a073c4790996 0xe9c3cc422387f6 0x11e4073822306a7 0x7543d4850a81cf) (w 0x15ec2c1879507de 0x70a23cc3910736 0x196c054856f03ba 0x1e0c2c287390eda))))) (q (q (q (q (w 0xca41698479074e 0x25c0a4826304be 0x1c0c1c8839905ea 0x70e1868215065e) (w 0x1a1a23cc25305f5 0x89426b4625861a 0x189416987390ae6 0x70c141829b0aea)) (q (w 0x39e26580e70afa 0xfe43b141c38446 0x39c0e183530af6 0x19c413b40e78996) (w 0xd4e158874a8387 0x132e1c982b30731 0xa8a26bc76b03fd 0x854173462580d6))) (q (q (w 0x118e23182728c97 0x2ba343c08b059d 0x52431b40af8012 0xe6c0ea86288c6f) (w 0x1d7429546d387de 0x97c17a474b8366 0xe1c25784608ec7 0x92e147824a8efb)) (q (w 0x1dfc2ba84c90afd 0x1e8e2b9831d0afa 0x1354228878d03f5 0x16041ce869907c2) (w 0xbfc18a858501ce 0x13562bd821b0b06 0x73c0e580a102d5 0xbac23f848e8f1b)))) (q (q (q (w 0x123e1268225068e 0xa2c2bf85730656 0x1e943ce85748f4b 0x39c2c083d3069e) (w 0xc2c2bb82b105fe 0x86c15c82b50afa 0x7ea3d2c4d50af6 0x1e743a147ab8ed6)) (q (w 0xc2c15884d50f4a 0x9da26ac57b0436 0x195c1f047438ca2 0x195e1ce830503d2) (w 0xf123aac1b30ea9 0xe7418281e90956 0x1e960ea87aa8957 0x107424a47ad87da))) (q (q (w 0x1ec625683868f5f 0x14aa3d6c7ad0b09 0x142c16a81b30956 0x132433882be8957) (w 0xca42bf857d044a 0xa2c2b9850b05aa 0x13243bf85748993 0xa0c073858109aa)) (q (w 0x1ece1ed86988993 0xe6c1c3832b0afd 0x7543d9858507da 0x1db422384ad03f6) (w 0x142c0d9857d0c5a 0x39c2c084d50992 0xd8437184708993 0x934112832b057e)))))))) (q (q (q (q (q (q (q (w 0x15f42b987b38516 0x16141f483690afe 0x39c2c084d50956 0xb642ba82b705a6) (w 0x12ae2bd821b0992 0x13260d987550f59 0x1dfa255c4ab0b05 0x2a417d47558526)) (q (w 0x1d2e3b5874a8f5b 0xbe4033804b0a8d 0xa4c166802905ea 0x151e26a875a8097) (w 0xacc28582d50991 0x16042bd821b0a8e 0x15d22a3c4d501ce 0x15ec10d85470096))) (q (q (w 0x12ac2bb858309aa 0x16143d2874c8a8f 0xadc28581b30e96 0x86c25585770a8e) (w 0x15da255c5830af6 0x12c39c45478c8e 0xb6439c404b8a8e 0x15ec10d84ab0096)) (q (w 0xe742c2404b89aa 0x191e0f487a88957 0x15d422f828b0f61 0xe6c159879d0f46) (w 0xdf42be83d30656 0xb8c07385810652 0x12c26a857b0436 0x1e4a22fc57f0aee)))) (q (q (q (w 0x1e4e3ad874b86fa 0x135422f82e30652 0x12e2bd821b0096 0x117e124809705f5) (w 0x13a226ac3b107d1 0x6041db44e980e2 0x1e96257847a8f47 0xb423b2c76505d5)) (q (w 0x1e8c1f747a9804a 0xa0c16547a387d2 0x101425247b5843a 0x1e8c15a87308f6f) (w 0xb2c03582a68e63 0x5c13b47b9859e 0xe4200bc227058a 0xe4a113c3ad052a))) (q (q (w 0x18414847bb875e 0x128a030c389070e 0x101424b42918832 0x74c0f781168833) (w 0xeec26c87848f7b 0x73c0bc816a8f0b 0x8ac10d47bf83a6 0x15b40d481888f83)) (q (w 0x7fa3e1c14902ca 0x1bc15247c5888e 0x89415f47c785f6 0x1d7e038875e8f93) (w 0x1a643cb47cb854a 0xfd422885830a16 0xa0413f804a8f2f 0x8e43dc47cd8652))))) (q (q (q (q (w 0xdc43d147cf8422 0x1f4612a82fa8f47 0x1d6c152800d00de 0x6cc1cd862e8fa7) (w 0x1f34169850b0992 0x7ea264c5810b06 0xd9c0d981090ed2 0x15f42b7832b0a16)) (q (w 0x11441778097013e 0x1db41fa847f0dd2 0xbfc2c1824d0c7e 0x132418785770a56) (w 0x13262bf85810f2e 0x7ea3b4c1650329 0x6cc36fc62f0dbe 0x1e5c2c183f508a2))) (q (q (w 0x1f563e6850b05a6 0x12dc3ac82850745 0x50c0ba84170afe 0xf240ff81fb01ee) (w 0x13ac16a81b30c5e 0xf6c2a285790a16 0x137431382ff070a 0x13242c183f508a2)) (q (w 0x1e5c3ea830f0aee 0xe6403c87c28287 0xcbc3ac8283059a 0x7ec0ed856f0afe) (w 0xbfc2c1850b0366 0xc3c2bb852b0646 0x137432981430aea 0x13243ea83f508a2)))) (q (q (q (w 0x8ac16741438f2e 0xa161b883e882eb 0x66c0cc817702d9 0xb8416d821a8747) (w 0x132615c870c85b7 0x13ae15a82650c39 0x15be10883590e19 0x7f230ec7c705e9)) (q (w 0x6d41ea479783ba 0x7b41f647c38766 0x90438647c78766 0x15ec2b742418422) (w 0x15dc3e6830d0096 0xd3c390470d8286 0xc3c3e647d5868e 0xe1a386c5770e1a))) (q (q (w 0x1be23ebc4dd095e 0x15f41c182250656 0x102429586930276 0x1be62c2857f09ba) (w 0x1be23ecc2830e05 0xb8c30e863904c6 0x15dc2bd8709061a 0x50c38682df0aea)) (q (w 0x7543c546f98b02 0x98c1f483ef0796 0x111c37c861d0c72 0xb8c16f830d0c5a) (w 0x15ec2bb870d0e12 0x6d41eb46398286 0x1c360c083b88df3 0x12a3c5c123028d)))))) (q (q (q (q (q (w 0x1e0a3edc211042a 0x15d23eec25f04c2 0x1f7e10e82250f72 0xcac26e84090faa) (w 0x15fc2c082e90afa 0x1f563ed81430c72 0x4743cd829106dd 0xd841b3823704ba)) (q (w 0x10243748271068e 0x18fc26e876d08ca 0xf6c2be832b0fbe 0x15fc12687db0faa) (w 0xba40a183bd0af2 0x92a148c5810c72 0xa2c3e4424b850e 0x1152270c4e10f93))) (q (q (w 0x87c295809d0602 0xb0415f82f100f6 0x1194239847f002e 0x15fc12687590c7e) (w 0x95c2ba850b0516 0xa44169870905be 0x15e42bd85810c72 0x5e0a185450ae2)) (q (w 0xe6210fc3ab0df1 0x4b41f642918542 0x9a413182f48543 0x1516189873a84d3) (w 0x15e614d826905b5 0x151231cc1650399 0xfaa2a2c2db0af2 0xdc439d457986e6)))) (q (q (q (w 0x111c3ae46f98436 0x6742c2852b0c5a 0x5c07382e507ae 0x18b4268452b8286) (w 0x13462c2852b0736 0x1f32295c1650f0d 0x134417f80e705ca 0x1a1a268c143002e)) (q (w 0xf4a343c3d3047a 0xb9426883a706b2 0x5e0a1801701ce 0x3aa0a1c2b30435) (w 0x5c41d244d186b6 0x86a3e6c387071a 0x5623eac67509aa 0x98437f415982de))) (q (q (w 0x98614f82cc82df 0xd4a3edc32f0ac1 0xa6417c47df865e 0x1f860aa86668533) (w 0x12ca3f1c2af054d 0x8543d144b388e6 0x1f9614582c08f47 0xb1a3f3c39d0c51)) (q (w 0x7123f4c2eb0d0a 0xc3430e440d881a 0x15ca3f5c70905be 0x5240ca4017802e) (w 0x1fbe32f87a28fdb 0x13ae1f484eb07a5 0xfa23f8c3f9002d 0x1c7c1d883150702))))) (q (q (q (q (w 0x1c7c1d883d30af6 0x1ec423647f38af6 0xfa43e4832b0736 0xa2c1b8857d0afe) (w 0xc8c07385750b02 0x15ec172870905be 0x1ec616987f10b0a 0x15cc3d88223002d)) (q (w 0x22c0dc47b18aee 0xa0c1458575059a 0xe0c19581010eca 0xe9c1d983e50b02) (w 0x15fc1e9824d0736 0xbfc34483590afa 0x1ec4194857b0cbe 0x15dc2b987f10b0a))) (q (q (w 0x1fca2b9c0170446 0x1ec63f88585064e 0x15ce00b82230ae6 0x1d6a3f8c3cb07d1) (w 0xdc410d87f3855e 0x74c03882a48feb 0x45c0f880a905f2 0xecc1e583830252)) (q (w 0x98c12983ef07d2 0xb7c17180e70c3a 0xc3c2bd82e50e12 0x5c2b983f90b0a) (w 0x39c3fa87308fef 0x88a3fac30f0af6 0x18723fbc0170fee 0x1c2416f82e304be)))) (q (q (q (w 0x1fdc11f80e70fea 0x15ec1fc8585061e 0x1e622bdc573002e 0x15cc00b8329061e) (w 0x5c11187b10af6 0x88e15b83b8802f 0x6540cc808102d9 0x1e6604f82ec8ae7)) (q (w 0x3023d8c1b30b35 0x7a42ce47f58092 0x4f409f84028fef 0x4f409f80c68ff3) (w 0x44007854a8ff7 0x1fdc29647fd8b26 0x2c3fe47f7862e 0xadc15783908ffb))) (q (q (w 0x1ffe15782a2856f 0x126a400c17907d9 0x1bc17a449b856a 0xabc312480385f6) (w 0x8940e187c88c4b 0xbc434282be8387 0x1ff62c987fc900b 0x4ae094812b07dd)) (q (w 0x201e0b083ab0725 0x20260e7806d0395 0xbe2405c00d011d 0xda413546758cea) (w 0x132626483d2901b 0x4d2407c2b505f1 0x203c10d48118856 0xb3411d880f8e06))))))) (q (q (q (q (q (q (w 0x694333481385a2 0x5e40f9466787e6 0x199a40bc129102b 0x19a40ff466783b6) (w 0x206e3f182ce9033 0x5a240ec0690185 0x207e1cc839102f6 0x7ea410c36d07bd)) (q (w 0xa7437e46698cd2 0x209614d83989047 0xa6c1c8817b0731 0xfcc3668668904f) (w 0x20660d288188cd3 0x712414c1a50a2d 0x76c0fe482b8d96 0xd963648364905b))) (q (q (w 0x142628a80830a11 0x65a364c3ff0bcd 0x3ac06780fd02da 0x37c35d482f8746) (w 0x1a7430046bb81ca 0x20ce256838a9063 0x61a41ac42b0265 0x1084099483782aa)) (q (w 0x90c11e82ce8843 0x1d3c0be81b89073 0xf9c386483b87ae 0x20bc01183a28e1b) (w 0x1b1e08886c6905f 0xe423cbc1410f2d 0x204327483d874e 0x1c405483f810e)))) (q (q (q (w 0x1ef63de81cc9017 0x210615282b105f5 0x20fc05a4485890a 0x70406d87ec9087) (w 0x1fb6215840f0266 0x6640ca80871039 0x52c0ef81c0908b 0x77e1ba83ee8297)) (q (w 0xdd62f8839d0be9 0x1582333c1550ccd 0x17ba423c3a70c46 0xcac1c448498656) (w 0x21361d387669097 0x4e2427c22504e9 0xc3417d4427884e 0x19b6071866c90a3))) (q (q (w 0xf5a2bdc6f30af5 0x1bce1c9874f0e2a 0xfd238ac0a9039d 0x214e0ee86ef8dde) (w 0x17f4007800b08ad 0xbcc15882a688af 0xfac15c83b690ab 0x132c26c485787de)) (q (w 0x5f40e544d98726 0x1e360f7878c90b3 0xeda42dc2b10545 0xa841f443b78dea) (w 0x1bd60bb88588543 0xca21dac3b70769 0x93413843b785fe 0x18d4015881a90b3))))) (q (q (q (q (w 0x217e3a781b890bb 0xbac10e874308f9 0x2186045867c8e87 0x2d2431c2630e0d) (w 0x5ac0e64865804a 0x207640e80b490cf 0x219a432c08910c9 0x1bec2e948678982)) (q (w 0x140c1ce84fe8df7 0x21ae1ce85f090d3 0x72a436c3a707d5 0x84418c486f83da) (w 0xd641c14871841e 0xc74126846290e7 0x21d61ae838288c7 0xfa243bc71f0651))) (q (q (w 0x93417748798766 0x1ee4004822c90f7 0xe40e2487d854e 0x444315843b026a) (w 0x21fe08883628073 0xbe018802f08b9 0xc6195863309bd 0x2fa22ec07102d9)) (q (w 0xf7a319c0a3014e 0x94c17b44118822 0x8f43bf42f7861a 0x12cc1c648818596) (w 0x19f2259c28b0fca 0x22c21680a50142 0xb2c11e83d89107 0x163416e849a910b)))) (q (q (q (w 0x221e2c9831f0e46 0x1892444c2bd0cc1 0xae438646258592 0x215603788548e1b) (w 0x20fa1bbc33f06ed 0xeb4188483f8116 0x159600885648623 0x1f92221c3f70885)) (q (w 0xc7426147e58636 0x1f3e11f87ce8987 0x15ba3e4c31d0f91 0x10b4421456f8426) (w 0x221617088849087 0x13823cac69b0f29 0xc7424e44e1863a 0x195e1fb8656893b))) (q (q (w 0x2012357c3f90d5d 0xc6c3f448058636 0x1aee05b86ba8fd3 0x1faa1a8c33506a1) (w 0xc7c24747eb85c6 0x1e5e1fc8796891f 0x70a3acc31d0eb1 0xfe442941c3863e)) (q (w 0x1ece18f87b290a7 0x222e26583bb0725 0x1aba3d4c0210f51 0x223e2d9888d83d2) (w 0x2ba448c32b0691 0x224e05a80af800e 0x5b21a5c2250695 0x24075489580da)))))) (q (q (q (q (q (w 0x894305416d82da 0x8b416748978bae 0x226e01081989133 0x2d40cb817b1129) (w 0x227604080c0912b 0x116a44fc1f107d9 0x1804005800f0022 0x178c1ce85e688b7)) (q (w 0x228e12683669143 0x732452c0670399 0x59426c425184a2 0x22a61b983ee914f) (w 0x22ae0b2832f1115 0x15e2456c28b070d 0x1da21dac373076a 0x180a2bcc52b01f6))) (q (q (w 0x22be30085fd073a 0x2c00780110189 0x5742b248b18676 0x22d600880be9167) (w 0x111245bc2b30771 0xe742cd4445882e 0xa6c1c848b98b32 0x22ee14d80288723)) (q (w 0x65a033c06703a5 0x22f60b28769004e 0x9c07488b3032d 0xcb442a83ec804f) (w 0xb4411d86fe917f 0x8c44d423b859a 0x5940ae83b88dff 0x226e25683888773)))) (q (q (q (w 0x110a247c28b091d 0x662267c3f7099e 0x88c1ec48c1811a 0x10441c4422387aa) (w 0x230e0f681cc8823 0x101a3c8c7910ecd 0x1aba462c049009a 0x110a463c1e90d9a)) (q (w 0x50429181fd0caa 0x139428584c903d2 0x14141f982ff047a 0xc34383830b0436) (w 0x148418785250a36 0xc7c28a87250536 0xe7446346558a26 0x22c286856f0a46))) (q (q (w 0xa6c2908655059e 0x1494185821b0a0a 0x1c941868707061e 0x144c18f85150a36) (w 0x674446465585fe 0x231e1e983d90736 0x7a433480e30a15 0x22c28e850d118e)) (q (w 0xb2c166823d00f2 0x86c38385250caa 0xc3418785150a0a 0x144c392831f0616) (w 0x142232ac2ff0a36 0x302284c2bd0112 0x154a334c0110016 0x1734008800f0016))))) (q (q (q (q (w 0x173c071858a918f 0x4441b286429193 0xf4c19083e886cb 0xd041d8871e9197) (w 0x61a465c3831196 0xcac071887f0dd6 0xab43d746eb82aa 0x8d407b835704b6)) (q (w 0xd341b3838d0712 0x44437581330692 0x1b8c31886630656 0x61c21984ad086e) (w 0x174a219c0e302aa 0x38c20546eb80a2 0x118632984608817 0x3c008800b08a5))) (q (q (w 0x4422b47af8bee 0x39406f86bc88af 0x20d641a83f481cb 0x23362cd80e30c11) (w 0x204a04cc0990d75 0x90c30c48138536 0x8fc30c48cf847a 0x5bc44046198472)) (q (w 0xa6c17c8407119e 0x7e621081f8880f 0x31a0c6c1530319 0x31e19c80f102e6) (w 0x3c61a0833d07a5 0x9cc112824d0c09 0xfe43b8417384ea 0x69c26b4771894e)))) (q (q (q (w 0x1c2e069870a89af 0xd52206c40d05dd 0x1b8c1b1435581ba 0x71422f8366919f) (w 0xa8a22fc43b0932 0x1c22468c3990996 0xab41d248d386e2 0xe961d383ec855b)) (q (w 0xf4a21ec1550879 0x8d41ab48d587ca 0x129a46bc349069a 0x50427948d98842) (w 0xdb406c887e91b7 0xff40028403090e 0x7040a5815502a6 0x37421d84990072))) (q (q (w 0x129c46c844701c2 0x236201cc11103ba 0x1b0c01c40d98d86 0x44446d80d901c6) (w 0x15542ed85b70bc2 0x168c2f385750b1a 0x36608885e08073 0xe3206ec1110ddd)) (q (w 0x4ca070c389055a 0x1c40b4410b8216 0x44446d81f88297 0x54e07183fb0bc2) (w 0x54c0b4c1db0a65 0x15d42f286730bbe 0x16320a9c5a30b1a 0x38c2ef41f98d86))))))))) (q (q (q (q (q (q (q (q (w 0x5241978680855b 0x121c1568186890f 0x7e40fb84470862 0xe42c685a302d2) (w 0xe62ba815311b6 0x111c21d80d90381 0x5542ba88db03ee 0x178c36181690b1a)) (q (w 0xe62c685a30072 0x100206cc4d9032d 0x7020a9c1b5036e 0x1740ac41f98222) (w 0xe3202ec1c50382 0x57c3dd41598656 0x121e3db836e855b 0x1a4226cc25b06dd))) (q (q (w 0x125c46b467382d2 0x5f40ca46c3880a 0x54c344417982f2 0x17741b883730e12) (w 0x1bbe197884682a7 0x1b143dbc05109e5 0x44446d81dd07f2 0x179c2e385750bc2)) (q (w 0xfec33948478b46 0x712339c5a30bca 0x127c20781690e7a 0x4442f1832b06ce) (w 0x177c2f086ef049a 0x211c01c81530b8e 0x19cc2ba85a30bb2 0x1cf646d85748ddf)))) (q (q (q (w 0x1cf433946ef8dde 0x1fb424f83668ce7 0x21dc30e83cf0492 0x7542f183b10656) (w 0xfbc39d83e90222 0x54c2ba85df0bc2 0xc3c01c85a30bba 0x127e42386ef0ce6)) (q (w 0x5a63db81690d89 0xfa41be83cb0651 0x127c09d81531196 0xe4377830f0ce6) (w 0x4440b44153908e 0xfcc2ba85c70bc2 0x54c39f81530b46 0x444415864282a7))) (q (q (w 0x14fc1ce854282d3 0x168e0288134893f 0x74a30ec1410db5 0x7fa339c1cd0e8a) (w 0x11140f54145828a 0x11160f4853083d7 0xee236dc2250db1 0x69427246ef8572)) (q (w 0x1ec4286473d89da 0x3c33447458d9a 0x1ec61d385608cd3 0x115a128c2510395) (w 0x14436244578bfa 0x22a23f6c1410f6f 0x17c1fe482b83de 0x14c13682ef05d6))))) (q (q (q (q (w 0x27c298405f80aa 0xdc43f8426d8b92 0x36c0ce81988fe3 0x230a423c13703fe) (w 0xf5a454c00f1166 0x1b4430748c38762 0x232e112834c8da3 0x23662c581a70ba9)) (q (w 0x1ff63fe81a708b5 0x16c246dc0e31121 0x17fc30786130866 0x44430748dd8b8a) (w 0x6041c948df8b62 0x168432185d08303 0x3c005855a91c3 0x13d2008c5eb0022))) (q (q (w 0x15ca2adc5c900a2 0x22841f0417982f2 0x1a02450c5e70bca 0xac37e48e38aca) (w 0x1842472c19905a2 0x1c5a473c5b30222 0x22d2474c5650016 0x15ca007c00f0016)) (q (w 0x204a0b6c78702da 0x15ce14d80a70d36 0x204e28080510ba9 0x101a375c6eb09fd) (w 0x2dc0634407867a 0x213e18f884e818f 0x229242cc31d10b1 0x5743c848a580d2)))) (q (q (q (w 0x90610982408f23 0x121a1dac0d30769 0xc6c0b94487866e 0x22ae06788aa82e7) (w 0x21ea02fc31d00bd 0x8fc120487b863a 0x9060ee8770847f 0x12ca30ec3fb0c39)) (q (w 0xfec26b431b8636 0x135e02384848967 0x1f423b8c0871139 0x1aa415282b1042a) (w 0x2a442e88828fa3 0x206a42ec08b0166 0xfa23d4c7a9004a 0x1174472481b8566))) (q (q (w 0x3426b445d832e 0x220e187832889af 0xc6a3b7c2ff0edd 0x27c2a1431b8656) (w 0x1f9411285ec913b 0x27c2f648b5858a 0x58c06148e58a76 0x177c16a851c91d7)) (q (w 0xf7c182849e91db 0xf8e1ef886b07c6 0x10461ce832b0821 0x10fa24fc08b032d) (w 0x1e44445443f83aa 0x1c9a3c8c165065e 0x1e42245c1650916 0xf9c17d486b814a)))))) (q (q (q (q (q (w 0xcbc026876711a2 0x22a2477c1cd03a6 0x23ba478c1cf03de 0x45445448ef82ca) (w 0x3447748a991e2 0x4240ea86c491df 0x302362c1d3039a 0x23c60e781cd02c6)) (q (w 0x7f222cc0a108b1 0x20fc33e44218842 0xa541ca483f8146 0xa460b3829091e7) (w 0x1a8247ac2250ba5 0xabc44c476b8ed6 0x56244cc2a70422 0x23d430348f78516))) (q (q (w 0x1bf247ac7e5058a 0x6c40a248999132 0x59c2748398828b 0x18b422386de8363) (w 0x13400684848dbf 0x1ef2242c71511e2 0x5ec40048f18186 0x1ef446288ee9003)) (q (w 0x2d2477c1650e5e 0x29c41f48f9808e 0x1bc1cc483f857a 0xcac45148fb80da) (w 0x1e46477879091fb 0x227a269c3f309a5 0x44439a489f8542 0x20b4223843b038a)))) (q (q (q (w 0x14c42d081db0e82 0xfcc39c8153063e 0x21da477c0a9012e 0xb34179829301e2) (w 0x23be477808d05be 0x1d2c3c148ff8cc2 0x2bc3938855054e 0xb7c16682cf0056)) (q (w 0x2447788ff011a 0x111c31588e091df 0x1cdc18f81410d42 0x1bfc0a9819d0e72) (w 0xfcc04380b5009e 0x5240fc48ff91de 0x36c223819b0876 0x4441f9842103fa))) (q (q (w 0x2400387d09203 0x2d401187271207 0x23fc4778087120b 0x86c3ee885091ff) (w 0xb3c07882930456 0x23fc04682df059a 0x214633087dd91de 0xb7c16780251085)) (q (w 0x1f744448851011a 0x24023eec00711de 0x76c39a87390e7e 0x54c18f85310b42) (w 0x2a44824851810e 0x134a428c08710a2 0x36634780d90292 0x20b4195845f088d))))) (q (q (q (q (w 0xfcc2a0861303b6 0x222645388bc89a7 0xfbc422870b03e1 0x1c1c24d83bb04d2) (w 0x1a6c31a82d905ba 0x22ec41383910ea6 0x21443ee80070536 0xb3c14987c084d3)) (q (w 0x1f9a1ddc7070052 0x6ec22e482783d2 0x1494347841088bb 0xfcc28785210a3e) (w 0x16bc35b853e8823 0x16cc35b8542914f 0x150e1f988a70d7e 0x150c0d984110a39))) (q (q (w 0x160c0a084d28823 0x16c4304860f0da2 0x1b1c27f44d38a02 0x16bc30686150dd6) (w 0x140c028826e8a87 0x9be2d986110bae 0x1f9c0ee81e90a5d 0x1f9a137c54304de)) (q (w 0x150e2c085850d32 0x181430581110d9d 0x6742a1826f0b56 0x134c2088149032e) (w 0xeec43a87a306d2 0x117406980d7028e 0xbcc19382d305ba 0x10b414182cf012e)))) (q (q (q (w 0x36c07486350056 0x1f7400483a3105e 0x21441978269011a 0x954131838284d3) (w 0xc9c0dd82fb020a 0x1c2c35584c10646 0x2d443286ff059e 0x1f7400382690152)) (q (w 0x1984134c851011a 0xb3c14a87c085e7 0x10b21ddc7070052 0x10461798269015e) (w 0x11762f6831d0b9d 0x2a31ac0090f51 0x222438580e9075e 0x104445e87270ece))) (q (q (w 0xebe179808d0fba 0xd0c2f7887f0b49 0x238409b83c9063a 0x112c31584990c4e) (w 0xd0e1f981ff088e 0x1d041e4c31d09e9 0xd0c315c1410933 0x1aac082838306d2)) (q (w 0x1c6c10780e711d2 0x1c9c0ce804f08ba 0xb4c37f870b02be 0x8c0cd8025059e) (w 0xeec13f832f075e 0xbcc13487dd011a 0x1bec18e8374875f 0x1a8435383fe86eb))))))) (q (q (q (q (q (q (w 0xfcc27a85f50be2 0x14c43a0865687ff 0xffc18e85d30bae 0x12c0148283117e) (w 0x52438d83f30e0e 0x7fc35084988097 0x150c1e284c708a2 0xa41b882d306ea)) (q (w 0x85413f82a70706 0x404016822b0096 0x7242b281050206 0x66c385819d02ba) (w 0x10b4208885d108a 0x1c641d786350e36 0x1f74004800707e6 0xa6179808d04d2))) (q (q (w 0x14ba016c68f03f1 0x11ac161404b911e 0xfcc0d982d503fe 0x12c34786ae8207) (w 0x9a61d688f28097 0xe62161c65f0651 0xbf20b3c167053e 0xcc123429f9082)) (q (w 0x94e12982f485e7 0xa62025c1b30095 0x29c39642998146 0x144a17ec803053e) (w 0xc7c2ea43af863e 0x19f21ffc5e5078b 0x2d417d829d008e 0xa76045883f0dfa)))) (q (q (q (w 0x1cb402b80810e09 0x181c34a87e68823 0xd1422f446b8c16 0x20b408884470842) (w 0x14c42d0810303b6 0x1e42e785d50a26 0x11c0a980b5063e 0x1cb405382fb0f22)) (q (w 0xa0c15784e90fa6 0x198401483f30eb6 0x40e39c87350e7e 0x40e081820f0c95) (w 0x1c2420880a708f1 0x198401483230206 0x7a431441038e56 0x14c41ce86468823))) (q (q (w 0x174c2eb85d50a26 0x108222fc153063e 0xe841b686cf0132 0x12c0f482410222) (w 0x175429885a10366 0x172c2da85cf0bae 0xdc4358153063e 0xa41f982910e5a)) (q (w 0x1954330830f05fe 0x40c39f832f0652 0xf1201bc7390e6a 0x12e22f815305aa) (w 0x174c2eb84430ba9 0x112433b88a1063e 0x2a424281d503fa 0xa41f980370096))))) (q (q (q (q (w 0x1954330830f05fe 0xde081873f0652 0xd6412387810065 0xc34185821b006e) (w 0x8bc33081030652 0xeba019c0290e56 0x174a01bc1530096 0x1792025c5cf02b2)) (q (w 0x12c18f85e30d92 0x5240fe84470d4a 0xdc24281d303aa 0xf4c1f482fd009a) (w 0xa0c1598297014e 0xa6439a875b0e5a 0xfcc39f837d06f2 0x1c7c185832704fe))) (q (q (w 0x1984014872b0066 0x12e04288228067 0x4b41c1823d0459 0xc8c40a8817059e) (w 0x1c5438b829d061e 0x10b433e8045105e 0x1bf441f804b0536 0x12e01980290116)) (q (w 0x11c020880d0685 0xc742d24041809e 0x25c06c80998b42 0xa143158041085a) (w 0x1c7444c876701ce 0xcbc38b84e9065a 0x1174014808b0dfa 0x1c6438382dd05a6)))) (q (q (q (w 0x1c6c19487250366 0x10602580330f06 0x29e2fa831d0bad 0x172429885690b41) (w 0x18ac0ed87b681b3 0x15dc27a85350222 0x36418e85ef0b4a 0x8f41e9871b0366)) (q (w 0xc8c39282cf045a 0x52444c848b071e 0x1bf41f9871709d2 0x12c01980290116) (w 0xa7438c40418082 0x22c16787070642 0x104140827f045a 0x1d6a014c0290066))) (q (q (w 0xf24278403384a6 0x14c418e85348083 0x3661f987e08097 0x40e1f986ad07bd) (w 0x1e0c0acc7630eb5 0x180410d423d8536 0x161a120c2df05ba 0x11ac30442538d8e)) (q (w 0x2374071826e853b 0xbf62a1858284df 0x165c27682530ad9 0x15b402880290b3a) (w 0x94e014858b09da 0x1b3414e826f0a85 0x191a129c4d304a6 0x166c296850d1172)))))) (q (q (q (q (q (w 0x182a137c0290b3a 0xa76303853b104e 0x21a4281841109cd 0x140214ec29d0d62) (w 0xbf414e86090d62 0x2d4027826f0d9a 0x94c05487030592 0x94e16987070f46)) (q (w 0x35419f814710e9 0x207a0a3c25301a2 0x203c05480a3065e 0xa40a3829b0d36) (w 0x29c1ba84108147 0x51c1b8848c828f 0x12c38d82d905a6 0x1c1c01487230d9a))) (q (q (w 0x1912129c0a30e32 0x1174137c14901c6 0x10c4197839301ce 0x1d7431484470736) (w 0xa439180a703d2 0x1b4c142429d8096 0x1c1c129829d06e2 0x1c8c38c871b0d9a)) (q (w 0x28e16980290146 0x94e01488870b15 0x180c45784110a71 0xc3c169849b05fb) (w 0xa6c34d849a865b 0x90432a81a9065a 0x17ba196c2d9061a 0xa740a34343863a)))) (q (q (q (w 0xb4c38c865f0096 0x1954196871b0352 0x1742051c0a304a6 0xa43a241a98686) (w 0xa76051832884a7 0xe440f488af0d5d 0xcec1a086030a72 0xbfc186830b0436)) (q (w 0xb0a196c253053a 0x28c196830f0cd6 0x11741378392865b 0xa4391832f0a8e) (w 0x111c1cd83750862 0x12c0f4875d0d5e 0x1c6c0148723034e 0x1c6405182c3014e))) (q (q (w 0x28e14e82ff065a 0x9be10a82970eb5 0x1cac330870f0f11 0xc7c2eb429d8146) (w 0xa7410a87f2865b 0x1cac330870f0652 0xb5428940a38146 0x30c065888a853b)) (q (w 0xa43a2875c8197 0x98604182608687 0xf8a062c0c50195 0x139a065c3f303d2) (w 0xe864348503111a 0x1baa062c2610189 0x38c358834d0656 0x174c18e85f0875f))))) (q (q (q (q (w 0x83c04483ba863b 0x9b40e243bb8426 0x7160ed81110fda 0x2d40e280a50131) (w 0x13c22380790876 0x1ac435081411032 0xfcc0d4854701c6 0x1c7402580290e46)) (q (w 0x198416e82610776 0x187c1d740998082 0xfcc0d485470d42 0xebe02080290e46) (w 0x117404c87b9043a 0x198416e82530e4a 0x160204cc0a30422 0x14435842538956))) (q (q (w 0xcb619685e68777 0xf16299831f0a61 0xf262f1831f0ba5 0xf7e01c831f0b41) (w 0x84414d832f0f29 0x14c437d888c87c7 0x94c1dd86068823 0xeec29d4253873a)) (q (w 0x94c35781e90d32 0x22e444642538742 0x104412980290a5a 0x182a129c0290e8a) (w 0xa42ce85850776 0x1d141d082530bae 0xca41f182ff0052 0x28c04c82dd1106)))) (q (q (q (w 0x182440986b084a7 0x1404014859b0b06 0x94e014874504a6 0xa42c588c9030d) (w 0x163435885de8743 0x5241d0831f00a2 0xa419787390726 0x1abc1ddc39b0743)) (q (w 0x7a439b80290e8a 0xcb41a184470862 0xeec31443e3878a 0xf8c17f832905a6) (w 0x1cdc1ff80290e8a 0xd0c223843103d2 0xeee12983c5065a 0x1f9c22182d3076d))) (q (q (w 0x112433b83bb0792 0x1d1419681e90686 0x94c1e283ff0052 0x189c37b83a0876f) (w 0x1a84223844b0862 0xb4c3e983f30e72 0x1cdc1db830f1106 0x844107825307fe)) (q (w 0xa405187450132 0x5dc19783928133 0xe6c1eb874f0372 0xb7c3c182ff0d5e) (w 0x1c8c33081e9034a 0xa40258725014e 0x1c5440f40a38132 0x3240f9832f118a)))))))) (q (q (q (q (q (q (q (w 0xf4c1d581b9019a 0x9843ce8881110a 0xc8c014829b1176 0x6741cd86ae8193) (w 0x7a41ac83d907a6 0x3241e2832d0436 0xc8c186830b01e2 0x1a7c1ef40c985fe)) (q (w 0x7ce01480970152 0x171c01c80510d89 0x94e39b802907e6 0x24c04a8075005d) (w 0x16d42a8858b00fa 0xcdc1b68253063e 0xe3c3578103060e 0x1cdc01483a10736))) (q (q (w 0x105422384310e72 0x7a439f81fd0896 0x162a017c3f3078a 0x1d6014858d063e) (w 0x24e289831f0a29 0x1ce40f9802f101d 0x111c21d82d30e56 0x1d404981a50eba)) (q (w 0xb9412b8735078a 0xca4395832d0e12 0x26405180c90f06 0x3440dc869c805f) (w 0xd6432f409581ae 0xc8c064c3d30147 0x40e1d38029012a 0x40c19488d30e75)))) (q (q (q (w 0xbc0148099012a 0xac410e87b8805f 0x11743ce832b068e 0x13241a7831d0352) (w 0x111c24487190cc2 0xc8c05388710eba 0xa439181a50096 0xebc22e41038caa)) (q (w 0x40c18a87b9043a 0xa43918661034a 0x1c3a081c6550646 0x40c18780950ade) (w 0xbc04c80290646 0x1f433385a08207 0x1d40148039063e 0x2a43e582f883e7))) (q (q (w 0xf2417181f304a7 0xca433083c50126 0xbc04c81030f06 0x266158877e805f) (w 0xc8438c86610436 0xbc140802f04ca 0x99614a877e8207 0x1a8c358849506a9)) (q (w 0xb5c2dc855b083a 0x195c1e1833706d6 0xc741ba80cb028e 0x189c2a3814104ca) (w 0xd0c224844b0cee 0x1c1c38d83f3014e 0xaa4020866104fe 0x12c01787190e3e))))) (q (q (q (q (w 0xa439186cd0e4a 0xde440d877e8083 0x9fc38f87070082 0x40c38c8661005e) (w 0x1d2c3ce40418352 0xb7c38c802f0e3e 0xe92020c6610082 0xfc2025c3a71076)) (q (w 0x1c7c1d8883b0ee6 0x102053c02f0052 0xba020c02f0502 0x7a428240cb864a) (w 0x1c7c14981588207 0xa6c01980c4828f 0x1040178325064e 0xbc19380411176))) (q (q (w 0xa043aa871e8067 0x10401780c5864e 0x18419585f68353 0xb5c10686a508d2) (w 0xbf41838309088e 0x14e428d888d0686 0x18042fc85fd115e 0xcc0d483310b7a)) (q (w 0x10417480290e8a 0x180c0624033857a 0xce020802f0066 0x51a030c2390595) (w 0xbc019830f0cd6 0x186411f40338082 0x3c4017830f0e1e 0x3c438f40c585be)))) (q (q (q (w 0x8fc3ce8293028f 0x104062823d005e 0x314053803305be 0x10401982df01e2) (w 0xa7c3ba872c8067 0xdc05482991206 0x32c13780330052 0xbc395871f0082)) (q (w 0x1b5c39640378066 0x7b4481829f02d6 0xf1404981f30152 0x56414c86ed0e9a) (w 0x1c7c13783c9006e 0x32c020802f0052 0x9ba01bc0330e56 0xbc140871f0e1e))) (q (q (w 0x29e019872b0082 0x77405380d90791 0xcb42d0807d034a 0xe418f80750126) (w 0x23e201cc0290066 0xbec12f82551016 0xcc0178029064a 0xe403ac0410152)) (q (w 0x7cc02583c88073 0xbc0148327078a 0x10401c830f006e 0xa603a80330126) (w 0x21ec2fa402f8c5a 0x17d2019c6110bae 0x841674037913a 0xa0c3ac4021804a)))))) (q (q (q (q (q (w 0xb3c010822c8073 0x1032020c08b085a 0x12e014809f03c6 0x4443c74075849a) (w 0xfe40ee85d1002e 0x24e014826d0bae 0x44402587ed09cd 0x1e5a025c1dd049a)) (q (w 0x14f427e879908ee 0x1fb2025c0290096 0x17bc27a811103ba 0xbfc3bf82830096) (w 0xa443880170126 0x1a3c206404b87f2 0x17d401b88e7049a 0x24c17f804b0c22))) (q (q (w 0x12e01481bd002e 0x1032049c1b30a25 0xe43bf40a7849a 0xa40718426818b) (w 0x3661ad87808197 0x4a025c3230095 0x444326415980a2 0x144c2e881db0366)) (q (w 0x6a62ea826d0a62 0xa43ac87990a79 0xb34045881e83c7 0x1a0c0f141f384c2) (w 0x13d20f1c0290eda 0x196c29a85ef038a 0x7cc141876d03c6 0x5c0d482ff065e)))) (q (q (q (w 0x17520d4c029037a 0x76c05341c587f6 0x150430786d1013e 0x29e01481bd07f6) (w 0x7ca0f1c3fb0be5 0xbfc05341f38506 0x6a60d481c503c6 0xb3440f80690731)) (q (w 0x236046817480d3 0xcbc1c9818f0de5 0x3c420f865f1072 0x6a40bac3a707a6) (w 0xcbc03441a98096 0x83616e865e80d3 0x12c0d4822d8cca 0xe42fc404b837a))) (q (q (w 0x165a01cc5cd0d36 0x1d6430784fd0c3a 0x114401480170ef6 0x185a0d4c02907ea) (w 0x16b20dec3f907f6 0x6f417f85a1018a 0x1d9c0b28784818b 0xcbc14181a90473)) (q (w 0x3140de82ff0efe 0x18120d4c04b10e2 0x61c46480e30eb2 0x52417f87450fee) (w 0x10e41768097039a 0xbfc3b683f50d06 0x39c11c802903aa 0x6a43bf832f0506))))) (q (q (q (q (w 0x6f4438804b018a 0xc8c43880990632 0xa43a287aa8133 0x6a622285d6818b) (w 0x1dda0e6c2b10f3d 0x122a11ec3f5034e 0x22c11fc7270e02 0x8e411e858e84cb)) (q (w 0x6f4438832f039a 0x17cc02585a50bea 0x26601480990a6a 0xe6c1eb819d0eb9) (w 0x196422884cd07c2 0xfe40f482eb0902 0x16b42d9852f049a 0x8e601485a50b42))) (q (q (w 0x1bcc1c787a70ce5 0xcbc403828305be 0x1d7211ec79d0052 0x18b422382999052) (w 0x8f42fa85350b1e 0x2c411f423d8052 0x201c11e81650ce6 0xcbc3ce82830472)) (q (w 0x26417f804b05be 0x14413b423d90e2 0x175c3088503049a 0x11f410e865107f2) (w 0x25c05882ed059e 0xb7c379838f0ce6 0x87601488070506 0x87211fc3f90be9)))) (q (q (q (w 0x39c11e823f04ca 0xcbc02582ff0472 0x21c416f879d0506 0x38c27640998132) (w 0xa0c3a1421d89f6 0x8e601482cd059e 0x8f62d087590b59 0x9343ac87b504ed)) (q (w 0xfec3ac42658052 0x169417f81750b62 0x83403482830b5a 0x12c04c85a10b52) (w 0x5c3b584f080d3 0xa7e0e288d90052 0x17ac30083fb0071 0xa43b584fa8073))) (q (q (w 0xb2e01484dc8563 0x1d6424184930cf1 0xe6416782830456 0x62c0a480790726) (w 0x38c16586530c8a 0x98419782ff0562 0x504226861c84c3 0x156c2f684f501c6)) (q (w 0x1dac280426184c2 0x83432f86cd04c2 0xa404c82ff0072 0xa40348017053e) (w 0x4dc03c843480d3 0x204c12681410472 0xfec30788cd0a02 0x1a40f182398d9a))))))) (q (q (q (q (q (q (w 0xe41068017053e 0x1a6014809905fe 0x1944132805109d9 0x166c2cb83fb09be) (w 0xe410680690b1e 0xa7c04c82ff002e 0xa425940398052 0x98601484a880d3)) (q (w 0x26401c82df02e9 0x5d645888e28073 0x8f62d883fb0479 0x8b411e832f03e5) (w 0x12c2d2809905fe 0x18f404687f483e7 0x124c32f820d0c72 0xcbc0b387670682))) (q (q (w 0x59e0f980390132 0x18f20f9c70b1179 0x197a024c6390092 0x16a41d3822d0d0e) (w 0x2640b380390096 0x8b631281968097 0x59c025832f1099 0x21f201cc0990072)) (q (w 0x12e01c877f039a 0xbba0b3c029057d 0xa417641cd8052 0x99601482ea847b) (w 0xb1a14fc0290589 0xa416042b18052 0xb0601482f0857f 0x9d2139c02904e5)))) (q (q (q (w 0xa413842758052 0x9de014827684e3 0x1de2162c0290d25 0xa431742c78052) (w 0xbae01483f485af 0x18fa176c0290ed9 0xa426f42ef8052 0xbf6014876485e3)) (q (w 0x15ea00bc029002d 0xa442943078052 0xc3601487988613 0x1f5a018c0290061) (w 0xa426743198052 0x37601480dc863b 0x20d218fc0290d21 0xa433643278052))) (q (q (w 0xcc6014878e865b 0x22d219bc0290879 0xa43b543438052 0xdae01488f486ab) (w 0x115a014c0290dbd 0x1d3c1eb83ed02fa 0xdc41b9821b0762 0x1c3c025436d8bfa)) (q (w 0xec41b683e88097 0x1a5c04f816886db 0xd821bac53f0b5e 0xd1406f827b090e) (w 0x4dc13b827303ca 0x10ac32886e303ee 0x21ec240847d08a2 0x1bac1ba81cf012e))))) (q (q (q (q (w 0x115c08c812309fe 0xf941c1813b0202 0x9340ce817f0e1a 0x17c429f868907a6) (w 0xc3c191832506b2 0x174c2b182ff0cbe 0x18542c086070c1a 0x1aea06fc5fd07f2)) (q (w 0x6ac0724345821a 0x10ac0fb8135026e 0x9dc146846708a2 0x396112824d100a) (w 0x4d409b81ab0689 0x119c228842b03ee 0x39413b809b013a 0x1f2c36a85f1049a))) (q (q (w 0x894375853f03e2 0x178c0ea81290a42 0x21e41f782d305c6 0xdfc1bd83290f06) (w 0x174c2e185fb0276 0x18542c086070c1a 0xe0a04dc0df07f2 0x27638f887711a6)) (q (w 0x39610882e306d9 0x21dc04e87f10e11 0x185406f809b01ca 0x1be204dc5fd07f2) (w 0x69420540df8cd6 0xa36239829e81cb 0x9d21a2c3f90bcd 0x89403e818908c2)))) (q (q (q (w 0x146c2e6859300a2 0x1c7c27c85f70bba 0x98c3d6427584f2 0x1c240dc81010706) (w 0x5dc26d8275012a 0xb7c0a4819d07a2 0x5de1fc859c812b 0x182a131c3f90a49)) (q (w 0x1a340b3427587f2 0xdb41fc889686db 0xd140bb827501c6 0xb4c04a83d5069e) (w 0x103c016409585be 0x225c2d9816708ea 0x1d9c1a283f90c22 0x52403880e7012a))) (q (q (w 0xa0c19783930ac2 0x37c16f82d30abe 0x8b41cb407185ca 0x8b61fc8602812b) (w 0xa7a1b2c24d06c9 0xdb603e80e30cde 0x7e632186cb03f1 0x25c01b87d902cd)) (q (w 0x1a3c212816908de 0x184447385b3026a 0x1ffc319867286eb 0x1d4c3b483b9117a) (w 0xdb42ce81b106ea 0xfe444b85030282 0x9d41a2832f05a6 0x175c028850286f7)))))) (q (q (q (q (q (w 0x98c1bd837f87f2 0x37c16f80e70e12 0xf3c1d5834105ca 0x37e0a3807180e2) (w 0xca2073c3f90bad 0xca2038c07101be 0xea4294807105c6 0x1c604d807105c6)) (q (w 0x37e03e822501c9 0xf64072c7130705 0x39c0bb80df069e 0xdc2d940df84c6) (w 0xce23f83f90066 0xfe4308802d0b65 0x1d4c0a480330882 0x37c0d882a311a2))) (q (q (w 0xd1413a801705fe 0x1c41a985610756 0xd4c10d82670136 0x1c4116809b065e) (w 0xce1fc8610805b 0xc8c03888710059 0x26c038809900e2 0xb43ef871e805b)) (q (w 0xb611680710136 0x33408083770705 0x26611782f2806f 0x5a206fc08b010e) (w 0x1844281868f0282 0x7c12341478b66 0xfe40a34169804a 0x5a405a80970152)))) (q (q (q (w 0x30c2b98098828f 0x37c1bf81470e2e 0x5c01b81b90522 0xf4c1ec83ab065e) (w 0x1c3c172828106b2 0x1c404d822d005a 0xc5418787da805b 0x3c40644147874e)) (q (w 0x3261d3814705be 0x1c604d8071005a 0x21dc19482150f25 0x5cc2f0414781e2) (w 0x213c2ec4173849a 0xd640a141778bda 0x1bf20a1c3d907ae 0x211a0d8c00909d2))) (q (q (w 0xbaa117c4510856 0xfec014426388a2 0x99e45e885c8053 0xca2033c16300cd) (w 0xbce1f4829186f2 0x99c0cc4377855e 0x982133c0890142 0x9e4138437b8516)) (q (w 0xe8614582c0872f 0xea60a987c70801 0x8fc126837f0385 0x1fac00b860b0c22) (w 0xb4c0168385045a 0x39c0de82df068a 0xdd4129823e875f 0x140c1bf81410386))))) (q (w 0xb4c0168385002e 0x5bc12480e705c6 0xebc44b860b05ca 0xb7c1a2822d0e12) (w 0xb7c3f9037a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,1026919682631073927),(7,1026919682631073959),(8,981883686357368922),(9,80273610948624),(11,46),(16,118761685377159),(19,68915671629080378624761991),(20,1139531660124684344),(22,138555176263794),(23,3383424),(24,4722884455657577693222),(25,16912490602),(27,9298203969773158998185),(28,133605495619799),(32,972895730435285146),(36,1094478076094898315),(37,1026942225572618440),(46,52174511276858908223245567086349860904),(47,64640729236572871077548868048787881999),(48,972895731106586825),(49,130869245464505973024653331),(51,842273747041968275),(52,8120623152),(56,16711164018),(58,309517351981630540618521722909),(70,972895730502393991),(73,8120811577),(74,604188189753717388217981264050),(76,70125667494973017616089222),(77,136905439060082),(78,76473745614134475298078896),(81,1139547610560626909),(83,9150166075495510827067),(87,119859250946183),(95,91819019944070),(96,94018043199622),(97,98416089710726),(98,136351656706108),(99,1819518574713471015),(100,139104933011677),(101,4722830383870988599310),(108,136903694672041),(110,4722848401019082522671),(111,70125667467947570353209495),(112,921139219441970303187357696050),(114,8707908152266084237492),(115,16912490574),(117,11275657350),(120,16711983320),(129,8389107736),(133,11142099159290017587238),(139,11544125578),(149,139102986313901),(161,9187505488183814619320),(162,1441222257623244817),(163,136903963402456),(165,950361788171845811),(169,14362820694),(172,5387070839944347246607),(173,2312442300355490579888528234397714),(179,1540279456911474758),(180,8560262142083443318919),(181,1089971177462849682),(182,8929061902373466046632),(183,16913211521),(185,100953201554156635634098190),(186,76473745663674068514472104),(187,100953349682057477102362638),(188,8929075414271926919334),(192,1094498966950027442),(198,11437247068317056942099),(208,101167352135857),(212,16912072765),(216,118209782136979),(222,16913465473),(226,16644055118),(230,1558296054712582170),(239,1139531665762648237),(241,136354072633434),(245,2515266397298923014271456770277404),(249,9150679538086008168583),(252,32340979549720044596748302),(262,1139536064883138775),(270,100058712563728),(271,1121529912375042229),(273,9298280542513306992820),(275,1139544311555875029),(278,16913309825),(279,130872972157224901929197582),(284,41210449402176008598009927524904525871),(285,8412710711340798935190),(286,1558296054712647706),(287,138553095888986),(288,977399330868134008),(293,2332724719933924086383570313297926),(295,136903627784342),(296,103366643826860),(297,8929215044004330766523),(304,576511335945879578),(305,2629760),(306,1558296054712647754),(307,7932942225992777425031),(308,1139544310817661106),(310,119852002402331),(311,133605428519125),(312,1504246261309063238),(313,1504246261309063182),(314,16912490598),(315,1504245711217672206),(322,139104597278925),(326,1932092624492609558),(328,15906603224),(332,11806898060618396786717),(334,66526426882126),(335,1540279456911376406),(336,139104597278893),(342,1139544311555612853),(344,1540278906820018198),(347,133605831155925),(351,1540279456911474710),(352,1558295504352788506),(353,1139536064547520712),(354,8389001245),(355,576491542320398358),(357,3440768),(363,576527280542253112),(365,1121521666105204940),(373,3539072),(374,3408000),(375,3506304),(376,3473536),(377,139104597278936),(379,986403780873633931),(382,35063091961364546388115530),(387,11437958663447668777010),(388,68723436568618),(390,12765561280206010277917),(392,1139544312226996437),(396,576524531696156754),(397,284758551601751309691830812694),(398,563016481593065532),(399,8590426160),(403,576487143736950822),(406,4722830383871055749134),(407,227),(408,576493741612023834),(411,4722884429816101527578),(417,103371200875429273300230166),(418,138552827453526),(421,13208337187767973437478),(424,2454431560583041301546289728946210),(425,133605831188693),(426,70372502659089),(427,1621361843598065704),(430,136355079848104),(434,267427390608980068933149515790),(437,12618662867560842321942),(438,2089306092919755649107823954173966),(439,1639378441399271468),(443,1139544860909019347),(445,4722884447410435317786),(456,1099011914909573335),(459,1504317179809054790),(464,12765664862997775466522),(465,8929061901822569136274),(466,1139547611231649980),(468,76473745560083579966652502),(474,1139547061408465069),(510,14351864145614343323654),(512,963869287847886934),(513,14315123789751604543522),(514,15089887040847405711394),(515,1094502817254269082),(516,3449191),(519,3547451),(521,14499591230488700059682),(523,14794739135668052885538),(524,13318999609771288756258),(525,14647165200672710262850),(526,14942313105852063088706),(527,1139547611231617208),(533,3547439),(534,118209782169742),(535,16980418748),(536,3383607),(537,19940752678828459972228400124432670767),(540,3547447),(543,57125729955436995786694682),(550,1445681871819423758),(552,3547457),(553,80273610948710),(554,2028448957264014187361744988487686),(556,842258351731556380),(557,1116991675178483832),(561,4722848418062922276878),(562,3514703),(567,3449175),(569,3514711),(571,2842945),(575,3514715),(577,80273610948714),(578,599229175598801197092744413318),(579,37480722140563735033741346),(581,1094477526070378630),(583,2332742055024220950795652145274959),(585,136355885326525),(590,32342381650910976496230442),(591,118209849516210),(595,1441220604195176496),(598,3416435),(599,3449203),(606,139103523512529),(608,102816753819802),(609,100949254004974105169363023),(612,76171514204269013838307544),(613,133605831123122),(616,136904835391622),(618,1139547610761887957),(619,73148092724462484783751307),(620,1639378441399263276),(624,38689869442725882091987023),(625,2842959),(629,76473745668182069678473425),(644,118207634554904),(660,136905573990609),(661,1094477526137757864),(674,76473745663674071132086487),(677,819735405792378934),(681,80273610948686),(683,1135006073687965820),(685,119852807610383),(690,1026919683100868776),(693,133606032556210),(695,1135044011537137865),(700,1094477526137757873),(721,11142189231282564972561),(781,196819561537603),(784,1089990963436904531),(785,139104597410005),(786,119861331779735),(787,3449209),(792,3481959),(795,100615380738099),(796,1094478076094898330),(797,11142297321521979711530),(798,1094478076094898346),(800,100617260548135),(801,11142315338119512449038),(802,1396182408629731366),(804,1117027414004408500),(807,963850593868234838),(808,3481935),(809,3449143),(812,3383643),(814,1134987379708313724),(815,139103523545288),(817,3481903),(818,16980418746),(820,1026919682631098536),(821,16980418780),(824,2810191),(825,1135009922515615898),(826,9335079442422691332250),(829,120409073827982),(830,824241204979908742),(831,102814740168794),(832,1139547611231699122),(833,3416411),(834,2842967),(836,139104932790456),(837,136353804197974),(839,16911933499),(842,12483084349),(846,16711983288),(848,1441222253261217809),(852,120410617364618),(853,12416589996),(857,2842935),(858,103366643761203),(860,102816283836554),(861,2089335797133173826439968242941962),(862,2170465435547780508135207559380998),(864,11142315338119445266446),(865,59485386955573298366970991795922845730),(870,16643465271),(876,13208332681418425950255),(877,108202661326189092844003375),(878,139104597278781),(880,1441222253462618141),(881,3481963),(882,139104060407989),(883,11585073225236054728730),(884,3416427),(885,133048557756431),(886,1103514963975757970),(887,9298262516566905512115),(888,120409074057386),(890,102816753819818),(897,120410617782426),(899,125358889951436),(900,136904500256972),(901,16644513965),(903,125359158419656),(904,930969599781064652067789275161),(907,100617260548230),(911,15302557905),(912,9298280542513307254996),(915,1094477526070509718),(916,100617260679225),(919,1094477526070542490),(920,9335169527061367455961),(921,2028466291749516060052333485178886),(925,1139547611231781084),(926,12214280208),(930,16644489273),(931,30239724199960),(932,1094495120471548054),(933,1121515068766970065),(934,139104597270716),(935,136905573990569),(936,118211594494102),(937,1094498968359362743),(938,986407080080089288),(939,1139544861982884040),(940,4722848418613416312911),(941,120960977617100),(942,175930249510941),(943,14161502355),(944,120409141239986),(947,1099011914909311159),(948,1094477526137757862),(951,14496276561),(952,100616790794378),(958,1508769654561849426),(959,118761685926088),(961,136903963369680),(963,101167352135848),(965,11879669928),(966,76473487157030168680571050),(971,1441220604195102737),(973,891425031574011810672575840326),(976,139104530301141),(977,1139547061408727245),(978,3039579),(982,120960977551547),(983,98967590600806),(984,76473745663672971553325268),(985,284758853980834210783664201807),(989,1139544311555596466),(990,1139513522008572042),(991,8929066404872709161106),(993,1139547610493149365),(994,226507985715248),(996,103367400792108542938767439),(997,1089988771796639931),(998,921139219441970303187357958226),(999,1089990971021205705),(1000,8929210537651897254026),(1001,8929215044004330766540),(1002,76473745632148873740386504),(1005,1099011914372661460),(1009,1089990971155439762),(1010,12618090910408166268950),(1012,27808651550416138681237526),(1014,4722722300228710776849),(1015,9335169527060830462152),(1020,14315123789751940145186),(1021,14905419600110645796898),(1022,9150404814659709632569),(1024,139102986346675),(1028,103366643761299),(1029,117659959222411),(1032,1950085030084952078),(1033,136347495292943),(1034,138551150141612),(1038,806229005225246854),(1039,8966135548799832473746),(1040,114852675792886373519163437),(1042,1094498968963571890),(1045,139102986395821),(1048,15369437304),(1049,1878064824006098994),(1051,11437499272096421175334),(1054,1139547611231699154),(1057,824243403734728790),(1060,981847947598389338),(1061,13651113095330943262770),(1062,9335174031210079281335),(1063,12322888959833724805134),(1066,133055739748507),(1067,9335169527061367193780),(1068,12322906976431257542726),(1069,995415378779332754),(1071,9187577545776107536564),(1072,968374534997622918),(1073,1067478470576758987),(1075,73146948904731627220058258),(1078,1139547611231781052),(1079,1139513522210095274),(1081,1121526063547621552),(1083,125359091286228),(1085,12765628834750780792858),(1088,128107601912018),(1090,1121514518809747640),(1093,9298276039463032750258),(1096,13208386729564038815782),(1097,981886983415644295),(1098,74055635513298410416554126),(1100,8929206034601757261958),(1101,1878064824006230066),(1103,1139544860908798132),(1105,13355924648408021327914),(1106,103366643605651),(1108,76472970648196653763477643),(1109,9298276039460415529129),(1110,13651113095330339184727),(1112,124806650757288),(1113,8412557571359201657000),(1115,1135041812513841332),(1118,1094477526137757831),(1120,968375087236694151),(1121,1139547609419653304),(1123,98967590600782),(1125,13208332681419566997542),(1126,1116992771199459367),(1127,1914089222441812010),(1128,8966135553199758000274),(1130,9335174027911947329752),(1131,108816532174561988472799270),(1133,108203104088588605979025455),(1135,1116994970222714923),(1138,119853613015067),(1141,842273747645841542),(1142,117655865180249),(1144,9334894759099545763974),(1147,111829881547431942942285874),(1149,133605830647955),(1150,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2532280,get4 s2532280 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2532280 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c24880f30825 0x2162079c34d046e 0x8fc13c828b0efa 0xf4c0a383290736) (w 0x5bc1c2822d0992 0xcac1a280e7044a 0x6f4016803304ea 0x1c3c247823e8387)) (q (w 0xd3c1be832905fe 0x9d4019832b0386 0x8b41a280e70ade 0x5bc0de802d070a) (w 0x21dc3a583288067 0x15bc073c77f0096 0x5bc019802d070a 0x16c2016c22d037a))) (q (q (w 0xfec309403387f6 0x6f61fd860e82df 0x15020e1c3fb08b5 0x21ea116c09f07f6) (w 0x1c240de423788fe 0x9d638481c4847f 0x182204dc09b02dd 0xb21a2c3fb0e12)) (q (w 0x19ac0164375897a 0xada190c32106ea 0x1f42cd42b7865e 0xd121bac3fb0a46) (w 0xb4c39883690f66 0xadc04d823f04ea 0x1d6c0f182d90d16 0xad410a82af0432)))) (q (q (q (w 0x1f4a10ac2e3005a 0xbfc132423f861e 0x11b41b486830e62 0x9343e487b30516) (w 0xd14345823f03c6 0x714169802d0e0e 0x3540e14275837a 0x1e8a15ac0d701a2)) (q (w 0xfec2cd42b7862e 0xad415b827486ff 0x9d604d8215005a 0x1a143e443af8e12) (w 0x93414585f704ca 0x17742fc85eb05fe 0x8fc1d785cd0cd6 0x26c10a82d3005a))) (q (q (w 0x7da1d7c27505be 0x14742ca83b7834a 0x147c1db85968773 0x5240d083b90656) (w 0x114425683870716 0xede09d847508da 0x3ec03e81990b15 0xee603c88c70a26)) (q (w 0x3ec03e81990b29 0xee43e487af0a3a 0xa2c1db836b00f2 0x38c22681f686d7) (w 0x47424343b7834a 0x7dc09a83610356 0x12c4228842b0dc6 0x6840a48389096a))))) (q (q (q (q (w 0xcac02883b70b1a 0x17842aa824d01da 0xea428a85df09e6 0xb41ed836b0b8e) (w 0x11b20d5c13b002e 0x17bc1a1832b1136 0x1e438185c90bb2 0x5e40cc87cb0392)) (q (w 0x6840a4856501f6 0x163a0bcc129042e 0xdae28b855b06da 0xdac1d4c25303e1) (w 0x6ac0bc813b002e 0x27412b81d50252 0xe6c1e782170796 0xc5c37283ef050a))) (q (q (w 0xb7c1d7802d06e2 0xb4c10a809b04ea 0x10cc2d0436b844a 0x144c2c581a504a6) (w 0x172c2da85c90ba2 0x94c2ec43b9802e 0xdac1dc425382a6 0x6ac12983bd02f2)) (q (w 0xe6c1e781d50252 0x274169809b04ae 0x1b941f782850796 0xebc18b821706e2) (w 0x85413a82df005a 0x5e41d485ec82f3 0x75404e81290356 0xfbc1cd83cb079e)))) (q (q (q (w 0xc5c1b882850dca 0xb41d7821704ae 0xb7c04d821505a6 0xc1c2cd409b84ea) (w 0xb4c3138653078e 0x5e60a08500813b 0x12fc0d5c3c703ee 0x27422583070862)) (q (w 0x7541f4839b05a6 0x1d1400b802d07de 0x26c1c2807106fe 0x10c026826a813b) (w 0xb0404b86b903a6 0x2740a483990506 0xcbc10d834f08fe 0x4143b481c5049a))) (q (q (w 0xad410a81f101fe 0x1b94121835d019a 0xc841c28071037a 0x10e016809b07de) (w 0x10c22784c50355 0xb4c0f887690e8a 0x7541f4839b0dca 0x414066834f07de)) (q (w 0x90c00b835d01fe 0xb404d838500e2 0x101c0e481f08087 0xb9c02181e3104a) (w 0xb41f786e5042a 0x1c41ae80cd065e 0x10e121809b070a 0x10c04ec3fb0c11)))))) (q (q (q (q (q (w 0x10e04d838500e2 0x15e40a481f90065 0x33600b813b0342 0x3341bf83b70a45) (w 0x70c08083fb1026 0x4ec094809d002e 0xfbc0ea80430706 0x6f4190802d0dca)) (q (w 0x10e04d838500e2 0xb4c1a2822506d9 0x1c1c345837f038a 0x26c1c28071056a) (w 0x1c4409852302f2 0x5e2066c09b070a 0x3fe04d838500e2 0x92412687ad03c5))) (q (q (w 0x194432182770066 0x71423a84710856 0xcc1b281e28343 0x59c14187530eb6) (w 0xcbc04e82250342 0xb4c40980cd01fe 0x1a2c1b481bd038a 0xb402183710e0e)) (q (w 0x26c1c28071056a 0x10e19183fb002e 0x99204dc6710561 0x894145827109c6) (w 0x3961f280e4819b 0x29c34483d30766 0xca4021802d05fe 0x10c3bf87cf1102)))) (q (q (q (w 0x1acc0e640ff85d2 0x38c12682ff0316 0x16b42d58877034a 0x84407f85870a1e) (w 0xb433280170efe 0x22c02182cd00f2 0x10c0a980ff859a 0xf9c43341a1870a)) (q (w 0xdfa0d5c88507a6 0x2c417f81ab0472 0x20c108821310ee 0xb343bf88810116) (w 0xb400b83850086 0x21ec3b782728357 0x108c214868308ca 0xbfc43d41c9849a))) (q (q (w 0xdcc0f7865907de 0x3640fb8401088e 0x1bd435d858d03ca 0x424089810d01c6) (w 0x1440e48135026e 0x1a24279819d0282 0x1a2c2ed85e10bbe 0x10c01681a10356)) (q (w 0xa3c14582050506 0x10c07f41a1802e 0xa0c0d085330356 0xf4a07fc28b070a) (w 0x6ac01941a19102 0x3920d5c68b045a 0x1a2438f8877079a 0xec41d9804301e2))))) (q (q (q (q (w 0x1a2442f80e5805a 0x91a0e4c043005a 0x9432f8325079a 0x15c1f783eb003e) (w 0x1004421837303de 0x13040e480d91152 0x10c2ee81530d12 0x3940d0401f805a)) (q (w 0x72602182cd0116 0x3fc04b81ab003e 0x204a00fc2830516 0x10dc328827707f6) (w 0xdfc3a283750312 0x52405380330ea6 0xcbc0de8399049a 0x27411282ff002e))) (q (q (w 0x1e8443b80390d16 0xba415a8043005a 0xa0c00f807102de 0x194400807681ff) (w 0xc541d682bb072a 0xaf417487da80cb 0x5bc032887707ca 0xad401680ff0086)) (q (w 0x196141801f00e2 0x19434580390521 0x7c038816f01fe 0x1d6a00fc04305d2) (w 0xc3c17a832904be 0x196021802d03c6 0x14a203bc30f028d 0x3c443b83290762)))) (q (q (q (w 0xd1c0f280f281ff 0x194431881f7109e 0xe2425a84b108a2 0x2d405781cb0292) (w 0x4642ad82250656 0x17b406f813b02d2 0x4400b878b0bb2 0x3640e483830132)) (q (w 0xecc07283e707ca 0xd641e985ef0736 0x14d407f865f064a 0x67403b85590bd2) (w 0x10c1de80f10d12 0x7c0328071005a 0xe0416140118506 0xa4200fc33f06b2))) (q (q (w 0xb4021801f11aa 0x1de1d88622803f 0x1dc1f4834110ed 0x39612682fc815f) (w 0x724031807b0bb1 0x1cc1538149012e 0x1aec40481cb039e 0x4dc0f281130b4a)) (q (w 0x145c0fb81350c86 0x16e429a85e90ab6 0x12d4228842b01ca 0xe14008832b070e) (w 0xe6c18782ff00e2 0x1a52031c02d07ce 0x12bc0fb838b0d6a 0x994240847b08a2))))))) (q (q (q (q (q (q (w 0x4403185ed049a 0xe6c18782ff00e2 0x8f2031c02d07ce 0x52404b838b0f4a) (w 0x7da039c1cb039e 0x16b40ed830d08ee 0x18c29e85ef00e6 0x404355878b0232)) (q (w 0x5c38f83830276 0x1c400883d9033a 0xe6c18782ff00ee 0x7c05783e70682) (w 0x10c1e9802d0086 0x1de1e6868880c7 0x1dc1ac833d0ead 0xb4021801f00c6))) (q (q (w 0x121c12e80cc803f 0x70c11d80ed0d16 0x7bc0f688550162 0x5240b883eb03a6) (w 0x2e4084810d06d2 0xe1c24e8361071a 0x29c00b832b0066 0xadc15a83db013a)) (q (w 0x11f4371802d070a 0x934132847b095e 0xbfc008801f037a 0xfa2031c01f03c6) (w 0x18c179407786f2 0x1a2a031c02d0086 0xa0415984c30efe 0xca443b865104f2)))) (q (q (q (w 0xbf41c382ff0962 0x2740de824d0656 0x10c0f180630736 0x18e00f82b50022) (w 0xca443b82b300ed 0x18c174830f00ca 0xb4021801f056a 0x8b4126843e80c7)) (q (w 0xeb40f1836907da 0xb418a826f0f42 0x7c0de806302de 0xc3c05381e280cb) (w 0x5c032887705fe 0xb4021801f056a 0x26a019c01f0066 0x1a2c2618375044a))) (q (q (w 0xeb411381e30ece 0xca443b827904de 0xb402182b50022 0x6f404e806302de) (w 0x196019832f003e 0xdd43a9875f0545 0x93434582250fd2 0xc3c18a81e30072)) (q (w 0xcbc019806505fe 0x5bc0168011037a 0x4600f809d00c6 0x21da00fc8d50705) (w 0x1b405a403389aa 0x3400480570e2e 0x173401940638102 0x440e28043005a))))) (q (q (q (q (w 0xce021832906f2 0x231c2d081230f19 0x67408083b30866 0x162c00b868907a6) (w 0x7c1fd85b50b96 0x174432f8359064a 0x71403883850066 0x173c01685cd0086)) (q (w 0x1cc44940658022 0x171c04c828b02d2 0x37c03182a70392 0x231c1cd83e70246) (w 0x19406c87c307a6 0xc5417f8071070a 0xc9400f830f0b92 0xcc2e6865f06b2))) (q (q (w 0xb40218011038a 0xb601787c48023 0x8f2019c0a51151 0xa2c15840438516) (w 0x1b613181fa80cb 0x9ca038c1ef03bd 0x20cc176407382e6 0x1ee008831e80ef)) (q (w 0xbc204cc65105e1 0x10e4175409b8dc6 0x56a04ec0e3030e 0x61446b405b80b6) (w 0x1440a08136814f 0x38c175842b09e6 0x15d42c685df0b8e 0x60412840af8022)))) (q (q (q (w 0x3360b080d3065e 0x165c145824d0581 0x1cc206fc58f0b16 0x26426140e5841a) (w 0x3ce0ed807a81db 0x3fe112828d05dd 0x12a080c73302cd 0xb2091c78305be)) (q (w 0xc1429e415b8276 0x26c1b341618c22 0x5a60d385b08137 0x1aa20b7c01105d9) (w 0x2ae00680ab0ebe 0x171a0b8c81105d5 0x174c2e885cf11ee 0xabc1eb41738b92))) (q (q (w 0x1920c0c8b7054a 0xc5c0384065844a 0x62604388ea80e3 0xd608382450069) (w 0x41e2f8884b0bdd 0x15da0d5c84b0a79 0x15d42bf857d0636 0x3fc27941bd8b02)) (q (w 0x188415f41c389f6 0x50416240ff81fe 0x70c07f85e70a66 0xb2c23784af02e6) (w 0x4410d82f7037a 0x1e40a482e305a6 0xd640b18181014a 0x1a7411181890116)))))) (q (q (q (q (q (w 0x3fe0b2818f02ba 0xf5c377837d0651 0x5740b2822301fe 0x75403d40ff831e) (w 0x1440e1415d839e 0x12bc215813502e6 0x12140de82cb05d6 0x4ec0ae8109038e)) (q (w 0x36400882d3006a 0x29407f803306b6 0x5940a4869d0116 0x1c0c8818f00f2) (w 0x4417740358312 0xe2c145810681ff 0x5761a185c8820f 0x230a0b1c2b3054d))) (q (q (w 0x7a4273418185c6 0x3f426086688313 0xeac04a821e831f 0xf6204ac1b502be) (w 0xd40cc415f8e12 0x19c09288a4806b 0x63c458856a8323 0x3f40b2872f024a)) (q (w 0x64408b412582fa 0x18e2033c00d00ce 0x5940cb819b024a 0x24033848a824b) (w 0x63e069878c80cf 0x646187870710ed 0x13f201ac0350329 0x6dc01a41958282)))) (q (q (q (w 0xb6412041bd81d2 0x71605284588387 0x1d20e3c3130f45 0xfdc3884075860a) (w 0x5161fd81448393 0xda0e5c0f10991 0x440fe4037820a 0x2b605684d6820b)) (q (w 0xd22042c0850361 0x78441041b1866a 0x39443182fa83bf 0xa4c0c840e5861e) (w 0xc0c180841c8323 0x1ce039817683c3 0x1c220bbc0db0069 0x41c31041e381aa))) (q (q (w 0x16c203bc077095a 0x161a083c50f0366 0x274286416982d2 0x4b439d409d8a3a) (w 0x7a42d9412d874a 0x1c1a0f6c68f0a5e 0x7de3358877050a 0x122a0fcc19d093d)) (q (w 0x44016420d917a 0x87e008837a842b 0x4aa116c01105e1 0x8b2051c0d50146) (w 0x67410a412b8c62 0x28e051813b07b2 0x9ca09dc01102b5 0x14e432f415b849a))))) (q (q (q (q (w 0x8ee1d3874e8473 0x174211ec1db0a61 0x50407942418222 0x197c38f88728487) (w 0xdcc0f180a3062a 0x1c406a882b076a 0x21b40f940a383de 0x12403381270182)) (q (w 0x1260f780a30c7a 0x15ba051c1b30a09 0x42c2014127870a 0x42e0cf81a30ff2) (w 0x14e08780530195 0xd8203fc07f0319 0x5d2087c25904ba 0x107c11d80f102fa))) (q (q (w 0x21340f840f1874a 0x5d6156812d074a 0x5f62d6832b0b55 0x1b6a0c6c1110c75) (w 0x32c165835f0812 0x78e112809904ee 0x1152078c12d01e1 0xa1c451803f0452)) (q (w 0x9dc0878233051e 0x56c3ac832b10f6 0xbc43718651049a 0x176a01fc2ef08fe) (w 0xccc2f485fb115a 0x1dc176410f8672 0x13ec47b84fc80ef 0x1ac092415b89ea)))) (q (q (q (w 0x5943a988d100de 0x28c0e4850480d7 0x186030877e80df 0x172051c6eb02e1) (w 0x5dc099417183ea 0x16040ec811b0b5e 0x198c2c0813d063e 0xb2099c01105e2)) (q (w 0xd52016c13f035e 0x5c405141778022 0x103c2fd85af0222 0x4cc008802d05d6) (w 0x6cc30981a50b32 0x14840ce85810c1a 0x10ac3758136805b 0x36c2c0801105d6))) (q (q (w 0x16640ce802d006a 0x14840d98613034a 0xb40a084fe805b 0x1a8427f402d8b02) (w 0x16041758451005a 0xb54014402d8022 0xc3c17d40a38366 0x544144838c8267)) (q (w 0x128425183fd0836 0x3dc0a8c36f090e 0x8d401e801b0242 0x10ac4488139064e) (w 0x12b4178863105d6 0xcac04d825b05da 0x44403a8504807b 0xf8203ac51f0a26)))))))) (q (q (q (q (q (q (q (w 0x53c1a881dd0556 0x12bc1e081df0712 0xb2c18c84bf099a 0x14941fb839d005e) (w 0x141c016832b0fde 0x147412b851b0a22 0x44400b41218a46 0x77c0d381dd00ba)) (q (w 0xb5c1e080f907ee 0x1c1c09083850a32 0x103c16982dd0a36 0xbc26684bf05d6) (w 0x148c28f850f07ee 0x1d400b413985be 0x4e41cd83910a2e 0x143c090832f0a4a))) (q (q (w 0xb7428d87070a3e 0x1d1203ac2d305be 0x6741cc82c9032e 0xb4c06e82d70292) (w 0x142c1cd801103aa 0x197c1b881f707de 0xb4c287812100ea 0xcbc28f870705ba)) (q (w 0x146c16c82df0a46 0x1d4c164820c80eb 0x4416b8745033a 0x197c3f781f70736) (w 0xcbc38382dd05a6 0x146c16c82df0a46 0x22ac295412180ea 0xe240a481f88273)))) (q (q (q (w 0x67409c802d0656 0x147416582d7095e 0x148c29283f70a3e 0x4e43a282d68273) (w 0xb4c291852507ee 0x4e616f812100ea 0x52428587450139 0xe7401687670726)) (q (w 0x14941fb81390736 0x148c19780750242 0x504272407585be 0x111c08181fd013b) (w 0x148c1fb850b005e 0xa5403041038a4a 0x39a030c32910ee 0x1d428d87830502))) (q (q (w 0xdc0dc41218206 0xe41d587490116 0x15bc14083d302be 0x484025820f06b2) (w 0xde08180750a36 0xe2025c09910b1 0x146c01b8061061e 0x14401f410380ea)) (q (w 0x144428384e50022 0x1474016850b0a32 0x147c289851705fe 0x1d443b830f0206) (w 0x1d52090c0370a36 0x4e603a81210422 0x1d409082110efd 0xd8408e8150829f))))) (q (q (q (q (w 0x8a4181803b028a 0x114425786e30442 0xbc4025875908c6 0xcac04d82eb0596) (w 0x12e43e6403b849a 0xec257822103c2 0xa0c165804b0eb2 0x145c28f832b029e)) (q (w 0x139428280110272 0xc54194851304f2 0x141c28e81210552 0xdc1ed85190a22) (w 0xde081802d00ea 0x312010c02100ad 0x4bc0e0403b8022 0xb203ac155106e))) (q (q (w 0xb542f940c5904a 0xa7c158828b0a2e 0x47618782f88207 0xbaa090c38510ad) (w 0xf7418c412f8022 0xbc437183610eb2 0x154a09cc011049a 0xa6c016414582b2)) (q (w 0x54600881fe829f 0xa9a0acc38502d5 0xe9c016415f870a 0x5c600883c282d7) (w 0xa920d7c2970059 0xe3c01641b9870a 0x5960b2802c8393 0x1bb20efc01103f5)))) (q (q (q (w 0xe1432441e1870a 0x7ce1c2872083e3 0xb1a0fbc7530059 0x1c9c01641f98022) (w 0x7f6113802c83f7 0xb5a017c011005d 0x4416541ff8022 0x89e1a9802c8443)) (q (w 0xb2114c4cb0059 0xe143e942338622 0x9162a2802c8477 0x1382123c3850f9d) (w 0xe141d142498022 0x95e426802c84a7 0xc20e5c3850395 0x4418c40318022))) (q (q (w 0x96e340802c84b3 0xed212ec88b0059 0x1d9c016425f870a 0x9ae436802c84c7) (w 0xb2137c3851129 0x207c01642718f76 0x37600880dc84e7 0x1a8213ac011064d)) (q (w 0x4419642798022 0xa0e00883308503 0xcda143c0110fd9 0xe140b642898022) (w 0x2b61c280ac82db 0xb2146c48b0059 0xe140e3426984d2 0xa3e1c28898838f)))))) (q (q (q (q (q (w 0xb2148c8fb0059 0x4406540398072 0x98600882608197 0x1f4214ac385056d) (w 0xe1411f4297870a 0x8be008822e847f 0xb214dc7b10059 0x32401642a3907a)) (q (w 0xa9600886e08193 0xb204dc0110135 0x4407640cd819a 0x88e1c2822281db) (w 0x3920b9c38502e5 0x49401640e5870a 0xa9e1c287be824b 0xb2154c3850fc5))) (q (q (w 0xe140b1406780ce 0x25604a802c82c7 0xb20c7c385031d 0x44036412d825a) (w 0x836106802c80db 0xfa029c01100a5 0x440f1403f8022 0xe14008807683c7)) (q (w 0x43e1c2810e80ef 0xb2078c0f10059 0x1ac016417582ea 0xf6008803c80d7) (w 0x12a016c0610059 0x4404c404b8022 0x1860ed806c8023 0x266182823701fd)))) (q (q (q (w 0x152a11bc1a500d9 0x69428742ab90c2 0x8b419588ce855b 0x2561978094855f) (w 0x382158c02f088d 0x11bc11042b5896e 0xa4417c42b78fca 0x69c0ff427384e6)) (q (w 0x42c02a83fc83ff 0x1b04029807f03be 0x175430488cd0b62 0x17142ff85670c1e) (w 0x10e421584510306 0xb4c43b4053825e 0x354057805303fe 0x9cc0a78183002e))) (q (q (w 0xe6c0ea8233065e 0xfbc0c1882b0542 0xe0a029c373061e 0x4a43ea835909d6) (w 0x4b40b5826b0626 0x14e1b980d500a6 0x65202ac0510501 0x1fe0aa810501ba)) (q (w 0x42e277814100f5 0x4bc228801700fe 0xc3c1f7882b03aa 0x482029c05306e6) (w 0xfc203fc0d303de 0x63430441218472 0x1842d041298b62 0x29c07040618a62))))) (q (q (q (q (w 0x105c20284b7092e 0xfa053c19f0346 0x168400b88a30262 0x1b40ea83ef05fe) (w 0x16b42d280a7042a 0xf6c2d3859f0a9a 0x12bc20483730232 0x14c11686e30442)) (q (w 0x7fe09f86c2807f 0x5c07181b101c6 0x8842048119042a 0x29c0c281b08467) (w 0xe2405d814d0466 0xfc0f783eb0736 0x10241b9811907b6 0x9d201fc221095e))) (q (q (w 0x38c0c78109032a 0xfc195817d002e 0x1b201fc3bd0306 0x1fc0b480bb83aa) (w 0x13ea03fc37304be 0x69428e416982ee 0x1fc01f801702d2 0x76c144403f8306)) (q (w 0x29a03fc8e50a76 0x27c05c85e91092 0xa9437381c1034e 0x55408c83db03b6) (w 0x1024097840f08a2 0xfc03f8221095e 0xcac29e409f80a6 0xfac1cd81aa8173)))) (q (q (q (w 0x2e4053416986e6 0x5a40ea806d034e 0x1fc04f85270a6e 0x5541108409095e) (w 0x14c08c83db007e 0x14e064812c807f 0xfc02986cd00d9 0x1fe0bb850080a7)) (q (w 0x5c41a7813b0705 0xe6c110862700fe 0xfac15c871f002e 0x75413580d507de) (w 0x1b3401f837300a6 0x14c0ea803f04d6 0xf3c0f8403f86e6 0x1fe257822080a7))) (q (q (w 0x5da04fc079053d 0x69c0ef40b98366 0x4b6187866a8233 0x1ebc19581390b99) (w 0x10042f5828b0aae 0x98c06880d701aa 0x4e62fc833b0682 0x85c30081c303e5)) (q (w 0x7a418e833d0432 0x155c09c8539060a 0x17ac06a80d701a2 0x4e619d834104c6) (w 0x1b40ce81b31061 0xfac0ea813b8a36 0x4e619f83410272 0x7740ed81210c05))))))) (q (q (q (q (q (q (w 0xcfc1a0821303aa 0x48609c85a90276 0x35c0ce869d0ff9 0x180a09cc0d501a2) (w 0x1b43ae81d5085e 0x48409784510272 0x7a429c41218a72 0x34409685570276)) (q (w 0x34609080d501ae 0x86a06ac15f0071 0x34432f40d781a2 0x4b606887068243) (w 0x1c2209cc0d10e3d 0x344005413b81a2 0x57e06882da8017 0x19d20b4c0d10489))) (q (q (w 0x34443b417181a2 0x63e06888b2830b 0x39a013c0d1004d 0x34401940e781a2) (w 0x50e06881428067 0x3a091c0d10245 0x344072400f81a2 0x646068819081cb)) (q (w 0xd2016c0d10059 0x34606981b5004e 0x80c00b81110135 0x1b620cac59f040e) (w 0x16fc09582070402 0x1fc1c641ab8ae2 0x26c08486f080ff 0x81c101819502ca)))) (q (q (q (w 0x6c62e081ab0b12 0xbfc19483970b69 0x11fc080826505a6 0x80407f846508e6) (w 0x153c2dd820b0406 0x82410280030002 0x60d885b90b6e 0x57a001c1950b81)) (q (w 0x4060b580f1050a 0xb4c014819d0419 0x7dc19485c50c4a 0xcbc09c803904b6) (w 0x40d8816504d2 0xa600181ab0b12 0xe412e81390f05 0x59419780cd0452))) (q (q (w 0x162400080290006 0x9da000c1b10356 0x81c03f40038022 0x1902008c001040a) (w 0x524204834d0116 0x81c10080110442 0x460d585890b7e 0xefc1a783d30b89)) (q (w 0x10240b3861b05a6 0x96411084730736 0x814103820101fe 0x442db85bf0002) (w 0x4601c81008003 0x562014c1bd0015 0x344014407f9002 0x9dc02c81508053))))) (q (q (q (q (w 0x8b4328824d0096 0x1572025c12f08a2 0x16605b80bd1196 0x2e005818f10dd) (w 0x6ea05bc1a504f1 0x1af205ec25b04e2 0x400241018002 0x546000841c800b)) (q (w 0xf202fc00100bd 0x10e40c540018002 0x5fc029403d825e 0x35606a885a80a7) (w 0x22420afc1410b45 0x6cc30b412b8256 0x415741678a4a 0xe11280028003))) (q (q (w 0xb420bfc32f04b9 0x35a0cac2cf0552 0x69401e40d78ea2 0xf603c850901c6) (w 0x6600c801b0061 0x57200dc1dd046d 0x6cc152415d856e 0x14b40ed803a8357)) (q (w 0xd8c26c809a8077 0x129425d80e1037e 0x12bc0eb81d9080a 0x3bc095409b8442) (w 0x1b410a809b01ee 0x1942f9409b8656 0x93400140e18c12 0x6c6170812681df)))) (q (q (q (w 0x53c0b581690341 0x686184860a82d3 0x16820dac29d0ba9 0x1962d585a500ca) (w 0x52e12d814b0545 0x129a037c06f0a81 0x114421c840f00ea 0x55c15a407583ba)) (q (w 0x20da080c101082e 0x374071818d03ea 0x4440d080dd82aa 0x7b408c415582aa) (w 0x71c0c8875a8233 0xa942734191861e 0x111c0d3817709de 0x4a20d0c017005e))) (q (q (w 0x183c097842b02f2 0x7aa094c1a1002e 0x10641ab41a1829a 0x47c09f81a08377) (w 0x10e40368215030e 0x4f431d411f825e 0x7940ff41a1821a 0x29c0368215023e)) (q (w 0x15341de83db02fa 0x12bc20480e30b4e 0x4bc21581a10442 0x29e2d685ab0252) (w 0x147a008c1690021 0x4bc21c842b01ba 0x47e28e80dd834a 0x13ea053c0a7002d)))))) (q (q (q (q (q (w 0x20dc00b827901c6 0x4bc21c802f088e 0xb7c3444169814e 0x69408f8016837b) (w 0x52a053c0a702d2 0x29c064825b1002 0x29e0948183065e 0x77c10a81e703fd)) (q (w 0x884204802f088e 0x67c0d186c2823f 0x16cc07181a1023e 0x169c2d6817d0b56) (w 0x1024097842b0a9a 0x1d208fc0a70442 0x554308860501ba 0x111c08c811e80eb))) (q (q (w 0x1d400b80a7005e 0x29c09784390856 0x4fc02d4075802e 0x8540c3818b03ce) (w 0x10e4017844703be 0x38c0d082ad025e 0x16b42d585b3002e 0x10ac03a854d0b4e)) (q (w 0x140a02dc0a7025e 0x1844305818d0282 0x16c053812f0856 0x1e5c2724075802e) (w 0x16c00b80750036 0xbe200dc02f088e 0x3cc2a0405b835e 0x6ac0bb84e680eb)))) (q (q (q (w 0x29e01784470366 0x237c28081410269 0x3ce12085a081bb 0xee00d803b0b0d) (w 0x4662e481b50fc9 0x89407088ed0685 0x5d2070c1030232 0x3f405e4103861e)) (q (w 0xa3c0158252817b 0xae0458085032a 0x2162d0834b0b55 0x48c18783590395) (w 0xb7c1498139030a 0x14f40d5851e81fb 0x90c29e41198b5a 0x90c298411f89fa))) (q (q (w 0x18dc0e0412989e2 0x57c27381db054a 0x111c08f81110252 0x4bc207842b005e) (w 0x37640980dc826b 0x4fe28980b909e1 0x3cc136823d0505 0x52e0e3875a81e7)) (q (w 0x13940ea8111050d 0xacc051874d0a1e 0x4640c8823b02a6 0x4fc0e3830f0296) (w 0x4fe0178447002e 0x1b403d81b30139 0x27600b813f03da 0x140400b814100e9))))) (q (q (q (q (w 0x18203ac09d0b62 0x41c13c40618126 0x144077409389de 0x13bc2d285ab0b5a) (w 0x57c272409d8b42 0x47c053c0a70222 0xac0a9809d0252 0x4bc215803b002e)) (q (w 0x10ac06e403b80ea 0xee00b803b025e 0x1d607f847302b9 0x92411280910095) (w 0x16ac032850f0b5a 0x3fc23984ef0b4a 0x19604d853c8097 0x76c03d814109d9))) (q (q (w 0x5c00d85870a5a 0x1e1c0bd816c8123 0x9ba04dc0d907ae 0x19429d405380a6) (w 0xbc22382a50a6e 0x1d2032c22d0dc6 0x26c0cc82d300f2 0x22c07e824e813b)) (q (w 0x14a06cc0910076 0x5c414280b10166 0xb8c172813b0372 0x14e01d830f028e) (w 0x89409a82d3013d 0x13ec27884ef0136 0x1ec0368141033a 0x3640a9805303da)))) (q (q (q (w 0x3fc239809100c6 0x1682029c0170076 0x4d4025406381e6 0x54c169807500f2) (w 0x14c03180910056 0x194025409f802e 0x16404f809b033a 0x18c41de83db00c6)) (q (w 0x2440158153045a 0x12e01d801700a6 0xf541a781350109 0x65c0a480770736) (w 0xb4c06d807500f2 0x1b40ce809b013a 0xac0a9804b03da 0x5c116863100a6))) (q (q (w 0x462015c0910076 0x3740498061014e 0xbc09784470856 0x89c14d403b802e) (w 0x440b5889f065e 0x24401d802b012a 0x7b408580168023 0x24419781030097)) (q (w 0x172029c03b0056 0x504207811109ee 0x4bc08f80f5027a 0x14c02cc06d00f6) (w 0x6c197810303da 0xac01d8091002e 0xec008804a8077 0xac00b801b00b2))))))))) (q (q (q (q (q (q (w 0x4601d801103da 0x294008401b8152 0xee05080108057 0x42025c1cf0021) (w 0x74c008405383a2 0x1760b2801080b3 0x42030c1150021 0x7dc00840638cfe)) (q (w 0x1d60fd801080cb 0x42042c67b0021 0x1ef4008409184ae 0x2560c780108127) (w 0x42013c0270021 0x2b4008409b84c6 0x27e1468010813b 0x42050c8f10021))) (q (q (w 0x19cc00840a5838a 0x2a635c8010814f 0x42056c2670021 0x94400840338066) (w 0x2ae05580108163 0x42059c0cd0021 0xd4008407180e2 0x3360928010806b)) (q (w 0x4206cc2a70021 0x19c00840dd8ec2 0x126024801080cf 0x42035c06b0021) (w 0x34400840ef8de2 0x3ce475801081a3 0x42014c0290021 0x23f42c5400b8016)))) (q (q (q (w 0x154a008c5950b1e 0x25c05280630132 0x16a031c03b0056 0x7a4082405b8616) (w 0x165a04cc52d0b3a 0xac404c40118022 0x6a411b85128133 0xe841268160814b)) (q (w 0xa6429a40f5843e 0x11fc05280f50bea 0x296097845101fe 0x8c42e385550495) (w 0x48402181cd04c2 0x10e07f847f05fe 0x3f60a6819f030d 0x32c07b810d0375))) (q (q (w 0x401840cb8502 0x85407c81008003 0x12bc00c813100d2 0x434110840911b6) (w 0x10e407180fd0002 0x740024019825e 0x69c322818b02ae 0x6409b87fb0196)) (q (w 0x4bc21c842b01fa 0x236c11a80010226 0x38c01882210812 0x1601381988003) (w 0x660d681e503bd 0x77a00ec3710705 0x6740b181210dba 0xa3c00282cd011a))))) (q (q (q (q (w 0x88a002c049025a 0xd426880eb019e 0xc602b881c804f 0x3640ac80d3022d) (w 0xc405440698152 0x114c01e828e8063 0x22c147403d8556 0x2a608b804a811b)) (q (w 0x2065c14102b5 0x147c28e85070656 0x27414b40018a32 0x11406c409d8156) (w 0x5140f184528157 0x1a2067c5530a96 0x15c05a40ab8156 0x206006808100af))) (q (q (w 0xd64355801f0309 0x39c0de8211048e 0x8740c5401f85be 0x1ba400880b701a7) (w 0x4bc0b784510872 0x1e4099801f0e8a 0x2d40848061009a 0x5c05080ab01b2)) (q (w 0x6242814011806e 0x67400fc17700da 0x1dfc13f814300c3 0x5c16f81270246) (w 0x1d1400f40a18022 0x4400b80a101b3 0x23c05580b48023 0x20c02b40118022)))) (q (q (q (w 0x340184057801a 0x4cc046400d8022 0x15c045867d008e 0x6c40204011885a) (w 0x6cc0bc403185be 0xc4097801f045e 0x22c216804f0022 0x2ec0294011806e)) (q (w 0x3cc06080bf0e52 0x7409d4031801a 0x1a241ad80fb0272 0x760db80350302) (w 0xc3c11f81e106ed 0x2e428a4041823a 0x1ea027c5e509e6 0x7540a480538196))) (q (q (w 0x2d4022804b00b2 0x10402780e100f2 0x88423984af052a 0x5c019801d01fe) (w 0x5c03080268067 0x13940d98500804f 0x1bc00f82c50282 0x1060b3802f097e)) (q (w 0x9c0278045803e 0x3400880310066 0x360068081002e 0x34004800700d1) (w 0xd402480608023 0x21c05a80230052 0x1c2c40a80a8804f 0x654460819b01ca)))))) (q (q (q (q (q (w 0x9400480070042 0x2604380b50046 0x52402581d500a5 0x12bc0248093022e) (w 0x27402780450442 0x21c05a80270012 0x5c00680070022 0x120c031865c800f)) (q (w 0xf4067864e8013 0x8ac073400d8906 0x4604482df059e 0x2dc0d2807d01a5) (w 0x4405780df0002 0x10e422883db001a 0xec07f847f025e 0x1c04b802b0036))) (q (q (w 0xdc0574001802e 0x50404c80a5016e 0x1144000801f0e7a 0x5c00d8097025e) (w 0x1ca40bb4001800e 0xa4006c0bf0026 0xac00e8049012a 0x400b80070076)) (q (w 0xec01580088023 0x177a004c0070022 0x17b2009c5e10256 0x4c07a85ef0256) (w 0x36c0a4834f02e6 0xd405681970446 0x7c23f84af033a 0x34404380ff0442)))) (q (q (q (w 0x44004801b012e 0x600b80070002 0xfc05882ff00fd 0x13d427681d510f6) (w 0x5dc03684fd09e2 0x25c3a280ff08fe 0x400b801b0076 0x30c0064009800e)) (q (w 0x1c01d802b002e 0x13d402180a2801b 0x43c04b84e50a02 0x1c00d8221095e) (w 0x5441cf85f28023 0x31c13e827b0086 0x4dc039811b07da 0x1dc028815f0736))) (q (q (w 0x7540c9814902e6 0x5040bb8105033a 0x14027810f0022 0x1194228842b095e) (w 0xa5407f812f0442 0x54043800b01d2 0x240248117001a 0x6c01d802b012e)) (q (w 0x160038001002e 0x6740568041009d 0x36400680d9003e 0x1c00b8001000a) (w 0x144c0d2858a8003 0x27c074800e800b 0xb240bf807100ea 0x4e40168783025a))))) (q (q (q (q (w 0x194062822901aa 0x174033832f0166 0x4ec07840078002 0x40b580c9050a) (w 0x6c0a7811c8013 0x3bc3b880cc8017 0x36000805d0036 0x2cc035801b014d)) (q (w 0x1e406b400f865e 0xdc40a481c903f2 0x7f41f783ed0162 0x152008c001007e) (w 0x69439e851d0282 0x5c004801f000a 0x24162859c800b 0x1429684ed0282))) (q (q (w 0x11c0424005802e 0xb9c10782551016 0x2c1878133030a 0x7c000801b00b6) (w 0x2600b80050e8a 0x1b427681d50021 0x2400b803902ee 0x419780050e8a)) (q (w 0x61c03e87468017 0xfc058814903f2 0x460978439002e 0x3b417f805f0ff1) (w 0x93405180190006 0x166c296858f0b2a 0x16442c585970a1a 0x11fc0ea80110a92)))) (q (q (w 0x3fc10a806d088e 0x5c00580af005e 0x7c00287450012 0xe0028745002e) (w 0x1d40cb832f0179 0x4001805d0116 0x13424982fa800b 0x6c00680ef01ba)) (w 0xcbc04d806b0122 0x4001805d000a 0xc02e8007001e 0x2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h76 h79 h80 h95 h97 h111 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2532280 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u34 (R u1 Z1663 1) 34),Z3324,Z4150⟩,⟨(R u79 Z550 79),(R u120 (R u112 Z2054 112) 120),Z3741,(R u79 Z550 79)⟩,⟨(R u82 Z1007 82),Z2336,(R Z3916 u72 72),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R u120 Z2897 120),(R Z4031 u87 87),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1752,Z3536,(R u65 Z125 65)⟩,⟨(R u79 Z656 79),Z2109,Z3810,(R u79 Z656 79)⟩,⟨(R u18 Z1089 18),(R u112 Z2472 112),(R Z3937 u76 76),(R u18 Z1089 18)⟩,⟨Z1397,Z2978,(R Z4053 u103 103),Z1397⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1837 98),Z3595,(R u65 Z221 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2193 u59 59),Z3860,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1190 32),(R u98 (R u82 Z2587 82) 98),(R Z3959 u78 78),(R u32 Z1190 32)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z3092 u59 59),(R Z4093 u117 117),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1936 98),Z3683,(R u1 Z426 1)⟩,⟨Z934,Z2257,Z3885,Z934⟩,⟨Z1268,(R (R Z2721 u55 55) u61 61),(R Z4008 u117 117),Z1268⟩,⟨Z1509,(R Z3200 u61 61),(R Z4119 u117 117),Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u34 Z1714 34),Z3333,(R Z4156 u115 115)⟩,⟨(R u79 Z556 79),Z2074,Z3784,(R u79 Z556 79)⟩,⟨Z1023,Z2349,(R Z3921 u76 76),Z1023⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2934 u59 59) u61 61),Z4036,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),Z1765,Z3542,(R u65 Z129 65)⟩,⟨(R u79 Z660 79),Z2117,Z3830,(R u79 Z660 79)⟩,⟨(R u82 Z1113 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3942 u78 78),(R u82 Z1113 82)⟩,⟨Z1404,Z2994,Z4058,Z1404⟩⟩,⟨⟨(R u65 Z237 65),Z1852,Z3615,(R u65 Z237 65)⟩,⟨(R u82 Z901 82),Z2200,Z3866,(R u82 Z901 82)⟩,⟨Z1235,(R (R Z2616 u55 55) u59 59),Z3983,Z1235⟩,⟨Z1479,(R Z3096 u59 59),(R Z4104 u103 103),Z1479⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1948 98),Z3703,(R u65 Z446 65)⟩,⟨Z951,Z2276,(R Z3899 u72 72),Z951⟩,⟨Z1282,Z2753,Z4014,Z1282⟩,⟨(R u32 Z1516 32),(R (R Z3224 u125 125) u128 128),Z4125,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1736 98),Z3341,(R Z4161 u117 117)⟩,⟨Z575,Z2086,Z3794,Z575⟩,⟨Z1038,Z2361,(R Z3926 u76 76),Z1038⟩,⟨Z1381,(R (R Z2959 u123 123) u125 125),Z4042,Z1381⟩⟩,⟨⟨Z159,Z1799,Z3572,Z159⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2148 98),Z3839,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1132,Z2541,(R (R Z3949 u78 78) u103 103),Z1132⟩,⟨(R u32 Z1412 32),Z3003,Z4063,(R u32 Z1412 32)⟩⟩,⟨⟨Z310,Z1872,Z3619,Z310⟩,⟨(R u82 Z909 82),(R (R Z2222 u111 111) u123 123),Z3875,(R u82 Z909 82)⟩,⟨Z1245,Z2655,(R Z3993 u103 103),Z1245⟩,⟨(R Z1498 u125 125),Z3117,(R (R Z4109 u103 103) u117 117),(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1979 u55 55),Z3721,(R u65 Z452 65)⟩,⟨(R u18 Z972 18),(R Z2302 u61 61),(R (R Z3906 u72 72) u103 103),(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),(R u120 Z2793 120),(R Z4020 u87 87),(R u18 Z1297 18)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z3229 u128 128),Z4130,(R (R Z1547 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1742 98),Z3489,(R u1 Z100 1)⟩,⟨Z624,Z2097,Z3801,Z624⟩,⟨Z1076,(R Z2380 u78 78),(R Z3932 u76 76),Z1076⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),Z4047,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1826 98),Z3579,(R u1 Z205 1)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2160 98),Z3848,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),(R Z3954 u78 78),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3016,Z4083,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z363,(R u34 Z1906 34),Z3637,Z363⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2250 112),Z3881,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1259,(R u120 Z2690 120),Z3997,Z1259⟩,⟨(R u32 Z1502 32),(R (R Z3122 u123 123) u128 128),Z4114,(R u32 Z1502 32)⟩⟩,⟨⟨Z512,Z2011,Z3735,Z512⟩,⟨(R u18 Z985 18),(R (R Z2325 u111 111) u125 125),(R Z3911 u72 72),(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),(R u120 (R u119 Z2888 119) 120),(R Z4026 u87 87),(R u82 Z1319 82)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R u63 (R u32 Z3268 32) 63),(R Z4144 u117 117),(R u32 (R Z1628 u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u34 (R u1 Z1666 1) 34),Z3325,Z4152⟩,⟨(R u79 Z551 79),Z2064,Z3756,(R u79 Z551 79)⟩,⟨(R u82 Z1010 82),Z2338,(R Z3917 u72 72),(R u82 Z1010 82)⟩,⟨Z1341,(R (R u120 Z2911 120) u128 128),(R Z4032 u87 87),Z1341⟩⟩,⟨⟨(R u65 Z126 65),Z1754,Z3538,(R u65 Z126 65)⟩,⟨(R u79 Z657 79),(R Z2112 u97 97),Z3813,(R u79 Z657 79)⟩,⟨(R u82 Z1103 82),(R u112 (R u80 Z2474 80) 112),(R Z3938 u76 76),(R u82 Z1103 82)⟩,⟨(R u32 Z1399 32),Z2990,Z4054,(R u32 Z1399 32)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1839 98),Z3596,(R u65 Z226 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2194 u59 59),Z3861,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 Z1196 32),Z2598,(R Z3960 u78 78),(R u32 Z1196 32)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z3093 u59 59),Z4097,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z429,(R u98 Z1937 98),Z3684,Z429⟩,⟨Z935,(R u112 Z2261 112),Z3886,Z935⟩,⟨Z1273,(R (R Z2722 u55 55) u61 61),Z4011,Z1273⟩,⟨Z1510,(R Z3201 u61 61),Z4121,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 Z1715 34),Z3335,(R Z4157 u115 115)⟩,⟨(R u79 Z557 79),Z2076,Z3787,(R u79 Z557 79)⟩,⟨Z1025,(R u112 Z2356 112),(R (R Z3922 u76 76) u87 87),Z1025⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2935 u59 59) u61 61),(R Z4038 u103 103),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),Z1781,Z3543,(R u65 Z130 65)⟩,⟨Z663,(R u34 Z2122 34),Z3833,Z663⟩,⟨(R u82 Z1115 82),Z2499,(R (R Z3943 u78 78) u87 87),(R u82 Z1115 82)⟩,⟨(R u32 Z1406 32),Z2995,(R Z4059 u115 115),(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z238 65),Z1854,Z3616,(R u65 Z238 65)⟩,⟨(R u82 Z903 82),(R (R Z2217 u111 111) u123 123),Z3868,(R u82 Z903 82)⟩,⟨Z1236,(R (R Z2619 u55 55) u59 59),Z3984,Z1236⟩,⟨(R (R Z1495 u95 95) u125 125),Z3111,(R Z4106 u103 103),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),Z1955,Z3716,(R u65 Z447 65)⟩,⟨(R (R Z966 u87 87) u115 115),(R Z2297 u61 61),(R (R Z3900 u72 72) u87 87),(R (R Z966 u87 87) u115 115)⟩,⟨Z1285,Z2761,Z4016,Z1285⟩,⟨Z1525,(R (R Z3225 u125 125) u128 128),Z4126,Z1525⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1737 98),Z3410,Z4165⟩,⟨(R Z588 u16 16),Z2091,Z3795,(R Z588 u16 16)⟩,⟨Z1039,Z2363,(R (R Z3928 u76 76) u103 103),Z1039⟩,⟨(R Z1388 u95 95),(R (R Z2960 u123 123) u125 125),Z4043,(R Z1388 u95 95)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 Z1800 34),Z3574,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2151 98),Z3840,(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2551 18) 34),(R Z3950 u78 78),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1413 32),Z3004,Z4064,(R u32 Z1413 32)⟩⟩,⟨⟨Z316,Z1887,Z3620,Z316⟩,⟨(R u82 Z910 82),Z2223,Z3876,(R u82 Z910 82)⟩,⟨Z1247,Z2656,(R Z3994 u103 103),Z1247⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R Z4111 u103 103),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z460,(R Z1982 u55 55),Z3722,Z460⟩,⟨(R u18 Z974 18),Z2309,(R Z3907 u72 72),(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),(R u120 Z2794 120),(R (R Z4022 u87 87) u103 103),(R u18 Z1303 18)⟩,⟨(R (R Z1552 u78 78) u96 96),(R u63 Z3235 63),Z4131,(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3493,(R u1 Z101 1)⟩,⟨Z625,Z2102,Z3803,Z625⟩,⟨(R u18 Z1081 18),(R u63 Z2394 63),(R Z3933 u76 76),(R u18 Z1081 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2965,Z4048,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1827 98),Z3589,(R u1 Z206 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2166,Z3849,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,(R u98 (R u82 Z2577 82) 98),(R (R Z3955 u78 78) u115 115),Z1182⟩,⟨(R (R Z1446 u76 76) u96 96),Z3017,Z4087,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1911 34),Z3639,(R u1 Z420 1)⟩,⟨Z917,Z2252,Z3882,Z917⟩,⟨Z1260,(R u120 Z2691 120),Z3998,Z1260⟩,⟨(R u32 Z1503 32),Z3177,Z4116,(R u32 Z1503 32)⟩⟩,⟨⟨Z516,Z2015,Z3737,Z516⟩,⟨(R u82 Z997 82),(R (R Z2326 u111 111) u125 125),(R (R Z3912 u72 72) u115 115),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R u120 (R u119 Z2889 119) 120),(R Z4027 u87 87),(R u82 Z1323 82)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u63 (R u32 Z3271 32) 63),Z4147,(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1668 1) 34),Z3328,(R (R Z4153 u115 115) u117 117)⟩,⟨Z554,Z2065,Z3763,Z554⟩,⟨(R u82 Z1011 82),Z2339,(R (R Z3918 u76 76) u78 78),(R u82 Z1011 82)⟩,⟨Z1343,Z2912,(R Z4033 u87 87),Z1343⟩⟩,⟨⟨(R u65 Z127 65),Z1763,Z3539,(R u65 Z127 65)⟩,⟨(R u79 Z658 79),(R Z2114 u97 97),Z3817,(R u79 Z658 79)⟩,⟨(R u82 Z1107 82),(R u112 (R u80 Z2476 80) 112),(R Z3939 u76 76),(R u82 Z1107 82)⟩,⟨(R u32 Z1400 32),Z2991,Z4055,(R u32 Z1400 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1840 98),Z3602,(R u65 Z232 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2195 u59 59),Z3863,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1199 32),Z2610,(R Z3981 u87 87),(R u32 Z1199 32)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z3094 u59 59),Z4099,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1942 98),Z3686,(R u65 Z440 65)⟩,⟨Z936,(R u112 Z2266 112),(R (R Z3895 u72 72) u76 76),Z936⟩,⟨Z1274,(R (R Z2724 u55 55) u61 61),Z4012,Z1274⟩,⟨(R u32 Z1512 32),Z3220,Z4122,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R Z1729 u2 2) 34),Z3337,(R Z4159 u117 117)⟩,⟨Z558,Z2077,Z3789,Z558⟩,⟨Z1027,(R u112 Z2357 112),(R Z3923 u76 76),Z1027⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2938 u59 59) u61 61),Z4039,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z139,(R (R (R Z1795 u97 97) u103 103) u115 115),Z3553,Z139⟩,⟨Z664,(R u34 Z2125 34),Z3835,Z664⟩,⟨(R u82 Z1120 82),Z2512,(R Z3944 u78 78),(R u82 Z1120 82)⟩,⟨(R u32 Z1407 32),Z2997,(R Z4060 u117 117),(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z239 65),Z1866,Z3617,(R u65 Z239 65)⟩,⟨(R u82 Z906 82),(R (R Z2219 u111 111) u123 123),Z3873,(R u82 Z906 82)⟩,⟨Z1239,(R (R Z2620 u55 55) u59 59),Z3985,Z1239⟩,⟨(R (R Z1496 u95 95) u125 125),Z3112,(R Z4107 u103 103),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),Z1962,Z3718,(R u65 Z449 65)⟩,⟨Z970,(R Z2299 u61 61),(R Z3901 u72 72),Z970⟩,⟨Z1286,Z2762,(R Z4017 u87 87),Z1286⟩,⟨Z1533,(R (R Z3226 u125 125) u128 128),(R Z4127 u115 115),Z1533⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1739 98),Z3434,Z4166⟩,⟨(R Z590 u16 16),Z2093,Z3799,(R Z590 u16 16)⟩,⟨Z1057,(R u112 Z2367 112),(R Z3929 u76 76),Z1057⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R Z4044 u115 115),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u34 Z1802 34),Z3575,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2154 98),Z3841,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),(R Z3951 u78 78),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1424,Z3013,(R Z4079 u103 103),Z1424⟩⟩,⟨⟨Z319,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3632,Z319⟩,⟨(R u82 Z912 82),Z2233,Z3879,(R u82 Z912 82)⟩,⟨Z1248,(R Z2670 u56 56),Z3995,Z1248⟩,⟨Z1500,(R (R Z3119 u123 123) u128 128),(R Z4112 u103 103),Z1500⟩⟩,⟨⟨Z471,(R Z1983 u55 55),Z3724,Z471⟩,⟨(R u18 Z981 18),(R (R Z2323 u111 111) u125 125),(R Z3908 u72 72),(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),Z2799,(R Z4023 u87 87),(R u18 Z1306 18)⟩,⟨(R u32 Z1617 32),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4132,(R u32 Z1617 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1746,Z3495,(R u1 Z103 1)⟩,⟨Z627,Z2103,Z3806,Z627⟩,⟨(R u18 Z1083 18),(R u63 Z2396 63),(R (R Z3934 u76 76) u115 115),(R u18 Z1083 18)⟩,⟨Z1394,Z2966,Z4049,Z1394⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1828 98),Z3591,(R u1 Z207 1)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2170,Z3854,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1184 32),(R u98 (R u82 Z2583 82) 98),(R (R Z3956 u78 78) u117 117),(R u32 Z1184 32)⟩,⟨Z1447,Z3071,Z4088,Z1447⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1917 34),Z3641,(R u1 Z423 1)⟩,⟨Z922,(R u112 Z2254 112),Z3883,Z922⟩,⟨Z1262,(R Z2697 u115 115),(R Z4005 u115 115),Z1262⟩,⟨(R u32 Z1504 32),Z3194,Z4117,(R u32 Z1504 32)⟩⟩,⟨⟨Z522,Z2018,Z3738,Z522⟩,⟨(R u82 Z998 82),(R (R Z2328 u111 111) u125 125),(R (R Z3913 u72 72) u117 117),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R u120 (R u119 Z2891 119) 120),(R (R Z4028 u87 87) u115 115),(R u82 Z1325 82)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3317,Z4148,(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1669 1) 34),Z3331,(R Z4155 u115 115)⟩,⟨(R u79 Z555 79),Z2070,Z3773,(R u79 Z555 79)⟩,⟨Z1021,Z2348,(R Z3920 u76 76),Z1021⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2933 u59 59) u61 61),Z4034,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),Z1764,Z3540,(R u65 Z128 65)⟩,⟨(R u79 Z659 79),(R Z2115 u97 97),Z3823,(R u79 Z659 79)⟩,⟨(R u82 Z1109 82),(R u112 (R u80 Z2479 80) 112),(R Z3941 u78 78),(R u82 Z1109 82)⟩,⟨(R u32 Z1401 32),Z2992,Z4057,(R u32 Z1401 32)⟩⟩,⟨⟨(R u65 Z233 65),Z1850,Z3614,(R u65 Z233 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2196 u59 59),Z3864,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z2615 u55 55) u59 59),(R Z3982 u87 87),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z1478,(R Z3095 u59 59),(R Z4103 u103 103),Z1478⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1943 98),Z3688,(R u65 Z443 65)⟩,⟨Z937,(R Z2273 u76 76),(R (R Z3896 u72 72) u78 78),Z937⟩,⟨Z1277,(R (R Z2726 u55 55) u61 61),Z4013,Z1277⟩,⟨(R u32 Z1513 32),Z3222,Z4123,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1735 98),Z3339,(R Z4160 u117 117)⟩,⟨(R Z562 u76 76),Z2083,Z3791,(R Z562 u76 76)⟩,⟨Z1037,(R u112 Z2358 112),(R Z3924 u76 76),Z1037⟩,⟨Z1370,Z2948,Z4040,Z1370⟩⟩,⟨⟨Z158,(R (R (R Z1798 u97 97) u103 103) u115 115),Z3559,Z158⟩,⟨(R Z669 u78 78),(R u98 Z2145 98),Z3837,(R Z669 u78 78)⟩,⟨Z1130,(R (R (R Z2537 u97 97) u115 115) u117 117),(R Z3945 u78 78),Z1130⟩,⟨(R u32 Z1411 32),Z2998,Z4062,(R u32 Z1411 32)⟩⟩,⟨⟨Z300,Z1867,Z3618,Z300⟩,⟨(R u82 Z907 82),(R (R Z2221 u111 111) u123 123),Z3874,(R u82 Z907 82)⟩,⟨Z1242,Z2647,Z3989,Z1242⟩,⟨(R (R Z1497 u95 95) u125 125),Z3113,(R (R Z4108 u103 103) u115 115),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),Z1969,Z3719,(R u65 Z450 65)⟩,⟨(R u18 Z971 18),(R Z2300 u61 61),(R Z3902 u72 72),(R u18 Z971 18)⟩,⟨(R u18 Z1290 18),(R Z2779 u56 56),(R Z4018 u87 87),(R u18 Z1290 18)⟩,⟨Z1535,(R (R Z3227 u125 125) u128 128),(R Z4128 u117 117),Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1740 98),Z3488,Z4167⟩,⟨Z618,Z2096,Z3800,Z618⟩,⟨(R (R Z1072 u87 87) u117 117),(R u112 Z2369 112),(R Z3930 u76 76),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2962 u123 123),(R Z4045 u117 117),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z194,(R u34 Z1811 34),Z3577,Z194⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3847,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),(R Z3953 u78 78),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1429,Z3015,Z4081,Z1429⟩⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z1905,Z3635,(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨(R u82 Z914 82),Z2243,Z3880,(R u82 Z914 82)⟩,⟨Z1251,(R Z2673 u56 56),Z3996,Z1251⟩,⟨(R u32 Z1501 32),(R (R Z3120 u123 123) u128 128),(R Z4113 u103 103),(R u32 Z1501 32)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R Z1984 u55 55),Z3733,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z983 18),(R Z2324 u111 111),(R Z3910 u72 72),(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),(R Z2804 u117 117),(R Z4024 u87 87),(R u82 Z1316 82)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u63 Z3265 63),(R Z4142 u115 115),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1751,Z3496,(R u65 Z115 65)⟩,⟨Z628,Z2106,Z3809,Z628⟩,⟨(R u18 Z1087 18),(R u63 Z2399 63),(R (R Z3935 u76 76) u117 117),(R u18 Z1087 18)⟩,⟨(R u32 Z1395 32),Z2968,Z4051,(R u32 Z1395 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1836 98),Z3594,(R u1 Z211 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2191 u59 59),Z3858,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 Z1187 32),(R u98 (R u82 Z2586 82) 98),(R Z3958 u78 78),(R u32 Z1187 32)⟩,⟨Z1452,Z3085,(R Z4091 u115 115),Z1452⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1932 98),Z3682,(R u1 Z424 1)⟩,⟨Z924,(R u112 Z2255 112),Z3884,Z924⟩,⟨Z1265,Z2719,(R Z4006 u115 115),Z1265⟩,⟨Z1507,(R Z3199 u61 61),(R Z4118 u115 115),Z1507⟩⟩,⟨⟨Z528,(R u120 (R u112 Z2051 112) 120),Z3739,Z528⟩,⟨(R u82 Z1000 82),Z2329,(R Z3915 u72 72),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u120 (R u119 Z2895 119) 120),(R (R Z4029 u87 87) u117 117),(R u82 Z1329 82)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z3318,Z4149,(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
