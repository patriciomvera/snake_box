import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2399985 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13825253454) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1450033) (lf 7852466261) (lf 25502318700)) (node (lf 13892722831) (lf 31339772813337) (lf 12765570287405265141786) (lf 3342661)) (node (lf 1269787) (lf 127008023109831) (lf 128108608643271) (lf 3219847)) (node (lf 100617059377319) (lf 114912858300559) (lf 62129722695729) (lf 11677319203))) (node (node (node (lf 11208302727) (lf 15033172058) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 48934106488855) (lf 3490065)) (node (lf 792713258540826760) (lf 136901614297257) (lf 123160135106764) (lf 3408215)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 66528037642313) (lf 9663963152)) (node (lf 12416524455) (lf 62127843434513) (lf 64329148555347) (lf 15435874339))) (node (node (node (lf 5033287691) (lf 15436914790) (lf 5033287691) (lf 5033287691)) (lf 1089970077883973778) (lf 66526426882133) (lf 3359023)) (node (lf 10403111059) (lf 21475295264) (lf 12986944728738600452128) (lf 3342691)) (node (lf 6509830169) (lf 113813212455051) (lf 59930565173291) (lf 10469212184)) (node (lf 129204361732267) (lf 132505178595473) (lf 66528306159701) (lf 11677769774))) (node (node (node (lf 112710479093899) (lf 133057014022256) (lf 112710479093899) (lf 112710479093899)) (lf 30239992635415) (lf 136903762043093) (lf 3391803)) (node (lf 47832447000599) (lf 125358554317000) (lf 1089999767986790562) (lf 3441009)) (node (lf 1417385) (lf 15906480331) (lf 1941613) (lf 16643981336)) (node (lf 12684992653) (lf 63227757748243) (lf 66527500640313) (lf 131953610063926)))) (node (node (node (node (lf 1204363) (lf 131955220676686) (lf 1204363) (lf 1204363)) (lf 3288719377) (lf 14564368595) (lf 3162371)) (node (lf 113811198697611) (lf 8120639543) (lf 6510321755) (lf 3162443)) (node (lf 6107127819) (lf 963883583378350214) (lf 127558852821190) (lf 3441021)) (node (lf 127005875364007) (lf 936862535504150670) (lf 1657386792527921200) (lf 548899))) (node (node (node (lf 13355835527) (lf 15704342618) (lf 13355835527) (lf 13355835527)) (lf 1080961228892078224) (lf 12617996333166656798742) (lf 3162395)) (node (lf 936845489248256136) (lf 136351858458792) (lf 6510338139) (lf 3359067)) (node (lf 1261718) (lf 14027399305) (lf 136905372803303) (lf 9664225296)) (node (lf 11879653513) (lf 62128917192777) (lf 1666395641519816754) (lf 16107044899))) (node (node (node (lf 9597722763) (lf 16108003440) (lf 9597722763) (lf 9597722763)) (lf 7852171315) (lf 53332287348761) (lf 3506479)) (node (lf 14161240211) (lf 614467) (lf 15101296856) (lf 3211625)) (node (lf 417827) (lf 1679437) (lf 1630362445917470762) (lf 12214255640)) (node (lf 1053936882281627786) (lf 132506252353737) (lf 8121131093) (lf 131953073193006))) (node (node (lf 43431850270731) (lf 1396146674501730326) (lf 136904298930389) (lf 3522875)) (node (lf 14429642899) (lf 43435608825863) (lf 893029) (lf 3359091)) (node (lf 1876141) (lf 14027432077) (lf 7315742765) (lf 10469531676)) (node (lf 26941189349391) (lf 102158438020455122562727954) (lf 1693419987324829752) (lf 14362001475)))) (node (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 7583703085) (lf 14832836821) (lf 3326211)) (node (lf 13892968591) (lf 3825639449) (lf 6241869853) (lf 3457359)) (node (lf 85772310036618) (lf 5436416071) (lf 127558852591782) (lf 3383707)) (node (lf 8486285992611741450374) (lf 1712209) (lf 132507057660081) (lf 14362001443))) (node (node (node (lf 13745036271623) (lf 15033213024) (lf 13745036271623) (lf 13745036271623)) (lf 3691405331) (lf 119311441649815) (lf 3178789)) (node (lf 1812127763) (lf 21072527386) (lf 6376087631) (lf 3318163)) (node (lf 18143888220177) (lf 1663051) (lf 136904835915945) (lf 123154966773776)) (node (lf 1400875) (lf 123709085573325) (lf 134706483716307) (lf 16643981347))) (node (node (node (lf 13624270987) (lf 16644874360) (lf 13624270987) (lf 13624270987)) (lf 12685058227) (lf 66526963769429) (lf 3326259)) (node (lf 46731190542357) (lf 630857) (lf 1859683) (lf 3457387)) (node (lf 1466531) (lf 6241787981) (lf 130307900334251) (lf 737304)) (node (lf 7315234859) (lf 8265082710607389065360) (lf 136905641320629) (lf 113261912113206))) (node (node (lf 43433863536651) (lf 100617327796375) (lf 1117015867454554312) (lf 3440961)) (node (lf 14429905047) (lf 56630687883271) (lf 1941733) (lf 3342709)) (node (lf 30239724216359) (lf 44535523139655) (lf 110016382146554406048989228) (lf 123155772080156)) (node (lf 1360113478899384334) (lf 117661972979858) (lf 136905574121656) (lf 15435874371)))) (node (node (node (node (lf 2617434119) (lf 128657222615126) (lf 2617434119) (lf 2617434119)) (lf 132503030849709) (lf 14832803989) (lf 3514795)) (node (lf 44532435656719) (lf 8120639529) (lf 6510321693) (lf 3277139)) (node (lf 121506572230797) (lf 7047094345) (lf 62129454243913) (lf 3506559)) (node (lf 3825606697) (lf 53331750412361) (lf 132506990543024) (lf 15033172003))) (node (node (node (lf 1138699) (lf 131956428636256) (lf 1138699) (lf 1138699)) (lf 100617462112403) (lf 118761685827734) (lf 3326245)) (node (lf 5570256915) (lf 12684984476) (lf 53332555735073) (lf 3514795)) (node (lf 53328528777233) (lf 99739700883462732043010058) (lf 9150634525732254580904) (lf 128652524994576)) (node (lf 7181033515) (lf 132505178595529) (lf 133605898215603) (lf 113261375242286))) (node (node (node (lf 7453250302387237781643) (lf 136354877866086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685058197) (lf 53332287234073) (lf 3473719)) (node (lf 1237015) (lf 1876169) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 10773348927599370633250) (lf 6241755149) (lf 15772442795) (lf 15435874328)) (node (lf 15906218155) (lf 50033618231379) (lf 1117027413064843444) (lf 12214640694))) (node (node (lf 113809185431691) (lf 101167352037526) (lf 12765570287955625001034) (lf 3547567)) (node (lf 48932092846103) (lf 127007486189767) (lf 1612345848116297798) (lf 3424633)) (node (lf 56628540203047) (lf 12322848423588720623630) (lf 1067481769849749676) (lf 128653330300956)) (node (lf 96768768688294) (lf 5973385299) (lf 1990891) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 15369617486) (lf 1138823) (lf 1138823)) (lf 3288719405) (lf 5973385237) (lf 25502318684)) (node (lf 113811198713999) (lf 66524279136309) (lf 1810525) (lf 3162439)) (node (lf 50029725442067) (lf 118211393151111) (lf 128108608643239) (lf 3375485)) (node (lf 127005338443943) (lf 114912858267791) (lf 62129722499121) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 827482) (lf 13355786375) (lf 13355786375)) (lf 132503030800529) (lf 12617996333166656897094) (lf 3227925)) (node (lf 936828446616682632) (lf 101717040857256) (lf 123160135106716) (lf 3424599)) (node (lf 990895282651824268) (lf 13490512009) (lf 66528037642281) (lf 10939924496)) (node (lf 11342766217) (lf 62128917192781) (lf 64329148555315) (lf 15436374118))) (node (node (node (lf 2885902347) (lf 15704342629) (lf 2885902347) (lf 2885902347)) (lf 1482805) (lf 48934106603545) (lf 3408175)) (node (lf 12013723795) (lf 21475229728) (lf 12986944728738332016672) (lf 3359079)) (node (lf 6509830161) (lf 129206509461643) (lf 59930564976683) (lf 286744)) (node (lf 129204361715851) (lf 132506252353741) (lf 66528306159669) (lf 15369355310))) (node (node (node (lf 112710479126669) (lf 136355548954736) (lf 112710479126669) (lf 112710479126669)) (lf 11437233557518980268054) (lf 123709622509769) (lf 3440955)) (node (lf 47832446984211) (lf 1630279) (lf 1876069) (lf 3457393)) (node (lf 1482921) (lf 13758980237) (lf 7584194667) (lf 10940022812)) (node (lf 15906349229) (lf 63228026183699) (lf 1693419988130267224) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 133054732320846) (lf 1335435) (lf 1335435)) (lf 7583703087) (lf 14832804051) (lf 3187075)) (node (lf 11745222791) (lf 31339772715033) (lf 53332555816989) (lf 3244363)) (node (lf 10404368996933625331722) (lf 1035941177416278150) (lf 127558852821158) (lf 3506557)) (node (lf 127005338427527) (lf 114363102478478) (lf 1657386792527724592) (lf 1335363))) (node (node (node (lf 11208417415) (lf 16107044954) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 12617996332616565440534) (lf 3391773)) (node (lf 936845489248239752) (lf 3422904347) (lf 6510338135) (lf 3391835)) (node (lf 1261710) (lf 15638143177) (lf 132506789404873) (lf 113259361976336)) (node (lf 15637815465) (lf 53331750363153) (lf 1666395641519685682) (lf 16107462768))) (node (node (node (lf 10403029131) (lf 16241279077) (lf 10403029131) (lf 10403029131)) (lf 3825639445) (lf 66526426882121) (lf 3522863)) (node (lf 14161436819) (lf 680003) (lf 15101296848) (lf 3342697)) (node (lf 811043) (lf 5436448843) (lf 1630362445917274154) (lf 548888)) (node (lf 1417261) (lf 123709085524113) (lf 8121131061) (lf 133052584837166))) (node (node (lf 25839664226311) (lf 1396146124410372118) (lf 136904298930377) (lf 3350935)) (node (lf 118209782145171) (lf 56630687948871) (lf 958565) (lf 3391859)) (node (lf 1876149) (lf 15906611405) (lf 7584194637) (lf 113260167282716)) (node (lf 25841409253391) (lf 133605092925651) (lf 136905641107641) (lf 737347)))) (node (node (node (node (lf 1543626759) (lf 14362124374) (lf 1543626759) (lf 1543626759)) (lf 7583703081) (lf 16443449557) (lf 3350935)) (node (lf 7600842263877932630150) (lf 8120639541) (lf 6510321749) (lf 3490127)) (node (lf 1286173) (lf 5973286983) (lf 127008761233574) (lf 3408255)) (node (lf 8486322021408760414342) (lf 53331750412365) (lf 132506789224625) (lf 14362632278))) (node (node (node (lf 22541666230281) (lf 15369764960) (lf 22541666230281) (lf 22541666230281)) (lf 7717969971) (lf 118211661586583) (lf 3195173)) (node (lf 3422740499) (lf 172626681348122) (lf 6376054863) (lf 3375457)) (node (lf 2214830105) (lf 50033081294923) (lf 136905372803273) (lf 9664503824)) (node (lf 3154485291) (lf 132505178595533) (lf 16309313747) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 16443154611) (lf 53332287332377) (lf 3359031)) (node (lf 10182981059645284720658) (lf 11953940565911115726914) (lf 63229100089443) (lf 3506539)) (node (lf 1859747) (lf 7315529805) (lf 15906726091) (lf 15033171992)) (node (lf 3288702989) (lf 8855378520966094717072) (lf 134706483601589) (lf 117659958689846))) (node (node (lf 43433863536647) (lf 828762948696850582) (lf 52233044189267) (lf 3473729)) (node (lf 118209782145159) (lf 98530627489893313900199942) (lf 2007269) (lf 3252619)) (node (lf 25841275035655) (lf 44535523139599) (lf 132507057873101) (lf 10469810204)) (node (lf 1360112928808026126) (lf 133055135768722) (lf 136905573990584) (lf 15704342595)))) (node (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 1761367) (lf 3547567)) (node (lf 82209907429036952849055752) (lf 8120639513) (lf 6241820701) (lf 3293523)) (node (lf 990878240020267148) (lf 7047159881) (lf 66527500755017) (lf 3539327)) (node (lf 7046832169) (lf 62127843434569) (lf 132506722107568) (lf 15033720928))) (node (node (node (lf 2885787659) (lf 133055940280416) (lf 2885787659) (lf 2885787659)) (lf 133602945179827) (lf 118211594469526) (lf 3309863)) (node (lf 5570453523) (lf 3825606689) (lf 53332287299617) (lf 3539297)) (node (lf 6509830173) (lf 99740291179273090748661770) (lf 9150666052578913616040) (lf 131951059927056)) (node (lf 7181000715) (lf 114912858284177) (lf 1099011914909499570) (lf 117659421818926))) (node (node (node (lf 9887797121270329483274) (lf 131957099724906) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 9002857885867424759956) (lf 66526963769369) (lf 3506487)) (node (lf 47830433718291) (lf 1745101) (lf 133606435250403) (lf 3285391)) (node (lf 1384611) (lf 7315496973) (lf 129207851638955) (lf 15704342552)) (node (lf 12685025453) (lf 63228026200147) (lf 2039929) (lf 15369420854))) (node (node (lf 9731956871) (lf 100617260679318) (lf 12765570287955625000986) (lf 3178821)) (node (lf 48932092846089) (lf 113812943986823) (lf 1612345848116297766) (lf 3449251)) (node (lf 56628003266567) (lf 12322848423588720590862) (lf 1080994217999302828) (lf 131951865233436)) (node (lf 96768768688270) (lf 6241820755) (lf 1982698) (lf 117661569302606))))) (node (node (node (node (node (lf 1204359) (lf 126457662455886) (lf 1204359) (lf 1204359)) (lf 62125695688749) (lf 7852499029) (lf 25502253148)) (node (lf 11745222795) (lf 3825655849) (lf 53332555817045) (lf 3211591)) (node (lf 6107144219) (lf 127007486173319) (lf 128108608413863) (lf 3391869)) (node (lf 127005875314855) (lf 113813078204559) (lf 62129454063665) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 1876058) (lf 10134610055) (lf 10134610055)) (lf 797232803100295312) (lf 103366625961301253300994070) (lf 3424537)) (node (lf 7674638247921714299016) (lf 136351858475188) (lf 123160135041180) (lf 3490135)) (node (lf 10403111055) (lf 14564335817) (lf 108807456308923179341512744) (lf 95667175669776)) (node (lf 15637749927) (lf 53331750395921) (lf 64329148424243) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 3825639475) (lf 53332287348809) (lf 3440943)) (node (lf 14161207443) (lf 175925618933792) (lf 123709890961617) (lf 3424615)) (node (lf 319523) (lf 113263389532298) (lf 58830516477995) (lf 1335320)) (node (lf 783720904639398026) (lf 123709085556881) (lf 7852679253) (lf 126455514972206))) (node (node (node (lf 918828891648401546) (lf 136355683172466) (lf 918828891648401546) (lf 918828891648401546)) (lf 1396146674501828646) (lf 136904298930391) (lf 3473723)) (node (lf 47832446984199) (lf 47834058006599) (lf 827491) (lf 3482023)) (node (lf 1876137) (lf 14832771277) (lf 62129722712109) (lf 95667980976156)) (node (lf 1433647) (lf 102157552558725185994768402) (lf 1693419988130267192) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 136353267253326) (lf 1335443) (lf 1335443)) (lf 62125695688721) (lf 16443416787) (lf 3260675)) (node (lf 13892706439) (lf 66524279136297) (lf 6241869909) (lf 3342667)) (node (lf 10537361555) (lf 1035945575462789254) (lf 1044962122311188646) (lf 3539325)) (node (lf 127005875298439) (lf 114363102445710) (lf 1657386792259289136) (lf 13825064995))) (node (node (node (lf 13355901063) (lf 16241279066) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 119311441748167) (lf 3490077)) (node (lf 1204243) (lf 21072592938) (lf 6510338127) (lf 3490139)) (node (lf 1228942) (lf 14564270217) (lf 132506789404841) (lf 117657408552976)) (node (lf 15637881001) (lf 62127843385361) (lf 1666395090623021106) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 16242221170) (lf 10403045515) (lf 10403045515)) (lf 7852204085) (lf 48934106505241) (lf 3162419)) (node (lf 15944596496403) (lf 811075) (lf 15101264080) (lf 3359083)) (node (lf 1368227) (lf 6241755211) (lf 1630361895557480490) (lf 13825064984)) (node (lf 3288703019) (lf 132505178546321) (lf 112434528969722038816768052) (lf 136351119769646))) (node (node (lf 43431850270727) (lf 101717107957911) (lf 1008925627905638600) (lf 3375425)) (node (lf 12282159239) (lf 47834057990151) (lf 1876195) (lf 3424627)) (node (lf 1026919682631073954) (lf 14832738445) (lf 7584194605) (lf 117658213859356)) (node (lf 1360113478899417126) (lf 118211795902611) (lf 136904835801273) (lf 15033172035)))) (node (node (node (node (lf 2617368583) (lf 15369683030) (lf 2617368583) (lf 2617368583)) (lf 7583703057) (lf 14564368533) (lf 3449251)) (node (lf 1187857) (lf 66524279119897) (lf 53332555767837) (lf 3539279)) (node (lf 10478164982626875818004) (lf 7047028807) (lf 1908841) (lf 3441023)) (node (lf 3288670247) (lf 62127843434573) (lf 132506990739664) (lf 737315))) (node (node (node (lf 40133852274697) (lf 126458870415456) (lf 40133852274697) (lf 40133852274697)) (lf 7717937171) (lf 118761685926086) (lf 3227941)) (node (lf 5570224147) (lf 12685050028) (lf 1843297) (lf 3408225)) (node (lf 53328528777241) (lf 58829979639883) (lf 136905372803241) (lf 15369109520)) (node (lf 7181017131) (lf 114912858316945) (lf 16309313715) (lf 100067235512366))) (node (node (node (lf 13624369291) (lf 131956831289446) (lf 13624369291) (lf 13624369291)) (lf 12685090997) (lf 66526426865689) (lf 3408183)) (node (lf 117108525670547) (lf 1679561) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 434217) (lf 5436448781) (lf 15906726059) (lf 827416)) (node (lf 7315234829) (lf 8855446076609772716176) (lf 136905641074869) (lf 12214550582))) (node (node (lf 9731956875) (lf 101167352135846) (lf 52233044189211) (lf 3506497)) (node (lf 963870385950048390) (lf 98531217785703672605851654) (lf 1892455) (lf 3375481)) (node (lf 56628540153895) (lf 52232104501263) (lf 132507057873069) (lf 15369207836)) (node (lf 97318524477583) (lf 133055269986450) (lf 1121530463204868280) (lf 16107044931)))) (node (node (node (node (lf 4765048839) (lf 133055269191766) (lf 4765048839) (lf 4765048839)) (lf 132503030849705) (lf 48934106587207) (lf 3383707)) (node (lf 114908697059469) (lf 66524279021593) (lf 123709890928797) (lf 3342675)) (node (lf 990895282651873428) (lf 14027399367) (lf 66527500754985) (lf 9663873040)) (node (lf 7046897705) (lf 62128917192783) (lf 1085497268139327664) (lf 1876003))) (node (node (node (lf 1812062219) (lf 136354475212896) (lf 1812062219) (lf 1812062219)) (lf 133602945163411) (lf 1777753) (lf 3244331)) (node (lf 10134659219) (lf 175925618933792) (lf 12986944728738600517712) (lf 3162467)) (node (lf 2214797329) (lf 99740291233316286277107722) (lf 1925227) (lf 133050571571216)) (node (lf 90068884478223274941366282) (lf 132506252353743) (lf 2007157) (lf 11677679662))) (node (node (node (lf 86321394720907) (lf 133056611369066) (lf 86321394720907) (lf 86321394720907)) (lf 1499191) (lf 66526426767385) (lf 3522871)) (node (lf 30238247673863) (lf 1876173) (lf 1053968771944571042) (lf 3375473)) (node (lf 1417379) (lf 14027432139) (lf 15772246187) (lf 16107044888)) (node (lf 11879686285) (lf 63228026216531) (lf 66528306077785) (lf 126456051843126))) (node (node (lf 96216999387271) (lf 1515577) (lf 12765570287955624935450) (lf 3195205)) (node (lf 84628054252200188107210772) (lf 127008023060679) (lf 1612345848116068390) (lf 3539321)) (node (lf 88858040197222780681601030) (lf 12322848423038629232654) (lf 1974385) (lf 133051376877596)) (node (lf 96768768655502) (lf 7852433491) (lf 7852630109) (lf 13825163342))))) (node (node (node (node (node (lf 1335431) (lf 128656685744206) (lf 1335431) (lf 1335431)) (lf 3288719401) (lf 7852433429) (lf 3129438)) (node (lf 13892706443) (lf 3825655833) (lf 53332555817037) (lf 3342663)) (node (lf 6107127827) (lf 127008023044231) (lf 127008828350631) (lf 3416479)) (node (lf 100617059360903) (lf 114363102478534) (lf 1657386792527921232) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 15435874394) (lf 11208351879) (lf 11208351879)) (lf 1080961229026328744) (lf 12617996333166656897046) (lf 3490073)) (node (lf 936845489248256140) (lf 136351858475176) (lf 121510263619740) (lf 3539287)) (node (lf 10335993998) (lf 15638077641) (lf 108807751456828358694338600) (lf 100065222246416)) (node (lf 12416589993) (lf 62127843418129) (lf 1666395641519816786) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 3557187605) (lf 66526963769431) (lf 3457327)) (node (lf 12013756563) (lf 581699) (lf 123709823844560) (lf 3457383)) (node (lf 352291) (lf 128656552321162) (lf 1630362445917470794) (lf 11677319192)) (node (lf 1053937981860438178) (lf 132505178579089) (lf 7852679221) (lf 128654538260526))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 136903762043081) (lf 3506491)) (node (lf 12282159251) (lf 56630151028807) (lf 860261) (lf 3539313)) (node (lf 1482925) (lf 15906513101) (lf 7315742797) (lf 100066027552796)) (node (lf 26941189349415) (lf 102158438002440724053245970) (lf 1693419988130136120) (lf 13825065027)))) (node (node (node (node (lf 89070240874630) (lf 14362034262) (lf 89070240874630) (lf 89070240874630)) (lf 3288702993) (lf 14295916693) (lf 3293443)) (node (lf 113811198697607) (lf 66524279136281) (lf 6241869901) (lf 3359055)) (node (lf 10537361547) (lf 1646665) (lf 1044962122311188646) (lf 3359103)) (node (lf 6715398561535624495238) (lf 113813011087502) (lf 132507057856689) (lf 13825761358))) (node (node (node (lf 13356032135) (lf 16643981402) (lf 13356032135) (lf 13356032135)) (lf 7717953587) (lf 119311441748119) (lf 3522845)) (node (lf 3422724115) (lf 21072592922) (lf 6376087639) (lf 3539291)) (node (lf 10335993998) (lf 15638012041) (lf 136904835915977) (lf 9664413712)) (node (lf 15637749897) (lf 62128917192721) (lf 16443662547) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 16643981413) (lf 11476787339) (lf 11476787339)) (lf 12416622771) (lf 66526426882073) (lf 3309875)) (node (lf 29139004497941) (lf 598083) (lf 123709823844560) (lf 3391851)) (node (lf 1400995) (lf 7315497035) (lf 15906726115) (lf 14362001432)) (node (lf 3020251149) (lf 132506252353681) (lf 136905641320661) (lf 12214362166))) (node (node (lf 43433863553039) (lf 101717107859607) (lf 1117012018962530504) (lf 3408193)) (node (lf 14429642887) (lf 56630151012359) (lf 1908965) (lf 3309941)) (node (lf 1368103) (lf 1695823) (lf 62129722466349) (lf 10469720092)) (node (lf 1360113478899417102) (lf 133605092909203) (lf 136905574121688) (lf 1876035)))) (node (node (node (node (lf 4764852231) (lf 126458199326806) (lf 4764852231) (lf 4764852231)) (lf 97318524526737) (lf 16443482325) (lf 3482023)) (node (lf 26940249612303) (lf 3825541145) (lf 6510321741) (lf 3162451)) (node (lf 10478164982626875817996) (lf 5973352521) (lf 66528037642343) (lf 3473791)) (node (lf 3825541159) (lf 44535523155985) (lf 132506990739632) (lf 1335386))) (node (node (node (lf 109962438189190) (lf 128657893703776) (lf 109962438189190) (lf 109962438189190)) (lf 92487031301390908245950482) (lf 118761685926038) (lf 3309861)) (node (lf 3422773267) (lf 12685050012) (lf 53332555800609) (lf 3490145)) (node (lf 2214830097) (lf 50033081278475) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 3154468875) (lf 123709085573321) (lf 16309182643) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 133056342933606) (lf 13624500363) (lf 13624500363)) (lf 16443187381) (lf 66526963769417) (lf 3424567)) (node (lf 116560313360530) (lf 1745097) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 434221) (lf 7315628109) (lf 15772442827) (lf 1875992)) (node (lf 11879686315) (lf 1728595) (lf 1103514964915290292) (lf 123157516910646))) (node (node (lf 96216999387275) (lf 101167352135830) (lf 51133398278219) (lf 3522881)) (node (lf 48930482233367) (lf 118211393167559) (lf 57731273252903) (lf 3408249)) (node (lf 30239724199943) (lf 12322848423588720623686) (lf 132507057627309) (lf 126454307012636)) (node (lf 792729753094504590) (lf 1744981) (lf 136904768684216) (lf 16241279043)))) (node (node (node (node (lf 9597689991) (lf 136353804124246) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 48934106587159) (lf 3326221)) (node (lf 114910844559501) (lf 136901614297269) (lf 123709890863261) (lf 3359063)) (node (lf 990895282651873420) (lf 14564270279) (lf 57731273269289) (lf 85771570872336)) (node (lf 11879653543) (lf 53331750412305) (lf 1990771) (lf 1876131))) (node (node (node (lf 2885804043) (lf 15435874405) (lf 2885804043) (lf 2885804043)) (lf 819754100241744018) (lf 53332287348821) (lf 3326251)) (node (lf 10403094675) (lf 21475295280) (lf 12986944728738600517664) (lf 3309923)) (node (lf 53328528744465) (lf 129206509478091) (lf 59930565173323) (lf 136349106503696)) (node (lf 96218878664843) (lf 123709085573265) (lf 8121131123) (lf 123156980039726))) (node (node (node (lf 112709673787531) (lf 136355146301546) (lf 112709673787531) (lf 112709673787531)) (lf 31339772796967) (lf 123709622509781) (lf 3359035)) (node (lf 47830433718279) (lf 1876181) (lf 1089997568963535010) (lf 3408241)) (node (lf 1482915) (lf 14832738507) (lf 1062978719843958954) (lf 16241279000)) (node (lf 15906250925) (lf 50033618214931) (lf 66528306077753) (lf 128655075131446))) (node (node (lf 11745239183) (lf 3825655861) (lf 12765561280206010400794) (lf 3293509)) (node (lf 84628054252200188107210760) (lf 118210990497927) (lf 1612345298024710182) (lf 3187075)) (node (lf 88859811120682653817520134) (lf 114912858300615) (lf 62129722695761) (lf 136349911810076)) (node (lf 96218677297294) (lf 6241853525) (lf 208914994790492) (lf 123159127523406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219e10a820b0e49 0x21a61ce84ad06ed 0x21ae16382cd09f1 0x13ea436c29b0eb9) (w 0xb82437c1450296 0xc741c54871864a 0xb8c21a4873871e 0x1c44361487589f2)) (q (w 0x21de37d86448d87 0x21e641a85171079 0x145c43dc45b0eb1 0x21fe388866c90fb) (w 0x218c41c845b0eb9 0x19de30d86769103 0x21ee42c887b1069 0x19c4441c6fb0df1))) (q (q (w 0x1be437d86e0910b 0x221e10a82c48df3 0x1902444c4db0a11 0x145c2f1488b8e22) (w 0x18743878606911b 0x224614d85e6911f 0x1c3a449c7110d65 0x181c35988958e22)) (q (w 0x197a44cc4c3112f 0x185c363465f8e22 0x1bd244ec4ff1137 0x227e3038895912a) (w 0x21fc32048a1911a 0x228e22d874e8c83 0x14ea452c27d04ed 0x941c648a7834a)))) (q (q (q (w 0x22ae1ae88709153 0x1c4436e48ad871a 0xeec17048af8e1e 0xd0417043bb876a) (w 0x188635c86209163 0x1d62459c17903d9 0x222c36e48b58536 0x22e62278752916f)) (q (w 0x22ee415848b0ef5 0x9da45ec7190c0d 0x5bc13d48bf81b2 0x230e04881fc9183) (w 0x231625484ab101d 0x231440884af1041 0x22b6456838e918b 0x1632463c1b903dd))) (q (q (w 0xb1426185e18bc2 0x232633686b30dba 0x8dc31886ff0c99 0x3c4097464d82b2) (w 0x233614482649197 0x233e19085050a71 0xafa468c2570bb1 0x23560f688d38c82)) (q (w 0xd9c2cb48d78416 0x8401b48d98b36 0xc74192843891b7 0x17a437c858891bb) (w 0x8fa46fc5630a2e 0x197c336423f849e 0x238e294859691c3 0x22aa311c6f30c45))))) (q (q (q (q (w 0x62428548e58812 0x1c1438386b491cf 0x23ae1de84cc91d3 0x3a476c0910255) (w 0x21400748ef8f26 0x1ada478c7b50f0e 0x23d633a88f38d72 0x1b9434848f78982)) (q (w 0x23e61e484cc8d23 0x1924349c6b90d25 0x23ee30a86568c93 0x23f638287070cdd) (w 0x199a47fc7110d51 0x1c1c33046198c32 0x186630c86ac9203 0x1c0a3cbc797001d))) (q (q (w 0x1e6c007490391fe 0xb4c30986808f37 0xc041c349058c72 0x1c5638a8606920f) (w 0x24263de80910ff9 0x242e25884b3101d 0x24363cb80870ff9 0x7c4487c6170c8d)) (q (w 0x21c3ff49118ce6 0x222c38149138f36 0x1ffc04887be922b 0x24661d882e0922f) (w 0x246e3e984af0fa9 0x247640a84af1049 0xb843cfc79f001d 0x24863888652923f)))) (q (q (q (w 0x19b2491c8850bcd 0x249e13489259242 0x1a7a351c6fb0d45 0x24ae37a89298e22) (w 0x1c5a3c3c787001d 0x191e30386470dca 0x186c325492d83e2 0x1f4c144881e8c97)) (q (w 0x24c60c4827a925f 0x1f5c3e984470fc9 0x24d649486b29267 0x5b249bc7070e09) (w 0x21fc34f4939834a 0x1f5c144883c8d3f 0x24f6043812a9277 0x5b249fc09103f5))) (q (q (w 0xb4a3c9c8150f26 0x184c31c49418cf6 0x92c340861382b2 0x214095424b85a6) (w 0x13cc2e889388c73 0x24e60a685f30bee 0xb0a4a1c88b0d65 0x54413d494591ea)) (q (w 0x2140974947829a 0x252e048812e9293 0x9ac15789010ca9 0x253e48882c2929b) (w 0x1acc347c7110d1d 0x1aae38386aa92a3 0x254e30a86c509f9 0x25560c1852d0a21)))))) (q (q (q (q (q (w 0x17ca43bc8770cad 0xd7c170495784fa 0x14424acc4cb070e 0x6240ff495b8312) (w 0xe2c186805712bb 0x209a4afc089071a 0x258e42b896187ba 0x181c161887f0e1d)) (q (w 0x259e28b84fc92cb 0x3a4b4c783001d 0x1e3c0074947928e 0x25ae26988368f1f) (w 0x6424b6c3ed086d 0xc9c29c4191829a 0x1c624b7c5990b2e 0x13cc2f847198d72))) (q (q (w 0xcac2cd497189de 0x185c3714973864a 0x1eec22387cc92eb 0x1dc4248882092ef) (w 0x13c41b3857a92f3 0xb5c16d83d492f7 0x25f638886cc87ab 0x1be62c386f90bd1)) (q (w 0xac24bfc3050719 0x58c15249818372 0x82416242a5854e 0x82448882c4854f) (w 0x1bb637d86ec9307 0xe3c4c2c35d068d 0x1c443744987871a 0x1b3643f86cc8dd3)))) (q (q (q (w 0x1cba388c1a70449 0x242404081791306 0x19c25684a90ffa 0x180c47e82c090ff) (w 0x260e0bc89829313 0x1bd24c5c6f50bd1 0x3a4007498d8cbe 0x13c42bc498f81de)) (q (w 0x158c28b86f89323 0x1bde49b86f68df3 0xb044c9c8e1055d 0x265e0a0874e932b) (w 0x26663ff84b11041 0x18c44cdc6ff0c11 0x1baa4cec1590002 0x6e40f946eb8e0e))) (q (q (w 0x2686143874e933f 0x19060f786410585 0x2139c22b04e5 0xc32304c60b0c12) (w 0x24dc36f460b863a 0x2696016838c9347 0xe2a4d3c5bf0b55 0x722305c38f0c16)) (q (w 0x1c1c32149a983ae 0x1d3a4d6c6611357 0x268416049af8536 0xa1c14487609363) (w 0x238647082b09367 0x6e43e649b58582 0x12a425687fc936f 0xee417049999332))))) (q (q (q (q (w 0x26ee11982b29373 0x180a30dc61b0cd1 0x36409746698b7e 0x26fe0bc84fe937b) (w 0x137e0a984ed09bd 0x4b24e0c65f0e05 0x6c415849c3811a 0x262e28b898a938b)) (q (w 0x19ca4e3c5170bd1 0x1d32371c6e30c2e 0x8cc4ca49c9851e 0x272e11985ac932b) (w 0x2736029804f0255 0x99a4e7c2870ea5 0x1b424e8c2c1124a 0x67c0fd46d18dca))) (q (q (w 0x274e11982ae8dcb 0x1b3a4eac1b90a95 0xee41c649d78e0e 0x276e4d782c093b3) (w 0x16524eec61b0559 0x22dc0f749df8a56 0x1b3e4d586ce916f 0x23448984a91219)) (q (w 0x9924d5c99906de 0x15842ca49e182f2 0x20d4254882693c7 0x1a5e37f869693cb) (w 0xb4c1f289e78cf6 0x1a2637f868893d3 0x25a24f5c3bd098d 0x7f24f6c08d0122)))) (q (q (q (w 0xcb405549ef8402 0x1f24104873a93e3 0x27d60f2820b13e7 0x9a24f9c86713e5) (w 0x158c30249f782de 0x27ee28a85ee93f3 0x4a24fec31f0999 0x117c17049ff81ce)) (q (w 0x280621d843705ee 0x10dc501c31f0615 0xbdc21c4a058876 0x158c2c54a0788c6) (w 0x1b1637d86c49413 0x9da505c0f10251 0xe3a506c1910342 0x117c2644a0f8602))) (q (q (w 0xac017843a9423 0x285620882e09427 0x285e1b288dd086e 0xe1a50cc0910715) (w 0x239421c4a1b85ee 0x13ec2a0858891cb 0x6ac29c454183da 0xb8250ec5950b32)) (q (w 0x10ea50fc45f08c6 0xc741704a218606 0x288e263843906ba 0x21de134887703d9) (w 0xaa2512c46b05c1 0x287c21c4a2782c2 0x28ae046838e9453 0x175a516c40b05c1))))))) (q (q (q (q (q (q (w 0x28be2f785f704ae 0x4a2518c0c90251 0x28d613d8a33818e 0x17da51bc44f0bcd) (w 0x150251cc27d0a2a 0x185c36e86450d8e 0x195c32c861d0c2a 0xa3c28b82690ca6)) (q (w 0x6b429b454182f2 0x150230ac5ef0be6 0x70c0ff4541841a 0x1916368854a8c2f) (w 0x1812329c3b71231 0x6e42b181ef122a 0xefc04083888caf 0x1b1e048838e8cb3))) (q (q (w 0x23ba48ac3bd070d 0x9ea48cc797095e 0x28ee0638a0d941a 0x3a51ec0e70252) (w 0x12c441247458e8a 0x1c0c3024a3f9006 0x266c33d461d8c3a 0xc44cdc2d30002)) (q (w 0x3fc06880cd006a 0x267201ac13101fa 0x20ba068c22d0462 0x1322520c80d0962) (w 0x291621b8a438816 0x1e3a0adc15b001d 0xb82523c7970962 0x13cc5174a498792)))) (q (q (q (w 0x1d40954a4b8bde 0x1f5425887d0949b 0x1d342588750949f 0x13341b284c894a3) (w 0xb5416d846f14a7 0x1ff425787fa94ab 0x3040964a579216 0x56252dc12b14b3)) (q (w 0x26344e34905920a 0x132c19284c8931b 0x1ee425987ba94bb 0x203c082876c94bf) (w 0x205c257882694c3 0x1eec25787bc94c7 0x1d3c257875094cb 0xa1c0bc875894cf))) (q (q (w 0x158c248860494d3 0x206c257882a94d7 0x137627684dc94db 0x29be3dc84ad0f7d) (w 0x12fa538c0c501e9 0xb6c2524945928a 0xebc26144a38946 0x29ce043812c894b)) (q (w 0x249613389250589 0x9da53ac50709bd 0xf142654a778472 0x181c44a85e694f3) (w 0x12fa53dc5bf112b 0x1aac3894a7d912e 0x2a06303847914ff 0x266a541c4a90912))))) (q (q (q (q (w 0x1442542c333066e 0x10da543c327063a 0x248c1604a8988ca 0x15e61b585789247) (w 0x187623c861d0d51 0xda354c5630a8d 0x166a191c0230646 0x24d42614a8b8a52)) (q (w 0xf644cd4a8d8852 0x14542cd4a8f87be 0x17a4549c2011523 0x289254ac29b058a) (w 0xf0c5244a2588d2 0x16540ef85789493 0xd9c2af4a978b36 0x22ae19288ab05c2))) (q (q (w 0x2ac053801f006d 0x2a66180843a803f 0x7fa54dc48908f9 0x1341c546e58dca) (w 0x19ac3464a9d80aa 0x2a7e000833b0c22 0x1d92550c39d0b0d 0x142a551c135021e)) (q (w 0x130a552c1850a5a 0x120c53e4aa78732 0x1c9409f87469553 0x181c38c86a49557) (w 0x2ab638986068e33 0x29f2557c49914f9 0x116c3a34ab18912 0x1c1438387129567)))) (q (q (q (w 0x17fc389c6070e0b 0x1a0634082d2956b 0x1d1a55bc1410e8d 0xe442634ab9889e) (w 0x2af6043812e9577 0xb0455fc8fd0c09 0x2b0e043838e9583 0x2b163da828f0e8d)) (q (w 0x1c3e38788930979 0x1a92449c4490e8d 0x1c1430246a58d72 0xe441bb47058c0e) (w 0xacc30d871a958f 0x19e432e4ac98c0e 0x181c133871b0cbb 0x10d401684369597))) (q (q (w 0x2b3e0a08a7c959b 0x2b461c58029070d 0x181a569c8930f75 0x1c2c30247178e2e) (w 0x10d235bc6b70d72 0xc3256acacd0616 0x17da568c38715a2 0x119430a4ad78542)) (q (w 0x9dc015819095b3 0xd9c2634adb84ea 0x22bc3034add86d6 0x1af437f867a915f) (w 0x145c27c467b85a6 0x2b86062827695bf 0x14c428581a10bed 0x2b960c2850a95c7)))))) (q (q (q (q (q (w 0x2b9e2c389a30bfd 0x2ba6285802f0611 0x229c2894aeb8a12 0x1c1c55648a78a12) (w 0x2bb615886618cc2 0x1302577c5290bdd 0x1e0c4c74af18d66 0x263e19f8ad08f07)) (q (w 0x132a579c5bd0c05 0x19fc1694af58722 0x2bde2328ad48cff 0xb4a387c70f0c0d) (w 0x1ae435649e793ce 0x1f1445087c88d5b 0x287255ccab915f3 0x117c56a4afb877a))) (q (q (w 0xaba52fca6f14be 0x225c26046618cc2 0x181c53f847a912f 0x132c20884cc94df) (w 0x2bf61c8870e94ff 0x21a257fc2eb06ed 0xc0421a486985d6 0x2c0e29485949603)) (q (w 0x2c16094804d0259 0xdea583c29b1245 0x68c46d4b0985c6 0x13760a984dc91b7) (w 0x63a120c1510481 0x13cc2eb418f829a 0x13860a984e08baf 0x71a0e2c14f0389)))) (q (q (q (w 0x53c0e441c7829e 0x64e0a681928393 0x2342467c4ef119d 0x13cc2ec48d189e6) (w 0x14de27785368bb3 0x15ea29dc4ef0a75 0x13bc29c457b89e2 0x8fe0a8823e8a73)) (q (w 0x26a24f6c08713d9 0x51c0de49a9829e 0x14962738524837b 0xcea19ec2c90679) (w 0xb2419c433b8592 0x149e27385268673 0x8da2e6c4eb0b99 0x5140be42378292))) (q (q (w 0x15c6274857082fb 0xf921f4c2cb07d1 0xb2c1f343e58596 0x5fe0a2817e87cf) (w 0xbca17ac2c705e9 0x52c26b42f3858e 0x13560a584d489af 0x185a26cc14b09b1)) (q (w 0x12a454d4617810a 0x19360a4864c9537 0x2a7a585c49d0991 0x12ac5464a9f8592) (w 0x2a161648a84951b 0x2a3a586c4a91561 0x183c0004a8f8596 0x184630880008c1f))))) (q (q (q (q (w 0x562000c60d0001 0x18cc0ac460d8c62 0x18ce31a81588c63 0xb4a0acc63702b1) (w 0x1c6c30342d38cfa 0x18ae383862a8c0f 0x189a312c6fb0c49 0x1ae431646278d72)) (q (w 0x18be33c862e8c5b 0x1a0a31ac6ff0d79 0x1bfc31446378dfe 0x18c638086308c53) (w 0x18ca169c70105a5 0x1b6c00046338de6 0x19e6358869a8003 0x19fa307c6b10c1d))) (q (q (w 0x19ac30f467d8d62 0x18fe335863e8c3f 0x1842328c66b0ca1 0x53400746118cd6) (w 0x57e0af800e829b 0x3a0a9c153001d 0x544007414f829e 0x5760ae800e82a3)) (q (w 0x3a335c78b001d 0x1ebc007467f8f46 0x1a6e3d5800e8d07 0x3a358c763001d) (w 0x1e9c00746b98f66 0x3e391800e8d7b 0x5b2003c00702d9 0x340b6400b8016)))) (q (q (q (w 0x5b616684d6801b 0x136226ac2cd09a9 0x13940b644d7859a 0x135627284d482db) (w 0x138226bc4e509ad 0x69446744d989da 0x1b6e001895e89c3 0x1ee4379c33515fd)) (q (w 0x1bfe2b185868df7 0x1c062fc87c70a2e 0x12743b281050cc1 0x2bd438047078456) (w 0xe441de86fa8e37 0x58429c859a8e47 0x28743b1c99103be 0x1c6c3e487230f17))) (q (q (w 0x1c1c38b869112ea 0x1ef43e182e10f9a 0x1eec53285f90f8e 0x41415747078f8a) (w 0x131c24e87650e37 0x2ab434889010e46 0x1c1c23486150e2e 0xb843e287bb14ca)) (q (w 0x17e43e387bd0f86 0x158457d47078456 0x1c0c53586050f92 0x1d9408282af0cbe) (w 0x13243e18483093a 0x1e8e11585f90f8e 0x1e8c2f9826d047d 0x117c21b8ad50186)))))))) (q (q (q (q (q (q (q (w 0x1ef43e182e10e0e 0x1c1e2fc84dd0b76 0x1c5c34887231571 0x1f143de87bb14ca) (w 0x3c45624723898e 0x161c37088830bca 0x27ac3e485170ac6 0xe44391843715aa)) (q (w 0x173c20b87cd098e 0x1f1438385bd0826 0x17e43e387c305c2 0x1c1e2048a428dc3) (w 0x1b863e182e10dc2 0x542010c0210321 0x1f22391c00b000e 0x1c061c883c30e02))) (q (q (w 0x1c6c3b2849f0996 0x1c5c55689751202 0x1e9e3de8a650f47 0x4b409480c713d9) (w 0x1ee41d889590862 0xb6c3e187a30962 0x8ac3d38a530456 0x1ef437084dd0b76)) (q (w 0x132a3d1c7c50bf2 0x4143b247a78906 0x1eae241849f08f6 0x25d435687010996) (w 0xf5c3e68717117a 0x10cc1af8a228e03 0x27b41c6838b085a 0x29943dc83ef0762)))) (q (q (q (w 0x1f343d187010962 0x1b8416d87c50f86 0xec437d47018f7a 0x127c37dc4cb0722) (w 0x1a44480871b0eca 0x1eec5328717155a 0x16ec1158a5308ca 0x1ef437084dd0f8a)) (q (w 0x1e8e38085f90f8e 0x2a023d7c6ab1559 0x294c37047b3866a 0x38450687b4919f) (w 0x32c45e86a5084e 0xfc43a38005018a 0x10f423287bb14ca 0x1c043d183d7119e))) (q (q (w 0x1662380c6e105b6 0x12c43dc47a386d6 0x257e1e183b115f2 0x1f2453586f71119) (w 0x1f0c24f8a970eca 0x1bde3e3895f0f8a 0x146e28d851d1209 0x14e44af86f70995)) (q (w 0x233c21e85d902c6 0x1ef437082db0f9a 0x176638085bd0bf2 0x1bec37bc4830c05) (w 0x223c38b87030d22 0x233c23287bb14ca 0x1ef437087c50bb2 0x1c042de85f90f8e))))) (q (q (q (q (w 0x140628a0c8bb3 0x1bee447866c8dc3 0x109a380c8af0b15 0x4aa467c5e71256) (w 0x257e033892b8202 0x1441a34a2388fa 0x29ae1c683871487 0x2642540cb010f71)) (q (w 0x2ae62ca859b03be 0x1f2435486d10e2d 0xfac5324ac58f8e 0xefc433858a95f3) (w 0x1ebc23e4afb8722 0x1d94587c10515ff 0x2c4619a8483093a 0x414302890308f9))) (q (q (w 0xb8c4534b138922 0x2b1434984d106ee 0x289458ac7c3117a 0x2c4c3b28af51616) (w 0x2c4419a87c90ac6 0x1f0c17087bd0f72 0x2c2e2fc87c70bb2 0x266a58bc5cf15dd)) (q (w 0x2a3a58cc2ed05ca 0x40423e8481091e 0xb9403380690256 0xddc1bc872505da) (w 0x1f042658391079e 0x22f435586930f02 0x132422f87bb155a 0x1ee419a8b111616)))) (q (q (q (w 0x1f0c17085f90f8e 0x158c3824b0b8f7a 0x2c463e387c90e0b 0x14042dd822b0cc1) (w 0x2c441de89151572 0x102c20b84830662 0x2c6e24e8765020a 0x2c4c2b188eb0f91)) (q (w 0x1f1c24e87651636 0x2bec2654b1b8992 0x1f242b1888f0dba 0x132a57dc5f90f8e) (w 0x104457d8b1d877a 0x17642fc8b0b1636 0x2bee3de87c305c2 0x2994258845f1501))) (q (q (w 0x17643de8afb15f2 0x161a57cc7c305c2 0x1bec1624afb915e 0x2c6e55f82c29617) (w 0x35a58fc0c507e1 0x46c08f80bd04b2 0x127c53c42598252 0x2c8e09982c09643)) (q (w 0xcc419a89070f71 0x2c9e080811e964b 0x17a2594c1990c99 0x1454595c2c5110a) (w 0x2cb62cc85950402 0x2c006800712d1 0x14540b78510965f 0x2cce1728a8e9663)))))) (q (q (q (q (q (w 0x120421381011379 0x5c03482e5151e 0x1a941bc837700ce 0x22f419a86ab0d26) (w 0xec439287b9155a 0x1e043e08391078a 0x26f621e87c70692 0x44259ac28f1129)) (q (w 0x6d44824b37800a 0x1f1c5928a549673 0x2be41b285d90bf2 0x1d94082848315fe) (w 0x2c5257fcaf9093e 0xf0c1d887b9066a 0x1f1c57c85d90722 0x2bfe57f84cb0bf2))) (q (q (w 0x2c5611e80e704ed 0x294c23289bd0f75 0x26f62fc8af915fe 0x2c44592c529152d) (w 0x2cee3e184cb0906 0x2c6a452c22b1149 0x16542cd85610402 0x26f459d4b3d8a52)) (q (w 0x26f62ec85f915fe 0x9d2380c5630e01 0x26f43de4aff833e 0x2cee1f7843a937b) (w 0xc041c689ed01d2 0x299425887b90762 0x176457c89bd0f7a 0x26f62348b168bb3)))) (q (q (q (w 0x1b603682ef06f5 0x11ea57cc3e31509 0x1c4c30149039206 0x29942588a80967f) (w 0x3844674a818f7a 0x2d062b08598919f 0x180a5a1c2010c0a 0x2cfa481c1051206)) (q (w 0x1f342df8b458906 0x17925a3c5d90f96 0x145c3a387b5051e 0x297c50087c501e2) (w 0x220c5a38a651502 0x120c3e486030e12 0x1f342df840b0822 0x1f0c17085d90f96))) (q (q (w 0x15e40b085389693 0xe2a2bcca1d1572 0x28742bc89ed0aa6 0x297c50083bd01d2) (w 0x2d245a38a651502 0x1f0c170840b0822 0xc186838c8af3 0x11ea5a3c34700a2)) (q (w 0x2d26301871b0b4a 0x2ab438189010d56 0x1f2c5a5c105111e 0x180a5a6c7650bb2) (w 0x120c5a64b4f8b4a 0x1f0c17087bd093a 0xe2c1a185fa969b 0xef407489ed12d2))))) (q (q (q (q (w 0x297c21b8acd0c2a 0x15e45a68a651502 0x1764208840b082e 0x109a2bcc7c305c2) (w 0x9c0a64a5f81c2 0x109c11588be9503 0x1a9413e87b50b56 0x22f453d8b350dd6)) (q (w 0x29ea45fc5bf155a 0xa3c4674b358536 0x2d361728a84919f 0x19f436b4b5185da) (w 0x1b2429246d78ae2 0x1ec09645258c62 0x2b3406089688c63 0x3b409646c9886e))) (q (q (w 0x2d562bc84c896a7 0x4b2481c4911205 0x15ac4824b5781b2 0x3640944b598ada) (w 0x1f325aec10116b7 0x1f2c1ee87cb117e 0x117c3dd843d0bb2 0x1f0c1708b550e8e)) (q (w 0x24dc30048bf8f7a 0x132422f8a6496bf 0x22fc2bc87c305c2 0x22fe2948aea8af3) (w 0x2d2a5b0c3d7086d 0x15d42cb4b638922 0x9f42de85f296cb 0x4145a44b678c06)))) (q (q (q (w 0x1b8c2c64b498922 0x11a45aa4b69858a 0x15e63e182e10af2 0x15e25aac4690991) (w 0x32c3704b6b94a6 0x47c05f80d68dc3 0xa421d40bf8246 0x2db628a8594823f)) (q (w 0x1f2c3e68b350e8d 0x2cd65b5843d0bb2 0x2512597c7c3165d 0x279c1f34b6f8276) (w 0x11e41b884bc93cf 0x1a8c35588f30846 0x2dc638a8aad117a 0x1c3a5b9c8f30979))) (q (q (w 0xf745b84b75873a 0x404033812696ef 0x2dee1108b2e96f3 0x2df62408b5d084d) (w 0x17fa5bfc1410581 0xf5c21a4b818ac6 0xfca5c1c47905c6 0x2e1621c8435018a)) (q (w 0x1f3236ac6d50ae1 0x14544f14b879566 0x2e2e2fc87ca9713 0x2e1c55bcab714f9) (w 0x10a4009837c970f 0xbac0b64b8d85da 0xf4021837d0a9a 0x250435f8b8d0c12))))))) (q (q (q (q (q (q (w 0x12f41cc83930cfa 0x275c34988f308fa 0x2ab445e86a30d56 0x2e2c3e383350e2a) (w 0x1eec5b883df07b2 0x2e1e2448b8696e3 0x2e3e1a8834d06ed 0xddc02080130c21)) (q (w 0x2d41f44b9186f6 0x1d1a05ac4230852 0x2ec1f243e9826a 0xcf25c9c5a90b4e) (w 0x1061bd83770082 0x151a19ec31f08e1 0x1b2a5cac357069a 0x2e1c3de46cb8c26))) (q (q (w 0x2e5e47484be970f 0x2e6628983210a15 0x10e25b6cb6d09f1 0xbfc1704b9b860e) (w 0x2e7633682c485ff 0x132a5cfc0c704ed 0xcac55c4ba19492 0x2cd45a28a5c9747)) (q (w 0x1efc3e687cb0b7e 0xa6415f4b35970e 0x17e459a4b458426 0xb545d184cc974b) (w 0x176416b87c31492 0x2e945c387bf166a 0x2e8c5d28b109747 0x2e8c2418a5c9747)))) (q (q (q (w 0x2e1c3df8b350bb2 0x2e1e2b0859c966b 0x1f1a5d1c2eb0845 0x2d625d2c5f90ac6) (w 0x180c2e585c9168a 0x15ac2c34ba78c0a 0x2e825d4c3950ad7 0xf0c2bc4bab9422)) (q (w 0x2e125d6c4c70792 0x2e125d7c2d7063a 0xb025d8c2d705fa 0x2ece14d86070cee) (w 0x2ed616a852b1571 0x1bc25dbc3d70b55 0x16f42f84bb98c26 0x24dc160860304fa))) (q (q (w 0x130435d86b50cee 0x6f259ecb3d0722 0x10e231ec6330c7a 0x14a459e4bbb81de) (w 0x1d409f8724967b 0x4a409587830e8e 0x1a244a04bbd8f76 0x1adc26040418082)) (q (w 0x3a456946898932 0x4ac012807512d2 0xbc0c746b78252 0x9025dfc50b0a12) (w 0x2f0613d8279049e 0x10e25e1c0ed031a 0x17ca17ec2fd08ce 0x29f413e8bc5887a))))) (q (q (q (q (w 0x3a44b44bc78582 0x2c225e4cacd086e 0x2c26097843900ce 0x16540d38b7b07a1) (w 0x14cc1704bcb8b2e 0x119c23082e0979b 0x142418f8aea88c3 0x2f4620b8a2e979f)) (q (w 0x21c25e9c52915de 0x28ba438c41106ca 0x16525eac2d70a66 0x14bc5174bd78ae6) (w 0x2f660d38b2e8a5f 0x5f60be860f0c75 0x2f6e16b8327145d 0x2f7638a86ed0b4d))) (q (q (w 0x1f2c5bbc89316ed 0x2f7e3df87bd0912 0x2cba5f0c29f0be5 0x2f2c2a7857515c6) (w 0x28bc2fb85d505b6 0x2b8e3e1852915de 0x43c23d83d70d91 0x1d942608bbd0202)) (q (w 0x22f45a586b30d5a 0x1b263dd8489111e 0x1f241ce87bd0f96 0x2f7c3dd8bb115c6) (w 0x2b8e3df8b3506de 0x2dde3e58b770f79 0x4045de86b71619 0x2f5456a83d708f6)))) (q (q (q (w 0xe741cf87c90e4a 0x2cd41b787c30d92 0x1eec3e588bd0d5a 0x2b8c3de848916ee) (w 0x14c456b46b78f7e 0x2b8e0eb82248d93 0x22f435687ab1759 0x1adc3e18bd50af2)) (q (w 0x1ef43e583dd166a 0xb5c16d85788f57 0x10ac0598b9096ef 0x1afc360867d05ca) (w 0x98419b817c9723 0xddc05981950032 0x1354175842b09fa 0x17f42d385ab1722))) (q (q (w 0x123455d858d0b0e 0x1e043db87c10906 0x2daa059cba907ba 0x2cd45bb87c30a5e) (w 0x10aa130c6b702fb 0x9843e282eb16b6 0x1bb4059847b0202 0x1a4c35286ad0d8a)) (q (w 0x223c45e87150dba 0x1eac51787c90a2a 0x2ddc59a853d0f86 0x1ef43e583dd0d6e) (w 0x28bc1908b6a8167 0x1eec5bb8b850f86 0x2ce35b8b350166 0xe742b185a115cd)))))) (q (q (q (q (q (w 0x1ecc19a87c9158a 0x1f1c3e587bd0912 0x10c2b3899a84c3 0x15342a382ef05ce) (w 0x14a43e284d309f2 0x1b144eb8a9b04c2 0x2ab41ed83e30d5a 0x1f043d988bd0e2a)) (q (w 0x1f2c59a87810f6e 0x1ef424487c7066a 0x2f2c3e442618a2a 0x17542ff85610ac6) (w 0x17dc16b82db0b7a 0x223c3818a2f0bde 0x1f1c59a836f0f86 0x1efc13087bd0912))) (q (q (w 0x5f60be82618166 0xb8c1758b850f75 0x29242a3856116da 0x2ab456286c513ae) (w 0x5f43e284d30e2a 0x1f1c19a87cb0f86 0x9845bb87bd0166 0x5f61ed8af88167)) (q (w 0x16b42e280b71509 0x2c32130c17d0b4e 0x10f43a382ef8282 0xf6e3df87bd0166) (w 0x19ea1f1c3dd1745 0x16b42d584d50b8a 0xb943da82770456 0x109c21180d901c2)))) (q (q (q (w 0x1c5435286ed07c6 0x1edc3e085ed117a 0x1f0c5128349087a 0x11943dd83dd0e8e) (w 0x1f2c0598b3507b6 0xb94130452f8f7a 0x108c23c847b01be 0x1a9435686ed084e)) (q (w 0x9861ee88bd0e2a 0x4a22e2ca4917ad 0x2a1424085d58202 0x36406d80df05ca) (w 0x1ab424684270846 0x134445e82610d4a 0xdbc3c087c1179e 0x1eec1ee8747087a))) (q (q (w 0x2cc59a83db08ca 0x14f429787bd0f96 0xf8e38c83e284c3 0x1eec1f182610f89) (w 0x2cc21e83db08ca 0x98659a87cb0f7a 0x22f435286ad16f9 0xf7413087c7066a)) (q (w 0x10f41ed84650f76 0x2cd43e587bd0166 0x9862e88be08167 0x2cba1edc3251769) (w 0x35c090452f8aee 0x2a6c0808bbc8bfb 0xcd445e8b0d0d5a 0x2cc20d85f90f8e))))) (q (q (q (q (w 0x2ca33dc43d0f7e 0x19ec5b846b78bf2 0x1e043db87c10912 0x10f43df80b30b3e) (w 0x1bfe1ce86fe8cf7 0x278a33dc67b0f79 0x1c0c25e85ff0722 0x223c38cc4890d66)) (q (w 0x1f242948aef0b7a 0x122433d8b3516ea 0x17e43e347ab8f7e 0x1b7437fc6ff13c7) (w 0x1454294888f0f92 0x28be3df80b3166a 0x279c1cc831306ed 0x159c54d83f90172))) (q (q (w 0x17e43e383350f66 0x1ab42f785bd0bfe 0x223c45e87030d26 0x2cc2cf87b70f82) (w 0x1efc244867b166a 0x2b523d5ca2f0f56 0x2aee3e387b307ae 0x1b743df86ff0f91)) (q (w 0x1bfe0598515111e 0x1bfc29985f91575 0x19ec59a80b306de 0x1eac3dd87bf0912) (w 0x16f45d285fe8dff 0x2cc33d86ff0bde 0x1c0c3df8489166a 0xc4c4f347ab911e)))) (q (q (q (w 0x2aee25e837707f2 0x167439281a716f5 0x2e455d8391073e 0xcd43d985671536) (w 0x1eac3e486b70f8e 0x16f42e885ff0ac2 0x1ab437f85ef0bee 0x22f435987030d26)) (q (w 0x167c3db87c1111e 0x122433d8b350166 0x544cd45678f7e 0xf7c1cc8393007a) (w 0x1bcc54d837d07b2 0x1a4c24483350f66 0x278c17588bd0d5a 0x1f1436282eb09fa))) (q (q (w 0x1f0428a8a2f0e2a 0x1efc05987810f6e 0x19ec2f78b348dff 0x165420e8ac68cf7) (w 0x1c0c2ff85610e32 0x1ecc2b187c90912 0x17fc35b87c7066a 0x1c0c349867b0b7a)) (q (w 0x1efc244888f117a 0x159e3de85670dfe 0x16542cd857517b1 0x11ac19384cc8cf7) (w 0x2cd405985670bb2 0x158c35b87c68dff 0x16f444787030bfe 0x176423586ff0bde))))))))) (q (q (q (q (q (q (q (q (w 0x1ade59a85670166 0x17dc2e8867b1571 0x1f2452485330bde 0xb545bb87c30d6e) (w 0x159c05985d908d6 0x120c264467b966a 0x159c2ec846b0cf6 0x4aa059cb350166)) (q (w 0x19ee08085678102 0x1ab42138b5d08f5 0x15cc17046b78d4a 0x1c6618085088dff) (w 0x2a8c04087830259 0x1e0609f8bbd0e4a 0x1e0e1c3831f15a1 0x29f43c0c41b0f01))) (q (q (w 0x1eae05987b90e8e 0x278e21e87c18f7e 0x1ade1ee86b71179 0x10f43e589e30f76) (w 0xb4417a49e38f7a 0x2c43088a9f0d0e 0x11e423d801b008a 0x1d1a517c4270846)) (q (w 0xf5c5e447818f02 0x13e255dc4791547 0x2b1617187c509a6 0x10d2563c387120e) (w 0x2a0c1eb8b01158a 0x4a2562cac70662 0x2b9e0748ac7821a 0x2cc3dc838b13da)))) (q (q (q (w 0xd0c5518a8295f3 0x2d2c3b28af90662 0x2a8e3e380b30f72 0x145405987b9158a) (w 0x2b163e587150d8a 0x22a618188a90871 0x16543e485631545 0x223c38185ff0ac2)) (q (w 0x2b142f785bd0f96 0x1acc3c084c08bff 0x278c2ff8391111e 0x17fe05987b90f7e) (w 0x1e0629a85290321 0x1eec3e588930d6d 0x297a2ffc7bf0bfe 0x17fc3de47c98892))) (q (q (w 0x16f413e85f48bff 0x108c00d82f48beb 0xf7451742f5884e 0x278e45489689127) (w 0x1eaa517c0eb1531 0xb4c3424a5f9566 0x844109861285a7 0x14740ba84fa8d0b)) (q (w 0x1f3452f87be82eb 0x1adc3de451d8bfe 0x14744bb87cb0f76 0x193228ec7bf0bfe) (w 0x1bbc2e645ff848a 0xd7c50a46b78cfa 0x14742fc8b108ddf 0x2a8e28a8510942b))))) (q (q (q (q (w 0x1732559c0670715 0xd0c1c54ac59772 0xfbc075843695f3 0x2cbe1b085949623) (w 0x2cd61d98529120e 0x2d2e1a080870715 0x2ae25b5cb3d0f7d 0x4fc16d87250782)) (q (w 0x2dac3df874708da 0x2cc3dc85f907b6 0x14a43df851d0f56 0x19ec5554725942a) (w 0x1ab43c1833108fa 0x12fc25e88bd0722 0x1ee444787bd0d66 0xcfc1c3467b8166))) (q (q (w 0x19ee3d5867a9557 0x19ea3d5c3b31371 0x1c6233dc7bf0e4a 0x14a45778b010b62) (w 0x17cc13685ba8b63 0x1c961f585cf086e 0x26e61d98b4b13c5 0xb841dc85331571)) (q (w 0x286e1dc8a1a93c7 0x263a5b5c3ef086d 0x69c297498f85aa 0x16542cd8ab90ba2) (w 0x14be2948aef0bee 0x4041f482590ec9 0xd7c1b187bd08fa 0xb5416d8ad10662)))) (q (q (q (w 0xb5c5a38ad087d3 0x22f435683e913c6 0x17e43e1852f14fa 0x1f0457e80b30f72) (w 0x285428e87bf0cf6 0x25a45a589e287d3 0x13743e18b110e4a 0x22a43e685f90b62)) (q (w 0x14be05987b9087a 0x2aec1f7853f10e9 0x14543de8b4b1372 0x1c0c30285610b2a) (w 0x1b1445e86ad111e 0x1f1c2d887c50e2a 0x1ee43e6843d0bf2 0x30c11f453f8166))) (q (q (w 0x19ee21b85f30b76 0x14fc4f183eb0b9e 0x17e426e87c30a5e 0x1ee43e6843d0b62) (w 0x1c9433d452f8166 0xecc4f183eb0b9e 0x16c42fc84dd0a5e 0x1f3405987b90f86)) (q (w 0x1efc1f48ad3087a 0xfa650a87cd0a3a 0xe3228ec1a70b35 0x14be18089071486) (w 0xe3c29fc0550255 0x19ee1b087628b63 0x2ada392ca9d0255 0x2ae23b1c5db12ee)))))) (q (q (q (q (q (w 0x19ec50e47c1965e 0x2ae23e2cad10cf7 0xb542fc8a6b0642 0x297c3b147c78772) (w 0x28b21f4c3e90f7e 0x227c2f4476386be 0x24a447f889290eb 0x2742449c4bf0d66)) (q (w 0x12243de489f8466 0xe321f4c7bf07d2 0x10241f949698102 0x10e40628b0092ef) (w 0x30454c49b98602 0xcac4534a158192 0x1bd42f14a438a12 0x2ade040838a94bf))) (q (q (w 0xb1206ac0d50241 0x19b426185e90b0a 0x1c5444788f31106 0xf742134121917a) (w 0x2b4e1ee84229577 0x10d257ec5bf1245 0x132a597c2f707de 0x1ee41f48b770ca6)) (q (w 0x233a5a3c7c30166 0x262a467c5bf07ba 0x233c5c5498b911e 0x27b408689ff0f6a) (w 0x1d1c3e6843d0f7a 0x29ac5128a1f0f76 0x15e4266831f071a 0x2ddc3298b47093e)))) (q (q (q (w 0x1f0c05987b907d2 0x1d945b187bc919f 0x18641584765919e 0x194c25384ca8c33) (w 0x1f0c05987b916ee 0x1f2c2ec82d5119e 0x9d2059c3e90eca 0x41423d43e98456)) (q (w 0x1f0e20b82e08ecb 0x233e170836b0b29 0xd7c1b58b030f05 0x2d1e1d88a2493db) (w 0x15225a5c4130bad 0x2040964b63836a 0xcac0d5853a96db 0x172c2e48b5896e3))) (q (q (w 0x24ee49d85e496f7 0x2df601580c50299 0x1d225c5c4891289 0x92a5c8c7e508b6) (w 0x6640e983550806 0x1e1a0e9c117022a 0x113c3a4424b821a 0xa6c3f243558fca)) (q (w 0x122447b82c28807 0x14c015814e91ef 0x2e9609a87489747 0xafa5d6c1330e91) (w 0x10244564bb98df6 0x2ef651083030872 0x2f26290852316b1 0x2822125c10f0495))))) (q (q (q (q (w 0xa4c1604bcb8dc6 0xb04126860297af 0x80c103860c97b3 0x238647082c297bf) (w 0x2f8624f849d05c1 0xb025b7c48b16dd 0x81c0ac4be38522 0x2c3c34be58406)) (q (w 0x2f9e00387db001a 0x7ea03ec07d03f9 0x16440fd4be9843e 0x2fae2c981fc8b23) (w 0xe3a5f6c21903f5 0x10241f84bef8112 0x1b940c981fe97e3 0x2fd605d864c97e7))) (q (q (w 0x26a60fe89a903fd 0x28925fbc1c903f1 0x7f25fcc4690b8a 0x15542cc4bfb843e) (w 0x2ffe048838c97fb 0x11ba58fc409163d 0x1f6c5f34c018826 0x300e1df84ca97cf)) (q (w 0x28c05381a90645 0x82c28b8b2a980b 0x6bc197801e9657 0x6940c940ab8156) (w 0x4b40148438980f 0x3d600480f49813 0x192605c36b1439 0x303608d811d03c2)))) (q (q (q (w 0x27e2607c1051301 0x17ba4c0c9811382 0x8cc2d449c197a2 0x10d45be843897a3) (w 0x304e11982669823 0x22da60ac59303f5 0x266245bca090372 0xa1c4e84c178122)) (q (w 0x26ee0d889ba93a3 0x24924e8c22b13a1 0x249c1624925850e 0x306e4bb84389833) (w 0x54260ec0ef0f35 0x3bc4624c1f8186 0x64c0b081c89843 0x2fcc02989a917e6))) (q (q (w 0x1b1c4c2838c9847 0x7fc02989a8930b 0x2396472838c984b 0x28861818a210d8e) (w 0x1802613cc170259 0x249c1604c298ad2 0xc045f94927850e 0x4ac02a80530d8e)) (q (w 0x3c4074879b1857 0x26644628c271842 0x8040fb4c17982e 0x30b6143874c9843) (w 0x30be10a8bcb0585 0x7fa618c18904f1 0x2882619c14f029a 0x3062510c09101de))))))) (q (q (q (q (q (q (w 0x30ac3cb4c35850e 0x288461380f101d2 0x26640488825101e 0x305e60b84ab0952) (w 0x1e5a2d8c0870b61 0x26aa613c0ef01d2 0x309c0968129142a 0x23144cc83010b62)) (q (w 0x144c0d2818e9857 0xf04397418f8a12 0x30de10582091056 0x1d4261cc2870ea1) (w 0x249c3a84c3b8282 0x30ec43f812d01b2 0x1ef441081791872 0x21fe61589e5182e))) (q (q (w 0x4a44d5808d1475 0x266460b80f1025a 0xac251dcc2b118a 0x21fc3ea4c2b935a) (w 0x2854094487f9476 0x3bc0964a3b81d2 0x28ec4d5879b187b 0x23144cc83010b62)) (q (w 0x249a51dc87f0952 0x43c0bc87710266 0x3c43cd87530fae 0x4b409580d901de) (w 0x12a43df88c51356 0x28ec4f28c1710fe 0x5e413d87d6924f 0x19b444581f102de)))) (q (q (q (w 0x1dc410481370586 0x20408680c70e62 0x3a4096812900ce 0x266451d89e5124e) (w 0x21fc25487bf118a 0x4dc16147bf982e 0x23164e787d690ff 0x1cc2493c13d110d)) (q (w 0x82c10488390782 0x26ae0468b529333 0x25fa4e7c4d10a99 0xc8c1c6497f811a) (w 0xab24f2c0a9035e 0x152a51dc1ef135a 0xcac28846cf8d9e 0x30fe1048924982f))) (q (q (w 0x31063a780e90e89 0x2a1a621c3010a25 0xc040c74c4582de 0x6841208276988f) (w 0x31265e0819102c6 0x157a625c4d30b4d 0xbca626c5f909be 0x16aa169c2c705a6)) (q (w 0x192c0f64c4f8dd6 0x314e119826498a3 0x13b427787191081 0x283c4728a9898ab) (w 0xd041c548e58602 0xb34272899c8683 0x3166180851098af 0x316e19583210871))))) (q (q (q (q (w 0x3176336892104c9 0x280a62fc1b11369 0x280e21d84370052 0x318662480271781) (w 0x318e01380290a25 0x31961f68411086d 0x23ba633c2090585 0x3d2634c0ed01ce)) (q (w 0x113c44840f58006 0xab40b783e89123 0xfa6325861b03da 0x9e413a80ed183d) (w 0x31b60bc883498d7 0xe3217dc2fb13b1 0x27661dc8ab90642 0x2a42637c5290a15))) (q (q (w 0x8b41564a918722 0x4f40708c3498e3 0x133424e865298e7 0x12bc639875098eb) (w 0x3044d2879698e7 0xefc5b68a570256 0x1efc639872f0102 0x166a639c4af14ae)) (q (w 0x1cbc536808113ca 0x804104820b186e 0x27962578a5718e6 0x4b409580c11231) (w 0xc1652b8383060a 0x26722abc557068d 0xafc0d981b704fe 0x1fac3ca8823133b)))) (q (q (q (w 0x23448681ef015a 0x242c2ab838f00ce 0x1b9c33b864b14ae 0x144428985150b1a) (w 0xe440b88177060a 0xefc397820d0762 0x1efc1de8a6d095e 0x5bc0bc8a6314ae)) (q (w 0x1bbc265430593ca 0xe3417c84cd0aaf 0xd261bc7bf0716 0x28ec32d81b70c4e) (w 0x17e4416823304ce 0x1e5441186571052 0x2c0c536820d0fd6 0x1dbc533846f01c2))) (q (q (w 0xb841a4849f06d6 0x20439780671872 0x27940bc8a63186e 0x10f42578a57123a) (w 0x1efc26584110906 0xbe460b465b860a 0x5e4531816f0cb6 0xc142668a5713ca)) (q (w 0x8cc41643058f7e 0x39c51982768cb7 0x28ce015812c93cb 0x31ac4f28797011a) (w 0x12bc52b83050faa 0x444046812a860b 0x39c48c4a3b8f2e 0x16fc416491981da)))))) (q (q (q (q (q (w 0x222c336887e982f 0x204397806703e2 0x9ec0b7810d0ede 0x242c4868129018e) (w 0x2464096808d095e 0x204397820914ae 0x12bc52b8919025a 0x6e42fc8828986f)) (q (w 0x4dc4ca8641105a 0x2434080810d0ede 0x4b40948067011a 0x26561048a571216) (w 0x238232dc5f90cb5 0x7bc033812b0202 0x222c32d88290372 0x4f41628c3f0cda))) (q (q (w 0x8244ca80d914ce 0x246c182827d095e 0x30141c4465b986e 0xa94512835f06da) (w 0x2041df84cd0996 0x24743df865b0e5e 0x30dc18284af14ae 0x196e4b986fe860b)) (q (w 0x2d1c26546ff8b32 0x18324cac7bf0992 0x3342c586090ade 0x3f41d38031019e) (w 0xc32018c03501fe 0xd0451240358642 0x163420b89fa819f 0x265426683910ca6)))) (q (q (q (w 0x1efc21e844f105e 0x3f652b84af123a 0xc43138675110d 0x1fac3ca882301fa) (w 0xc140438b570072 0x83409884af14ae 0x2d1c20b85f28063 0x1b9c33b88868683)) (q (w 0x194a018c1310062 0x33c26643418682 0x24743df89950682 0x20ba067ca57010e) (w 0xc413e80cf0536 0x22c2018c305095e 0x132c1c58411063e 0x1efc1de838d099a))) (q (q (w 0x25d407e80fe819f 0xa5c33886730c4a 0x8340988b5710fe 0x33c53680310066) (w 0x247452b8305010e 0xefc60286588063 0x15402580310e5e 0x21c25787bf0256)) (q (w 0xc32018ca57060a 0xc43a84033863e 0x43c0954031895e 0x21c018876f019f) (w 0xc62578a57060a 0x14c07a895d0619 0x4ac09680030b62 0x298c4c682b081fb))))) (q (q (q (q (w 0x2dc4417850d051e 0x12742648995087a 0x26140d8855b1476 0xb40ff81fd0d8e) (w 0x24643cb891b0056 0x3040808a6701fa 0x2424532812d0256 0x12bc329890b0062)) (q (w 0xef453683b7123a 0x1e5a07eca570f7e 0x3f41c68a9d005a 0x2424096812b0182) (w 0x295c018890b095e 0x40c06681148063 0x3f626985a8819b 0xdea07fc5330b29))) (q (q (w 0xe842c6410385d6 0xd0632381f2860b 0x1f5a286c1791259 0x2784059455b98da) (w 0x18964ee86068adf 0x213400580070d05 0x191e045812c8c4f 0x1c0a7814d03f1)) (q (w 0x13454046598016 0x1962363c1fb03f2 0x102c1f94659801a 0x221e10c86c690ff) (w 0x166c458c3671321 0x22c0af491b8b2e 0x22c0a7491d810a 0x8640fc81fd037e)))) (q (q (q (w 0x26365cc8308925b 0x7e24eec4db0a25 0xfc24f0c1a70342 0x7044d449fb8816) (w 0xebc4044a3b83fe 0x6240494a63873e 0x116c3a04a659406 0x116c3a84a6d8efe)) (q (w 0x93c13d4a81905e 0x184c360816c96e3 0x30e619a8376986f 0x2812636c33506f1) (w 0x2140074c7387de 0x251a63bc08b00fe 0x61c13d4c7981e2 0xfb61f682e098f7))) (q (q (w 0x3c403a807b128d 0x122424c876e98fb 0x32062df880a98ff 0x320e2648a53094d) (w 0x2a3a642c4d30fb9 0x2baa643c3370666 0x322627682d909de 0x322e16a82d7094d)) (q (w 0x29724bccc7f12f1 0x10f42644c8d9916 0xafa648c483191f 0xf2c1704c5d98ba) (w 0xac0fe4c93878a 0x11745ac4c95804a 0xf4214ec29d052a 0xe74260445d85b6)))))))) (q (q (q (q (q (q (q (w 0x7f402781c8992f 0x69c0d0816113c2 0x278628b85888343 0x29245da4c998416) (w 0x19c0fd4bb585ae 0x327652484c69937 0xb8264fc33508f9 0x105c6414ca1879a)) (q (w 0x141854ca38992 0x2bea652c3f3170a 0x1efc5c54afb8ac6 0xcac29d4b8b896a) (w 0x32a62f681ad194f 0x193c0bf8155046d 0x5405b860f0c76 0x7b40f782ad0562))) (q (q (w 0xafc336888b0cbe 0xf415840158372 0x556445865f03de 0x6e415f80150cda) (w 0x5560dc8154802b 0x22220bfc1b90a91 0xe2a31dc32b063e 0xae2327c3bf0106)) (q (w 0x2c2a15bc2b702ce 0x1c5a15cc141050e 0x304244ec4d3113a 0x14ea655c003005e) (w 0x113c35c4cad864e 0x5346354caf8e8a 0x22e622388b89963 0x22e43b084491079)))) (q (q (q (w 0x228e45188109967 0x1f0a51ac0e71469 0x133452984c9064e 0xc9c60a85368f87) (w 0xb5c16d83d2982b 0x32cc451881e996b 0x1d3422487fa996f 0x32ee12982749973)) (q (w 0x2b5265ec0c9086d 0x20ea190c4350642 0x7e265fc75f0892 0x30c1204cc1809e) (w 0x7f2661c27904ea 0x104c32d4cc19982 0x196e2fb891b0be2 0x6960d581a503f9))) (q (q (w 0xe32662c0e91865 0x2762663c035182a 0xd1c43949d985aa 0x4ec47b4cc985aa) (w 0x333629a891a9997 0x333e3f0839d0fa1 0xc2668ca1f0999 0x10bc58f40318836)) (q (w 0x21fe064887e963f 0x228a634c0f118d1 0x3439148a39172 0x3fe1dc80fe8e47) (w 0x31ea1dcc4af1575 0x12c437948b981e6 0x2aee1928bae8de7 0x315a5d7c2d917a9))))) (q (q (q (q (w 0xb2c4f34bd58296 0x2f0e0028bc293cf 0xf8a35bc4eb0d6d 0x4f461f43e38962) (w 0x1f0e27787c2987f 0x2e3262bc1611999 0x13a45ac4b8d8966 0x23de25488f696b3)) (q (w 0x2dea5e4c4e71791 0x139c28d4b7b89d2 0x31ee2548cca8a37 0x224a532c02714c9) (w 0x12ac3e448938952 0x12be2578ad28f93 0x2dba569c4ad192d 0x12b45ba4b6f8952))) (q (q (w 0x1ece25887b296eb 0x331a4c2c0911309 0x1bc1bd4c978dca 0x12ae25582eb073e) (w 0x2f0208fc025023d 0x136c5744cc7830e 0x134c27d48899112 0x332e0018b3695d3)) (q (w 0x33360178505180d 0x334e38f839f0ed5 0x13f24c8c2d51321 0x39c53b4cd585d6) (w 0x2d9628a8b6494ef 0x90266bc35d0689 0x140c84cd9818e 0x165a0c8ccc30482)))) (q (q (q (w 0x136266dc4ef09e2 0xc2c21c4cdd8b6a 0x6240c0896e99bf 0x338e012827899c3) (w 0x27fa29cc9910a71 0x8f413d4991821a 0x94c66c4ce581ce 0xc3266cc12f04ee)) (q (w 0x182a4c2c9851992 0x15741a34cc980ae 0x1b1e02986c699cf 0x14ee2858b990a75) (w 0x33a674ca770019 0x232c1864ceb810a 0x15c029838f10e6 0x33b6041838c90e7))) (q (q (w 0x17c2293c6cb0a4d 0x318446546cb8a52 0x23417d4cef81e2 0x31ac0c3814c85f7) (w 0x39c0768c3299e3 0x1cc41d087fe99e7 0x33de03f812c99eb 0x9da67cc23904e9)) (q (w 0x219267dc5f104a6 0x30ca67ec8570a2e 0x3435c4cff801a 0x340642880070016) (w 0x2e7a4c6c98d0a25 0xd0c3054b9f81ce 0x2e7c4a54d038006 0x34160488cf119e6)))))) (q (q (q (q (q (w 0x2072683c0e7025d 0xcd42a64d098b7e 0x174e2e985ba9a17 0xda686c1c103f1) (w 0xf742d3432f865e 0x344624f8a1e9a1f 0x213214ec4550539 0x189a22ac8510b7e)) (q (w 0x2c00686b90b7e 0x54a22ac455000e 0x13b4003800b001a 0x344e0c4853a8c4f) (w 0x175a68ac00d0299 0x16fc43045d7881a 0x1dfc248882e9a2f 0x1df4248882c9a33))) (q (q (w 0x103c206825a9a37 0x34762df87e4881f 0x2b7a1aac3550fa5 0x145c2f24d1f89a6) (w 0x27e44d18a089a43 0x348e34286809347 0x338a692c44f0771 0xc942fb4ce3804e)) (q (w 0x14e448d4d27864e 0x34a607582768a73 0xe2a695c18904e9 0x19a2027c04f00ae) (w 0x23a433447138e26 0x2d2c2fb48e9897e 0x178a696c5f11697 0x34be5ac8bc90896)))) (q (q (q (w 0x189a698c0f11861 0xdf2699c29f0542 0x7ba69ac8bd0d26 0x1d6c62681b11856) (w 0x1c7410681050cae 0x287403380810eba 0x1d1c48387570716 0xdac24f87411432)) (q (w 0x299c2318a1f0dde 0x120c3ab875114a2 0x299a32bc5db098a 0x194c438840b1602) (w 0x1d1269bc7bf0eae 0xd7c0438a1f1372 0x1d5c1808907071a 0x299c69b897f0f7e))) (q (q (w 0x34e626687be9a6f 0x133269dc59f0bf5 0x34f653387bf08ca 0x1efc3b086570999) (w 0x17e43af46579a7a 0x24dc4d186690eb6 0x2e8a69ec58d0dbe 0x7f4096812b14b6)) (q (w 0x8343a3809103f6 0x1d8428b8d3d0402 0x105c38e8a6715b2 0xef432983bf0eba) (w 0x1d6432b8391076e 0x1efc24187571a6e 0xb0c47e86688caf 0x195e32b8a5091fb))))) (q (q (q (q (w 0x296e20d80ef1881 0x299e07380ed0e89 0x1af2488c911057d 0x2114006800b000e) (w 0x234e46981ee9747 0x31060068007029d 0x34de40281790fa1 0x1b3e0dc86cf118d)) (q (w 0x7e25dfc529177d 0x2b3269ec16f0362 0x6e43ef4a2d945a 0x34003879a9a7f) (w 0x4d438e4d418016 0x12c03241398272 0x1f426a1c123023a 0x3a636c7df18da))) (q (q (w 0x20cc6a04d458016 0x34003867e9a83 0xde26a3c8410016 0x181a324c1ef0c92) (w 0x5e442c4c5198a2 0xf042cd4d498fca 0x104e20988d09a97 0x9aa6a6c20b0585)) (q (w 0x19443784d4f8462 0x8de12482370b9a 0x17ba328c5bd1789 0x214a5e2c4f309de) (w 0x7c446387df02f2 0x2afe55f82be9aa3 0x31aa585c2891615 0x1fc5f44d539982)))) (q (q (q (w 0x289e0b38a2697d3 0x245230cc61908f9 0x205452482e113fa 0x27f66348128922b) (w 0x2dfa6aac4930cf9 0x19dc3a78d578536 0xe8c2b54d598c0e 0x356e34286f08ad7)) (q (w 0x357624b84930d01 0x356e1268d5b0b99 0x3552553c457154d 0x167c6614d55892e) (w 0x16fc2e58c369abf 0x184a6b0c601186f 0x1802141c28d0506 0x2f42146c5890bbe))) (q (q (w 0x27a22efc81d1a12 0x4aa4f4c47307f6 0x70c0fd4bd180fe 0x359636885489ac7) (w 0x26326b3c08903f5 0x2d7c3374c6398c6 0x23e04789a896bf 0x33c26b4c10f1499)) (q (w 0x18cc36a4d6b810a 0x158c6b287168dab 0x1cb41e785989acb 0x2b4416b89149adb) (w 0x80415f4915877a 0x35be1df84cc95a3 0x35c6264849d1925 0x120c4f54d73899a))))))) (q (q (q (q (q (q (w 0x342457e8989087a 0x4044a54d75903a 0x35e610a83049aef 0x1cb46bdc13d0e9d) (w 0x23ba6bfc07f1afb 0xa1c6094d8180a6 0xabc33188fb0e9e 0x4b409580d90202)) (q (w 0x32546c046639afe 0x223a6c0c0c103f6 0x36160488d8394ae 0x5bc5abcb5704d1) (w 0x24ac4da81b103fe 0x361e160866d1242 0x150e302854308f9 0xb043368d851b0d))) (q (q (w 0x36163e989a10fa6 0x25d44088af51411 0x2afc33984830912 0x268457ac563057e) (w 0x35ec396821f1036 0x4b40958d810402 0x203c40c8d851afe 0xaba6c2c7d30bf2)) (q (w 0x248432f8c1316ba 0x207411982c10cda 0x8cc33187d31342 0x198e3e98d85103a) (w 0x13326c2c9bd1491 0x87c6c04d879926 0x35ec095812d0e5a 0x8041614d899afe)))) (q (q (q (w 0x181c33b89b09b17 0xe8e1d18d229363 0x1d926c6c027180d 0x16f45db47658916) (w 0x2d565aa8ba0976f 0x33dc6c0cd810255 0x35ec6c7c72d00fe 0x36066c0812c9af7)) (q (w 0x19826c8c4150245 0x3d40884d938466 0x122c44b4d958182 0x366610589649b2f) (w 0x2f1a4d8c9971361 0x352a5e3c6070cee 0x82c15f4d9b8a2a 0x1efc4d888109b3b))) (q (q (w 0x135c0ba49b18fa6 0x1824307860d0d7e 0x9a40db81b30026 0x222c49086c303da) (w 0x19b4119822d0462 0x5e415f8c5d1222 0x29fc37f84cc82eb 0x82440d872d079e)) (q (w 0x1bfe40a82010416 0x2c436081b70c21 0x274c26a82ad02ee 0x177c1198c531826) (w 0x17e43c887e9103a 0x19b4490865f0dd2 0x26c437f8175057e 0x14f43f488130f22))))) (q (q (q (q (w 0x198c3dd881f125e 0xdac17041758fa6 0x25ce2cc89730bbf 0x29fc5d08d9f899a) (w 0x804104872d079e 0x5e446b881b11aa 0x235e40c81b9102a 0x1afc2b4816d02fd)) (q (w 0x8c4304860f0c1a 0x5541568c710466 0x5dc0b8865f12fa 0x6e415f88d50cda) (w 0x29fc2ef8ba082ab 0x1cb45da83cf0b32 0x80410582091036 0x206446b881702aa))) (q (q (w 0x204c3f4892f02ea 0x1eec3e98791102a 0xbca0bac6631362 0x13ec27f851f06ea) (w 0x183435f868709ae 0x4c304860f0c22 0x8c449086c304d2 0x6dc0d98233045a)) (q (w 0x235462e89110cda 0x26840bc8bb9057e 0x14f43c888130fd2 0x17e440e42f38dfe) (w 0x1f4c156823306eb 0x147e15f866d0cbe 0x56426a85c70b51 0x2c4308860f0d82)))) (q (q (q (w 0x314c609817702e2 0x17e440e89d30466 0x1ba428f81b70366 0xafc33689210cbe) (w 0x1f4c3c888130fd2 0x1bfc17989a10a7a 0x268446a42f38fa6 0xdb4055859c8a3f)) (q (w 0x13342658a2506d6 0x82440d872d079e 0x2ae40a82010416 0x147c0bc89a102a9) (w 0xbcc40c81b90156 0x204c3f489b102ea 0x198c3dd87d30f22 0x5dc0b880d082ab))) (q (q (w 0x203a0bac1b3036e 0x122430142f38912 0x171e0dc86248a3f 0x43452b89c311dd) (w 0x177e094812d009a 0x194c331ca250999 0x2654343c49d093e 0x133424f8a248fa7)) (q (w 0x2a1c4ef48d58996 0x13542e185a891af 0x7b22e1c6bf02b2 0xf3c265492f8366) (w 0x26c658e8a569343 0x23824b9c41112e5 0x1efc6ac49df8362 0x263258ec81f1022)))))) (q (q (q (q (q (w 0x150c15844db89b6 0x19bc32f88ff126e 0xa843c94c5d8cda 0x15dc5e64d59853e) (w 0x32822bbc5990b36 0x16ea1e3c577078e 0x9da138c271163e 0x24e42e882710476)) (q (w 0x9c60fd81bf0f26 0x92436b81b90559 0xd4c20086b702ae 0x197c49b86050c06) (w 0x2e2c336866f062e 0x55e24482c311ee 0xac415680b70bfd 0x17fe5798bc68803))) (q (q (w 0x9d46608c95183d 0x17fa36bc1891862 0x1efc447870305e6 0x20444cb8b1d1022) (w 0x17fe6608bf685e7 0x10020d6c1ad15c9 0x5433682990cbe 0x166a408c1b90586)) (q (w 0x4b21e6c52b079a 0x275c2a6452b80ce 0x35d249cc4d3155a 0x19b44ed4997935e) (w 0x95413a49af911e 0x35ac6c0425184a2 0x26be4d7881e84ab 0xb04100827d0dad)))) (q (q (q (w 0x277c4ae4ae58586 0xbca4efc1551256 0x24dc33484831362 0x17e440e881f0cde) (w 0x1d3a579c81f13b6 0x180444685e5053a 0x19bc33889371106 0x145c3c888130fd2)) (q (w 0x3424579881b13b6 0x205c4d7881f0bf2 0xef43e387c4853b 0x178a3e2c81514ae) (w 0x146c4f484f90626 0x2ec1178b950ad2 0x3f4334860107f6 0x1ba449b88831896))) (q (q (w 0x19bc33886c312fa 0x34244ed84d30cda 0x204c3f487c5103a 0x26bc40f82f30f22) (w 0x2ee14e8819102e 0x7ec4ba820113c1 0x26d416081b10ce6 0x2443a7892b0536)) (q (w 0x2ec40d856314ae 0x207c40b829d1032 0x317a05dc7bb135e 0x1d3c495895d0536) (w 0x2ec0aa8a570122 0x2ee40f87bb135e 0x31a41048a4d0e59 0x24ac03381290c82))))) (q (q (q (q (w 0x35b2189c10102aa 0x15a440882010412 0x1e4440987e90ac2 0x1b0e179815504ba) (w 0x1b443818d6102fd 0x199432f82070406 0xc4c0dc82b111c2 0x1b8c64c46658d86)) (q (w 0x206c10585630586 0x207c17988170f8a 0x17e440c89af0176 0x1e4440986648d87) (w 0x2382332c1b90b3e 0x206c10583138626 0x6e436184f50cca 0x2ec40f85f91032))) (q (q (w 0x23f424189b08ccb 0x1b0e40e82f30dfe 0x132c2af837f114d 0xac426881b114ba) (w 0x295c23984750b4e 0x23f42418815101e 0x19b4374865f103e 0x19bc49b86010ac2)) (q (w 0x1b0c40d820b0586 0x26bc05d82f3053a 0x207c3328d09103a 0x11ce53f8d9e853b) (w 0x1fea23ac99705e5 0x26bc33284751216 0x2d7c1614475903e 0x11d440d820b0ac6)))) (q (q (q (w 0x1994684829d1032 0x245205dc81f0176 0xef44c785990aa6 0x1db44c88254853b) (w 0x1ab41608b4904fa 0x22f433687030c36 0x203c14e8d830c0e 0x17e44b28201103a)) (q (w 0x24b212ac2f302aa 0x27ac6ac8309000a 0x256c4e08baf0bee 0x9540c4852917f2) (w 0x55405d82f3102a 0x8546c742558bf2 0x95440d89650402 0x340c48c812c84ab))) (q (q (w 0x55412a8a570122 0x6244f789de853b 0x95452b8091053a 0x2ac4b2425582aa) (w 0x9543dd80bb05e6 0x16c0358910853b 0x187c069829702e6 0x1a2c34686230c66)) (q (w 0x169423f8a9f0676 0x101c1ad803b03aa 0x180c302822f046a 0x1c6c08a811711c2) (w 0x1f4c3b68a610922 0x197c47f862b126e 0x2ac161866d0cde 0x20744078a571216)))))))))) (q (q (q (q (w 0x1e4440a88130bf2 0x1eec29e80bb05e6 0x27f201dc29d04aa 0x554080892b010a) (w 0x1cb410a8a0880b7 0x28941e183c51036 0x1db446a84c90722 0x31744ba84830922)) (q (w 0x9c2035c8150ce6 0x354c6788181010a 0x80413e84dd162a 0x1ac16182c115ca) (w 0x2ec17985fb00b6 0x203c01d881902aa 0x6e4055831280d7 0x2ec179806b0f76))) (q (q (w 0x8da035c03b1032 0x33408a8603080e 0x197c3158937055e 0x336248866d0cde) (w 0x7ec682818710e5 0x2b94100827d03fa 0x1db406682c30582 0x2443e9874f0b3e)) (q (w 0x203c52b85fb00b6 0x176c179825d102a 0x55405d806b0076 0x6c403f81fa80b7) (w 0x1f4c53088e0819b 0x6e440a8a570156 0x2064035805b0f76 0xee17980bb0076)))) (q (w 0xd1202dc33513a9 0x604661406b80a2 0x2ee51284c88157 0x11ba069c4cb078a) (w 0x207c389881d0f8e 0x132c4758a7f0906 0xb9c2f3077a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,2312459644814741122330857843318818),(15,7674746351356946292876),(16,1035923583082487945),(24,778327),(25,1035947225669755014),(26,1049465171377447046),(29,14362001440),(32,3724368744495445259213762556098501381221564482),(39,114363102224523),(45,13355929156955451023407),(53,113263389532303),(54,100949106390483070995275783),(62,792729752825897095),(71,8634008567837344481415),(85,8929052894624254124201),(89,11677712430),(90,6937420966373282454330931436748870),(93,1121521666642116812),(95,8117522258919379148940),(102,96768768483371),(103,10537255051),(104,2028404385074964498368057458114566),(105,1121521666642116753),(106,66498779238543056822231180),(122,117659959222411),(126,13651113095330943262770),(127,1121528814205788361),(129,100949106390486919353589774),(143,118211594018951),(144,36574175444404037701009440),(156,79171347030045),(166,91819019944070),(167,94018043199622),(168,98416089710726),(169,124804368777350),(170,14362787926),(171,19940732408797349908479197350472310816),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(182,194621209362531),(185,9150670545731770368086),(186,247607957162471253891663323170),(190,2332724719933924086383570313297926),(191,1630362445917470767),(199,8523413684433464967302),(200,599232499037977971053705937064),(201,1035927981128999046),(208,128655277023401),(210,128104850071694),(214,1040455771153162409),(222,10994736874783114616842),(226,95669055742090),(227,128654538801323),(228,128654404575370),(233,25942769225122153660684405521057138665577108447258),(287,101717040849042),(288,133052988022930),(293,819741454247182390),(296,103916131229862),(300,990908476791406732),(304,1121529912375042229),(313,828762947891413043),(321,123617129618052973334986786),(326,114861530212025706394099760),(338,16644513974),(339,1441182670238515217),(347,1548444),(348,436900844592824345),(361,247614002861602096447494873094),(375,53332421574681),(377,15034138710),(378,6937391252185562137352696987500616),(381,132505044328583),(382,1121523315238314134),(383,8412683688093364576391),(386,13577312602188029493265),(400,8597218685024632193230),(401,13356040329),(407,128104380047494),(412,12175256455500821782538),(414,1117015867454554311),(416,423364206314962958),(426,1117010367546597430),(442,129206978494550),(465,18777373921608059924081185396179214370),(476,12618090910408166268950),(477,1026937277300465809),(483,75264524628591469214933137),(486,1085494517279621265),(490,1080987070167130256),(493,1085496168560664777),(497,4243215057748501389391),(498,12470404365078758055954),(499,12470512451469814947858),(500,15975709130772443422762),(502,8412683687543608770707),(512,777460802746683379178566664232),(513,1116992766971658265),(519,7859263338288086687922),(521,136355885293753),(554,9150675030637351862389),(558,8265100726655300206736),(560,1121521666105204940),(569,8892357587952935239856),(593,15034196124),(594,106389641527148872540094481),(597,100949106403997718168330257),(599,12618090910408166268998),(618,194620672491619),(619,194621209395299),(620,16242262243),(621,73450914551752541345202310),(622,15705358563),(623,16242229475),(624,136355079839911),(646,3800452647788931833870),(653,2454431560583041301546289728946210),(654,1085495067505270953),(655,208914994700379),(658,2271889873848535090615370251567138),(659,2434149150677748454006948261855266),(661,1228815),(663,8634116676221453066444),(667,1080992019110232232),(668,614091106010991057464523587752),(669,9150666051479267508390),(671,13624262795),(672,2454451368833296568934078905237521),(673,940939005888312295069405503514),(683,8412728726838685819080),(685,8486511180284925698087),(691,13892796561),(693,1657386792259428429),(695,93698170950993854387904562),(696,13429734148749316948012),(699,75264524628591471362441389),(700,1013422079767593006),(701,131957301805228),(712,8892398111550401233038),(728,13893157003),(737,549957784193497929607120731413282958934050),(738,72846451646456524242059469),(739,58830180728879),(742,13724918087124272185396),(745,8966135550450710519986),(746,1228827),(747,134706416476340),(748,1094498417932353582),(751,963856641987174486),(752,111225640025567413313937456),(762,1121523865060548665),(766,544757697290793402271590924428),(767,1053939081573400742),(771,3539038),(772,14351864145614343323654),(773,8486466158039661658246),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,75264635363109006095352008),(779,129204361674891),(780,3468402267055859253274),(781,3547451),(782,3984920108869878431818),(784,3514641),(786,6308642858),(787,124806650757288),(788,3186971),(790,3514653),(791,3547421),(792,10067517575),(794,3187043),(795,3187015),(796,11745312907),(797,1094503917571219657),(798,2150183021712667094620374800023562),(799,3350827),(800,216198623455870990),(802,1914089222441615402),(803,11745280135),(804,232756908816962640674497576974),(805,3547439),(806,282280554095039643588122443794),(807,1013423729169260689),(808,136901546647641),(809,1026944424327389391),(811,14831837208),(812,8412526042313250930856),(813,616566986089552809716092371116),(814,3547447),(815,3383611),(816,6308642842),(817,1121521666642018508),(820,208915330392156),(821,80273610948675),(827,3547457),(828,3318099),(829,614091105900292577526392905928),(830,14942313105852063088706),(831,1035908187906162790),(832,15052993570294320398402),(833,1089951383434608754),(834,15089945614031377539106),(835,9187505493132288057501),(836,3984933620767533563933),(839,3383631),(840,3481935),(841,3514703),(843,3187027),(845,1080944184179867760),(847,2810177),(849,3449175),(850,3514711),(852,1630365194696540234),(853,3416411),(854,3514715),(856,702641815480746012),(859,297140974714950986839901093940),(860,1116972981198831736),(862,1053922586415644778),(866,3449191),(867,792729752087707787),(868,1121523315305275561),(869,1121530463808970936),(870,2974017),(871,3984978645766543630350),(872,3481963),(874,2271899778577775211286597128749090),(875,1040432681274704047),(877,64685206127272410331078795),(880,1035943925054292115),(881,3023169),(882,96218677321870),(884,3383667),(885,3416435),(886,3449203),(887,1026942225639629000),(889,100949254004974105169363023),(891,25503178868),(892,36574175489444981777236024),(893,2629726),(896,508965588073840688),(898,62129588387932),(899,15101239507),(903,436900847076180048),(904,833263249520951440),(905,66528171769948),(906,3440734),(907,3473502),(908,1044962122311327951),(909,172629432877085),(913,1026919683100868776),(914,114363101986955),(930,80273610948632),(945,1026942225236975816),(946,12765583799854018740253),(960,9187564044322335940742),(961,8486479672687237652682),(963,819735405792378934),(965,614091105900292577526392914120),(967,927821796849270862),(969,963869287847886934),(971,80273610948698),(973,1008886590141939808),(975,125903880405126),(977,1085489020191482032),(979,15101198429),(981,1085492868750647503),(983,2842718),(985,481935743771099215),(991,1835103),(992,1085496168627699915),(993,134705812611288),(996,12618009843415447429145),(1075,95667176218673),(1076,100949475365906288218857546),(1077,196819561537603),(1078,131949516423225),(1079,196819561537571),(1080,125359158403281),(1082,544992735825428536),(1083,16926990832651539952484374),(1084,9150621011627119288416),(1085,1117019166458298457),(1086,8486047271590759768153),(1087,133055739748507),(1088,1117024664016519257),(1089,3449209),(1090,3088705),(1091,8892118868581959295122),(1092,73450914556265487358607560),(1093,3383599),(1095,3383390),(1096,1693419988130127897),(1097,1282437145588709876344517400990511179273355296),(1098,544999332895195192),(1099,436900847076114464),(1100,436900846807679008),(1101,3481959),(1102,4243233078744483151910),(1103,517944747164434454),(1104,4464634545523806421080),(1105,123159664599129),(1106,100615380738099),(1107,74962256293719262832951494),(1108,972895730972352647),(1109,71032804635589902595661994),(1110,8412692695292820635790),(1111,3022942),(1112,130307833077932),(1113,11142297321521979711530),(1114,126451958202425),(1115,4169446089802174029838),(1116,968374537145409671),(1117,1080949679992873053),(1118,3506270),(1119,75264524642109967228846280),(1120,100617260548135),(1121,113811266068646),(1122,123157516910649),(1123,1360145914559586318),(1124,1020099166546597750554042433568),(1125,118209782169742),(1126,1396182408629731366),(1127,72846340947973834312122568),(1128,136355885252793),(1129,252227970566275086),(1130,1121521666642018461),(1131,1085497268072161446),(1132,132506722082992),(1133,13423141001),(1134,118211527385238),(1135,36574175489444981777039408),(1136,26391097901082),(1137,1121528814205984944),(1138,8523422700980246069390),(1139,1044962122311065775),(1140,36574249231380332807913504),(1141,132506252411087),(1142,13892968602),(1143,963850593868234838),(1144,6715272446999947296814),(1145,3514721),(1146,2892097),(1147,436899197003104288),(1148,132506252411081),(1149,3449143),(1151,3383643),(1152,3416379),(1153,522469239929061405),(1154,2028448957264014187371642338213922),(1155,1040449725382910154),(1156,78621121822766),(1158,657604169670803534),(1159,3481903),(1161,8264798949191549976654),(1163,1008884938055467054),(1164,963870935705796703),(1165,1085496168627437740),(1166,99517547561103),(1167,7822338331537795268742),(1168,3383607),(1169,544999332492279840),(1170,2029367054479845957654),(1171,1441214006923829265),(1172,3383639),(1173,1163291),(1174,1085463729074913426),(1175,1360113478899441702),(1176,1040432131183337622),(1177,9150593984536427307062),(1178,2892119),(1179,3416445),(1180,4243233078744483184682),(1181,931005871208383140415272714336),(1182,13892796555),(1183,113811266068650),(1184,14315123807345938333762),(1185,2892079),(1186,3579091739248066691104),(1187,824241204979908742),(1188,96217603424395),(1189,113811198787734),(1190,247725469846421526),(1191,216198623187435534),(1192,2892111),(1193,1896072624640409638),(1194,1085494517078286505),(1195,136905573990457),(1196,68917073707744516361486534),(1197,1044962120432017583),(1198,1040432130981970062),(1199,221199),(1200,1035891143059628115),(1201,1089997560506671187),(1202,6308626464),(1203,13208413754460270542886),(1204,114363102445713),(1205,8634085096041432768608),(1206,972895731307430035),(1207,74962293209726508034556072),(1208,16711983288),(1209,8892357585753643548848),(1210,3481969),(1211,133055471313042),(1212,15033663581),(1213,131957301846188),(1214,3383659),(1215,127007553347719),(1216,508965587939352602),(1217,31131906138136776894717966),(1218,579425459516324614717687545990),(1219,1053956125546889354),(1220,63777848885280),(1221,4464621029226762141752),(1222,8523413693231168536710),(1223,8671005660219488985293),(1224,12282208403),(1225,21542354970),(1226,1121521666306465887),(1228,8265082711149895884847),(1229,2028448957264014187361744988487686),(1230,435578046347523766435706457906929589174278),(1231,1360145914492403726),(1232,132506252443793),(1233,508965587939622960),(1234,936862532081139847),(1235,1666398390298755122),(1236,1053938531213361290),(1237,13893034119),(1238,2580783),(1241,16643465271),(1242,30789144412186),(1243,1116988373153439787),(1244,1040450275608486035),(1245,1414224298956480538),(1246,9187573055923462873301),(1247,13208332681418425950255),(1248,9187568547375831818456),(1249,13892763783),(1250,21073584154),(1251,13872496541113814548536),(1252,927808048926761015),(1253,1666395090623021111),(1254,1400971),(1255,1630427866859126826),(1256,806174572016771094),(1257,172631043530778),(1259,3416427),(1260,1085496166949920910),(1262,1094503917571063974),(1265,75264524655621865488376012),(1266,12349530259),(1267,282280555275775397087943393298),(1269,1085491220020134095),(1270,616566985499189437668005634253),(1272,8006823787225169404044),(1273,131953073455153),(1274,131951059410991),(1275,1396207697464320022),(1276,208914793455708),(1277,121510397894802),(1279,12282183827),(1280,68917073721256414755258518),(1281,8486470663288824971407),(1282,8486470663288824971398),(1283,1013428127551529110),(1284,1657386792460615728),(1285,14429905050),(1286,8486326530506415587462),(1287,1040449725315760270),(1288,123709823836373),(1289,118211594215559),(1290,1040449725315375251),(1291,8412710711340798976150),(1292,114363102478511),(1293,1085485721589465289),(1294,74962293209726508034818248),(1295,1026944424662982860),(1296,1026938926433427591),(1297,12765570287955624935439),(1298,1121521666642092236),(1299,16644513965),(1300,8412728725738905714838),(1301,113813011087495),(1302,68916926151810173283926151),(1303,8523364151436311453843),(1304,14161199251),(1305,11208343687),(1306,12282282131),(1307,13872496542762007986201),(1308,136903694032953),(1309,788225053686874250),(1310,1035928531287302278),(1311,15369617503),(1312,136353267253343),(1313,74962256293719262833090758),(1314,1013428677844312214),(1315,927821796849270879),(1316,1085492869623087313),(1317,1121529363693240532),(1318,10335953035),(1319,113261912252470),(1320,13825204248),(1321,15101264077),(1322,136354543091917),(1323,14362984543),(1324,10403078286),(1325,118207634554904),(1326,15101296841),(1327,1855549574715605080),(1328,117658213859355),(1329,1080977166776803345),(1330,4361238061868040971532107659731082),(1331,100615448510488),(1332,1035859254067978279),(1333,1053956675907190982),(1334,1116978476005138460),(1335,423388948615282714),(1336,963886330949066886),(1337,13892763787),(1338,133056142303399),(1339,101167352160403),(1340,123709823754385),(1341,544998783139381304),(1342,436900847076180000),(1343,15101239504),(1344,136345952141401),(1345,53332421525578),(1346,2028466290842674116885172300431366),(1347,127007620407462),(1348,1121520016703504534),(1349,1121528813870252208),(1350,29319698144468883111936022),(1351,2028466291749516060052333485178886),(1352,132502963167313),(1353,132505110650929),(1354,931027632500442595834974175257),(1355,8892384613399460028624),(1356,1040449725517127830),(1357,1558298803491651610),(1358,114363102093451),(1360,13577312604388730871887),(1361,127006881923177),(1362,1085494518957400233),(1363,106389936675054051289276448),(1364,995348850271780896),(1365,1058460275534569670),(1366,3407966),(1367,436900846807285789),(1368,436900847009071136),(1369,114363102478351),(1370,63778922938460),(1371,114363102478481),(1372,1085496168627699916),(1373,133055337078985),(1374,113809789468811),(1375,59379802374192),(1376,59379802374176),(1377,113813011087499),(1378,2434178864865468816020628893401122),(1379,10537320595),(1380,51680402292762),(1381,423369154989801494),(1382,118761685926023),(1383,436900847076179993),(1384,21476286520),(1385,12987016787981905813536),(1386,8486475169637500305608),(1387,1121523865061089449),(1388,616567892894588977933727752392),(1389,8486331036855090659496),(1390,130307229155533),(1391,13208413754460270772294),(1392,950360688727310483),(1393,797232803033186448),(1395,14429692051),(1396,13208386729564038815782),(1397,8560329705974331457736),(1398,6308577306),(1399,1121530463808970968),(1400,15200554017583746646048),(1402,64681700795478512884973616),(1403,75264118786712700272099528),(1404,1058460275534053515),(1405,508965588745044048),(1406,544998782736465952),(1407,828762948696940713),(1408,1040450275608510671),(1409,1121528814205984976),(1410,1228939),(1411,544999332492083225),(1412,827009236169686802115452338255),(1413,544987235649716256),(1414,53332421574688),(1415,423388948615217181),(1416,1094493471136735379),(1417,486440442910031901),(1418,133603012305043),(1419,9187573055923462799573),(1420,16617114724944771795730637837180223498),(1421,59379802308640),(1423,14564352151),(1424,123708816728209),(1425,175925618778137),(1426,75264524655623515829674192),(1427,990895282651758619),(1428,2312442300053332916468614301057042),(1429,36574175471422334782791712),(1430,72846488431799447536992288),(1431,8966090515553747280019),(1432,127006881423399),(1433,16617195862012035674647215093927985158),(1434,9187564043225576104141),(1435,85772309971079),(1436,17780452892580513814275791073520713762),(1437,1094492920239800467),(1438,75264524642039040674856992),(1439,7785398364),(1440,132505111232621),(1441,1711500363511332913),(1442,175929981542441),(1443,9187505493132019638479),(1444,114860719424482289828716573),(1445,9187582063672540201140),(1446,16617195862012337906097615151594356742),(1447,1711431086494081075),(1448,2028466291749552967052931537059858),(1449,12282085511),(1450,1121528813669064924),(1451,1396193953568972838),(1452,279807395206457740615961870370),(1453,1261591),(1454,221207),(1455,21542895724),(1456,118761685434451),(1457,1630362445917470765),(1458,1085496714625130601),(1459,1711504762094714937),(1460,4169432579003828797472),(1461,1094493471136465043),(1462,13892763793),(1463,436899197539975197),(1464,833266548525547670),(1465,15827743316089871466576),(1466,508960090381549647),(1467,123709353738286),(1468,10066550799),(1469,299616854756740847033538379810),(1470,116009685147786),(1471,175928370462745),(1472,1711431637659377756),(1473,856719797112265680849350508615),(1474,1089989871509602502),(1475,1085495067505197165),(1476,132505110683753),(1477,436899197539975200),(1478,103375480398456633684475911),(1479,12322848430735546228806),(1480,1116992769656299574),(1481,916177787583101432530488442964),(1482,1630361895557636173),(1483,14056855885013754511392),(1484,127008761258150),(1485,1040450275608019079),(1486,226503153811488),(1487,101167351947411),(1488,1085492869623152852),(1489,1053941280395296874),(1490,819708462119526429),(1491,7708107967586952862389626926022690),(1492,1657386792259280973),(1493,1085492869623152855),(1494,100059182276637),(1495,1121529364297220297),(1496,1089998117913944265),(1497,66526761975833),(1498,8892384612849704247497),(1499,1666466566462398514),(1500,6308692016),(1501,118761685827719),(1502,8412683685340961161351),(1503,75264524642109965081100456),(1504,1089971726278901906),(1505,133056410607751),(1506,16711983320),(1508,299615645683329272013247643682),(1509,1445717609974202416),(1511,8560329705974532849870),(1512,11745312913),(1513,75264561580636860640370904),(1514,29922832695026112912244742),(1515,175929981050912),(1516,1711543786435682336),(1517,9187568545176003158217),(1518,522480785271013458),(1519,14315123789751940145186),(1520,1026944424931295389),(1521,175925417476121),(1522,14905419600110645796898),(1523,819754099772031030),(1524,132502896590993),(1525,8892380097151891718286),(1526,1085463729074946190),(1527,932356186829086859),(1528,119311374639250),(1529,8486322025257252274310),(1530,282280555164959807612756787240),(1532,75264524660127665212891353),(1533,1085463728604979342),(1534,1085496716772638891),(1535,114363102445743),(1536,1117027412326662344),(1537,123709823770769),(1538,936858133631975564),(1539,1049465169229701254),(1540,118761685434503),(1541,614091105752709613889171071176),(1542,66498447057536491931697290),(1543,1414189112973713437),(1544,972895730300936330),(1545,1396179110161997846),(1546,70428415436174596618125454),(1547,133049028091994),(1548,2066283060625804623894),(1549,8929192521607073153170),(1550,8265109701964690702432),(1551,98416425255046),(1552,788223404419432497),(1553,70730646769481062965952646),(1554,1053938531213467790),(1555,118207634554970),(1556,208914994782253),(1557,20334329882),(1558,113254932619319),(1559,508965587133923345),(1560,1040432681274695830),(1561,788210208669253766),(1562,2029358041783033077782),(1563,299616854350871959857212489762),(1564,100949253964441708053258310),(1565,6510297121),(1566,14429569159),(1567,2029367053929620357137),(1568,8412526040113959207050),(1569,1040455773166624934),(1570,127007620407335),(1571,69823804979453883109982342),(1572,73148498413213370851410054),(1574,1062978720112394410),(1575,1878064824006098994),(1576,423364756406353958),(1577,1396179110161997862),(1578,125908511481958),(1579,1121528814071316649),(1580,1044962121573064870),(1581,128107534688406),(1584,73148498413213370851410063),(1585,8523413693231168536719),(1586,995413729444282515),(1587,175925014822929),(1588,100615448510550),(1589,101167352037514),(1590,6774904225824438227951665614864398),(1591,1121528813870399654),(1592,172627016982570),(1593,73450730012249808406995078),(1594,8412728729038245978269),(1595,96217066496016),(1596,968374534997622918),(1597,436899197003104285),(1598,968374534997680271),(1599,10469777501),(1600,1089984367642452046),(1601,123709555376284),(1602,8486321992267675230262),(1603,2028466291749516073564784185065478),(1604,127008962691278),(1605,14832705692),(1606,15101141148),(1607,15101296729),(1608,15100256345),(1609,1026944424327389329),(1610,96768768532615),(1611,576949579437753854169768378502),(1613,96768768688143),(1614,8892357587952868196564),(1615,104576031423286146071388186),(1617,134705275666588),(1618,599232500218713724553526886600),(1619,1117024664621359272),(1620,131957033476281),(1621,118761685573767),(1622,1117024664621293736),(1623,9150242661980829327447),(1624,828762946549137542),(1625,136354474958935),(1626,1080981022584717456),(1627,136354475982937),(1628,963883576465236046),(1629,1103483076057931942),(1630,972895727415115923),(1631,1089994262777110615),(1632,96768768655499),(1633,1089972277175812262),(1634,7932888164652555518086),(1635,8929048386624566739079),(1636,69521130766643865874161798),(1637,10470252679),(1638,128106460790951),(1639,8855364996965891448886),(1640,1026944424528707788),(1641,7600761199081552486428),(1642,13208337187767973437478),(1643,114912791191690),(1644,9039994568394855858318),(1645,16175112368),(1646,15705333939),(1647,69521204589668203077222534),(1648,614091105974070521880817033383),(1649,101167351849095),(1650,133602945056915),(1651,112163810533514),(1652,8412544060559849750675),(1653,11745337483),(1654,936862535235526801),(1655,73148498557333508340269202),(1656,828762948495360138),(1657,824254949210833034),(1658,8265069165717538734161),(1659,11745280145),(1660,828762948898177171),(1661,9187523484988258820246),(1662,9150675058121249792105),(1663,564555066033151200969620537478),(1664,1116991675178483832),(1665,8671005660219421343883),(1666,932346290217803914),(1667,100615649910926),(1669,13355924648408021327914),(1670,1058442681200779430),(1671,13651113095330339184727),(1672,8412728729038313152669),(1673,74962256293718160435437736),(1674,68915413320611904489603206),(1675,1090003059340124272),(1676,136349911810141),(1677,133051376877661),(1678,1116992770998689846),(1679,108203325485551235583762502),(1680,13872496542763753201720),(1681,2292159898610742275262896285294626),(1682,103367622207080622914215958),(1683,136903225057464),(1684,968375087236792467),(1685,1040432681274720431),(1686,1121529363692978356),(1687,511804786775567017320404041085301027045410),(1688,1040449723772100783),(1689,1121521114201645228),(1690,423381800648753166),(1691,8486430115490425069607),(1692,14497218655),(1693,1917043),(1694,96768767647783),(1695,1053942371987087403),(1696,1008905284121591904),(1697,66498447197157976588845200),(1698,564555065922452710034360025104),(1699,1035926881885814886),(1700,9150620988537844391975),(1701,1085495067438088337),(1702,175929444130848),(1703,1396146123604934675),(1704,91282533493058971835424782),(1705,828762948562706598),(1706,14942313113000029519938),(1707,175929981411353),(1709,2434178864865948503441732438204450),(1710,15052993577442286829634),(1711,828762948831068275),(1713,1058442681200525451),(1714,508965588342390826),(1715,932341891634380939),(1716,10537279627),(1719,123709555335313),(1720,8412728726288996737169),(1721,1026944424595398801),(1723,113811198754843),(1724,1657386792259280913),(1725,963867089025286177),(1726,117657408552993),(1727,963866537121988641),(1730,75264598474125008059506897),(1731,1026944424595849361),(1732,1085485169685217313),(1733,21476286496),(1734,1049465169229701263),(1736,8117544790661948219532),(1737,63228227280922),(1738,963870386285666455),(1739,3579091738697773875229),(1740,62128715587616),(1741,1085481321462112361),(1742,175929444204591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399985,get4 s2399985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c0b989ed1449 0xbcc40a88eb077a 0x7564d08d7c82e7 0x19c3a7829b11a5) (w 0x6e419a86191256 0x1c4c40e85f91032 0x1bbc2af4237901e 0x17c42f981b10a66)) (q (w 0x9f42b085bd07d2 0x2ee430386050c06 0x205426f888f0e06 0x2f4a12ac1550906) (w 0x17e412a852917f2 0x1eec17981d5102a 0x235212ac03b1b12 0x2984138c49d1492))) (q (q (w 0x20640dc83350c32 0x1eec11b881f04aa 0x20540ea84831b12 0x5cc3fd803b05e6) (w 0x30ac4634173901e 0xf3c23942378372 0x36243dd82090e5a 0x5cc100881503aa)) (q (w 0x1db20b9c2f30076 0x31a43a7810f0266 0x7566bf812d0256 0x2bd453d83751031) (w 0x10f440f874f0536 0x5cc40d82f30992 0x34c6be4255901e 0xbcc01d8255102a)))) (q (q (q (w 0x5540ea87bb0416 0x34e0b9881b0076 0x24dc2fc86691039 0xafc57a866f1032) (w 0x5cc40d874f0536 0x23520eac80f0906 0x1cb43b6849d1926 0x20543a7813d0266)) (q (w 0x82c6bd87ba84ab 0x95440f81d50402 0x206c01d82f301a6 0xefc52b40d382e6) (w 0x132c3a7813d0e5a 0x46460288ac82e7 0x35bc040849d0ace 0x4cc396876d077e))) (q (q (w 0x5cc52b874f027a 0xec179881501a6 0x34e32d85968077 0x7ba08cc5bf0ef9) (w 0x1224417417380de 0x956171851083ab 0x2f9433e83530c09 0xb2c215429d84fe)) (q (w 0xb8c1c442f3858e 0xcee17589be8627 0x78e0f181db11c5 0x298c395839d0e75) (w 0xd6e298851086a7 0x130c244839f0ff9 0x122459f4375897e 0x14d4111859a8713))))) (q (q (q (q (w 0x85c0fd42238782 0x26cc2018748880f 0x9560b782548807 0x1902239c00b1881) (w 0x1c9a23ac20900de 0xb04104873f0512 0x1224397447f8586 0xf461b283d08aa7)) (q (w 0xb2c3f587b30fe5 0x11e405c86088b4b 0x1cc038837308fa 0x1ff4082876a86e7) (w 0x187e0c28cc28b4f 0x188e27584e70bc5 0xb140b7827d04f1 0x14a42fb42c583e2))) (q (q (w 0x1aac1a5847c8c57 0xd2e2438aad112e 0x18ce003800d1a89 0x1ada32dc9b710bd) (w 0x12ac42c46658632 0x11f40be847a8ce7 0xa2422385e882fb 0x1ade17584fe8d17)) (q (w 0x1b0e40385631011 0x1bfe5f382891a01 0x2c003800d0d61 0x11141cc88988f23) (w 0x1c006869a8f67 0x4ec4b247bb8016 0x1e543f589048f8b 0x68c01047c79046)))) (q (q (q (w 0x68e24488288043 0x217a3e9c1d708e5 0x303c41747fb8372 0x216a408c85f0efe) (w 0x1c0c4fc48158372 0x22360a0875c90e7 0x21523ddc8490f75 0x116c40648ad85d6)) (q (w 0xe7444c48d38e9a 0x1cfc22d871c91fb 0x12fc26088d3073e 0x18ce39a8632920b) (w 0x4e43a0813f0e3d 0x242e24c877e8273 0x1d62488c4891209 0x4d43b549158892))) (q (q (w 0x2c3c3bd49978e9a 0x4fc2448750935f 0x32dc1a9870f0aa6 0x4d43bd470f896a) (w 0x94466149b18eba 0x1cfc339881e936f 0x275636186048ce7 0x24442a98a8106e9)) (q (w 0x3cc0a94375920a 0xe7c39e490581d6 0x6e462849119016 0x277e53d886093b7) (w 0x31545218bb1114d 0x187a4f0c4f50602 0x13bc284461f82c6 0x277e4ef886293d3)))))) (q (q (q (q (q (w 0x34524f6c3010871 0x10ea4f7c00b000e 0x90219ec437067a 0x22bc182424184a6) (w 0x64456d4305841a 0x22be28b8afa8323 0x6ae0c281ab0a15 0x334a3c8c7750f21)) (q (w 0x112440d49fd8932 0x27e44154a618eba 0x226254fcc0f14c7 0x24f2387c3530e1e) (w 0x11243b6493d821e 0x27340e2476d8e82 0x12d44bc8b74838b 0x32c40c68c6a939b))) (q (q (w 0x14fe03a853e95cb 0x265a579c0ed0c61 0x265e53e89b1139a 0x31f44e6c0f10259) (w 0x143e2dc850e95eb 0x251a2dcc5b704f5 0x24e0268093142a 0x2840538329006d)) (q (w 0x1ae44c5869a8653 0x24c0964a158cfe 0x2032049c0f10252 0xcba587c73f00de) (w 0xb645da41af835e 0x40e2598102865f 0x1d92259c4b11871 0xb742e247658952)))) (q (q (q (w 0x2c7614f8cfa8b8b 0x25ba256c4ad154d 0xb645ed496f99b6 0x149e2738526954f) (w 0x1b5259fc14b186d 0x5240ba46d589d2 0x3460a480d082eb 0xf1a2bbc1690aed)) (q (w 0x12c469a43c782d2 0x34e66d80d296eb 0x327a1b9c4b106e5 0xc945534bb58962) (w 0x2cfe2758b3e954f 0xf1a4b9ccdb12e5 0x12a41c442218442 0x5f6258817c8713))) (q (q (w 0x40a1e3c6731019 0xb5c22e44a9873e 0x47c0148c1a88bb 0x11ce0ec84728ce7) (w 0x12ae42a84ab1011 0x171c33081050ef1 0x27946718946978f 0x3c4094812d009a)) (q (w 0x2f6e2b18836979b 0x1e6a5f3c9e515c9 0x29fc2374bf79ad2 0x29541e9846f899a) (w 0x28566578a14981f 0x306e0768ce30259 0x30ae24e8d910991 0x20f441d89790e25))))) (q (q (q (q (w 0xee41758826986f 0xe440814c398852 0x312e1d081029883 0x1cfc42c8b0f101a) (w 0x317e17987e898bb 0x7e26689f1003d 0x2c006814d1319 0x113c3ad49f1800e)) (q (w 0x2f1c41448199032 0x4144134bc78b8e 0x113c3ae4c6b8eee 0x21d453d8cfc9933) (w 0x205c2278758993f 0x14e629c896e902f 0x181430084910231 0x340a4b7c601182e))) (q (q (w 0x327c4ef4ca18112 0xeb61d6867c93bf 0x11542f285171a8d 0xebc2a94c9f8f76) (w 0xfa60dc83e88aa7 0x1dc21d3c3a70759 0x8ac2dd43ad94da 0x27164e281fa94db)) (q (w 0x2912055c1630155 0x29161e28c93143e 0x16ea59bc04d166d 0x10ec28384138826) (w 0xfbc51a8b11047a 0x4b40268b37128e 0x2f3459bc0f10252 0x32a4287827a9987)))) (q (q (q (w 0x47c5cd818d060e 0x4a4087812d128e 0x2cdc0788bcd1322 0x10f45b04307979a) (w 0x28be1f78a2e8a1f 0x2b6a5b0c1b91591 0x111c41c4aff95fe 0x33a654c8631036)) (q (w 0x32dc2524cd3923a 0x60466044a58e7e 0x33ee11e8d2899c7 0x2caa03bc0771ac5) (w 0xa6c3a24b2b8536 0x34060a18c7699fb 0x25e2684c1410e89 0x345625a8a7d1ad2))) (q (q (w 0x27fc50accfd1429 0x29f401d85531a2a 0x34d625a8cb71132 0x28526a2cd570eb9) (w 0x25e42a98d15021a 0x29f43368d451a6a 0x32dc01d888f1132 0x21c3874553896a)) (q (w 0x1c3e25a8cb700ea 0x12f421483910625 0x31fc02a80d9132e 0x1c3c067812b025a) (w 0x223c45e86b30d4a 0xec189c4b5196e 0x1c3c51e8a148e1f 0x1fc09c470f8076))))))) (q (q (q (q (q (q (w 0x39c4c88139825a 0xec3878313142a 0x77c4bd43138aa6 0x2240fd8c4d0716) (w 0x251a2a9c1c30686 0xc4c51e80f1160a 0x1d4414d898a8e1f 0x19b46a28489104e)) (q (w 0x280a4cbc88f14fa 0x4a40488d010192 0x1c3c4cb80f1025a 0x2f5c34243138626) (w 0x2e9c34084b712ca 0x25d433687030ad6 0x1d0c3a58717111e 0x115c440887d0eaa))) (q (q (w 0x12d4189845b08a2 0x12245cb851e8627 0x9ec0658bc088a3 0x1c3e6b4869a8ad7) (w 0x312243ec075025d 0x1e457c48818b3e 0x504526871c80f3 0x10dc01d49978286)) (q (w 0x1d12501c43d088e 0x43c3a04a158182 0x2e5e0a0813b160b 0x32c40ad815f0551) (w 0x271630d89c498ff 0xc4c4318d990f99 0xfe41228d229a2b 0x29f41a586610752)))) (q (q (q (w 0x4146cb87650582 0x223c336848b0f8a 0x12921a5c8bd0d5a 0x223c35984b50ace) (w 0x218c68a80891196 0x35a439f43f98626 0x2b4c4858965042a 0x223c35983f9101a)) (q (w 0x232a1fcc31310c6 0x39c4a544a5810a 0xfe435c8d150ecb 0x4c215490b8626) (w 0x2b4c21f8477150a 0x1ecc175810310d2 0x242c406839d11fa 0x2b442787b1105e))) (q (q (w 0x1acc40f83f90d72 0x22f43528693111e 0x1ece189886310b2 0x1ab453e850f08f5) (w 0x10f4584450f917a 0x1d94406839d11fa 0x1ecc07588bd0d26 0x218c68a83f90d72)) (q (w 0x43c3bf43f98626 0x1fe43d8882f0696 0xc4c43183f9109e 0xd2c086877e8ecb) (w 0x20bc42787f90f62 0xfe43b286b910c6 0x35a435c434b8626 0x1dfc39f899107f3))))) (q (q (q (q (w 0xc4c1a5813b0286 0xd2e54a87508627 0xa9a3b2c2eb1015 0x102466f46fb8df6) (w 0xd2a1f9c3f305ae 0x1c5444188990722 0x2a041a5c88f0cda 0x1d9442b47b38626)) (q (w 0x31223b2c3b90852 0x2a3a434c00901e2 0x109c3d682f10622 0xee442b83b90852) (w 0x3640048c4885e3 0x220c243862305e2 0x1c5453e88990d4a 0xec2238039117a))) (q (q (w 0xfce1f98a049217 0x2522485c8691215 0x121c31182f101b2 0x29f444c86a51106) (w 0x111c01c88bd0e2a 0xbc648584a50076 0x2241c585910abd 0x231a2c8c1c30686)) (q (w 0x111c586490b8412 0x283266fc03b1893 0x337c0788a030b6e 0xea178cb0d05e2) (w 0xbc61788c49094a 0x1c7266fc21d19c5 0x31fa485c75b1216 0x2c42178c2f113fe)))) (q (q (q (w 0x33ec11e86e10826 0x16fc2284ce398fe 0xb741b08a1c88a3 0x3456535838705aa) (w 0xd2a228c4510d05 0xd2e189803b088e 0x348e10e818103f1 0x13f2178c2f10f65)) (q (w 0x1fac28d87c70622 0x355c3a847958f2a 0x1e523d9c88f0cda 0x80c103840103ce) (w 0x25945eb84930582 0x1b14447866d1046 0xd44303861b0e2a 0x167c12e8a7d1132))) (q (q (w 0x1e560598a81104e 0xfca3e3c0cb15c1 0x11443cb4ae181e2 0xd2e558834a88a3) (w 0x16445704ab190d2 0x241a58ab10b23 0xd2e26f85fb0626 0xd2c22388690075)) (q (w 0xd2c223803b0b22 0xc4c2fd84df0012 0x29f408689788697 0xbc41a58451096a) (w 0x280c0648c7e88a3 0xd2c228845b142a 0xcd4402434b85e2 0x154026860a88a3)))))) (q (q (q (q (q (w 0x16465b0877889bf 0xec2238b0d0f65 0x43c11585908f67 0x4040788ce3141a) (w 0x143c24580b309ba 0x1ecc178810101e2 0x2592287c34b0f2a 0x13402981fb0402)) (q (w 0x143e28782f118fe 0x2c44209c4131a51 0x1ecc28780c70192 0xbc626e834b05e2) (w 0xbc21a2c3810689 0x1c72178c34b0bf2 0x34221a5c1430282 0xbc41c0c9ff132e))) (q (q (w 0x1e61e080788a1f 0x143c5cb8a3d18fd 0x43409c459185e2 0x143c5cb8d090182) (w 0xee209cc59105e2 0x21c09780d9196e 0x33bc25a881f078e 0x1c5438b86a30d22)) (q (w 0x1f3435c882f10ca 0x167c0ab42f18272 0x15f439f820905e2 0xe0442787f90626) (w 0x55e09c87cd105e 0x1d8465b848b159d 0x1d46b488cb0efe 0x1ae441784b502ae)))) (q (q (q (w 0x32dc58641578272 0x12d435c8157094a 0x27fc09c882f0702 0xbc6633873e82af) (w 0x199c16088a5055d 0x24644e143818cea 0x23a1e3c00314ae 0x14663408f830e)) (q (w 0x164657e87ca8a1f 0x2b3421c83eb05fd 0x47a17fc7bf143e 0x4b208fc0270b72) (w 0x20122dcc3c701e6 0x19ca333c8270962 0x1e562dc8673800a 0x1ece41584b11011))) (q (q (w 0x16e240fc4b10e5d 0x47e1e380f3023e 0x16e664084b1182d 0xf1c079811f0f29) (w 0xf1e0488c32823f 0x1e5604384df0255 0x21a652b811f1232 0x21c0488a3d0221)) (q (w 0x21a409681290bbe 0x177e018811f14ae 0x10c4434c653070d 0xe3248cc7bf08be) (w 0x10cc434499780a2 0x2da2434c7bf07d6 0x174a501c5170536 0x173c56c45d38476))))) (q (q (q (q (w 0x2ac607885de942b 0xec432983eb1401 0x119422f88d0959b 0xfbc5888cfb0b76) (w 0x251a468c7bf047a 0x17e426e88d114e6 0x23462ef8ab1023e 0x16dc50680850259)) (q (w 0x234450283ef128e 0x177e08f85df1562 0xfb650383ed1401 0x1e52468c29b1311) (w 0x24451e4795823e 0x23bc08f8a07825a 0xc43ca8c69023e 0x23be57e88568f2b))) (q (q (w 0x2ac61c5855d0391 0x3c408f8a07128d 0x1e540788a730f2a 0xfcc06489fe8f2b) (w 0x1e5452b80f1140a 0x1f022efc11f0bbe 0x1e2a33dc67b09de 0xdac3c5cab909de)) (q (w 0x1e5668a82f7143a 0x27fe27784f10b29 0xac2503c4cb0f7d 0x27a45214ab98c36) (w 0x290e0438af893d3 0xea567cc8b08dd 0x54c6214ae18062 0x26e618089b91822)))) (q (q (q (w 0x13640a989051675 0x24145d588a6920b 0x118c50f86ef1556 0xe3402889b908ca) (w 0x1efc62a89070602 0x2b842ef84f5023e 0x2be61058588920b 0x1ee63dc84b10f79)) (q (w 0x7123dec81f0e55 0x17ec00f855f03ae 0x6140c48a7514ca 0xdb421d8947146a) (w 0x21fc02686ef06d6 0x4a40968463143e 0x28fc08f87bf099a 0x177c570890501e2))) (q (q (w 0x1194183401f940e 0x2b843df801f099a 0x13452341c58bbe 0x75e094812d0192) (w 0xc1e3b584b10edd 0x1efc57089ff1755 0x141413d481f838a 0x141621b84390b6e)) (q (w 0x287c5e6849f166d 0x17e454b8b250a0a 0x2b84078881f003e 0x7142ef87bf13fe) (w 0x71633b82c2803f 0x1340c48a35148d 0x324c094812d0126 0x7c08f87bf08be)))))))) (q (q (q (q (q (q (q (w 0x24e51f85df01e2 0x24c21b811f03ad 0xc04514409381e2 0x3c404983b118aa) (w 0x7c2ef84f50f7e 0x24e26487be803f 0x2b8208fc1ad0c3d 0x280c3ee401f803e)) (q (w 0x6b600f87e10e92 0x287a0ebc33f143d 0x75c4838a1d0ae6 0xb822efc9eb08c6) (w 0x207e232846310a2 0x14be483835f0a5d 0x241c50e47958f2a 0x2cb243fc35f06d6))) (q (q (w 0xe8461749058536 0x1f843e887df0e4e 0x1ed403782369453 0x8de3e887df0e4e) (w 0x2bf23dac5b91245 0x2cde430875d0266 0x18c259dc1370e39 0x2c1c3a0463181de)) (q (w 0x17e43da41198232 0x293c528828f087a 0x29440998a41003e 0x2d8600f8a4e8f6b) (w 0x158c5b4c4b11051 0x1f9a5cbc7b30d86 0x27e43d245a58b4a 0x2cb43d94c119792)))) (q (q (q (w 0x17241b585a51822 0x24dc30289230b96 0x220c2f484830cde 0xc1c09982c10ce2) (w 0x10f451f8a1f093e 0x1efc32b8a41051e 0xc1c3da8a0716c2 0x1efc51f8a1f093e)) (q (w 0x2da440345a5940e 0x1ed609987568ce3 0x169652b85a51a71 0x1c7a503c44f0e99) (w 0x2344596c133027a 0x44406385bb0b7a 0x13740948081010e 0x241c48c838b085a))) (q (q (w 0x120c377895917c2 0x1efc266865714fe 0x8545b68734885b 0x1eec53588df0862) (w 0xb7462a884513fe 0x10b40b5816502d2 0x100c3df84cd087a 0x2c8a216c5a5003e)) (q (w 0x1c3433b86570806 0x2f84431877f13f2 0x10b4428885f0f2a 0x120c2d2801f0f7e) (w 0x10b62fd87bf0996 0x1d023cac0e916d5 0x4f43ae48d19676 0x4f44c148df8e76))))) (q (q (q (q (w 0x1d8439f88590f9a 0x16445958b369233 0x21fc596811911de 0x16943df865717c2) (w 0x132c00f84030bf2 0x28644838a1f087a 0x16940eb838b0102 0x24643f241198f7e)) (q (w 0x241c00f84030232 0xe2c04080671432 0x4662d287bf03ae 0x2041c6843116d9) (w 0x164449387348b23 0x21044e386fd0cee 0x1d5c3dd8719051e 0x13bc42887db13fe))) (q (q (w 0x5ac276816502d2 0x7c69c843d0232 0xfb208cc5a5085a 0x2b821f6c7bf01d2) (w 0x56c29d41198232 0x12c4416442d829a 0x118c26644b19016 0xb5407782fe8a77)) (q (w 0x14ec3df42ff85b2 0xc400f81550232 0x1f346a48c188233 0x268a29dc01f0fca) (w 0x8545014591842a 0x1c6609e800e8b4b 0x17bc13e85bd1311 0x8fc2dd47cd8bee)))) (q (q (q (w 0x8fe2e783eb0be6 0x25c2181c3031775 0x21060b581650546 0x2f3a43fcd790e71) (w 0x67c62b48ef8a52 0x67e5df85290a16 0x1efc266846515c1 0x29b44a641198232)) (q (w 0x17ec0ff816f0a0e 0x18e4042810100a6 0x2b5420b801f149e 0x3a452380d9086a) (w 0x28b4170840b142e 0x28fc3df84c514ae 0x169a283c11906ca 0x19c40dc89b508ea))) (q (q (w 0x290400f8a4f051e 0x1efc1e787bd0262 0x2f841838a510232 0x141c3dc8a3f0f7e) (w 0x2934080898088eb 0x19c423a83d30f66 0x285c0748a470906 0x295c51682e10816)) (q (w 0xd9451f87bf098a 0x11d628387b90232 0x6e43338c4510ed 0xf243d98541041a) (w 0x3643df83cb0f7a 0xa3c08c8a5711ba 0x3232285c01f149e 0x142c3dc8085019e)))))) (q (q (q (q (q (w 0xbfc3ca8a4714a2 0x19c452b84751576 0x290408c87bf098a 0x4641c885a485ff) (w 0x186c49b8a9e88eb 0x2e5c2c386e70dbe 0x1ee457785150f66 0x105c2838af70bde)) (q (w 0x2f8417083070816 0x120c51f86710722 0x4641b287bf098a 0x10d2183ca5705fe) (w 0xc9c18e85ef0b5e 0xbfc1838abb0a0f 0x295c08c87bf098a 0x295c5d587be85ff))) (q (q (w 0x2f2c4934307947e 0x142e08c8391042a 0x24c22f8c930f7a 0x295c08c87bf051e) (w 0x294400f8a4f147e 0xbfc18387b31482 0x3bc52343078ce2 0x2bda2a0ca5701d2)) (q (w 0x161e2328b1707d6 0xc1c2d2c4650991 0xbfe17f8a570f7e 0x3154539876310d1) (w 0xedc27a8b011372 0x4643df84c50606 0x142c61f87e0860f 0x8ac0958c2316ee)))) (q (q (q (w 0x36421a85bb0706 0x194c566840b082e 0x131418183bd003e 0xc1c26e81190f7e) (w 0x315423a88488a17 0xef409e850b10a2 0x7c20181190f7e 0x3644e885ba8a17)) (q (w 0x2b342058417165a 0x1c9c39a865317c2 0x1efc1db83bf003e 0x11d442946678232) (w 0x4f4285885f10b6 0x4643df83bd0cce 0x16ea183c30709ba 0xbfa23ac40b082e))) (q (q (w 0xc1e32b85fb060e 0x4641d88a1f0125 0x142e17f83070f7e 0x21241478c8f0df1) (w 0x21443ed8c55108a 0xef41c8801f0a16 0xc1c08c87bf05fe 0x13243ab8a1e8a17)) (q (w 0x1efc08c83b10a16 0x7c0aa830705fe 0x2f8426443078062 0x105c5808ad88a17) (w 0x199e2328bc50816 0xedc5e286530992 0x119417f8119077a 0xc40aa87bf060e))))) (q (q (q (q (w 0x3bc60442ff803e 0x19c618e8434860f 0xafa36fc84905c1 0x30bc39346e38dc6) (w 0x1be62fc82fe8dcf 0x186c6098b5d13a5 0x19a438687638cba 0x293c24186f90962)) (q (w 0x293c520828f003e 0xaba3d9c657003e 0x195409589010202 0x15041e9826700ea) (w 0x2bdc50b8aef01b2 0x1f0c17089570816 0x12c44e08abb0466 0x295c51f8a4f0df2))) (q (q (w 0xd943df84c5003e 0x26ea2a0c7b30232 0x134409488ab0202 0x1ba460985a901b2) (w 0x1bf437a865d0c36 0x24c21e845f0bce 0x1be425885b90466 0x4643df8a41051e)) (q (w 0x295c528854105fe 0x169400f8a4f147e 0x24e2a087bf14ae 0x5c441f87f101a1) (w 0x249461a817902ee 0x6b429d44b1965a 0x72c2018b2d0962 0x31342bc897b13ea)))) (q (q (q (w 0x44402980390aa6 0x3641c1837f0256 0x102c5808a01086a 0xe443298be107da) (w 0xefc1de83b105fe 0x7c0188155076e 0x4643df84c50126 0x30448f41ad8cae)) (q (w 0xe0c095812d019e 0x6b416f8c83170a 0xedc1d884c50606 0x55437c81190f7e) (w 0x6b6049801f0062 0x327c37e8677124d 0x1d5c39a828f13c2 0x13b40b281690fb6))) (q (q (w 0x287c40f86df02d6 0xec40d684c908be 0x24c1db83bf077a 0x55437c81190f7e) (w 0x4ba0d6c01f0062 0x199c4ca41cb811a 0x6b42328bc50ca6 0xef400f803102aa)) (q (w 0x4643df8093076e 0x2c2c32d88e0803f 0x4440748c648063 0x268c3dd40939906) (w 0x1af41e483cb13e6 0x56c619815f02ba 0xe440778125123e 0x4b4014891e8233))))))) (q (q (q (q (q (q (w 0x43408c88dd0872 0xd942418093093a 0x1f5438d87668233 0x19b4490865f04c6) (w 0x5bc12d822b057a 0x221c37281ff0016 0xadc02680530012 0xc411b41ad821e)) (q (w 0x7c1e78101035a 0xcd40dc86188063 0x82439587390e5e 0x7c10081fb0166) (w 0x8de59688d0835b 0x120c1e781ad0062 0x134029810f0202 0x1f7a018c403054a))) (q (q (w 0x205457641ad9616 0x8040fd80b30416 0x264c15f425b803e 0xc412d8bb884c7) (w 0x106406c80f10806 0x320c651812d05be 0x4640878053009a 0x7c26681010bf2)) (q (w 0x46600f888e8063 0x9a43f9884302e9 0x2bb45e388fb0372 0x8fa0bac01f0e2a) (w 0x285c21a850101e2 0x161c50a85ef0012 0xb8465180930816 0xc45e2850717c2)))) (q (q (q (w 0x11d2018c4cd06ca 0x3bc049cc1f02a6 0xc40948c8301d2 0x19fc45786b8847f) (w 0x292454387bb0a0e 0x57c0ae86bd123e 0x3bc3cf815b029a 0x1334094839101d2)) (q (w 0x17e411f849d093e 0x204211fc01f0062 0x222c32f88c7035a 0x6b600f82bd0cda) (w 0x20a212dc66d0581 0x4140ba42a594c6 0x5d6393872f0e3e 0x6b459681370e81))) (q (q (w 0x100c0ba84030412 0x3c403385d90b0e 0x320c31c83d301b2 0x133452981290256) (w 0x8fc52685f91916 0x6e432441758062 0x200c4228201066a 0xe445248cdb104a)) (q (w 0x27d46a841ad803e 0x7c0598717121e 0xc7421a85b30a12 0x2cc0d683d3064e) (w 0x4a431c806701e2 0x1274067849f099a 0xc411f8a4d02ea 0x10e2018c01f0bf2))))) (q (q (q (q (w 0x9ea0bac029004a 0x10dc21c85b709c2 0x28a44d982c0835b 0x85414d8abe847f) (w 0x2024395880d0e9a 0x3c40d642ff8d86 0x1ce41cf88f6835b 0x5d41854303906e)) (q (w 0xdfe07888cb0872 0x158433b8ad10b31 0x7c23c861d0d5e 0x23fc511837c876f) (w 0xafa1f6c01f0d1e 0x223c33687031686 0x6b423ac4030833 0x17e44ff8a970906))) (q (q (w 0x2df44d444b1803e 0x89448e8cd3025a 0x32ac0a6450182ce 0x3c41bf827b021e) (w 0x166428082a306ff 0x16bc25085f306d6 0xc841f7840b0b6e 0x12c459285350a66)) (q (w 0x27fc54b80310946 0x7c23a44b18bf2 0x276a0d6c1ad08eb 0x140600f88071a6e) (w 0x1af43cb8335076d 0x2fa410080b30a02 0xdac0e4827d0b32 0x2bd425082210be6)))) (q (q (q (w 0xf5c1f7840b0b5e 0x35a40d68b250642 0x120c4ff8a970962 0xc1c01884a30bf2) (w 0x3a404941ad803e 0x11742058d69086e 0xc1c0d683650942 0x12ca049c0310946)) (q (w 0xcd434788ff1706 0x7c45e41ad803e 0xb02258c8f3076f 0x27543868677185a) (w 0x33d461745018fa2 0x2bc2283c8390e62 0x7c2838353035a 0x1ce410a83028a0f))) (q (q (w 0x30ba181c50710b6 0x20a4397882b06a6 0x1aca181c3031042 0x1af41ce8ad3035a) (w 0xc1c3cb869b0f36 0x140628083031ad2 0x141e3ff81430e55 0x20dc3988cf50b21)) (q (w 0x27e439d45339072 0x1cba29dc7030286 0x6b429d45418286 0x14ec0a187388a77) (w 0x141c29983530a82 0xe740d688728a0f 0x1e5c34d879b0d7a 0xc1c2838d690f1e)))))) (q (q (q (q (q (w 0xc0c2f782fe835b 0x5341bf8d690a0a 0x128413d82d51956 0x10dc20585b70b5e) (w 0x1e540d6850101e2 0x24c25185f90906 0x24dc2a140318062 0xb04336866f11fe)) (q (w 0x2f8414d85a7136a 0x1194231880d0e9a 0x1ffc40388030ffa 0x2ed2049c01f0906) (w 0x1a3c47f837912be 0x25920d6c01f066a 0xc0e10082ff803e 0xc1e01884c512e6))) (q (q (w 0x1a6400082e907d9 0x41c1fe83e713ce 0x2ed423c86030212 0x19b433788ff126e) (w 0xd944b982010586 0x20c43f687990692 0x106c19a83070942 0x24c208859f0906)) (q (w 0x600f85f90062 0x2c2c50e8cc30fa9 0x20bc5f0836b0402 0x11942318a1f12e6) (w 0x44108825098a 0x2412000c01f0062 0x287c42f875b06d6 0x20dc42284c508ca)))) (q (q (q (w 0xc4000843d0bf2 0x41e10081c48003 0x18e407480ef0d61 0x71608081050252) (w 0x19dc11f80f10701 0x7145da86af0d5a 0x26ba11fc2ff13e6 0x29c03f80b30416)) (q (w 0xdb417f8201047e 0x7c19a8483094e 0x158c14d8ac0847f 0x1b7c40f875705d3) (w 0x120c11f849f17c2 0x118c23284c50822 0x20bc1748750847f 0x1194241823f1056))) (q (q (w 0x217c5d9875a847f 0x17e40188465047e 0x2f34462423f803e 0x1c3433b82c104fa) (w 0x8fc41b883913f2 0x17e401880930906 0x4cc3b540018002 0x200c2318be10e9a)) (q (w 0x4cc3bc40938ffe 0x11d2174c75b047f 0x2f842c78a1d1986 0x118c4ff8a9712e6) (w 0x17e424184c508ca 0x231420c43078062 0x2a5c23885ed179a 0x128441982d506ca))))) (q (q (q (q (w 0x10442fc8483060e 0x1eba183c01f0062 0x82c367437f803e 0x1dec05980670ac6) (w 0x40408281c50256 0xdfc5da41c5803e 0x71619a81c506ff 0xf9e3a881330edd)) (q (w 0x1c1436f41c5838a 0x104424181c5093e 0x8fa0e2c01f08c6 0x714422875b17c2) (w 0x2f4405941c588c6 0x25f45da805b0202 0x158c4fc870311fe 0x208441b88390a66))) (q (q (w 0x17e42418307038a 0x7c01880010126 0x7c08286188003 0x1c12049c33500b7) (w 0x5043a641c5803e 0x10f43fe8b8b047f 0x10f455443078402 0x354405943ed803e)) (q (w 0x4ac07480671a02 0x1d6a20cc01f0252 0x30ec5da84758282 0x1ab432584190202) (w 0x17b45e688bd0c0e 0x120c1f68471164a 0xd9416e8a9705aa 0x7c20884b50942)))) (q (q (q (w 0x17e44b98201060e 0x104425a84a106ca 0x12fa183c0010062 0x275438588f3047e) (w 0x15a4562423f803e 0x6643d4884707fa 0xb044fc851f0c0a 0xcd423c8b8b17b2)) (q (w 0x1acc47f86bb0cee 0x7c25f86b5126e 0xfb42ed847087db 0x29a1f6c43d096a) (w 0x804059873900fe 0x216c5c5820b042a 0x1ad449b82a507da 0xfb600f843d097e))) (q (q (w 0xe7425e81ad0d65 0x1c2a1fec01f111a 0x20ac152839d16e6 0xff423a42a5803e) (w 0x8fc21e83ed054a 0x17e42cf8483060e 0xdb41b282d5087a 0xc420884b50942)) (q (w 0x7c53e40018002 0x8fe47c8be08063 0x1d32049c1b90125 0x4f439842a58536) (w 0xd02183c34b0ea6 0x1e8a1a0c01f02f2 0xd94605434b86ca 0xfb629a8ad686db))))))))) (q (q (q (q (q (q (q (q (w 0x18521fec075123d 0x2ae43864419978a 0x128e00f889688e3 0x2bd2280cbdb1071) (w 0x1bc00745059322 0x147e19a86a88a0f 0x28a299c20119b5 0x87c1e6453b80ea)) (q (w 0x150609b872e879b 0x2e6a2a9c4d10a3d 0x62c03e4579992a 0x62e6b4874480fb) (w 0x2b520c1c18306b5 0x12821adc40b0822 0x1f82250c2dd05be 0x1c522c3c85502f2))) (q (q (w 0x7c585458f803e 0x16963da87748b23 0x16522d7c01f14dd 0x2c7c13b45b38a6a) (w 0x2b541ad8ca48b6f 0x34445d8435b8002 0x7c21145b997c2 0x130e00f84c28847)) (q (w 0x11f225fc01f097d 0x7c23d447d803e 0x11e600f847888f7 0x12f2260c01f0981) (w 0x7c21444bd803e 0x10ae00f842a8853 0x1202213c01f084d 0x7c2124481803e)))) (q (q (q (w 0x176600f88c8884b 0xdea1bcc01f06f1 0x7c1bb437b803e 0xdf600f837c86ef) (w 0x29ea30ac01f1289 0x7c565461d803e 0x195e00f89028cab 0x181a32dc01f1129)) (q (w 0x7c5564607803e 0x1a6600f87168ccf 0x2d235ac01f1591 0x7c5a440b5803e) (w 0x1b3e00f8b128d87 0x2e3a036c01f00d9 0x7c59e46df803e 0x1be600f8b088dd3))) (q (q (w 0x102344c01f0d11 0x7c0594041803e 0xbd600f82f48167 0x15ba37ec01f1131) (w 0x7c312456f803e 0x1c1600f8afa8c4b 0x2f72385c01f1139 0x7c15c4715803e)) (q (w 0x1c5e00f88a08573 0x19223cfc01f18d9 0x7c55a4649803e 0x1c4e00f87128f47) (w 0x1862330c01f0cc1 0x7c6b24619803e 0x150e00f85428f5f 0x1c022e3c01f0b8d))))) (q (q (q (q (w 0x7c6cc4701803e 0x1ed600f8d968f67 0x31423dcc01f1271 0x7c28647bb803e) (w 0x1ef600f8aec8a1b 0x1f12179c01f05e5 0x7c6c947bf803e 0x1f1600f89de8f87)) (q (w 0xc1240fc01f1315 0x7c61b4305803e 0x21ce00f8c3890d3 0x21d21bac01f06e9) (w 0x7c5574875803e 0x221e00f8c5e90ef 0x4e2446c01f11d1 0x7c37d4139803e))) (q (q (w 0x1d9600f87648df7 0x23f2189c01f0625 0x7c090488f803e 0x7e00f81568243) (w 0x55e36585291695 0x2ca44ac1010901 0x19c037889783f6 0x227635284289133)) (q (w 0x29222dbc5b70b75 0x6e445948a189da 0x22be04880b29157 0x351a459c1fd0165) (w 0x9c0c948bd85d6 0x7e46c681fa8327 0x19ce01286729193 0x114e22984590d01)))) (q (q (q (w 0x1a0a468c2570545 0x122441648dd81d2 0x23a6074812c91c3 0x192619a81b90c91) (w 0x80447dc6d70165 0x353416088fd84fa 0xb418449038586 0xa840c1846b1862)) (q (w 0x25cc26641838d92 0x8e611c8d288d93 0x1302482c0eb12d9 0x14da48cc393090e) (w 0x69c055453798b6 0xa7c65d86ca923b 0x24960a0875e923f 0x77e58181df1515))) (q (q (w 0x1b8600286e11409 0xb12493c57511c5 0x2672162c6770c96 0x7c40f7817102ee) (w 0x12f20b8c6770c96 0x202a49cc4470962 0xb8c2144945870e 0x48e04f8122929b)) (q (w 0x2fb24abc9730995 0x1c0c5d3495f810a 0x259630381190cee 0x1b1a4bec9370ccd) (w 0x19dc30346c78012 0x260e0d887bc9303 0x404341802b03ee 0x1fc67b8bd10182)))))) (q (q (q (q (q (w 0x8043af813d0e7a 0x26844b9823e9313 0x82c430898b879e 0x213410089890f96) (w 0x4f439e89251076 0x26263af81330efa 0x4644c9c66d057d 0x2676432829b132b)) (q (w 0x213424e8c9311aa 0x4f439e89251076 0x268e3af81330efa 0x268c2648a251339) (w 0x249441d8b21109a 0x4cc3be813d0e7a 0x14ea4c4c9890ebe 0x1314196898900ba))) (q (q (w 0x4cc3be8d7317c2 0x20ec3af813d0e7a 0x46a196c84d124a 0x262402ec05d021e) (w 0xcb42658c93082a 0x4cc39e877d1ae6 0x249441d875f027a 0x6e435a432d909a)) (q (w 0x130c4a8837a8a77 0xd741a246b5873a 0x24964948426868b 0x144a4a8c9290851) (w 0x5b468549898312 0x268e0b78c20933b 0x12024d7c3dd0b5d 0x33c405949b587ba)))) (q (q (q (w 0x27460f880b29377 0x2756005800719fd 0x72400180891991 0x40423d49db838e) (w 0x279e143875c93bf 0x1eac1708b03131d 0x7e405940ff81fe 0x27e664984ca931f)) (q (w 0x2ca473c8e70165 0x4645ce41a18342 0x280e1718bfe9403 0x2af250ac3dd08f5) (w 0xf742154a17953a 0x28a64c082c09447 0x28b600280ed1781 0x1b7251fc13d0df5))) (q (q (w 0x1422520c58d0232 0x178218ecaeb063a 0x142634c8a0112ea 0x10aa203c1c1080d) (w 0x25f430045e18d4a 0x293e1058a00948f 0x1a62528cc4f0ccd 0x82417f4a578d22)) (q (w 0x1916322869894c7 0x12fa536ccb504b1 0x23442fb4a6f8912 0x1b4434c48d18bde) (w 0x291e2b18a4694e7 0x64e0fd819303f1 0x149253dc48b08f9 0xa3c32d419b8336))))) (q (q (q (q (w 0x29f608c86f48a4b 0x128a322c3350c89 0x25f43024a9f8912 0x2aa61af838692fb) (w 0x1f72556c1b11899 0x1bca557c7e5138e 0x1bd454a46f394ae 0xe543404a958cda)) (q (w 0x126425143958736 0x29ee0828a7a956b 0xbfa55cc1050f79 0x4dc17f4abf842a) (w 0x2ab61988aac9583 0xeda32bc5bf0cad 0x2b16175889d913a 0x1e8a564c08b1879))) (q (q (w 0x2a3c21147a38b7e 0xe3418f86ee9597 0x5ec27f431f8716 0x804500417b89ae) (w 0x2b66539854c95af 0x89e0ae815b044d 0x7b21abc3570da9 0x14c60a46d58416)) (q (w 0x325a54ec091153a 0x2a744658ca113b6 0x24414f8d050006 0x2faa54ec16702c6) (w 0x244001804f180e 0x2ac60488ab095c3 0x7f46668ce7071d 0x2b8455883b30b26)))) (q (q (q (w 0x33345ff4ab18122 0x2a7455881ff182a 0x59c0b180910a52 0xb342a387f282c7) (w 0xa1c3af4a9d8592 0x3fe2b980fe9563 0x1732570c0e10ebd 0x1c0c4be8601080a)) (q (w 0x2bbc65b45cd8232 0xd16028834495d7 0x1c8a4b9c87112e5 0xe743804aed8432) (w 0x25ae4b5883495e3 0x2ea57bc4490e39 0x288a05dcbe11642 0x3f44144a2385d6))) (q (q (w 0x2b1439640fd905a 0x140457c472d8e6e 0x298441c4af99072 0x2bee1c8870494c3) (w 0x3f62d583dd01f9 0x20e22d5c8730ff9 0x1dc21a9c35319ea 0x208441b87ff0126)) (q (w 0x2f146c3409392f2 0x173c15186ca9613 0x8860b081670442 0xa8e0b48d8503bd) (w 0x2352585c3a106f5 0x1b2a589c7d10ca6 0x98258bc29f0ba2 0xa7c11d85d10b6e))))))) (q (q (q (q (q (q (w 0x16de070842884c3 0x296447645d18892 0x70c4ae4a598122 0x2440788cf31942) (w 0x2cde51285f69657 0x137a59dc00309bd 0xca26fc05312ba 0x6042ff40338862)) (q (w 0xd741c644318cb2 0x111c25f435d871e 0x2cf629a859a8bff 0x1712239c4f108e5) (w 0x2c1453345c585b6 0x257e0df895e960b 0x2a5a4b9ccdb12e5 0x27fc50e4a9793fe))) (q (q (w 0x27065e289c0943b 0x177a51ec0051479 0xb541b645df877a 0x18f60a3863c86db) (w 0x66a065c0cb086d 0x13426f419b89ce 0x2616048898489bf 0x2ada589c7db1625)) (q (w 0xb40194ab7877e 0x4e62ed81388067 0x55a1b6c2dd06d9 0x30c065415782ce) (w 0x32e00184de8187 0x1f12075c0eb0dc1 0x88445841678bb6 0x2ca110c8e31516)))) (q (q (q (w 0x109a26fc201127e 0x80c0cd46e181b2 0x1aac3d38bb48f8b 0x192446383910c86) (w 0x6060c080b28c87 0x1a223d3c06f0e75 0x1db2344c39d0ac6 0x312a3b6c6fd156a)) (q (w 0x82439848b194ae 0x1bf44fe80309687 0x1bac07e896293fb 0x11c430240fd94a2) (w 0x258e0e0819288e3 0x20e441e88791275 0x1f8414488629277 0x2d2e44788629693))) (q (q (w 0x342a5b0c2890581 0x12243fe4b698372 0x2bb610e8aec96d7 0x35ba5b9c2eb0845) (w 0x32341df8ab70aae 0x13e1de804e8aaf 0x2dde50e8463098d 0x1d6209fc13f0df9)) (q (w 0x22b44044b8381c2 0x104443888ce915b 0x109c5c187dc8823 0x87459e48cf96e6) (w 0x16ce2b985b2967b 0xddc1a682c90081 0xd364f982fe8083 0x12fc26183991ab9))))) (q (q (q (q (w 0x10c0e6863c9707 0x74a5c5c2af055a 0x265c50d41d3862e 0x2ea17bc2f70f56) (w 0x35c205dc8d50796 0xc5e5908cd1143e 0x8f467d85eb0b75 0x28bc26e84131622)) (q (w 0x8f6588823d07de 0xf2e294841117a5 0x17cc209c27d1451 0x286e0018986932f) (w 0x347a588c33506f1 0x6e44034b8f85d6 0x2e6e1048ac0972f 0x1ef25cec44f1529))) (q (q (w 0x22443a84bb38372 0x162a407c80f105e 0x82c2c546e38dc6 0x329c65684cc9123) (w 0xe3402889b8976b 0x20f2028c8a9120e 0x1d825a5c80d1696 0x91c5944bb98266)) (q (w 0xb0416181cf015e 0x18bc33b8117022a 0x4560028c72815f 0x2eba08bc29b0e81) (w 0x24bc30641cf8b3e 0x91e13f828517be 0x13ea071c0e31a9d 0x2a2a0cbc19d032e)))) (q (q (q (w 0x3fa1b3c8e306ce 0x26cc5bf40ff85b6 0x97c15f462f8ec2 0x4642e387bb0cda) (w 0x3745ea492f8372 0x1d0409d875281bb 0x2eee09987709653 0x1bf25dfcc850fbd)) (q (w 0xbc50d4bc7888e 0x286e04881ff17e6 0x9a25e5cbe10995 0x1b0414188750842) (w 0x1a6444d84fb09ae 0x2fba141c6070cba 0x10864dc83010686 0x7f249cc4891271))) (q (q (w 0xe7c09f49b999c2 0x2f3e14d881e827f 0x208c4258d0f1025 0x1322409c4eb09ca) (w 0x199a343c687168e 0x1ecc41c40fd81fa 0x2f6610a8ac097ab 0x1c724d2c0251349)) (q (w 0x2f6e01d844914c6 0x2c1a047c003011d 0x29142664b079146 0x2d146974bdd978a) (w 0x128c2c1897c97d7 0x5045824bed85fe 0x82c28486fc960b 0xafc2c086008a13)))))) (q (q (q (q (q (w 0x12f42bf87a28b03 0x170a2bfc1190d66 0x18743bf4245848a 0x2e4c52384d48b87) (w 0x1bd4690858f0dda 0x250435f86970232 0x170c22384571aaa 0x12242498497022e)) (q (w 0x1dfc2df87690ee6 0x15fc52f45c38ee2 0x1dc42e183ad0232 0x1dfa2bfc77f0b7e) (w 0x323c30e45c38e26 0x120c2bf877f022e 0x43c43e41178b86 0x1afe04088e48aff))) (q (q (w 0x1dce087810d0d71 0x1b3a3d1c8f50581 0x85439c487d8ac6 0x22864de88a091eb) (w 0x26f64f7862718dd 0x144297863b0ddd 0x14be0008301070e 0x147629a851d0bed)) (q (w 0x2af229ac67115a9 0x1ecc34d463b821e 0x35a4662812c8ce3 0x245441a46ef80fe) (w 0x6245e1898c922b 0x54c04589a893df 0x2af61c88b8894bf 0x173256ac0c91409)))) (q (q (q (w 0x1a142d185cd8de2 0x158c63885490c4a 0x181c30d86990da2 0x1a142e646f1948e) (w 0x168c33285888b9b 0x31c42a486250de2 0x186c34c86d112ea 0xd4452384050c0e)) (q (w 0x2ce2332c56312fa 0xa141a886650632 0x25d415f87010b12 0x101430386770d32) (w 0xd462b1897d148e 0x108c40689e10075 0x1a4c2a285a106ee 0x10a22a2c59f0d4a))) (q (q (w 0xf94307837b0026 0x1aa423b80b90672 0x146442c85450b5a 0x1ec434083150636) (w 0x1a94349884f0ff2 0x1bac34c86d1076e 0x291c202857d0cce 0x1a340dd856312fa)) (q (w 0x134c29340138d3a 0x161400982d1172a 0x1a144be86990da2 0x8440ac85630b9a) (w 0x4e42782130f62 0x1c141ca893f1019 0x8cc4e984d90026 0x173405981b10b3e))))) (q (q (q (q (w 0x80410586f10d0a 0x213c3fc87b106a2 0x291c20286070c36 0x4e42f856312fa) (w 0x99c05ccb5d0cc1 0x1974009827f045a 0x4f43b040138c0e 0x22c042868284cf)) (q (w 0xa6c0a08a2885a3 0xa1c514431b8ebe 0x1d7c1cac1410673 0xbbe177882c87cb) (w 0x14660a087b30f95 0x2b6c2f980c30481 0xf0428e84130c56 0x2074432851910c2))) (q (q (w 0xbbc21e8cbf08b6 0x1f8c3af8141096a 0xe6434040c387ca 0x114c01886fd090a) (w 0x9061db88f31232 0xbbe3e5820305fd 0x1eb4309829116fd 0x212c12081190cda)) (q (w 0x202c41682ef0fee 0x30e3af81410186 0x90610382971401 0x1d7c0a087cb0186) (w 0x114c1ac809a8187 0x188425186fd01f6 0x1214416409b876e 0xeac229867d0062)))) (q (q (q (w 0x184c0ac809b074a 0x1eb437d829105de 0x8240a0884b0fee 0x30c3af87cb0e7a) (w 0x50437d873c8137 0x1d7c061809b052e 0x298c3e5409b8f96 0x30e3af873d027a)) (q (w 0x132a07dc95711d5 0x26c41d82ef8d92 0x218417f83cf0402 0xcb43e580c30f66) (w 0x74a04dc09b1076 0x21dc55a8a290c5a 0x26a061c499076e 0xa3c13443598122))) (q (q (w 0xf9614d82c0874b 0x9f414486d70fc5 0x26c17f8a290402 0x15c431f86d88a33) (w 0x41441641bd837a 0x149e22785b68a3b 0xdda18fc31f0999 0x14a418e447788ee)) (q (w 0x93c498454583be 0x15c609d87b4849f 0x16861c78057130d 0x1a14523824d1451) (w 0x188619682c08b6f 0x2384251463f8512 0xcb417f4665865a 0xb8c1b889448d07)))))))) (q (q (q (q (q (q (q (w 0x1cf21b8c3310722 0xe741d7880b19da 0x1812346c3910136 0x83c1d581591aaa) (w 0x11cc04182430e7a 0x5bc0ca81f903fa 0x1c0c42587f70f5a 0x16642b08b3d0232)) (q (w 0xe4434182010136 0x280c27e41958cca 0x215c2c786c5032a 0x26c2cd85151516) (w 0x1a0c10086650722 0xeae03f809a832b 0x6c45fe854b10b9 0x1b441b883ab03f6))) (q (q (w 0x26c2cc85610d32 0x24441c886830402 0x7f21b8c665032a 0xdc427e816f00fe) (w 0x215c28a81951222 0x163c3628a8b0b36 0x1a0c10086650722 0xc6c43241958136)) (q (w 0x62409c4195832a 0x14642e6431b830e 0x62431087e304fe 0x7f40b784fd10ae) (w 0x202c39e82e30106 0xebc2c185850d1a 0x8040ca8861073a 0x26c42587ad0d06)))) (q (q (q (w 0x19b42c786c5065a 0xe320cac6650232 0xdc62cd81fd199a 0xeae04d898303f5) (w 0x10d45c2840b1755 0x11ce0ca883b109a 0x1a0a1d8c3b11555 0x132441d45838402)) (q (w 0x2eac40e4585832a 0x166e0ca883b109a 0x25bc38686770c7d 0x29d42af87e30ac2) (w 0xeac0fc83450312 0x17ec08284cd1306 0x2f84205877d086a 0x20b45d882e110ca))) (q (q (w 0x166c1a5897317a6 0x26c0ca883b109a 0x29121a2c583103a 0x2ec41e9807711ba) (w 0x21c41b285790842 0x65441d809b109a 0xd2e1a28583103a 0xd96232851910c9)) (q (w 0x65441d832d099a 0x21721a5c34b103a 0x2184241834b038a 0x20741b28585068a) (w 0xd160ca883b065a 0x346c1bc83911795 0x4243de847d007e 0xf641ef8a85151e))))) (q (q (q (q (w 0x227421382ed05ca 0x213442587ad01c2 0x1a8c41681951076 0x1aac34c86910b1e) (w 0x240c3f1403f8cce 0xcb408c866d007e 0xcfc50c403f868a 0x1d7c01f880b0ca6)) (q (w 0xb5404d884d087a 0x65441d834905b6 0xfe0ca883b14a6 0x2a9c1708417132d) (w 0x289419684c9099a 0xfc0ca883b109a 0xcb428c403f90c2 0x1ef201fc03f10ca))) (q (q (w 0x30321a5c1b11256 0x2f45f08bcb0786 0x4342a7812911ae 0x1fc04582d1131a) (w 0xfc20d884d06b2 0x65441d834519d6 0xd2c0ff40bd8136 0x2484134816f017a)) (q (w 0x38414382c10cda 0xcb43f182b70ebe 0x289a168c3450136 0x26dc12882b503c6) (w 0xfc04d82d10312 0xef4035855e84a3 0x165c2cc85030786 0x24dc68d860480d7)))) (q (q (q (w 0x158455882c10cde 0x7ec0c487e300d6 0x20ec01f832d03f2 0x260a168c09b032a) (w 0xc0c3be82d10a3a 0xd3c0de42d1865a 0x2c6c23e81d1008e 0x11e161866d11fe)) (q (w 0x2e8416d80651855 0x1ef467580470906 0x20ec426857d03ca 0x26c10f8219032a) (w 0x2f2023c32d0402 0x11c080812b03ea 0xfc16882510a7a 0x8fa023c82d0136))) (q (q (w 0x1ac0fc40bd92e6 0x4040e085750756 0x10541e7811d1a86 0x2e8426584c905b6) (w 0xfc04d884d017a 0xb4412881951076 0x2b84134403f808e 0xd140b786070cba)) (q (w 0x2444c640479562 0x26c02381fd0116 0xfc26c83450836 0x62446189ee808f) (w 0x106c04d80470fc6 0x11e01f84d9068a 0x27bc5f380cb11d9 0x26c13e8ab10fc6)))))) (q (q (q (q (q (w 0xfc26c83450836 0x11c100832d1402 0x18146c58b40807f 0x1882023c32d0906) (w 0x1ae08c866d1562 0x28944328bcf0ebd 0x215c0ca883b109a 0xaba0dec43d007e)) (q (w 0x212c0828ab9015e 0x1ac303861b065a 0x132c41d40af8efa 0xc0c4b941f9832a) (w 0x20b211fc1f9065a 0x21840de849f015e 0x20ec0fc8483047e 0x2afc39e40af832a))) (q (q (w 0xcb443081bd078a 0x6f605781951076 0x1d7c08c829b04b5 0x21c40de8b5510ca) (w 0x20ec196884d015e 0xb8c23940af832a 0x2264081837b103a 0x66410784010362)) (q (w 0x1cf417f82c11b16 0xe441de83cf1016 0x65441d832d1096 0x19b4057803f10ae) (w 0x1a4c303861b0232 0x11a01fc06b076e 0x131c08c87030cda 0x65441d80af007e)))) (q (q (q (w 0xb040668400807f 0x85410882130e7a 0x26c42586830402 0x186c08c866d065a) (w 0x1ac01f88610c0e 0x1b5c11d8aec807f 0x78c15a40479a56 0x26e4fa88c680d7)) (q (w 0x2be3b085bf0e2d 0x2bc066c5f9007d 0xcfc4838759015f 0x11943ab8a1f087a) (w 0x29e438e41958e9a 0x6640e68159074e 0x16242a5824d0b92 0x158c38b881f0e0a))) (q (q (w 0x1d543a587430a2e 0x1b4408c86dd087a 0x11943b0875b0d32 0x1d5c50f835f0662) (w 0x6f450e875c837b 0x287c231846506c2 0x117c3ab874d0ca6 0xdac5d541bd8eb2)) (q (w 0x194c50f8463143a 0x119422f87570e9a 0x5bc13c8402839b 0x1d84171803312ce) (w 0xe1c13e875908ca 0x6f40e6875d103e 0x194c21e86991136 0x1d6422f87570e9a))))) (q (q (q (q (w 0x2eaa019c4650ec2 0x194c019890706be 0x1d5c50f874d08be 0x27a426886a8837b) (w 0x1a6436881bd0eba 0xcc4180875b08ca 0x117c3298033120e 0x177a019c7570e9a)) (q (w 0x6543ae41bd86da 0xcc19f8907037a 0x287c232874d0ca6 0x2ba019c45f0eae) (w 0x2be2328759087a 0x29241b6857316ed 0x287c23280af0eba 0x178a057c45f0eae))) (q (q (w 0x17e401f85bf14fa 0x14542328761087a 0x6563ab8a1f0b8a 0x15b45e4867d0489) (w 0x1d0c3018601091a 0x1c0c2df87550e96 0x6742c786ed0232 0x1bd42f187510a42)) (q (w 0xfc2df861d0232 0x1d5c50f8349087a 0x1d8405784f50a7a 0x17e40ca875d08ca) (w 0xb8c34884b2815f 0x15f41d088a70d32 0x1abc0838598832b 0x1b3c082847d0ac2)))) (q (q (q (w 0x1d5c5d541078922 0x14bc389803e833b 0x1d5c524819d0906 0x676232876108be) (w 0x1a640ca86d10aa5 0x1b3c3a083170e3a 0xcd40ce875d0ac6 0x119423187570ea2)) (q (w 0x65601980af0eb6 0xe8438e800114f1 0xdbc3ab8a1f0e0a 0x145c05780330eb6) (w 0x6543ac84650ec2 0x15945b1419d8eba 0x2b7c17386810c26 0x9340cb85c10da2))) (q (q (w 0x21d438b86990d8a 0x67401f84d30b1e 0x1d2c3a1875d0a2e 0x287c1a4843d0eaa) (w 0xcc057875b0eae 0x11943b081950eb2 0x146c1fd8602832f 0x178c61485a9045e)) (q (w 0x1c5437a87030dda 0x134c2df81190b1e 0xd243a58743007e 0x2eaa0cec7610eb2) (w 0x65c0ce836f0002 0x2bc3ad8033032a 0x10f42328757143e 0x1c0c37b84c88067))))))) (q (q (q (q (q (w 0x14d2057c0330232 0x27ac2638c9d07d6 0x2b742fc878a832b 0x65400083bd143a) (w 0x1d8405785bf007e 0x1d120cbc7570066 0x65c16b8b2f05ee 0x65400083bd1152)) (q (w 0x1d5c05785bf007e 0x1322057c7610066 0x45d741958066 0x2bc019819506b6) (w 0x142057c03311d6 0x1332028c3bd0602 0x295c25941958066 0x6762418712832f))) (q (q (w 0xfc3ab87611756 0x6f45e984c8837b 0x6f601980af0eae 0x1d343ad81970ea1) (w 0xfac21a82e30bf2 0x6541c88a49037a 0xcc3ab80af00a2 0x1d6c19a887c815f)) (q (w 0x1d7450785f90e9a 0x2fcc3a08751015e 0x6f62fc875a832b 0xfc0ca87471766) (w 0x154029810f0f86 0xc3a4812b0202 0x9545854055939a 0x243c348851503e2)))) (q (q (q (w 0x14343ac86991482 0x27cc1d08a0b0e92 0x13438e874d0e8e 0x19c03a8087010a) (w 0x156057875d00aa 0x2be02a8a5b0251 0x4b20caccbd0e89 0x6520e6c05514b6)) (q (w 0x296c05781cd02ea 0x28a202ac03300aa 0x2d9c16040af8806 0x314c69e82ac82eb) (w 0x656119865d0c36 0x53a0e6c21f1a95 0x1d120fcc10f021a 0x321c1bb420f821a))) (q (q (w 0x2b1421584450976 0xedc352869305d6 0x12dc20f847a8427 0x1cc176837a847f) (w 0x10fc25b8479150a 0x2502122c4450976 0x8fa126c485090e 0x2dcc122842b0162)) (q (w 0x1cc109423f85d6 0x8fc25d841f0206 0xedc34986a50d5a 0x94623b84bc847f) (w 0xdf419a817b190d 0x12e44a0863506e6 0x226c12883990726 0xedc34c86ad11e6))))) (q (q (q (w 0x5ee17583d907ba 0x1d1406c80110425 0x2f4403f810d025a 0x2ca43aa874319d6) (w 0x5ea109c3070ea6 0x84c3a383b70d26 0x1d4c3aa874b0e86 0x35a4573874482f7)) (q (w 0x9563a782518c62 0x5ee1838b2902f6 0x84c0968a5b0e9d 0x2ca41838ceb00fe) (w 0x1d1c11f82548427 0x1d543a1817b0426 0x5ee18387531652 0x84e18382511651))) (q (w 0x1ef211fc0f50afd 0x12f212ac1b70212 0x26a212dc4870726 0x4b43a2802b13ba) (w 0x1d1c5e8807f021a 0x107412d8a8f04aa 0x1d0c17182e505da 0x9561ee803f0eaa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495595214),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1117021358502322231),(10,2312459644814741122330857843318818),(15,9150620989089882620001),(16,126455515504777),(24,53332488683552),(25,123709622509592),(26,1049465171377447046),(29,1753174),(31,1982578),(32,55497419007054343473973257905663180870),(35,73451135912689120964960431),(39,1085491219147350155),(40,8892371098751481864399),(42,15101255704),(45,414381198463549469),(46,990878239617589387),(53,1121528813870096564),(54,12322888955985366491143),(59,1058442681200550027),(60,1085496716705276043),(62,1040428282691068039),(71,1053956124540526727),(73,8634085146072768577583),(77,11142914363603156328462),(85,1089972277175771305),(87,16644489248),(89,1425454),(90,846853145309220565352855535686),(92,409623),(93,1121521666641600657),(94,8892357587952934977693),(95,8117522258919379148940),(97,247617326743392622542558830618),(101,7896138809287613046923),(102,1925234),(103,10537255051),(104,247607957162471252242194317318),(105,9187564043773251289260),(106,66498779238543056822231180),(110,2008094739883495912427413026521098),(113,1396163716931960851),(117,8486470661088258408595),(122,117659959222411),(125,1085491219214753968),(126,73148646198803254827737138),(127,75264524660125465249964237),(129,12322888959833724805134),(131,8892267442283242323997),(138,8966153565948462940307),(139,1116978477213294620),(140,413),(143,1089998118584770729),(144,4464621025927824343072),(145,66498631664601462463430801),(156,1035928528602734689),(159,436897547668365329),(166,91819019944070),(167,94018043199622),(168,98416089710726),(169,124804368777350),(170,14362787926),(171,9187568552323835166893),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(177,9187564044324550647983),(179,8929305122037949988920),(182,194621209362531),(184,8782530966338335751312251983904782),(185,11142189231282564972561),(186,14020966784803711713312),(189,67703646337571619076317208),(190,57491443542417847953778846112267059206),(191,1630362445917470767),(192,100616656707630),(193,616563963332200838486138675369),(197,707145415577878552),(199,8523413684433464967302),(200,73148498417721920294600872),(201,8486322025807343861928),(202,15975673097581874315319),(203,481935193277063238),(205,277330306866150144393750085666),(206,14832050291),(207,75264524655623515695136942),(208,128655276974126),(209,128649974784093),(210,128104850071694),(213,1040455771018895529),(214,15237492540627860717647),(215,15637487750),(222,16308322328),(226,7584178268),(227,128654538801323),(228,128654404575370),(229,113809789468807),(230,1085495067438080145),(231,1121528812863561843),(233,3166841946426044148030950625025317933238427674),(234,136347495702621),(235,71032804631086303169601739),(239,1121528813870252205),(241,1121528813870096557),(252,94018781536390),(263,707150362910441496),(265,123159730987032),(272,616567590700045578468744102033),(273,1121528812259319953),(275,8855234388181939994758),(283,10470162465),(284,968375087236817043),(286,8966171580347039801491),(287,963870386352693387),(288,25841274978329),(290,31608697267857995723963252019206958934360418689042),(291,960732748074441547984805347362),(293,819741454247182390),(294,117269494288334069109948482),(295,8523229028602338467990),(296,118208037265432),(298,3925245601937465328422800723661955335717445656),(300,990908476791406732),(301,12986944727089064566861),(304,1121529913046130869),(305,30789681414170),(307,136347495178257),(312,9187564041576979865757),(313,828762947891413043),(321,1349350270884799217797039792347705817379946530),(326,114861530212025706394099760),(334,4237277715955412646778460564567175162835099682),(337,9187573055923462873261),(338,113257818472505),(339,1441182670238515217),(347,1548444),(348,53330005327897),(354,130872972157180921396854798),(361,247614002861602096447494873094),(372,128653330300961),(375,132506252345520),(376,11807033179054591565856),(377,188022327369750),(378,846849518089030855946956030024),(381,132505044328583),(382,1121523315238314134),(383,393248),(385,1450016),(386,508963937799495697),(387,15033565217),(393,9150666050926625734753),(395,1026944424528289937),(397,824254950284402785),(398,8560329705974331482318),(399,8412728729037709107342),(400,8597218685024632193230),(401,13356040329),(404,6494010598407284031622),(407,1085496168560730313),(412,3691249689),(413,108202661326189092844003375),(414,9150593985088197378198),(416,463901001343385614),(422,131953073455136),(424,2434168959229534267589685156380706),(425,1080987069696835665),(426,1117010367546597430),(427,277331515939638287204440408098),(430,113813212414094),(435,1121528813870227632),(438,1117025214175879373),(440,72845455409661261185933454),(442,12987624833858474352672),(443,1504246261309063238),(444,1504246261309063182),(445,1504246261309030414),(446,1504245711217672206),(447,481935743771074586),(448,1927641255895105562),(452,7785422939),(458,6510010393),(465,18777373921608059924081185396179214370),(466,11437526291493953937430),(470,1117015863359905820),(472,1058469621383405766),(475,428),(476,12618090910408166268950),(477,1026937277300465809),(483,932341339932147846),(485,75264561580636860640370888),(486,1085494517279613073),(488,8265136755452319170704),(490,1080987070167130256),(493,1085496168560664777),(497,4243215057748501389391),(498,175929980878873),(499,10469720097),(500,15975709130776402853935),(502,1121528812863414441),(505,73148498557346151113310342),(508,9150292205975515480184),(510,64080595611957619311370374),(512,777460802746683379178566664232),(513,16644489273),(515,1058442131310518414),(519,7859263338288086687922),(520,8892375604000712237256),(521,1515552),(524,9187577558973267247304),(529,1540279456911474758),(530,12617969311018801217558),(531,1540279456911474710),(532,1540279456911376406),(533,1540278906820018198),(534,74962256293718157952106630),(536,70730572987011117943742636),(552,8486430074260350001227),(553,123314123386405014953541657),(554,9150675030637351862389),(558,1008923428546789520),(560,1121521666105204940),(567,1117016417009008840),(568,59379802259482),(570,128649974784033),(572,1558296054712647754),(574,1558296054712582170),(575,11807033199946923106336),(576,1558295504352788506),(592,15369765085),(593,53332488618016),(594,968374536943911051),(596,100949106403997718168084494),(597,6774919088359350094986369808326673),(598,12987052816778052313120),(599,12618090910408166268998),(600,353),(607,1585320401323098144),(608,1585320401323032608),(609,1585320401054597152),(618,194620672491619),(619,194621209395299),(620,16242262243),(621,73450914551752541345202310),(622,15705358563),(623,113810862383150),(624,136355079839911),(640,1080992568462647392),(642,118209782194321),(643,44131105699797614385815567),(644,4464621025927287398432),(645,1026944424595751069),(647,1089971726882881671),(655,13355951674954057736271),(658,544999332492271641),(659,12618117929805699014681),(661,1228815),(665,16175112241),(667,8855486620552029077654),(668,74962293200719305290121384),(669,58827227914266),(671,13624287371),(672,79170877267997),(673,114860718492224522377584666),(674,75264524642109967228846253),(683,1026944423991410833),(685,8486511180284925698087),(691,13892796561),(693,1089987120582672534),(695,11437765008663691845682),(696,53332421509149),(699,9187564032779745624237),(701,131957301805228),(704,14020966711679276359736),(707,8855473083357954695207),(711,420),(712,66524144861216),(720,1053956125547126926),(722,15369207841),(723,113260167282715),(725,846820507706404471017958989846),(727,50583642456090),(728,13893157003),(729,9187564045424129581225),(731,123616834501696630471016480),(732,73148535509391543813988509),(737,1116978477213122588),(739,7181058095),(742,297140067983800887304455069730),(744,12618009843414642122777),(745,8966135550450710536373),(746,1228827),(747,134706416476340),(748,124523824041332732282142752),(752,1932092074401251350),(762,1121523865060548665),(766,544757697290793402271590924428),(767,12987052816778924843040),(771,432),(772,14351864145614343323654),(773,8486466158039661658246),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,436899747295789088),(779,129204361674891),(780,414381198463549466),(781,3547451),(782,66528171720760),(783,1089998115766198441),(785,206716307021912),(786,409642),(787,124806650757288),(788,3186971),(789,1121528813870317752),(790,3514653),(791,1441288228254261303),(792,14429593735),(793,810742502202146832),(794,3187043),(795,3187015),(796,11745312907),(797,113809990795403),(798,262473513392659557448776220682),(800,216198623455870990),(801,557105359801759047212163350542),(802,486447589735653418),(803,11745280135),(804,32342123342444149682331662),(805,3547439),(806,282280554095039643588122443794),(807,1013423729169260689),(808,136901546647641),(809,1026944424327389391),(810,30790016974870),(811,544998782938005533),(812,8412526042313250930856),(813,66528238829624),(814,3547447),(815,3383611),(816,409626),(817,1121521666642018508),(819,416),(820,208915330392156),(821,80273610948675),(824,8855094756801476157472),(825,133055336538247),(827,3547457),(828,3318099),(829,74962293200719307437859016),(830,14942313105852063088706),(831,1035908187906162790),(832,15052993570294320398402),(834,15089945614031377539106),(835,9187505493131482751133),(836,4169446099150103117853),(837,13872496536165609562167),(839,3383631),(840,3481935),(841,3514703),(843,3187027),(844,424),(845,1080944184179867760),(847,2810177),(849,3449175),(850,3514711),(852,1630365194696540234),(853,3416411),(854,3514715),(856,702641815480746012),(858,34155733468823776454246414),(859,13208332681419566997542),(860,1116972981198831736),(862,1053922586415644778),(863,8523422700980246069393),(865,14021083914121373245469),(866,3449191),(867,96768768565387),(869,1121530463808970936),(870,2974017),(872,3481963),(874,1360149213027319846),(877,64685206127272410331078795),(879,1504253408134668358),(880,1540314091594899538),(881,508966136889933872),(882,96218677321870),(883,55011437963724442934100000),(884,9187564043217656315936),(886,3449203),(887,968370137689366662),(889,3948067152569081397327),(892,100953275899619970961244239),(893,30789479956497),(894,53332220182560),(895,9150404814659709632569),(898,62129588469840),(899,15101239507),(901,517972787932479526),(903,8855144300796162654320),(904,833263249520951440),(905,8121114716),(906,63779392733266),(908,5387097863744825597977),(909,172629432877085),(913,1026919683100868776),(914,114363101986955),(918,69521130482871455388450832),(930,80273610948632),(945,238051985391671),(946,846824135369716858559388114966),(950,963856088674467872),(953,1116979029653635192),(960,9187564044322335940742),(961,8486479672687237652682),(963,819735405792378934),(967,927821796849270862),(968,810742502202245148),(969,963869287847886934),(970,133605160050835),(971,80273610948698),(973,1008886590141939808),(975,827014676003959742973000204302),(977,23689887776),(979,8855085735304879267855),(981,1085492868750647503),(983,62129588420650),(985,7583686688),(988,517972787932512298),(989,26391433527334),(990,344090),(991,6509953053),(992,1085496168627699915),(993,7717969946),(994,277330306866150144393750110242),(995,116010826260627),(996,12618009843415447429145),(998,1121523865060343840),(1001,1026919682966642856),(1021,1117021358501781547),(1031,1693489813695397978),(1032,11585672299650516713519),(1033,203425893236837),(1034,1080992560945946667),(1035,1035945570160394329),(1036,1053959968669909081),(1039,544997684231733304),(1056,16711983286),(1075,95667176218673),(1076,1117025763528507488),(1077,196819561537603),(1078,131949516423225),(1079,196819561537571),(1080,125359158403281),(1081,103371643597287042329468950),(1082,66527433523256),(1083,53332219789341),(1084,9150621011627119288416),(1085,1117019166458298457),(1087,111229809129352856005836879),(1088,69519986919880963575038067),(1089,3449209),(1090,3088705),(1091,188030850195478),(1092,73450914556265487358607560),(1093,3383599),(1094,4464630033127347781664),(1095,508960090113040416),(1096,1657386792527724591),(1097,1282437145588709876344517400990511179273355296),(1098,1558330689328922698),(1099,96768432914478),(1101,3481959),(1103,517944747164434454),(1104,75264598474125007992398033),(1105,123159664599129),(1106,100615380738099),(1107,74962256293719262832951494),(1109,11142315362309238030383),(1110,8855473096552094556231),(1111,13892706350),(1112,4169428079254035374094),(1113,96768164479022),(1114,126451958202425),(1115,4169446089802174029838),(1116,968374537145409671),(1117,1080949679992873053),(1118,69519876230419213707763783),(1119,75264524642109967228846280),(1120,100617260548135),(1121,113811266068646),(1122,123157516910649),(1123,1360145914559586318),(1124,8597218666330316988586),(1125,118209782169742),(1126,1396182408629731366),(1127,103371643899028217363316815),(1128,1121523865061081256),(1129,1117005963795832910),(1130,1121521666642018461),(1132,132506722082992),(1133,13423141001),(1135,131951059927073),(1137,1121528814205984944),(1138,8523422700980246069390),(1139,1044962122311065646),(1140,14429610126),(1141,132506252411087),(1142,13892968602),(1143,75264524642109967430238414),(1144,6715272446999947296814),(1145,3514721),(1146,1053921485226065969),(1147,436899197003104288),(1148,132506252411081),(1149,1040432681274703918),(1150,1040432123062132782),(1151,3383643),(1152,3416379),(1153,1441278886633414688),(1154,972895731307700371),(1155,1040449725382910154),(1156,78621121822766),(1157,11142887342001365385230),(1158,657604169670803534),(1159,3481903),(1161,8264798949191549976654),(1162,1035951066443358295),(1163,1008884938055467054),(1165,1085496168627437740),(1166,1089971727017304233),(1167,9187564043223428407462),(1169,544999332492279840),(1170,1860035030454779926),(1171,9187564045425672847533),(1172,3383639),(1173,1163291),(1174,1085463729074913426),(1175,58827563466799),(1176,1040432131183337622),(1177,9150593984536427307062),(1178,2892119),(1179,3416445),(1180,544988887333396560),(1181,931005871798895180185370263648),(1182,13892821131),(1183,113811266068650),(1184,14315123807345938333762),(1185,2892079),(1187,824241204979908742),(1188,96217603424395),(1189,113811198787734),(1190,1540340479873966102),(1191,216198623187435534),(1192,1860035030454681622),(1193,1896072624640409638),(1194,1085494517078286505),(1196,68917073707744516361486534),(1197,1044962120432017583),(1198,1040432130981970062),(1199,132502896615563),(1200,1035891143059628115),(1201,71032878224385271357874344),(1202,36574175457913735997833250),(1203,13208413754460270542886),(1204,114363102445713),(1205,8634112177563386011744),(1206,972895731307430035),(1208,16711983288),(1210,3481969),(1211,133055471313042),(1212,15033663581),(1213,131957301846188),(1214,884828),(1215,127007553347719),(1216,321),(1218,70730646913613844569997446),(1220,1040455772025577647),(1221,8892357587949914923153),(1222,8523413693231168536710),(1223,96768433111086),(1224,12282208403),(1225,27649310768),(1226,458800),(1228,8265082711149895884847),(1229,2028448957264014187361744988487686),(1230,896375582583990803756034416682),(1231,1360145914492403726),(1232,132506252443793),(1233,788223402808057895),(1234,114363102060679),(1235,1666398390298755122),(1236,1053938531213361290),(1237,13893034119),(1238,2580783),(1239,517964540790104090),(1240,1080949679992872993),(1241,16643465271),(1242,12765664862997775466522),(1244,614091105974070521880817033358),(1245,828762946549137454),(1246,75264524642111064458494120),(1247,13208332681418425950255),(1248,1121529363693281496),(1249,13892763783),(1250,1950155407419883546),(1251,13872496541113814548536),(1252,927808048926761015),(1253,1666395090623021111),(1254,14429905038),(1255,1630427866859126826),(1256,1360182748199043086),(1258,8412526041763293757582),(1259,3416427),(1260,1085496166949920910),(1261,8634112172072002486443),(1263,1558330689396105298),(1264,74962330121229603585056975),(1265,75264524655621865488376012),(1266,12349530259),(1267,131948911992887),(1270,1040450275608486038),(1271,73148535500378296238399663),(1272,571997215260455925765106925736),(1273,131953073455153),(1274,131951059410991),(1275,1396207697464320022),(1276,1026944424864284817),(1277,121510397894802),(1278,7600761199081552543776),(1279,16175112400),(1280,3758489632),(1282,8486470663288824971398),(1283,927808049665204302),(1284,1657386792460615728),(1286,8486326530506415587462),(1287,1040449725315760270),(1288,123709823836373),(1289,118211594215559),(1290,12765664863547799822362),(1291,114363102052491),(1293,8634112168222034092202),(1295,1026944424662982860),(1296,1026938926433427591),(1297,103367400792108542871592982),(1298,1121521666642092236),(1299,16644513965),(1300,458784),(1301,113813011087495),(1302,133053189243015),(1303,8966158069548157690003),(1304,14161199251),(1305,11208343687),(1306,12282282131),(1307,13872496542762007986201),(1308,136903694032953),(1309,788225053686874250),(1310,126456119541907),(1311,30789479899153),(1312,62129386946608),(1313,129206576603275),(1315,7785554027),(1316,1085492869623087313),(1317,1121529363693240532),(1318,10335953035),(1319,62126165450784),(1320,63779392602162),(1322,136354543091917),(1323,335),(1324,13892968595),(1325,118207634554904),(1326,15101296841),(1327,8634098639829891956874),(1328,1080987070233444441),(1329,3154378769),(1330,4361238061868040971532107659731082),(1331,100615448510488),(1332,1035859254067978279),(1333,1053956675907190982),(1334,594277717488728187212018090124),(1335,1585320401255989280),(1336,963886330949066886),(1337,363),(1339,101167352160403),(1341,1558298803491651613),(1343,15101239504),(1344,136345952141401),(1345,53332421525578),(1346,2028466290842674116885172300431366),(1347,127007620407462),(1348,1121520016703504534),(1349,1121528813870252208),(1350,29319698144468883111936022),(1352,132502963167313),(1353,132505110650929),(1354,124528251687765581851000857),(1355,1085496168627806416),(1356,1040449725517127830),(1357,1558298803491651610),(1358,199027308986435),(1359,53332421509152),(1360,13577312604388730871887),(1361,127006881923177),(1362,1085494518957400233),(1363,136905439715529),(1364,995409880751382726),(1366,1062978720111353899),(1367,931005871429744064899861381174),(1369,114363102478351),(1371,123708951314577),(1372,6107250717),(1373,133055337078985),(1374,132498466873425),(1375,7583563793),(1376,3221463057),(1377,113813011087499),(1378,463919145969901590),(1379,10537320595),(1380,14429839495),(1381,465522895143708307142464802077541291606022),(1382,73450656270314461604733078),(1383,9150598491986493833372),(1384,21476286520),(1385,12987016787981905813536),(1386,69521167655619618109808774),(1387,11878727712),(1388,58830449360938),(1389,8486331036855090659496),(1393,797232803033186448),(1394,1040432681274458250),(1395,14429692051),(1396,13208386729564038815782),(1397,73753367367590581383118937),(1398,8892357563211104788655),(1399,1121530463808970968),(1400,508965588275159088),(1401,12282110087),(1402,118209782104209),(1403,648571678628700176),(1404,111230030895666729744859183),(1405,114906549280872),(1406,544998782736465952),(1407,8486331036855090684078),(1408,1040450275608510671),(1409,1121528814205984976),(1410,6752206471939576045596),(1411,8265105181870374780953),(1412,1121520016770629777),(1414,53332421574688),(1415,9150512881256066572303),(1416,12322906976431257542670),(1417,75263934260707022521090102),(1418,133603012305043),(1419,9187573055923462529205),(1420,16617114724944771795730637837180223498),(1421,59379802308640),(1422,1121523862846480534),(1423,14564352151),(1424,123708816728209),(1425,175925618778137),(1426,75264524655623515829674192),(1427,990895282651758619),(1428,123155771564056),(1429,1058459724167897239),(1430,85771570913305),(1432,127006881423399),(1433,16617195862012035674647215093927985158),(1434,9187564043225576104141),(1435,9187523509180333392056),(1437,1035945575932190859),(1438,1121528812326477993),(1439,4464639043075850993704),(1441,1008885487811043375),(1442,175929981542441),(1443,9187505493132019638479),(1444,1117024661197946937),(1445,74962256262181963698995232),(1446,16617195862012337906097615151594356742),(1447,1711431086494081075),(1448,2028466291749552967052931537059858),(1449,12282085511),(1450,1121528813669064924),(1451,1396193953568972838),(1452,279807395206457740615961870370),(1453,1261591),(1454,221207),(1455,21542895724),(1456,175929981067296),(1458,1085496714625130601),(1460,13355924648408021327919),(1461,113256207982670),(1462,13892763793),(1463,436899197539975197),(1464,833266548525547670),(1466,409871001766641678),(1468,10066550799),(1469,299616854756740847033538379810),(1470,116009685147786),(1472,1711431637659377756),(1473,1010265461218782103974638534688),(1475,1085495067505197165),(1477,777458384895021629723392720936),(1478,103375480398456633684475911),(1479,886401642377635721902182555727),(1480,1116992769656299574),(1482,1630361895557636173),(1483,1053955567737233451),(1484,127008761258150),(1485,3154354193),(1486,124528251687765581783891993),(1487,101167351947411),(1488,1085492869623152852),(1489,1053941280395296874),(1490,819708462119526429),(1491,7708107967586952862389626926022690),(1492,1657386792259280973),(1493,1085492869623152855),(1494,100059182276637),(1497,7181033498),(1498,1117024664621424808),(1499,1666466566462398514),(1500,136347495178269),(1501,1008892084880678937),(1502,8412683685340961161351),(1503,8634112154473641828406),(1504,1089971726278901906),(1505,133056410607751),(1506,16711983320),(1507,544988887064903712),(1508,299615645683329272013247643682),(1509,1026944424058880157),(1510,14429913271),(1512,11745312913),(1513,75264561580636860640370904),(1514,1080987062314065952),(1515,175929981050912),(1516,7583539217),(1517,7895855035226316464160),(1518,9187491977385200500881),(1519,14315123789751940145186),(1520,1026944424931295389),(1521,175925417476121),(1522,14905419600110645796898),(1523,127005942538378),(1524,132502896590993),(1525,511837851423381643970974077561878973153314),(1526,62128917282848),(1528,119311374639250),(1529,8486322025257252274310),(1530,282280555164959807612756787240),(1531,8264848490437457002592),(1532,75264524660127665212891353),(1533,1085463728604979342),(1535,114363102445743),(1536,1117027412326662344),(1537,123709823770769),(1538,936858133631975564),(1542,66498447057536491931697290),(1543,74962256266689967145156752),(1545,1396179110161997846),(1549,12349530247),(1550,8265109701964690702432),(1551,98416425255046),(1554,1053938531213467790),(1555,118207634554970),(1560,1040432681274695830),(1561,788210208669253766),(1562,2029358041783033077782),(1565,6510297121),(1568,12323366350190788861966),(1569,1040455773166624934),(1571,69823804979453883109982342),(1572,544988887333396512),(1574,1062978720112394410),(1577,1396179110161997862),(1580,1044962121573064870),(1582,6774938895399978805198602399047727),(1584,73148498413213370851410063),(1585,8523413693231168536719),(1587,175925014822929),(1589,126454307012635),(1591,1121528813870399654),(1592,172627016982570),(1594,8412728729038245978269),(1595,96217066496016),(1596,968374534997622918),(1597,436899197003104285),(1598,968374534997680271),(1599,1116993322700849286),(1604,127008962691278),(1605,14832705692),(1606,15101141148),(1608,15100256345),(1609,1026944424327389329),(1610,96768768532615),(1612,1080930438539321431),(1613,96768768688143),(1620,9150666047630171045977),(1623,9150242661980829327447),(1624,828762946549137542),(1625,136354474958935),(1626,1080981022584717456),(1627,136354475982937),(1628,963883576465236046),(1632,96768768655499),(1637,10470252679),(1639,8855364996965891448886),(1640,1026944424528707788),(1642,13208337187767973437478),(1643,114912791191690),(1644,9039994568394855858318),(1645,16175112368),(1646,15705333939),(1647,1085468127255666827),(1650,133602945056915),(1652,8412544060559849750675),(1653,11745337483),(1656,828762948495360138),(1657,824254949210833034),(1659,11745280145),(1660,828762948898177171),(1662,657601420891988025),(1665,8671005660219421343883),(1667,100615649910926),(1670,1058442681200779430),(1672,8412728729038313152669),(1673,74962256293718160435437736),(1675,1090003059340124272),(1676,136349911810141),(1678,1116992770998689846),(1680,13872496542763753201720),(1681,1085468127255675049),(1682,103367622207080622914215958),(1683,136903225057464),(1685,1040432681274720431),(1686,1121529363692978356),(1688,1040449723772100783),(1689,1121521114201645228),(1693,1917043),(1695,1053942371987087403),(1696,1008905284121591904),(1697,66498447197157976588845200),(1700,9150620988537844391975),(1701,1085495067438088337),(1705,828762948562706598),(1706,14942313113000029519938),(1709,2434178864865948503441732438204450),(1710,15052993577442286829634),(1711,828762948831068275),(1715,932341891634380939),(1716,10537279627),(1721,1026944424595398801),(1723,113811198754843),(1724,1657386792259280913),(1738,963870386285666455),(1741,1085481321462112361),(1742,175929444204591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2399985 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf425c803d08f9 0x2b2a168c33706ee 0xe641c984bb171a 0xcd40de42e786ee) (w 0x8fc12a82d105ce 0x1acc34986a50d5a 0x1d543a18119076e 0x1d6418387531652)) (q (w 0x1d3c1ee803f02f6 0x26440c5417b8426 0x914213418b95e6 0x2b434986a50d5a) (w 0x36403d8745076e 0x944094812b0e9e 0x2f443a387550e86 0x1b843a741bd9ad2))) (q (q (w 0x1a9425b8251025a 0x1d1403d83b70b5e 0x6f4080810f021a 0x1d4c594818b02f6) (w 0x18c602417b860e 0x332031c3b506ba 0xe3c1988347136a 0x1d3c3a2802d00c6)) (q (w 0x9440968101021a 0xedc3568d690ace 0x2ca40bd874d0102 0x5ee3a88063860e) (w 0x1f820c5c69506f5 0x20ba0dec75d01c2 0x10ac1ee8751089e 0xef407d42138852)))) (q (q (q (w 0x9161de838a81f7 0x135a12ac0d10559 0xf3c17742d18466 0xbde070865485cf) (w 0x300c16e82df094d 0x1974303432d8aae 0xfa1a2c26b066f 0x1c0c5a74115822a)) (q (w 0xd2e08c86610b5e 0xe6c2c682bb10e9 0xd3e08c86dd0a42 0xa4c14c8b590519) (w 0xa363408685057e 0x35a1acc0e102f5 0xda46a180650012 0x82c52040bf817e))) (q (q (w 0xd7e5a8837886b7 0x664119827f1715 0xd9610c8d0c86c3 0x20221b5c5070f1d) (w 0x8ec01f43738f4e 0xde62dd803e8477 0xfa1cdc59f09b1 0x167c1fa43a18b6a)) (q (w 0xeae1f7803e874f 0x292a1dac5cf007d 0x2c5401f43eb8b3e 0xfd62cf8bd287df) (w 0x2a9a1fdc59f1785 0x167c55d440b8b3e 0x10762cf8bc0882f 0x2702210c59f18c1))))) (q (q (q (q (w 0x222401f44358b3e 0x11de2cf8d1688e7 0x336222ac59f08a9 0x167c0b3447b8b3e) (w 0x12162cf89e082cf 0x21a20c8c59f0321 0x167c30f44878b3e 0x2ae2cf80aa8967)) (q (w 0x19ca25bc59f0ec9 0x167c2b544b98b3e 0x12f6566803e8977 0x47a1f9c59f07e5) (w 0x174c01f411f8b3e 0x6000803e89a7 0x28b226cc795007d 0x167c0ab45038b3e))) (q (q (w 0x141e2cf891c82af 0xfa286c59f0bad 0x88401f4519962e 0x146e2cf8d2c8443) (w 0x25da151c2a3007d 0x98401f451d8b3e 0x14be517803e84c3 0xf2a11ec23d007d)) (q (w 0x167c07e43cb8b3e 0x14d62cf881281fb 0x27ba287c59f0a1d 0x228401f45538b3e) (w 0x15ae672803e8acb 0xfa2b6c59f0b71 0x136c01f4047808e 0x136e43389d0807f)))) (q (q (q (w 0x20da2bac8791af1 0x20e438584fd16ca 0x1a6445882eb1136 0x7d46748a650076) (w 0x2ac3e3883502de 0x20cc61883ef04f2 0x245c04880670e62 0x2143cd80e703ca)) (q (w 0x39c09641f58116 0x7d4183841289fb 0xc1a0fac4fd00fe 0x23922bcc12d0102) (w 0x12441bf457f8122 0x12442a182b086ff 0x85c0054543820a 0x70c5f942178436))) (q (q (w 0x130210dc003010a 0x43c4a445838722 0x162602a8b288b0b 0x8cc64980011421) (w 0x80401b82630146 0x32342ab81010dca 0x2f4402580530d8e 0x1dd4358877100fe)) (q (w 0x4cc59682870282 0x98e07780e90b12 0x296c09e86ef001d 0x3a4077826319d6) (w 0x155e09e874484c7 0x22c0428ae718ee 0xc1c59680548b13 0x98c096807f0b12)))))) (q (q (q (q (q (w 0x8044e286ba84c7 0x24fa2c4c615097e 0x24450783c700ae 0xcde19b82688b1b) (w 0x166e06c82330689 0x167e3ea86c30ecd 0x71a2d7c6450fa1 0x14c2aa81d90c72)) (q (w 0x16d63258606838f 0x15540ec81c70391 0x7261448c52838f 0x9820ecc5af0fbd) (w 0x2ba228cc51909ba 0x1a941db45558a2e 0xe8e1d483a28b5f 0xc21d4c63117ed))) (q (q (w 0x1f922dcc7d7174a 0x16e22ddc4830e26 0x10f424185bb08ca 0x4d443b45b98ece) (w 0x126c14a8bc8826b 0x1c4c30e86010bc6 0x10f43e787851a3a 0x1c0c37a87e50ece)) (q (w 0x117c5d087e10232 0x1f6c2dc846500aa 0x126e44787e0852b 0xa543eb843d0269) (w 0x1f5209ac7490ece 0x10f41db86a50772 0x2ca14ac13502aa 0x17544d745b98116)))) (q (q (q (w 0xa5406c87d50922 0x4d609a81550ece 0xa56170836904b1 0x784024809d00c9) (w 0x19608d811d024e 0x26d45a689c30fa1 0x36c03281010496 0x108c213801b01b2)) (q (w 0xedc1ee86a50d5a 0xfdc22f841502aa 0x10f43c287d905b6 0x4d426587d50e92) (w 0x1962d783b88037 0x27606c80ef02aa 0xf8c5208aa30fb9 0x2cc10684b902aa))) (q (q (w 0x4b404580270052 0x1f844fc87270722 0x6c32987d11742 0x1f54125809d0996) (w 0xa5421e81350fb6 0x1f6c52e84cb0036 0x100c30e401b826a 0x6c43888d50fca)) (q (w 0x6e09a843d0fb6 0xad2013cbad0ecd 0x326c059402983b6 0x764448879f0362) (w 0x1a4c2918b7b019a 0xedc43a865b0dba 0x100c3ea834f0232 0x6c21e87cf0f0a))))) (q (q (q (q (w 0x1f841df87d10722 0x1f6c05d87e5079e 0x48a04ec4cb004e 0x27e426584150052) (w 0xa601387db013a 0x2e9c3028b870fc1 0x1f6420182bf0402 0x1c0c3f287cf0f0a)) (q (w 0xcac23581190cda 0x120c5f08871061e 0xa601387db0052 0xa404ec13d0e4d) (w 0x102c28540298e92 0x1f6c6b9809c81b7 0xa60148749004e 0x1f5a04ec3cf0999))) (q (q (w 0xa63a480290282 0x46e3eb81410e91 0x1c9c05d84031329 0x9c3ed8201027a) (w 0x2e9a08ec11b0e92 0x1f84290828d091e 0x1b7438185c91316 0x21d408c865b0cda)) (q (w 0x2ec1aa87e50806 0x1f6409e8727062e 0x9c3ed87cf0f0a 0x46c01482430e92) (w 0x2aba013c11d0faa 0xa608c86f50806 0x147c17184d1114d 0x3343ef87d5032e)))) (q (q (q (w 0x1f6c34c86d10052 0xefc3e887e10036 0xd541c88325079e 0x1f6c6b983170176) (w 0xdf45bc847c8053 0xf7c06c80df150a 0x233c1758ac507b2 0x1a4c3a487850fb2)) (q (w 0x1f741db86ad0d4a 0x7141ed87e081bf 0xd1c55b87d101be 0x1f7c0aa8355047e) (w 0x11bc18787d5019a 0x6c01484cb0906 0xc5c05d8b211ae6 0x100c16040298fb6))) (q (q (w 0x37e08c866d004e 0x10a208dc0cd0f3d 0x4b406c84271666 0x1a9408d806700d2) (w 0x1e143ec83b70d26 0x9640aa824b0022 0x2d1c1a483691626 0x1194512846910e2)) (q (w 0xe440148727087a 0x1f6c3ea80df11aa 0x2e040d687028023 0x120c1c880cd0fbe) (w 0x1f8424e8b130faa 0xc9c2f785bd04e2 0x1f6c46a84c917c2 0x36a008c0df0022))))))) (q (q (q (q (q (q (w 0x37c46a80110036 0x31d426440118fb6 0x1a634388d48053 0x5ea06dcbb90efd) (w 0xf7452840df8282 0x4760df8d668237 0x20ba091c20111c5 0x130209ac77f020a)) (q (w 0x30720d6c67511e6 0x5045dd41d981d2 0xf7417a41db82f6 0x83658687d683c3) (w 0x9c21e87d50036 0x8fe58687d48037 0x1f5a0d2c1a513a9 0x90e01387d10936))) (q (q (w 0xa563eb80e11825 0x1e6a17ac6ed0b1d 0x1cc218bc00f0286 0x1a7c153432595ee) (w 0x2bbc12b89bc864f 0x87610e82190c56 0x27c212bc1d51079 0x3224150829f1a66)) (q (w 0xd262f083b68657 0xf7e45f88ef039d 0x2092235c4911429 0x26cc15f447d80ca) (w 0x12760a087568937 0x3674285c27d1799 0x18cc03d83fc8a3f 0x169409e812d1322)))) (q (q (q (w 0xb6423e8a2901b2 0x5ac0b282df05ba 0x5a43c9875702d2 0x2f1421e816502d6) (w 0x54203dc97104fa 0x2fc1bc805d15e6 0x264426583f101ae 0x5a427984ed02d6)) (q (w 0x24dc2a1405d85be 0x19b4337865f11fe 0x2fe3ba85a50582 0x13144ff81c51091) (w 0x211405f805d0906 0x9f403d82b5019a 0x5a44128bc512e2 0x22f40cb405d82d6))) (q (q (w 0xef41c888031912 0x1e4c27884ef0b2a 0x1ee0b2816b02d2 0xa34265852115f5) (w 0x4644ba89370cda 0x101424785cb0cce 0x71452386990906 0x334422807b1092)) (q (w 0x20943f7879d09c6 0x8bc5f5860080f7 0x220c49b866d091a 0x199c08c871314a2) (w 0xf743f7879d0b1e 0x33ac13e8cf0817f 0xf3c1008225132a 0x2fc424859519b6))))) (q (q (q (q (w 0x115432b87751322 0x1ec1ee84f109de 0x5a43c9805d10a2 0x176412816502d6) (w 0x33c205fc9810a3d 0x1dd413e89910b0a 0x1cd410a8ac1132a 0x3c405f80b319ee)) (q (w 0x16741e78632817f 0x5940b582010412 0x35e27884ef02d2 0x336c100850b1329) (w 0x17602e80bf1092 0x2fe10580d71091 0x5ac13e89710dfd 0x214206bc16902ca))) (q (q (w 0x1ee02e884100f6 0x35c3e18b5d1825 0x1743ed86070cba 0x7e40fd407b80f6) (w 0x2cc03f8bd10c62 0x35c4ca8201017e 0x212203dc07b00ba 0x4f45008533042a)) (q (w 0x35c03d87350eae 0x35c160407b80ba 0x169402e86070cee 0x50c17f405d80f6) (w 0x336c100821f0e6a 0x209203dc05d1066 0x17441984550712 0x2fe0b5816902ca)))) (q (q (q (w 0x23cc3ab81410985 0x10f413e82bf0cea 0xb7c05f83eb12e2 0x2fe02e883309de) (w 0x6e430c8b270ee9 0x21142448c7b066a 0x2fc06688250942 0x27c401805d1066)) (q (w 0xe4410082250782 0x13c4277859519b6 0x5ac0b48165056a 0x143a03dc07b0166) (w 0x2fe189809f81e6 0x20cc5f684891049 0x127403d884900ba 0xb0a02ec05d1066))) (q (q (w 0x1c1c329407b93e6 0x13320b2c05d01af 0x5944d28a71085e 0x3144fd84c682cb) (w 0x3145f8816501e2 0xea0b2c16501e2 0x6244ed416981e2 0x59208ec1fd023a)) (q (w 0x24fa06bc05d01ae 0x4aa08ec091023a 0x3140488c330196 0x2f520b2c0f101da) (w 0xe440b280b30eda 0x35c6b481db01e2 0x5ac1ea83f082d7 0x5ae07880d7018a)))))) (q (q (q (q (q (w 0x1e6c22481410df9 0x3b406b80c514ce 0xe440b5819782d2 0x130c49a842482d7) (w 0xb5c206841883f7 0x8960628b1f07e2 0xe34117c2e30691 0x21c0b483d701b2)) (q (w 0xc8c05442b582d6 0xebc0078081071a 0x56c34d8227032e 0x5940b582b50f36) (w 0x59607680d7018a 0x3a0b5c27d04e9 0xaf415382010152 0xe1421286a70cee))) (q (q (w 0xf5c06c82e30646 0x11241e380b302b6 0x307c0b5814102d2 0x3140768b7d14ce) (w 0x25a451f800e832f 0x5ac1e380b3032e 0x3b45be8a67183e 0xc9c2124197818a)) (q (w 0xe1c04082e3001e 0xf5c06c81970716 0x5a422483c70166 0x299c60f816b0282) (w 0x65e06280ed16fa 0x3c35d8677054d 0x65c1c883c10986 0x2cc224814102d6)))) (q (q (q (w 0xf1c5be8a67183e 0x5940b480ed018a 0xe445ed84c2832f 0x1c9204ac143012a) (w 0x12c404a4227810e 0x24943594095844e 0xf0418383250986 0x36439283d70722)) (q (w 0x21c0b2816901ae 0xe9c1304227832e 0x32c4ad84dd003e 0xc3457581fa8197) (w 0xe442c980cb05c6 0xb5c204840d0db6 0x257c08e89d507e2 0x2540598b2b19be))) (q (q (w 0x35c1eb80d90286 0x21c0b2816901da 0x89c06280f1032e 0x3641a4409580ba) (w 0x16c4171816907ae 0x31407680950f36 0xe9c066409581ae 0x309a08ec0c50197)) (q (w 0x2fcc05941659506 0x65e16d83f082d3 0x3d40cb811d068d 0x76208ec095018a) (w 0x65e21980d70b62 0x65c2d883d702c9 0x47608e84330662 0xb8c219842b02a9))))) (q (q (q (q (w 0x29c20b2c3d701b2 0x65e04a802d0866 0x1e5c1c38391153d 0x65c06280d70f36) (w 0x65c56140d7823a 0x28ac06b41d9823a 0x35e0cb811d03b2 0x35c01381790b35)) (q (w 0x3141e380b3012a 0xcc42408796823b 0xf5c0808125071e 0x33435e4125818a) (w 0x4940958067133e 0x1a94356864b02ca 0x9c0bc83b70c0e 0xf1c059809501ae))) (q (q (w 0x63a06bc11d018a 0x5541eb80d9045e 0xf1c06b867f188e 0x25604a80c502a6) (w 0xd1c06280ef0195 0x234016838f06ba 0xde2016c1d9012a 0xb8204ac0cd09ba)) (q (w 0x1744ac40c580ba 0x35e02e8a1e8197 0x289208ec05d1491 0x174592412580ba) (w 0x3602e800c82cb 0x1a005c05d0015 0x1744f1400780ba 0x65e02e83f4831f)))) (q (q (q (w 0x2eaa0ecc05d08c1 0x1745fc41fb80ba 0x8be02e8a20844f 0x1c8a130c05d1779) (w 0x17464942b580ba 0xb6e02e87aa85b3 0x235216ec05d0cb1 0x17425e42df80ba)) (q (w 0x75e02e81d685c3 0x2f82186c05d1a21 0x1744ea432380ba 0xd1e02e8d72864f) (w 0x1f4a1c3c05d19a1 0x1741dd438980ba 0xe9e02e84308717 0x2cda1ddc05d0821))) (q (q (w 0x17405d43d580ba 0xfc602e8aec8177 0xc7a07fc05d01fd 0x1741e5431f80ba) (w 0xfd602e89bc8797 0x2f2a1fec05d1371 0x17435f440d80ba 0x106602e8b548823)) (q (w 0x2f2212c05d0ad9 0x17433140bd80ba 0x11e02e8046885f 0x15fa138c05d04e1) (w 0x17410b443180ba 0xa602e8028842f 0x692034c05d00d1 0x17410e41a580ba)))))))) (q (q (q (q (q (q (q (w 0x87607083a480bb 0x28a417f84051ab5 0x10a20e2ca47038a 0xd7c1bd43a581ca) (w 0xdee53986a886bf 0xb2c16685bf0e29 0x2cc0dc8ad8880b 0x1d2a22ac2cd0592)) (q (w 0xb44f644618892 0x3a42c6402d9602 0x326c1be447d8862 0xedc56c86930362) (w 0x127616682c9058e 0x15842c88b030ff1 0xddc54e83910132 0x199c34989d706fa))) (q (q (w 0x14f416482c7076e 0x1274100821f0e52 0x1fe41448b568133 0x7ac1c885611606) (w 0xdf41bb8a9d00ce 0x2b64349865d13ae 0xb1c1db86070cce 0x2cc29e82cd0592)) (q (w 0xb204cc7e70132 0x127659a81eb83b2 0x1faa250c0e10e95 0xb2c16481010902) (w 0x26a414389f68963 0x12c44a580f50e96 0x1a9c350865d0d56 0x97404884a105e6)))) (q (q (q (w 0x106c04c84550a7a 0x1d2c0b78c3485e7 0x3641de830718b2 0x2ffc100821f0b26) (w 0xc04117847d0862 0x26422a82f30fd2 0xb041b082c28133 0xb2c16689ca845f)) (q (w 0x26406687f285e7 0xbce17a82f28133 0xb1c1a440998132 0x10c63f4841b8596) (w 0x33222acd770901 0xb2422a42f385e6 0xa1c3a544558596 0xddc55e854688fb))) (q (q (w 0x1b1434886d109f2 0xb24163858f0d32 0x1fcc04c87f1059a 0x50c15e437785e6) (w 0x804303867708fa 0x1fb41e087290b2e 0x13e428a8595077a 0x1584163858f0d8a)) (q (w 0xb3434c86d10a8e 0x2643f882f30fe6 0x2661bb87e70592 0x115207bc0f70e95) (w 0xedc1a486ad01b2 0x16b20a1c2cb058e 0xec406b42f585ea 0xb24495848086ef))))) (q (q (q (q (w 0xdec3f943b18596 0x1fd416682c905e6 0x118421140998132 0x2b62179c58f0d46) (w 0x3343f982cd0592 0x3343f987b70372 0x5d621e817488ab 0x1fa43f5814308a9)) (q (w 0x21c3f344558fce 0x120408088ca88c3 0x153423086d30d5a 0x1fcc11e81b90cd6) (w 0xb2c16682c9019a 0x1f3c4d584550fd6 0x1152230c7e70132 0x11f604c87cf139a))) (q (q (w 0x11f211ec0cd0479 0x1edc11e866b0112 0x2643e789ab08c2 0x1f3a22ac4550fce) (w 0x4ba230c099139a 0x199c06c86ab112a 0xb1c23087e90692 0xd263f582cb0592)) (q (w 0x19c230ca5706f9 0xb2416384550692 0xbc28e84388693 0x107433584559426) (w 0x3c41a4810f021a 0x181a23ec0990f9e 0x11f409444a1858a 0x11f604c87cf01e2)))) (q (q (q (w 0xbce16582c705e5 0x11f63f6847d0fd2 0xd2416582cd05e9 0x9da258c22b05eb) (w 0x1fa407884b10826 0x11f43b4813b05e6 0xbce3f680990f9e 0x11f616482c708c1)) (q (w 0x4b406c80f10861 0x2643e7847d00ce 0x28a407c874a8863 0x106c1db86a50846) (w 0x1f1207cc2cb058e 0x280452788750492 0x1d2c14d82f50e2a 0xb421e84650ff2))) (q (q (w 0x10c43f380f90fd2 0xb3c1658789059a 0x3e627a82f30692 0x1fd428a839106b5) (w 0x119457785ef099a 0x1c542de84050ff2 0xbcc1a482cb059a 0x3c45ee87288493)) (q (w 0x13242128769026e 0x2643e7834908ca 0x3dc21142cf85e6 0xb1c1db841b0d4a) (w 0x9243f480f90596 0x75c48340f78f6e 0x13fc07888c081f3 0xbd42c7822b0d8a)))))) (q (q (q (q (q (w 0x3dc3f882cd058e 0x1fe20ebc0990f9e 0x10f42ee85150bde 0x16f4362842310d6) (w 0xedc38a858f0d4a 0xd2416582cd058e 0x75c3f480f70fe2 0x1fe4202834881ef)) (q (w 0x31bc1bd87f483af 0xb3416487f30736 0x1f3c07b81890692 0x50c2a942498132) (w 0xd2404c87cf0fd2 0x19c1d8414381ee 0x19b434788ff06fa 0x310c16787e71206))) (q (q (w 0x62416482c70286 0x50e04c87cf01ee 0x1f9a167c09101ed 0x257403382cf08c2) (w 0xb2416381430ab2 0x50e07b80990f9e 0x14a448f8d330a35 0x50c3fa8c6f06ca)) (q (w 0x75c1a482490fd6 0x3dc04c87cf0312 0x364232888681ef 0x5bc28a827b0bde) (w 0x16f436284ff10d6 0x1c542c786a50456 0x3dc3f883b705ea 0xd2416582cd058e)))) (q (q (q (w 0x2643e781d705e6 0x14c4150851a8133 0x50e046826081ef 0x1d4a0b0c16112c5) (w 0x4f415341d785ee 0x9862018a4e8493 0x26403980710c11 0xf436f899a80e3)) (q (w 0x2a145ba84790902 0x2641ee844b0882 0x52c35b87a0854f 0xe7c19242c7828a) (w 0x130a164c76d13fa 0x26458c42cb8892 0xb3e67c8d5e859b 0x1002179c1e51419))) (q (q (w 0x186c16182c10332 0x4cc3ae42f58cee 0x16d446342f78ef6 0x20e4530813e8693) (w 0x1a4c1af413f8eba 0x6242b5435b876e 0x22ec4d884be86f7 0x926143824886fb)) (q (w 0x1cec0988287113d 0x6b416041318fc2 0x1c6c3bd41ad8912 0x181c30d823315ce) (w 0x28fa1d8c82b0fc2 0x10443e3873b04fa 0x29640598a3d1532 0x3721d8c75d0762))))) (q (q (q (q (w 0x9ac27f81b3036e 0x161c14582810682 0x4bc059856f00ce 0x2b411580c71296) (w 0x10ec17188550eba 0x226c303865d0fc2 0xeac54c823d0d32 0x2b9c1be40dd8762)) (q (w 0x14944318a891072 0x1d7406e80950b7a 0x1acc3f084d9087a 0xeac54c823d0232) (w 0x229433040dd8762 0x1dec0828b230503 0x2644145c1190cda 0x216a1bec82b0eba))) (q (q (w 0xa1c59143ab8a86 0x4c406683aa8763 0x186c38181bd16da 0x1dec1db86ad0c0e) (w 0x20ac06e881b0232 0x376563875d06fa 0xaf405982011185 0x159c39d88df0492)) (q (w 0x1d74143826902de 0x46433680c101b2 0x39c3f086070cba 0x42454d40dd81ba) (w 0xb9417682cd150a 0x1f242e8825b07b2 0x211c3d4883914c2 0x46435988090eba)))) (q (q (q (w 0x206c1db86ad0d4a 0xb8c59888ac8213 0xa3c29385e9043a 0x42405d8863089e) (w 0x1bd406e875d015a 0x1a94303865d0232 0x2b9c40d882b076e 0x6ec31a899c8213)) (q (w 0x216c1cb82cd1282 0xb941ec80cd06b6 0xee42148427158a 0x1a9440488470f52) (w 0x20ac34c86d1076e 0xe4416f41318132 0x113c221886306b6 0x4fc09580670262))) (q (q (w 0x206c0de81090e76 0x211c3d480ad15ce 0x374404882b0eba 0x1f8206ec25d021a) (w 0xa2a06ec0dd1322 0x20ac06e875d01ce 0x46433683b08213 0x1f8406e877b0eba)) (q (w 0x26430740dd8212 0x4c604c86108213 0x250209fc0990cf9 0x26434041bb8132) (w 0x92604c8608837b 0x224a12dc099174d 0x26400a428b8132 0xa3e04c8d54802b))))))) (q (q (q (q (q (q (w 0x342172c0991ab9 0x26414e40d18132 0xbb604c8452853b 0x5c21adc09912c9) (w 0x2641d141718132 0x74e04c81d286fb 0xd421cbc0991705 0x26406143518132)) (q (w 0x95604c82548187 0xa32126c0990499 0x9c420c40998132 0xb428e8a9884e3) (w 0xe8e4368a28851b 0x1f7a1d5c5070451 0x1621dcc7e10dce 0x2ca02cc1bf03ba))) (q (q (w 0x8240b943d99352 0x10160c4891e82e7 0x452208c31f0995 0x143a08ac0e7047a) (w 0x9ca012c0cd004a 0x9ce16082af04fa 0x7f413c81a7064d 0x2dc40c38278864f)) (q (w 0x940018a3b064e 0xaba012c0ed030e 0x2032193c2ad0086 0x28cc1e3441b9392) (w 0x109611986248847 0x149a061c0c305fd 0x2802218c75d115a 0x764577445384fa)))) (q (q (q (w 0x55c069446186ce 0x93c61840d38a52 0x93e34281bc82af 0x11e61008be511f5) (w 0x2ca203c4070165 0x8ac04a447d92b6 0xea657383a88963 0x117e22f830d04b1)) (q (w 0x34220bc4170645 0xabc3de81b3036e 0x225ec6070c36 0x156c1a24417882e) (w 0x45e08b877a868b 0x10ea1a4c349106d 0x1ce2261c4390a3a 0x4f4395872f0c86))) (q (q (w 0x1540fd80b313ea 0xc1c00080670116 0x3bc31889c3025a 0x12e4096408b8202) (w 0x22c09444b981de 0x22e25c80ef019a 0x7f40ff81a70711 0x7f621e802c81df)) (q (w 0x1e5a25cc3a903b5 0x22c573814100c6 0x76c6b484b903b6 0x29c0d4803680c7) (w 0x18c18340378146 0xa420b84c880c7 0x117a014c23701ae 0xcc38c810f00c2))))) (q (q (q (q (w 0x22c24f8ae7099e 0x152019c237070e 0x2b9c045800f027a 0x6a60fd8a6c80c3) (w 0x1240d4849f0051 0x184087893d019e 0xa603182370066 0x132a019cbe90165)) (q (w 0x4cc2e140618002 0x11942658483061a 0x18602a84cd00c2 0x118c06b8363006d) (w 0x20455b84cd0116 0xd1c3c8406180c2 0x57c0ae815b0266 0x25b20d4c8e90116))) (q (q (w 0x157c5d1434781d2 0x1a6c105897b116e 0x53c0af815d02b6 0x1fc059834702a6) (w 0x22c16c81a900ce 0x35c02a83cf0722 0x1841df83c519ae 0x9a030c02900c6)) (q (w 0x6a60048af504c6 0x2652131c20b125d 0xa1c3bd83478416 0x1541e780270266) (w 0x2cc0048af51ad2 0x18c01480610352 0x35c02f80368013 0x1d404584cd08c6)))) (q (q (q (w 0x18c01480610012 0xa60fb80b28013 0x2ca02fc5bf0c01 0x16042f24061843e) (w 0x5e4143833680c7 0x4b433f80d914b6 0xf1c0408c470166 0x22e31881530f0e)) (q (w 0x35e096839514b5 0xce452d83f30199 0x241a081b90d7a 0x19c06b41a98cfe) (w 0x1ae206bcae70352 0x56c0ae83f516c2 0x19b43d9869b02be 0x2405980d70232))) (q (q (w 0x2b9c6b4808b0f0e 0x9a2045c5050c62 0xae406c865d1346 0x9440968607050e) (w 0x1e1c0a7808b00fe 0x18c457383a91ad2 0x254c2c7408b8a0a 0x97c15640d78506)) (q (w 0x1c430682470366 0xaec142827f02e2 0x2a8c43a414f8c96 0x2a4443a415b82de) (w 0x11456c41718dfa 0x86405940438086 0x6a60388bde808b 0x20d20fbc13f08f1)))))) (q (q (q (q (q (w 0xf8c3ee421987c6 0x29ba128c7d10faa 0x13dc41a42838f46 0x78431b824c8573) (w 0x1bf435284af0622 0x6ea0f0c3b70062 0x124c1cc80b50d2e 0x1bf435186910dbe)) (q (w 0x6ee2c786990062 0x2ca126c0650b55 0x47c6894311967a 0x73629481cc823f) (w 0x8ba10cc2191041 0x199c48081190cda 0x51c0a281f2845f 0xcde1ee865683e7))) (q (q (w 0x30c2003c0071319 0x1a243f0436381de 0xe1e3e887670fbe 0x1e143ef81c50fc1) (w 0x17341a843958fb2 0x2b4c2ff880c8733 0xf1610182f48753 0x105e17f81b90c0e)) (q (w 0x117e26b81310d81 0xd8e0c4815706c5 0x11a231c29b1645 0xa6c57e44798826) (w 0x127e41787511502 0x1461de80f900a1 0x29aa07cc1fd0075 0x16844ae41fd9552)))) (q (q (q (w 0x23c4c481530112 0x5bc033899e8113 0x178a257c513071a 0x80428a82c3110a) (w 0x12e62df85990b2a 0x220c1618a930bc5 0x180438687090cee 0x12e62df84b90ac2)) (q (w 0x226180852f0111 0x20ac4108a81111d 0xebc2ec44c58ffa 0xb401d44c7842a) (w 0xdda267c43d088e 0x4821bbc02d0602 0x130226bc7d71266 0xe5a24bc393092e))) (q (q (w 0x125c148861305da 0x234c15281208523 0x2ca090c80d1012 0xea4431411f823e) (w 0x10cc25d42ed8bfe 0x257402b89a8872f 0x139c2748aa08753 0x6241678cb08867)) (q (w 0x80c0dc82f4859f 0x51436a87a8892f 0xff61fe80b2828b 0x20541e2c3c505fd) (w 0x4a26cc607108e 0x2ca271cb490512 0x122c02d44ed8a1e 0x114e229827880b7))))) (q (q (q (q (w 0x13be05985a103fd 0xfdc22b8b9505a5 0xe2c37e8bc70946 0x127a169c36f0722) (w 0x2d7c160438b9892 0x7fc05944578ac2 0x127e13e82c083ff 0x22e413c823b01dd)) (q (w 0x2ca079c0f3030e 0x19ec122408f811e 0x1802278c3bd13b2 0x20ba274c4eb09d2) (w 0xd3a279c8591446 0xd3e004803b0896 0x18e14985cb00c5 0x2a2c315805d0e21))) (q (q (w 0x14a418e854511de 0x141e4c089028897 0x17d211cc29f0471 0x142e52382c10a2a) (w 0x71c2cc450f8e0a 0x76428684368a3b 0x34a230c36708c2 0xb0c160820104fa)) (q (w 0xe5e1cb851281a7 0x2aa0e7c467039d 0x115c47140ab8542 0x17413e85bd08af) (w 0x17600d862b15de 0x51c0a587af0f49 0x143619c875c88cf 0x87c1e684730441)))) (q (q (q (w 0x150c3b5421f8a52 0x281c4064221900e 0x1aac4808220879b 0x29741e94221926e) (w 0x11d441b44738996 0x1f8469f87ae88eb 0x117a289cbbf0fbe 0x20c1b8414b8296)) (q (w 0xf344e340838782 0x2024402880d0836 0x88611087fc86e3 0x7f418f83850f05) (w 0x3e20fec8eb0996 0xedc47980310bfe 0x29642118c2481f3 0x14c048c8ed0122))) (q (q (w 0xf1a1c2c8ed1436 0x2a3220dca590436 0x10cc020442381b2 0x10fc1ce8ad305d6) (w 0x32dc4474041888a 0x147e56a812888bf 0x1f52290c5430ef5 0x6ea291cccf153e)) (q (w 0x2e4412141bb961a 0x10f4016887a8487 0x135626a85ac8a4b 0x180a16bc2d707d5) (w 0x1c0c24c88770ca2 0x1b0c3a844998232 0x150c397452f8e82 0x149465b45318e3e))))))))) (q (q (q (q (q (q (q (q (w 0x87427b88748a4b 0x149c3ad44f78a4e 0x20418f453390be 0x20ba18fc3bf1806) (w 0x145c21843bf8d86 0xc3447c83228a87 0x3fc21741fb83f6 0x54c21640ff877a)) (q (w 0x70e0e180b2861b 0x2ca0e0c1c10165 0x6240594187830e 0x21604280b28313) (w 0x2ca03fc07f0165 0x1b6c05941bf837e 0x10be0f28710885b 0x2ca2a2c6170165))) (q (q (w 0x794440454792aa 0x156661980b28a9b 0x2ca210c1e50841 0xb74059455f925a) (w 0x15b663b80b285bb 0x2ca2b7c64f0165 0x252c059457f9982 0x161e67980b28b03)) (q (w 0x2ca2c6c1e50f01 0x2ffc0594591992a 0x165e4ae80b28b2b 0x2ca2cdccf70165) (w 0x34c405945a1930a 0x16ae6a980b28b4b 0x6422d6c1e515b5 0x79457f419183ca)))) (q (q (q (w 0x16c60f28a3c8b5f 0x2ca2dacd230165 0x129405945bb8c72 0x170666f80b2894b) (w 0x8203bc0770165 0x7940cf402183ca 0x1f603e80b2833f 0x2ca2e1c1e515c5)) (q (w 0x232405941838306 0x173e5e880b28b8b 0x2ca075c1e501d5 0x257c05945d18d8e) (w 0x175647680b28ba7 0x2ca2ebc9310165 0x58c05941938326 0x17666b380b282c7))) (q (q (w 0x2ca1d3c3a70165 0x2cac05945dd9a56 0xd360f2834c8bbf 0x2ca1f8c3f10165) (w 0x2fec05945538aa6 0x178e52f80b28bc3 0x2ca2f2cceb0165 0x11c0594195832a)) (q (w 0xd961b280b2808f 0x2ca26dc1e509b5 0x694059431b8636 0x16262c480b2834b) (w 0x2ca03dc1e500f5 0x86c05941e5842e 0x7d60fa80b2842f 0x2ca10dc3c70165))))) (q (q (q (q (w 0x309405943c78b0a 0x5860b080b28b0b 0x2ca1bdc37b0165 0x101405943ab8756) (w 0x16602c80b2880b 0x2ca0e6c1cd0165 0x191c05940ef81de 0x55e0ab80b28bdf)) (q (w 0x2ca012c0250165 0x2b2405940bf817e 0x20e04180b28beb 0x2ca23cc4790165) (w 0xea405940ab8156 0xd8e1b180b28753 0x2ca167c2cf0165 0x106c05940918122))) (q (q (w 0x87e10f80b28837 0x2ca1c2c3850165 0x27c05940898112 0x17602e80b2813f) (w 0xea059c0f30165 0x8c01a40f38012 0x21c68140238152 0x1e3138006806b)) (q (w 0x2a6082834b0199 0x10f4224802d02a9 0x874171815a8697 0x1a940aa88190a4e) (w 0x1d6c303865d076e 0x1f5424880a882b7 0x4b2054c0110ece 0x19b415e82010b22)))) (q (q (q (w 0x6cc10281ec843b 0x145c30380d70c96 0x46410e40d782f2 0x52c19d41ed8b72) (w 0x163c32e86c501c6 0x6c426f414b8c0e 0x8761448a28840b 0x10a40a082b910e9)) (q (w 0x3640bd88a304d2 0x3cc00488af025a 0x1a94303865d0512 0x314c06b42b9876e) (w 0x20c441a88390ab6 0x197415c80df0f32 0x3cc29e825d0c0e 0x87206bc21d0512))) (q (q (w 0x172c04c42b981be 0xd3c5d485c90133 0x20e43ff88791276 0x1c0c15c87991062) (w 0x46433686dd0dea 0x35e06b821d04ba 0x18ba0a7c0e3029d 0xcee41e81190cda)) (q (w 0x19c1a040d781ae 0x49e08082ab024e 0x36407282ab897a 0x19740bc88cd04d2) (w 0xa244ca82070c0e 0x19e449c80b48683 0x66c5f283150632 0x172c10183410f42)))))) (q (q (q (q (q (w 0x265435284e70b92 0xedc43a861d0cb6 0x25a205ac289088e 0x22cc0fc83c1005e) (w 0x18403f85cf0ffe 0x76c4518ac50066 0x3cc0048359060e 0x20c441a8341106a)) (q (w 0x35c10e80f30572 0x81c15540d78676 0x265413280d901ca 0xaae303865d04d2) (w 0x10420e8c1d10c79 0x129a15cc3bd115e 0xef42658a7f06da 0x13ac5d480988633))) (q (q (w 0x150c40f8d210882 0x1bd436e866d0512 0x1a9421881190e06 0x163c36282c7076e) (w 0x46410089928133 0x22bc20d812d0b22 0x26219dc28904ba 0x3cc1b88431069e)) (q (w 0x1a9408c86f5043a 0x4fa04cc33b076e 0x96c0ac848d091e 0xafc031834f0422) (w 0x21544138805168a 0x1c0c04c87a1107e 0xcec08c866d0dea 0x13da031c289043a)))) (q (q (q (w 0x181c32e874d079a 0x1c7204cc3b70d4a 0xe441e78103012e 0x149c15f820105de) (w 0x1a4c352809905d6 0x3cc08c83b70cda 0x2f204cc2890572 0x1cdc3bb89a100c2)) (q (w 0x2643ac813d0266 0x18e06b821d00c6 0x8cc609841f134d 0x1bb4303865d02ce) (w 0x27d44ca40998b1e 0x52c6ce8808827f 0xc7c09387bd036e 0x9a406c80e5027e))) (q (q (w 0x19b406b817904ca 0x264303865d0232 0x3cc031853d0512 0x367442a4099843a) (w 0x46433682890132 0x5e40e4409980c6 0x56603186070cba 0x35c04c8ad101f5)) (q (w 0x20041a041678512 0x49c3de81b70296 0x364072815902ce 0x19b432e826504d2) (w 0x14f40bc81190c0e 0xa24031821d01e6 0xbbc1e78736824f 0x26540a5c2010412))))) (q (q (q (q (w 0x2640318289024e 0x164435c406381ae 0x1cfc2cd85cf0182 0x85c24d8201042a) (w 0x464336886304ba 0x9ac16889be8133 0x18d412480e5002e 0x6dc079824701c6)) (q (w 0x1b543d98d9d03e2 0x1b1404c8d490416 0x163c336864b0cba 0x14f412e81190c0e) (w 0x218c42c884f0f62 0x974057401780c6 0x40c04b873e8133 0x8041778391079e))) (q (q (w 0x19b4349849b01e6 0xae44068119076e 0x18c42c80d70132 0x8041734103802e) (w 0x56617f847f024f 0x56407989b30555 0x40c6a481190cda 0x18c42c884f04ba)) (q (w 0xc8200bc0d7002e 0x18e2fb85f3176e 0x35e27584e50b51 0x38e07180e50491) (w 0x162a081c14f18a5 0xd8419382ad03a2 0x14f43b1828504fe 0x53e119861b0722)))) (q (q (q (w 0x8ba031c46500c5 0x163c37680d70a7a 0x35c11741598466 0x14320b3c58f0dda) (w 0xc1a0dbc1590f66 0x7263e181010b9e 0xf8426a41d1836e 0x184c30682490d82)) (q (w 0x9fc0bc817703e3 0x2d6c32a826b050a 0xc9c0a381b30202 0x8cc06b86250f86) (w 0x163c32e861b0dda 0x6dc07981d10c0e 0x8cc0b341d18a7a 0xb7c0a788de82cf))) (q (q (w 0x173c11b414f8176 0x53c108c7c30202 0x163c36e86ed01ae 0x56411981190c0e) (w 0x8be0e88017029f 0x2d6c32a8a6904d5 0x197411987c30202 0x30a117c22f0c0e)) (q (w 0x8bc06640c38202 0x9262b08aac845f 0x42a12dc32d046d 0x2c32132c8210932) (w 0x1c0c336848902ea 0x99446281758232 0x183413586290162 0x1f0c193814703ce))))))) (q (q (q (q (q (q (w 0x80c103827d04fe 0x59c17f82c10c4a 0x14f412e823301ae 0x186c32e81190cda) (w 0x5c2c786ed0c0e 0x5820b3c0cd0163 0x1840414161808a 0x9244be4083860e)) (q (w 0xf7411986251506 0x59c61d848901e6 0x1f0c5ae83448493 0x59c04182330492) (w 0x20e066825d045e 0x59e4d28ccb0395 0x14ba07fc00901fd 0x1c0c30d86ad0672))) (q (q (w 0x1a408c8607076e 0x5c117808301fe 0xa1c14a4083819a 0x181c32e80df02f6) (w 0x3fe0ac80f304ba 0x38c1354295819a 0x156c08140e3848e 0x9243cc88310ffe)) (q (w 0x197412e80b101e6 0x20c14a86070c36 0x127c03140b1819a 0x163c37681190cda) (w 0x51c0f380e280c7 0xbfc31282c1064e 0x8cc06b806302aa 0x192c32e861b0dda)))) (q (q (q (w 0x464303858f0cda 0x20c00b825d02b2 0x9c410880cd0162 0x18e11780170162) (w 0x31ac5ad817904d5 0x40411986070cba 0x2c403182710f86 0x5e0668017045e)) (q (w 0x173a031c0f5078d 0x2411b859b1b2a 0x4a42f7820e8107 0x2c62f280d901c2) (w 0x652070c5410edd 0x1952071c67715a2 0x20f205cc2330172 0x464336821d0c5e))) (q (q (w 0x3940bb826a81eb 0x5660d981f08207 0xa720cac9b30171 0x28a43818445087e) (w 0x4645868a9f05fe 0x6560ca80cc8367 0xab4193814702b1 0x35c05c827f050a)) (q (w 0x197430d86ed0206 0x8cc07986070b1e 0x40e24486e881af 0x34e08c866d01a5) (w 0x5660e88195002e 0x13d429e80d701fd 0x106207fc159002e 0x5662948227086a))))) (q (q (q (q (w 0x3fc0db8195002e 0x6540a780fe836f 0x5c27a853d01ae 0x65407f8159036e) (w 0x1de200bc0cd002e 0x1cda06bc75b0762 0x6e421240ff957e 0x56603f8306829f)) (q (w 0x5120cac0171a75 0xd740f54145828e 0x16120a3c8af0602 0xb020dbc0d913ee) (w 0x97408c866d09c6 0x6dc09541d1802e 0x79e00b8159025a 0x974303865d09c6))) (q (q (w 0x218a0f5c1d1002e 0x2be205ac263016a 0x3cc05a883910f2 0x46436e81d108ea) (w 0x7aa05ac01703d6 0x74400b847504c6 0x42418a83a483e3 0x8c459f819b0086)) (q (w 0x80c1038bb317ca 0x31c4312868b0bce 0x211c4318ca9125e 0x6e4079800903e2) (w 0x186c37a83b70d4a 0x13d40a2825d09c6 0x74423a8119016a 0x7ac00b86070c96)))) (q (q (q (w 0x2d41318838816b 0x5c0e8847503d6 0x119c0e2875a816b 0x46438184e90bb6) (w 0x5c0ca83390eba 0x8b40eb4109816a 0x20e4280839904fe 0x11d406f87991062)) (q (w 0x5dc13440df81e6 0x2d42ed80de82ef 0x2d60848017032a 0x71206fc5e50121) (w 0x13a43ad875d0e86 0x5c08c87030672 0x4260ca81d10bb6 0x1de20cdc7b310b5))) (q (q (w 0x1caa0e8c739026e 0x1dda0ebc7370de6 0x75c09b876b0de6 0x1fc0db413781e6) (w 0x181c32e859b0b9e 0x120c1ad41b7802e 0x29546078473061e 0x6dc11b80df09d2)) (q (w 0x9742718009016a 0x464381801308ce 0x237a009c0170212 0x9742718013036e) (w 0x2c42009c109002e 0x1d541a84097812e 0xaec13f828701ae 0x176c05a80bb036e)))))) (q (q (q (q (q (w 0x119c08c866d0026 0xafa06fc109002e 0x8b42e641d791ea 0x75c15f86550ac6) (w 0x1c0c27484670cda 0x28243ad41d78232 0xe440eb82bb050e 0x37c11b80b105be)) (q (w 0x65400985db016a 0x42407981190dba 0x279c0db4013802e 0x4e084801311be) (w 0x3940bb40df868e 0x5b402180d101cb 0x80c1038bdf0c6a 0x31c431283411766))) (q (q (w 0x216c40a8863125e 0x97427180df108e 0x51430d865d032a 0x42407986070c96) (w 0x1d6a068c013002e 0x82c06f8287125e 0xbda06fc013002e 0x216c49789f50176)) (q (w 0x42400980d101be 0x1602009c017016a 0x25a205ac8af0b0a 0x2046a583c10046) (w 0x97c038899e8047 0xbfc2e38bdf0462 0x1c613f86070c96 0x64a022c0450aed)))) (q (q (q (w 0x1d42068c3110a3a 0x3d419c875302ea 0xef4379874c81bf 0x1d643ad87510722) (w 0x1d8402a80d102aa 0x2d8419c82ff0402 0x19b4009825d01be 0x552068c0170232)) (q (w 0x95c417808b0366 0x11fc41e87b11022 0x19b412e84e916c2 0x181c30d81190e06) (w 0x1d4a07ac0d1002e 0x18a401e826502ea 0x8c412f8bdf133e 0x1d6c5d985c70292))) (q (q (w 0x1c0c27486070c96 0x9fc13e82ff0672 0xf608c866d0582 0x42641b81751051) (w 0x34400b803d01e9 0x14c419685a6807b 0x171c0a4807104e2 0xb04633875b1766)) (q (w 0xf404c84e90672 0x1c0c336801301a2 0x1ab4303861b0232 0x79a01ec017076e) (w 0x5e415540719366 0x6c40b440d181e6 0x4042c2802b0562 0x9740ac812b025a))))) (q (q (q (q (w 0xf400b86070c36 0x2b64228810a8057 0x5b409d80230086 0x18d431488350e6e) (w 0x5241188bdf01a2 0x2ecc10082bb0412 0x13a4497862518e2 0x4c23a802b0372)) (q (w 0x186c08c8703032a 0xf400480170c0e 0x201c17585328047 0xae15c80f310a6) (w 0x3d61e7806105dd 0x195460084090961 0xf2405e80b10992 0x38205ec2ef023a))) (q (q (w 0x100c05e410b826e 0x97417783910216 0xac15c80f30012 0xae07a83b70d4a) (w 0x19b401582010935 0x8c00b81950232 0x20a015c013007a 0xac01e825d04e2)) (q (w 0x217a015c0130046 0xaaa041c8430682 0x20c45582bb09d2 0x24ba041c0f302f2) (w 0x1c0c04188530296 0x4c303864b0232 0xac011803d002e 0x2f613880d68107)))) (q (q (q (w 0x13a463582bb01a1 0x9c405e8bb3125e 0x464381866d0026 0x8c0158083002e) (w 0x9740ad4023807a 0x382015c2890012 0x5c1108531012e 0xde408685e2807b)) (q (w 0x1024115816f181a 0x19541348c01082a 0xc8c03180b10992 0xf0c08e802b007a) (w 0x97407a82ef0722 0x1a4c30d87030cce 0x3cc00483b70d5a 0xafc10082b9065e))) (q (q (w 0xa2407181190cda 0x181c04c865d00e2 0xf601180170026 0xf407a82670e7d) (w 0x4c303865d00e2 0x39412a403d8132 0x1b04021c16d0086 0x2ecc27481490c26)) (q (w 0x18946388203040e 0xa240dc80b9125e 0x464381802309ea 0x3cc303861b0cba) (w 0x26400b8475007a 0x2ecc31a804280c7 0x2f7c15d8203040e 0x1fec4978c71029e)))))))) (q (q (q (q (q (q (q (w 0x11d4031884f0f62 0x186c32e802309ea 0x26407980170c0e 0x6a41af4043807a) (w 0x171c3978c71016e 0x1c841fb81b91766 0xf3c08e802b0e56 0x82417780fb0722)) (q (w 0xa2415f84e90402 0x186c08c87030cda 0x3cc1db86930c0e 0x8c021803d0132) (w 0x1cfa015c013002e 0x80410482ef079e 0x10c015885f125e 0xae0098017007a))) (q (q (w 0x4a01ec1cd043d 0x10e015802301a6 0xc0c1b340638392 0x1b2c1ed83b5018a) (w 0x5c514827d0c56 0x18c01180130056 0x2401e830680e3 0x8c12e806300e2)) (q (w 0x24ba01ec02b0026 0x5fc2b088e30402 0x37c23a866713ae 0x97401e819f09a2) (w 0xac01180170026 0xa8c181891a807b 0xac29480170086 0x10e01e80130046)))) (q (q (q (w 0xf2c2b283bd0639 0x10c004841902ca 0xac294803d065e 0x4e0098023002e) (w 0x5e39c813d0eb5 0x8e0a9814d18dd 0x1f5c3ea848917d9 0x4b2015c0130fc2)) (q (w 0x10e2ef803d915e 0xb4c2ca40638056 0x13e4393801d05c6 0x2efc26385550a2e) (w 0x1f5c3f287dd0fbe 0x46400987d90fc2 0x199c4eb858f0d8a 0xb8c277401d80c6))) (q (q (w 0x21e42aa84f902de 0x20d441e896b106e 0x7404783131072 0x18c2c786c5115e) (w 0x228c43a401d819a 0xf43a980f10536 0xc4c41c883d10f2 0x7600e802b011e)) (q (w 0xb40aa8c490fa9 0x4c3eb87e50036 0x1c62ef8362807b 0x20e00e88af007a) (w 0x1f843f2840309ad 0x20c1cd811f090a 0x1f52041c01d0026 0x1f5c3f284cf041a))))) (q (q (q (q (w 0x175204bc013003a 0x25c0c480998b0a 0x7404180cd115e 0x20e2ef812c803b) (w 0xbfa04bc0630709 0x22bc4e640b191ea 0x15c18185d88173 0x2e402bc60b0b42)) (q (w 0x25c4d58063115e 0x25e59d85ba80c7 0x26ac06680b90b42 0xe2414f82ce8173) (w 0x2ac2cb88b30386 0xd2c3a440bd8312 0x14f43ea84890516 0x3463c284f506de))) (q (q (w 0x143c5f1849306f9 0x19b43a48bed05fe 0x6c06887df0232 0x1e143ec87e10fae) (w 0x740a3803b0026 0x2f404c40d180c6 0x22bc06889ab0312 0xee2068c01d00c6)) (q (w 0x4c3f08727075e 0x35e2ed839481a7 0x4c00e80d1019a 0x37e4578098803b) (w 0x74070c189019a 0x20a00ec06301a2 0x74013806382b2 0x25c04840838026)))) (q (q (q (w 0x7404180918012 0x18c0ac80988107 0x7401380830312 0x4c054401d8026) (w 0x20e0218063803a 0x20c69d4097870a 0x86c1708a168133 0x22bc02b823d01e2)) (q (w 0x7404b808f0132 0x15e04180910106 0x124423882051635 0x1f7c3ea8563020a) (w 0x1f84008876700c6 0x1c2031c01d0026 0x1c60318057115e 0x684047c3a10bb9))) (q (q (w 0x15bc1d582290356 0xf6445983a9037e 0x62403888af03fe 0x7602b801d00c6) (w 0x9c0c4808301bd 0x760098057003a 0x4c3f28b911119 0x58c0d240578912)) (q (w 0x7424480570f9a 0x15e009801b115e 0x9140b3855d02d1 0x15c3eb83bd0022) (w 0x22bc06687d502c2 0x33202bc01d0026 0x15c009801d00ba 0xef41aa84b880c7)))))) (q (q (q (q (q (w 0x33400d803d005a 0x7402b80630fca 0x2e4437e402d8026 0xb60168384807b) (w 0xa0a02bc1750fa9 0x1f943eb84cf0806 0xcc408340638026 0xef400882450ece)) (q (w 0x1f5c081806280e3 0xb445787d500e2 0x312016c01d0026 0x18e0e781d9120a) (w 0x1c669d80430059 0x10b2041c02d0172 0xf6204bc57f0b26 0x25e5cc8097115e))) (q (q (w 0x32dc15e89510cd9 0x13c06c820105c6 0x2d445984ef07b2 0x22401d88af03fe) (w 0x11c13e8189019a 0xb400e808300e2 0x3bc1c181de809f 0x10146378d3308fa)) (q (w 0x1c4023804f0a52 0x7401680830312 0x11e1de8410805b 0xb401380430121) (w 0x25c473404f8026 0x13c0c480430736 0xb40138009003a 0x384027401d8026)))) (q (q (q (w 0x74009802d004e 0xb63d987e0803b 0x10e00e8013004e 0x232c17980c70a99) (w 0x19c400e404f81e2 0x10c027803509fa 0x1c60218b53003a 0x7403880810699)) (q (w 0x26ac63f4071819a 0x1c400480350b62 0x1f82021c01d0086 0x74009802704c2) (w 0x20ac692875c80e3 0x1a9409680d90f66 0x1c4027803b076e 0x1ecc4314083803a))) (q (q (w 0x66a041c01d0106 0x19c04089f5118e 0x181c32580430106 0x26ac0384083803a) (w 0x8ac29d40838106 0x3c446582f30202 0x19c040809a8113 0x4c3d984d88123)) (q (w 0x740418043012f 0x1af429f8ab68107 0x26609680e7002e 0x21c0e889910d79) (w 0x26641b80990102 0xc1c3cd8d690ee1 0x4ac0808bb28137 0x7418980990153))))) (q (q (q (q (w 0x24402180710106 0x181c32583130132 0x7402180710106 0x12fa021c0711356) (w 0x122c082857103a6 0x23cc31687bf0582 0x1c608c866d076e 0x1bf41c88a950e91)) (q (w 0x20e08c87e51722 0x10c04180470fad 0x20423f40838026 0x7408c866d0106) (w 0x2d6038877e8107 0x213c3d8882f0ee6 0xd5a00fc139003e 0x17c38982990406))) (q (q (w 0x15f416082c317ae 0x17e3cc883d0a7a 0x1c0c336801d019a 0x20c021801f0232) (w 0xb1205cc043008e 0x7c04140d18412 0x82407382c481bf 0x1d12070c7310f36)) (q (w 0x7ec4c8803b173a 0x28a414d852e81c7 0xedc35680e301cb 0x3341de861b0e06) (w 0x20404380df01c2 0x181c08c80b900ce 0xbc400e80830086 0x46433680b90102)))) (q (q (q (w 0x15a417a40b9803a 0x182c198854b0f72 0x20d441881b90112 0x199c4eb8607106e) (w 0x10c00984f101bf 0x7404180b9003e 0x41e5a1834881c3 0xa6c23186fb0e3d)) (q (w 0x7ba085c1190cda 0x47e3fd873f0412 0x47c071810b1215 0x2040438107077a) (w 0x192c00f80e100ce 0x20c02181190c0e 0x50a05cc01d0172 0x103466540e181da))) (q (q (w 0x1d82071c2fb077a 0x23cc1c88bc70596 0xbc139410b876e 0x72c080808d071a) (w 0x46433680b901da 0x23604186070c36 0x234085899905fd 0x38c070803b003a)) (q (w 0x2e404180ed0396 0x26443bf40838086 0x23609c813b0d72 0x26ac3cd80e70af1) (w 0x265467e86b88173 0x3ec10083191322 0xd44d5808d0172 0x20c01380090086))))))) (q (q (q (w 0x2cec09540e18026 0xef40fe40e3810e 0x26ac071808d0172 0x20c004802701c2) (w 0x273a021c0130086 0xc0448384af0662 0x133c11f40838372 0x1f5c00987e50086)) (q (w 0x28c4146408d8026 0x38602180f11532 0xea071c99118fd 0x42e04680e10716) (w 0x42c2df8b070ea5 0xe02095c08d01c2 0x149414541378d5a 0x20bc3d8883d03aa))) (q (q (w 0xdbc070803b0256 0x10c046853d09ea 0x232c01d40e1819a 0x149408f81e100ce) (w 0x1dfc32587730ace 0x1ec441780710c0e 0x741b7810b109e 0x10c1fd80e109ea)) (w 0x10b811a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510464962674),(3,69823362217048873356296358),(4,1761313),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,123707273224246),(9,55),(10,282282671486129416313340551202),(11,128652524994593),(13,119309226369078),(14,1695790),(15,9150620989088540139552),(16,126455045496879),(17,9187564043220945027206),(18,129204898291758),(19,12214255649),(20,792727004046802990),(21,131956429209632),(22,1080963969751310368),(24,53332488683552),(25,132502560841774),(26,1058472370632253579),(27,7674746334312771190918),(29,1753174),(30,9150404769023802130464),(31,71032915262005098922950770),(32,4103816289599820338179000673535831432927764512),(33,16644882639),(34,9187564032779745599534),(35,132506252337294),(39,69521167552029678780702767),(40,8892389116449130209487),(42,15101255704),(43,1121496369283383328),(44,61057284817148273964965934),(45,436899196600401949),(46,616566985867966638719077040160),(47,63144820784947778434625480429851238432),(48,132503030603822),(49,75264524570040276482154611),(50,517963990832963606),(52,136904298848413),(53,1121528813870096564),(54,12322888955985366491143),(56,3689785713935826288669),(59,1058442679187234862),(60,1085496716705276043),(61,1441283831817953312),(62,1040428280677720110),(63,9731956782),(65,896359870865360373866455457839),(66,9597706286),(68,69521167552029678780637231),(69,123159732002961),(70,1117015866783219744),(71,8523418180336577560622),(72,11142914398240189014063),(73,8634085146072768577583),(74,1099004767009914994),(75,1080992561080164384),(76,70729798223734728676868129),(77,8264798944241196998684),(78,132506252411025),(79,968374534259236910),(84,9530335279),(85,1121496923871535150),(87,16644489248),(88,1053921485226065952),(89,7932924188501302198318),(90,614065412020182577873229725728),(92,8265073690759320567841),(93,136904298438801),(94,616565172479241735223718600750),(95,614090803521196142539758641198),(97,5718941076141293961245),(98,14228750536),(101,8301989710653403234502),(102,1925234),(103,10537255051),(104,130872972157180370634285070),(105,8855491097758612070432),(106,66498779238543056822231180),(107,75264487762108422723911712),(109,136349911810081),(110,16107331696),(111,318542515286649531840898665628459136835616),(112,1117021915238228000),(113,1116993323439046790),(114,114860719424504831629221920),(117,8486470661088258187311),(119,833264898251276334),(121,704545),(122,132506251829294),(123,9187518980838674210931),(124,8523328073703642333216),(125,132506252337328),(126,8634112118189758013490),(127,1035907086716551200),(129,9187564043217656307744),(131,8634085111983881183246),(132,1121524965108957216),(133,9150593980683640381472),(138,1035946124077326450),(139,1117024659453141020),(140,413),(141,522480784801194034),(142,132506252378321),(143,91283050019886548323262478),(144,9150666037726714380320),(145,1121528814205984817),(146,136904298930380),(147,132506251829297),(152,1841990940500246534),(154,136349911810075),(155,1562849686078095386),(159,131951059468335),(162,166042362306595),(166,91819019944070),(168,98416089710726),(169,124804368777350),(171,1040432131384459310),(174,95117554827398),(175,99515601338502),(180,8486322022506594091054),(181,100617260679225),(184,72844274430684240670031904),(185,1360130521329647633),(186,136895707963424),(189,15032655896),(190,57491443542417847953778846112267059206),(192,100616656707630),(193,616563963332200838486138626094),(195,100616522227758),(196,127005875298350),(197,1945599024791339022),(199,9187564044874642219212),(200,69520023853918001791131695),(203,9187564043225978830963),(205,1080992560543293472),(206,14832050291),(209,128649974784093),(214,436899197003169824),(215,15637487750),(221,282280555681621783307287576608),(222,1837523629186318408),(223,95119232557102),(224,129204227498030),(225,129204093018158),(226,36271980955053269495070752),(227,1941675),(237,15033663521),(239,1121528813870252205),(241,1121528813870096557),(242,810745249437671470),(246,74220793348128),(249,166029410197518),(250,1008906931710722094),(251,38385190794772798360790299043072188450),(252,94018781536390),(253,132506252402845),(265,12618689902352678830102),(267,1058472368484212782),(268,69521499287152939036762191),(273,1121528812259319953),(274,9187559539076125843607),(283,10470162465),(284,1121514516997644435),(285,100617462112370),(288,25841274978329),(289,74962256262181967859818550),(293,819741454247182390),(294,103371644007129451894333462),(295,279804675123381625397363220514),(296,69520835506117905887191094),(300,990908476791406732),(301,123708950937633),(312,136905372737693),(320,100615380738074),(325,156547503123621811077211596800599508926496),(327,1824012831176761416),(328,58488060295680909584238072413102014489),(338,113257818472505),(339,31608697296444705490859237808514012121835503763462),(346,98968060395688),(347,1548444),(354,130872972157180921396854798),(355,1612415116274950179),(356,4543789651820224060597919485124640),(357,12986944724889504055321),(358,2028456387322359838346022978994186),(363,1121523865061236851),(364,123709286916241),(365,132505379938511),(366,810744701494034478),(367,136904298856605),(370,1837523630058872904),(372,128653330300961),(374,871584749913088770774127009824),(375,132506252345520),(377,8486326530504804843567),(379,131951865233441),(382,1121523315238314134),(383,393248),(385,1450016),(386,508963937799495697),(387,15033565217),(390,9150666051473898553478),(393,9150666050926625734753),(395,8264798949741574537249),(397,824250549150687278),(401,123709890822301),(402,1008885487341592592),(404,6494010598407284031622),(405,75264155630656302309892268),(406,123708950937745),(407,1085496168560730313),(411,544998782938046493),(414,9150593985088197378198),(419,7583760431),(422,131951059394592),(425,1080987069696835665),(433,1040432129304018990),(434,1085496714423746606),(435,1121528813870227632),(437,62265066808017147323080719),(441,8855364976076176875535),(442,12987624833858474352672),(443,1058472921126330575),(445,1040432129102463022),(447,481935193209544730),(448,1927641255895105562),(451,594281948618308287027233603616),(459,69823804979456082200281203),(461,15705333875),(464,15235178610),(465,131949516423200),(467,8633900484195738026030),(468,70730683757549201344544814),(470,1117015863359905820),(474,136905641074802),(475,428),(477,1085495068377948360),(479,114860719424555409096990749),(482,130870426281322066645172256),(483,86321730248750),(485,9187564043225978699891),(486,1117005963258945614),(488,8265136755452319170704),(490,1121523865665241272),(492,1053933581800390702),(495,75264524642109967228846195),(497,4243215057748501389391),(498,175929980878873),(499,10469720097),(500,15975709130776402853935),(501,1121523865061326963),(502,1121528812863414441),(503,101167351881842),(504,1085466478256726062),(505,69521167655616869062197363),(506,9187564043223227007144),(508,9150292205975515480184),(509,127005875036275),(510,74962293209700666021363758),(512,777460802746683379178566664232),(513,16644489273),(514,9187564043223428407342),(515,1058441029919817774),(517,136903225057395),(518,123709018407069),(519,7859263338288086687922),(521,1515552),(523,4206339588945112064032),(524,136905372737756),(526,824250001341431923),(528,69519986811792373293408303),(529,45640528755167152331866144),(531,1540279456911474710),(533,1540278906820018198),(535,833263249386504239),(537,1657386792058101839),(549,75264524642109967228846224),(553,824250001340629024),(554,7932852135306049151091),(555,75264524642082472860254240),(558,1008923428546789520),(559,74961665921284479885369376),(560,616566985868115293249096302707),(561,175929980854297),(565,12765664862997775097882),(567,1117016417009008840),(571,1080930438875078768),(572,8892371075654891192352),(573,9039733359064497897587),(576,1558295504352788506),(579,1117015863360118880),(587,1072090532355051956420804468768),(588,1121497468794830877),(590,1121528813870309583),(592,6752183897313234911246),(593,53332488618016),(594,968374535534501934),(596,100949106403997718168084494),(597,6774919088359350094986369808326673),(598,12987052816778052313120),(601,1040432681274646643),(603,846820507706404471567714803734),(604,8892267458778668662816),(605,950360137830416499),(608,1585320401323032608),(609,968382781603332211),(610,9150666047629633994784),(615,1040445321497026649),(617,8338887703498350567538),(621,11142482000992471924750),(622,15705358563),(624,136355079839911),(628,3113061),(630,824241204241522734),(633,846825948758058984129268670486),(640,1080992568462647392),(641,100616455118963),(642,118209782194321),(643,127005874855968),(644,4464621025927287398432),(645,96723253020558690433703968),(647,96723253020558690433499168),(649,72544183289032224123830319),(652,9187564044872695849074),(653,1121523862913581171),(654,132505111232683),(655,8486470661086043594886),(656,940939013525921902316537864283),(657,8855364996965891227680),(658,1117015866782564441),(661,1228815),(664,114860719424504833172660240),(666,203424013377637),(667,8855486620552029077654),(668,74962293200719305290121384),(671,13624287371),(674,129203757473838),(675,1085494517078237230),(678,69519986811792372689428527),(681,69823804974949733793423406),(683,657601420891267089),(684,657603620183785518),(687,1085462629093359662),(691,13892796561),(693,100616455217266),(694,80273945772048),(698,911198830801367131686362013713),(701,131957301805228),(703,96768164454446),(705,1585381974309830688),(706,1053933582672838702),(707,824241754467287086),(708,42920445679049182672060442),(710,9187564044321865908271),(711,420),(715,1040432130646196270),(717,10067517486),(719,114860719424519127629193270),(722,1040449723772100654),(723,113260167282715),(725,828762948562632750),(726,8486331036855090610223),(727,8486331036855090683951),(728,126456119320623),(729,9187564045424129581225),(730,1085468126920122414),(731,123616834501696630471016480),(732,9597673518),(736,1085468126852767790),(737,797231153564221487),(738,8597218666330316947502),(743,10335952942),(744,96767426256942),(745,132502762119214),(747,1040432131183132718),(750,1040432681274720302),(752,1085458779393343534),(753,8634098634880747388974),(754,10537230382),(759,10067435566),(762,14429511726),(766,544757697290793402271590924428),(771,432),(781,3547451),(785,206716307021912),(786,409642),(787,124806650757288),(789,1121528813870317752),(797,113809990795403),(800,216198623455870990),(804,32342123342444149682331662),(805,3547439),(806,282280554095039643588122443794),(815,3383611),(816,409626),(819,416),(820,208915330392156),(824,8855094756801476157472),(827,3547457),(831,1035908187906162790),(840,3481935),(841,3514703),(844,424),(845,1080944184179867760),(850,3514711),(854,3514715),(856,702641815480746012),(858,34155733468823776454246414),(860,1116972981198831736),(862,1053922586415644778),(865,14021083914121373245469),(866,3449191),(869,1121530463808970936),(870,2974017),(872,3481963),(881,508966136889933872),(884,9187564043217656315936),(886,3449203),(889,3948067152569081397327),(892,100953275899619970961244239),(893,30789479956497),(894,53332220182560),(901,517972787932479526),(903,8855144300796162654320),(918,69521130482871455388450832),(930,80273610948632),(950,963856088674467872),(963,819735405792378934),(967,927821796849270862),(971,80273610948698),(973,1008886590141939808),(985,7583686688),(989,26391433527334),(990,344090),(992,1085496168627699915),(995,116010826260627),(1021,1117021358501781547),(1031,1693489813695397978),(1032,11585672299650516713519),(1034,1080992560945946667),(1035,1035945570160394329),(1078,131949516423225),(1079,196819561537571),(1081,103371643597287042329468950),(1082,66527433523256),(1084,9150621011627119288416),(1087,111229809129352856005836879),(1093,3383599),(1095,508960090113040416),(1099,96768432914478),(1101,3481959),(1106,100615380738099),(1110,8855473096552094556231),(1112,4169428079254035374094),(1113,96768164479022),(1114,126451958202425),(1115,4169446089802174029838),(1117,1080949679992873053),(1123,1360145914559586318),(1125,118209782169742),(1128,1121523865061081256),(1132,132506722082992),(1133,13423141001),(1135,131951059927073),(1139,1044962122311065646),(1141,132506252411087),(1144,6715272446999947296814),(1145,3514721),(1147,436899197003104288),(1150,1040432123062132782),(1151,3383643),(1152,3416379),(1153,1441278886633414688),(1154,972895731307700371),(1156,78621121822766),(1158,657604169670803534),(1159,3481903),(1161,8264798949191549976654),(1162,1035951066443358295),(1169,544999332492279840),(1171,9187564045425672847533),(1172,3383639),(1179,3416445),(1182,13892821131),(1185,2892079),(1187,824241204979908742),(1190,1540340479873966102),(1191,216198623187435534),(1200,1035891143059628115),(1203,13208413754460270542886),(1204,114363102445713),(1205,8634112177563386011744),(1210,3481969),(1212,15033663581),(1213,131957301846188),(1215,127007553347719),(1216,321),(1222,8523413693231168536710),(1223,96768433111086),(1224,12282208403),(1226,458800),(1228,8265082711149895884847),(1232,132506252443793),(1237,13893034119),(1238,2580783),(1239,517964540790104090),(1245,828762946549137454),(1259,3416427),(1263,1558330689396105298),(1266,12349530259),(1274,131951059410991),(1280,3758489632),(1282,8486470663288824971398),(1287,1040449725315760270),(1291,114363102052491),(1297,103367400792108542871592982),(1299,16644513965),(1300,458784),(1306,12282282131),(1307,13872496542762007986201),(1308,136903694032953),(1312,62129386946608),(1313,129206576603275),(1318,10335953035),(1319,62126165450784),(1322,136354543091917),(1328,1080987070233444441),(1329,3154378769),(1339,101167352160403),(1341,1558298803491651613),(1343,15101239504),(1344,136345952141401),(1347,127007620407462),(1349,1121528813870252208),(1354,124528251687765581851000857),(1355,1085496168627806416),(1359,53332421509152),(1362,1085494518957400233),(1369,114363102478351),(1372,6107250717),(1375,7583563793),(1378,463919145969901590),(1383,9150598491986493833372),(1385,12987016787981905813536),(1387,11878727712),(1394,1040432681274458250),(1396,13208386729564038815782),(1399,1121530463808970968),(1400,508965588275159088),(1401,12282110087),(1402,118209782104209),(1409,1121528814205984976),(1410,6752206471939576045596),(1412,1121520016770629777),(1414,53332421574688),(1415,9150512881256066572303),(1422,1121523862846480534),(1425,175925618778137),(1445,74962256262181963698995232),(1460,13355924648408021327919),(1461,113256207982670),(1462,13892763793),(1463,436899197539975197),(1477,777458384895021629723392720936),(1479,886401642377635721902182555727),(1482,1630361895557636173),(1483,1053955567737233451),(1485,3154354193),(1487,101167351947411),(1497,7181033498),(1498,1117024664621424808),(1503,8634112154473641828406),(1507,544988887064903712),(1514,1080987062314065952),(1515,175929981050912),(1516,7583539217),(1521,175925417476121),(1522,14905419600110645796898),(1523,127005942538378),(1526,62128917282848),(1530,282280555164959807612756787240),(1549,12349530247),(1568,12323366350190788861966),(1574,1062978720112394410),(1582,6774938895399978805198602399047727),(1585,8523413693231168536719),(1587,175925014822929),(1589,126454307012635),(1591,1121528813870399654),(1596,968374534997622918),(1598,968374534997680271),(1599,1116993322700849286),(1605,14832705692),(1606,15101141148),(1608,15100256345),(1612,1080930438539321431),(1623,9150242661980829327447),(1624,828762946549137542),(1625,136354474958935),(1626,1080981022584717456),(1628,963883576465236046),(1639,8855364996965891448886),(1642,13208337187767973437478),(1646,15705333939),(1667,100615649910926),(1676,136349911810141),(1682,103367622207080622914215958),(1683,136903225057464),(1689,1121521114201645228),(1693,1917043),(1696,1008905284121591904),(1716,10537279627),(1724,1657386792259280913),(1741,1085481321462112361),(1742,175929444204591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2399985 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x21d439882011b35 0x1d4c14d86fb1402 0x20f43d988390a4a 0x10c27a801d0216) (w 0x4ae0d180f88217 0x285c1c680d91299 0x20c01d80e3010e 0x275c4bc839112fe)) (q (w 0x3e437e86a50c96 0x4ac1db86070cce 0x10c070801d099e 0x105c41b4083811a) (w 0x181a046c0131062 0x213c3fd80e3878a 0x74009808d0106 0xbba041c10b01c2))) (q (q (w 0x23617f83bd0402 0x7400987b30fc2 0x113c49140e18106 0x1ecc23b875d0536) (w 0x20c00e83770076 0xcdc3a040f98086 0x113c25c410b8ea2 0xec63f89910216)) (q (w 0x3e41de80511486 0x10c070808307f6 0x38669d8051819a 0x14404bc0970039) (w 0x146041808d01c2 0x1dfc09a813708d5 0x290c35c80e71322 0x3341de83fb105e)))) (q (q (q (w 0xddc01d87b310c6 0x1f940218083003a 0x20ba070c01300a2 0xbe4206877f1572) (w 0x19c08f40f9877a 0xef407c838d12d2 0x181c3d9864b10c6 0x7402880e10ff6)) (q (w 0xc32028c0830086 0x20e4d58991127a 0x76c4c8893d18fd 0x4cc08540e19356) (w 0x20c066811701e6 0x10c0098051004e 0x4d468c89ae81f3 0x3cc04180f9105e))) (q (q (w 0x1440098027019a 0x289c21740838086 0x3ec521808117ce 0x7404183bd008e) (w 0x144009802701c2 0x24405440838086 0x26ac303864b0132 0x20c00e80e1096a)) (q (w 0x2660288013004e 0x31fc2708d3b0ad5 0x29fc04380cb0776 0x23ac023832f0996) (w 0x3840418099077a 0x10c02880271356 0x2acc32040438026 0xd9c1d982010f82))))) (q (q (q (q (w 0x208c24b40478a52 0x204027803480a3 0xbfc06e89f50d36 0xac4d5801d0f66) (w 0x7400985128057 0x20ac5308b0c8107 0x66c04880890f66 0x743038bd50c96)) (q (w 0xae01580831356 0x4c0164083819a 0x25a044c01d005b 0x293a015c02b0106) (w 0x20e572869b04fa 0x20ac2448a610515 0x283c01d87b30f52 0xdbc0418343010e))) (q (q (w 0x2f544d5853d09ea 0xae0158089003a 0x9f40338b9f1a0d 0x82c041ca4f058a) (w 0xac07380dd0c0e 0xae0668089003a 0x27d2043c7b30039 0x24617f877b1ad2)) (q (w 0x21c41588151572 0xac04489ab0ce2 0x20c303402b803a 0x37400e820b01ce) (w 0x1f5a015c0890056 0x15e021801300ae 0x16cc2cc85c31899 0x18c19f85730766)))) (q (q (q (w 0x3c4027854d0102 0x3344d5801d093a 0x88c0c8404f8086 0x82413e872f14ee) (w 0x5d417f8a290f2e 0x33402780351356 0x74021802b00ae 0x4bc171842280c7)) (q (w 0x290c087838f0722 0xdbc48687970686 0x25e43a884491322 0x26ac03186e90206) (w 0xac02b804f0076 0x159c39840638086 0xbfc1798209018e 0x26ac01a879b01ce))) (q (q (w 0x36431d8770806b 0x23fc49b842b0d86 0x19b4337865f1252 0xe3c39882e318ce) (w 0x244c3cd834300f2 0x35203cc3dd06de 0x24dc3618771021a 0x19bc1e5865f11fe)) (q (w 0x102c16d81dd0cda 0x9f40ef89270582 0x1ac07b851b1a82 0x14a403c80e7163a) (w 0xec0318821006a 0xac00e80cd009e 0xd602180571356 0x14417f404f9a76)))))) (q (q (q (q (q (w 0x4c303810902ea 0x10c0278035003a 0x19c0408106809f 0x15c4d5801301be) (w 0x14601a801d009e 0x15e10089991515 0xe6c637816f0f75 0x9f41da86ca80c7)) (q (w 0x18c0238015031e 0x6e402884f500ae 0xd40278799106e 0x10c00e80130056) (w 0x1a4196807a8057 0xac00e81190cda 0x234015401d8086 0x2c142b3401d803a))) (q (q (w 0x24f418b80b916da 0x26ac0ed81131322 0xac034825a8057 0x10c00e8013004e) (w 0x740098242803b 0xb8c35a81208057 0x10dc21d80dd087a 0xd8c25d841d00ce)) (q (w 0x7405f80f10312 0x117c00e8120806b 0xf62021c02b006a 0xc4c00181870b72) (w 0x11e00e839b0aa6 0x151434d886d03d9 0x10c43180dd0636 0xae0158035008e)))) (q (q (q (w 0xd6009801d0a45 0x4c069808b070d 0xb5c1854043803a 0x7437e843d0872) (w 0xac055853701e2 0x11e01a80f1013e 0x1ad410088f71211 0x70421e82e3131e)) (q (w 0x19c15a84370876 0x2f42eb81570976 0xac05580470312 0x11e01a80f1013e) (w 0x141446580c30ed5 0xd4c3c6880100fe 0xd400e8047073a 0x2a7c0208914808f))) (q (q (w 0x1b7435986fd1972 0x1061db86930232 0x741ce8b6b17d9 0x13c4818040809f) (w 0xec00e81190cda 0x11e01a853d008e 0x1bf421e84130bed 0x324465807f06a6)) (q (w 0x2ac502853707e6 0x3c404f801d0056 0x17b421b4051806a 0x6242d288e7072e) (w 0xac01a80f100a2 0x1bf2015c0470736 0xac027801d1972 0x2bc42db82e480a3))))) (q (q (q (q (w 0x2b4c21984450082 0x1441ce82c7111e 0x163c35986dd0d8a 0xac01d85530232) (w 0xd400e80470736 0x10740c483f28057 0x11e00e809f01e2 0x26ec04281c3112d)) (q (w 0xb04028c20104fa 0x2b1202bc0dd05fe 0x1074031c0d914c2 0x15c42d870b02de) (w 0x215445681190cda 0x11c01d801d1012 0x1a601a802b01ba 0x154c34d85450735))) (q (q (w 0x11c034818907f6 0x7401a802b01ba 0x1f5c0fa80468057 0xa6c2f440358026) (w 0x20f443c8cb30ea6 0x4c3eb890300d3 0xec08c86f50cda 0x1ae0158839006a)) (q (w 0x9f439880771375 0xbfc1608201042a 0x10f4285407783ea 0x5bc20e80d9158a) (w 0xbac4b5870b09f2 0x19b400e87ff106a 0x1f5c2c786c50232 0x154a03cc8370026)))) (q (q (q (w 0x7d403b80790736 0xec08c866d00d6 0xac3eb8839006a 0x2902015c01d0026) (w 0x6c1058a4f1472 0xac66785090fca 0xd600987e1003a 0x62a035c01d172d)) (q (w 0x1ecc0154079858a 0x107422a831280f7 0xd4078807b01ba 0x31f44fa82c48103) (w 0x1dea041c0f100ce 0x232c08784c500e2 0x2041fd869b0106 0x37442387a9006a))) (q (q (w 0x74015807b0c0e 0x9f414981f68103 0x1dec51482ff092a 0x2bcc34d83131ad2) (w 0x2f1c17683530726 0x1acc25680810076 0x1ea401a88630232 0x7440480dd108e)) (q (w 0x11542a6408180f6 0x374078841d0056 0x160a041c03500f6 0x12c1c080a511e6) (w 0x141446588bb0202 0x37410089f518fa 0xdcc03c408781e2 0x5f203cc80906a6))))))) (q (q (q (q (q (q (w 0x2dbc03986ad08b2 0x22ec080894f0702 0x31f428288cb0ef6 0x1d7446d808700f2) (w 0x1a6c41584c305c6 0x5bc04183fb05fa 0x1ea401580f1083a 0x7440480dd108e)) (q (w 0x1ce01a808100f6 0x1cec0318af30a99 0x202406e88550956 0x7401d83b70d26) (w 0x20ac038809080c7 0x1cc03183fb0d36 0x1ec3d4884701ba 0xac5ea802b006a))) (q (q (w 0xac06680428057 0x31e42dc80b2806b 0x13c2518979078e 0xac01a811501e2) (w 0xf5c4ef84a48087 0x18e0788a05128e 0xd8c2dc8085128d 0x3c4021837b00e7)) (q (w 0x71201ac02b006a 0x1f7c5e387d90f0a 0x740098ccf019a 0x10e01a803b0056) (w 0x26ec13d823b01dd 0x140c380ed0b72 0xac02183130006 0x2d2c44782a4800b)))) (q (q (q (w 0xe8463140799402 0x1ee0c483630bae 0x32cc2bf820100f1 0xdec03d80ed18fe) (w 0xec00e80050312 0x160158043006a 0x61c2dc829f01dd 0x143a03cc67f1376)) (q (w 0x19b437e8041087a 0x7401d8119009e 0x23a020c035000a 0x2142cb81bf1a66) (w 0x1cc076898d0bc6 0x1040c4837b019a 0x7401a8043000a 0x218a002c7b30056))) (q (q (w 0x10600280358746 0x1f84303867700ad 0x18a021c013000a 0x1acc4dd88ff0006) (w 0x12240d684c104fa 0x40409b8a7a8007 0x1fc28288cb0ef6 0x20ac19a800306a6)) (q (w 0xe40480dd01e2 0xec4568a610375 0x1f8440488470006 0x216c00e802b0026) (w 0x1772001c0050086 0x165c0df832b19ba 0x3c434d898d010a 0xc0c4807301da))))) (q (q (q (q (w 0x37400e80410086 0xe00980050fc2 0xd4c4fa83730c91 0xcd402d877b0a0a) (w 0x334415885b102a 0x7440480130fc2 0x27d41b984a08083 0xc00e80130fc2)) (q (w 0x2bcc3874043800a 0x205419a805b0ef6 0x10c41580cd10b6 0x7440480dd0056) (w 0xc00980050fc2 0xb2c4a181728087 0x13e40483530e76 0x1dec415833500b5))) (q (q (w 0x216c40a804f1ad2 0x3b434d875d019a 0xc020803b0086 0x143f080dd1012) (w 0xe015801d0026 0x14143b884630ea5 0x15d403487310076 0x4644ba86770dea)) (q (w 0x1f5c41e86990c0e 0x1600e87ff0026 0x71433b8077106d 0x176c3cc88310c0e) (w 0x4c3eb802b000a 0x2f52020c0031072 0x10602080438006 0x140416186cd0a91)))) (q (q (q (w 0x13442cb82010362 0x2634042857f106e 0x3b4078879b007e 0x741bd818900e6) (w 0xac00980030fae 0x1c7a001c0430082 0x1545008b23042a 0xfcc3e3899104fa)) (q (w 0x27c0788a050b36 0x181c33b80af0006 0x2b4007402b803a 0x640b782a70a8a) (w 0xbac51183e312ce 0xbfc10a872b0e5e 0x1ab43528691004a 0x226c28b886f076e))) (q (q (w 0x2afc39540198d32 0x2e3c43f4025803a 0x7428b8019004a 0x6634c889b12ea) (w 0x1cfc01fc52b1161 0x166c00e8019101a 0x85445a8a008033 0x166c00c88590e6e)) (q (w 0x1ff41e684b68033 0x13cc40b88728083 0x364109804105d6 0xac01d85350032) (w 0xedc2c786a50dda 0x1a6a00cc0af003a 0x3742bf88b30b72 0xac10084528057)))))) (q (q (q (q (q (w 0xec64c83e28087 0x2154431882b008e 0x2bc00c80dd1012 0x442cf4019803a) (w 0x186c08c87030026 0x13e1db86ad0c0e 0x1563cb8a230f1d 0x15402583030651)) (q (w 0x3b407380f10076 0x166c2e7807f01b2 0x2ac00e83b70d4a 0x14dc1f5405b8032) (w 0x119402380f1120a 0x36401f40638156 0x1a607684ec807f 0x1543c7803f001d))) (q (q (w 0xb02007c9910bca 0x1cbc38f81050502 0x9f423d85f0807f 0x35e450080670a2a) (w 0x19b401f82151162 0x15601281190dba 0x288c3b78bd90e5d 0x3c012805501b2)) (q (w 0x16c031803b00d2 0x741db86a5009e 0xfa00cc0030032 0x3c44c8859b157e) (w 0x19dc00987dd008e 0xccc12740258c0e 0x2f8c221844d05fe 0x4043ac84270902)))) (q (q (q (w 0x1e842cd85cf01b2 0x19dc00e8805107e 0xedc35686a50c0e 0x9401d896101fe) (w 0x20aa00cc019104e 0x5bc02180d91446 0x15c456885b0e16 0xedc336803b0d4a)) (q (w 0x202442a8119008e 0x4c00c87e101ba 0x3b42f74019803a 0x26442f28c7f004b) (w 0xb0c1008896807f 0x1fc073811100a6 0x181c33b859b0b9e 0x8542984043807e))) (q (q (w 0x186c33b80b10586 0x1ab408c87030c0e 0xfc021804f876e 0x10e0578019019a) (w 0x120433081b517e9 0xcd40828ab90526 0x218c42d82c30332 0x28a442388091056)) (q (w 0x4c01f80430ef6 0xedc35686070cee 0x64057801d019a 0x33400980d68087) (w 0x26ea021c0430032 0x1564c885e50826 0x323405088db0051 0x2142e7804b00a6))))) (q (q (q (q (w 0x20ac290885a8053 0xfbc4dd8029009e 0xbfc514820104fa 0x6400180cd00aa) (w 0x1c0c303861b0086 0x661db86ad0232 0x1e3c33f86f30075 0x9435e8c790f2e)) (q (w 0x26442f282df0722 0x7940144043803a 0x13e01680188053 0x14e00c87b30069) (w 0x130c1f9802f0839 0xbe00e80f101d6 0x7a40258c41014d 0x2ae452680750402))) (q (q (w 0x20ac3bd869b05fe 0xec3d9880910aa 0x2ec57985b115ea 0x1a4402780190006) (w 0xd3400e80530d32 0x2bc28380198032 0x17442ac4035806a 0x173c03f807d0182)) (q (w 0x80410a87270b36 0x6400987e105fe 0x15640a98c62809f 0x744c885e5008e) (w 0x13a029c1890a06 0x8a202ac0190a0e 0x16141d480590b9e 0x1a6c0c180850a8a)))) (q (q (q (w 0xac03980ed01e2 0x13c0c4805501ba 0x64001801d006a 0xaa016c02d0057) (w 0x118c3ae404f8f66 0xca202acd690ef6 0x205402580cd0966 0x9f403a8a4d0402)) (q (w 0x20ac34d82ff1572 0x2ec579877b1452 0xd402780dd069a 0x64001802b005a) (w 0x2bcc18980048007 0x661838002800b 0xc0098027000a 0x25ec16a8036800b))) (q (q (w 0x70c0258c4d0af6 0x2bcc20385870a7e 0xae03f85cf0b36 0x24dc08b86c307cd) (w 0xedc33386ad1202 0x4c0018027007e 0x9bc20784d2805b 0xa46468585018a)) (q (w 0xadc157822b14aa 0x31fc01686671202 0x40401584dd007e 0x166c2e7807f01ce) (w 0x9c57980050012 0x282002c0130006 0x8ac2d782750042 0x19b46ce866104fa)))))))) (q (q (q (q (q (q (q (w 0x293402581010232 0x2bcc2d88c7f00ea 0x140098003004e 0x1d6c14d82be800b) (w 0xfc11b402190be 0xc01380050053 0x145c182402b8026 0xa6c3ac871d0e9a)) (q (w 0x1a443368c5d057e 0x7407986990232 0xac00289f50006 0x26446b48c7e800b) (w 0x161c2a285848057 0x166c2e7818900fe 0x4cc08583be805b 0x1ab44808937022e))) (q (q (w 0x3cc06683b70cce 0xc0138af30056 0xfa401040358026 0x181c4ca866d04fa) (w 0xd410580218232 0xc0138005005a 0x6600c80358026 0x265413e84b31769)) (q (w 0x1a9410982e30a22 0xc01380f3076e 0x36426d816f0026 0x43c067812900ce) (w 0x243c11b899118fe 0xa44fa83fb0d32 0x4c01380050032 0x82002c0350006)))) (q (q (q (w 0xa44fa8005019a 0x4c0018027006a 0x1a6c4c08054800b 0x9c06e886315e6) (w 0xc46f80130006 0x50404d4005800a 0x5ec0ed81131322 0x4c013830715e6)) (q (w 0x19464889ae8033 0x40406c83e70053 0x32c403a8a4d025a 0x6405d80f313ca) (w 0x4c013800515e6 0x79419440358006 0x1fc07381110096 0xa7c1a3859b0b9e))) (q (q (w 0x2ec01a827d0542 0x9c0028af30032 0x28a01ac0030026 0x17cc0d7846905b2) (w 0x323401b404f8be2 0x12c02783b505b2 0x27946588075149a 0x2c2201bcaf30176)) (q (w 0x252025c3b50bd6 0x442027c22504da 0x4a4096804d0b62 0xdc025804f0b36) (w 0x9c17b8009006a 0x1400c80bb0026 0x36401440358006 0x1d4526812d0202))))) (q (q (q (q (w 0xf9c13e8be70053 0x3cc08c866d1b3a 0x2ec0098027005a 0x54174404b8032) (w 0x3674336888b028a 0x33401b827d0416 0xd427a802d0096 0x4c01380bb05ee)) (q (w 0x5600180050032 0x9640878c1b1961 0x349c1e9832306d2 0xb616f8cb51322) (w 0x742f2800f00f1 0x4c013899101e6 0x9f44fa82be801f 0x640098027005a))) (q (q (w 0xc08c866d002a 0x3a01ac01d000a 0x9c00a8035004a 0xc1db86a50026) (w 0x334021400f800a 0x5c2b186e2806b 0xb413e82df0722 0x237c007803513ea)) (q (w 0x9c0028019003a 0x33400a80130006 0xc00a88df001e 0x9f409f8052801f) (w 0x1400c8015005a 0x740018013004e 0x5741954035801e 0x22da021c0250bca)))) (q (q (q (w 0x19c45b404b86d6 0x26b4159404d819e 0x404033822b118e 0x634094812d04f6) (w 0x6e4026804b01da 0x33402189f5002e 0xe44016800f006a 0x2400e899105be)) (q (w 0x9c002801911be 0x8dc00180150026 0x2f92001c003002a 0xbfc5eb8669051e) (w 0x28a447e82fe800b 0xb041018290801f 0x23641ea401585fe 0xe6c1b28626805b))) (q (q (w 0x239c20281890156 0xc294801300ba 0x1d2422d8170806b 0x4c3eb87e50806) (w 0x71c1fe40438006 0x7e42e7404b8006 0x13e2e98538809b 0xcc03f80610095)) (q (w 0xc03080430006 0x1c9c1cf803c8087 0x7400987d70fa2 0x20f41f28752807b) (w 0x19b435983750097 0x15608c8053803a 0x12b400240438086 0x46433686b30e06)))))) (q (q (q (q (q (w 0x1f5c3e887e5000b 0x7400987850fb2 0x56120801480af 0x16639c8b9b0ef1) (w 0x6e416088a50559 0x186c08c866d00b2 0x2c3c08f405b8c0e 0x2bcc00f405d803a)) (q (w 0x2da441b405780ae 0x1ffc410805f12d6 0x464381866d0006 0x17e00e86990da2) (w 0x10c02f805700a9 0x16940ab82a880ab 0xe6c552855301e2 0x122c082858880af))) (q (q (w 0x1f543a4876708b6 0x17840c487d70fca 0x1fc030807d009a 0x13600180130066) (w 0x1174543833d0611 0x14b455285510b3a 0x341f885b50a8e 0x39c0ab85d70976)) (q (w 0x741b2854518fe 0x15c0c483fb0006 0x15400e804d007a 0x143e8403d8006) (w 0x1f643eb803d003a 0x1600987e50f0a 0x1ef201eca630e7d 0x13600e806b0b4e)))) (q (q (q (w 0xeb43a1875500e1 0x1d0202bc45b1502 0x2a543a1875100e2 0x15c37e86230722) (w 0xac08c86f50006 0x17e002805507f6 0x213c3d880b5105d 0x141fd802b00be)) (q (w 0xfec015848700aa 0x4640298055000a 0xae579802a800b 0x156001819d1341) (w 0xefc3bf405f800a 0x186c356802b00be 0x46430383b70e06 0x4c1e784cd0036))) (q (q (w 0xf8a02fc0050006 0x1e5c3c7867f195e 0x264401285e50076 0x14001801d03f6) (w 0x181c30d80e4800b 0x1c0c1db86ad000a 0x2bc00780af0232 0x186c35683be80c7)) (q (w 0x181c1db877f0e06 0x18c05780050232 0x1c72002c0af001e 0x19b4514829b18ce) (w 0x1402f800f8232 0x1cbc55c871e80c7 0x196303864b02e6 0x14031805f0079))))) (q (q (q (q (w 0x15642ab856c800b 0x9c01289910bca 0xf60ed80258026 0xf402fc0f5046d) (w 0x960028003004a 0x84c43982eb102d 0x1084096403d8082 0xedc352803d01b2)) (q (w 0x744c8800901e6 0x940098005004e 0x1234166874c807b 0x180c6928235091e) (w 0x742df880f0236 0x192c27481f30426 0x181c35286f50e06 0x19c06c83b70232))) (q (q (w 0xe408780cf0252 0x2401e83fb18fe 0x14013899101e6 0xfe2012c0250026) (w 0x1d8409e873f15e6 0x140138991004a 0x76c00240258026 0x15411b403d804a)) (q (w 0xf601e8025000a 0x4c0138af3046d 0x9401e80da8083 0x8d43124005800a) (w 0x6c45ca81bd0262 0x85c0b48bbf0fbe 0x3a43c388f10072 0xb2c22c803b0df2)))) (q (q (q (w 0x128c03683ff0e92 0x173c393839f0dfa 0x1f443ec87850496 0x1acc3ee801b003a) (w 0x1b4434880130232 0x112412840258d32 0x1d2400e85f50076 0x4c3eb80250026)) (q (w 0x5ac56b4025806a 0x5340a8815f05ba 0x2ac4c885e502ba 0x9c400c802500d2) (w 0x1d62012c0050006 0xe63a6871d0952 0x1d343a88a230eb1 0xedc352824c807b))) (q (q (w 0x1acc00a874880ab 0x1e1400c81190cda 0x1413887d70fb2 0x4c00e87d10006) (w 0xf442fe4015804a 0xfd40ef81e308ba 0x6140978b1d0092 0x1074087852905fa)) (q (w 0x22c0788c790a9a 0x12600e89910006 0x1d1433f84491589 0x319c39540638f1e) (w 0x19e00e81190cda 0xe2035c3250e59 0x1ac037839f0596 0x1acc0318d6900ce))))))) (q (q (q (q (q (q (w 0x7434c86910232 0x288c41040398076 0x1a9401c87ff106a 0x26442a683b701b2) (w 0xe6024803b003a 0x102c22e846d07d5 0x112c1cd854f1606 0xe429480231ad2)) (q (w 0xc13880190092 0x7400a8991000a 0xf8c3974023804a 0x34201cc737064a) (w 0xec033803900de 0x3b4579802f0c0e 0x9400a802307f6 0x1400182710032))) (q (q (w 0x6c455c87d4802b 0x80413e85f70b8a 0x1d9c01a82ff1452 0x8e00980270036) (w 0x74078851f008d 0x9f424c402580d2 0x743b580399452 0xcc030851c8093)) (q (w 0x743b682c90722 0x12401d84b50006 0x8c25a8019004a 0x13fa019c005002a) (w 0x225c0b781c312d6 0x226c100827d0b56 0x1a6404282ff1452 0x20d401d879b05d6)))) (q (q (q (w 0x6401281f50ffe 0x540118069003a 0x112012c033000a 0x8e4482800d023a) (w 0x2ac001804708ca 0x3600280150046 0x168c3fe84910c05 0x145457484fb1716)) (q (w 0x8042d5802d02de 0x2f8c17f827d052e 0x20143b5874d1452 0x54011801d1002) (w 0x464381866d0006 0x1a6444d86070c36 0x31aa019c025000a 0x1454115866119aa))) (q (q (w 0x16ac016827702de 0xbfc514820104fa 0xec00180150046 0x3400286991136) (w 0x28a2006c033004a 0x3407382ff00a2 0x34ec00280150046 0x54001802500be)) (q (w 0x1c51a855e801b 0xd40c484050012 0x7401180ab001a 0x1e00a80050006) (w 0x1400a80390ecd 0x1f5a006c013004e 0x824393800d013a 0x4c013801b05fe))))) (q (q (q (q (w 0x1ff2006c0070006 0x1ffc3c6876b00e2 0x94c0c84023803a 0xc1f685f30b5a) (w 0x10f40188218804b 0x28a413e8023004a 0x25e401785350076 0x152011c58f0dda)) (q (w 0x9413c843d01b2 0x54011402d803a 0x8e0068005000e 0x16a019c5730b31) (w 0x16f42f8858d15e6 0x9dc115803301fa 0x49402a811d01b2 0x94016843d08d2))) (q (q (w 0xbfc514820104fa 0x54001802f0076 0x34002801d000e 0xa435840238046) (w 0xf411b83e70266 0xedc2a686a501b2 0x3cc00c85b10082 0x5400e800d0046)) (q (w 0x69c22b4007800e 0x2bbc13e85bd11a2 0x14a4009801b0c56 0xc0c230400d8006) (w 0xc29480f1163a 0x360028007001a 0xf7c17f854f0245 0x34001801d1a76)))) (q (q (q (w 0xeea006c005000e 0x6420c81971916 0x540038529001a 0x14a002c003000a) (w 0x2bc08c801f15e6 0x2bc0158052800f 0x1c025400d8232 0x172003c1190cda)) (q (w 0x192c01f802b001e 0x2bc00280cd0c0e 0x26ec0c0804e801f 0x80413e85ab07de) (w 0xc06682ff1452 0x19200ac005015e 0x6e02680590372 0x26841e78001159d))) (q (q (w 0x7400780150036 0xc0028007019a 0x1e00280cc8003 0x24c40880570061) (w 0x74303861b000e 0x36021800d12f2 0x443b3810506fd 0x400284788023)) (q (w 0xbfa000c0af0006 0x3c000801b024e 0x14001800d019a 0x9c01583068003) (w 0x40ed80010026 0x1c742e58a36801b 0x81c10182090c9a 0x2ecc01080b70576)))))) (q (q (q (q (w 0x192c02e862509d2 0x46430386f50e06 0x6e4009802701e6 0x33401f802b002e) (w 0x140098001004e 0x241e7846e801f 0x34000800f191a 0x400782370006)) (q (w 0x1f5c01381750003 0x1f42004c0130faa 0x243ea801d0022 0x1e00980070fbe) (w 0xe9c1f785d31375 0xbfc160820104fa 0x1406685190032 0x4643368003000e))) (q (q (w 0x13a407140098002 0x4240dc81190e06 0x400c80cd0026 0x2a004c009000a) (w 0x26ea005c5d30b82 0x1464005841307de 0x40028007019a 0x24138805f0006)) (q (w 0x1002005c0010006 0x82430d81b90e66 0x181c02c81990406 0xda006ca2905fe) (w 0x36514800d04fa 0xdc26685ed152d 0x3420c8237079e 0x2c00380cd0026)))) (q (w 0x40048271000a 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h29 h31 h32 h55 h59 h61 h62 h76 h79 h80 h95 h96 h97 h109 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2399985 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4106,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1182,(R u34 Z2131 34),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨(R u79 Z335 79),Z1397,(R Z2302 u61 61),Z3641⟩,⟨Z618,Z1789,Z2623,Z3868⟩,⟨Z948,Z1988,Z2872,Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4124 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,Z2179,Z3397⟩,⟨(R Z400 u80 80),Z1429,(R (R Z2376 u109 109) u126 126),Z3718⟩,⟨Z722,(R u98 Z1828 98),Z2664,Z3898⟩,⟨(R u82 Z998 82),Z2021,Z2920,Z4005⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4142,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1286 u93 93),Z2226,Z3536⟩,⟨(R u65 Z443 65),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z2459 u64 64),Z3774⟩,⟨(R u32 Z796 32),Z1882,Z2707,(R Z3918 u76 76)⟩,⟨Z1053,Z2047,Z2968,Z4026⟩⟩,⟨⟨⟨Z282,Z4162,Z282,Z282⟩,Z1355,Z2252,Z3591⟩,⟨Z522,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2539 u97 97),Z3828⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z2753,(R Z3938 u76 76)⟩,⟨(R u82 Z1119 82),Z2080,Z3091,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4110,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1190 32),(R u98 Z2145 98),Z3317⟩,⟨Z342,(R u32 Z1401 32),(R u62 Z2332 62),Z3661⟩,⟨(R u29 Z638 29),(R Z1794 u97 97),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨Z961,(R Z2006 u111 111),(R (R Z2881 u55 55) u64 64),Z3989⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4128 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1234 u96 96),(R Z2195 u59 59),Z3441⟩,⟨(R Z404 u80 80),(R (R Z1446 u76 76) u96 96),(R u63 Z2385 63),Z3733⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1838 98),Z2678,Z3904⟩,⟨(R u82 Z1008 82),Z2028,(R (R Z2934 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1297 18),Z2230,Z3542⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R (R Z2722 u55 55) u61 61),(R Z3923 u76 76)⟩,⟨(R Z1074 u93 93),Z2054,(R u62 Z2977 62),Z4030⟩⟩,⟨⟨Z304,(R (R Z1366 u31 31) u59 59),Z2261,Z3596⟩,⟨(R u79 Z551 79),Z1753,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),(R u62 Z2762 62),Z3947⟩,⟨Z1132,Z2089,(R (R Z3096 u59 59) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R u32 Z1197 32),(R u98 Z2154 98),Z3327⟩,⟨(R u79 Z346 79),(R u32 Z1406 32),(R u62 Z2339 62),Z3684⟩,⟨(R (R Z669 u93 93) u109 109),(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨Z966,Z2011,Z2901,Z3995⟩⟩,⟨⟨⟨Z146,Z4133,Z146,Z146⟩,(R u29 Z1247 29),Z2205,Z3488⟩,⟨(R u1 Z417 1),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R u63 Z2396 63),Z3756⟩,⟨Z788,Z1852,Z2682,Z3909⟩,⟨Z1023,Z2039,Z2946,Z4013⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4150,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1319 82),Z2235,Z3561⟩,⟨Z472,(R u34 Z1719 34),Z2488,Z3806⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),Z2733,(R (R Z3930 u76 76) u109 109)⟩,⟨(R u18 Z1083 18),Z2059,Z2995,Z4038⟩⟩,⟨⟨Z316,Z1381,(R Z2275 u76 76),Z3616⟩,⟨(R u79 Z557 79),Z1766,(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨Z922,Z1959,Z2776,Z3952⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),(R (R Z3119 u123 123) u128 128),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1212,(R u98 Z2161 98),Z3337⟩,⟨Z362,(R u32 Z1412 32),(R u62 Z2345 62),Z3703⟩,⟨Z706,(R u34 Z1811 34),Z2653,Z3885⟩,⟨(R u18 Z981 18),Z2016,(R (R Z2909 u119 119) u128 128),Z3999⟩⟩,⟨⟨⟨Z194,Z4137,Z194,Z194⟩,Z1264,(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨(R u1 Z424 1),(R (R (R Z1550 u93 93) u96 96) u126 126),Z2450,Z3763⟩,⟨Z792,Z1874,Z2697,Z3913⟩,⟨(R u29 Z1038 29),Z2043,Z2958,Z4022⟩⟩,⟨⟨⟨Z244,Z4156,Z244,Z244⟩,(R u82 Z1331 82),Z2241,Z3577⟩,⟨Z512,(R u98 Z1737 98),Z2513,Z3817⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),(R u125 Z2744 125),(R Z3934 u76 76)⟩,⟨(R u82 Z1109 82),Z2065,(R Z3017 u126 126),Z4042⟩⟩,⟨⟨Z330,(R (R Z1392 u95 95) u123 123),(R Z2297 u61 61),Z3620⟩,⟨Z575,Z1778,(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨Z935,(R Z1982 u55 55),(R Z2804 u126 126),Z3956⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),(R u127 (R u125 Z3161 125) 127),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4107,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1184 32),(R u34 Z2132 34),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨Z336,Z1398,Z2329,Z3642⟩,⟨Z625,Z1790,Z2624,Z3873⟩,⟨Z950,Z1991,Z2875,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4125 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1227,(R Z2191 u59 59),Z3415⟩,⟨(R Z401 u80 80),(R (R Z1441 u76 76) u96 96),(R (R Z2378 u109 109) u126 126),Z3719⟩,⟨(R Z723 u80 80),(R u98 Z1829 98),Z2665,Z3899⟩,⟨(R u82 Z999 82),Z2025,Z2921,Z4006⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4143,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1288,Z2227,Z3538⟩,⟨(R u65 Z446 65),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z2460 u64 64),Z3784⟩,⟨(R u32 Z797 32),Z1894,Z2710,(R Z3920 u76 76)⟩,⟨Z1065,Z2051,Z2969,Z4027⟩⟩,⟨⟨⟨Z288,Z4163,Z288,Z288⟩,(R Z1362 u31 31),Z2254,Z3593⟩,⟨Z528,Z1746,Z2541,Z3829⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),(R u62 Z2755 62),Z3942⟩,⟨(R u82 Z1120 82),Z2083,(R (R Z3092 u59 59) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4111,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1191 32),(R u98 Z2148 98),Z3318⟩,⟨(R u79 Z343 79),Z1402,Z2333,Z3665⟩,⟨(R Z640 u15 15),(R Z1795 u97 97),(R (R Z2642 u119 119) u123 123),Z3878⟩,⟨Z962,(R (R Z2008 u111 111) u119 119),(R (R Z2883 u55 55) u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4129 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R Z2196 u59 59),Z3452⟩,⟨(R Z405 u80 80),(R u29 Z1464 29),(R u63 Z2388 63),Z3735⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1839 98),Z2679,Z3906⟩,⟨(R u82 Z1009 82),Z2029,(R (R Z2935 u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4147,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1302 18),Z2231,Z3543⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),(R (R Z2724 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨Z1076,Z2055,(R u62 Z2978 62),Z4031⟩⟩,⟨⟨Z306,(R (R Z1367 u31 31) u59 59),Z2266,Z3613⟩,⟨Z554,Z1763,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),(R u62 Z2767 62),Z3949⟩,⟨Z1141,Z2093,Z3113,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1200 32),(R u98 Z2157 98),Z3328⟩,⟨Z349,(R u32 Z1407 32),(R u62 Z2341 62),Z3686⟩,⟨Z671,(R u34 Z1801 34),(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨Z967,Z2013,Z2904,Z3996⟩⟩,⟨⟨⟨Z158,Z4134,Z158,Z158⟩,(R u29 Z1248 29),Z2211,Z3489⟩,⟨(R u1 Z420 1),(R (R (R u29 Z1473 29) u31 31) u61 61),(R u63 Z2399 63),Z3758⟩,⟨(R u32 Z789 32),Z1854,Z2690,Z3910⟩,⟨(R u29 Z1025 29),Z2040,(R u125 Z2955 125),Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1323 82),Z2236,Z3572⟩,⟨(R Z483 u2 2),(R u34 (R Z1729 u2 2) 34),Z2499,Z3808⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),(R u125 Z2734 125),(R Z3931 u76 76)⟩,⟨(R u18 Z1088 18),Z2060,Z3001,Z4039⟩⟩,⟨⟨Z319,(R Z1388 u95 95),Z2277,Z3617⟩,⟨Z558,Z1768,(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨Z923,Z1962,Z2782,Z3953⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2115 u97 97) u109 109),(R (R Z3120 u123 123) u128 128),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4120,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,Z2170,Z3339⟩,⟨Z379,(R u32 Z1413 32),(R u62 Z2348 62),Z3704⟩,⟨(R Z719 u80 80),(R u34 Z1813 34),Z2655,Z3886⟩,⟨(R u18 Z983 18),Z2017,(R (R Z2910 u119 119) u128 128),Z4000⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1265,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨(R u1 Z426 1),(R u32 Z1623 32),Z2453,Z3764⟩,⟨(R u32 Z793 32),Z1875,Z2699,Z3914⟩,⟨(R u29 Z1043 29),Z2044,(R Z2962 u123 123),Z4023⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4158,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1337,Z2242,Z3578⟩,⟨Z516,(R u98 Z1739 98),Z2525,Z3823⟩,⟨(R u82 Z901 82),(R u34 Z1924 34),Z2745,(R Z3935 u76 76)⟩,⟨(R u82 Z1113 82),Z2070,Z3071,Z4043⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1393 u95 95) u123 123),(R Z2299 u61 61),Z3632⟩,⟨Z585,Z1779,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨Z936,(R Z1983 u55 55),(R Z2805 u126 126),Z3957⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),(R (R u125 (R (R Z3175 u93 93) u109 109) 125) u126 126),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1186,(R u34 Z2134 34),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨(R u79 Z340 79),(R u32 Z1399 32),Z2330,Z3644⟩,⟨(R u29 Z628 29),Z1791,Z2630,Z3874⟩,⟨Z952,Z1997,Z2878,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4126 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1229 u96 96),Z2192,Z3434⟩,⟨Z402,(R (R Z1443 u76 76) u96 96),(R (R Z2379 u109 109) u126 126),Z3722⟩,⟨(R u79 Z761 79),(R u98 Z1836 98),Z2670,Z3900⟩,⟨(R u82 Z1000 82),Z2026,Z2922,Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1290 18),Z2228,Z3539⟩,⟨(R u65 Z447 65),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2472,Z3787⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u97 97) u109 109),Z2719,(R Z3921 u76 76)⟩,⟨(R Z1070 u93 93),Z2052,(R u62 Z2971 62),Z4028⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4165,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1363 u31 31) u59 59),Z2255,Z3594⟩,⟨Z532,Z1751,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z2757,Z3943⟩,⟨Z1129,Z2086,(R (R Z3093 u59 59) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1192,(R u98 Z2151 98),Z3323⟩,⟨(R u79 Z344 79),Z1403,(R u62 Z2335 62),Z3670⟩,⟨(R u79 Z645 79),(R Z1796 u97 97),(R Z2643 u119 119),Z3879⟩,⟨Z963,(R (R Z2009 u111 111) u119 119),(R (R Z2884 u55 55) u64 64),Z3993⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4130 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1236 29),Z2198,Z3456⟩,⟨Z406,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R u63 Z2390 63),Z3739⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1840 98),Z2680,Z3907⟩,⟨(R u82 Z1011 82),Z2030,(R (R Z2938 u59 59) u61 61),Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4148,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1303 18),Z2232,Z3553⟩,⟨Z460,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),(R (R Z2726 u55 55) u61 61),(R Z3928 u76 76)⟩,⟨(R u18 Z1077 18),Z2056,Z2989,Z4032⟩⟩,⟨⟨Z307,Z1370,(R Z2271 u76 76),Z3614⟩,⟨(R u79 Z555 79),Z1764,(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),(R u62 Z2768 62),Z3950⟩,⟨(R (R Z1151 u31 31) u55 55),Z2094,Z3117,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4117,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1202 32),(R u98 Z2158 98),Z3333⟩,⟨Z353,Z1410,Z2342,Z3688⟩,⟨(R Z694 u30 30),(R u34 Z1802 34),Z2647,Z3883⟩,⟨(R u18 Z971 18),Z2014,(R (R Z2906 u119 119) u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z159,Z4135,Z159,Z159⟩,(R u29 Z1254 29),(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨(R u1 Z421 1),(R (R (R Z1548 u93 93) u96 96) u126 126),Z2435,Z3759⟩,⟨Z790,Z1866,Z2691,Z3911⟩,⟨(R u29 Z1032 29),Z2041,(R u125 Z2956 125),Z4017⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4154,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1325 82),Z2239,Z3574⟩,⟨Z492,(R u98 Z1735 98),Z2511,Z3813⟩,⟨(R u18 Z891 18),(R u34 Z1918 34),(R u125 Z2735 125),(R Z3932 u76 76)⟩,⟨(R u18 Z1095 18),Z2063,Z3007,(R Z4040 u109 109)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1389 u95 95) u123 123),Z2280,Z3618⟩,⟨(R Z562 u76 76),Z1769,Z2594,Z3858⟩,⟨Z926,Z1976,Z2783,Z3954⟩,⟨Z1161,(R (R Z2116 u97 97) u109 109),(R Z3121 u123 123),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4121,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1215,Z2172,Z3341⟩,⟨Z383,Z1414,Z2368,Z3706⟩,⟨(R Z720 u80 80),(R u98 Z1826 98),Z2656,(R Z3895 u76 76)⟩,⟨(R u18 Z985 18),Z2019,(R Z2911 u128 128),Z4002⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4139,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1277,Z2223,Z3521⟩,⟨(R u65 Z434 65),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z2456 u64 64),Z3765⟩,⟨(R u32 Z794 32),Z1877,Z2700,Z3915⟩,⟨Z1046,Z2045,Z2965,(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z275,Z4159,Z275,Z275⟩,Z1341,Z2243,Z3579⟩,⟨Z520,(R u98 Z1740 98),(R Z2537 u97 97),Z3826⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R u125 Z2746 125),(R Z3936 u76 76)⟩,⟨(R u82 Z1114 82),Z2076,Z3085,Z4044⟩⟩,⟨⟨Z332,Z1394,(R Z2300 u61 61),Z3633⟩,⟨Z588,Z1780,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z938,(R Z1984 u55 55),Z2859,Z3958⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),(R u62 Z3194 62),(R Z4104 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1187 32),(R u34 Z2137 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u79 Z341 79),(R u32 Z1400 32),Z2331,Z3651⟩,⟨(R u29 Z637 29),Z1792,Z2636,Z3875⟩,⟨Z960,(R (R Z2005 u111 111) u119 119),(R (R Z2880 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4127 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1230 u96 96),(R Z2193 u59 59),Z3437⟩,⟨(R Z403 u80 80),(R (R Z1445 u76 76) u96 96),(R (R Z2380 u109 109) u126 126),Z3724⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1837 98),Z2671,Z3901⟩,⟨(R u82 Z1007 82),Z2027,(R (R Z2933 u59 59) u61 61),Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1296 18),Z2229,Z3540⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2482 u111 111) u128 128),Z3789⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1903 u97 97) u109 109),(R (R Z2721 u55 55) u61 61),(R Z3922 u76 76)⟩,⟨(R Z1071 u93 93),Z2053,(R u62 Z2972 62),Z4029⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),Z2257,Z3595⟩,⟨(R u79 Z550 79),Z1752,(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R u62 Z2761 62),Z3944⟩,⟨Z1130,Z2088,(R (R Z3094 u59 59) u64 64),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4114 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u32 Z1196 32),(R u98 Z2152 98),Z3325⟩,⟨Z345,Z1404,(R u62 Z2337 62),Z3680⟩,⟨(R u79 Z646 79),Z1799,(R Z2644 u123 123),Z3880⟩,⟨Z964,(R (R Z2010 u111 111) u119 119),Z2898,Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4131 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1242 29),Z2200,Z3458⟩,⟨(R u1 Z414 1),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R u63 Z2394 63),Z3741⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1841 98),Z2681,(R Z3908 u109 109)⟩,⟨(R u82 Z1012 82),Z2031,(R u125 Z2944 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4149,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1316 82),Z2233,Z3560⟩,⟨Z471,(R u34 Z1714 34),(R (R Z2487 u80 80) u128 128),Z3803⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),(R u125 Z2731 125),(R Z3929 u76 76)⟩,⟨(R u18 Z1082 18),Z2057,Z2994,Z4036⟩⟩,⟨⟨Z310,Z1375,(R Z2273 u76 76),Z3615⟩,⟨(R u79 Z556 79),Z1765,(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨Z917,Z1958,Z2769,(R Z3951 u109 109)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2106,(R (R Z3118 u123 123) u128 128),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4118,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1211,(R u98 Z2160 98),Z3335⟩,⟨Z361,(R u32 Z1411 32),(R u62 Z2343 62),Z3697⟩,⟨(R Z695 u30 30),(R u34 Z1810 34),Z2652,Z3884⟩,⟨(R u18 Z972 18),Z2015,(R (R Z2907 u119 119) u128 128),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4136,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1259,(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨(R u1 Z423 1),(R (R (R Z1549 u93 93) u96 96) u126 126),Z2448,Z3762⟩,⟨(R u32 Z791 32),Z1867,Z2696,Z3912⟩,⟨(R u29 Z1037 29),Z2042,(R u125 Z2957 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4155,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1329 82),Z2240,Z3575⟩,⟨(R (R Z509 u66 66) u76 76),(R u98 Z1736 98),Z2512,Z3816⟩,⟨(R u18 Z894 18),(R u34 Z1922 34),(R u125 Z2743 125),(R Z3933 u76 76)⟩,⟨(R u82 Z1103 82),Z2064,(R Z3016 u126 126),Z4041⟩⟩,⟨⟨Z329,(R (R Z1390 u95 95) u123 123),Z2281,Z3619⟩,⟨Z572,Z1777,Z2604,Z3859⟩,⟨Z934,(R Z1979 u55 55),Z2795,Z3955⟩,⟨(R Z1176 u95 95),Z2117,(R (R Z3122 u123 123) u128 128),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4122,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,Z2174,Z3380⟩,⟨Z395,Z1424,Z2370,Z3716⟩,⟨(R Z721 u80 80),(R u98 Z1827 98),Z2657,Z3896⟩,⟨(R u82 Z997 82),Z2020,Z2912,Z4004⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4141,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1282 u93 93),Z2224,Z3525⟩,⟨(R u65 Z437 65),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z2458 u64 64),Z3773⟩,⟨Z795,Z1881,Z2706,Z3916⟩,⟨Z1052,Z2046,(R u62 Z2966 62),Z4025⟩⟩,⟨⟨⟨Z277,Z4160,Z277,Z277⟩,Z1343,Z2250,Z3589⟩,⟨Z521,(R u98 Z1742 98),(R Z2538 u97 97),Z3827⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),(R Z2749 u119 119),(R Z3937 u76 76)⟩,⟨(R u82 Z1115 82),Z2077,Z3086,Z4045⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1395 32),(R Z2301 u61 61),Z3639⟩,⟨Z590,Z1781,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z941,Z1985,Z2871,Z3959⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
