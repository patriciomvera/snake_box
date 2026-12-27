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
private def s2261234 : Store4 := (node (node (node (node (node (lf 90119) (lf 133602945163411) (lf 15101296848) (lf 3309941)) (node (lf 96216999387275) (lf 13490512009) (lf 130307900334251) (lf 15369207836)) (node (lf 10330573015638421454856) (lf 132505178595529) (lf 1982698) (lf 117661569302606)) (node (lf 8486285992611741450374) (lf 48934106603545) (lf 3506487) (lf 8486285992611741450374))) (node (node (lf 4764917767) (lf 2039977) (lf 1908965) (lf 3539325)) (node (lf 44532435656719) (lf 113813212455051) (lf 1067481769849749676) (lf 15033172003)) (node (lf 14832345243) (lf 63228026200147) (lf 3187075) (lf 131955757547606)) (node (lf 7181033515) (lf 136904298930377) (lf 3342667) (lf 7181033515))) (node (node (lf 1138699) (lf 1876169) (lf 1044962122311188646) (lf 9664413712)) (node (lf 12013707411) (lf 14832738445) (lf 64329148424243) (lf 113261375242286)) (node (lf 352291) (lf 6241820755) (lf 3408153) (lf 133055940280416)) (node (lf 11068532859376786292748) (lf 6241869909) (lf 3391835) (lf 11068532859376786292748))) (node (node (lf 24740957921293) (lf 118210990497927) (lf 136904835915945) (lf 15033171992)) (node (lf 30238247673863) (lf 113813011087502) (lf 8121131093) (lf 12214640694)) (node (lf 56628003282983) (lf 52232641470487) (lf 3162411) (lf 131957099724906)) (node (lf 96218677297294) (lf 6510338135) (lf 3457383) (lf 96218677297294)))) (node (node (node (lf 1138823) (lf 1387172460461703188) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 13892722831) (lf 15638143177) (lf 15772442795) (lf 133051376877596)) (node (lf 50029725442059) (lf 132506252353741) (lf 208915800162412) (lf 15369617486)) (node (lf 7046766631) (lf 53332287332377) (lf 3440955) (lf 7046766631))) (node (node (lf 13355786375) (lf 21072592922) (lf 57731273482279) (lf 3441023)) (node (lf 114908697059469) (lf 1679437) (lf 70926084186161) (lf 15435874339)) (node (lf 10335993998) (lf 63228026183699) (lf 3350935) (lf 827482)) (node (lf 96218878664843) (lf 51133398278219) (lf 3457359) (lf 96218878664843))) (node (node (lf 5033287691) (lf 125358554317000) (lf 1908841) (lf 126453501706256)) (node (lf 12013756563) (lf 43435743043599) (lf 1666395090623021106) (lf 11677769774)) (node (lf 1400995) (lf 14832804051) (lf 3490077) (lf 15704342629)) (node (lf 1941677) (lf 53332555767837) (lf 3539291) (lf 1941677))) (node (node (lf 112710479093899) (lf 127008023044231) (lf 8855486620552901755048) (lf 16107044888)) (node (lf 47832446984199) (lf 44535523155985) (lf 134706416615636) (lf 131953610063926)) (node (lf 56628003266567) (lf 12617996332616565440534) (lf 3408175) (lf 136355548954736)) (node (lf 62125695688745) (lf 6376054863) (lf 3285391) (lf 62125695688745)))) (node (node (node (lf 1335435) (lf 170427993702422) (lf 1053968771944571042) (lf 3539321)) (node (lf 113811198697611) (lf 50033081294923) (lf 7584194667) (lf 12214255651)) (node (lf 10537361555) (lf 123709085524113) (lf 25636634718) (lf 133054732320846)) (node (lf 1384585) (lf 66526963769369) (lf 3350935) (lf 1384585))) (node (node (lf 11208417415) (lf 1409180) (lf 1612345848116068390) (lf 9663873040)) (node (lf 114358941221000) (lf 14027432139) (lf 13577380161131920359472) (lf 16107044899)) (node (lf 10335993998) (lf 133605092925651) (lf 3514795) (lf 16107044954)) (node (lf 783720904639398026) (lf 12765570287955625000986) (lf 3293523) (lf 783720904639398026))) (node (node (lf 10403029131) (lf 43435608825863) (lf 66527500755017) (lf 136349106503696)) (node (lf 29139004497941) (lf 12322848423038629232654) (lf 16309313715) (lf 131953073193006)) (node (lf 1384611) (lf 14564368533) (lf 3195173) (lf 16241279077)) (node (lf 1360113478899417126) (lf 6241755165) (lf 3490145) (lf 1360113478899417126))) (node (node (lf 1171471) (lf 1646665) (lf 59930565173323) (lf 95667980976156)) (node (lf 12282159239) (lf 62127843434513) (lf 1693423836756607080) (lf 14362001475)) (node (lf 88859811120682653817520134) (lf 118211661586583) (lf 3522863) (lf 88859811120682653817520134)) (node (lf 11216124826914660876304) (lf 106390194929471084095537232) (lf 3457393) (lf 11216124826914660876304)))) (node (node (node (lf 1543626759) (lf 12282290327) (lf 860261) (lf 3391869)) (node (lf 13892968591) (lf 58829174300683) (lf 7584194605) (lf 14362001443)) (node (lf 10478164982626875818004) (lf 8855378520966094717072) (lf 8658034801) (lf 14362124374)) (node (lf 3154485291) (lf 123709622509769) (lf 3342661) (lf 3154485291))) (node (node (lf 40133852209159) (lf 811075) (lf 128108608413863) (lf 100065222246416)) (node (lf 3422773267) (lf 14832771277) (lf 16175136976) (lf 16643981347)) (node (lf 53328528744465) (lf 133055135768722) (lf 3178765) (lf 15369764960)) (node (lf 3288703019) (lf 53332555817045) (lf 3424599) (lf 3288703019))) (node (node (lf 11476885643) (lf 98531217785703672605851654) (lf 136905372803303) (lf 12214255640)) (node (lf 14228299922) (lf 113813078204559) (lf 2007157) (lf 113261912113206)) (node (lf 1876141) (lf 52232775721043) (lf 3162407) (lf 128658296356966)) (node (lf 96218677297294) (lf 123160135106716) (lf 3260771) (lf 96218677297294))) (node (node (lf 43433863553039) (lf 5973352521) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 963870385950048390) (lf 123709085573325) (lf 16712114393) (lf 15704342595)) (node (lf 127005875364007) (lf 118761685827734) (lf 3359031) (lf 127005875364007)) (node (lf 3691405331) (lf 106390194929469984315408416) (lf 3391859) (lf 3691405331))))) (node (node (node (node (lf 286727) (lf 100067571941522) (lf 15101264080) (lf 3252619)) (node (lf 9731956871) (lf 14564335817) (lf 15906726091) (lf 126454307012636)) (node (lf 10330573015638421438472) (lf 132506252353743) (lf 8657936477) (lf 13825163342)) (node (lf 8486322021408760414342) (lf 66526963769431) (lf 3522871) (lf 8486322021408760414342))) (node (node (lf 79187223900077411688054791) (lf 16644489384) (lf 1941733) (lf 3359103)) (node (lf 26939175837705) (lf 129206509461643) (lf 1080994217999302828) (lf 15033720928)) (node (lf 14832345229) (lf 63228026216531) (lf 3195139) (lf 133055269191766)) (node (lf 58827026554891) (lf 1117012018962530504) (lf 3359055) (lf 58827026554891))) (node (node (lf 2885787659) (lf 1745101) (lf 1044962122311188646) (lf 123154966773776)) (node (lf 10403111059) (lf 1695823) (lf 1666395641519816786) (lf 117659421818926)) (node (lf 417827) (lf 7852433491) (lf 3490073) (lf 136354475212896)) (node (lf 1417387) (lf 6241869901) (lf 3440987) (lf 1417387))) (node (node (lf 42333143965709) (lf 127008023109831) (lf 136905372803273) (lf 1875992)) (node (lf 47830433718279) (lf 1712209) (lf 8121131061) (lf 15369420854)) (node (lf 56628540153895) (lf 12617996333166656897094) (lf 3326251) (lf 133056611369066)) (node (lf 26941189365777) (lf 6510338127) (lf 3391851) (lf 26941189365777)))) (node (node (node (lf 1204359) (lf 1499191) (lf 106994141352965631956762658) (lf 3449251)) (node (lf 113811198713999) (lf 14564270217) (lf 15772246187) (lf 136349911810076)) (node (lf 6107144219) (lf 123709085556881) (lf 208915800162396) (lf 126457662455886)) (node (lf 7046832169) (lf 66526426865689) (lf 3473723) (lf 7046832169))) (node (node (lf 10134610055) (lf 21072527386) (lf 57731273252903) (lf 3473791)) (node (lf 79724123619464) (lf 5436448843) (lf 13577380161132188991568) (lf 15436374118)) (node (lf 1261718) (lf 102157552558725185994768402) (lf 3416479) (lf 1876058)) (node (lf 129204361732267) (lf 51133398278171) (lf 3490127) (lf 129204361732267))) (node (node (lf 2885902347) (lf 1630279) (lf 66528037642343) (lf 128652524994576)) (node (lf 14161240211) (lf 12322848423588720623686) (lf 16443662547) (lf 15369355310)) (node (lf 1466531) (lf 14295916693) (lf 3522845) (lf 15705350250)) (node (lf 1433647) (lf 6510321741) (lf 3318163) (lf 1433647))) (node (node (lf 95118293082253) (lf 963883583378350214) (lf 9150634525732254580904) (lf 16241279000)) (node (lf 12282159251) (lf 53331750412361) (lf 136355885383892) (lf 133053121708086)) (node (lf 56628540137479) (lf 119311441748167) (lf 3440943) (lf 136355683172466)) (node (lf 62125695688721) (lf 1843297) (lf 3375473) (lf 62125695688721)))) (node (node (node (lf 1335443) (lf 170427993604118) (lf 1089997568963535010) (lf 3187075)) (node (lf 11745222791) (lf 58829174317131) (lf 7315742797) (lf 12215148598)) (node (lf 10537361547) (lf 132505178546321) (lf 1056889) (lf 136353267253326)) (node (lf 1908905) (lf 66526426767385) (lf 3547567) (lf 1908905))) (node (node (lf 13355901063) (lf 581699) (lf 1612345298024710182) (lf 85771570872336)) (node (lf 1204243) (lf 14832738507) (lf 132506990739664) (lf 16107462768)) (node (lf 18143888220177) (lf 118211795902611) (lf 3547567) (lf 16241279066)) (node (lf 1053937981860438178) (lf 12765570287955624935450) (lf 3342675) (lf 1053937981860438178))) (node (node (lf 10403045515) (lf 56630687948871) (lf 66527500754985) (lf 10469212184)) (node (lf 46731190542357) (lf 114912858300615) (lf 16309182643) (lf 133052584837166)) (node (lf 1417379) (lf 16443482325) (lf 3227941) (lf 16242221170)) (node (lf 1360113478899417102) (lf 123709890928797) (lf 3514795) (lf 1360113478899417102))) (node (node (lf 43431850270731) (lf 5436416071) (lf 59930565173291) (lf 100066027552796)) (node (lf 14429642887) (lf 62127843418129) (lf 1693423836756607064) (lf 737347)) (node (lf 100617059377319) (lf 118761685926086) (lf 3211569) (lf 100617059377319)) (node (lf 1466419) (lf 106390194929471084095537184) (lf 3482023) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 100617260679318) (lf 893029) (lf 3416479)) (node (lf 7600842263877932630150) (lf 58829979607051) (lf 62129722466349) (lf 14362632278)) (node (lf 10478164982626875817996) (lf 8855446076609772716176) (lf 8658034785) (lf 15369683030)) (node (lf 58827026571307) (lf 136904298930391) (lf 3162439) (lf 58827026571307))) (node (node (lf 22541666230281) (lf 11953940565911115726914) (lf 127008828350631) (lf 9664225296)) (node (lf 5570256915) (lf 15906513101) (lf 132506990739664) (lf 16644333688)) (node (lf 1297089471455658000) (lf 133055269986450) (lf 3490065) (lf 126458870415456)) (node (lf 3020251149) (lf 53332555817037) (lf 3490135) (lf 3020251149))) (node (node (lf 13624369291) (lf 118211393167559) (lf 132506789404873) (lf 13825064984)) (node (lf 1237015) (lf 114363102478534) (lf 8121131123) (lf 117659958689846)) (node (lf 125355869667490) (lf 48934106587207) (lf 3211559) (lf 131956831289446)) (node (lf 11745444006) (lf 123160135041180) (lf 3309923) (lf 11745444006))) (node (node (lf 43433863536651) (lf 14027399367) (lf 1630362445917274154) (lf 10469720092)) (node (lf 48929945346069) (lf 132505178595533) (lf 16712016089) (lf 16107044931)) (node (lf 127005338427527) (lf 118211594469526) (lf 3408183) (lf 127005338427527)) (node (lf 7717969971) (lf 123709890961617) (lf 3424627) (lf 7717969971))))) (node (node (node (node (lf 548871) (lf 133052920774802) (lf 1859683) (lf 3375481)) (node (lf 113809185431687) (lf 15638077641) (lf 15906726059) (lf 128653330300956)) (node (lf 1269787) (lf 123709085573265) (lf 7852630109) (lf 123159127523406)) (node (lf 1384489) (lf 53332287348761) (lf 3359035) (lf 1384489))) (node (node (lf 9597689991) (lf 3422904347) (lf 2007269) (lf 3383707)) (node (lf 44533509529617) (lf 113263389532298) (lf 1974385) (lf 1335397)) (node (lf 990878240020267148) (lf 50033618214931) (lf 3293443) (lf 136353804124246)) (node (lf 7181000715) (lf 1117015867454554312) (lf 3408207) (lf 7181000715))) (node (node (lf 1812062219) (lf 1876173) (lf 127558852591782) (lf 9664503824)) (node (lf 12013723795) (lf 44535523139655) (lf 1666395641519816754) (lf 11677679662)) (node (lf 811043) (lf 7852499029) (lf 3522841) (lf 15435874405)) (node (lf 15906218155) (lf 6241869853) (lf 3473755) (lf 15906218155))) (node (node (lf 9887797121270329483274) (lf 118211393151111) (lf 136905372803241) (lf 15435874328)) (node (lf 47832447000599) (lf 53331750412365) (lf 112434528969722038816768052) (lf 126456051843126)) (node (lf 30239724199943) (lf 12617996333166656897046) (lf 3457325) (lf 136355146301546)) (node (lf 62125695688749) (lf 6376087639) (lf 3457387) (lf 62125695688749)))) (node (node (node (lf 1335431) (lf 30239992635415) (lf 106994141370980030466244642) (lf 3473785)) (node (lf 11745222795) (lf 15638012041) (lf 1062978719843958954) (lf 11677319203)) (node (lf 6107127827) (lf 132505178579089) (lf 208915800096860) (lf 128656685744206)) (node (lf 1384615) (lf 66526963769417) (lf 3506491) (lf 1384615))) (node (node (lf 11208351879) (lf 172626681348122) (lf 1612345848116297798) (lf 3506559)) (node (lf 936828446616682632) (lf 6241755211) (lf 13577380161132188991536) (lf 15704342563)) (node (lf 1261710) (lf 102158438002440724053245970) (lf 3449251) (lf 15435874394)) (node (lf 129204227498123) (lf 52232909905947) (lf 3539279) (lf 129204227498123))) (node (node (lf 5033385995) (lf 47834058006599) (lf 62129454243913) (lf 131951059927056)) (node (lf 14161436819) (lf 12322848423588720623630) (lf 134706483716307) (lf 126455514972206)) (node (lf 1859747) (lf 14832836821) (lf 3244321) (lf 16107044965)) (node (lf 26941189349391) (lf 6510321693) (lf 3375457) (lf 26941189349391))) (node (node (lf 918828891648401546) (lf 1035941177416278150) (lf 9150666052578913616040) (lf 16643981336)) (node (lf 14429642899) (lf 62128917192783) (lf 2039929) (lf 136351656640566)) (node (lf 88858040197222780681601030) (lf 119311441748119) (lf 3457327) (lf 88858040197222780681601030)) (node (lf 62125695672337) (lf 53332555800657) (lf 3408241) (lf 62125695672337)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 1089999767986790562) (lf 3219847)) (node (lf 13892706439) (lf 58829979639883) (lf 7315742765) (lf 13825064995)) (node (lf 85772310036618) (lf 132506252353681) (lf 1056881) (lf 14362034262)) (node (lf 15637749897) (lf 123709622509781) (lf 3178821) (lf 15637749897))) (node (node (lf 13356032135) (lf 614467) (lf 128108608643271) (lf 10939924496)) (node (lf 3422740499) (lf 15906480331) (lf 16175169768) (lf 16241279011)) (node (lf 53328528777241) (lf 133605092909203) (lf 3383707) (lf 16643981402)) (node (lf 1053936882281627786) (lf 12765570287405265141786) (lf 3359063) (lf 1053936882281627786))) (node (node (lf 11476787339) (lf 47834057990151) (lf 66528037642313) (lf 1335320)) (node (lf 10182981059645553156114) (lf 114912858300559) (lf 133605898215603) (lf 136351119769646)) (node (lf 1417385) (lf 9003002018649834406036) (lf 3309861) (lf 16643981413)) (node (lf 1360113478899384334) (lf 123709890863261) (lf 3539297) (lf 1360113478899384334))) (node (node (lf 25839664226311) (lf 5973286983) (lf 59930564976683) (lf 10469531676)) (node (lf 14429905047) (lf 62128917192777) (lf 1693419988130267224) (lf 15033172035)) (node (lf 127005338443943) (lf 972895731106496662) (lf 3162419) (lf 127005338443943)) (node (lf 3691421747) (lf 106390194929471084095471648) (lf 3539313) (lf 3691421747)))) (node (node (node (lf 4764852231) (lf 1499305) (lf 958565) (lf 3441021)) (node (lf 1187857) (lf 99740291179273090748661770) (lf 132507057873101) (lf 737315)) (node (lf 10478164982626875768844) (lf 1728595) (lf 8657969249) (lf 126458199326806)) (node (lf 7181017131) (lf 136903762043081) (lf 3293511) (lf 7181017131))) (node (node (lf 40133852274697) (lf 1679561) (lf 127558852821190) (lf 113259361976336)) (node (lf 5570453523) (lf 14027432077) (lf 1990771) (lf 100067235512366)) (node (lf 1335331) (lf 1744981) (lf 3178773) (lf 128657893703776)) (node (lf 7315234859) (lf 6510321755) (lf 3539287) (lf 7315234859))) (node (node (lf 13624500363) (lf 127007486189767) (lf 132506789404841) (lf 14362001432)) (node (lf 30238247673875) (lf 114363102478478) (lf 7852679253) (lf 12214550582)) (node (lf 1368103) (lf 52232775720983) (lf 3309863) (lf 133056342933606)) (node (lf 11745443982) (lf 121510263619740) (lf 3342691) (lf 11745443982))) (node (node (lf 43433863536647) (lf 14564270279) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 48930482233367) (lf 114912858316945) (lf 136905574121688) (lf 16241279043)) (node (lf 127005875298439) (lf 1777753) (lf 3424567) (lf 127005875298439)) (node (lf 7717937171) (lf 123709823844560) (lf 3178869) (lf 7717937171))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852171315) (lf 63229100089443) (lf 3408249)) (node (lf 11745239183) (lf 14027399305) (lf 15772442827) (lf 131951865233436)) (node (lf 50029725442067) (lf 132505178595473) (lf 1711438234930479196) (lf 13825253454)) (node (lf 3288670247) (lf 66526426882073) (lf 3391803) (lf 3288670247))) (node (node (lf 10134560903) (lf 21072592938) (lf 1892455) (lf 3408255)) (node (lf 82209907429036952849072140) (lf 128656552321162) (lf 62129722695761) (lf 1876131)) (node (lf 10403111055) (lf 63227757748243) (lf 3326211) (lf 15033172058)) (node (lf 90068884478223274941366282) (lf 52233044189259) (lf 3440975) (lf 90068884478223274941366282))) (node (node (lf 2885804043) (lf 1876181) (lf 127008761233574) (lf 15369109520)) (node (lf 14161207443) (lf 44535523106831) (lf 1666395641519685682) (lf 123156980039726)) (node (lf 1368227) (lf 14564368595) (lf 3391773) (lf 15436914790)) (node (lf 1417357) (lf 6510321749) (lf 3490139) (lf 1417357))) (node (node (lf 95117487743115) (lf 127007486173319) (lf 132506789159081) (lf 15704342552)) (node (lf 47832446984211) (lf 62127843434573) (lf 136905641320661) (lf 128655075131446)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 3359023) (lf 133057014022256)) (node (lf 26941189333009) (lf 6376087631) (lf 3506539) (lf 26941189333009)))) (node (node (node (lf 1204363) (lf 170427993702438) (lf 133606435250403) (lf 3506553)) (node (lf 13892706443) (lf 1663051) (lf 1941613) (lf 11678277678)) (node (lf 6107127819) (lf 132506252353737) (lf 1056863) (lf 131955220676686)) (node (lf 15637749927) (lf 53332287234073) (lf 3522875) (lf 15637749927))) (node (node (lf 13355835527) (lf 1417373) (lf 1612345848116297766) (lf 3539327)) (node (lf 114358941237388) (lf 7315628109) (lf 13577380161132188794928) (lf 15704809578)) (node (lf 1228942) (lf 102158438020455122562727954) (lf 3482023) (lf 15704342618)) (node (lf 129204361715851) (lf 12765570287955625001034) (lf 3162451) (lf 129204361715851))) (node (node (lf 9597722763) (lf 56630151028807) (lf 62129454243881) (lf 133050571571216)) (node (lf 15944596496403) (lf 12322848423588720590862) (lf 16309313747) (lf 128654538260526)) (node (lf 10773348927599370633250) (lf 16443449557) (lf 3178789) (lf 16108003440)) (node (lf 26941189316623) (lf 6241820701) (lf 3440993) (lf 26941189316623))) (node (node (lf 918828892453707914) (lf 1035945575462789254) (lf 1925227) (lf 10940022812)) (node (lf 118209782145171) (lf 53331750412305) (lf 13872528070710125199448) (lf 13825065027)) (node (lf 88859811084653856798556166) (lf 119311441649815) (lf 3506479) (lf 88859811084653856798556166)) (node (lf 62125695639569) (lf 53332555735073) (lf 3441009) (lf 62125695639569)))) (node (node (node (lf 1105927) (lf 12282388631) (lf 827491) (lf 3375485)) (node (lf 113811198697607) (lf 50033081278475) (lf 7584194637) (lf 13825761358)) (node (lf 1286173) (lf 8265082710607389065360) (lf 1056865) (lf 123159664394326)) (node (lf 1400875) (lf 136903762043093) (lf 3293509) (lf 1400875))) (node (node (lf 13745036271623) (lf 680003) (lf 128108608643239) (lf 95667175669776)) (node (lf 5570224147) (lf 13758980237) (lf 16175169744) (lf 16241680498)) (node (lf 53328528777233) (lf 117661972979858) (lf 3424519) (lf 15033213024)) (node (lf 1417261) (lf 1810525) (lf 3408215) (lf 1417261))) (node (node (lf 13624270987) (lf 56630151012359) (lf 66528037642281) (lf 11677319192)) (node (lf 117108525670547) (lf 114912858267791) (lf 1099011914909499570) (lf 12214362166)) (node (lf 1876137) (lf 1761367) (lf 3326245) (lf 16644874360)) (node (lf 1360112928808026126) (lf 123160135106764) (lf 3162467) (lf 1360112928808026126))) (node (node (lf 43431850270727) (lf 7047028807) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 118209782145159) (lf 62128917192721) (lf 1693423836756508760) (lf 15435874371)) (node (lf 127005875314855) (lf 118761685926038) (lf 3506485) (lf 127005875314855)) (node (lf 7717953587) (lf 106390194929471083827036192) (lf 3359091) (lf 7717953587)))) (node (node (node (lf 2617434119) (lf 2039991) (lf 1876195) (lf 3473789)) (node (lf 44531361898509) (lf 129206509478091) (lf 132507057873069) (lf 1335386)) (node (lf 10537361549) (lf 50033618231379) (lf 3162371) (lf 128657222615126)) (node (lf 3154468875) (lf 136904298930389) (lf 3162443) (lf 3154468875))) (node (node (lf 109962438189190) (lf 1745097) (lf 127558852821158) (lf 117657408552976)) (node (lf 10134659219) (lf 15906611405) (lf 64329148555347) (lf 11677491246)) (node (lf 319523) (lf 5973385299) (lf 3375385) (lf 131956428636256)) (node (lf 7315267629) (lf 53332555816989) (lf 3359067) (lf 7315267629))) (node (node (lf 15944059559947) (lf 127008023060679) (lf 136904835915977) (lf 737304)) (node (lf 47830433718291) (lf 114363102445710) (lf 7852679221) (lf 123157516910646)) (node (lf 30239724216359) (lf 48934106488855) (lf 3326247) (lf 136354877866086)) (node (lf 11745411214) (lf 6510338139) (lf 3424615) (lf 11745411214))) (node (node (lf 9731956875) (lf 15638012103) (lf 15906726115) (lf 10469810204)) (node (lf 10330573015638421454868) (lf 123709085573321) (lf 1990891) (lf 16643981379)) (node (lf 6715398561535624495238) (lf 53332287348821) (lf 3473719) (lf 6715398561535624495238)) (node (lf 92487031301390908245950482) (lf 15101296856) (lf 3277173) (lf 92487031301390908245950482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db632181eb0d8d 0x1dbe11982390859 0x1dc609f8145085d 0xb723b9c2830491) (w 0xdca3bac2e104f6 0x15aa3bbc42d0496 0x112c3a147798c16 0xe44334477b8e76)) (q (w 0x18223bec7690e7e 0x182c2f7477f8c16 0x103c21e47818c12 0x159e31285668f07) (w 0x14423c2c44b09dd 0x18123c3c5350c46 0x182427947898c4a 0x18942e646098a5a))) (q (q (w 0x1e3631286228f17 0xfdc3c7c5110b9a 0x161631285848f23 0x1e4e3ad82f70c91) (w 0x18123cac52f0bc1 0x1e5e288878d8f1a 0x1e242bc47998f0a 0x1e6e1c8865c8f13)) (q (w 0xb7a3cec18f08d9 0xac43b9479f8056 0x17aa3d1c2df0f43 0x12c43d2c6230c4a) (w 0xa8412447a78a22 0x14ee2e9853a8f53 0x17aa3d5c16703a1 0xe1c33047ad8ace)))) (q (q (q (w 0x1cc41df86868f5f 0x1ece31685108f63 0x1ed61ef83e10e29 0x1ed438b83e50e4d) (w 0x1e8e3d182e08f6b 0x15d23dbc1a103a5 0x7fc2a785758c26 0x10e423547b9829e)) (q (w 0x138c28447bb84fe 0x115c25647bd8a26 0xa0c1bc47bf83d2 0x1e0425647c184f6) (w 0x144c248844b09ee 0x1f1622c84b48f87 0x100a3e3c3470f41 0x26409647c98606))) (q (q (w 0x1f3634d80148f97 0x16a22e8c5d30ba1 0xc3c20145a98be6 0x16ae2e985aa8f9f) (w 0x14b42be47d18ade 0x16fe31285be8fa7 0x14c42c647d58b9a 0x1f6630d85868faf)) (q (w 0x523ebc7d70b8d 0x16fc30b469f8d3e 0x1a8e35180148fb7 0x8ec3eec5290b31) (w 0x98c16d47df8aae 0x18a631485108fc3 0x1c0a3f1c17903b5 0x1c523f2c6c50132))))) (q (q (q (q (w 0x1c0a3f3c3e707d2 0x15b23f4c69f011e 0x23c38247eb8a5e 0x159c30b47ed8d46) (w 0x1fbe17c82488acf 0x1fc636d83e50db9 0x1fce38d83e50e55 0x924353c6a70029)) (q (w 0x1ce41ef872a8feb 0x1fe631285788fef 0x16e2298c5310b01 0x18942da45b98c16) (w 0x17d23fdc6050b6b 0x523fec4b10a66 0x17cc31546938d26 0x7542b6c5110ada))) (q (q (w 0x200629985708fff 0x6a40ee480383aa 0x1b6c1c186ec900b 0x16d42e648078dbe) (w 0x202e30d86189013 0x772406c08f0259 0x1a6c0ad480f8132 0x165411d469b8e36)) (q (w 0x53c29485569023 0x155e046812c8a53 0x204e0a3814b0435 0x15ea40ac0990261) (w 0x206611488178fb2 0x18942d1481b842a 0x207616785cd0b47 0x16dc40fc61b0b81)))) (q (q (q (w 0x10c2411c3b11043 0x1c72412c52d0bbe 0x1d0a413c72108b2 0x15f2414c5170a26) (w 0x145433447798ef2 0xb6c15982489057 0x5e40f0482d8802 0x20c6191872c905f)) (q (w 0x112c21848338eba 0x20de3478014906b 0x52409c8130029 0x51c0c046978d2e) (w 0x12d4142846a8303 0x174c3164839896e 0x20ee14484b88c5b 0xac418d483d8506))) (q (q (w 0x17c629785f08637 0x20fe36183830da9 0x210633e83c50e4d 0x210e21182bb0945) (w 0x1e06255878109ed 0x8aa422c26705bd 0x55411148478342 0x17ee30585fa9093)) (q (w 0x17da425c2b1054d 0xaec25046258c4a 0x55c0c984b9096a 0x1b740b3872c909b) (w 0x214630d857a909f 0x181427b48538bf2 0x3cc076801490ab 0xb8c25b872090af)))))) (q (q (q (q (q (w 0x216e21184a090b3 0x143c248844b0f01 0x21763bc81d68f03 0x217e38283e70e4d) (w 0x153c430c6130a3d 0x68c431c14f000e 0xe44279419b8336 0x219630d85f88347)) (q (w 0x219e26288530421 0x15ec279835d0421 0x17e429a852b0c0a 0x13ca1aec50f0bee) (w 0xd841ac82110f12 0xd66287835d098e 0x8521aec1a103ad 0x1a1b0c4c510a6))) (q (q (w 0x9ba28fc5210a3e 0x182430e452184f6 0x17e640585ec8bef 0x131a304c03305bd) (w 0x214e0fd878989b6 0x1486170852105b9 0x21a62c3861b0ad1 0x1c0a435c1a10da9)) (q (w 0x217e42f83df07c6 0x922436c1670425 0x7ec116486f8602 0x21ce0b381d690e3) (w 0x142a299c5330b1d 0x36c098458f89b6 0x21de0b3843290eb 0x104e0a6841f0825)))) (q (q (q (w 0x4ba43cc5850c2d 0x14bc2bf487b812a 0xd6626d835890fb 0x12c243fc44b10a9) (w 0x13da440c2f703d6 0x205c10748838896 0x221e0fd84c8910b 0x222602c80550259)) (q (w 0x179240bc817044d 0x222e2c585e58be6 0x1782446c1c303b9 0x7ec114487d90fa) (w 0x22460d0847a911f 0x68423d888b0455 0x178e30d85e29127 0x222e115888b08f1))) (q (q (w 0x74a44ac533044d 0xf7c3f447ad8f5a 0x217c16180950fda 0x22660b3820e912f) (w 0x1cb244dc48f0965 0x16ba44ec73b07be 0x227e2ca85af8c26 0xff22cfc6130b3d)) (q (w 0x26441b48a18606 0x112427b48a3812a 0xa2c05848a58972 0x22a62878882914f) (w 0x1432455c15d0425 0x112427e48ad8922 0x22c6075812a915f 0xddc12d83950491))))) (q (q (q (q (w 0x9f413648b386f6 0x22de1bd8377116b 0x22e61cc825b06f1 0x177a45dc491095d) (w 0x6340c045df8c16 0x22fe13182e0917b 0x922460c39507fd 0x1f041bb88c3869a)) (q (w 0x26416e48c58572 0x232612d82da918f 0x12b23e3c7c706f1 0x11ce0e8842f08e6) (w 0x232e1ca83990491 0x922466c26506f5 0xff41bc82b104f6 0x84c3bc81d0919f))) (q (q (w 0x234618184b68ef3 0x1702469c3a10491 0x232c1bc45c190a2 0x235604a82e090a3) (w 0x13f246bc3490491 0x186428544e989d2 0x2366303852b8a56 0x200c30848db89e6)) (q (w 0x2376064812a9007 0xe1c27948df8436 0x21f643e821291c3 0x178423948e38862) (w 0x14b429785eb0ad6 0x15e42be857f0a6a 0x59c287844b0426 0x13f40c9846888e7)))) (q (q (q (w 0x14be0f584728a5b 0x14d627e835307fd 0x12b22bcc5e508f5 0xbfc3f744298852) (w 0x74c2b3850c8afb 0x178628781a10922 0xb823f7c1c91085 0xc0c16d48438132)) (q (w 0x59c40188a891cb 0x15c63fe85709007 0x1ff634f83e50f99 0x324454c8bd0435) (w 0x23a6075812b11cf 0x1caa32ac6550029 0x1432475c70907ce 0x1fc05748ed8c2e))) (q (q (w 0x1c430859491df 0xf401b85958476 0x3fc08080d3019e 0x7e443148618266) (w 0xf9c39a48f183ea 0xd241ff48f38e26 0x5247bc37711eb 0xf9c34b415182a2)) (q (w 0x7ac40148f98d3e 0x23f6187824891f7 0x1b6247fc07f0259 0x197a480c6dd07ce) (w 0xffa481c65b07ce 0xe8c482c4030572 0x1c02483c23d0486 0x24263f3870307ca))))))) (q (q (q (q (q (q (w 0x4b4485c0c3025d 0x1f7e3ef814e921b 0x243e200828307fd 0x244636083e90d85) (w 0x1cc439784730e69 0x19e2239c6c50e5a 0x1cb2489c7150216 0x1b1248ac71d07ca)) (q (w 0x197a48bc6c307ca 0x143248cc65d07ca 0x143c248891b878a 0x1c841f28730923b) (w 0x104620f8410923f 0x248636083e30d8d 0xf6a491c0c701f1 0xfda1ecc3d90486))) (q (q (w 0x23c09743db85ee 0x249e21d8412924b 0x13ca494c30b0801 0x136c3c6c5110f1a) (w 0x24b63c783f29257 0xebc497c81f0c4d 0x145c1de89318a22 0xec080493387be)) (q (w 0xec42e08210926b 0x16522e0c32303f6 0x111249bc291052e 0xdda49cc28504f6) (w 0xafc250493b8736 0x24f624884768943 0x6440148281007d 0xa0622c84b88053)))) (q (q (q (w 0x24fe192831f0b29 0x23f2469c39f11a5 0xaec24648fd8612 0x1e8614187a10492) (w 0x2c40578025007d 0x2506131837a804b 0xb724a1c3bd0765 0xfca4a2c05b00a6)) (q (w 0x16823eac3b10faa 0x1c14e85270b22 0x113417a84aa928f 0x14c629885ba85eb) (w 0x44c33849498422 0x18b42dd494b826a 0x189c288462d8a22 0x253e1e6892c929b))) (q (q (w 0x195a4a8c3bd1259 0x186c31349538722 0x255628886278c32 0x166411d49578a0e) (w 0x25661c386568b33 0xb824adc2e307f9 0x1e2c1f8495d811e 0xe1432b46238c46)) (q (w 0x16ee2e985ba8f17 0x189e28886270a19 0x18ba4afc2e30595 0x2586288822d0a66) (w 0x160a4b1c8790a19 0x84431785838b26 0x259e07289658a22 0x25a61b9803306ed))))) (q (q (q (q (w 0x25ae16e802f05b5 0x14424b6c78b0d85 0x1864286462b8c56 0x9b41b946198c36) (w 0x25ac137496f92d2 0xe6c296496b85b6 0xafc15d83fc92e3 0x1e963d2851092e7)) (q (w 0x1186230818d087d 0x25d625585f90a0d 0x10f421f803504d5 0x25e6133844692ef) (w 0x1e7621e879d088d 0x161e2c3861b1299 0x116427e497b8456 0x1a3e347885692fb))) (q (q (w 0x100242bc29f12d5 0x165c11d497f85c6 0x8ec3ee855e8b2f 0x1f761cd896e8abf) (w 0x8ea311c6230a21 0x174c2e3423b913e 0x1b343cc86d08b8f 0xe544b7489f92b2)) (q (w 0x2446490891112b3 0x25722c3c5870451 0x1e3c1fa49218546 0x144449783b08f1f) (w 0x100a4c0c10b125f 0x188a4c1c401069a 0x94c165498585c6 0x26261318372930f)))) (q (q (q (w 0x4ba4c5c4590965 0x10424c6c12b00a6 0x52c1024411829a 0x5fe0a3817e840b) (w 0x6c220ac14d0829 0x5240d941b18292 0x6d60a481b48367 0x1eea0c1c1470305)) (q (w 0x52c10147bb8842 0x13ae21284ea8407 0x11b2234c42108d1 0x108c251446d8842) (w 0x11ae210846a8947 0x69a451c08f1145 0x14643c241a78282 0xa7611a829c8f0b))) (q (q (w 0x7fa272c41d09c9 0x4fc0b641ff8286 0xcbe11b832e82db 0xcb2195c2370655) (w 0x4fc0b8432d846e 0x5be09f816e82e3 0x102a12cc23304b1 0x514204440b828a)) (q (w 0x10360a2840c8813 0x250a0d1c51b0345 0x14643df494387be 0xf6e28e83da8f7f) (w 0xffa3dcc1430f71 0x8d44a3498f87a6 0x66e0a0819a928f 0x254249bc235126d)))))) (q (q (q (q (q (w 0x8dc49f499187be 0x1f561ef87d4927f 0x1a292c525000d 0x148c00345278a4e) (w 0x8e29b8022800f 0x53a291c54f029d 0x154c0a745378aa2 0x53e2aa814e8a9f)) (q (w 0x8220e0c5650381 0x18bc28842098aee 0x151e30d85468a23 0x702011c60b0045) (w 0x174c2a141c18be6 0x15262e985488a87 0x152a2a2c5930a89 0x184c2eb454b8b26))) (q (q (w 0x154e309859a8aa3 0x15822aac6130ab1 0x185400345598c26 0x14de30a8536800f) (w 0x17622a7c6030a9d 0x172c2ce45618bd2 0x15de2e585b08acb 0x165a292c5cb0a49)) (q (w 0x16442b145938b96 0x149e2c885268ac7 0x520a3c1470029 0x4f400a414d829a) (w 0x5260a48014827b 0x520a5c14b0029 0x1a9400a415382a6 0x165e35580148b23)))) (q (q (q (w 0x522cdc6b70029 0x19bc00a459d8d66 0x172e35d80148b63 0x522e9c6af0029) (w 0x340ad40158c6a 0x46008815a801b 0x102a009c01302b5 0x8e4204415b8472)) (q (w 0x102e11c840c8813 0x10220adc41702b5 0x105c2054409882e 0x103620f84148817) (w 0x264220ac18f0f75 0xf942e045d78a2e 0x176614a89868b83 0x124425545e98d82))) (q (q (w 0x13fc367844b0be7 0x182e40f85a48c07 0xf4c338810b0b0d 0x25fc301461383e6) (w 0xb8c18185e88c2b 0x55423584b88c37 0x18d625b862f90b6 0x17c430a86d10c36)) (q (w 0x1b54309862b0b52 0x1b3c36286cb0492 0x1b34361891709fe 0x185608582288c27) (w 0x186c1fe83d30ce2 0x18ac4a685a90fb2 0x245c309839f0a5a 0x1b2c12486cd0d86))))) (q (q (q (q (w 0x7cc27f86cf0d8a 0x1b4424788d08c27 0x253430b891d0a1a 0x42c11487d90b0a) (w 0xffc1db83d30ce2 0x19be0f984ff0d9e 0x25ba352c2170405 0x92430983950cde)) (q (w 0x104426b86c50d96 0x2064108461389fe 0x1b0c33880e50216 0x3141aa837707a6) (w 0x1af410186570182 0x144c36a839f043e 0x104426b81f30c26 0x13fc36286cb0492))) (q (q (w 0x16a430d889e8183 0x1b1436189170c56 0xd561fe85130d9a 0x12ac2f7877f09e1) (w 0x2284368844b0922 0x144c171835512de 0x139c1a986d507fa 0x1b3406084d9069e)) (q (w 0x13fc36786cb0492 0xd561a388f48183 0x30636582490182 0x184e008800d0295) (w 0xb8c18486030da1 0x19c41ea84010c07 0x25342f887d90c2a 0x1b1448b861b8c56)))) (q (q (q (w 0x4ac06488a28cdf 0xbe4416836f025e 0x1b2c30d83e70d82 0x19bc48281f30486) (w 0x30420884d703e6 0x186e36684ff0d8a 0xf541d8810b0ce1 0x1aae200866f876e)) (q (w 0x1ecc2f885c70c06 0x180e18e86d50c56 0xdac1b882b3119d 0xbe445182df05ba) (w 0xf9c48b86c1066a 0x1b2c36a861b0c06 0x1b1406082430d9a 0xb8c17c85e88c07))) (q (q (w 0x19c41ea85e98802 0x25342d487d90c2a 0xe6c36189170c56 0x1b3426b81f3120a) (w 0x1b3c36280c10822 0x253230dc60309fe 0xa5449846af903e 0x1ade48280c08d67)) (q (w 0xd9407288a90d79 0x31c06687b30b76 0x245c19b86570016 0x1adc1be839b0d86) (w 0x90c301861b063a 0xafc25b40cd8182 0xc2420083090c07 0x30406685150da2)))))))) (q (q (q (q (q (q (q (w 0x114422987de819b 0x30412184ea88a3 0xac07c4453819a 0x1aee1db850a8c37) (w 0x18ac30b85a90bd2 0xe6c36189170f0e 0x30436684530d6e 0x136427f86cf0d8a)) (q (w 0x1e942574453819a 0x1ade28986d48bd3 0x30435b84f91209 0xd92060c0cd08a6) (w 0x1b42066c4f30ff6 0x842229c3090a2a 0x4b235bc5f50b06 0x1fee03887bb820a))) (q (q (w 0xb6c40cc057054d 0x2624360489f85be 0x24f42f2862a919f 0x245a47ac6cf0da2) (w 0x1abc1d9491d8662 0x19c44c3c10b1263 0x264614a83b707a6 0x42c28687db0765)) (q (w 0xcc0974993878a 0xb2c125879c932b 0x1ecc47a85ab080a 0x263c46989978d96) (w 0x12444c9867112fe 0x1b044c882950da2 0x30436582490d8a 0x25f24ccc4ff0d9e)))) (q (q (q (w 0x9342ca499b89ce 0x13c092499d84aa 0x24fa4cfc113025a 0x4141d983b50786) (w 0x9340388073025a 0xb2c166863704aa 0x1b2420082e3062a 0x1ecc40f85ab0d1a)) (q (w 0xffc1ca86c3129a 0x1b0414a89911332 0x1b2c12484ff0d9e 0x124431349918d8a) (w 0x266636786d10c4f 0x10d426b81f30b0d 0x266418188e50972 0xd241a983b7051e))) (q (q (w 0x23961e986710216 0x264c24887c90da1 0x1b3c1e9867111ca 0xf0c28648e587fe) (w 0x11540f685290b32 0x12ac257863708ae 0x1b2420082e3060a 0x17ac3de868d0d7e)) (q (w 0x12444a687871016 0x1b1427f86cf0da2 0xc0c20049a18daa 0x23941a688d31342) (w 0xcf406084ff1322 0x239636286cb0492 0x245c1f38395119d 0x30436288e5123a))))) (q (q (q (q (w 0x12aa472c6cb0492 0x2fc06c47a58f4a 0x24a206cc12b024a 0x1f84360491d87aa) (w 0x20da4c8c28f052a 0x26860088013001a 0x268e224815d0889 0x21d24d2c24d127d)) (q (w 0x24fc1da8365020a 0x1c400e8073049a 0x16ac2dd82cd0596 0x25343d98295103e) (w 0xc2c17c86370d82 0xaa434686c905c6 0x45200ec37d0d9e 0x264448348758016))) (q (q (w 0xae406084ff0d9e 0x42c1db893111ca 0x24c647283d50ce2 0xbe43608295132d) (w 0x239406082e30612 0x24c420084ff0d9e 0xe6c00e86c29263 0x13fc4728931120a)) (q (w 0xedc1408998803b 0x13fc498801d0802 0x12442f4401d8182 0x24c618e83648bd3) (w 0xdea00ec01d0d89 0x228c0768991866a 0x1b0417c826305be 0x74362891707ce)))) (q (q (q (w 0x266a00ec0c111ca 0x1b4436a88e5873e 0x1b2c12485150a26 0x1b524cbc01d0182) (w 0x145436885130502 0x744cb84530182 0x114e1948936803b 0x142a4d3c7db0761)) (q (w 0xf9c46749a992aa 0x332467c6c5122e 0x269c28540cd81ca 0xedc4d449a78216) (w 0x1b4c36a84db1357 0x112c27849ad803a 0x26b446786cd135f 0x1b44285861d0efe))) (q (q (w 0x136c1a4834d076e 0x92400e86d30daa 0x554235461d8d96 0x26c625b84b90942) (w 0x26c4451848305b9 0x22cc18180ed096e 0x26b448b88cf1222 0x9241a4834d0c3a)) (q (w 0x9bc16f44838d96 0x187615380570012 0x142c30a84c10761 0x185c3ec881f135b) (w 0x26c60858787129a 0xedc338801d0da6 0x1b2c12486c507a6 0xb7415185009367)))))) (q (q (q (q (q (w 0xc0c07688a3106e 0x24441bb89690a5a 0x120c4d98917119e 0x741a6834906a6) (w 0xd92241c6cb0492 0xb40a348cf81ca 0x26ce12689369223 0x20c09749b584aa)) (q (w 0x25a40618836936f 0x120c1ff49b986ee 0x269e1e289a69377 0x95412680df126d) (w 0x26fe06d812e937b 0x270624c84970fbd 0x4144e1c0db0255 0x1b4c49586d4938b))) (q (q (w 0x26ec4e3c37d003a 0xffc1ca89169393 0x272424186cb0492 0x272618e83768907) (w 0x12d24e5c3c51361 0x42c4d649cd893e 0xe7c4dd49ad878a 0x120e36582490906)) (q (w 0x120a4ddc39f07fd 0xc8c4d349cf920a 0x2746017837a934f 0x273a4e9c4490965) (w 0x1b2c4d049c7938e 0x8ee11d832c9343 0xd8c1d782c507e1 0x1ecc2dc881f0ba2)))) (q (q (q (w 0x10fa162c629129a 0x188a4eac44902ba 0xc8c16249d785da 0x414038812893b3) (w 0x277626d89a893b7 0x27724efc4910a0d 0x254c4eb49e1877a 0x278436a49e38daa)) (q (w 0x92c18e837293c3 0x31c19c49e5875e 0x10f24f3c37906e6 0x1b524f4c25f08b6) (w 0x13fc36949eb92a6 0x8ec1a1850693db 0xfc405d82eb05ca 0x207c40585d10766))) (q (q (w 0xa54359894d0f66 0x1b2424789ed0d9e 0x27b24f7c3570d7e 0x274c27749f193c2) (w 0xbac172823b0686 0xecc1f880bb05c6 0x1ecc3bf881f0ba2 0xa543598629129a)) (q (w 0xd5c4f789f10d9e 0x278436a86bf0d92 0x278e4f186d113d6 0x9541b3801905a1) (w 0x11f4129815a93df 0x147c022804b05a2 0x164c40885db13de 0xecc1f882eb05ca))))) (q (q (q (q (w 0x207c2f185ab0ba2 0x18a44a687b30b72 0xc7c4f686cf052a 0xb1636182c5064a) (w 0x1a3435f86c913c6 0x27861de89eb13c2 0xb2c02480190a4d 0xcbc2d98019859e)) (q (w 0x1261b18367016e 0xcaa197c1350cad 0x16ce26284c3017a 0xe924f1c5db0811) (w 0x92c1bc49eb84fa 0xabc156847693e3 0xabe4f086c4855b 0x2786223827f087d))) (q (q (w 0x12e24e9c9d30859 0x9a41bc49f38892 0x986130824893eb 0x243a4fbc8fd0801) (w 0x1b4c26d89c71356 0x26ae15786c70daa 0x20ec20149c789fe 0x7411f86cb11fa)) (q (w 0x20ee15786c71356 0x20ee41d89c71331 0x7441d83b7121d 0xabe15786c71356) (w 0x1b3a41dc25306c5 0x12aa4d5c4ff0922 0x27da173c2e7092e 0xc2424148c19182)))) (q (q (q (w 0x279a4e3c3fd061e 0x279a4fcc23f04f6 0x12e212fc23f04be 0x3cc1bc49fb88b6) (w 0x1fc09c863693fb 0x4ac096868f0cae 0x3b44b649ff8d86 0x4b4015807f106e)) (q (w 0xd2c06c4a018256 0x280e038812c8697 0x10fc21e803502fd 0x816102821a940b) (w 0x20da503c0f102fa 0x28264b4837701da 0xe761ce83970491 0x282e21e827d12ed))) (q (q (w 0x25f4506c35309d1 0xae43b94a0f88b2 0x118c2744773869a 0x12742594a11847e) (w 0x117e22f84e89427 0x14a426f81f70989 0x141a50ac68d0d92 0x28542cc83c709ba)) (q (w 0x12ac25781b9089e 0x124414982f508f2 0x1b2436888f505da 0x185c2f584070d7e) (w 0x178c31485fb0f0e 0x15720dcc6cf129a 0x13a20b6c16d0a4a 0x130a17ac23f050a))))))) (q (q (q (q (q (q (w 0x27622aec6290bf6 0xef43698a158f16 0x268250bc6c70d8a 0x12d423f849f08c2) (w 0xc744dc4a1988b2 0x27fc08281130762 0x17342e3867107ea 0xef43c387b31362)) (q (w 0x1b1436989b98d86 0x285c50c86d105da 0x1b1250bc6c7055e 0x175a50ac6d3142a) (w 0xec408289ff1402 0x18dc508896f063a 0x26e417682ef0da2 0x171c15782c30d96))) (q (q (w 0x285436186d30f66 0x1b1c50b86c5077a 0x171c33789c69373 0x1b2c50884830f66) (w 0x1b4c19182af1372 0x90c241466f8d8a 0x2d400c49c7847e 0x17742c9824d06d2)) (q (w 0xa5c0b640198bb6 0x2d40c3801f041a 0x94c1b484310596 0x130c26380190812) (w 0x256c25884ab0a0a 0x1afc36483b70782 0x6617383230d1a 0x271c365845f139d)))) (q (q (q (w 0x2d64dc801f855e 0x1b3412989c306d1 0x641d88105016a 0x16ec2e385df0bf6) (w 0x1ecc31485eb0b56 0x13a436884490f0e 0xabc23786cb0cde 0x1b4c19189b9138e)) (q (w 0x9fc4e740198d8a 0x271c4f386cb09d2 0x26e415780190d86 0x124425f89748033) (w 0xa5436888f505da 0x1b4c36283bd0d66 0x124c2ca40b58d9e 0x11dc12b824f0096))) (q (q (w 0x1b34203842d08fa 0x178c4a180b508b2 0xc8419485c70bbe 0x1acc3d98629129a) (w 0xabc34686bf0d92 0xef436782950da6 0x1b42025c4490d8a 0x141c2478491096a)) (q (w 0x1e1c30b84fd09b2 0x1b141de86cf055e 0x2d600c86c70096 0x2d20b6c3b712b5) (w 0x279c361401f803e 0x123c4e9824b04a6 0x177c2f188fd08ee 0x101c314894d11ea))))) (q (q (q (q (w 0x1b4c365801f0d9a 0x1b1400c86cf052a 0x114a00cc0b5138e 0x2e449b401f8642) (w 0x7c26184c909ba 0x18dc18684b8803f 0xe7432b85d70272 0x276436886c308b2)) (q (w 0x1b4c15786cb13ae 0x1b141de801906fa 0x127425b40b58d8e 0x1b4436182e3073a) (w 0xef44eb89d907e2 0x641be82af0d96 0x1b143c385cd0d8e 0xc8c41d41878da6))) (q (q (w 0x1b1c0c3804a841b 0x93e17184ba8097 0x1b1c1de81b907e2 0x641be87870b9a) (w 0x101c23b848f0096 0x1b34369894d0bc6 0x61c3678295016a 0x13ec157404b8d8a)) (q (w 0x93400f40b58032 0xd8c1d783b101c6 0x16ec2e385fb06ca 0x7e19187b30c52) (w 0x4aa0c3c8fd1425 0x24dc1da81b9820a 0x36c06f80e3049a 0x171c1e0836506c6)))) (q (q (q (w 0x10143d9801f0b76 0xb0c34686c91416 0x1b0c191865706fa 0x64157804b0736) (w 0x7e05a86c50da6 0x1b3205ac62d0419 0xe6c36180b5003e 0x1b1400c837d0096)) (q (w 0x281200cc2af0da6 0xa0c4fd401f88c2 0x250c08289fe8097 0xa543d985d70b8e) (w 0x641ab84ff0d9e 0x6212bc37d0d8e 0x95c16242e789fe 0x1a3435f86c9077a))) (q (q (w 0xdf43638019097a 0xb1617685f284af 0x226a12bc2570d89 0x185c1f8850705c6) (w 0x1e1c190c3bd0b9a 0x1b4422c897d09b2 0xef412b82af13ae 0x13fc36744538d8e)) (q (w 0x17ac162c2c508bf 0x112422c87870da2 0x11863638019055e 0x8ec17582750595) (w 0x124c4a1833f0176 0x13fc36782950d66 0x171c27e84d90a0e 0x1e1c3d986170b56)))))) (q (q (q (q (q (w 0x6425e86bf0d92 0x1b1c1de8257055e 0x25ba229c46108a6 0x12fe36786b3063a) (w 0x17ac36382c50da1 0xb1600c84490f0e 0xb1423184ff097d 0x95c15780190586)) (q (w 0x114c36186c7077a 0x13644d58506858b 0x6412b82c509fa 0x185c36383bd055e) (w 0x9d411d44538f0e 0x93c1f882cb067e 0x1acc24989430176 0x1b4417386cf052a))) (q (q (w 0x1364283848f08a6 0x16ac2e382c509fa 0x1e1c3d985cd0c2e 0x6425e86bf0d92) (w 0x1b1c1de8257055e 0x11400d8594849f 0xc7c19282eb05ca 0x1acc2ec894305a2)) (q (w 0x171c2d583bd052a 0x10c422f82530f66 0x18a436685df04a6 0x1afc364844908c2) (w 0x11636380190d1a 0x95e12b84fd055d 0xc84259835b12bd 0xef430b8507091e)))) (q (q (q (w 0xa5435984910da2 0x136428382e70d9e 0x1ecc30b85ab04ae 0x11436383bd0f0e) (w 0x100a022c6c5049e 0x11400e83a1050a 0x1b3a127c2af0032 0x185c283849105ce)) (q (w 0x93c27e84d90f0e 0x11400c801d0742 0x118c25c424f855e 0x93c36888fd04af) (w 0x6400e89c70d96 0xffa127c2af008a 0x741d0824f076e 0x661578019008a))) (q (q (w 0x414022c0890259 0xd944e283b0849f 0x10f213ac5bb0b8e 0x1a3c09742af84c6) (w 0x27fc31b894b0112 0x9f44b542c58272 0xd5c16242e785b6 0x1b0432b892d058b)) (q (w 0x114e36383218032 0x9d43d9445f86fa 0x117c36182758646 0x117e362837d0da6) (w 0x2822162c2c50cad 0xebe1d78461863a 0x92c36684070859 0x13a616d87e1097f))))) (q (q (q (q (w 0xc744c484bf06e5 0x12fe274828f1266 0x3b4274c1110255 0x1b0416e88a30a0b) (w 0x1184499462d8032 0x19c4316828f0546 0x1b3c00c86c11362 0x6436084bf08c3)) (q (w 0x1b4c31485df0892 0x9943cf8378897f 0x1b4424884608c5b 0x185c283848f0966) (w 0x13f426c86d30f0e 0xb141fa4461897e 0x118417187870b9a 0x6436086c708be))) (q (q (w 0x20442cf829c858b 0x1b4c3c5827488bf 0xb1636382c50d86 0x1b12230c385119d) (w 0x8412c42c5858a 0x20da25fc36506c6 0x3bc4a0459f8c5a 0xc864a983208c6f)) (q (w 0x19be16286d50d8e 0x1b4c36182750d89 0x1b1c162866f107e 0x5fa162c4ff04eb) (w 0x1804272466f805a 0xb144cc46018b26 0x1a3615988c2858b 0x24c2347c4490889)))) (q (q (q (w 0xa8c16e46bf81b6 0xcd407783768d93 0x1f8415a84b28f17 0xb723cfc2fb08b2) (w 0x1112150c2a1011e 0x12e241dc24b1156 0xa7c16d48c3860e 0x21be17d886e919f)) (q (w 0x25f44c484cd055d 0x85c26b48f588b2 0x85e19884e706ee 0x167e17d82a10b3d) (w 0x24c6124830104ad 0xdda464c3011191 0x8f442b494b866a 0xcbc06c867090af))) (q (q (w 0xadc36283b3020a 0x90c4b5828f0566 0x18744b542b7847a 0x171c15b8931047e) (w 0x1b2c140892d0f66 0x261400c86c109fe 0xb1413a86c708a6 0x20dc1508930856f)) (q (w 0x1044365878b042e 0x18b436a84ff11ea 0xcbe00c86c106fa 0xebc19a84710eed) (w 0x112436282a10b3e 0x185c286848f0966 0x177c3d985c70f0e 0x1b3c47a86cd0c52))))))))) (q (q (q (q (q (q (q (q (w 0x1b0436a837d09fe 0x31410142a18032 0x139c1d7c37709ae 0xcbc15089310662) (w 0x23d427f84110d96 0x6436086d506fa 0x139c10b83ae8543 0xa8417d89310662)) (q (w 0x1b2c47a84ff0822 0xdf436a80190d82 0x9d436382b712da 0xb7a10bc2c50daa) (w 0xa8613187e11032 0xb8415bc05b0259 0xad615a862e85f7 0x2684197c1c9096d))) (q (q (w 0x12da1d7c4b908ba 0x1b041d7896b056a 0x261427f84ed0032 0x12d215ac4ed107e) (w 0x9fc25c43af88ba 0xc0411e84ff113e 0x9d43638321056a 0x85c00c86c1058a)) (q (w 0x9d615988d6842f 0x1b1213fc79709ed 0x85e3638217077a 0xce215ac08905bd) (w 0x31c4c442c5868e 0x2502190c26306f2 0x1e72229c0cb0186 0x13ba238c43d0512)))) (q (q (q (w 0x22416e459f8c0a 0x18be19183648c3b 0xdca367c32306c5 0x10023bbc25b066a) (w 0x1b0410b89c70afa 0x33240cc6cb0032 0x21fa066c4db0646 0x3344f648378f0e)) (q (w 0x228c08888b10d7a 0x195c36a837d0d8a 0x227c46988cb0d86 0x120c201827d05be) (w 0x271c2be881907aa 0x1b2c00c86c1042e 0x19c44e586c4819b 0x1f5c1154483819a))) (q (q (w 0x20fe07282129033 0x271c2be83dd0801 0x33436580190d82 0x120c369801d047a) (w 0x9f444f4019842e 0x33608583b0803b 0x92210bc3231301 0x145c363448386a6)) (q (w 0x16dc40f86aa90ff 0xe6c3618323041a 0x1b34365837d11a6 0x118c22c80c10da6) (w 0x145436885130daa 0x1b0436284030032 0x1b4425c801910fe 0x1702060c0190a2a))))) (q (q (q (q (w 0x1af436180e50216 0x19c410f86570fba 0xffc1db83d30692 0x23f41cf86c508b2) (w 0x1b4c28986d50d96 0x3041878309132e 0x6428a86d110fe 0x1b541cf8534841b)) (q (w 0x23f410680190a26 0x1b2c28a86d10182 0x179a060c01910fe 0xafc259420d8b56) (w 0x3942e045358492 0x170628b80188b6f 0xb9e15f898b05cd 0x234c1cd84010566))) (q (q (w 0xc0c28986d50d96 0x30400c85150da2 0xc0c20185c10d8e 0x6406085150da2) (w 0x234a00cc5c10d8e 0x22409740c185f2 0x138c27089c08b83 0xc406381468bcf)) (q (w 0x1aae1c286588ce3 0x1b2e37683910cb1 0x1962366c1110d25 0xfc2368c6ed070e) (w 0xc40a4481d903a 0x4d432c487f80b2 0xb8417e82a69147 0x115422b89c085fb)))) (q (q (q (w 0x1b3608986cc91eb 0x922498c0b90f71 0x1a4a4a9c3d507a6 0x256e37180130022) (w 0x256a3eac3bf0fa9 0x414115495b801a 0x25ae04882e092bf 0x208a4b6c347066d)) (q (w 0x76a411c6cf0646 0x61c4694975836a 0x5d421f4981873e 0x256e371895a932f) (w 0x256a4ccc3050801 0xa3401249a1845e 0x60a0cac0b1032a 0xbc1bc428d831e))) (q (q (w 0x5d40ed49ab825e 0x26e600780f89363 0x270609281c700d9 0x1a4a4e1c10b108d) (w 0x22b24e5c0c3128a 0x13f24e7c84710f2 0x7ec26249d3941a 0xdcc338837893b3)) (q (w 0x27b60fd82108ce3 0x11aa4ffc1551071 0x15c40ea4a0189f6 0x6843d645718a1e) (w 0x26442f47ad9176 0x21c60cb88709413 0x1a8a162c2c506f1 0x3140a54a0b81e6)))))) (q (q (q (q (q (w 0x283607987b48297 0x7740c181550369 0x284e0ee805903be 0x212e421884b05bd) (w 0x210c3e3c7c705bd 0x4ba421c265119a 0x1640ee48cd9412 0x3b43518a15825a)) (q (w 0x28243da88cd141a 0x28360f6814e9413 0x285e0a4814703c1 0x210e04c80f31085) (w 0x23340768a150d3d 0x26439587151086 0x28241f083df10be 0xbee04782fa9087))) (q (q (w 0x233607980ed0d3d 0x4bc0958453112d 0x217c13182fb119a 0x63c0bf4a098f6a) (w 0x239a0bfc43d088e 0x4bc0958897012a 0x1ed442f884301ea 0x1cc250aca0911cf)) (q (w 0x64c39a84b911f6 0xf242ca48fb8442 0x197c15480e100be 0xe7410980a707f2) (w 0x1cd43e9853b0ba2 0x200c226856b0ade 0xbdc0f5857103aa 0x1bcc34e87290a1e)))) (q (q (q (w 0x29e1be813702ce 0x29c3988a010971 0x96c16b837d11f6 0x32c33d837b06ee) (w 0x2cc320812b0222 0x23c44b8089119a 0x1ed442f87f700e2 0x227442186c50e4e)) (q (w 0x29e50a86dd1412 0x1cc41e4c49f0461 0x1014320848d03d6 0x92c01484330156) (w 0x7540d0872f05f6 0x164028811310e6 0x1e543f5812d00b6 0x4bc06d82130afe))) (q (q (w 0x73411543f982ce 0x12341e487ee839b 0x7440d0872f0793 0x92c2198405039a) (w 0x1f641fc894505f6 0x15fc2bd87eb0f2a 0x36c36281670426 0x1640898105025e)) (q (w 0x8aa1fcc12d00b6 0xfe4466453b90d2 0x285436e80a7025e 0x217c4218a09113a) (w 0x104c1e440a78f6a 0x16c02c84ff128a 0x7440e688728793 0x1f641e4873d0342))))) (q (q (q (q (w 0x84c2bf857b0fd6 0x1a8c0968113020a 0x1ed407980ed0fda 0x59c213885f0586) (w 0x210c05383df0d8e 0x112425c873e839b 0x1e540ea84310eda 0xf2642186c70fd6)) (q (w 0xb5c1e4857f0425 0x224065837b0496 0x4bc0958071112e 0x59c3da885f039a) (w 0x210c05383df0d8e 0xfe627f873c839b 0x8ac0fd81a10e82 0x162c42186c70452))) (q (q (w 0xdec12582d70792 0x225c04481050196 0x36c097812b00e2 0x1ed442f8167039a) (w 0x210c05383df0d8e 0x3b4229812a839b 0x15be079812e8793 0xbec1e488970d46)) (q (w 0xf7c3da885f04c6 0x15c647383c9814e 0x22742b881cd0dbd 0x29e05383df0792) (w 0x8a20e6c0951089 0x21a411343c9910a 0x1f4c108457183a6 0x19522cac2270b12)))) (q (q (q (w 0x111a363c65d01da 0x57449c47b584c6 0x1fde131817e8fdb 0x258a401c8bd0409) (w 0x210e28789c3078a 0x217e0b4816110c5 0x66a434c1fb098d 0x66e0e881d500ea)) (q (w 0x21ce27f84130919 0x742442c865098d 0x7ec10748979002 0x10841578746913b) (w 0x1f1c4a042af883e 0x22d23e3c263117e 0x22d61bd8377005e 0x200e401802d0409))) (q (q (w 0x111a45ec37d13e1 0xdda473c02d005e 0x1f3247dc333069a 0x26e24b1c0f101d6) (w 0x59c39d49b98012 0x280622c843e93e3 0x15f2504c1f5044d 0x1ff250ac40307a6)) (q (w 0x4b416f80330186 0x84a50cc909025e 0x112c07288550ff2 0xdf406087351232) (w 0x247c1f287f30a1e 0x1fe648480a70606 0x100250dc487054d 0x150c4304a1d8d1a))))))) (q (q (q (q (q (q (w 0x8442b88581033e 0x1cbc27f873303f6 0x1bcc34e87290bc2 0x288648f8a1f83d6) (w 0x4ba511c1fb0e65 0x4c3fe4a258062 0x4b2513c7f3001a 0x28a634f8115012a)) (q (w 0x28ae07880eb0ff9 0x1cca513c1c9144d 0x28be27f8a2d89b6 0x13cc51788470e5d) (w 0x87c48c8735070e 0x15a42b587d90efe 0x414038850f03aa 0x4ac064821b02ba))) (q (q (w 0x2541f287e70fd2 0x211e4848a2b025e 0x247c1818a27096d 0x86c0c6884703d6) (w 0x1fa409580c9014e 0x22432080950fce 0xf944848a2b025e 0x288e27f8a22908f)) (q (w 0x289e46982c1015d 0x29c04483051431 0x1fe44c74a319212 0x111c48a8a2902ce) (w 0xc401982e11436 0x30c17c857d0d3e 0x1fcc097812d1432 0x211c3f883e51212)))) (q (q (q (w 0xd6439947f9814e 0xd661f284ff1446 0x1cd41ac87ad0e5d 0xb8c3f8850f0182) (w 0xc0c48f87f307ca 0x17b248ac909014e 0x143c45d84910c32 0x39435b84b09433)) (q (w 0x1cd427e89190892 0x28643978a2306b2 0x24541ff83b706a6 0xc0c2be891f03d6) (w 0x1fc43f9850f05c6 0x24241f28071014e 0x394510867a8d6f 0x246415483d5030e))) (q (q (w 0xd6439a88d309f6 0xdf41f287f3014e 0x287a1acc34d076e 0x1fc41f2891901ca) (w 0x19ec1ee82a906fa 0x100c200834d076e 0x19043fc80710d6e 0xf9442380a71462)) (q (w 0x36c12e8472922b 0x4ac4698249113e 0x7ac48a811107aa 0x1fa40e587f3094a) (w 0xd3448480950fce 0x1adc201840106b2 0x28c432087f900e2 0x211c3f880a707ca))))) (q (q (q (q (w 0x13ec14483a284bb 0xd3412e891f0972 0x1fe435b84030802 0x29c1f28a310c82) (w 0x304200425d908e 0x148a1acc0a707fe 0x33c257851f0936 0x3fc179803701a2)) (q (w 0x11ce28788610202 0xb7417082ff04dd 0x1244284449b814e 0x12c41a988ae8d6f) (w 0xd6420182e30afa 0x143c1be83870e6a 0x24241f287f3014e 0x13cc22a85e68fd3))) (q (q (w 0x12c4257821f0e6a 0x4b44dc894505c6 0x11cc2a1860f025e 0x1a74394850f0fd2) (w 0x23c4df80410de6 0x4cc1f2890904ba 0x156c0b8447383d6 0x33c01b819b000e)) (q (w 0x3fc080872f01a2 0x143c1c384f3145e 0xf94379869d0e52 0x87c39a40078266) (w 0x82c24d8427000e 0x4bc09689b900b6 0x17bc40085450efe 0x10400484730bea)))) (q (q (q (w 0x242412e808f137e 0x1ea2003c1eb07ca 0x100416e834d04fa 0x29c18182df0806) (w 0x150c30784f68337 0x1cd41c3893508ae 0x26e41f2850f043e 0x247c0998007025e)) (q (w 0x23c4df87f30336 0x2ba003c90904ba 0x1440038641060a 0x23c1f280a7025a) (w 0xf9432f890904ba 0x66e089812c800f 0x97404780070cf6 0x9ba003c3e51212))) (q (q (w 0xbec02c89b9105e 0x976096812f0012 0x1a7c137c03103bd 0x4bc09680c304ba) (w 0x1f9c00387e5122e 0x242405382ff07ca 0x2514019869e84bb 0x4b4061825d05be)) (q (w 0x1f9c1f287e5025e 0x218a003c909000e 0x46202fc05f00c2 0x1312030c107019e) (w 0x118c2594107880e 0x11ce12982ce84bb 0x75a24dc2f10961 0x59c3ff455b8ada)))))) (q (q (q (q (q (w 0x17be4f886de8adb 0xfca307c8990031 0x145425547a9879a 0x1f9e17682cc8fcb) (w 0x166a3f4c8950a21 0x1fc63a98011001a 0x1fe60ed81c30369 0x340a4814703b5)) (q (w 0x14c48847ff8022 0x1ffa417c1dd03b6 0xd2419c47ff8026 0x12e415d885a908f) (w 0x24c0a44863896a 0x6a60ed81df0352 0x10fa44ac9e104d5 0x6340ed4899881e))) (q (q (w 0x24461a48336915f 0x1c3a0ecc18d03b1 0x26a48ac2ef05ee 0x194a45ac8b502f2) (w 0x197a49ac68b0722 0x12e24f8c7350722 0x24c0ef4a1991fa 0x24c0c681829437)) (q (w 0x218250fc1dd03b6 0x164c5064a2181c2 0x14a42ee815a941b 0x28a614a82ca9447) (w 0x6d2517c2950599 0x76609681d900b2 0x32518c0f51025 0xccc1244a338442)))) (q (q (q (w 0x1fc0418812946b 0xf3433d4a3781ea 0x136c3884a39877a 0x28f626d87629477) (w 0xf7251fc4db0c9d 0x1b92520c3ff120a 0x94c3724a43880e 0x291e0998638948b)) (q (w 0x292614b8291127d 0x25da525c37d0805 0x25de20f82410842 0x293611e823f07b9) (w 0x243a420ca391081 0xdf41ff4a4f949a 0x294e0bd81de94a3 0x295618583110491))) (q (q (w 0xc5a52bc02b04dd 0xbb41fa4a598486 0x77c02a81b494b7 0x29760c68155115e) (w 0x27ea52fc44b0959 0x7724fdc23f11fa 0x23f41fe4a6180e2 0x16f640085bc94c7)) (q (w 0x2902532c2950765 0x9b2533c3ff06a6 0x29a619c89e70016 0x1e9628a84910f49) (w 0x13ec0c9828908d9 0x29b60d0847894d7 0xa26144827d0f05 0x29be01e803b0fbd))))) (q (q (q (q (w 0x29c600480350ce1 0x29ce32a83870b95 0x29d60ac81c91071 0x1d0a3d7c3830f5d) (w 0x29de3d7866d070a 0x237a3cdc79b0e2d 0xa1424148df81d6 0x29e6201890507fe)) (q (w 0x29ee11f82430631 0x29f653b879b0e49 0x29fe39e83850ccd 0x2a0633583850e81) (w 0x20e202ac05503b5 0x70c0e481db02f2 0x1540ef4a8382aa 0x2a160c781de80ab))) (q (q (w 0x1dd611e82a70ee9 0x174a543c46510c5 0x1d2c51980110026 0x158c2d04a898442) (w 0xb9e34682e68ac7 0x168620083950af9 0x1a545c8cb0805 0x32c423400786ae)) (q (w 0x128621184a0908f 0x1e6a4b1c0f512c5 0x145445d479b8f5e 0x184e00986128f5f) (w 0x163a12ec30104b9 0x145445643018a26 0x18be1f2862e8b1f 0x27e22ecc3e70bb1)))) (q (q (q (w 0x90450848ad8506 0x27e605380189177 0x8ea508c51d14b5 0x2c503423b846e) (w 0x180620e8600940f 0x2d222fc23508bd 0x14544e740b587ce 0x296e2108a78939f)) (q (w 0x1e6253cc155150d 0x144c49547998a32 0x27be1f489ee9257 0x23d24ebc51d13ad) (w 0x106c2f348f58832 0x179e09f885e8837 0x22d2228c41908a1 0x146442a485f805a))) (q (q (w 0x11861f0846090ab 0x1f9a367c3e50d9d 0xf8c50847e787c6 0x27fe0ac89fe916b) (w 0x1aca1f1c3e313ad 0xf9441146b387ce 0x208e04c884a87cb 0xb3a3d6c5150f59)) (q (w 0xf8412982ef00f2 0x212e01589d087c3 0xa324e8c00910e9 0x216a01ac0350872) (w 0x94c21849d7847a 0x2a1e24581dc9423 0x12d2546c4490969 0xde2547c4210846)))))))) (q (q (q (q (q (q (q (w 0x1344473426d84da 0x70c3f189fe89a3 0x5cc41c4a918392 0x275c235417382f2) (w 0x275e08888b088d7 0x1032549c2010435 0x278423644898912 0xedc4bf446d887e)) (q (w 0x2786046819a92ff 0x28e08180a30239 0x40e07580f1142d 0x47632182f10e09) (w 0x1daa54ac087025d 0x1d9254bc75d0896 0x285a54cc7590896 0x4c2e54a9b8026))) (q (q (w 0x2a763ab800d0022 0x104244ac895088d 0x106c2864a9f89fe 0x246a551c50b1543) (w 0x136c3914aa58836 0x2aa614a847c954f 0x2aae0ef841505bd 0x232a261c3230985)) (q (w 0x136c3a94aad87aa 0x136c3f84aaf8eae 0x3400880130b96 0x4c0a64ab1955e) (w 0x2ace20f800d0022 0x51a55ac17908d9 0x136c3b34ab78026 0x1a2c1e287349573)))) (q (q (q (w 0x1a241e287329577 0x2afe2a58620957b 0x17a368c6d10db5 0x46c08c80cf01a2) (w 0x163c2fc87ae80bf 0x11ae2358862819f 0x12e22fcc51313b9 0x94c02449dd8606)) (q (w 0x65c29d81d28093 0x42c2f0866710e6 0x224334863103d6 0x1f8416e84b700e2) (w 0xf5432988c70cae 0xe64465868d057e 0x198c32f89031232 0x246229dc3fb076e))) (q (q (w 0x15f43b983491312 0x19522f0c0a70cc6 0xacc04788cb0642 0x198c13187e105be) (w 0x24642f081cd014e 0x2b0620180a68bc3 0x100a561c4bd0a01 0x14ec2014ac58736)) (q (w 0x13fc335453b814e 0x33c1808ac78cce 0x143c25885ed1016 0x4b4486887e819f) (w 0x2640ee81df025e 0x33c0f5865710ff 0x24644b8866d0896 0xc1433483530c62))))) (q (q (q (q (w 0xb8c17f83030afa 0x198c2f086650a76 0x33e48180a7076e 0x14ee1ab80f30d8d) (w 0x19522f0c0991555 0x3433180110026 0x342e946c78cc6 0x24663a580130022)) (q (w 0x2aae009800d0291 0x4c008800d0d2d 0x59c36c4ac98e12 0x11645024acb8e16) (w 0x1c1414a8726959b 0x2b4654787fe959f 0x2b4e0ae819703b5 0x238a46bc8d712d1))) (q (q (w 0x68437348e382ce 0x4c00686a295ab 0x4d43184ad78022 0x146c3c84ad9826e) (w 0xb40da81dc95b7 0x1b6256ec1830012 0x52517c6e7145e 0x1ce456b4adf8022)) (q (w 0x4c006859695af 0x2b8e3a38ae18022 0xb323f8c0130fe1 0x14423e8c1d30fa2) (w 0x59c3af4897912e 0x14543154ae58dda 0x2ba61a784ea95cf 0x21a2575c1f90429)))) (q (q (q (w 0x108427e48698646 0x59c3ac4aed884a 0x7543db86e715df 0x2bce2488a6c95e3) (w 0x11b240cc8190765 0x106c2954af582ba 0x1c841248271129a 0x270425a83b707a6)) (q (w 0x1f340d880bf010e 0x4ac096802b1372 0x123c34c871b0de2 0x13c2295c513030a) (w 0xf1c2c947978f2e 0x138c5114af78796 0x5ec4bc4af989b6 0x74c00d817092f3))) (q (q (w 0x29f43c6401b83a2 0x216042884482e3 0x7720e8c0870259 0x179423c4845835e) (w 0x2bf61de83f495f7 0x23fa57fc8e71129 0x29f44964b018226 0x1f140e288629607)) (q (w 0x124457d8ae6960b 0x2c261828402960f 0x2c2e1ff83d314a9 0x57410a4b0d8806) (w 0x26fc1094b0f81b6 0xeca588c15d137f 0x3e223ac50d08ea 0x239447e4b138186)))))) (q (q (q (q (q (w 0x2c5e117869a962b 0x2c5a58cc15d03b5 0x70c58c4b1b8442 0x2b6a58ec231041e) (w 0x1c5c053872514fa 0x145417b8afc95b7 0xbdc1e6878e95fb 0x2c7e28a80a70e2e)) (q (w 0x2b6a590c0db1035 0x23b256dc71705de 0xedc48487870a56 0x4ac03680bf024a) (w 0x44456d852b920e 0x144c31f87010f9a 0x1c9404380990126 0x22bc0c9805503be))) (q (q (w 0x2c5c117818d0442 0xb342c7885891db 0x17142df85a90c2e 0x1c0448482950766) (w 0x22341e280710132 0x1a6c33c89130392 0x1c5438f8a5d162e 0x185438a470189fe)) (q (w 0x2c7433c857b0fb2 0x1c0439181fb11da 0x14ac38b47018db6 0x18fc3e681390222) (w 0x21c04c80930a26 0x64c02a81df0e4a 0x8bc0c68221115e 0x18fa295c65d162e)))) (q (q (q (w 0x8c4099888d010e 0x1c0432e852b0cf2 0x18fc09c865c8a57 0xa36016828c8cbb) (w 0x27da380c3bf0199 0x29c0b848599376 0x23b60fd858682e3 0x1e3a56dc519135d)) (q (w 0xb8c4c54b1d877e 0x209c4728a189647 0x239638e871b0e42 0x12dc41e82bf0491) (w 0x12540ad8a6c964b 0x101426c89d8964f 0x13fc00f84fd0e46 0x1b6c38d84591302))) (q (q (w 0x6560ca84ba803f 0x1c7a40bc817041d 0x1c824ecc1a109fe 0x2ca6247849111a2) (w 0x2cae0eb816711c9 0x2cb64c18b250801 0x67c0b2815f11e1 0x12542864b2f8332)) (q (w 0x43c086851f0a46 0x1c643788715077a 0x13fc38f85170d32 0x5940af822b0e2e) (w 0x8aa598ca0903ae 0x1f645988b338ff6 0x1444400894d1016 0x2cc638b8517014e))))) (q (q (q (q (w 0x2cc429589d90d85 0x2cc629586c30db6 0x29c2fc83bd0e29 0x1c9459887230e2e) (w 0x123c3e28720966b 0x2cde38e850d0b1e 0x244a3f4c1a10fd1 0x29c2c38b1b9636)) (q (w 0x1c8c0fd87170a2e 0x2cc636d8b351662 0x149c47885dd164d 0x75c0b3816502be) (w 0x13fc38f81a10fd2 0x253428885e31002 0x12f434c87190de2 0x227a593c10d021e))) (q (q (w 0x924201827d09fe 0x241c4e083d30afa 0x11404787cd017e 0x1c544898b271212) (w 0x1c439285130e36 0x414096812b0056 0x2c9e06d8212913f 0x27641154b358256)) (q (w 0x144c44f894d0fb2 0x14ac3618b310e4a 0x1c40ea49d98db6 0x7a420d4b39825e) (w 0x2cf642482309677 0x75c4dfc071137d 0x224c1d3850c967f 0x68411585850c2e)))) (q (q (q (w 0x1c7c38a89091652 0x227c4ec84ff074f 0x14ac3618b310db6 0x1f32449c7250a26) (w 0x14c088890910f6 0x8aa44fc12b025e 0x27662b487d91636 0x15ec09687d912bd)) (q (w 0x6840eb8b3f00e2 0x1c7c0d089d912bf 0x23c2594c16709fe 0x1fa42f2847b009a) (w 0x1454573849103ca 0x4b403881d31656 0x1a6438c86f1020a 0x27644af815f02ca))) (q (q (w 0x276627f871f0342 0x27644bd851511c9 0x2ca427f871f0342 0x2766469840291cb) (w 0x2ca61e983d50afa 0x24241d383591226 0x1c6c27f88e50a1e 0x18fc0f587ae874f)) (q (w 0xb8c184830b0e42 0xedc1ff840111a6 0x16142f88617166e 0x2396361871b0b16) (w 0x100420183d511a5 0x1b6c1d388929657 0xe9e598852b0d86 0x161c2c181051669))))))) (q (q (q (q (q (q (w 0x2cde0b388938a22 0x2c8609787bb1641 0x1c841818b2d0f91 0x2240ea863f03d6) (w 0x2cdc4848b2100e2 0x852590c1670e36 0x1f643e9888f138a 0x2c842b5c5690ad6)) (q (w 0x1b6c39181fb02ce 0x1c8c0fd88929643 0x15dc19548938a26 0x176c1d680bb0682) (w 0x202c20484c70602 0x36c2bd836110ca 0xf24082812b166a 0x1c8c0fd889312be))) (q (q (w 0x43438a40bb954e 0x176c20488668657 0x16540cf832b0a4a 0x1bc4082812b01b6) (w 0x13ca195c1fb0d32 0xc041db83ff06fa 0x16242c2877f0c2e 0x1c8c195888f0683)) (q (w 0xd04113432b8a26 0xd0628981fb0342 0x1c8c0fd856b0175 0x2ec0b2832a8177) (w 0x1b6c3918b210682 0x2ee3928aa70a26 0x59c195cb1b0791 0x2ec36d872303f6)))) (q (q (q (w 0x14ac59886c3074e 0xcae0fd832a8683 0x41409580db12c9 0x18fa1b0c1fb0b0e) (w 0x1c4044857103d6 0x4b44868114875b 0x1040cf83ad0793 0x102426483290a4a)) (q (w 0x1264294814f0bba 0x1434285872109be 0x16142fd8617003e 0x2ca433c86150b12) (w 0xd844848359076e 0x1c64378871f0e2a 0x5940fd86990e36 0xd0438e832b02be))) (q (q (w 0x2cc41d387230176 0x7e29586c30db6 0x7c0d088e5044d 0xd0436d872303f6) (w 0x1b0c59883a70176 0x274c1ff401f8a56 0x209c21f840d1302 0x57400f85150e42)) (q (w 0x1c6c1a0871d0656 0xe9c05d86db0e46 0x7e2958b310d86 0x2c9205dc3150801) (w 0x103c44a4329869a 0xd060d082268657 0x76a1b0c407160d 0x101c264417382e6))))) (q (q (q (q (w 0xeb602a8974874f 0xc4e22d83130971 0x4ba207c44b0f4d 0x116e40087b700e2) (w 0x1eda233c4670491 0xa5444844c79666 0x14ae46983fe8a53 0x2caa2b5c4010616)) (q (w 0x1a222b8c3d311fa 0xc8c3c4457789b6 0x16561de87348b0b 0x6222fc04d08bd) (w 0x1c40ae81cf03be 0x25e04b8a52839f 0x1f12361c25310ed 0xbb432646db8392))) (q (q (w 0x2b2238dc9150c7a 0x145439f47a784a6 0xef41778702904f 0x26a2433c3f307ee) (w 0x16d429f4877877a 0x22460088aaa8b6b 0x19023f8c7530fe1 0x1acc37c4893877a)) (q (w 0x19da472c2370de6 0x13ba48ac7030216 0xeca277c41d0832 0x25343c7881f0556) (w 0x4c56f495f8776 0x21ac3b24975801a 0x117e155845e9353 0x24ba529c8f50961)))) (q (q (q (w 0x1dac1df8aab8646 0x284256fc7250d16 0x94c2194a1182ce 0x1c34248870e8867) (w 0x2c863b981249637 0x4400680130b61 0x28a41ad86b2964b 0x34009859c86b7)) (q (w 0xc8c2644b2d8022 0x1bcc3ef4b3183f6 0x1f7a599c7290d3a 0x2cd6358874d0df6) (w 0x2cde25a81c910c5 0x14925a0c3bd0e5d 0x24fa086c10d021e 0x72425a4b4385ca))) (q (q (w 0x1d641f0864a968b 0x1a2c4e1873487c3 0x6843b04b478eca 0x1c3c0f5863c9693) (w 0x44006869e9697 0x1d3c5964b4d8026 0x2d3e129875a965b 0x2d4632d83910e25)) (q (w 0x2d325a9c2ed0f21 0xe443184b4d8e56 0xfd45a882ef0ca2 0x191c4ba4b5187e6) (w 0x194c09c863292eb 0x4d45924ad995b2 0xf343454b558d8e 0x2d661de8b5096af)))))) (q (q (q (q (q (w 0x1902581c8411605 0x19da5adc70300f2 0x197a5aec65b026a 0x224c09c8b5f877a) (w 0x29f438d862316c3 0x24ac3f84b6387d6 0x19a409a868696cb 0x1b1c09a868096cf)) (q (w 0x2c6c2864b5596aa 0x1c94553850a96d3 0x1a14117891896d7 0x224c4f8886696db) (w 0x135a433cb5116b2 0xa2c1bc434f869e 0x532014c03f0052 0x2a72077c0ef01ee))) (q (q (w 0x8bc00849f196ca 0x1c44177864e96a3 0x2ac02b848c96b3 0x6b424f84b5086e) (w 0x6b6547801100ce 0x1054124833306f5 0x127c25b84b5061a 0xa40d681470026)) (q (w 0x6b6547817d0626 0x1c8438e8aa70f31 0x1d9a186c72514fa 0x24ac38843139256) (w 0x26a41b087688667 0xd863b5875f0eca 0x816102817d1025 0x10f2199c3330e25)))) (q (q (q (w 0xc4c3b44b658842 0x193451f87848627 0xc4a3c2c6510f26 0xde23c9c33305da) (w 0x3455b4a3f84c6 0x112413f4ab78022 0xddc4f5837a96df 0x1e8e13187a293d7)) (q (w 0x2dc60aa845d10c5 0x2c1c44b840515e9 0x294c2574af58342 0x2206225888094a7) (w 0x41a5b9c44b0f49 0x41e3b387611572 0x1ada51ec4911479 0x1d6c3ae875909b6))) (q (q (w 0x2dd624889568d6f 0x1ec2340c6811649 0x24b43c8878505ee 0x19e23c2c7870c0a) (w 0xe0c31f8721163e 0x1e1627683eb0f0a 0x2b64581c3eb1605 0x19a41c28720963f)) (q (w 0x18cc17b8686964b 0x2de62c7873096ef 0x29fc38f4b7b9386 0x1c6c5b1879094ff) (w 0x2036089880c96c7 0x2df63c8894f16ed 0x2dfe56c83eb14fa 0x6c25c0c7d70c29))))) (q (q (q (q (w 0x21041f141b19112 0x26144a2488987d6 0x2d74044812d022a 0x29f45818b671112) (w 0xada4c2c3eb1082 0x3c44db42b780fe 0x2d9c4448b5c9707 0x2d764208889925a)) (q (w 0x17e25c2c4db0f31 0x166c2d885cb079a 0x28dc07a812e970f 0x4e44a8869e9713) (w 0x19542e580150722 0x2d8a4a8c9d7043e 0x29f41178011151e 0x4ac09680f5011e))) (q (q (w 0x87410f83eb0226 0x19741f0870c96c7 0x173411688670342 0x14443c385a90a66) (w 0x87c27f84d10c56 0x7cc095810510f6 0x3c4097802d0436 0x32116cb6312a2)) (q (w 0xcc41d28241045e 0xfac11683791096 0x4bc017821d043e 0x8b65b1895101e2) (w 0xd3a1f0cad916f9 0xd3e1bd89eb0876 0x86a221c4d50885 0x2c04d44d189a6)))) (q (q (q (w 0x4bc029811508a6 0x72c58180f50256 0x13561168ad9043e 0x14c04d84531025) (w 0x2c0c088de8cbb 0x254602981148303 0x2c7c07a812b025e 0x13540c0822d043e)) (q (w 0x218a116c1cb043a 0x13561178a9d16de 0x14cc3bf84f7168d 0xb8c1f885d50b9e) (w 0x2d140e48449096e 0x29f426a82311082 0x10545a244d587d6 0xcd446f801306f6))) (w 0x2a3c26a80f51712 0x8b410e821f09fe 0x9ab 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,778327),(6,125355869667463),(8,125355869667467),(9,125355869667475),(10,657604719695413264),(12,11677712430),(13,747804643539490373091471999016),(14,8634053621978312048841),(15,14362787926),(17,127242025229758921382625287),(18,936858684931317900),(20,968366288928841862),(26,128106460790951),(34,13892796561),(36,31243321877582079523831428445331070963849705832482),(37,132506655072457),(42,11745411211),(47,3166841946425577551089311086220187494791651334),(48,85837127803393394184757267),(66,1040445877024596103),(75,127007485976711),(81,47193273152861101360270398649803112465),(83,1835103),(90,38689869442725882091987023),(93,132506252443793),(96,9187505493132019638479),(102,12765570287955625000989),(103,14831837208),(108,990908476791406732),(119,1022435325195247754),(129,824254949210833034),(131,916148777938759152711781638194),(134,14942272563556993163270),(142,8265069165717538734161),(158,80273610948643),(163,91819019944070),(164,94018043199622),(165,98416425255046),(166,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(173,194621209362531),(182,123709554401361),(183,10847144907794660253702),(184,9150593984532803690612),(185,74962293209725405503021226),(191,8523413684433464967302),(192,1035928531287474323),(193,1035927981128999046),(195,72846451646456524242059469),(202,1085497266528198796),(205,10537255051),(209,1693419988130209817),(211,10994736874783114616842),(212,96218878623890),(214,41210956511948513975725866990779416721),(216,11678351531),(217,128654538801323),(218,128654404575370),(220,1228827),(224,15680218877804174196748),(230,127007553347719),(231,51680335159311),(232,11745312913),(236,1053938531616235662),(255,11289920813158069854226),(257,12215279762),(258,8929264563804727033994),(260,1927604415746162708),(262,2974031),(267,38689869402194035402792989),(278,73448995698508421655150639),(285,282280555275775397087943393298),(295,13892722715),(299,136905372598473),(300,12027736546106405347334),(302,1121528814205788361),(303,1089998117913944265),(304,8412683688093364576391),(310,69521204589668203077222534),(311,96217402032263),(314,1026942225236975816),(319,576527279736995928),(320,136905372786896),(324,1094503917571219657),(326,1049465169229701263),(334,12175328513094859710474),(336,8634116676221453066444),(342,1630361895557636173),(343,125908511481958),(346,114363102445713),(347,13624287371),(354,8929192521607073153170),(371,41377109994087445669221092327994007752),(378,9187568545176003158217),(381,13893157003),(382,70729872118832601561677962),(384,208915330392156),(390,614091408353108407869579706454),(393,9150675063618673557592),(397,8855446076609705607312),(400,1040450275608486035),(404,1085492869354692816),(405,73450914551752541345202310),(406,12470512451469814947858),(407,16174940333),(409,9150675044925767876686),(416,172630506618927),(421,8117517738275576651916),(423,41210997066862085418530461658429841558),(426,15101239507),(428,1121521666306465887),(429,55497865237397086665991318691641950287),(430,1360145914492403726),(432,614091408353126425563939930206),(462,1121521666105204940),(467,13651108587333000773682),(470,128654605910182),(471,132506990731433),(484,10470146186),(492,15034196124),(493,106389641527148872540094481),(496,72541305209617469458333784),(497,508960090381549647),(498,34760011924706101771681818),(508,133605696028768),(516,194620672491619),(517,194621209395299),(518,16242262243),(519,38690090848697360352673840),(520,15705358563),(521,16242229475),(522,136355079839911),(525,299616854756740847033538379810),(532,911162558709718156508953706535),(537,13208332681419566997542),(545,73450803871286449283686566),(552,2454431560583041301546289728946210),(553,1040449725315375251),(557,1950141109204549679),(559,262473514573408822846990909467),(560,12618009843415447429145),(563,8892380107599735521449),(564,1080992019110232232),(565,74962293214232306819367080),(566,9150666051479267508390),(568,74962256293719262833090758),(569,100949106390486919353589774),(570,7708172342584394498539041732255770),(577,1103507267864068296),(580,16242204843),(589,111225898279992691517685777),(592,130307833176236),(593,131957301805228),(607,6937391252185562137352696987500616),(609,13651113095330339184727),(611,11585915424204158001194),(616,1094490720210043030),(618,73451135696461357430587439),(626,13724918087124272185396),(628,10537320595),(629,16645005524),(631,1693423836756484184),(642,14429692051),(648,28992077918),(655,14351864145614343323654),(656,8486466158039661658246),(657,14315123789751604543522),(658,14942159955973048975366),(659,15089733908562725388294),(660,13355929156955451023407),(661,1121521666642116812),(662,75264635363109006095352008),(663,2454451368833296749082463522963473),(664,2810167),(665,3547451),(666,72846340947973834312122568),(667,14499591230488700059682),(669,118207634554904),(673,3514649),(674,3547417),(675,3416349),(676,3514653),(677,3547421),(679,14647165183078376472610),(680,3187043),(681,3187015),(682,3186983),(683,11745312907),(684,3186987),(685,4722789847075960176654),(686,4722888963654916227154),(687,10884029409635961733186),(688,3285347),(689,2711851),(690,3318087),(691,3121455),(693,1121521666642116753),(694,38689426680315922522431502),(695,14429569159),(696,9187564041576979865757),(698,3186995),(699,1089956879851757596),(700,1914089222441615402),(702,1026944424327389391),(705,3547447),(706,13651135613328006242354),(707,70375052820506),(711,208914793455708),(712,80273610948709),(713,14942313105852063088706),(714,136347495702621),(715,1035908187906162790),(716,15052993570294320398402),(717,1089951383434608754),(718,1080944184179867760),(719,15200693644017212915800),(720,8412728728488557338831),(721,3383631),(724,3481935),(725,3514703),(727,3187027),(728,702641815480746012),(729,916177787583101432530488442964),(730,2810137),(731,34760011924705549868023833),(732,3449175),(733,3514711),(734,2810159),(735,3383643),(736,13892763793),(739,3514715),(741,1116972981198831736),(744,3514721),(745,1053922586415644778),(747,53332421574688),(748,100949254004974105169363023),(751,3449191),(752,1117020814652858543),(753,3416427),(754,3481963),(755,2089335797133173826439968242941962),(756,4722875448457719054384),(759,8486511180284925698087),(760,3481969),(761,13577380161132121882704),(763,1715941834893459544),(764,66528171769948),(765,3449203),(768,297140974714950986839901093940),(769,132505983910093),(772,936862532081139847),(773,2842959),(775,11437765008666241982514),(777,125356339462312),(778,172629432877085),(780,229256765210716),(781,963870385950048399),(782,114363102478481),(785,4722803383716721393744),(786,3383667),(787,576522881891811420),(788,28186771550),(789,28455207006),(790,972895730972352647),(791,12618090910408166268950),(794,74962293200719307437867208),(795,8523364151436311453843),(810,80273610948632),(814,4685768987975204993897372616614022),(823,819750800968704143),(824,972895730300936330),(832,94569275555868),(838,1026942225639629000),(839,127006881923177),(841,819735405792378934),(843,927821796849270862),(845,117659288272982),(847,80273610948698),(849,1008886590141939808),(850,12013723794),(851,125903880405126),(853,819708464468779062),(855,23287824478),(857,4722848418613416312911),(859,940907578724466818134221725798),(861,208922041385076),(863,12618523288958145331287),(865,108202661326189092844003375),(867,11544100888),(868,1058460275534053515),(869,1116992769656299574),(870,819741454247182390),(871,12618090910408166268998),(872,1117010367546597430),(877,136905372786861),(896,12765583799854018740253),(909,1080977169931051089),(950,8264925050529462878257),(951,196819561537603),(952,196819561537571),(953,125359158403281),(954,1053956125748215946),(955,8966090515553747280019),(956,2029358046731506597910),(957,9150621011627119288416),(958,1117024664016519257),(959,3449209),(960,36574175489444982247063632),(961,1094503917638443206),(962,329433212684826074438852278262330091618336),(963,27717009502),(964,1666398390298755122),(965,1094493471136735379),(966,576527280542302296),(967,4722803383716721328160),(968,4722803383716452892704),(969,614091408353000251651481337937),(970,3481959),(971,576527280542384222),(972,4464634545523806421080),(973,123159664599129),(974,74962256293719262832951494),(975,9187564043225576104141),(976,71032804635589902595661994),(977,69823878775441777262977166),(978,508965588745044048),(979,7600833269870132650055),(980,106390194929471083826642973),(981,11142297321521979711530),(982,4169446089802174029838),(983,1657386792460615728),(984,1080949679992873053),(985,28723642462),(986,1040455773166624934),(987,1360145914559586318),(988,282280554095039643588122443794),(989,1163291),(990,208915330334773),(991,13577348635934796931113),(992,118211527385238),(993,4464621031426389377072),(994,136905372827879),(995,8523422700980246069390),(996,132506252411087),(997,13892968602),(998,963850593868234838),(999,132506252411081),(1000,232756908816962640674497576974),(1001,3449143),(1002,316941969865886788396133883930),(1003,2842939),(1004,3416379),(1005,3121499),(1006,75264118786712700272099528),(1007,2028448957264014187371642338213922),(1008,1040449725382910154),(1009,127005875364010),(1010,1657386792527921232),(1011,12322934001327489499150),(1012,576519582484152367),(1013,3481903),(1014,127007620407335),(1015,16108069073),(1016,133052451061874),(1017,15369683039),(1018,7822338331537795268742),(1019,69823804979453883109982342),(1020,128654605861002),(1021,221199),(1022,963850593868234847),(1023,125356071026856),(1024,3547439),(1025,73148498413213370851410063),(1026,96218878427275),(1027,9150593984536427307062),(1028,2892119),(1029,3416445),(1030,13892821131),(1031,13892968618),(1032,14315123807345938333762),(1033,824241204979908742),(1034,113811198787734),(1035,30239925551142),(1036,3468402267055859253274),(1037,247725469846421526),(1038,2596388618048186536252679733690382),(1039,3416411),(1040,2842967),(1041,1053956125547159690),(1042,1896072624640409638),(1043,131956428775520),(1044,16644833409),(1045,16107184152),(1046,68917073707744516361486534),(1047,96218677207186),(1048,1035891143059628115),(1049,1089997560506671187),(1050,13208413754460270542886),(1051,4722911480553876996184),(1052,9150670557827942875304),(1053,11438026287811830145046),(1054,16175014089),(1055,1396163716931960857),(1056,15033663581),(1057,3984978657314301403165),(1058,129204361478283),(1059,133055739748507),(1060,16644489389),(1061,118211594018951),(1062,132506856030377),(1063,1035927975893524519),(1064,8412728725738905714838),(1065,1666398390298755127),(1066,1855549574514278488),(1067,8671005660219488985293),(1068,1121528813669064924),(1069,130307833036972),(1070,1400645325454360590),(1071,4361238061868040971532107659731082),(1072,381132868086438622483239765877504878977034),(1073,132506856521900),(1074,3416435),(1075,871584748658430967627746361376),(1076,13651113095329869389879),(1077,1116988373153439787),(1078,1396172513025056790),(1079,1085492868750647503),(1080,1414224298956480538),(1081,1062978720112394410),(1082,85772309971079),(1083,576524530488164443),(1084,3121467),(1085,13892763783),(1086,197366028484630),(1087,1695919),(1088,911162559004888579686309158929),(1089,13872528070709923864664),(1090,1878064824006098994),(1091,1666395090623021111),(1092,594273484292653350436383457368),(1093,486447590205112346),(1094,11745468558),(1095,172631043530778),(1096,125355869692072),(1097,79171347521552),(1098,8523413693231168536710),(1099,4722789847626051567654),(1100,1094503917638443174),(1101,132506722107501),(1102,170432020275238),(1103,963856641987174486),(1104,1085491220020134095),(1105,819708462119526429),(1106,13873037025297579319384),(1107,977395481838755980),(1108,8486326530506415587462),(1109,170435509936150),(1110,133055337078985),(1111,11745444009),(1112,12282183827),(1113,68917073721256414755258518),(1114,12987016787981905813536),(1115,8486470663288824971398),(1116,1013428127551529110),(1117,1121529364297220297),(1118,118207567044679),(1119,1040449725315760270),(1120,1085492869623152855),(1121,132506722099345),(1122,8412710711340798976150),(1123,114363102478511),(1124,1085485721589465289),(1125,1026944424662982860),(1126,118207634554970),(1127,1058460275534569670),(1128,132506990682319),(1129,1121521666642092236),(1130,113813011087495),(1131,68916926151810173283926151),(1132,207266532720732),(1133,576527280542285912),(1134,12013715603),(1135,12282282131),(1136,13872528070710125060121),(1137,3837386676579804241942),(1138,1053912687723536451),(1139,127008760782983),(1140,1035928531287302278),(1141,15369617503),(1142,576523980530704410),(1143,114358941221003),(1144,2028404385074964498368057458114566),(1145,136353267253343),(1146,299615645683329272013247643682),(1147,1013428677844312214),(1148,927821796849270879),(1149,995413729444282515),(1150,1085492869623087313),(1151,10335953035),(1152,113261912252470),(1153,13825204248),(1154,15101264077),(1155,136354543091917),(1156,14362984543),(1157,10403078286),(1158,1204366),(1159,15101296841),(1160,121510397894802),(1161,117658213859355),(1162,113260167282715),(1163,117659421892654),(1164,128654404550762),(1165,1711438234393468957),(1166,123708816728209),(1167,131955757547615),(1168,129206509420683),(1169,963886330949066886),(1170,13892763787),(1171,133056142303399),(1172,123709823754385),(1173,66528171769944),(1174,4722803383716721393696),(1175,4722789871818260496410),(1176,282280554095039643588122443803),(1177,53332421525578),(1178,1116978476005138460),(1179,2028466290842674116885172300431366),(1180,127007620407462),(1181,1121520016703504534),(1182,1630365194696540234),(1183,2028466291749516060052333485178886),(1184,1040449725517127830),(1185,1558298803491651610),(1186,114363102093451),(1187,262466865186225991416331452422),(1188,188569935560726),(1189,1094493471136465043),(1190,27918336094),(1191,4722803383716452499485),(1192,85772310036623),(1193,1026944424931295389),(1194,25569525854),(1195,576524531226361948),(1196,69521536631065378811396296),(1197,100067102228534),(1198,113813011087499),(1199,38689205319406831163146266),(1200,576512432705716250),(1201,100615448510550),(1202,576512433041326102),(1203,4722789869067065245721),(1204,118761685926023),(1205,932356186829086859),(1206,119311374639250),(1207,8486475169637500305608),(1208,616567892894588977933727752392),(1209,130307229155533),(1210,94569275457552),(1211,127008962691278),(1212,1040455772629491847),(1213,70375052754970),(1214,1121530463808970968),(1215,15100256337),(1216,75264524660127665212891353),(1217,15101239504),(1218,5030631857607758638809796905279582),(1219,4722789871818260430877),(1220,1040450275608510671),(1221,1121528814205984976),(1222,1228939),(1223,123709555384477),(1224,1094492920239800467),(1225,4722852923312555245597),(1226,13355827335),(1227,1044962122311000233),(1228,123709823770769),(1229,9187573055923462799573),(1230,16617114724944771795730637837180223498),(1231,120956816359563),(1232,100066833702966),(1233,127006881423399),(1234,16617195862012035674647215093927985158),(1235,38689906390258874508304413),(1236,1117021362126258219),(1237,118761685434503),(1238,940939013525417476617075908637),(1239,13872528070710125273191),(1240,127005338452137),(1241,16617195862012337906097615151594356742),(1242,2028466291749552967052931537059858),(1243,10067517575),(1244,117659959222411),(1245,136904298954965),(1246,16617195862012337906097615151594414103),(1247,170427993604111),(1248,66498447057536491931697290),(1249,1414189112973713437),(1250,221207),(1251,1013427025824710702),(1252,118761685434451),(1253,62871780391747587306209334),(1254,132506923630765),(1255,508965587939352602),(1256,10470252679),(1257,9187568547375831818456),(1258,127008760471591),(1259,12282208403),(1260,1121521666642018508),(1261,10066550799),(1262,132506722246863),(1263,14020102020550821240924),(1264,11745337483),(1265,222108463186019),(1266,856719797112265680849350508615),(1267,1089989871509602502),(1268,1085494518957662409),(1270,170432020275222),(1271,103375480398456633684475911),(1272,9150675026239036309592),(1273,16174940265),(1274,1040450275608019079),(1275,1085492869623152852),(1276,15033810990),(1277,1085494519091962057),(1278,118761685827719),(1279,1117025214578606253),(1280,1121528813870399654),(1281,1261583),(1282,8560329705972183711912),(1283,133056410607751),(1284,172627016982570),(1285,8265109701964690702432),(1286,153824246902122092289668271055942659096593),(1287,75264561580636860640370904),(1288,108202698242195238399959087),(1289,70730646769481062965952646),(1290,8412728729038245978269),(1291,788210208669253766),(1292,1085495068847775956),(1293,11745411207),(1294,8412728726838685819080),(1295,126456052441258),(1296,3122240455364105195389047207106953556619509767),(1297,282281160255261575416230772770),(1298,11208343687),(1299,616563056637867658760640667790),(1300,100949253964441708053258310),(1301,963870935705796703),(1302,133049028091994),(1303,6774904225824438227951665614864398),(1304,968374534997622918),(1305,136904499888263),(1306,8412683687543608770707),(1307,968374534997680271),(1308,10469777501),(1309,1089984367642452046),(1310,8929278040516533821549),(1311,1040450275608486038),(1312,123709555376284),(1313,8486321992267675230262),(1314,8486321976872633163830),(1315,6715263390865646919705),(1316,2028466291749516073564784185065478),(1317,15101198425),(1318,14832705692),(1319,15101141148),(1320,15101296729),(1321,61147084254151042328268858461602054178),(1322,1026944424327389329),(1323,11745288327),(1324,8265100726655300206736),(1325,134705812611288),(1326,15704907945),(1327,111225898316026438285582384),(1328,11745443855),(1329,8892357587952868196564),(1330,104576031423286146071388186),(1331,134705275666588),(1332,599232500218713724553526886600),(1333,16108036313),(1334,1630362445917470767),(1335,16617053857904990317674203731435069449),(1336,118761685573767),(1337,9150242661980829327447),(1338,1117025214175486120),(1339,136354474958935),(1340,136905372811433),(1341,1080981022584717456),(1342,136354475982937),(1343,1053965472469172313),(1344,1089994262777110615),(1345,9150670553426741813421),(1346,128104850071694),(1347,129206240796814),(1348,136904902541418),(1349,1026944424528707788),(1350,16175169641),(1351,1974501),(1352,1117025211021385901),(1353,1094475325906272403),(1354,11745280145),(1355,9150675058121249792105),(1356,9150639029324163661929),(1357,68915228853171165716365446),(1358,136350985945208),(1359,16309338339),(1360,63140926247829626133409386451354058786),(1361,7707632598611867240324273124212770),(1362,517250467822220297284852800321345030471709),(1363,1089988765688963158),(1364,13355924648408021327914),(1365,38689869402194035402792986),(1366,8412728729038313152669),(1367,136355684065397),(1368,1117025760038944885),(1369,15235121320),(1370,74962256293718160435437736),(1371,125355869667495),(1372,1090003059340124272),(1373,136349911810141),(1374,133051376877661),(1375,3121437),(1376,14497218655),(1377,1917043),(1378,136904298914000),(1379,7651278872),(1380,113261241761870),(1381,8486430115490425069607),(1382,75264524642109965081100456),(1383,1008919573410086987),(1384,132502896607400),(1385,11744403495),(1386,1053942371987087403),(1387,123156846411872),(1388,85771571437601),(1389,1693419988130340967),(1390,70730646769481064107016359),(1391,41210976742341965408275310455693205530),(1392,1035953270164881510),(1393,126455381295206),(1394,9150620988537844391975),(1395,28455084126),(1396,16645005529),(1397,1396146123604934675),(1398,16711983320),(1399,8634112112688173015079),(1400,91282533493058971835424782),(1401,1630365194696540207),(1402,41210936219616346218064716095451168815),(1403,14942313113000029519938),(1404,299616854350871959857212489762),(1405,1914089222441812010),(1406,106389641527148872741421073),(1407,8523413693231168536719),(1408,10537279627),(1410,9187564044875984593067),(1411,508965588342390826),(1412,123709555335313),(1413,8412728726288996737169),(1414,1026944424595398801),(1415,1396207703839662130),(1416,170435510648887),(1417,963870386218524806),(1418,75264598474125008059506897),(1419,117659019747414),(1420,11745443879),(1421,1080992567254687822),(1422,38689205319406831364472861),(1424,68916778546300497022845068),(1425,1121528814205984849),(1426,1080981565830078553),(1427,170434436194342),(1428,9187505493132288057501),(1429,1121521666642018461),(1430,131952939434096),(1431,247607957162471253891663323170),(1432,13651108582384393183287),(1433,27203930336646697224339496),(1434,594245071879327059109264850984),(1435,16175153384),(1436,1360169554059583526),(1437,2454461274167221018898747011489826),(1438,16644489372),(1439,11438341443027112116262),(1440,128649974784093),(1441,136129065503738978077645951747797083570182),(1442,16175136941),(1443,11585672299650516713519),(1444,1080992560945946667),(1445,8855364976073895190575),(1446,11544100954),(1447,8855473044873370263623),(1448,125355601141899),(1449,38689795628729638756933664),(1450,774711505354235937),(1451,1116978477548707933),(1452,8929151952371149709393),(1453,927820694115704847),(1454,594278926303642141470822744152),(1455,6510321688),(1456,79171347521569),(1458,127008962789574),(1459,1080949679992872993),(1460,114856808354500723274907726),(1461,114857103538439097693208662),(1462,128654135607324),(1464,132506856513705),(1465,4464621031426389426256),(1466,4722888962556008579164),(1467,8855139796093801996316),(1468,1711499806977523802),(1469,114859538499590801810907165),(1471,614090802930634598363433803870),(1472,190771374735389),(1473,12282110087),(1474,4464630041924179050584),(1475,614091405253677053833307234398),(1476,118209782104209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261234,get4 s2261234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c040a6814708d9 0x2e0c10e821f13ae 0xfac53e8b5c8b9f 0x2bc143803e8bab) (w 0x534236403f8156 0x1752143c0eb0432 0x2e0c143812f0112 0x87426a822d0b9e)) (q (w 0x3c4c245d5843e 0x135411685cf0baa 0xd3c46f45cf843e 0x2e2410083350f16) (w 0x87c1f585cf01ea 0x20dc2ce434f845a 0xfa2e7c5970b96 0x175603f812d00a2))) (q (q (w 0x2e2453e84d50b9e 0x8b45c1834f0302 0x87410f83eb0396 0x166c49585ca845b) (w 0x2d5c17188a4869f 0x1e1c49687910c0a 0x1dac4d6873489ab 0x29f449548a58d16)) (q (w 0x4aa4c2ca9d0fe2 0x261407a82050226 0x87410f89d7045e 0xfac53e84d4930b) (w 0x4ba26ac21f15b2 0x197607a812b0cba 0x19741f5898509a9 0x27ae0e5822d140e)))) (q (q (q (w 0xf84581c22f13e1 0x281c32e8a7d13d6 0x87410f83eb0396 0xe443c643e1845a) (w 0x8bc3638a9d1562 0x135410f822d043a 0x604401812e89ab 0x2c0c5bf480381ea)) (q (w 0xf844018a7d09aa 0x87410f83eb0396 0x3ac0a943e1845a 0x9fc56f873489ab) (w 0x27ae1f58a7d020a 0x2e2446f81ad0a01 0x1fc26a812b13d6 0x2d140e38449007e))) (q (q (w 0x87c1f589850462 0xf845c1822d043a 0x275c580834e89ab 0x29d411849859706) (w 0x13544018a7d130a 0x87410f83eb0396 0x29f226ac3e1045a 0x26164eb8b031712)) (q (w 0x4bc42080891111 0xf8426a898501d6 0x87c1f58a7d043a 0x17545c349eb845a) (w 0xf844c28b8313d6 0x87c11683eb043a 0xccc3c9881c8bab 0xdec1bb824b06fa))))) (q (q (q (q (w 0x210440180cb08a6 0x2e24095812f00e2 0x13544c285d501ea 0x87c10e822d07c2) (w 0x27ea116c3eb0396 0xfa423943338482 0x114e1f38a2887c3 0x61a239c3df0e01)) (q (w 0x146452f4187848a 0x17561ef8afc89ab 0x20e2380c5191101 0x90417a4793951e) (w 0x20760a28af885eb 0x23c241cc143165d 0x145c43b48818286 0x7660aa81d890ef))) (q (q (w 0x294a1adc3e906b5 0x4cc02f48f18a26 0x26161f38a6480bf 0x207217ac28305e9) (w 0x14542f4481d883a 0xca654783288bd3 0x1221efc3df10ed 0x8fc52c404987d2)) (q (w 0x1a045aa87a887d3 0x3c407581488f53 0x1da4083875a81e3 0x212c01782c4820f) (w 0x21de0e28890858b 0x1eda3eac10b0fa9 0xb824f5c1051406 0x1c04398431b8636)))) (q (q (q (w 0x1c0639686410e6a 0x1fa42c3810b0d09 0x200e10e880293f7 0x197a501c4910e79) (w 0x7ac32549a7934e 0x5c2514c1a11692 0x8b43a1874109b6 0x296658086a294a7)) (q (w 0x100c52fc9830745 0x2b7e483831914cb 0xe8c1a8899f02a1 0x4b257cc3ff121e) (w 0xa8c16a8181022a 0x1fbc11881c3091a 0x241c5278a650632 0xe1c4954afd843a))) (q (q (w 0x8bc58b86c7153a 0x104c529850115fa 0x9fa57ec21d0396 0x1dac3b38387152e) (w 0x2bf657e866b0e46 0x194a1a7ca73069d 0x2aaa4d3c387134e 0x269a555c7351576)) (q (w 0x17e24d3c92b09b6 0x8bc5274b1f878a 0x11b40478ab315be 0x4b40958219050e) (w 0x269c5554287843a 0x29ca597c1051557 0x2d565978b030226 0x1c5458b8b1f0cf1)))))) (q (q (q (q (q (w 0x275c5554b1f8e4a 0xa1c0828b1f16aa 0x294c57e821d140e 0x115c30b8aa4850f) (w 0x1e1c3c6868908aa 0x1d9c1c38b0304fe 0x1ad433587230ed6 0x87414387330dfa)) (q (w 0x17c437c88f0850f 0x85a552cae70bd2 0x85e34587351576 0x2a7434d83870f19) (w 0x173a555c6c71562 0x2cbc45845cf94e6 0x71c01f807f069e 0x2c7c5c18aab045e))) (q (q (w 0xfa143c287043a 0x23d4286434f838e 0x1e3413f861709c6 0xe1c1e2833d0f0e) (w 0x1d9c39986890492 0x1ad433587230ed6 0x8bc52782870dfa 0x8744838aab02b2)) (q (w 0x14c04d428794a6 0x29ce546827e94a7 0x2aac11789a7042d 0x297e41e8a5e934f) (w 0x29ca4d3c9a7163d 0x1dac3f883870392 0x8744d3866b0e46 0x21042fc4287850e)))) (q (q (q (w 0x2aaa4d3c7430e82 0x8bc54e4a73843a 0xc5452f8402951b 0xa1e10f828694bf) (w 0x294e0978a530255 0x2aae0ae82191671 0x6c15582390abd 0x6843d78af308f6)) (q (w 0x13fc48c401b8922 0x112c22a84e10036 0x1fac2f2841908ae 0x2b9c13f878d0be2) (w 0x1a6c59686c7070e 0xaae143820b153a 0x76201801d14c9 0x112c22a84e10035))) (q (q (w 0x9fc3c684ef08ae 0x178c3c386050bd6 0x6e31587eb129a 0xdf420182e30bd1) (w 0x10a4579455f8036 0x225c2af875f0922 0x178c3c385eb0342 0xe1c41b4429929a)) (q (w 0x10a43b286670eb2 0x1c7c24884d48853 0x17ac21487250e3a 0x105c51144298f0e) (w 0x124457987bf0f7a 0x23c4179859289ab 0x138422b8455029e 0xe1c470827f09c6))))) (q (q (q (q (w 0x1ab437c86670e92 0x2bd43b2871f0c96 0x18142f5820b0852 0x9dc12c42f38f0e) (w 0x53c1b385650856 0x36c03c80750312 0x1edc44b827f09c6 0x2d241c388e108b6)) (q (w 0x1d34334864d0ec2 0xbcc3b487210d62 0x144430285b90fd6 0x6263c386290c56) (w 0x7212cc2f107c1 0xbc43d6401d920e 0xbce26a873c84ef 0x10ae26b86bf0435))) (q (q (w 0x1d8222dc7e90e79 0xedc551455f8fd2 0x6a2b2c271121e 0x6243a1873d0f36) (w 0x1e6c3e1401b8416 0x10a439d87430e7a 0x1d0c35082f28313 0x1fa40a184d485e7)) (q (w 0xb8c2b280248853 0x138413f8aa508ae 0x199c470838709c6 0x10a438f86ad0df2) (w 0x1e1c30b86050bd6 0x109c179894d0bc6 0x1e1c30b85eb0312 0x6c5a3894d0bc6)))) (q (q (q (w 0x6dc25e822d0416 0x874155822f038e 0x6e143894d0fb2 0x6c3b08b49098d) (w 0x18ac3f5894d0fb2 0x2e420b87b88037 0x6841158af30f7a 0x14320c4c4910fd2)) (q (w 0x23d42c982ab87a2 0x138413f814f08aa 0x199c470838709c6 0x1ab437c874916da) (w 0x185c30281890e3e 0x25342f187d90f0e 0x2a741178b468313 0x7a40f28189043a))) (q (q (w 0x1f6410e84bd0416 0x1ee20c4c287129a 0x138c05c827f0316 0x238411581b7070e) (w 0x2d242af8b2d0cd2 0x6243b487210e9a 0x253430287d90036 0x87425e820b0f0e)) (q (w 0x1dec13f401b850e 0x229c01241898f36 0xf442c941e98806 0x13fc00d42f3829e) (w 0x574215401b850e 0x6840f984d9112e 0x1cf43cd845b02e2 0x18a42dc87430e2e))))))) (q (q (q (q (q (q (w 0x29d442d87928853 0x87414384ff120e 0x24c44bd442b8036 0x6dc13f818b09c6) (w 0x116c21481710342 0x1cdc39e8ad70f36 0x82c208842b0e86 0x13fc10e84bd045a)) (q (w 0x270c33e418b850e 0x1cf456b8727045e 0x4c0a388948853 0x10ae559800d0022) (w 0x2d6c489835b1229 0x1fac0d087b712f6 0x199a1adc62b0b52 0x18c222dc71f070e))) (q (q (w 0x244c3dc838703ce 0xd6c103897b0172 0xedc22d87e90342 0x13c41be841d07fe) (w 0x2d145a3844904fe 0xc0c21581b7045e 0xccc52f8a6505c6 0x1f640c58a8f0852)) (q (w 0x82c3c3894d0c0a 0x13fc10e84bd045a 0x1cba00dc2870036 0x173a05cc7e913f6) (w 0x1a6c00680110026 0x1a0c085872c8317 0x1cfc5c2873a850f 0x24ac54b435b8e82)))) (q (q (q (w 0xe1c332442984fe 0xc04335442b8e3a 0x85e10b876a898f 0x11ac3c9455f8e4a) (w 0x14241e2857688d7 0x15962848a2d0a1a 0x21c1ad8ad90f09 0xc34446821714fa)) (q (w 0x85e11881c30fc6 0x27e410b822f14e5 0x10a418942178036 0x2dac1c384c6861b) (w 0xdf41ff83b712aa 0x29cc117855f061a 0x12240ed4217842e 0x87410b8ab502f2))) (q (q (w 0x6210bc01b0032 0x621adc21d15a2 0x85c1ad81591506 0x5b42c742178036) (w 0x112c22d837d0f4a 0x175c398416d906e 0x25fc25544298e7e 0x183440585f10b1e)) (q (w 0x112c24884f70c0e 0x62c0db814e8abf 0x1bdc3a3892d15ee 0x138c22b84550d52) (w 0x5c427b88370312 0x1e1c30284ef043a 0x175c39a417194fa 0x10a453e81710e86))))) (q (q (q (q (w 0xd3c3d4417194fa 0x2b6410e80871706 0x6260c48742869f 0x1d1c214c22f0315) (w 0x29f410e88370aef 0x1afe10e8a8c8b9f 0x640c4834f0b9e 0x29f43c385cd0036)) (q (w 0x8bc596418982e2 0x1cfc5b3821d069f 0xbca0b8c1710312 0x106c0c5850d036e) (w 0x1aa437b87470d06 0x115c22a84e309c2 0x87427b84f3106e 0x1e1c30b860509de))) (q (q (w 0xbce55d850c8313 0x10aa2e7c7650922 0x13fc2e7818902da 0x5c410b87870c2e) (w 0x62610e857682db 0x116c20182e30f49 0x624225883706fa 0x10a610e84288313)) (q (w 0x13fc0b681890eae 0xaaa0b6c171042e 0x13840db84510926 0x23840c584f709c6) (w 0x185c3028687043a 0x1d3c37d86b10f0e 0x85c27f87610eb6 0x1c843b48669070e)))) (q (q (q (w 0x5b43a7842902da 0x5c602a87f882db 0x13fc0b6818982f2 0x5b610b801b0032) (w 0x2a3c10e8a750ffd 0x63e0c783ac8317 0x6c0c5c18b0031 0x2a4c0d4416d82da)) (q (w 0x76c02a81b501e2 0x6c0b6801902f2 0x1d2a00dc21709fe 0x924557874f16ea) (w 0xffc1db83d3115a 0x1cfa078c9050806 0x1dec3cb416d8eda 0x1d0439f874309b6))) (q (q (w 0x1d6c0f586488353 0x13c42258ae2842f 0x6a2155cb2d1562 0x12ac1c882e30806) (w 0x17ac26d8a3d0cd6 0x1814278830d06fa 0x1ada1d6c44b0f0e 0x255a214c7870c2e)) (q (w 0x1144343849307a2 0x13c41c581f701e2 0x1d8433481070efa 0x1d9c35886fb1572) (w 0xaac0db8429075a 0xc34302886506fa 0x87400d8787129a 0xd1426f87de81e3)))))) (q (q (q (q (q (w 0x41e2868509055a 0x1bfc35c844f089a 0x6dc20384910eaa 0x2b9c2f287870c2e) (w 0xab458c842e855b 0x1e542f28479032e 0x2a745738491080e 0x1da43af876506c2)) (q (w 0x3c610e80f10ed6 0xab628683c50e59 0x2b5a1a2c9350cf9 0x21041f68361845e) (w 0xdf417184030b1e 0x1e1c41b87a50c2e 0x135a1c5c44b043a 0xcc430a83ad83e6))) (q (q (w 0xffc11783dd0d0a 0x1cf426c872f120a 0x18141be839109e2 0x14443c388370a66) (w 0x6c1c586671232 0x112c10e80f10822 0x1a0c1178ae081e3 0x12443c38617055a)) (q (w 0x87407887470eb2 0x42c23a897a81e3 0x185c3b08731078a 0xab64a6881f0f0e) (w 0x2cb4156822f0d0d 0xbca078c21d01e2 0x12443c386170d7e 0x3c607887690eca)))) (q (q (q (w 0x12aa156c3190805 0x1dc427884b11676 0x1d72179c44b0ede 0x131c1c982f30bf2) (w 0x100c1ff82e3076e 0xc341be822d0352 0x17c43c386170c0a 0x1c2a0d4cae70f2a)) (q (w 0x92c16c82d1106a 0x8642468379051e 0x76c0e4807102ba 0x6a400c81ab03ba) (w 0x104c57385a90f2a 0x1814155830d06fa 0x87400d80f10f0e 0xffc1db85f88353))) (q (q (w 0xdf40d4877d0ece 0x7cc30a41a9861a 0x3c427f81a88433 0xaae11786c68353) (w 0x185c28885331149 0x6a44a6881f0f0e 0x3c427f81a90d7e 0x6a60f5827681e3)) (q (w 0xc2c52a88cb11ed 0x9dc0e3802484ef 0x293c1be89f102b2 0x28dc06589a706ee) (w 0x3d4095812f0cba 0x64116821d140e 0x21d2012c01b01e2 0x2ba426b422d80a6))))) (q (q (q (q (w 0x8041bd843b05b3 0x204c19a88df0f16 0x4ac0978053045a 0x6c012822d81ea) (w 0x70c118402581e2 0x3c4012817903b6 0x4ac0898812804b 0x6c50380f513ae)) (q (w 0x86a1c5c02501e2 0x5f41348a6b0886 0x4bc409884b13ea 0x3d44eb812b0226) (w 0x3c400d838b02fb 0x281c32e4025804a 0x5f60be822c81e3 0x6a1c5c37d1391))) (q (q (w 0xf1418043939006 0x8140d688de87a3 0x4bc029850101e2 0xe4c10e80f50256) (w 0x2542078c0250036 0x3d4095812f0302 0x12dc0e482308303 0x6c10e8180835b)) (q (w 0x4ac082897a8303 0x8bc48c81a101ea 0x13fc00c821d0302 0x239a0c0c01b01e2) (w 0x14c11788131566 0x4ac097822d0222 0x60427f8b7101ea 0x6e012801b01e2)))) (q (q (q (w 0x9400d81cb0315 0x60619a863681e3 0x76c10e81c30ffd 0x6c54780f102f2) (w 0xe0c39f401b804a 0x2112012c7690e42 0x2440ee40818102 0x2c042ce4091835e)) (q (w 0x4c603f813081e3 0x9b20c5cb010b95 0x6be19c823f068e 0x8160a181450991) (w 0x22da136c323074d 0x127c4ff41af835e 0x16c02985208727 0xb5616a82a480b7))) (q (q (w 0x21ea1d3ca7d0bad 0xfb600489091456 0x25a41bc833104c1 0x212a130c0a71196) (w 0x4ba214c02d09a2 0x1c2a217c3ed01ee 0xb12221c72d07ce 0x113e21782c58016)) (q (w 0x114639883e70e1d 0x10ba249c3e70c81 0x10a61f680f70852 0x10be51d83e71459) (w 0xfb407b8429089d 0xfb604c8a1681ef 0x16e047805b0259 0x10a648480f71456)))))))) (q (q (q (q (q (q (q (w 0x23c04c88e90229 0x10a4097812b113e 0x10a600380f71212 0xdbc227c57d05b5) (w 0xb7a263c0a7072a 0xdc422744d180ae 0x42227c0a70662 0x139c4b844f1900a)) (q (w 0x15de07a84288a43 0xbe42be83311165 0xe6c1ca84ea8b9f 0x80419a878b09ae) (w 0x249440944eb814e 0x3dc27f841109d6 0x4ba275c4290aee 0x204c26988a9011a))) (q (q (w 0x15dc27588b7066a 0x22ca214c0f70852 0x2bb2275c8b9146a 0x7744e345778736) (w 0x18de053850f03d6 0x16a35bc2f50631 0x264474405b81ee 0x1f3407b86bf825e)) (q (w 0x1c02d896301ee 0x3dc35f881280b7 0x3d4492805b01ea 0x32c458405b80b6) (w 0x242407a88b7035e 0x16e07b842900b6 0x6be21084230965 0x19da214c4a1096d)))) (q (q (q (w 0x29a259c7031236 0x2d9423846bf8802 0x1c5e00e80a688e3 0x2992364c08f0d91) (w 0x1b243fe89d7149a 0x29c20080f70e2e 0x1ed238bc909043e 0x98c1908671029a)) (q (w 0x53407789908643 0x23043ce40ef881a 0x232c34688cf01de 0x15c190839b0732) (w 0xabc3f0826305be 0x16c21380f7014e 0xbc432040ef8e2e 0xf9c362471d87ce))) (q (q (w 0x124c31e46c18d82 0x12ce58d84b28927 0x237c0bb81e910bd 0x211c02982c11026) (w 0x100c095812f1196 0x3d447580f7014e 0x1afc02d871701de 0x100c1cd817c81df)) (q (w 0x16c38b80a701de 0x32c02988f882ef 0x19ea0bec12b025e 0x2302362c67707ce) (w 0x5dc0538717035e 0x134c21c821a8e6f 0x8b210dc37706f2 0xa0410d88cb07aa))))) (q (q (q (q (w 0x3d439b80ef0972 0x16c05381af0e2e 0x237c47c40ef82ee 0x4bc32e805302f2) (w 0x29c1ca8a550256 0x16c07a80ef01ee 0x3dc0be417791d6 0x5f607a817706ee)) (q (w 0xbe4157826310a1 0x109c05380f502fa 0x29a0bec0ef00b6 0x5f4484421b87fe) (w 0x2a9c2fb83d0845b 0x1c54287899f0cf2 0xffc1a8837d0e46 0x1c9417c82ff0492))) (q (q (w 0x8b407780a706b2 0x10e60be80070fe6 0x7542b4880b07a1 0x5e4038891703d6) (w 0x237c097867902ba 0x1f344b188b10222 0x3dc1ac87250872 0xc1431f87150fe6)) (q (w 0x247c02d80070e46 0x29c116830302fa 0x344478443981de 0x187c2a585f10232) (w 0x87c5b587250c42 0x16406786370266 0x143c047812d020a 0x18fc378869905c6)))) (q (q (q (w 0xc0c48f833d060a 0x10e41e98679076e 0xbe43f982ff0492 0x5f405380ef045a) (w 0x159c55544d3800e 0x245c10f81eb16d6 0x134c3e688df02f2 0x247c31f8439076e)) (q (w 0x8b41818305000e 0x3dc053850f02fa 0xffa0bec0ef00b6 0x5de053890902ee) (w 0x10e607a82af0b9d 0x19e44eb8af9162d 0xd640c489171086 0x1c54390871f0922))) (q (q (w 0x5dc18184390fe6 0x109c07b80a709fe 0x16c003817d01de 0x210c0c4891681ef) (w 0x15f424883d30cf2 0x1fcc38a87210e3e 0x3dc11683030872 0x3bc0be800709fe)) (q (w 0x16e053805b084e 0x232a077c29f1195 0x3de45084b7093a 0x9220bbc487117d) (w 0x5f61cd83990eae 0x6263f082b30541 0x1da4116c0790351 0x1c4c3b286510daa)))))) (q (q (q (q (q (w 0x60008a208543 0x36221cc0f3136d 0x1a406c44878222 0xb422244d38226) (w 0x9a60798269025e 0x1cba2b3c05b1201 0x173e248856987ce 0x13da2fbc4511636)) (q (w 0x1bba30fc50f11b2 0x218231bc50f11ca 0x84c09f861f083a 0x240208a5301b6) (w 0x13dc30885830a8a 0x3b452945458a1e 0x3cc095400b8016 0x12cc1f3869c8c3f))) (q (q (w 0x15ec2a1880b10c2 0x11140ae82130b02 0x1b1428784190892 0x7842c188aa8c7f) (w 0x143c27b85450c22 0x112c31f84428cbb 0x36c1b7865d0cf3 0xdf402c8053025e)) (q (w 0x29c47588cb0552 0x124c22886370d8a 0x19e42a2465d8082 0x4ac2ab80db06de) (w 0xaa41be80410cba 0x1b1405388eb1196 0x151624984510c6e 0x202c25985cf0a0d)))) (q (q (q (w 0x114428784f30c0e 0x5040a188168a0f 0x143455f805e8287 0x143c0b781430836) (w 0x18642a04143883a 0x50c00180010836 0x115c22a88110aaa 0x50e270841d0a1e)) (q (w 0xf9c38e85f30e5d 0x183440585f10966 0x114428784f70c0e 0x72c082814282df) (w 0x23e4076800b0256 0x1124225844304d2 0xaa4249854502de 0x1b1405388eb1196))) (q (q (w 0xdf428384510c6e 0x50e4e7872e8017 0x50c1f389cf0e19 0x4ac54a81050d82) (w 0x23bc21c88f901da 0xedc19484510016 0xf5416088f3019e 0x159c05388eb1196)) (q (w 0x10bc46d40cf8d7e 0xdf428780cf09fe 0x33e35f88f3076e 0x50e47a858f0d59) (w 0x2b02283c5690e19 0x196a067c909019e 0x32416c4541870e 0x1044095808f022a))))) (q (q (q (q (w 0x1f8426382dd06d6 0x2b044a9868d105a 0xdae0538983019e 0x1d2c0d7855f1659) (w 0xdac0ab8159055e 0x29c2878ac106fa 0x1d5c1b544c7819e 0x14040538401098e)) (q (w 0x131e076894a86d7 0xafc24688490361 0x1f8446384130802 0x33c02d80ef1196) (w 0x88a067c0a709fe 0x2b0406780ef82ae 0x13aa067c36b00b6 0x7a0d8c0a701da))) (q (q (w 0x33c1b5c05b000e 0x51c0a8846c819f 0x7340a681cd09d7 0x1c441f387328a8b) (w 0x15561cc840287cf 0x90411e80f304c1 0x33c2aa80a684c3 0x33e003805b003e)) (q (w 0x3fc08080d114dd 0xcc410184d68aab 0x9944fe44e789ce 0x157e248847a84cb) (w 0xdaa2b3ca791599 0x33c05384030736 0x10ec1d6881a819f 0x16428081e102ba)))) (q (q (q (w 0x24042ab808d020a 0xdcc4b7835300b6 0x231407688f901b6 0x242446b82490692) (w 0xae447580a707f6 0x2dc4111436b819e 0xd244b7805b075b 0x29c1fd89090492)) (q (w 0x10ee06782b911d6 0x114447f8105139d 0xedc283843b0632 0xd2446280ed11f2) (w 0xfec48488d70492 0x33c15c88eb014e 0x1de221dc36b0d82 0x7ac0d084430fda))) (q (q (w 0x124c18784510a5e 0x1f0406d80a70622 0x16c48080cf1212 0x2340cd8a4e8a5f) (w 0x131c47c852f0d82 0x242421d88ad04c2 0x33c05383fb0a0e 0x202c5bd426191e6)) (q (w 0x12ac2fa85ed0a66 0x25f422484510bee 0xdac3ee84fd0d82 0x924362834906a6) (w 0x141c171850f12a6 0x29c1fd83b711d6 0x242413080cf0572 0x13f4265837286d7))))))) (q (q (q (q (q (q (w 0x22b421dc28504f6 0x29c1fd826106d6 0x29a130c909019e 0xdae47589091182) (w 0x3440fa85430411 0x147c599800109c6 0x41444581a5033a 0x233447c812b0166)) (q (w 0x1a7402d89011212 0x18fa104c6f31022 0x16c48080db06de 0x124c46582a906fa) (w 0x23ac484839514aa 0x1044c680a7019e 0x20442a8815b0412 0x115422b86f304d2))) (q (q (w 0xf141e784190892 0x17dc08b800b02de 0x1e0422188cb0552 0x2404171850706fa) (w 0x2954249845100b6 0x242413083ff072a 0x2e05380cf11d6 0x44447c8a6b04d1)) (q (w 0x2c36284d301b2 0x232c3c082bd0886 0x29c1ff837d072a 0x23ac48480cf05c6) (w 0x9841b5845111e6 0x2e48184bd0a0e 0x13cc303880b0a11 0x10bc287821b06fa)))) (q (q (q (w 0xdac47985f70016 0x3cc47c400b84c2 0x1f72020c90901da 0x5be1cd899b0662) (w 0x2c104c39b07fd 0x2e1308909014e 0xabc4928275089d 0xbfc21389890642)) (q (w 0x33c05383fb04ca 0xd241a984d684c3 0xf7440687f484d3 0x984208820304d2) (w 0xbfc17c805b098e 0x33c05383fb04ca 0x86a130c5010016 0x29c06782f91196))) (q (q (w 0x1e0213ac00b04c2 0xabc3a5874f14a2 0xc0c17182750eae 0x98406780a70016) (w 0x986003805b003e 0x25c213ac95307fd 0x2bb41a483531312 0x15f41ff82af8736)) (q (w 0x33c18182ff15da 0x29c130839b0016 0x2e02d8007003e 0xdca130c0f31355) (w 0x13fc005436b84f6 0x27b44e2888e86df 0x188420cc5830a66 0xedc1b783e70602))))) (q (q (q (q (w 0x110e479805b1202 0x4b43ec81050451 0xc64108807f0af6 0x23144be80db0082) (w 0x296c12483490fba 0xf9c4e988ad03f6 0x2424475890106de 0xae405383fb00b6)) (q (w 0x21c2020c443019e 0x101409587a1020a 0x18944f684c501b6 0x184430285830a66) (w 0x86c1be839509e6 0xdbc1f3842f03f6 0x33c053850f11e6 0x23ac48480410016))) (q (q (w 0x2424104805b1202 0x21ca020c041014e 0x4b408a80590fde 0x26241b982d705a6) (w 0x15f44a981b10692 0xbfc18182f90016 0x10402d8007003e 0x2e06780a707f6)) (q (w 0x4bc0cd80c30fe9 0x29044f382d7025a 0xfec132800b048e 0x33c05382ff05f2) (w 0x16c003801f06de 0x3bc465400b8082 0x10417c800b07fe 0x1c00f80cf014e)))) (q (q (q (w 0xabc1ac400b80b6 0x2c1cd8aed0afa 0xc0c02d8007003e 0x33c053804105fe) (w 0x45407688fa800f 0x106090800b9482 0x16e02c800f105d 0x20e2053c0070f0d)) (q (w 0x68410986f90e92 0x18a44bd80b90fa6 0x1da205cc513000e 0x1ba2067c765139e) (w 0x2e4077c6e7139e 0xeb44178019019e 0xd2406d80f512de 0x14c5268a41025e))) (q (q (w 0x104007811300b2 0x1c08284ff076e 0x10d407a84e68083 0x13f400788c506e6) (w 0x2c1a4816f0a42 0x10ec4a9824914ce 0x100c15c804115da 0x52c0a682688017)) (q (w 0x290407680f30083 0x172a05cc00b0256 0x2cb421d859716e6 0x174c3fa88fd1272) (w 0x1a9c0a8814702a6 0x4ac17180ed01e6 0x2e41e983d50806 0x2e6003800b09fe)))))) (q (q (q (q (q (w 0x2cda067cb790e5d 0xdcc1018269086a 0xc6407a834912de 0x100c482812b1482) (w 0x23fc00784ff149a 0x23f2090c00b0172 0x1acc3b0414b951e 0x2d2c10b82f3019e)) (q (w 0x17c43f58af10a26 0x18ac3bf85df1016 0xa842898629129a 0x10f421d80070032) (w 0x9ec1b9831d099e 0x52c18c8271050a 0x155c03882e301ea 0x66c1ea84030256))) (q (q (w 0x2e447f812107a6 0x2e27f83b70016 0x2e6017802b06f1 0x33e28985150ed1) (w 0x1c3a090c0070036 0x2554259816f8a2a 0x10a20d8c007019e 0x13fc00583d9045e)) (q (w 0xddc07680408413 0xf5c1f483491602 0xf6413082090572 0x279422940418016) (w 0x1c14a85a30b7e 0x86e00387b28413 0x2d2c3d642658ba2 0x66c38d801900e2)))) (q (q (q (w 0x1a5c0898b010aae 0x1c382870d0e1e 0x6403881a88543 0x155c0cd86430353) (w 0x1cf435181131602 0x1c6a169c0070e7e 0x1e3c078c2ed01e2 0x98415082d30a2e)) (q (w 0xedc00384ff098e 0x98415042d787b2 0x19a2150c4ff098e 0x1674580864d0272) (w 0xd6630b858e85e7 0x66c2ab81a90c81 0x82434f81131602 0x6a6003826106b2))) (q (q (w 0x82632581390ccd 0xbcc0d485d31602 0x131c13082d301e2 0xedc16b82a109fe) (w 0x2e005804107b2 0x16fc16687fb1309 0x10600382950b46 0x155c07680f30b61)) (q (w 0x3c6082810b0256 0x26140d4c0070d5d 0x1c08588188543 0xca2179c29505af) (w 0xeb6005836f87f6 0xf9e1eb82b90651 0xeb6005834d075a 0x26120d4c0cf0351))))) (q (q (q (q (w 0x189c39840f181e2 0x2b9a214c007019e 0x1a1c0d084910af2 0x2614078810b0032) (w 0x1c0d48429052a 0x13840a1850c81e3 0x9fc3c6861703ea 0x42c37387870b0e)) (q (w 0x1d9434280cf0242 0x3c437c872f0ec2 0x88a078c0070362 0x3c44a981570242) (w 0xdf41db839b0732 0x1c28a862681e3 0x6a62df83588287 0x4ac07680f305a5))) (q (q (w 0x1cfc0d48985020a 0xf6439387050e7a 0x13fc1db83ad01e2 0x17fc27240f18016) (w 0x6c6003892c8353 0xb4e1f5834d07cd 0xeb600385171259 0xe9411782211591)) (q (w 0x2cb21f3c3eb069a 0xbb411783a50442 0x1c1be862307d6 0xedc169851707ce) (w 0xfac1eb823d07b2 0x2e005834d01e2 0x254a078c80b0b1d 0x68417942d38f9e)))) (q (q (q (w 0x8f411f83d6874b 0x1c0b3855a87af 0xf9e15c860287b3 0x174a214c22106c1) (w 0x314352442f80fe 0x10ee576852c818b 0x10f62c787db1309 0x1cfa221c0070f1d)) (q (w 0x275c5c4444f9406 0x124e248852888a3 0x12ae38182ed0e61 0x24f2259c22f15c5) (w 0x108450244cb852a 0x197a267c41f02ae 0x101426541a38346 0x139e1a4895889a7))) (q (q (w 0x13ce32481670c71 0x11e2283ca5713e9 0x25ba287c70d1636 0x1ba2290c349069a) (w 0x209a296c75b02ce 0x1c314452f8a2e 0x15a6003892e8ab7 0x2c4b7852114d1)) (q (w 0xf4443c86148a43 0x254c556825e8b47 0xd8e00383628b7f 0xfca1fbc00707ed) (w 0x1c1d943f3800e 0xec600383b08767 0xfc21fac00707e9 0x1c1b343f1800e))))))))) (q (q (q (q (q (q (q (q (w 0xda6003836886cf 0xed21b2c00706c9 0x1c16643b5800e 0xb3e00382ce859b) (w 0xb42165c0070595 0x1c1ed42d1800e 0x173e003892a87b7 0x259a2f6c00712c9)) (q (w 0x1c3c645f1800e 0x144600385108be7 0x18aa2fac0071299 0x1c4b045f7800e) (w 0x180e00389ac8bff 0x62303c0071325 0x1c25f4019800e 0x18360038790897f))) (q (q (w 0x261a307c0070c1d 0x1c0664611800e 0x186600387a4819b 0x1e622aec0070ab9) (w 0x1c5174621800e 0x189600387d08c47 0x17e2313c00712ad 0x1c2c345f9800e)) (q (w 0x18a60038ae68b0f 0x11d2315c007160d 0x1c2f44475800e 0x18de0038b1c8bd3) (w 0x73a2b6c0070ad9 0x1c4af41cf800e 0x1976003897a8c7f 0xc3233cc00711d9)))) (q (q (q (w 0x1c41b430d800e 0xc4e00383128d33 0xd6a34ec00710cd 0x1c13f435b800e) (w 0x1a96003894e84ff 0x6a353c0071111 0x1c5a9401b800e 0x1e003840e8d5f)) (q (w 0x1f241cd82e711a5 0xc0c20083030ea6 0xb9c1d088ba85cf 0x103e194840085cf) (w 0x8bc3f846b38806 0x62360c2210d7f 0x87c0c146c583ba 0x70c44681db005a))) (q (q (w 0x8843f881550db6 0x94c07288e28dab 0x19ac1ff84e70e46 0x12d4224821f0dd6) (w 0xb9c38886d50da6 0x1b6c3ae81c9061e 0x23f41cf82210fe2 0xd9a173c7530d66)) (q (w 0x25241b244e78b76 0x1bce54789f68dab 0x1eaa16bc3c505ad 0x26400c47178342) (w 0x1bce4dd86f28e3b 0x1cde0aa84a10975 0x237212bc30f04ad 0x135c062c203018a))))) (q (q (q (q (w 0x87c4be83490822 0x13fc3798a671482 0x29023b6c22f05ce 0x2acc309826912a6) (w 0x95c1108aed0eda 0x12e2173c2e70de6 0x1bcc17383fb09f6 0x184e016818285cf)) (q (w 0x7723b6c2210ffd 0x1b72146c1db051a 0x1c5639687151422 0x8843b7c5151659) (w 0x1de601582c48ee3 0x16622dfc7530b7d 0x166a3bdc389071e 0x4bc079878181da))) (q (q (w 0xef439947858336 0xa540d086248f0f 0xbfc157857c8f1b 0x1e4619484028f1f) (w 0x1e5e17283bb07e9 0x166a3ccc49f0f89 0xfc23cdc08300fe 0x1e86171826584ca)) (q (w 0x99628d838304c9 0x2c0432781390cd5 0x9c08f80aa8f4b 0x1e6c2cd812d0f53) (w 0x1e9433581390c9e 0x112444d850c8f4b 0x1d9c13f86170f42 0x145c1f1876b014e)))) (q (q (q (w 0x1c4411787f10442 0x1c8c5408787008a 0x193c3d280ed0186 0x1e861f5866b0272) (w 0x1e8434481350cd5 0x4443cd812e8f43 0x193c34487a58256 0x1e843358139026a)) (q (w 0x20e40f281d28f43 0x160c0fa82130a9e 0x18a428885ed0fd6 0x48c058454f8a2a) (w 0x1eae18a80bb0c53 0x6443d5854f0ecd 0x3ac37587f1030a 0x1c4043879b0da6))) (q (q (w 0x8bc35a86fd0ea2 0x1ea42cd454f81b6 0x1e942a7812d121a 0x1d0409d8b010a9a) (w 0x4ee04e81170f42 0x29c2f986171541 0x1ad437e8223030a 0x254c138801b0ed6)) (q (w 0x1d4c595876b0a26 0x1e843a08401076e 0x295c07c454d86fa 0x2434097819b0206) (w 0x40e1418adf0132 0x24c15e84870b35 0x1e144658395011a 0x1e843a086c10206)))))) (q (q (q (q (q (w 0x15343b984a50276 0xb142cd41038ea6 0xb160888113024e 0x232c1ca82bd01b2) (w 0x1dcc3d087410f0a 0x1d72243c7530a9a 0x9fc01880330d1e 0x4442cd887b000e)) (q (w 0x14641a8899f1382 0x1dac4838adf0746 0x12941be87a10e82 0xa0c3a9877305c6) (w 0x40c36981eb0a9a 0x1b04243813b0c9e 0x160c41c8212800f 0x3942f885110cba))) (q (q (w 0x40c50d80188207 0x87428986eb031a 0x41408887f10b36 0x241c1a8899f1382) (w 0x1d4c46089f70e46 0x1dac11786fd0ea2 0x1d0400387670d82 0xdbc335813b0f42)) (q (w 0x1e843a080070ece 0x16fc4708722800f 0x126c22b8a970836 0x9c435a86fd095e) (w 0x1dac28a875312a6 0x40c0f78aa28207 0x181430b86c10ed6 0x1ad437e80a70bd6)))) (q (q (q (w 0x254c13883b70c9e 0x1e843a085150ea6 0xb8c17f87670e22 0xffc201895305a6) (w 0x1d043a9813b000e 0x8a003c66b0f42 0x59403e803904a2 0x147c0d3832d01d2)) (q (w 0xa5c2fe85590b5e 0x125c24c84e50c02 0xecc32e80bd040e 0x33430a850d0a16) (w 0x14cc30b858f0216 0x1444053855b0b8e 0x13b410f86eb0436 0xcf438886b50dfa))) (q (q (w 0x29541ff8733076e 0x1c34481330c9e 0x1e843a087530cd6 0x81c47a85648047) (w 0xe1c2f888e110aa 0x185c30286b50dfa 0x73c4784039814e 0x84410982cf03ea)) (q (w 0x9dc1b980db0496 0x160c2f580390e46 0x86c28880a70b56 0x8c3b5801b0dd6) (w 0x1ad437e83ff0692 0x295419e82e30e22 0x1c34481330c9e 0x1d4c3d087410cd6))))) (q (q (q (q (w 0x6c0038b3c8047 0x1d4c52a8023073e 0x4cc32787a10e82 0x8e33580070d12) (w 0x185c22b84551541 0x1dac053827f0be6 0xeca01cc6b50dfa 0x954524893f0212)) (q (w 0x171c1b38365049a 0x1bac072821b0b76 0x1c8c1548733043e 0xedc01c839b11a6) (w 0x8c201840106fa 0x1d0435a87510ea6 0x1c33586890f42 0x26e42a240238e22))) (q (q (w 0x6c34c875d0f46 0xdf425287530ed6 0x24340978983144e 0x2241828b091332) (w 0x1d043a985150046 0x1a24099864f0f42 0x2ea011c66b000e 0x1d9c01cc3150f22)) (q (w 0x1a24099864f0046 0x1e843a0866b000e 0x8e40585f4800f 0x17fa05ec1651101) (w 0xac416a41038342 0x4ee30582cc8213 0x15a20e7c15b1551 0xc8c1da41ef8646)))) (q (q (q (w 0x2c60e380b0840f 0x25f2128c1a5127d 0x2a6a16ac4591302 0x1a1a008c011001a) (w 0x262c42b436f8216 0x97612e886f0492 0x21b21d1c1db0031 0x6f411544878b06)) (q (w 0x12660fd86d4837b 0x17aa24dca550801 0x69a257c4b1014e 0xda20d3c29d0ac6) (w 0x8c284429d8b76 0x12c644285f48047 0x6a272c5a90bed 0x7c10f87250a26))) (q (q (w 0x153610f801a8a13 0x3622a7c5790bed 0xef41f9455994f6 0x15960548b208ac7) (w 0x9aa2bcc45d0971 0x17942fb426b805e 0x124428a80228b7f 0x77430981da8047)) (q (w 0x17fe17b83f48bfb 0x77c220827b04d5 0x9ae22e81750af2 0x110a220c2950a9d) (w 0x28a40eb454f877a 0x220c37241d783aa 0x1762300c6ed0a32 0xf3422145d989ca))))))) (q (q (q (q (q (q (w 0x139c10d43cd8a2e 0x15ba305c25309cf 0x136c31346138126 0xb7c13e868c8c4f) (w 0xc8c24c427d85ba 0x1b061d084028933 0x1a1236ac9c90761 0x16fc23e4785878a)) (q (w 0x16fe2f8866088fb 0x19aa12ec49d04b9 0x1daa2f8c6eb01ca 0x1454289876705ce) (w 0x42602b81088f23 0x18c2194c7730651 0x247429547a1870a 0x2c9439f452b92a6))) (q (q (w 0x1c6c08e873e8f53 0x24033803e8f57 0x1c141d2867c80cf 0xe9642087270e7a) (w 0x1eb60ac8b150501 0x2caa3d9c2f1059d 0xd9a3dcc6d90afa 0x1f0e1c287bf81ca)) (q (w 0x1f3604c890b0f95 0xb7a02dc05b0f95 0x492158c2e10562 0x87c06747d1820a) (w 0x144c54e47db8a9a 0xc0c20787c88fbb 0x1f6c10f88290fbf 0x20a400d454d8a9a)))) (q (q (q (w 0x6c28987128fb7 0x28622a6c54d043e 0xe0c1f9446788ce 0x1fa623284b88fc7) (w 0x199a211c42310ed 0x90c0c347ed826a 0x5f61ca817c830f 0x17fa360c2ff0d81)) (q (w 0x145c2b145ff8a3a 0xbce1e282f28ac7 0xca2157c23f055d 0x5540334329951e) (w 0x1fce57689d280cf 0x3da014c1910051 0x64c39b40f78606 0x1fd60b78b688e6f))) (q (q (w 0x1ee2352c5170d49 0xc00047b98dc6 0xe289830c8003 0x1872186c1330aa9) (w 0x10dc2464555860a 0x18763b880ce886f 0x189a34cc5190d31 0x147435746278a26)) (q (w 0x600280008a3b 0x19c2001c4ed0005 0x239c13180090f46 0xdca002c7f70f6a) (w 0x42c33e44cd899a 0x1abe0e287928ce3 0x19423b8c5130e69 0x71c3ee47f98a26))))) (q (q (q (q (w 0x33c10e8315015e 0x1e43fc40af8fb6 0x1c4057854d06b6 0x1fee0e186c486b7) (w 0x15341ad87f900f2 0x6c0678071015e 0xb0403f806e86b7 0x6c0f480af0246)) (q (w 0x1f6c18a821d0176 0x71c0e4819480df 0x1f6c18a806f015f 0x1d9443582f280df) (w 0x48e0e585130d16 0x16a403089b5059d 0xec42e485c50a96 0x10d41b987250646))) (q (q (w 0x1d5435c828f091a 0x4ee09d83b280c3 0x1a2c099810b00c2 0x13fc3c885130cda) (w 0x1dc403787f90386 0x2d141a4833d076e 0xc241ee83fb0f26 0x8bc19782e30036)) (q (w 0x7242a687db06b6 0x5cc00c4061843a 0x5642a680610246 0x1dc40e481c3045e) (w 0x16d431740618036 0x19b43458725061a 0xa4428986b90eaa 0x144c3454123846a)))) (q (q (q (w 0x2aea0b9c7710216 0x1e4422484c109ea 0x6843c284ff168a 0x1dfc1158229076a) (w 0x16942d38533103e 0x1534166813b0b5a 0x1dc419782e306b6 0x1f6c03083ff06fa)) (q (w 0x6c0b98a910032 0x26f4091413b845e 0x1c9419e879107ca 0x1d940be88fd09fe) (w 0x1ae43aa866d1576 0xc240db81590a26 0xdf403787f9065e 0x5cc3ed806107fe))) (q (q (w 0x1dc409d8295045e 0x6a030c54d0036 0x484030821d0fba 0x18628a86868037) (w 0xfe200dc21f0035 0x1be420873f0286 0x21ca090c4e504b1 0xe145af41238212)) (q (w 0x17f209dc3f707ea 0x113c22041738356 0x14bc39387050e7a 0x65619f823a82fb) (w 0x47616687e70239 0x1c0a106c20d0599 0x94c1b1421d877a 0x155450e8b08843f)))))) (q (q (q (q (q (w 0x1832186ca4f060a 0x14c41b4432f8272 0x120c1fe433f842a 0x61c16a89810d82) (w 0x199216ac4590606 0x2d3c387435b81ca 0xd343b9853487eb 0xd941ad86e487f3)) (q (w 0x1344464421f843e 0x14aa12dc25b10de 0x2c2a1adcb2b0622 0x110648e8a8b1196) (w 0x1e2c10084f909ad 0xcd40c0841105b2 0x1f820c0c78b0402 0x26241a4857d09a2))) (q (q (w 0xfe4507420184c6 0x1f5c44743f988b2 0x7ec2d14483819a 0xe6c3e485208983) (w 0x6c368860089a3 0x13e64f3872289eb 0xc8c066882106d1 0x14c614a82cc8a57)) (q (w 0x197229ac4910fc9 0x10242ae454d8342 0x1d84136875a8abb 0x9b639087670e62) (w 0x1f8416f80570641 0x39430545a38c5a 0x67c03d83d88b4b 0x39e0738aea8b4f)))) (q (q (q (w 0xaee3e282bb0501 0x1b9a12ec24304b9 0x254c20045ad9486 0x9fc1af82128b6b) (w 0x19721afc5110b06 0x28622e2c5871072 0x118e2318747047e 0xc8413182a312d5)) (q (w 0x1ae626d88688547 0xcba360c3bd04c9 0x130c38c432f85de 0x107420b87290ea2) (w 0x19042c28650883b 0x2ca406083fe8987 0x182601586088b0b 0x1c6657682770805))) (q (q (w 0x1c9621f819308d9 0x17341f884a70c4d 0x173c34544a7814e 0x16cc01184088c4f) (w 0x18144d7855b0bf6 0x20442ed85af014e 0x189c1c1838d15ee 0x19fc1de83c70796)) (q (w 0x1a2c26d85190cea 0x129c2cf40238cfa 0x19f40118345014e 0x8e34584db0a32) (w 0x173a1a2c5f90d15 0xedc011868b14a2 0x3b42e54023868a 0x44c098434581e6))))) (q (q (q (q (w 0x14ec09c80148263 0x27a21c6c0ed01e6 0x12e4124827b099a 0xaec1ce899b12fa) (w 0x280215dc459151e 0x1a321e3cab71566 0xb6c2d181890512 0x25ba0c4c00b04c6)) (q (w 0x3b44a0428986d6 0x1c3403c864a86d7 0x53419a836a8797 0x107c3d18095011e) (w 0x19e03f806686d7 0x1572253c22f0025 0x149449b85db09ba 0xda214bc297052a))) (q (q (w 0x152c2dc811901f6 0xf941d885c90b86 0x32c45b40fb8646 0x4bc00d80f88233) (w 0xd4c27e44cd921a 0xa3226ec3ff1482 0x28a2a5c1c30db6 0x37428f852301a2)) (q (w 0x153a000c00110c2 0x152c3b640a38a2e 0xa322a5ca8f0036 0x2af4150455d8d5e) (w 0x28322cfc7330f22 0x14142cd45b388aa 0x175a2e1c4391602 0x1e443a045c99502)))) (q (q (q (w 0x6c2f846278a2e 0x160c2e282128be3 0xb1439146af8a22 0x36c2f8812b025e) (w 0x1bac3a886fd0d5e 0x8942f642c58036 0x17c6288880103a6 0x78c2f680bd0425)) (q (w 0x1c406d85f103ce 0x41408787bb0256 0x1bf42888583058a 0x1ccc00d86eb0ea2) (w 0x2f636986270c9e 0x7ac3b383030359 0x36c097807103aa 0x1d4437e85c50426))) (q (q (w 0x1a24085801b0dd6 0x14442c188010e66 0x2f436986270c9e 0x4ac4e88a52858b) (w 0x42c16286af01b6 0x1d4437e80bd0d12 0x189c399801b0dd6 0x3a419640bd8da6)) (q (w 0x19429c85af0a3e 0x46c28583430522 0x66455e85690c22 0x454059865d033e) (w 0x36c095812f00a6 0x6c37586fd0d6a 0x202c10d8549013a 0x1ccc344810b0bea)))))))) (q (q (q (q (q (q (w 0x1abc3754065800e 0xa4637e87510036 0x1d4437e80650d5d 0x1a24085801b0dd6) (w 0x36c3d240658e66 0x18a420042918522 0x2fc11185650322 0x1e6c586812b06b6)) (q (w 0x19414881050f76 0x9f2032c01b0ea6 0xc1458489990112 0x1d4c05e80650e22) (w 0x1d02032c6270da6 0x20ec3e140bd8b92 0x2f4399429181ca 0x1b5205ec00700ca))) (q (q (w 0x141407686890216 0xb8c364862d0b36 0x1c1be83bd0886 0x175c10d85c70e46) (w 0xb163888763000e 0x18fc08181f90475 0x171c3a8810b08e6 0x1afc344423b8436)) (q (w 0xe243b582210476 0x6c3758391071e 0x175c39980070cd6 0x8ee3998007058a) (w 0x8ea162c0950add 0x1d0431386d3017a 0xbac0ca40bd80ca 0xefc31b84730362)))) (q (q (q (w 0x17443cb85c70ea2 0x2d642a741958436 0x8ee00382c30b86 0x11cc0ca80b70d5d) (w 0x1c11d86890216 0x6c37587510dfa 0x2de391821b0b8e 0x1abc166810f1685)) (q (w 0x656524821b0b56 0xb1c49f83bb07e1 0x93412a819500f6 0x2a0407287c308c2) (w 0x1d4437e86b50cd6 0x17442dd801b0dd6 0x1d0405e80b70436 0x1b4c399862700ca))) (q (q (w 0xee4175859880cb 0x1e5c3bd81b10c1a 0x77203dc21b0ba2 0xb74147847b032e) (w 0x2de032864f0116 0xb8205ec01b0dd5 0x18c0d341958916 0x8ac1d981bb0086)) (q (w 0x151c3ec881f0236 0x18e17683cc8087 0x100a08dc3870f7d 0x189c32e41a784fa) (w 0x5540e185fc8363 0x6ee00d80650462 0x6c20c7c155031d 0x1164582423b832e))))) (q (q (q (q (w 0x1c3c3844284fb 0x21c0ef40078a2e 0xa340e2876c858f 0x1d4c25c8281096e) (w 0x2da175c01b00ca 0xb7454387630922 0x1d9c17687110116 0x1794032864f05d6)) (q (w 0x1c17185170bee 0x12dc211828c816f 0x1d9c25c87e90502 0xb8c03280b705ee) (w 0x1fc205bc01b000e 0xbb43b384b70392 0xb7600382e30e22 0x12e416e80871509))) (q (q (w 0x1c445ac82ed0ece 0xb7600382e300ca 0x98c39182910cd5 0x12e43b388350eba) (w 0xb7c0ae824b082a 0x1f4c032808b03be 0x145c2ad85df0b72 0x1dac00d86eb05c6)) (q (w 0xa4616e8007016e 0xd60ef803505bd 0xbdc3b385e10971 0x2dc16e82910c9e) (w 0x1e032800705c6 0x9aa01ac0350971 0x8ec0ee40b78902 0xbe4467426b80ca)))) (q (q (q (w 0x80446b83208523 0x232c54583ff0632 0x1c1ff87408403 0x1d4c460872285bb) (w 0x1fc2175c0070e82 0x424493848d093e 0x8ec13581db1362 0xdcc280810b0806)) (q (w 0x9244a983490d12 0xf9c194873304be 0x1c3a0875305d6 0x9da135c72300ca) (w 0x97c18c80810f02 0x1dcc15c85070546 0x1c3a080650ea6 0x2cf2040c26b0e46))) (q (q (w 0x42c11d81db02f2 0x100c1cd8aad0d12 0x19400387410ea6 0x20639980810e46) (w 0x1d8c078c0f10be9 0x1d9c31383b70102 0x265a040c2dd04d6 0x1fc453588af0912)) (q (w 0x194040826b045e 0x8ee00d8b3c82f3 0x1c8c040839b02f2 0x16d2040c0070e82) (w 0x11c55e82cd05c6 0x24fc08781b10766 0x93418f8325126e 0x394273836504aa)))))) (q (q (q (q (q (w 0x1d043a987510d6a 0x156c2dc8733000e 0x17d440f85f70b52 0x11e04080bd0c4e) (w 0x1c442be829f118d 0x1d4c1be866b008e 0xaa4121823d00ca 0x1d0448280070e82)) (q (w 0x42421b4047800e 0x6ac44681db02f3 0x100c3f987ef0fe2 0x1d4c469822107fe) (w 0x11c03280070e82 0x6c600d8222808f 0x63445784890e49 0x11e02380650362))) (q (q (w 0x11741d789dd016d 0xd5c11787f1115e 0x19400387410102 0x1232040c231008e) (w 0x5e425b40b78212 0x127c44681db096a 0x11c03280810356 0x20619482d2808f)) (q (w 0x426032804702e1 0x36c09581050b3d 0x1c4428885830426 0x70c117880f0c4e) (w 0x4240ae81750fe2 0x1d04023876300ca 0x11e00d86eb000e 0x9fc0018449166d)))) (q (q (q (w 0x1c8c2d287108213 0x1dac1cd80c10cd6 0x1d743a9837d0212 0x189c0038741008e) (w 0xffc4a981ba8213 0x1d043a9810902f3 0x1d02084c047000e 0x6ee0848007081e)) (q (w 0x7140dd84a107f9 0x19425c84b7051a 0x82c02380070e82 0x100c3a041bb8212) (w 0x189c078425f800e 0x6ec3b38763076e 0x42400387410802 0x119c2ae846a81e3))) (q (q (w 0x8f447e84b904ae 0x292c34c4109847e 0x1d7400387410377 0x4243b3876b008e) (w 0x3c403280470416 0x95e3a980070e82 0x8f412b88d304bd 0x1d4c003874101e2)) (q (w 0x186417a8a9684af 0x4243b3825705c6 0x1c3a080650ea6 0x3c43b1820b008e) (w 0x2924082856881e3 0x1c403b82cb025a 0x86c12981210b56 0x1d4435a873309f2))))) (q (q (q (w 0x9c411f80470eba 0x1d9c13d828305c6 0x193c17f8711061e 0x243c1db86270622) (w 0x1f3a03bc0070e82 0x4260038741107a 0x1d9c4ec81bb0ed5 0x1d4c11e80770212)) (q (w 0x11c3ae80070e82 0x11c3a9817880ef 0xdf403b80070e82 0x1e023875d0d32) (w 0x64c25a8485115d 0x3c402383930fe2 0x13b4003876700ca 0x17f40d5876c800f))) (q (q (w 0x88403280470ea6 0x1c3b580f10416 0x136c3104007817a 0x13fc00340478cda) (w 0x1f84332804700cb 0x198c465837d053e 0x2302023c65b0736 0x15f446584b7057e)) (q (w 0x1de1ca86630cb6 0x1dc05ec6990cd1 0xe6c336866506fa 0x11c4202893c81e3) (w 0x17dc2f280770cd2 0xa3c13186670736 0xe542be80f10fc2 0x3bc6630cb6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,116844884890759962116500705805472265602472238071743685069201612810),(1,1090003066655023192),(2,571997215260460432665081200814),(3,1982578),(5,133605495595214),(6,125355869667463),(8,1026916933852004494),(9,125355869667475),(10,657604719695413264),(12,1425454),(13,183),(14,9150639026582163423439),(15,14362787926),(17,1116978477213294620),(18,9150666047630171045977),(20,118207567437958),(26,8892267506062165663886),(28,16175079569),(31,756684461521862790),(32,15237492540627860717647),(33,69288159443515200120981343496594210833),(34,13892796561),(35,581899828548337368360288895000),(36,3813882065134531181969828853543102339344777250),(37,132506655072457),(42,11745411211),(45,13892968587),(47,386577386038278509654456906192164514570246),(48,131951865372700),(49,508960089508675613),(50,1925234),(51,11611021451),(55,1094506665880027232),(59,70730462459688301248495640),(61,8275540061166663158907882950623257),(64,1085492869623160989),(66,1040445877024596103),(72,129206509232267),(75,127007485976711),(81,53332421509152),(83,3383424),(87,132505111208081),(88,114360820310152),(90,38689869442725882091987023),(91,8707921672962181513359),(92,118761685377159),(93,132506252443793),(94,1080930437935333400),(96,9187505493132019638479),(98,1491123),(102,1558296054712647709),(103,16644964481),(108,990908476791406732),(115,1396163716931960851),(119,72544183072809959893098522),(123,72846451628440476129616079),(125,2332704912893443053695722571644953),(129,576519579531337754),(131,34714700495733560056851220790488715966585833324578),(134,14942272563556993163270),(140,69521167655619618109808774),(141,12618117929805699014681),(142,827011653689239581708784320526),(144,38689795655747387625971726),(145,8707921675161204768911),(152,86321730297995),(157,12987084341975980834848),(158,80273610948643),(161,7584178268),(163,91819019944070),(164,94018043199622),(165,132506252378321),(166,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(173,194621209362531),(182,8855446057364291846193),(183,131955220815950),(184,15704907942),(185,8671005642625088069800),(187,8671010170966411698318),(190,8855491120852516995114),(191,8523413684433464967302),(192,8966171580347039801491),(193,1035927981128999046),(195,1085496718383653069),(196,8966158076695923056848),(197,9150292205975515480184),(199,128658498248873),(202,1058459725174497422),(205,10537255051),(209,1693419988130209882),(211,8412728729037709107342),(212,14757935755252007075892),(214,16174940316),(215,16175112400),(216,2031784),(217,128654538801323),(218,128654404575370),(220,1228827),(222,172630640795674),(224,15680218877804174196748),(230,127007553347719),(231,896375582583990803756034416682),(232,11745312913),(235,91282754871981364071415822),(236,128654605885582),(244,1013424276643127436),(247,4722884447410435317786),(255,11289920813158069854226),(256,594281042735794002525324640400),(257,12215279762),(258,203417369329699),(259,12765664862997775466522),(260,1053921484756230177),(262,1634850650502807566),(267,8855473062466562695215),(268,172635338792989),(269,3506304),(270,113256207982670),(271,103371643899028217363316815),(278,508965587066937361),(285,2031772),(295,13892722715),(296,17780452909914999316148471765338963974),(300,100949475365900790123339790),(301,72846193315469501341966475),(302,75264524660125465249964237),(304,14497276039),(306,544988887400505424),(308,1094498969097773234),(310,916148777938759212642010529842),(311,96217402032263),(314,1026944424595751069),(318,1121528814071767211),(319,70376865202264),(320,136905372786896),(323,126454307012635),(324,8486475169637500330190),(328,1058469621383405766),(331,11693295530347961756052641484796163098174281629702),(334,1932092074401251350),(336,4722848418613416288282),(341,11275575320),(342,72543851184601702682132624),(343,75264487721597473333616847),(344,113813212414094),(346,114363102445713),(347,13624287371),(349,1121529914053157079),(354,14430101639),(355,11745411217),(358,1504246261309063182),(359,1504246261309030414),(360,1504245711217672206),(361,8892357587952935305373),(362,75264524660127115457077455),(363,50032745463837),(364,9150679559528766914738),(371,136905372737650),(377,481935193209651229),(378,136905439715529),(381,13893157003),(382,70729872118832601561677962),(384,208915330392156),(390,1026944423991410833),(393,1117025764601888856),(397,594278926414552329083272953998),(404,16175046873),(405,73450914551752541345202310),(407,4722803380417313579025),(409,132506655137993),(415,26297162157928486757777430),(416,172630506618927),(418,1117010915222438008),(421,8117517738275576651916),(423,131952670908528),(426,15101239507),(428,226506979500124),(429,1121521666641600657),(430,1360145914492403726),(431,38690090808156166069608486),(432,123156577886304),(433,1540279456911474758),(434,1540279456911474710),(435,1540279456911376406),(436,1540278906820018198),(437,73450766959787203031105743),(439,1080949679992823835),(453,118207567044691),(454,7932780074412939157537),(457,1117025214511497389),(462,1121521666105204940),(465,11409866798),(466,8634085146072768577583),(467,9150593984530723069984),(470,53332488683552),(472,1558296054712647706),(473,1558296054712582170),(474,1558295504352788506),(483,9187564043226448232616),(484,10470146186),(485,8634004047191259602959),(488,1711434386572533789),(491,15034196169),(492,4722830383870988599310),(493,12987016787981636993041),(495,7785422939),(496,12322888959833724805134),(497,508960090381549647),(498,34760011924706101771681818),(499,16175046861),(500,1008923428546789520),(502,932341339932147846),(504,12987084341976316444752),(505,12987084341976316444704),(506,8855473096552094556231),(507,12987084341976047943712),(508,75264561580636860640370888),(516,194620672491619),(517,194621209395299),(518,16242262243),(520,15705358563),(521,16242229475),(524,29059080247),(525,299616854756740847033538379810),(526,203425893236837),(529,15906201768),(532,136904231329888),(533,1035945570160394329),(535,8633733831765856927850),(537,13208332681419566997542),(540,14429593735),(541,9187577558973267247304),(542,4169446096402129739802),(544,1026944424528289937),(545,576514084792041504),(551,1080992568462647392),(552,118209782194321),(553,12322906976431257542726),(557,1053959968669909081),(559,262473514573408822846990909467),(560,12618009843415447429145),(561,9187564042676491329638),(563,8892357587952331227305),(564,1080992019110232232),(565,9150670556728430788776),(566,9150666051479267508390),(568,9150666051479267909830),(569,1558298803491717149),(570,940939006663134092960362487834),(574,576519582752784426),(577,34760011924702801088978970),(579,1950115267191627798),(580,16242204843),(585,13355951674953587875887),(588,4243161012903638130710),(589,1026944424864284817),(593,131957301805228),(595,125355601141907),(597,1080977166776877137),(599,576522881690370096),(600,576524531696025650),(601,126455112769638),(607,846849518089030855946956030024),(608,544998782937784349),(609,111834788547995332696752144),(611,133605160050835),(613,13355951674954057736271),(614,14362460294),(615,127008962429102),(616,75264524637605818315497672),(617,13356465088610716835919),(618,517290349550164463064450039035319344791586),(622,1121523865665339548),(626,2744448),(628,10537320595),(629,74962256293718157952106630),(631,1693423836756484184),(632,1026916933583356043),(633,8486322008206566809616),(634,13873068562595370115126),(642,14429692051),(644,1753174),(647,109416642166234889975349290),(648,3539072),(654,508960090113040416),(655,14351864145614343323654),(656,8486497688185728516296),(657,14315123789751604543522),(658,14942159955973048975366),(659,15089733908562725388294),(660,13355929156955451023407),(661,34760011924705550874681366),(662,8855473083357954695207),(663,16107962497),(664,12322906976431257542670),(665,3547451),(666,1657386792460812368),(667,14499591230488700059682),(669,118207634554904),(672,927808049665204302),(673,3514649),(674,74962256293708266441162890),(676,3514653),(677,136905372803247),(678,70375925211162),(680,3187043),(681,3187015),(682,123708951314577),(683,11745312907),(684,594277717488728187212018090124),(685,3440768),(687,1630365194696343594),(688,3285347),(689,1585320401255989280),(691,75264524655623515695136942),(692,576511335945879578),(693,1121521666642116753),(694,4722830383871055749134),(695,14429569159),(696,9187564041576979865757),(698,3186995),(699,136904567431383),(700,132506654998697),(702,1026944424327389391),(705,3547447),(706,9187505493131482751133),(707,8590344218),(711,208914793455708),(712,80273610948709),(713,14942313105852063088706),(714,136347495702621),(715,1035908187906162790),(718,1080944184179867760),(720,8412728728488557338831),(721,8523368657784785199302),(723,4722830397065665044491),(724,3481935),(725,3514703),(726,8634112154473641828406),(728,702641815480746012),(729,1349348909589096857882681025443643410027397137),(730,1026944424058880157),(731,34760011924705549868023833),(732,3449175),(733,3514711),(734,2810159),(735,8264717858556579602482),(736,13892763793),(738,38689315873750690631573530),(739,3514715),(741,1116972981198831736),(743,8121114712),(744,3514721),(745,1053922586415644778),(746,12987016787981838319633),(747,53332421574688),(748,38689574294820702671994959),(751,3449191),(753,3416427),(754,3481963),(755,2089335797133173826439968242941962),(756,62129588273200),(758,70372435574806),(759,8486511180284925698087),(761,70376865300568),(762,3408000),(763,3473536),(764,8121114716),(765,3449203),(766,1035927981598785704),(767,12987016787981905428497),(768,113648177664763679797346358),(769,114860719424489438063583261),(771,576520132038836253),(772,114363102060679),(773,4722830402015615115286),(774,576514084523606048),(775,1396211548909133874),(776,576511335945814045),(777,14429839495),(778,172629432877085),(781,963870385950048399),(782,16107536513),(783,14429667463),(785,827014676003959742973000204302),(786,24181431311148993462222862),(788,995409877395447944),(789,62129588420650),(790,972895730972352647),(791,12618090910408166268950),(794,74962293200719307437867208),(799,4722803382066446860314),(810,80273610948632),(814,8590278682),(823,819750800968704143),(824,1008892084881154075),(828,70376462147610),(832,94569275555868),(838,1026942225639629000),(839,127006881923177),(841,819735405792378934),(843,927821796849270862),(844,66528037625944),(845,117659288272982),(846,106394622638968623977996320),(847,80273610948698),(849,1008886590141939808),(850,53332219789341),(851,72543149938068035941924952),(853,819708464468779062),(855,38689315873750690631467030),(857,16175079632),(859,75264561576121164908560528),(860,13651135613328006242359),(861,208922041385076),(864,544988887333396560),(865,108202661326189092844003375),(866,11409670190),(867,11544100888),(869,1116992769656299574),(870,819741454247182390),(871,12618090910408166268998),(872,1117010367546597430),(874,104580053358461655569883162),(877,136905372786861),(889,136905372737756),(896,911198831170329051800814698543),(906,886434589258986293865833160751),(907,11142315362309238030383),(908,9187491977385200500881),(909,1080977169931051089),(910,13892706350),(923,1085496167889502377),(950,136904499912876),(951,131952939434113),(953,125359158403281),(954,1053956125748215946),(955,8966090515553747280019),(956,133055336538247),(958,1117024664016519257),(961,1094503917638443206),(962,1053928081825964123),(964,1666398390298755122),(966,32342123342444149682331662),(967,616566683526024983688425119951),(970,3481959),(972,1121528814138876077),(974,74962256293719262832951494),(975,9187564043225576104141),(976,648571678628700176),(979,7600833269870132650055),(980,1080987070233444441),(981,1080987069696835665),(982,9187573055923462873261),(983,1657386792460615728),(984,1080949679992873053),(985,12322933991431280402446),(986,1040455773166624934),(987,1360145914559586318),(988,75263934260707022521090102),(990,208915330334773),(992,118211527385238),(993,12618009843414642122777),(994,136905372827879),(995,8523422700980246069390),(996,132506252411087),(997,13892968602),(998,13892968595),(999,132506252411081),(1000,990878239617548315),(1001,3449143),(1002,38689205305894383349137437),(1004,3416379),(1006,136350985945217),(1007,16175079631),(1008,1040449725382910154),(1009,106390195037559124419862560),(1013,3481903),(1014,1053900593430798365),(1015,16108069073),(1017,1121529363693281496),(1018,14020606488586513776718),(1019,69823804979453883109982342),(1021,11610996782),(1023,125356071026856),(1024,3547439),(1027,9150593984536427307062),(1028,2892119),(1029,3416445),(1030,13892821131),(1031,13892968618),(1032,14315123807345938333762),(1034,113811198787734),(1037,247725469846421526),(1038,4464639043075850993704),(1039,3416411),(1041,1053956125547159690),(1042,1896072624640409638),(1044,16644833409),(1045,16107184152),(1048,1035891143059628115),(1049,1089997560506671187),(1052,30225580708309479234822183),(1055,1396163716931960857),(1056,15033663581),(1058,129204361478283),(1060,16644489389),(1062,132506856030377),(1063,1035927975893524519),(1065,1666398390298755127),(1066,1855549574514278488),(1067,8671005660219488985293),(1068,1121528813669064924),(1070,1400645325454360590),(1073,132506856521900),(1074,3416435),(1081,1062978720112394410),(1085,13892763783),(1086,197366028484630),(1087,1695919),(1088,247607957162471252242194317318),(1091,1666395090623021111),(1094,11745468558),(1095,172631043530778),(1096,125355869692072),(1097,79171347521552),(1098,8523413693231168536710),(1100,1094503917638443174),(1101,132506722107501),(1102,170432020275238),(1104,1085491220020134095),(1105,819708462119526429),(1110,133055337078985),(1111,11745444009),(1114,12987016787981905813536),(1117,1121529364297220297),(1118,118207567044679),(1119,1040449725315760270),(1120,1085492869623152855),(1121,132506722099345),(1125,1026944424662982860),(1126,118207634554970),(1128,132506990682319),(1129,1121521666642092236),(1130,113813011087495),(1131,68916926151810173283926151),(1143,114358941221003),(1150,1085492869623087313),(1151,10335953035),(1154,15101264077),(1155,136354543091917),(1159,15101296841),(1160,121510397894802),(1162,113260167282715),(1164,128654404550762),(1166,123708816728209),(1168,129206509420683),(1169,963886330949066886),(1172,123709823754385),(1177,53332421525578),(1178,1116978476005138460),(1179,2028466290842674116885172300431366),(1181,1121520016703504534),(1182,1630365194696540234),(1184,1040449725517127830),(1185,1558298803491651610),(1186,114363102093451),(1187,262466865186225991416331452422),(1193,1026944424931295389),(1197,100067102228534),(1198,113813011087499),(1206,119311374639250),(1209,130307229155533),(1210,94569275457552),(1211,127008962691278),(1212,1040455772629491847),(1216,75264524660127665212891353),(1217,15101239504),(1218,12765628834750780792858),(1220,1040450275608510671),(1222,1228939),(1223,123709555384477),(1226,13355827335),(1228,123709823770769),(1229,9187573055923462799573),(1230,16617114724944771795730637837180223498),(1231,120956816359563),(1232,100066833702966),(1233,127006881423399),(1234,16617195862012035674647215093927985158),(1236,1117021362126258219),(1240,127005338452137),(1241,16617195862012337906097615151594356742),(1242,2028466291749552967052931537059858),(1244,117659959222411),(1247,170427993604111),(1248,66498447057536491931697290),(1249,1414189112973713437),(1250,221207),(1253,62871780391747587306209334),(1254,132506923630765),(1256,10470252679),(1258,127008760471591),(1259,12282208403),(1260,1121521666642018508),(1261,10066550799),(1263,14020102020550821240924),(1264,11745337483),(1265,222108463186019),(1267,1089989871509602502),(1269,1360145914559586331),(1270,170432020275222),(1271,103375480398456633684475911),(1273,16174940265),(1275,1085492869623152852),(1280,1121528813870399654),(1282,8560329705972183711912),(1284,172627016982570),(1285,8265109701964690702432),(1287,75264561580636860640370904),(1289,70730646769481062965952646),(1290,8412728729038245978269),(1292,1085495068847775956),(1295,126456052441258),(1297,282281160255261575416230772770),(1298,11208343687),(1304,968374534997622918),(1305,136904499888263),(1308,10469777501),(1311,1040450275608486038),(1312,123709555376284),(1314,8486321976872633163830),(1315,6715263390865646919705),(1316,2028466291749516073564784185065478),(1318,14832705692),(1319,15101141148),(1321,927837190817448070),(1322,1026944424327389329),(1323,11745288327),(1324,8264848490437457002592),(1326,15704907945),(1328,11745443855),(1329,8892357587952868196564),(1330,1117016417009008840),(1334,1630362445917470767),(1336,118761685573767),(1339,136354474958935),(1340,136905372811433),(1341,1080981022584717456),(1342,136354475982937),(1343,1053965472469172313),(1348,136904902541418),(1349,1026944424528707788),(1351,1974501),(1354,11745280145),(1356,9150639029324163661929),(1358,136350985945208),(1359,16309338339),(1364,13355924648408021327914),(1366,8412728729038313152669),(1367,136355684065397),(1369,15235121320),(1371,125355869667495),(1377,1917043),(1378,136904298914000),(1379,7651278872),(1380,113261241761870),(1381,8486430115490425069607),(1383,1008919573410086987),(1385,11744403495),(1386,1053942371987087403),(1387,123156846411872),(1388,85771571437601),(1389,1693419988130340967),(1390,70730646769481064107016359),(1391,74962256266689967145156752),(1393,126455381295206),(1394,9150620988537844391975),(1398,16711983320),(1399,8634112112688173015079),(1400,91282533493058971835424782),(1405,1914089222441812010),(1407,8523413693231168536719),(1408,10537279627),(1414,1026944424595398801),(1415,1396207703839662130),(1416,170435510648887),(1417,963870386218524806),(1421,1080992567254687822),(1425,1121528814205984849),(1427,170434436194342),(1429,1121521666642018461),(1432,13651108582384393183287),(1434,594245071879327059109264850984),(1435,16175153384),(1438,16644489372),(1439,11438341443027112116262),(1440,128649974784093),(1442,16175136941),(1443,11585672299650516713519),(1446,11544100954),(1448,125355601141899),(1456,79171347521569),(1459,1080949679992872993),(1464,132506856513705),(1467,8855139796093801996316),(1472,190771374735389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc078c5130cd9 0xf9c07b40778736 0x3dc023866881ef 0x232c32d857d00ee) (w 0x1a023c3950cc6 0x19b41be80778b9e 0x114a07bc4ff0736 0x1e742fb824b0b52)) (q (w 0x426252851905e2 0x1a0bcc6631181 0x5e41db81890bf2 0x19b41ca866311fa) (w 0x179426941798736 0x18c428985f70212 0x124430386530882 0xa5428981790cd2))) (q (q (w 0x19b41cc86630cbe 0x11c07b86670736 0x19941be80bc81ef 0x2f61cd866d01ee) (w 0x230203bc0770cd9 0x2f403b82c30016 0xdf41cd8663008e 0x185c35d83fe808f)) (q (w 0x19b42898047014e 0x298c198828880ef 0x18d205ec8a107fa 0xc0c25b897309fe) (w 0x136c00380bd0016 0x198c023866d00ee 0x1ddc12d865481ef 0xc0c31680f7047e)))) (q (q (q (w 0x136c00380bd0016 0x19b4023866300ee 0x2f602383fe80ef 0x2f4290800b1175) (w 0x9a203bc077008e 0x1f2403b40f7953e 0x98c2d14077808e 0x11c20141098606)) (q (w 0x626272845282f3 0x23040d5c3b70bf1 0x6ee00386630cda 0x6ec11eca0f07fd) (w 0x6ee02380770cc6 0x196c33381890cbd 0xdcc12584ff0a26 0x6ec4cd83310cda))) (q (q (w 0x4240bc82e311fa 0x1de023866300ee 0x11c084c00b07fd 0x8fe15c86b68377) (w 0x197c28a810b0cf1 0x2f411f84410ca6 0x196433181bb000e 0x100c03b86690036)) (q (w 0x14542c340bd808e 0x5e43c783fe8377 0x1dc0238663017a 0xbe41828200817b) (w 0x5e603b866305fe 0x80632984c10cbd 0x6c32c8047131e 0x111212bc0bd0cda))))) (q (q (q (q (w 0x9ec14287c1161e 0x96c482831884b7 0x14442c1825714aa 0x11c331800703f6) (w 0x196405e866d0a32 0x1dc33481790036 0x42602381790212 0x254c07b82190ca5)) (q (w 0x2c17f857d0cbe 0x198c288853307fe 0x2f43368519008e 0x3de03b86690212) (w 0x198c17f89530401 0x2f4336801b0cb2 0x11c1ff80f7000e 0xa2418e878882f3))) (q (q (w 0x156c2fd800703f6 0x146400d865901ee 0x19a408480bd0cda 0x100c0bc804700ee) (w 0xeac2584047808e 0x136c0fd85f90cf2 0x2274569822680ef 0x44c0888148817b)) (q (w 0xee41dd881081ef 0x2c0428286548213 0x26e409841798872 0xeec17283f08263) (w 0x16c2a686568403 0x13fc33382a10cb6 0x86433c80068433 0x4b4082801b0cb2)))) (q (q (q (w 0xefc28b865500fe 0x86621c86610cbe 0x184414a8679158d 0x196c085801b0cb2) (w 0x864076812f0112 0x198428b8653077e 0x145c33042198cbe 0x19a407286e884af)) (q (w 0x97e28d83f684b7 0x134440d80e5003d 0x15c43428a4f0216 0x199c3ac816710b2) (w 0x7ec206872f0ace 0x1b9c0e582e7097a 0x145c39e874b0036 0x144c4d4426b8ec2))) (q (q (w 0x68428a81cb04d6 0x26e4015809a84ef 0xa0e00d812b025a 0xa0c4e88b1314a5) (w 0x55c3ee428d8036 0x39443e86c2853f 0x2b8c363840702ce 0xfe2150c01b12b6)) (q (w 0xa8e57685210016 0x1ba215cc5150c99 0x2b5a165c01b0a2a 0x14543a642dd8a2e) (w 0xbae28b873a85cb 0xbe600d85170dbd 0x7a2190c5130dd9 0x6c062432d94aa)))))) (q (q (q (q (q (w 0xc8600d8320818b 0x20a45b886db05b9 0x16243e9889c8663 0xd0e0b381fb044e) (w 0x16243f587d3167d 0x217410943578b16 0x4ac09680db00e2 0x59c1ab822b020a)) (q (w 0xbaa1d7c27705f2 0x19f2198c3af0662 0x212442643af8a2e 0x1b621dcc01b0446) (w 0x19cc36e82f311a2 0xd0c4ad89a10392 0xee4173822104d6 0xcc425282770036))) (q (q (w 0x2a3c19488588393 0xca6289875e84d7 0x2b8a135c26b0f91 0xb8c11784bb08ca) (w 0x14a42988683091e 0x9ac385807905e6 0x89c2c585a90bca 0x1b943ac81fb0e5a)) (q (w 0x12f420685670c92 0x72413b801b05ce 0x1f721a1c1cb0662 0xca45b8823b045e) (w 0x7a1a1c1c90686 0xa0456482a1158a 0x1f7448c82e704d6 0x2bc19883150036)))) (q (q (q (w 0x9ae1988343062a 0x144c11081c90ebd 0x11ea0e4c26b16e2 0x14543b0420d841a) (w 0x17e281805e84d7 0xa54150c5150e61 0x145412d433184d6 0x8bc30e43438036)) (q (w 0x30414643b98392 0x72c1ff84010736 0x33c1dc809d0a5e 0xeee0e4861d02b2) (w 0x15240b2805f08f1 0x16341ab84050bca 0x270c08582690b16 0x9dc28087311482))) (q (q (w 0x9ac17282cb018a 0x1bec35880610a5e 0x1524000405f8392 0xb5c2c6829b0a86) (w 0x234c15487311386 0x19a4099805f06fa 0x79c0f586b10df6 0x14bc17282cb04ee)) (q (w 0x33c1dc806104d6 0x72430e81b702b2 0x74a000c3bb076e 0x92c03883670b7a) (w 0xd0c14682db034e 0xe841fd868d003e 0x72c00d837d0736 0x72429780cf04ee))))) (q (q (q (q (w 0x17c0af8356818b 0x9dc28a87311386 0x20ac030826b0596 0x5641dd8001018a) (w 0x72404e83b90c3a 0x55c0ac876e8003 0x3160e4861c80bf 0x83425482d70e61)) (q (w 0xcc41e480710c4a 0x7a4171830502de 0x9dc06281c700ce 0x17c1ad806104d6) (w 0x14bc06780010572 0x72406782210392 0x94c191833e8003 0xdf426e40c581ca))) (q (q (w 0x15c438a83670892 0x160442c87950b76 0x31410a872b0afe 0x13fc003816704a6) (w 0x6c00f80e50002 0xa1c5c083b0818b 0x21644a983b70d06 0x1d1c396883308c6)) (q (w 0x15c4066867682df 0xc8c42c85c7076e 0x85438187090b02 0x7ec0b78167018a) (w 0x427f800701ca 0x3ea062c01b003e 0x42c29583e501fa 0x94c1db85710ce6)))) (q (q (q (w 0x1b6436e86e510b2 0x13fc00380c50dc6 0x31600d801f0002 0x116426789810479) (w 0x427f81cb0036 0x215c0d788d281f7 0x406283030f92 0x14841ff40c581f6)) (q (w 0x3141cd87c90f9e 0x2dc01f40c581f6 0xdcc0e181c7086a 0x8fc12488d70692) (w 0x1e3c17a861d08d2 0x100c11087f30fde 0x17c1cd83ff120a 0x8a408582a0816f))) (q (q (w 0x844030857b0fb2 0xffc20182f512a6 0x1c16581fb00be 0xdf424c82ca81f7) (w 0x7c1a182a101f6 0x13fc00380c5016e 0x120a05bc0010036 0xedc2b886530216)) (q (w 0x197c191865910b2 0x6c023801f0cc6 0x2dc41580b705ce 0x1a062c1b1016f) (w 0x1f6419084ff111e 0x39408282130af6 0x72c00d801f0506 0x1acc18180f10642))))))) (q (q (q (q (q (q (w 0x2dc00080cf0072 0x2304040823081e3 0x33c0ab815501e2 0x10fa078c0c5016e) (w 0x3c40b3832908fe 0xc840c68193096a 0x31405b80cf0002 0x3160ac829e816f)) (q (w 0xb72078c5170e4d 0xeba07dc0b70442 0xc8c23084290c2a 0x16042dd81fb01e2) (w 0x1c44e857b0fb2 0xbac0b3825709fe 0x417c849f0f8a 0x54a078c0b701f6))) (q (q (w 0xdcc06382c51242 0x54a0b7c00106f2 0xfa406380f300ce 0x2dc4f383790512) (w 0x92c078801f02de 0x22742bf87950862 0x59c27d84ff000e 0x1f1425b844905d6)) (q (w 0xbe407d849f139a 0x14bc05b80010036 0x605b8829016e 0x3dc04080d70249) (w 0x6c0498b3d0292 0x77c0628a19115e 0x55459b818700da 0x12e418a818d00aa)))) (q (q (q (w 0x33c00080190326 0x1b1202ac1b11052 0x145459a40818002 0xec01e80d101a6) (w 0x234c08080ff0552 0x17c297805506fa 0xf7201dc5430266 0x241420183ff14f6)) (q (w 0x57410985810076 0xae4030852f0596 0x76c0008019010e 0x6dc40780db0077) (w 0x6430e8081045e 0x39401d403d8002 0x4ac065893b003e 0x24c0468153007a))) (q (q (w 0x18740db822f0102 0x14bc41582cb101e 0x15400080190036 0x1db436d85fc8077) (w 0x2a3c02a801b0442 0xee00080190076 0xf60b1816b1101 0xec02a81c30ed9)) (q (w 0x60008019151e 0xec00081c30c39 0x91412383dc8003 0x144201dc30d1332) (w 0x8542c180558002 0x18609c865480bf 0x86a040c37d06c9 0x425740b78002))))) (q (q (q (q (w 0x33e54c8760818b 0x1a068c9b50599 0x12f420640d389ae 0x3c625e833881af) (w 0xfca07dc00107ed 0x427b41498002 0x61e25e833a82df 0x14320d7c335000d)) (q (w 0x425641b18002 0x79e00083f08393 0x104a0f4c0010a15 0x42f6420d897a) (w 0x8f63c180068437 0x17ca053c001014d 0x42ad42578002 0x9ae00085f484d3))) (q (q (w 0x180a13bc0010bed 0x430342898002 0xa7e25e82f4851b 0x2d2150c4bd1159) (w 0x430640b58002 0xb2e00084428573 0x122216bc4bd155d 0x42c342dd897a)) (q (w 0xb9e000847485cb 0x15b2175c00109dd 0x431f42f58002 0xc36000865c85f3) (w 0xa190c0010cf1 0x12f41894003897a 0x41e00081068627 0x1a72194c0010fa9)))) (q (q (q (w 0x413f43318002 0xcd600086a684ff 0x1de216cc2d9000d 0x2c0034339897a) (w 0xcee00083d88017 0x1a19fc0010ad1 0x40f74343898e 0xd2644c800683df)) (q (w 0x11f21abc0010c15 0x42ec43798002 0xebe00087e28743 0x1a09dc0010275) (w 0x1bc00343b18f5a 0x486000812080df 0x40a136c4bd04d9 0x44ef41038002))) (q (q (w 0x6060c080068773 0x1aba1ddc0010b4d 0x42a643cd8002 0xf9600085c487b3) (w 0x10721b5c36b000d 0x403d43f1897a 0xa5e000829680f7 0xcba15dc2bb000d)) (q (w 0x41af432f8002 0x1e195800686bf 0x8fa0c4c0010311 0x403b423f897a) (w 0x806000820080ef 0x1f1a000c0010b7d 0xa24037432b8132 0x202c40f87d9022e)))))) (q (q (q (q (q (w 0x2132037c72704d6 0x28c434943f382aa 0xf14173822a87ef 0x23442242e78216) (w 0xfb402e880e87f3 0x17a02ec099117e 0x86a02fc0db03f6 0x101c57d43fb83f6)) (q (w 0xe0c39a440d84ee 0x155c0d9440f8e4e 0x16602c8485038a 0x6d20d9c80100a9) (w 0x16624281c500b2 0xd020e2c5e504ed 0x7de02a853303ee 0x2962209c5bb016d))) (q (q (w 0x42c0f744158872 0x10c609a86a4883b 0xe6c376837d0b9d 0x1b7c1be8430886b) (w 0x10d632c8673086a 0x1b7221bca470cb1 0xdf405b85bb0c5e 0x62221c435003e)) (q (w 0x6e40f744458126 0x110c06d86dd078a 0x6e621a801f0ce6 0x92612482bd01b1) (w 0x71c02780a900d9 0x1b62054c1250252 0x1b3410389b310f6 0x36c06f80a9020a)))) (q (q (q (w 0x171c1b183650042 0x7c05b83230b76 0x90c19e839506a2 0x19641be86910dc2) (w 0x860dc84010dba 0x7c054c4130c5d 0x1b92094c0db01e6 0x7c05a80c50d1e)) (q (w 0xbc00c81eb0672 0xb8c0978093005a 0x27dc374849b0c72 0x1004010857d0db2) (w 0x1b8c36e86cd0252 0x84124837d0372 0x6e4371890f0802 0x2cac2e786ec8043))) (q (q (w 0xdf437180210ee6 0x8844d040218372 0xbe0ba82c6805b 0x10e42828b010d25) (w 0x31645186de816b 0x1b7c371856b1679 0x10dc3398659026a 0x31433941298ce6)) (q (w 0x241c110832c818b 0x241401d80210016 0x4a437182430582 0x1c21d4207818a) (w 0x1c62003c01f083a 0x1b9c349800701da 0x10f404380830cde 0x19c36e810b0792))))) (q (q (q (q (w 0x256c1a986d90dd2 0xc4452a8305062a 0x1b8c4ec88d30442 0x81c0628129076e) (w 0x106c0d840078ce6 0x215412b861708aa 0x17e400586d1014e 0xf744c183150dd2)) (q (w 0x4a41db86d70d22 0x6143768207018a 0x31401d80070446 0x1af2003c673086e) (w 0x19401786e70926 0x844d086dd09ea 0xc5437483050db2 0x9dc2f280a70c0a))) (q (q (w 0x1b8c062c44106b6 0x18a2094c401000e 0x4a44a987730516 0x6c2094c0070dc6) (w 0x29c12b841b0c2e 0xd3413884670dd2 0x1a441db895307aa 0xdf400386e30dae)) (q (w 0x1b9a103c6ed030a 0x18142c786010692 0x12d4374428b8c2e 0xdf40d8848f0516) (w 0x2b52160c6170042 0x65c0ed86bd00ca 0x14cc4e081050456 0x27dc1a88055133e)))) (q (q (q (w 0x10040c680210612 0x1c4d08221040e 0x1ef42d941db8dc6 0x1b9c24885350f5e) (w 0xf0c1e086010692 0x17ac30286170582 0xdf436b86910dc2 0x1bb40c286dd0042)) (q (w 0x1ba4053840105c6 0x64c110820703b6 0x1c31c89a1031a 0xa7c13a41298252) (w 0x1b44053828a83b7 0x26842fc818d0016 0xedc4a9828505fe 0x1c37183ff0806))) (q (q (w 0xffa103c1290dda 0x8ae00386e305a6 0x1ba4103802d000d 0x1eba094c1290456) (w 0x6c426a83ef03ca 0xd2422a841b0dce 0x95c2f586170bca 0x29c13b85cf04fe)) (q (w 0x1a64372802f0d7a 0x2d453e86d70d22 0x6140c9818d0dda 0x4e431c802d1342) (w 0x1c32c81290dbe 0xb8c3608048840f 0xfcc1a484b90dca 0x95c2d585bb09c2)))))))) (q (q (q (q (q (q (q (w 0x7c36b8691016e 0x63437680b514fa 0x81c37488c30db2 0x18e401689a10326) (w 0x4a436f80070272 0x29f437685cf0cb2 0x4e431c80b5005a 0x196400381290dbe)) (q (w 0x1b942258854800f 0x2c32024c0a70dda 0xeca05ac6e3018a 0x38c49b82d113b6) (w 0xd5c18f832501b6 0x1a44370821f04a6 0x171c2dd85ab0cb2 0x1ba2062c6e5016e))) (q (q (w 0x1b6406281430096 0x1b4409882a70aaa 0x1b7403286e7003e 0x10041db8a6504e2) (w 0x24745868021016a 0x12e371844106b6 0x147c0ff810f05c9 0xdc06a853d0aea)) (q (w 0x95c08080ff09c6 0x14fc00386d70d22 0xc7c1928117014e 0x2dc2dd80a906ca) (w 0x4ac43d86cc806f 0x1964376803701b6 0x12c31c86d1003e 0x16841ff40a98dba)))) (q (q (q (w 0xf5417f8a8a816b 0x2a405ac0b512a6 0x8403240a98dc6 0xccc522801e818b) (w 0x10042da86e9155a 0x188c16882e305e2 0x1b9c14a80b70b56 0x18e437186dd018a)) (q (w 0x31605486d90096 0x4bc096826f0d99 0x31403880790d7a 0x2a436c804b0c72) (w 0x7c36880368153 0x4b406d86cd01e6 0x12c31c8071025e 0xde32c86dd0dda))) (q (q (w 0x8f41b280df052d 0x95409080491492 0x1a44370801f0da2 0xb342dd86590dae) (w 0x12605b85ab059e 0x188c02482a10015 0x12c31c80b70b56 0xa14138827b05c6)) (q (w 0xf4c47e86e90dba 0xffc4a982ff0db2 0xde01b84030dc6 0xda024c0650c45) (w 0x26941b340378152 0x1cc09780db06ca 0x16ac2dd804900e2 0x5c34886e1016e))))) (q (q (q (q (w 0x1ee406c801f0d9a 0x1dcc06082a9057a 0xdf41cd88d3073e 0x2cac171804b0c72) (w 0x12637186dd006e 0x1b9c1dc80410c2d 0x1b741db82e300ca 0x15c437483d30f72)) (q (w 0x254c14284fd09b2 0x1243718b2b07fe 0x840ed4041806e 0x1b8c01b8b2b0082) (w 0x10650a83fe806f 0x79a024c5851655 0x414190404b85c6 0x306224827e8153))) (q (q (w 0xde2062c07105e9 0x1c5c39d40d582b6 0x38e338872681bf 0x251a07fc2e30595) (w 0xe34351407580ea 0x191a080c56f025e 0x4a639c86630272 0x7ba098c0ed1415)) (q (w 0x4cc32f41db820a 0x2aa0f7c6410cf6 0xc8c25f40ab8322 0x842eb86de8323) (w 0x86003837d0dba 0x27b2037c06f0cf9 0x17ec13441ff81ca 0x2f60fd80bc840f)))) (q (q (q (w 0x97a115c3290d0d 0x5ec0f0423d9012 0x1e84321417b8126 0x9be2ca874284bf) (w 0x34a138c29d016d 0x9d6212841f0406 0x50a142c3bd0e55 0x1943a5872b077a)) (q (w 0xa5e547874e8517 0x1704384428b8516 0xdf42eb83e30252 0x1cac06d83eb15da) (w 0x160c37189ed050a 0x4a600d828b00aa 0x4a43ab82d715b5 0x22740ae843f15c6))) (q (q (w 0x18143718421083e 0x1542c1828b014e 0xa5c0ab801b02b2 0xa1600d84ce8253) (w 0x59c02a85831139 0x72c1428ae30517 0x6c371815702b2 0xa7641f8662852f)) (q (w 0x1f2c08283210dc5 0xa5e00d82970032 0xdc4154c2fb1045 0x1f340978275066e) (w 0x19400d82470132 0x15dc1114247852e 0x55c00d81290e72 0x9d414e869a84eb)))))) (q (q (q (q (q (w 0x641428ae302ce 0x55c02a8583048e 0x91e00d86e302b2 0x84c2bb80e50d35) (w 0x1b8c0ac81570446 0x198c00d81290e72 0x1b8c0b380550b06 0x1d1a142c01b0032)) (q (w 0x107c2108285140a 0x25da142c1570036 0x2a5214bc275048e 0x100c1be836701b6) (w 0x2a3c3a7825912ea 0x94c13485b9050a 0xa5c57183e105c6 0x1c240ab81590d36))) (q (q (w 0x4a439c82770b52 0x77a14ec24704ea 0xa1400d806515ba 0x1c414b815702b2) (w 0xdf41ab42c1853a 0xc64097840301b6 0x4a439c82450482 0x9d434d82470e12)) (q (w 0x55c0ac829715c6 0x4a614e8071151e 0x6c37180a903a1 0x4a614281290582) (w 0x4a40abc3550af9 0x248c1b6840282b3 0xff20acc1590c12 0x56407a80c71222)))) (q (q (q (w 0x56407a80c712da 0x9c207ac12902ae 0x61c03241578496 0x23320c3c0c702b3) (w 0x90c19b42419266 0x90c0c382a68487 0x61e00d80c71372 0xdc407a82fb0261)) (q (w 0xbec18e82408487 0x61c1b8828f0486 0xdc41b4801e830f 0x90618e80db0496) (w 0x6c01983711245 0xb6c17180a28487 0x31c07a86a30d3e 0x257207ac1870486))) (q (q (w 0x3d2122c1870486 0x90c0c3824511aa 0x1c0b3805e81eb 0xfb400c801b01ea) (w 0xed434f405f818e 0x41409382e1051e 0x174a0c3c0c7063a 0x1c41ae824380ca)) (q (w 0x20041208187025a 0x2dc02a85bb0b8e 0x6c07a800702ce 0x17c06383ed0032) (w 0x36c0ab817e80bf 0x165c3fb801f063a 0x31c0a683ed00be 0x3cc0ac405f8036))))) (q (q (q (q (w 0xb8415882a7018e 0x91402f80950066 0x19420880d280bf 0x34e0948b50818f) (w 0x1102078c0f10015 0x127425a40f58252 0x15f20abc19307e6 0x4a446541598252)) (q (w 0x4e094801282ff 0xe72006c1290019 0x4a446041878252 0x9160948a328483) (w 0x2caa123c1290ffd 0x4a444842758252 0xa3e09484f0850b 0x254a14bc1291559))) (q (q (w 0x4a4008429d8252 0xac6094876c8023 0x2a2a160c1291619 0x4a455b42d38252) (w 0x16094800485af 0xd6a16ac12905a9 0x4a412e42e18252 0x69e09481a684bb)) (q (w 0x129a172c129078d 0x4a42da42f58252 0xc26094856a85ff 0x15c2188c12913b1) (w 0x4a419543198252 0x9260948248864b 0x10205ac1290169 0x4a402440418252)))) (q (q (q (w 0x4a617387268093 0x1cf2194c10507b1 0x185c05b85c70252 0x4a602a8533014e) (w 0x19f411783f315ad 0x297412341298252 0x60a196c22f0657 0x9f600d8a7904fa)) (q (w 0x1c40438acf0239 0x1c1439e80b70b56 0x77444681b4823b 0x1f4c58881de83bb) (w 0xcce00d86df04d2 0xccc39f80990239 0xfcc235411d8252 0x34606882ce8667))) (q (q (w 0xde20e2c1c51279 0x8e411a80190342 0xe0c11e8362866f 0x1bfc31d86f5026e) (w 0x9f417183070606 0x203c33a81df006a 0x8dc119832d0132 0x17c51f40358416)) (q (w 0x3b402e423d9312 0x25c01a86f1064a 0x65c53082d0806b 0x1bbc05b83790b56) (w 0x8d41198337006a 0x8f201ac46f0472 0xac202ec79f030e 0x8e444340978f32))))))) (q (q (q (q (q (q (w 0x19437c4187846e 0x81c0c34035806a 0x19201ac035030f 0x123c25a4187830e) (w 0x179421684770892 0x8cc13482770bbe 0x61c37c8239046a 0x8f201ac0350dee)) (q (w 0xa440bf42078736 0x61c0e286f88467 0xd437d8239046a 0x6060328180806b) (w 0xd601a801b0dad 0x62a0bac17503bd 0xa120c3c5050872 0x5540b9418b8386))) (q (q (w 0x1ea417b825e82e7 0x29c2e685d70276 0x716494817e8387 0xeb415c83bf0955) (w 0x8de225816e846b 0x4fc0a284330d51 0x97e01a899c8473 0x1eda13ec26308e1)) (q (w 0x1ea419741b38366 0x4b2142c6690e7e 0x16ac06842918136 0x2d9c0a442d1816e) (w 0x1ea411541498f62 0x1cc439083230e7e 0x1a1c334864d0266 0x16ec04083fe8457)))) (q (q (q (w 0x27b42db8581076e 0x206374810b0646 0x7ec28286150d0d 0x1cc437480550a66) (w 0x205430743258036 0x1ba43ad81f30192 0x25040c080550b06 0x522064c325035e)) (q (w 0x1da449d873f0a0a 0x32406384d904ae 0x29c2e6834306fa 0x32619281af1282) (w 0x60603282e70ec1 0x17040c080810455 0x154299861704b6 0x29c34380b70b8e))) (q (q (w 0x6c39880c90e42 0x352040c4e90cd2 0x148c440829b0aa2 0x74c03281e30ec2) (w 0x20e40b3816502be 0x27b4108821303ea 0x2004374874d0d62 0x1c401a80550b06)) (q (w 0x19343e6812d0032 0x30c0758731008a 0x522040c08101b6 0x250a064c73f0f52) (w 0x95412f8937021e 0x1f0c100831f049a 0x1ac439f87a908c2 0x173438786690e9a))))) (q (q (q (q (w 0x2dc2e385bb014e 0x268c1fa40d58e42 0x46c0b7883f0496 0x3541708769070e) (w 0x181404086690166 0x16ec02a8583014e 0x14143908731016e 0x6942a881ce81ab)) (q (w 0x1d84174825f1022 0x93418f806505a2 0x18bc1b3836506ae 0x16ec387874d0d62) (w 0x1cc413b85e5016e 0xb8c13a40eb806a 0xe1c1c0876905a2 0xa14096807101d6))) (q (q (w 0x1c8412d80d50c9a 0x1d3435880b30a0a 0x20438787310cd2 0x1ba206ac20b0222) (w 0x11ca06ac0d513ae 0x1cfc06481490716 0x2a0a4c6870e62 0xb3c17184010626)) (q (w 0xdec49d837d0496 0x32c038870f06ee 0x2dc2d5812b0792 0x354040800f01da) (w 0x100c17182d082df 0x1934075837d0702 0x1c41e68019010e 0x5bc390825b0792)))) (q (q (q (w 0x1d3435880b3001e 0x42c040870f0cd2 0x1ba439880d50d0e 0x8d2007c0350036) (w 0x522075c73f0f52 0x29c05b85cd0b8e 0x1cfc5b380eb01da 0x20406a8687001e)) (q (w 0x2060b3883e801f 0x149a06ac0350a49 0xd42c940eb806a 0x5be01a851e8293) (w 0x179a0c0c0350835 0xd444041af806a 0x43601a810c839f 0xf32083c035020d))) (q (q (w 0xd41f241e3806a 0x1ee01a807a8403 0xf2084c0350211 0x6c1014035806a) (w 0x3c60788910807b 0x1bca101c01b1341 0x18244e5420b8632 0x7f60fe81028423)) (q (w 0x1ba436f85ff0c71 0x8d622781b08457 0x6c212ac8bd059d 0x18400a425b837a) (w 0x12e40c9822280c3 0x6c40c9889a850b 0x5bc29142d18446 0x79c17182d082df)))))) (q (q (q (q (q (w 0x2dc05385d10c2e 0x197c1de83e30cd2 0xba651283ec85a3 0x89e0cb81fb044d) (w 0x1ba2060c0c1087d 0x574107431383f6 0x1941178862841f 0xc961c8827e8633)) (q (w 0xc940c343378ca2 0x8ec18c8449066e 0x210419a43198272 0x1672192c3eb126a) (w 0x2c0421c869707c6 0xcd628281e70e36 0x2c0421c83bd0d3d 0x194219bc5051126))) (q (q (w 0xcdc19a8391030e 0x4d409c8319064a 0x15218cc0a70b9a 0x1c18c83258832) (w 0x121c34143198036 0xadc00c88bf00aa 0x36c07685b100b6 0x2b6404484390b82)) (q (w 0xc6400d8007026a 0x13640f980c680b7 0xfec12b821b0fee 0x53406d805f0722) (w 0x10e42e0818707da 0x17e40685050036 0x5600a838d10f5 0x4e4282880d00be)))) (q (q (q (w 0xc6402d801b000e 0x71c08f823080b7 0x10e40968221007e 0x203400a40c78112) (w 0x4e40638ad90a0a 0x6fc0e7401580b6 0x84c0e9816502be 0x160c08782250362)) (q (w 0x86c0f186171002 0xcdc087c0a700aa 0x36c03880190d3e 0x1644095812d03a2) (w 0x61e21c85051602 0x174c0e9c32100c9 0x10e400d8007130a 0x2dc2e38b010a0a))) (q (q (w 0x61c082869f066e 0x14141178b011592 0x5409c801b000e 0x5602d82210872) (w 0xa407e804b0161 0x16c400c80ed021e 0x19c4208071010e 0x173434081c7007e)) (q (w 0xfac00d8007014e 0x19fc02d82210872 0x5600a81350cf6 0xa6097819b0719) (w 0x2b64117822112e9 0x5609c805b002a 0x12e1f5821915b1 0x16e3368b610bf1))))) (q (q (q (q (w 0xce4030822101a5 0x5e4014850500b6 0xaaa02dc0150096 0x2c600a804b0442) (w 0x3f6406809500c1 0x14c4cf834b06e5 0xb3c030824b009e 0x2dc1be85ab0172)) (q (w 0x2c17780b105a2 0x1c402d80fd0cb6 0x14140bc86310052 0x5600d80150096) (w 0x1052014c0470cc1 0x21ec35140478a0a 0x12e282880d0262 0x1cf4094822d0e7d))) (q (q (w 0x2c619c806480b7 0x16a05cc89d00c9 0x40404980190162 0x190c28281130d46) (w 0x540258705008e 0x16c1fd80648163 0x11c321801b000e 0x4c44f0801901b6)) (q (w 0x12c38280b10256 0x2ac01f405b802a 0x10e403f812d00a2 0x16c33e81330c86) (w 0xe9201fc0150052 0x21c00c832100ca 0xfc098812f0b82 0x19f4099864301c6)))) (q (q (q (w 0xa400d800700b6 0x24ec11d403f802a 0xf2408a81270196 0xb6202dc03f01ea) (w 0x2c1ff836d0736 0x3d42d840ab8112 0x233405583210216 0x3b401e8439029a)) (q (w 0x1c02d812b025a 0x2a01ec03f0036 0xc2c0bf83ff0642 0x1554082805111de) (w 0x1c01e82b711fe 0x78a01ec03f0036 0x14609780db0cfe 0x16e32280db03c5))) (q (q (w 0x14c09780510266 0x6c00381050226 0x14601e80150052 0x1c0f7810b00b5) (w 0x4cc028812b0036 0x54014803d022e 0xffc1ca80d880a7 0x36c31983fb0016)) (q (w 0x194342405b8256 0x19dc34381eb0f1a 0xe5417182490cf6 0xffc48784010482) (w 0x14c02d80710016 0x144096808f009e 0x6c003803f007a 0x6c1fd8006809f))))))))) (q (q (q (q (q (q (q (q (w 0xe5414b80d880a7 0x2ae150829c80b7 0x4ac06d8053009d 0x4cc343404f80a2) (w 0x1a6432440518c9a 0xdf41cd87e10ca2 0xb4c20084030566 0xffc157823a80a7)) (q (w 0x1f7c0298159072a 0xf24062868280a7 0x2c60ac8395047a 0x1f8434586990d05) (w 0x100c159837d0736 0x7ac05882d30802 0x1f7c02880530266 0x54014801b000e))) (q (q (w 0x56027803d007e 0xf2404d89d10c3d 0x13c01e81cb002a 0x6640cf81ce802b) (w 0x1542998229061a 0x6140a880170053 0x181400d82eb0446 0x6140144053814e)) (q (w 0x172c3aa8a9d002e 0x924082822f00a6 0xe641cd829705fe 0x5e282837d072a) (w 0x8fc1ba85f90689 0x2c0a580f104f6 0x100c1db83d3053a 0x141405a801707fe)))) (q (q (q (w 0x6c003804f002a 0xa4200ac03d007e 0x54411140178c3e 0x141400d839b0c26) (w 0x2ac005402993c2 0xa41ff8403007b 0xa8c11f4029816a 0xa4005823b053e)) (q (w 0xffc20180150032 0x2441f6404f807e 0x2643e58a1300a7 0x13c11e82c50f9a) (w 0x13e00a80190036 0x24632581330d09 0xa4027839b0475 0x13e00a8019007e))) (q (q (w 0x21c07a888d0461 0x5400c804f0137 0x7141ff4015807e 0x8e0118686807f) (w 0x90a027c1b30e79 0x2ae05b85c7130a 0x2c60798339025d 0xffa062c37d0479)) (q (w 0xf60bf8041007a 0x16e089806900b5 0x1672034c2410ab1 0xf416940cb801e) (w 0x1a4c04e8186807b 0x2c0421c850508a2 0x1a7c08280aa81c7 0x2ae21c8b010a0a))))) (q (q (q (q (w 0x2ac34b80c700bd 0x1a4c04e8321066e 0x14ec21c850508a2 0x17e07181051602) (w 0x374075819f0619 0x78c0bc807b01c2 0x16442288693002a 0x10e42828b01027a)) (q (w 0x21c34b869f0032 0x4ac09785c1020a 0x10e42828b0100be 0x9a2023c04700bf) (w 0x9fa03dc35f104a 0x1fb434240ab8706 0x21413382fc818f 0xac21740098012))) (q (q (w 0x2dc41f187608057 0x2fc09282f5076e 0x1c341ab87590256 0xfac53f8111008a) (w 0x1b9c00a850901ca 0x4b2042c6670036 0x79a015c12b0056 0x2b605682e31682)) (q (w 0x20c0568027025d 0x174401581130ba6 0x5453f8085016e 0x47c015402787d6) (w 0x1a3c13f402b804e 0x84c3b2808582ba 0x160c37380e51512 0xd5c3ac801b00aa)))) (q (q (q (w 0xac08880450e1a 0x1f0c125802700d6 0x29fc07280b70b76 0x1b9c28483eb0cce) (w 0x31c10480150036 0x1cbc1df82cb004f 0x1ae01385d68057 0x108c2fe40ad8e5e)) (q (w 0x2b0c2a582bb096a 0x2fe3b2801b14f2 0x9c38682ed0145 0xe4405f87610e5e) (w 0xfac0568a7f0cce 0x29c41108182817f 0x8f404c81df0036 0x29fc1c88765017e))) (q (q (w 0x199c1f580ad06fa 0x1406b836a815b 0x2b400d823d072e 0xcfc22f8932800b) (w 0xe3c5938377063a 0x175c051837d0712 0x1cbc02a85831682 0xb0c33380270e92)) (q (w 0x64002875902ce 0x1600d86e7015a 0x10c423282f50d09 0x174c17b87610972) (w 0xad402b80950c96 0x1f0c12582db05be 0x2dc15c85bb05c6 0x1c7c33386e7004e)))))) (q (q (q (q (q (w 0xfac0028a7f0036 0x15e1718280800b 0x147415c87590ec2 0x1c7c53f80e506ae) (w 0x6c373802707d6 0x2fe002870d0cce 0xac17780670c95 0x1c340aa80d30d0a)) (q (w 0x192a033ca89000a 0xbbc3b08919015e 0xac45a822105c6 0x1cbc05385cd077e) (w 0xae01380050e1a 0xbbc19780f304a9 0x141432585d300f2 0x19c0158685008e))) (q (q (w 0x1c3405f80b70b56 0x6433383eb000a 0xe440354005815a 0x1cbc33380050eca) (w 0xae1c286c6800b 0x9cc0c885530211 0xeb415c85bb0d9e 0x6c0b94067816e)) (q (w 0x52408682f880d7 0x219459884090bb6 0xb5c57f407984d6 0xc4c13640ad9566) (w 0x2252057c26b10ca 0xf6c32040bf801a 0x2aa063c731081e 0xbb41d040ab8896)))) (q (q (q (w 0x1cd43b4875f0eca 0xebc38940dd8e26 0x3ac2ee40e1916a 0xbac3aa40e38816) (w 0x316062850881d7 0x8ca078c1470f69 0x8f2079c23d04c6 0x3843b4410184fa)) (q (w 0x89410a40e1875e 0x67424a84788213 0x6740df8478821f 0x45e0f080188227) (w 0x24645a681891591 0x51431586ac823f 0xb9c33b41258282 0x158c25541278e1a))) (q (q (w 0x47400c40fb81f6 0x4ce2278a6c8263 0x1c4a078c14d01e1 0x136c39a41358a82) (w 0x1f64093413d898a 0x13a093c80b103e 0x1cf2013c7b7004e 0x5140714005800a)) (q (w 0x59c084833a809f 0x54055850881c7 0x1c4c09a82368157 0x1c0a084c70f0e16) (w 0x1cdc1114127824e 0x82c00d83150176 0x4d604581dc8177 0x3540f8804d0abd))))) (q (q (q (q (w 0x282429b814f0ae6 0x50612781d2809b 0x22c09a8a5d051d 0x1412783d90032) (w 0xebc062408b8282 0x4d605b85d1075a 0x2643e682e903bd 0x4a40b680de8283)) (q (w 0x5160fd834081bf 0x1f2a0a3c0550a66 0x136c1ef41498152 0x1cd426d81a28297) (w 0x13cc2ea852c82a3 0x5440a58ae482ab 0x227405386050036 0x1a0a0b9c0550b06))) (q (q (w 0xa240bcc2210966 0x22740b38173109e 0x160c05b85c70036 0x29c30b80550a66) (w 0x18140a841838032 0xdfc03c4151814e 0x9e43aa823d0a12 0xeb4165813506fa)) (q (w 0x1e62138151077a 0xbdc1ed813b0189 0x4ea062c6410e62 0x2804284847f1646) (w 0x70c284405d80ba 0x3142eb837d047a 0x4fc0b2807900ba 0x17440c1889d02ba)))) (q (q (q (w 0x6402a8583016e 0x176045846f0292 0xc84598810d13c5 0x59433e804b0a12) (w 0x1c9c44e828902ce 0x171c237805d0d42 0x1542998583016e 0x9a42fd80a70c2e)) (q (w 0x12025c1490032 0x52400c804b028a 0x1942025c0550a66 0x175c01283830baa) (w 0x1760258064804b 0x1e603883290259 0x6c380815503ae 0x15440080b70ba2))) (q (q (w 0x6400280a70bd6 0x6c42483328293 0x120a4c87f0292 0x5e206fc01901be) (w 0x556396815185ce 0x60e00c89bf03ad 0x5540b389bf06b9 0x21fc00c80df0292)) (q (w 0x160c40080b70b8e 0x29c30b80550a66 0x28e407f4149800a 0x1f2c0a0880d128a) (w 0xdec07680f081ff 0x1fdc1b5834705f6 0x6c11e8263058a 0x174401280c681e3))))))) (q (q (q (q (q (q (w 0x8bc5a64025816e 0xe9c39a81351472 0x96284802516e2 0x154400807906b9) (w 0x3fc078802480f3 0x22c025805d0292 0x1edc04f81c0804b 0x27e0d087af09aa)) (q (w 0x113c00c873f02da 0x47409486430e86 0x200413b80250d42 0x29c30b85eb00aa) (w 0x109c002826b0bc6 0x22c025805d0292 0x17440e180c4804b 0xb92062c509016e))) (q (q (w 0x31e1108459168a 0x31607f80f1018a 0x1e420289d50391 0x6439f813302da) (w 0x31408e8129089e 0x1740028149004a 0x178c05385eb0096 0x14a012c08b04d6)) (q (w 0x5dc080404b8f9a 0x5ec16e897880a7 0x1f3400d805301f2 0x42029c099025e) (w 0x26444680530442 0x22340ba824680a7 0x844022405d8132 0x28c11582e30b82)))) (q (q (q (w 0x174436e86df077a 0x7f2045c01b016e 0x2660a781af021a 0x8f428486ab00cd) (w 0x1b7c37082c30042 0x3ba010c4270036 0x3c2033c6730216 0x1bb2062c2630552)) (q (w 0xa240a58673005a 0x15430b85c70a66 0x6c36e80a7016e 0xb600d86df00ca) (w 0x26408989eb0379 0x14cc2f1829b03ee 0xde40b081691002 0x103403c805504d6))) (q (q (w 0x1b9434886e10b5a 0xd0c1fb40998036 0x1aac28440ef858a 0xdf4339880d01de) (w 0x14cc30b85d705ce 0x2dc02a80a70b8e 0x6456a80990dbe 0x1b74016800510fe)) (q (w 0x1b7204cc0250036 0x9400d80990042 0xb2c02b88068043 0x3141de86df075a) (w 0x22c04c802100ca 0x6c01286df0dba 0x960b3889c8043 0x1ac15840578b2e))))) (q (q (q (q (w 0x3b408c812a8117 0x1542c180b100ae 0xbbc051869e80af 0x87451c83370a0a) (w 0x15e02b80188133 0x160c00d884f1139 0x184c35140ef80aa 0x160c05e40f187f2)) (q (w 0xa1a05ec0550a66 0x2274190805f02ce 0x160c05b85d10662 0xa1a07fc01900aa) (w 0x2274190816701a6 0x6402b80ff0442 0x15e02a8583017a 0x17bc28280f10031))) (q (q (w 0x14cc144889d0cfa 0x15430b85c70b06 0x15c39380a7016e 0x59c0bc40578036) (w 0xc8c0b9889d08e6 0x171c2c1801901de 0x142405b8055017a 0x271413840bd80ae)) (q (w 0x1c1419182530642 0x142405e87270e76 0x3ea02bc02100ae 0x2f6070826f0706) (w 0x167434b80630b61 0x22d448a86d480c7 0x11c031800f01da 0xb2c1be87ab0956)))) (q (q (q (w 0x17442e38099075a 0x36c10d4047816e 0x7ec0238063931a 0x12ac09d40478162) (w 0x36c57f812e81c3 0x384598821b080a 0x160c2fd889d02ba 0x15413481fb0ba2)) (q (w 0x15c0238509016e 0x10a43a140478042 0x14cc30a867d00ee 0x11c39381fb00aa) (w 0x3861808734808f 0x1b52078c14b0b95 0x3c4076812b020a 0x2641d6837d01c2))) (q (q (w 0x29c30b80b70b8e 0x18e0fd80b100c6 0x3860fd8b310279 0x2bfc44a8995088d) (w 0x1424070840501db 0x17ec44e815d00c6 0x8402a82690b06 0x1dc3a1406380ae)) (q (w 0x11c06380630e4e 0x6940b7404780ae 0xc9c287810f09be 0x58c0b584c50992) (w 0x1a540fd889d080e 0x1542c1870b0e0e 0x9ac2f182690bf6 0x6c50f40578a12)))))) (q (q (q (q (q (w 0x5c2078c18b00c7 0x51444e801902ba 0x1402a85830a66 0xeba023c065008e) (w 0x1eaa07dc713043a 0x1c0c09380a300be 0x17c19840a384d6 0x174445a884101ff)) (q (w 0x1df42eb4101816e 0x142405181010e62 0x28e05b85d1017a 0x29c30b821d0fe9) (w 0x34c1308098817b 0xae4165837d0442 0x1a1a02fc05f0f56 0xb2c45a84ab05ce))) (q (q (w 0x2dc2e885c71472 0x29c30b80550a66 0xbb4110834e8133 0x26402f85090276) (w 0x1405b85d1017a 0x17e02380210146 0x47400c81a102f9 0x11c002802100be)) (q (w 0x2660b3807880bf 0x2b2c03c40a38032 0x3fc11d40bd8036 0x213a069c0b70ba2) (w 0x1e41ec821f0756 0xcb411180190af2 0x4ec53e82e3075a 0x2dc2dd85d101f6)))) (q (q (q (w 0x142409480050036 0x103c173868a81f7 0x171c29986170706 0x2dc02a80a7075a) (w 0x34c07d8a390a12 0x5e2069c129000a 0x59c0aa40fb9386 0x64299861700f2)) (q (w 0x3c402a80a70b8e 0x34c11080c7016e 0x84023800500be 0x1b2a016c02d0043) (w 0xb9c33982030442 0x14cc30b86dd0bae 0x2dc02a80a70b8e 0x8401680050dbe))) (q (q (w 0x7fc32f40218036 0x194c144865e805b 0x18cc1738640808f 0x6c1f985fc80bf) (w 0x34e0cb81a10032 0x35c0fd820f1401 0x12c4e887ca81ff 0x514577889c8203)) (q (w 0x44e02a85330b06 0x75a08cc9850eb1 0x15440080790796 0x1d9408d8666823b) (w 0x1cb41438118826b 0xa0c0ed80ee8233 0x941e8875e8277 0x15405385830c2e))))) (q (q (q (q (w 0x12c011801901de 0x21ea09ec2c5016a 0x1d7a0a4c04b14ae 0x1424077828b0d72) (w 0x9a42fd8019027a 0x2240d3413d8292 0x1920a4c3051332 0x52e010813d827a)) (q (w 0x8ea0a7c2890e69 0x1dc57241558052 0x55400c80ef113a 0x58602a85830036) (w 0x5a63af883110a5 0x89c25182a510e5 0x14cc03583f9120e 0x9400c416b80aa))) (q (q (w 0x14240b4816b004b 0x17ec02a858302c2 0x840a5806504d2 0x1d94067807a8297) (w 0x27a03dc16700f2 0x1d6410b86490922 0x1ec3ad86a90ebe 0x142448382a70aaa)) (q (w 0x44c11d80b5101a 0x200413b887f0032 0x29c30b85eb00aa 0x47203dc26b0bc6) (w 0x1ae4397409f82ce 0x101c07040b58eca 0x1a1a05ac509016a 0x1cc42ce82e713c2)))) (q (q (q (w 0x241415640cf801e 0x8c0a7800306fa 0x171c04d8029149e 0x185c02a8533016e) (w 0x2d40b44003814e 0x44c00c80030a12 0xe03d82690bf6 0xfc0aa809f0031)) (q (w 0x8e03d80030016 0x17a422b81ed1039 0x192442a82570996 0x1d7c396870b0eb2) (w 0xdf417180230eb6 0x2c1ff803f0802 0x1ec13585e3014e 0x76411140038006))) (q (q (w 0x287a011c01b010e 0x293c11789e1036a 0xc03d802315be 0x94c09a80a30036) (w 0x142408480b70b76 0x29c302807b0006 0x27bc12682508047 0x46c10f83c308f6)) (q (w 0x10ac0a182950922 0x1d7c39687590cca 0x8e4011875b0e8a 0x1ec00185090212) (w 0x181405b85bb0b56 0x178c13485df014e 0x52c001c01b04d6 0xa2434140238042)))))))) (q (q (q (q (q (q (w 0x171c29986170516 0x3bc05b8055014e 0x12403281010032 0xfe08281e28053) (w 0xa0c00c807b81ca 0x21c1e440a38a12 0x8fc1ff40b585c2 0x48a080c39b158a)) (q (w 0xacc24641098fde 0x4241888401057e 0x2274113815d03c2 0x83402a85330b06) (w 0x1542c180250213 0xe6c00583fe804b 0x9601280648247 0xb8408080a90505))) (q (q (w 0x171c08482890d06 0x185c02a8533016e 0x943968029014e 0x15c386402580ca) (w 0x160c40081828053 0x1a0a02bc87f00aa 0x59c427875905ce 0x21fc01d801900ae)) (q (w 0x2dc2e3801b0092 0x29c30b80550a66 0x26c4dc403b804a 0x15e00d80b5152a) (w 0x142408580e503c5 0x1d2433386850e5e 0x59c08980790246 0x9417080570032)))) (q (q (q (w 0xb8c08f409b8076 0x2a61108275045e 0x2d634286150e5d 0x10b4248844d020d) (w 0x2a405a8407021e 0xa409f816304a6 0x227428480af07e2 0x160c00d810103f6)) (q (w 0x29c30b80550a66 0x26c13485fb0bbe 0x9413585e30076 0x8bc3d380a88053) (w 0xd410940a98442 0x48403980e5036e 0x192c33380b51232 0x133201ac7490ec2))) (q (q (w 0x33a039c12d13a2 0x1cc038809304b2 0x2a4093803500be 0x142404f80190442) (w 0x16ac04d80290246 0x14cc2c180b70b8e 0x9ac053861700aa 0x1d62014c03b004a)) (q (w 0x171c014872d02a2 0x185c02a8533016e 0x8c014c025014e 0x20433340238042) (w 0xd602a85830132 0xb4c0bf830f0a41 0x12d201dc24107ce 0x18c078819300b2))))) (q (q (q (q (w 0x2060b380b880b3 0x16402a85830032 0x199403d82828127 0x24c3a2803b0a12) (w 0xe43ef80590032 0xa7201dc0230042 0x1ee12082970f9e 0x63c59b40938476)) (q (w 0xd404dc01901e2 0x28a01ac0930a12 0x2ec117807b0656 0x1cb417386650d06) (w 0x185c01a87450eb2 0x15405385c70a66 0x8401d87df016e 0x974188403b8046))) (q (q (w 0x1344284813b0606 0x19400c83b7149a 0x16410586f30072 0x7a418f81a880b3) (w 0x102c06681f50ac2 0x1b0c342872f016a 0x49c08c80990226 0x142429986170bbe)) (q (w 0x9a413585c70032 0x3c42688055014e 0x8841db8a4d016e 0x16410586f30fbe) (w 0x8c01d805989da 0x43419040238042 0x10242ed802d0077 0x38409f802d82ca)))) (q (q (q (w 0x9a42c185fb113a 0x14c00c850900aa 0x194237842701e6 0x24e0a684ea80f7) (w 0x263408281bb0195 0x7ec4f680db0256 0x19402a85830162 0x10140ae80ec813f)) (q (w 0x27c28480e1113a 0x15413485830bf6 0x6204fc06500f6 0x21c00c408d811a) (w 0x28e0ec8018810f 0x62054c1d10031 0x72c14140118022 0xbe0178018815f))) (q (q (w 0x62058c3f90031 0xcb400c40b982f6 0x25e04b80188177 0x62070c1df0031) (w 0x72c00b40ed9362 0x1ae0358018802f 0x37a02ec05d0031 0x18c00c40df8396)) (q (w 0x41e163801880c7 0x62084c1410031 0x22c00c404b8096 0x43643f80188117) (w 0x62029c0530031 0x33c00c40f181e2 0x6602b8018819f 0x75202bc0150a11)))))) (q (q (q (q (w 0x45a087c0a50142 0x4bc0188033032a 0x5a2018c71d0096 0x194019c89d02ce) (w 0x15413485830bf6 0xc6010803100ae 0x4bc06d8a7706ad 0x12e02b83e100e2)) (q (w 0x41c043818d0021 0x2ac389406b80d6 0x38c0f140db8e1e 0x105c02780e900fa) (w 0x9a42ef83bb0d86 0x1542c1816701ce 0x1f606d8704809f 0x1542c18033009d))) (q (q (w 0x12a019c2690bf6 0x1f4019806b0f56 0x15c05b85ab08de 0x1b02025c0310042) (w 0x1cb4385804f85da 0x12c39d875f0eb6 0x12e018802100ae 0x1ac02a85830101)) (q (w 0x3dc1eb80d880d7 0x1b4222831707d2 0x6340ab80e1050a 0x2c403180f10462) (w 0x1b02031c01b0726 0x1c4c31e8703021e 0x20040b3803300ae 0x1c1203ec05700aa)))) (q (q (q (w 0x1ac031807d0066 0x12c237802100ae 0xb8c4f940318062 0x1cb41c186c104fe) (w 0x12c018873b0ebe 0xc6045802100ae 0x594204803b0bb5 0x81444e8b3102ce)) (q (w 0x3bc2c185fb0646 0x8402b805504d2 0xc6032803108de 0x6c04380a30445) (w 0x1cb405587308067 0x37401987ab0d82 0x26c02b810d0262 0x912019c0210062))) (q (q (w 0x26e407c8115045e 0x2a4043812f0186 0xd3a01dc0150036 0xec5b08ad90b1e) (w 0x1404d80330442 0xc405386170262 0x1404c80338042 0xf64019403b8062)) (w 0x1140828031000a 0x1d7c027872c8097 0x15c01d875b0e76 0x3b8042)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008859098928046130),(1,9150666053128803852343),(2,15705309290),(3,12214255649),(4,8634116671819178164359),(5,121510464962674),(6,11544100999),(7,16107331696),(8,94569275441198),(9,11544101011),(10,1761313),(11,7933027777890405662767),(12,136904298340398),(13,183),(14,9150639026582163423439),(15,14362787926),(16,1835040),(17,15435489312),(18,9187559541825978769463),(19,91282533465963706724917262),(20,1121528264047468599),(21,774711501394747479),(22,51509917576244029606869238844127240226),(23,127004935594030),(24,129208053137463),(25,126458870030382),(26,74962293200719308577890359),(27,123707273224246),(28,16175079569),(29,9150666050929376747575),(30,123709488201885),(31,698112921515188246),(32,123709555335325),(33,69288159443515200120981343496594210833),(34,13892796561),(35,14021083914124124905496),(36,136904298848413),(37,1035951073490247735),(38,270909242632317479648906640450649306655557837683556358),(40,8855139796094808236057),(41,8855495628300502327342),(42,432),(43,704545),(44,1121528813803282487),(45,8302012232499696214155),(46,15503843374),(47,114860719424504833172660240),(48,5387097863744826122273),(50,1925234),(51,594281947732747442714088751151),(52,4564086919426385883846061124092044),(55,131956428996704),(57,14362574990),(58,17613853160288775210911162728781570058),(59,66528171745335),(60,7181033510),(61,74962256311735310542823479),(66,1040440373694627879),(67,9731956782),(70,9597706286),(72,8633778867209890963481),(73,9150666051473898553478),(75,1121528814138875950),(76,58830784749615),(77,132506856505390),(79,9150666053678626775095),(83,413),(86,8523359645635311894671),(87,963883580290891823),(90,1414258936324636722),(91,428),(92,127005002620974),(93,15704760366),(94,1035941171174162479),(95,69823804974949733055660198),(96,1040455769877586008),(98,1053969320827805810),(99,16712081639),(100,12987588814961758142576),(101,131950657454192),(102,1558296054712647709),(103,940939013525921890221909958702),(104,55497297290311987246705503494408912910),(105,1085496168492654635),(106,1823976541990764550),(107,15705333875),(111,747786514375328301239996178479),(117,206724829847640),(118,127005002899502),(121,1058472921126330575),(122,123709487816849),(125,94909864354183842584289327),(126,62567704100300924620906529),(127,93700938584178636956262455),(128,75264487721594174194188403),(129,58827227914266),(131,11141259310),(132,13892665390),(134,1695790),(141,12618117929805699014681),(142,8855491110952751194150),(145,1121520016703471730),(146,15704399907),(147,1878129701299650638),(148,132506856456288),(152,128657893621806),(153,896341132625877288420498997295),(154,103372308216011947134992439),(158,74962256311734760787009591),(162,1414193512094031919),(163,63229099696175),(164,15101190289),(169,95117554827398),(172,123709286916303),(173,194621209362531),(192,36574323090422466678685730),(213,14832050291),(214,16174940316),(216,25502253148),(220,977381185167450166),(230,127007553347719),(231,30225174861921610354475014),(235,91282754871981364071415822),(241,450390202461143062),(243,1585320401323098192),(247,85771571380257),(256,450390202461249562),(258,203417369329699),(259,1121523315909517519),(275,172634802118711),(282,14020606488587721769052),(285,2031772),(288,132506252443863),(299,8121122904),(301,1711540487900733466),(303,2028456387322359838346022978994186),(306,544988887400505424),(308,420),(309,416),(319,8121024600),(324,14021083914121373245469),(326,59379735412765),(352,123709554925713),(358,1504246261309063182),(360,9150404769024339206168),(362,9187564045425673248975),(363,11544101031),(368,136904298438801),(370,1121528813869957288),(371,14021083914120836374557),(377,481935193209651229),(378,11275575443),(388,136904298954897),(390,344090),(397,594278926414552329083272953998),(402,942135),(404,10402750511),(428,226506979500124),(432,123156577886304),(434,1540279456911474710),(439,1080949679992823835),(465,11409866798),(472,9187564043226246914162),(473,1558296054712582170),(492,7181033498),(495,7785422939),(497,508960090381549647),(542,4169446096402129739802),(546,9597673518),(551,1080992568462647392),(557,1053959968669909081),(566,9150666051479267508390),(597,1080977166776877137),(609,111834788547995332696752144),(618,517290349550164463064450039035319344791586),(660,13355929156955451023407),(664,12322906976431257542670),(665,3547451),(674,74962256293708266441162890),(705,3547447),(711,208914793455708),(712,80273610948709),(725,3514703),(733,3514711),(736,13892763793),(739,3514715),(753,3416427),(765,3449203),(781,963870385950048399),(847,80273610948698),(849,1008886590141939808),(864,544988887333396560),(910,13892706350),(954,1053956125748215946),(962,1053928081825964123),(981,1080987069696835665),(985,12322933991431280402446),(987,1360145914559586318),(1000,990878239617548315),(1007,16175079631),(1021,11610996782),(1024,3547439),(1030,13892821131),(1038,4464639043075850993704),(1039,3416411),(1055,1396163716931960857),(1056,15033663581),(1098,8523413693231168536710),(1102,170432020275238),(1155,136354543091917),(1185,1558298803491651610),(1186,114363102093451),(1218,12765628834750780792858),(1244,117659959222411),(1270,170432020275222),(1284,172627016982570),(1297,282281160255261575416230772770),(1342,136354475982937),(1364,13355924648408021327914),(1369,15235121320),(1377,1917043),(1388,85771571437601),(1400,91282533493058971835424782),(1408,10537279627),(1417,963870386218524806),(1421,1080992567254687822),(1432,13651108582384393183287),(1443,11585672299650516713519),(1446,11544100954),(1456,79171347521569),(1464,132506856513705),(1467,8855139796093801996316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x57c55484951039 0x1e40d0852907be 0x4a404c875f0e5a 0x178c02580bd0076) (w 0xc4002803304d6 0x2940508af08077 0x1d7c39686490d82 0x200401d80df0132)) (q (w 0x8402b801b00aa 0xee01880050066 0x14cc04c80fb0e59 0x14019803b00aa) (w 0x1fec16b40318062 0xbe0178087020e 0x29f4019c2d10cb5 0x5400d84c30272))) (q (q (w 0x17413485fb03f6 0xc4017806500ae 0x7ec02b80010042 0xaa000c0650042) (w 0x2d8456c81e7045e 0xbc02b80a70b9a 0xd84037402b8442 0x25c02987ab0056)) (q (w 0x8401780010442 0x2b62000c03100ca 0x4098802f0176 0x4ba000c0310042) (w 0x6c38e81091372 0x8bc05680108057 0xc9403240118442 0x30c00480928077)))) (q (q (q (w 0x2602285c10112 0x54095861b0259 0x132025c01b0652 0x1c401381e303ca) (w 0x2cc088800f025a 0xcc07580e50096 0x274580800914fa 0x181401880150036)) (q (w 0x1542998801014e 0x4fc0d0826b0bc6 0x15c03c815f02ca 0x4010803b000a) (w 0x3e2c7800e804f 0x2d840f382e30a8a 0xc400a8a7d101a 0x1405386170b9a))) (q (q (w 0xce01380210076 0x1eac53e8b6103cd 0x173400a80270066 0x302013c021014e) (w 0x1d0c099840514fa 0x178c0188015004e 0x1403c815d04d6 0x9e01080010076)) (q (w 0x1142e081cd1625 0x182019c01b060e 0x79c17181cd0026 0x29f4406803316c2) (w 0x4a405385cd002a 0x8bc01d803116e2 0x2fa019c021004e 0x8bc019804b9566))))) (q (q (q (q (w 0xc400a802716e2 0xec002807902ba 0x22013c0210002 0x2dda004c045128a) (w 0x2612019c05f026e 0x49c25583e306de 0x99417180330012 0x185c01882350706)) (q (w 0x2d1c135881f014e 0xec00280550a66 0x2104000802100ae 0xb8c0d64009804e) (w 0x2104004812904ca 0x1542998027168e 0x84000803b00ae 0x96c14d81ce8013))) (q (q (w 0xef42c881031286 0x2d34009800d020a 0x2034110822f008a 0x734133831a801b) (w 0x31c07e80610eea 0x88417a4013901a 0x29c30b800d0026 0x9ac40f80550a66)) (q (w 0x1e40af81650062 0x84004803b000a 0x2cc351400d8002 0x111c2ed826701aa) (w 0x11ec202815b0536 0x3422781330e4e 0x6840ae813f02ca 0x109c4068ac300f2)))) (q (q (q (w 0x178c01880c7000a 0x401d800904d6 0x884117804a801b 0x54006807902ba) (w 0xec0048031000a 0x163a000c0210002 0x185c00080c91082 0x2406380a70b9a)) (q (w 0x8400a803b000a 0x1c01040018062 0x11a000c01b0002 0x7c02489ed01ca) (w 0x185c00d80f3013e 0x160c05b85c7014e 0x8c03280550a66 0x1600087df0002))) (q (q (w 0x1d40eb40079586 0xecc1008497033e 0x7e402181b1061a 0x1a1405a87850216) (w 0x171c053861704d6 0x1542998801016e 0x192c35687490e5e 0x92c04240098ec2)) (q (w 0x4d422d800d907e 0x2dc2dd87650cce 0x7c009c0550b06 0x1400d8007018a) (w 0xd443e840218046 0x1041e983d900da 0xac11d822f101a 0x7600e890702b2)))))) (q (q (q (q (q (w 0x1c06281490042 0x860008023000a 0x23c3db81eb0195 0x1cc02f8071012a) (w 0x31c02480090056 0x171c40085330042 0x29c05b80550c2e 0x141618007018a)) (q (w 0x1600080230292 0x1e00087df0279 0x400380590049 0x1c3ef807a800f) (w 0xb459840098002 0x14c1918205113a 0x2402482d503de 0x11bc003842700ca))) (q (q (w 0x17ec02a85830292 0x1402b800104d2 0x1f7c0148002800f 0x7400940098002) (w 0x240a48057002a 0x4e0008005000e 0x19a200ec0910ccd 0x17c3db81eb00a2)) (q (w 0x1cc0158071003a 0x5240098049018e 0x29c30b80150012 0x14cc40080b70b8e) (w 0x14000800700aa 0xe1c40e8256800b 0x2aa40af8665092a 0x1cb40d080790a52)))) (q (q (q (w 0x26c3af87590e16 0x178c0028003006a 0x15c000803b04d6 0x3b423640038046) (w 0x1d9403b872e800f 0x22740ae8007028a 0x14cc2c180d7044e 0x1e01d800300aa)) (q (w 0xec004c0bb0475 0x116c006811a8027 0x160c05b85bb003e 0x802006c66700aa) (w 0xaf408e8069020a 0x1d24009803d01ea 0x1d94006800b0802 0xc00280070036))) (q (q (w 0x6c200ac0010076 0x115422b87850302 0xdf413f8257002a 0x1cbc006800b07fe) (w 0x1435687650ec2 0x400d80a70c2e 0x56003803b0006 0x163c23d83a906c9)) (q (w 0x1c0c3878b1b01ca 0x16ec05386170cb6 0x68413585e3016e 0x79416487b6803b) (w 0x124426a811b08f6 0x68439887350cbe 0x2aa424a8a228043 0x7450480210a52))))) (q (q (q (q (w 0xb0400f837d01d6 0x185c30285eb01ea 0x200405b85bb014e 0x9ac2f180550a66) (w 0x16c1ff401d8342 0x2bc00b800b007a 0x6c00e83d9020a 0x8ec03c815f027e)) (q (w 0x140038013002a 0xc21380010076 0x2e0058240800f 0x22740a2815d0745) (w 0x1542998583044e 0x1dc005800c8027 0xc00287650e5e 0x401d801b000e))) (q (q (w 0x3619480ae8007 0xc009800b0012 0xec00280070072 0x2e444a40038002) (w 0x22740a2822702ba 0x40402a85830a66 0xc01d800501ae 0x42c0f140078002)) (q (w 0x1d2400c82e10d0a 0xec33380e50e5e 0xc1928123003e 0x2600d8001000a) (w 0x7e4038831f01a1 0x1e1405a8073019a 0x1d24002870d0d0a 0x16ac00f872f0d5a)))) (q (q (q (w 0x15429980b70b8e 0x2ba005c01b0076 0xbc40058011007e 0x7c07280090c96) (w 0x1d8419281230cce 0xec002870d0e92 0x400180290036 0x8c400781528013)) (q (w 0x20c03f80a70c2e 0xedc0a3812300e6 0x1418482e1005e 0x2400080030052) (w 0x2cc1e7825e8017 0x1a7c149829906b2 0x14c416687290cf6 0x33c09282f10f66))) (q (q (w 0x17c0388445011a 0x7c0088073024e 0x16ac053861704d6 0x15429980b70b8e) (w 0x1c091800d0036 0x1401480090016 0x1600180010076 0x3fa003c3b105c9)) (q (w 0x2dc400380550b06 0x401d800500b2 0x6ac1ff40038006 0x19400d80370372) (w 0x6c00186ed0002 0x14cc17386dc800b 0x2dc02a86170b8e 0x19cc00286e7014e))))))) (q (q (q (w 0x6c0018001006e 0x14cc14486dc800b 0x2dc02a86170b8e 0x401b8673014e) (w 0x1e032801b0006 0x1b7408583c50879 0x1ba401b86730db2 0x6c00180070dce)) (q (w 0xf1403340098002 0x24086800b8dba 0x6c00180370ce6 0x1b72004c0070002) (w 0x1f7c36c80d305e6 0x19cc00386e70012 0x400d8003006e 0x81c005802a8013))) (q (q (w 0x2406380370ce6 0xc0008007000a 0xa54146400b8036 0x124400586d90dba) (w 0x31c37480070dce 0xdc3398009000a 0xd80010006 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h62 h76 h79 h80 h88 h95 h96 h97 h109 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2261234 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1277,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3848⟩,⟨Z329,(R u98 Z1829 98),Z2733,Z3954⟩,⟨(R Z590 u28 28),Z2043,(R (R u125 (R (R Z3175 u93 93) u109 109) 125) u126 126),Z4103⟩,⟨Z966,Z2227,Z3578,Z966⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u92 Z1438 92) 96),(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨Z362,Z1882,(R Z2804 u126 126),Z3999⟩,⟨(R u94 Z707 94),Z2070,Z3318,Z4120⟩,⟨(R u29 Z1038 29),Z2266,Z3670,(R u29 Z1038 29)⟩⟩,⟨⟨Z194,(R u98 Z1737 98),(R Z2643 u119 119),(R Z3908 u109 109)⟩,⟨(R u65 Z440 65),(R u98 Z1949 98),Z2922,Z4022⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2122 34),Z3433,Z4138⟩,⟨(R Z1100 u30 30),(R u62 Z2335 62),Z3735,(R Z1100 u30 30)⟩⟩,⟨⟨Z261,Z1781,Z2682,(R Z3931 u76 76)⟩,⟨Z520,(R (R Z2010 u111 111) u119 119),(R u62 Z2977 62),Z4042⟩,⟨Z924,Z2183,Z3517,Z4158⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2388 63),Z3789,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1311 u28 28) u30 30),Z2511,Z3860⟩,⟨(R u79 Z335 79),(R u98 Z1839 98),(R u125 Z2744 125),Z3958⟩,⟨Z627,Z2051,(R u62 (R (R Z3199 u30 30) u61 61) 62),Z4107⟩,⟨(R u18 Z974 18),Z2236,Z3593,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z2598,Z3883⟩,⟨Z383,Z1905,Z2874,Z4005⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2083,Z3328,(R Z4125 u109 109)⟩,⟨Z1052,Z2281,Z3684,Z1052⟩⟩,⟨⟨(R u1 Z207 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3912⟩,⟨(R u65 Z449 65),Z1971,(R (R Z2938 u59 59) u61 61),Z4026⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2148 98),Z3456,Z4143⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2342,Z3741,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z282,Z1792,Z2696,(R Z3936 u76 76)⟩,⟨Z532,Z2015,(R (R Z3016 u90 90) u126 126),Z4046⟩,⟨Z936,(R Z2196 u59 59),Z3538,Z4163⟩,⟨Z1189,(R u63 Z2399 63),Z3823,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2537 u97 97),Z3864⟩,⟨Z342,Z1854,(R u62 Z2755 62),Z3983⟩,⟨(R u79 Z645 79),Z2055,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4111⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2242,Z3613,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u94 (R (R Z1551 u90 90) u93 93) 94) u126 126),(R (R Z2619 u55 55) u59 59),(R Z3895 u76 76)⟩,⟨(R (R Z405 u80 80) u88 88),(R u98 Z1932 98),(R Z2884 u55 55),Z4009⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2093,Z3337,(R Z4129 u109 109)⟩,⟨(R Z1070 u93 93),(R Z2299 u61 61),Z3704,(R Z1070 u93 93)⟩⟩,⟨⟨(R u65 Z225 65),Z1753,Z2655,Z3916⟩,⟨Z471,(R Z1984 u55 55),(R u125 Z2956 125),Z4030⟩,⟨(R u82 Z901 82),(R u98 Z2158 98),Z3489,Z4147⟩,⟨(R (R Z1151 u31 31) u55 55),(R u62 Z2349 62),Z3762,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1799,Z2706,Z3943⟩,⟨(R u79 Z555 79),Z2021,(R (R Z3093 u28 28) u59 59),Z4081⟩,⟨Z941,Z2211,Z3543,Z941⟩,⟨(R Z1208 u32 32),Z2456,Z3829,(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 Z1375 92),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R u79 Z346 79),Z1868,(R u62 Z2768 62),Z3995⟩,⟨(R Z694 u30 30),Z2060,(R u63 Z3269 63),Z4116⟩,⟨(R u29 Z1025 29),Z2254,Z3641,(R u29 Z1025 29)⟩⟩,⟨⟨Z150,(R u34 (R u1 Z1669 1) 34),Z2630,Z3901⟩,⟨(R u1 Z423 1),(R u98 Z1942 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4013⟩,⟨Z795,(R (R Z2115 u97 97) u109 109),Z3372,Z4134⟩,⟨(R u18 Z1077 18),Z2330,Z3719,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1769,Z2678,(R Z3923 u76 76)⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z1997,Z2965,Z4038⟩,⟨(R u82 Z912 82),Z2171,Z3498,Z4153⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z2378 u109 109) u126 126),Z3771,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨Z310,(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R Z562 u76 76),Z2039,(R u92 Z3113 92),Z4093⟩,⟨Z961,(R (R Z2221 u111 111) u123 123),Z3572,Z961⟩,⟨(R u29 Z1247 29),Z2461,Z3835,(R u29 Z1247 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1282 u90 90) u93 93),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3854⟩,⟨(R u79 Z331 79),(R u98 Z1836 98),(R u125 Z2734 125),Z3955⟩,⟨(R Z591 u28 28),Z2045,(R u62 Z3191 62),(R Z4104 u109 109)⟩,⟨Z967,Z2229,Z3579,Z967⟩⟩,⟨⟨Z113,(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨Z365,Z1894,(R Z2805 u126 126),Z4000⟩,⟨(R u94 Z717 94),Z2076,Z3319,Z4121⟩,⟨Z1039,(R Z2273 u76 76),Z3680,Z1039⟩⟩,⟨⟨(R u1 Z200 1),(R u98 Z1739 98),(R Z2644 u123 123),Z3909⟩,⟨(R u65 Z443 65),Z1958,(R (R Z2933 u59 59) u61 61),Z4023⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2125 34),Z3437,Z4139⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u62 Z2337 62),Z3737,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z262,Z1789,Z2690,(R Z3933 u76 76)⟩,⟨Z521,Z2011,(R u62 Z2978 62),Z4043⟩,⟨Z926,(R Z2191 u59 59),Z3525,Z4159⟩,⟨Z1185,(R u63 Z2390 63),Z3803,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1341,Z2512,Z3861⟩,⟨Z336,(R u98 Z1840 98),(R u125 Z2746 125),Z3959⟩,⟨(R u29 Z628 29),Z2052,(R u62 (R (R Z3200 u30 30) u61 61) 62),Z4108⟩,⟨(R u18 Z983 18),Z2239,Z3594,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z2604,Z3884⟩,⟨(R (R Z400 u80 80) u88 88),(R u34 Z1906 34),(R Z2880 u55 55),Z4006⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2086,Z3331,(R Z4126 u109 109)⟩,⟨Z1053,Z2283,Z3686,Z1053⟩⟩,⟨⟨(R u1 Z211 1),Z1746,Z2652,Z3913⟩,⟨(R u65 Z450 65),(R Z1979 u55 55),(R u125 Z2944 125),Z4027⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2152 98),Z3458,Z4144⟩,⟨Z1129,(R u62 Z2343 62),Z3756,Z1129⟩⟩,⟨⟨Z287,(R Z1794 u97 97),Z2697,(R Z3937 u76 76)⟩,⟨(R u79 Z550 79),Z2016,(R (R Z3017 u90 90) u126 126),Z4047⟩,⟨Z937,Z2198,Z3539,Z4165⟩,⟨Z1192,Z2435,Z3826,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2538 u97 97),Z3866⟩,⟨(R u79 Z343 79),Z1855,(R u62 Z2761 62),Z3984⟩,⟨(R u79 Z646 79),Z2056,(R u63 (R u62 Z3265 62) 63),Z4112⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2243,Z3620,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3896⟩,⟨Z406,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z4010⟩,⟨Z788,Z2094,Z3339,(R Z4130 u109 109)⟩,⟨(R Z1071 u93 93),(R Z2300 u61 61),Z3706,(R Z1071 u93 93)⟩⟩,⟨⟨(R u65 Z231 65),Z1763,Z2656,(R Z3918 u76 76)⟩,⟨Z472,Z1985,(R u125 Z2957 125),Z4031⟩,⟨(R u82 Z902 82),(R u98 Z2160 98),Z3491,Z4148⟩,⟨(R (R Z1153 u31 31) u55 55),Z2368,Z3763,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z304,(R u34 Z1800 34),Z2707,Z3944⟩,⟨(R u79 Z556 79),Z2027,(R (R Z3094 u28 28) u59 59),(R Z4083 u109 109)⟩,⟨Z948,(R (R Z2217 u111 111) u123 123),Z3546,Z948⟩,⟨Z1235,Z2458,Z3830,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z349,Z1872,Z2769,Z3996⟩,⟨(R Z695 u30 30),Z2063,(R u63 Z3270 63),Z4117⟩,⟨Z1027,Z2255,Z3642,Z1027⟩⟩,⟨⟨Z158,(R u34 (R Z1729 u2 2) 34),Z2636,Z3904⟩,⟨(R u1 Z424 1),(R u98 Z1943 98),(R (R Z2911 u88 88) u128 128),Z4014⟩,⟨(R (R Z801 u15 15) u32 32),(R (R Z2116 u97 97) u109 109),Z3397,Z4135⟩,⟨(R u18 Z1082 18),Z2331,Z3722,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1777,Z2679,(R Z3928 u76 76)⟩,⟨Z512,(R (R Z2005 u111 111) u119 119),(R u62 Z2966 62),Z4039⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2172,Z3500,Z4154⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2379 u109 109) u126 126),Z3773,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z316,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),(R Z3951 u109 109)⟩,⟨Z569,Z2040,(R u92 Z3117 92),Z4095⟩,⟨Z962,(R (R Z2222 u111 111) u123 123),Z3574,Z962⟩,⟨(R u29 Z1248 29),Z2472,Z3837,(R u29 Z1248 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1286 u90 90) u93 93),Z2488,Z3858⟩,⟨Z333,(R u98 Z1837 98),(R u125 Z2735 125),Z3956⟩,⟨Z618,Z2046,(R u62 Z3194 62),Z4105⟩,⟨Z970,Z2230,Z3589,Z970⟩⟩,⟨⟨(R u65 Z115 65),(R u29 Z1464 29),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z373,(R (R Z1900 u97 97) u109 109),Z2859,Z4003⟩,⟨(R Z719 u80 80),Z2077,Z3325,Z4122⟩,⟨(R u29 Z1043 29),(R Z2275 u76 76),Z3682,(R u29 Z1043 29)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3910⟩,⟨(R u65 Z446 65),Z1959,(R (R Z2934 u59 59) u61 61),(R Z4024 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2134 34),Z3439,Z4141⟩,⟨(R u82 Z1109 82),(R u62 Z2339 62),Z3738,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1790,Z2691,(R Z3934 u76 76)⟩,⟨Z522,Z2013,Z2989,Z4044⟩,⟨Z934,(R Z2193 u59 59),Z3531,Z4160⟩,⟨Z1186,(R u63 Z2394 63),Z3806,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1355,Z2513,Z3862⟩,⟨(R u79 Z340 79),(R u98 Z1841 98),(R Z2749 u119 119),Z3981⟩,⟨(R u29 Z637 29),Z2053,(R u62 (R (R Z3201 u30 30) u61 61) 62),Z4109⟩,⟨(R u92 (R u82 Z998 82) 92),Z2240,Z3595,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨(R Z401 u80 80),(R u34 Z1910 34),(R Z2881 u55 55),Z4007⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2088,Z3333,(R Z4127 u109 109)⟩,⟨Z1059,Z2289,Z3688,Z1059⟩⟩,⟨⟨(R u1 Z212 1),Z1751,Z2653,Z3914⟩,⟨(R u65 Z452 65),(R Z1982 u55 55),Z2946,Z4028⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2154 98),Z3471,Z4145⟩,⟨Z1132,(R u62 Z2345 62),Z3758,Z1132⟩⟩,⟨⟨(R Z296 u66 66),(R Z1795 u97 97),Z2699,(R Z3938 u76 76)⟩,⟨(R u79 Z551 79),Z2019,Z3071,Z4048⟩,⟨Z938,Z2200,Z3540,Z938⟩,⟨Z1198,Z2446,Z3827,Z1198⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),(R Z2539 u97 97),Z3868⟩,⟨(R u79 Z344 79),Z1866,(R u62 Z2762 62),Z3993⟩,⟨(R (R Z669 u93 93) u109 109),Z2057,(R u63 (R u62 Z3266 62) 63),(R Z4114 u109 109)⟩,⟨(R u82 Z1012 82),Z2250,Z3632,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1666 1) 34),Z2623,Z3899⟩,⟨(R u1 Z420 1),(R u98 Z1937 98),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4011⟩,⟨Z790,Z2106,Z3341,(R Z4131 u109 109)⟩,⟨(R Z1074 u93 93),(R Z2302 u61 61),Z3716,(R Z1074 u93 93)⟩⟩,⟨⟨(R u65 Z232 65),Z1764,Z2664,(R Z3921 u76 76)⟩,⟨(R Z484 u2 2),Z1988,Z2958,Z4032⟩,⟨(R u82 Z906 82),Z2166,Z3495,Z4149⟩,⟨(R (R Z1154 u31 31) u55 55),Z2370,Z3764,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z306,(R u34 Z1801 34),Z2710,Z3947⟩,⟨(R u79 Z557 79),Z2028,(R (R Z3095 u28 28) u59 59),Z4085⟩,⟨Z950,(R Z2218 u111 111),Z3553,Z950⟩,⟨(R u29 Z1236 29),Z2459,Z3832,(R u29 Z1236 29)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u92 Z1425 92) 96),(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨Z353,Z1875,Z2782,(R Z3997 u109 109)⟩,⟨(R Z697 u30 30),Z2064,(R u63 Z3272 63),Z4118⟩,⟨(R u29 Z1032 29),Z2257,Z3649,(R u29 Z1032 29)⟩⟩,⟨⟨Z159,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3906⟩,⟨(R u1 Z426 1),(R u98 Z1944 98),Z2912,Z4017⟩,⟨Z830,Z2117,Z3412,Z4136⟩,⟨(R u18 Z1083 18),(R u62 Z2332 62),Z3724,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1778,Z2680,(R Z3929 u76 76)⟩,⟨Z515,(R (R Z2008 u111 111) u119 119),(R u62 Z2971 62),(R Z4040 u109 109)⟩,⟨Z917,Z2177,Z3505,Z4155⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2380 u109 109) u126 126),Z3774,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z319,(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨Z572,Z2041,(R (R Z3118 u123 123) u128 128),Z4097⟩,⟨Z963,Z2223,Z3575,Z963⟩,⟨(R u29 Z1254 29),(R (R Z2482 u111 111) u128 128),Z3842,(R u29 Z1254 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1297 18),Z2499,Z3859⟩,⟨(R u79 Z334 79),(R u98 Z1838 98),(R u125 Z2743 125),Z3957⟩,⟨Z625,Z2047,(R u62 (R Z3198 u61 61) 62),Z4106⟩,⟨(R u18 Z971 18),Z2233,Z3591,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z2594,Z3882⟩,⟨Z377,(R (R Z1903 u97 97) u109 109),Z2871,Z4004⟩,⟨(R u79 Z761 79),Z2080,Z3327,(R Z4124 u109 109)⟩,⟨Z1046,Z2278,Z3683,Z1046⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3911⟩,⟨(R u65 Z447 65),Z1965,(R (R Z2935 u59 59) u61 61),Z4025⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2145 98),Z3452,Z4142⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u62 Z2341 62),Z3739,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z276,Z1791,Z2692,(R Z3935 u76 76)⟩,⟨Z528,Z2014,Z2994,Z4045⟩,⟨Z935,(R Z2195 u59 59),Z3536,Z4162⟩,⟨Z1188,(R u63 Z2396 63),Z3808,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2525,Z3863⟩,⟨(R u79 Z341 79),Z1852,Z2753,Z3982⟩,⟨(R u29 Z638 29),Z2054,(R u63 Z3235 63),Z4110⟩,⟨(R u82 Z1000 82),Z2241,Z3596,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u94 Z1540 94) 96),(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨(R (R Z403 u80 80) u88 88),(R u34 Z1922 34),(R Z2883 u55 55),Z4008⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2089,Z3335,(R Z4128 u109 109)⟩,⟨Z1065,(R Z2297 u61 61),Z3697,Z1065⟩⟩,⟨⟨(R u65 Z221 65),Z1752,Z2654,Z3915⟩,⟨Z460,(R Z1983 u55 55),(R u125 Z2955 125),Z4029⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2157 98),Z3488,Z4146⟩,⟨Z1135,(R u62 Z2348 62),Z3760,Z1135⟩⟩,⟨⟨(R Z298 u66 66),(R Z1796 u97 97),Z2700,Z3942⟩,⟨Z554,Z2020,(R Z3092 u59 59),Z4079⟩,⟨Z940,Z2205,Z3542,Z940⟩,⟨Z1201,Z2450,Z3828,Z1201⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1370 92),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z345,Z1867,(R u62 Z2767 62),Z3994⟩,⟨Z671,Z2059,(R u63 (R u62 Z3267 62) 63),Z4115⟩,⟨Z1023,Z2252,Z3639,Z1023⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1668 1) 34),Z2624,Z3900⟩,⟨(R u1 Z421 1),(R u98 Z1938 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4012⟩,⟨Z792,(R (R Z2112 u97 97) u109 109),Z3343,Z4133⟩,⟨Z1076,Z2329,Z3718,Z1076⟩⟩,⟨⟨(R u65 Z233 65),Z1765,Z2665,(R Z3922 u76 76)⟩,⟨Z492,Z1991,(R Z2962 u123 123),Z4036⟩,⟨(R u82 Z909 82),Z2170,Z3496,Z4150⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2376 u109 109) u126 126),Z3765,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z307,(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z558,Z2031,(R (R Z3096 u28 28) u59 59),Z4091⟩,⟨Z952,(R (R Z2219 u111 111) u123 123),Z3569,Z952⟩,⟨(R u29 Z1242 29),Z2460,Z3833,(R u29 Z1242 29)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 (R u92 Z1427 92) 96),(R u98 (R u82 Z2577 82) 98),Z3877⟩,⟨Z357,Z1881,Z2783,(R Z3998 u109 109)⟩,⟨(R u94 Z705 94),Z2065,Z3317,Z4119⟩,⟨(R u29 Z1037 29),Z2261,Z3661,(R u29 Z1037 29)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨(R u65 Z434 65),(R u98 Z1948 98),Z2920,Z4020⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2119 34),Z3432,Z4137⟩,⟨(R u18 Z1089 18),Z2333,Z3733,(R u18 Z1089 18)⟩⟩,⟨⟨Z249,Z1780,Z2681,(R (R Z3930 u76 76) u109 109)⟩,⟨Z516,(R (R Z2009 u111 111) u119 119),(R u62 Z2972 62),Z4041⟩,⟨Z922,Z2179,Z3506,Z4156⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u63 Z2385 63),Z3787,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1828 98),(R u125 Z2731 125),Z3953⟩,⟨(R Z588 u28 28),Z2042,(R u127 (R u125 Z3161 125) 127),Z4099⟩,⟨Z964,Z2224,Z3577,Z964⟩,⟨Z1259,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3847,Z1259⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
