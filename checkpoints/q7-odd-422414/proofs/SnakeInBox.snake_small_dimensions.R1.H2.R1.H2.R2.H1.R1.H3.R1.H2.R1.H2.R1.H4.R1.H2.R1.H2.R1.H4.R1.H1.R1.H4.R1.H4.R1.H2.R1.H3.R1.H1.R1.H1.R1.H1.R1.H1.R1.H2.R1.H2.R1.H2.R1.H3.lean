import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62127843434513) (lf 15369764960) (lf 9518817198302440800262)) (node (lf 1253401) (lf 193520556703776) (lf 1253401) (lf 1253401)) (node (lf 127005875314855) (lf 1693419988130267192) (lf 127005875314855) (lf 127005875314855)) (node (lf 101167352037526) (lf 10940022812) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 900812294652559497) (lf 1810645) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 120409073868939) (lf 66528037642343) (lf 120409073868939) (lf 120409073868939)) (node (lf 102815948431499) (lf 3244303) (lf 102815948431499) (lf 102815948431499)) (node (lf 103916399648923) (lf 15436333158) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 87420906365063) (lf 16711950537) (lf 87420906365063) (lf 87420906365063)) (node (lf 53328528777233) (lf 1974507) (lf 53328528777233) (lf 53328528777233)) (node (lf 11745419407) (lf 3539297) (lf 11745419407) (lf 11745419407)) (node (lf 1679561) (lf 1425475) (lf 1679561) (lf 1679561))) (node (node (lf 7748434236364146507923) (lf 15101305051) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1859747) (lf 1666395090623021106) (lf 1859747) (lf 1859747)) (node (lf 133602945163411) (lf 3424633) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033081278475) (lf 15436529766) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 1204363) (lf 1728595) (lf 1204363) (lf 1204363)) (node (lf 1269787) (lf 1053968771944571042) (lf 1269787) (lf 1269787)) (node (lf 8486285992611741450374) (lf 136905574121656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8120639513) (lf 15369207836) (lf 8120639513) (lf 8120639513))) (node (node (lf 11476787339) (lf 1728711) (lf 11476787339) (lf 11476787339)) (node (lf 121506840682651) (lf 1630362445917470794) (lf 121506840682651) (lf 121506840682651)) (node (lf 8633859947400709554314) (lf 3522881) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103366643826858) (lf 16644292728) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 96217938911371) (lf 1558296054712647706) (lf 96217938911371) (lf 96217938911371)) (node (lf 6509830161) (lf 1925295) (lf 6509830161) (lf 6509830161)) (node (lf 97318524526737) (lf 3457387) (lf 97318524526737) (lf 97318524526737)) (node (lf 125358554317000) (lf 1425509) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 100615582834835) (lf 121510733389981) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482915) (lf 134156727894194) (lf 1482915) (lf 1482915)) (node (lf 12416622771) (lf 10604380176) (lf 12416622771) (lf 12416622771)) (node (lf 1679437) (lf 16644489336) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1105927) (lf 16309199059) (lf 1105927) (lf 1105927)) (node (lf 120407194837147) (lf 1908965) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416589993) (lf 16376496316) (lf 12416589993) (lf 12416589993)) (node (lf 136901614297257) (lf 1491102) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 7453250302387237781643) (lf 2040021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 88521357615247) (lf 15772442795) (lf 88521357615247) (lf 88521357615247)) (node (lf 15906218155) (lf 3440975) (lf 15906218155) (lf 15906218155)) (node (lf 1548349) (lf 1523875) (lf 1548349) (lf 1548349))) (node (node (lf 113811198828687) (lf 121510733373595) (lf 113811198828687) (lf 113811198828687)) (node (lf 88521357598865) (lf 1080992568866095278) (lf 88521357598865) (lf 88521357598865)) (node (lf 1080961228892078224) (lf 3482023) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 13893165191) (lf 16107552880) (lf 13893165191) (lf 13893165191))) (node (node (lf 12282175639) (lf 15101304989) (lf 12282175639) (lf 12282175639)) (node (lf 1482925) (lf 16712114419) (lf 1482925) (lf 1482925)) (node (lf 12416622741) (lf 12483428368) (lf 12416622741) (lf 12416622741)) (node (lf 1695823) (lf 1876154) (lf 1695823) (lf 1695823)))) (node (node (node (lf 11208417415) (lf 1089990970819895442) (lf 11208417415) (lf 11208417415)) (node (lf 120407194820755) (lf 1612345848116297798) (lf 120407194820755) (lf 120407194820755)) (node (lf 8560118009301034123400) (lf 3162371) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1116994424628740248) (lf 14631026778) (lf 1116994424628740248) (lf 1116994424628740248))) (node (node (lf 1171471) (lf 2040009) (lf 1171471) (lf 1171471)) (node (lf 87421510402190) (lf 15906726093) (lf 87421510402190) (lf 87421510402190)) (node (lf 11879702699) (lf 3440993) (lf 11879702699) (lf 11879702699)) (node (lf 851282596235411612) (lf 15704809578) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 12013723795) (lf 1810525) (lf 12013723795) (lf 12013723795)) (node (lf 352291) (lf 1657386792527724592) (lf 352291) (lf 352291)) (node (lf 133602945179827) (lf 3473779) (lf 133602945179827) (lf 133602945179827)) (node (lf 1908937) (lf 13825917006) (lf 1908937) (lf 1908937))) (node (node (lf 100615985488007) (lf 1843297) (lf 100615985488007) (lf 100615985488007)) (node (lf 1368103) (lf 16712114357) (lf 1368103) (lf 1368103)) (node (lf 101717107957911) (lf 11678187544) (lf 101717107957911) (lf 101717107957911)) (node (lf 1504245711217672206) (lf 16241868914) (lf 1504245711217672206) (lf 1504245711217672206))))) (node (node (node (node (lf 1138823) (lf 62128917192777) (lf 15705350250) (lf 1138823)) (node (lf 101715631349911) (lf 15101304993) (lf 101715631349911) (lf 101715631349911)) (node (lf 100617059360903) (lf 206716307046456) (lf 100617059360903) (lf 100617059360903)) (node (lf 100617260679318) (lf 11678220316) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1138699) (lf 2007253) (lf 1138699) (lf 1138699)) (node (lf 8043492070650799079562) (lf 62129454243913) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 129205167038635) (lf 3178789) (lf 129205167038635) (lf 129205167038635)) (node (lf 103916399583387) (lf 15704768618) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 96216999387271) (lf 15101141145) (lf 96216999387271) (lf 96216999387271)) (node (lf 6509830173) (lf 1974503) (lf 6509830173) (lf 6509830173)) (node (lf 792729753094504590) (lf 3359079) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1745097) (lf 13825851470) (lf 1745097) (lf 1745097))) (node (node (lf 954862087250813074) (lf 14832853205) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 10773348927599370633250) (lf 134706483585203) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 133603213598867) (lf 3449251) (lf 133603213598867) (lf 133603213598867)) (node (lf 99739700883462732043010058) (lf 15704965226) (lf 99739700883462732043010058) (lf 99739700883462732043010058)))) (node (node (node (lf 1335435) (lf 63228026200147) (lf 1335435) (lf 1335435)) (node (lf 87421711769747) (lf 1089997568963535010) (lf 87421711769747) (lf 87421711769747)) (node (lf 1384489) (lf 16443482301) (lf 1384489) (lf 1384489)) (node (lf 101717107974297) (lf 1294371) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13624270987) (lf 1728663) (lf 13624270987) (lf 13624270987)) (node (lf 121508719763613) (lf 1630362445917470762) (lf 121508719763613) (lf 121508719763613)) (node (lf 8633913990596238000266) (lf 3178821) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103366643826842) (lf 1425443) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 113810124955787) (lf 1558296054712582170) (lf 113810124955787) (lf 113810124955787)) (node (lf 88521357631641) (lf 1892559) (lf 88521357631641) (lf 88521357631641)) (node (lf 132503030849709) (lf 3375473) (lf 132503030849709) (lf 132503030849709)) (node (lf 1630279) (lf 1876142) (lf 1630279) (lf 1630279))) (node (node (lf 87421443301511) (lf 14832853149) (lf 87421443301511) (lf 87421443301511)) (node (lf 1417385) (lf 134156727763122) (lf 1417385) (lf 1417385)) (node (lf 12685058227) (lf 10939924496) (lf 12685058227) (lf 12685058227)) (node (lf 15906480331) (lf 13825949774) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 10134610055) (lf 16309248211) (lf 10134610055) (lf 10134610055)) (node (lf 102814874558611) (lf 1941733) (lf 102814874558611) (lf 102814874558611)) (node (lf 11879653513) (lf 16376365244) (lf 11879653513) (lf 11879653513)) (node (lf 136901614297241) (lf 1523870) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 774704907479523466) (lf 1745049) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 87971601793174) (lf 1062978719843958954) (lf 87971601793174) (lf 87971601793174)) (node (lf 12685025453) (lf 3359067) (lf 12685025453) (lf 12685025453)) (node (lf 12685107381) (lf 13825761358) (lf 12685107381) (lf 12685107381))) (node (node (lf 7600842263877932630150) (lf 120960977617050) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 123705863954585) (lf 1974385) (lf 123705863954585) (lf 123705863954585)) (node (lf 1466419) (lf 3506545) (lf 1466419) (lf 1466419)) (node (lf 15503777927) (lf 16241770610) (lf 15503777927) (lf 15503777927))) (node (node (lf 100615985488019) (lf 14832803997) (lf 100615985488019) (lf 100615985488019)) (node (lf 1876141) (lf 136905641320661) (lf 1876141) (lf 1876141)) (node (lf 16443187381) (lf 128652524994576) (lf 16443187381) (lf 16443187381)) (node (lf 1504246261309063238) (lf 15436562534) (lf 1504246261309063238) (lf 1504246261309063238)))) (node (node (node (lf 13356032135) (lf 1745107) (lf 13356032135) (lf 13356032135)) (node (lf 102815008776331) (lf 1612345848116297766) (lf 102815008776331) (lf 102815008776331)) (node (lf 1400875) (lf 3227907) (lf 1400875) (lf 1400875)) (node (lf 1116994424628641944) (lf 15033679968) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 1215980696489771014) (lf 1646745) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1318945) (lf 16175177933) (lf 1318945) (lf 1318945)) (node (lf 96218744414351) (lf 3473761) (lf 96218744414351) (lf 96218744414351)) (node (lf 1441184869865881632) (lf 16107462768) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 12013756563) (lf 53332555816989) (lf 12013756563) (lf 12013756563)) (node (lf 1368227) (lf 1657386792259289136) (lf 1368227) (lf 1368227)) (node (lf 133603213615283) (lf 3506547) (lf 133603213615283) (lf 133603213615283)) (node (lf 1663051) (lf 14631223386) (lf 1663051) (lf 1663051))) (node (node (lf 10671546503) (lf 193520556802128) (lf 10671546503) (lf 10671546503)) (node (lf 100617059377319) (lf 9150688575524852891828) (lf 100617059377319) (lf 100617059377319)) (node (lf 100617327796375) (lf 12215058456) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750412361) (lf 16644522104) (lf 53331750412361) (lf 53331750412361))))) (node (node (node (node (lf 1204359) (lf 62128917192721) (lf 16108003440) (lf 1204359)) (node (lf 12416458905) (lf 15101206689) (lf 12416458905) (lf 12416458905)) (node (lf 127005875364007) (lf 16712114409) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515577) (lf 12215091228) (lf 1515577) (lf 1515577))) (node (node (lf 5033517067) (lf 1745045) (lf 5033517067) (lf 5033517067)) (node (lf 8043618171440365453450) (lf 9150666052579048063176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816082649227) (lf 3162411) (lf 102816082649227) (lf 102816082649227)) (node (lf 102816351084699) (lf 16107421808) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 96217938927759) (lf 1117015867118911640) (lf 96217938927759) (lf 96217938927759)) (node (lf 53328528744465) (lf 1974447) (lf 53328528744465) (lf 53328528744465)) (node (lf 1450033) (lf 3424615) (lf 1450033) (lf 1450033)) (node (lf 1745101) (lf 14631157850) (lf 1745101) (lf 1745101))) (node (node (lf 954862087519273109) (lf 121510733455517) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1384611) (lf 133605898215603) (lf 1384611) (lf 1384611)) (node (lf 8929043885775664726162) (lf 3187075) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 129207314784459) (lf 16107618416) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 1335443) (lf 63228026183699) (lf 1335443) (lf 1335443)) (node (lf 87421711769739) (lf 1089999767986790562) (lf 87421711769739) (lf 87421711769739)) (node (lf 12416524455) (lf 15906611389) (lf 12416524455) (lf 12416524455)) (node (lf 136901614297269) (lf 1335454) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 11476885643) (lf 14094483606) (lf 11476885643) (lf 11476885643)) (node (lf 8117414155484147122316) (lf 1630362445917274154) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 3162443) (lf 12684992683) (lf 12684992683)) (node (lf 103366643761306) (lf 1425571) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 96217938911367) (lf 1558295504352788506) (lf 96217938911367) (lf 96217938911367)) (node (lf 88521357631633) (lf 1892527) (lf 88521357631633) (lf 88521357631633)) (node (lf 97318524493969) (lf 3441009) (lf 97318524493969) (lf 97318524493969)) (node (lf 13490512007) (lf 15436464230) (lf 13490512007) (lf 13490512007))) (node (node (lf 100615985504407) (lf 15101305045) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482921) (lf 133605831098546) (lf 1482921) (lf 1482921)) (node (lf 16443154611) (lf 11678122000) (lf 16443154611) (lf 16443154611)) (node (lf 15906611405) (lf 14631256154) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 11208351879) (lf 14698569875) (lf 11208351879) (lf 11208351879)) (node (lf 102814874558603) (lf 2007269) (lf 102814874558603) (lf 102814874558603)) (node (lf 15637815465) (lf 15839494332) (lf 15637815465) (lf 15637815465)) (node (lf 833265998702641304) (lf 1294403) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 918828891648401546) (lf 1843401) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 87971601793166) (lf 1941613) (lf 87971601793166) (lf 87971601793166)) (node (lf 15906250925) (lf 3473755) (lf 15906250925) (lf 15906250925)) (node (lf 12685107373) (lf 14631067738) (lf 12685107373) (lf 12685107373))) (node (node (lf 1187857) (lf 120960977551514) (lf 1187857) (lf 1187857)) (node (lf 123705863954577) (lf 1657386792527921232) (lf 123705863954577) (lf 123705863954577)) (node (lf 102816619602099) (lf 3539313) (lf 102816619602099) (lf 102816619602099)) (node (lf 1035941177416278150) (lf 16644423800) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 10671546515) (lf 14832738461) (lf 10671546515) (lf 10671546515)) (node (lf 1876149) (lf 16443662517) (lf 1876149) (lf 1876149)) (node (lf 16443220149) (lf 10604445720) (lf 16443220149) (lf 16443220149)) (node (lf 1504246261309063182) (lf 15704997994) (lf 1504246261309063182) (lf 1504246261309063182)))) (node (node (node (lf 7305658333200028598407) (lf 14832804051) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 120407194820747) (lf 15504007367) (lf 120407194820747) (lf 120407194820747)) (node (lf 1342096881098178570) (lf 3482023) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1116994424494424216) (lf 1294437) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 87420906365067) (lf 2039961) (lf 87420906365067) (lf 87420906365067)) (node (lf 2214830105) (lf 15906480301) (lf 2214830105) (lf 2214830105)) (node (lf 11745452199) (lf 3490145) (lf 11745452199) (lf 11745452199)) (node (lf 614467) (lf 1491118) (lf 614467) (lf 614467))) (node (node (lf 14161240211) (lf 53332555767837) (lf 14161240211) (lf 14161240211)) (node (lf 1400995) (lf 1990771) (lf 1400995) (lf 1400995)) (node (lf 102816619585683) (lf 3252619) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033081294923) (lf 15033876576) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 12282224791) (lf 193520556802080) (lf 12282224791) (lf 12282224791)) (node (lf 96218610196615) (lf 2039929) (lf 96218610196615) (lf 96218610196615)) (node (lf 101167352135846) (lf 12483493912) (lf 101167352135846) (lf 101167352135846)) (node (lf 62128917192783) (lf 15369617486) (lf 62128917192783) (lf 62128917192783))))) (node (node (node (node (lf 1335431) (lf 8855446076609906933904) (lf 16242221170) (lf 1335431)) (node (lf 12416393353) (lf 63229100089443) (lf 12416393353) (lf 12416393353)) (node (lf 127005875298439) (lf 16712114361) (lf 127005875298439) (lf 127005875298439)) (node (lf 8120639541) (lf 12483526684) (lf 8120639541) (lf 8120639541))) (node (node (lf 10403045515) (lf 16443482325) (lf 10403045515) (lf 10403045515)) (node (lf 88521223397517) (lf 8855486620552901755048) (lf 88521223397517) (lf 88521223397517)) (node (lf 129205167055019) (lf 3375425) (lf 129205167055019) (lf 129205167055019)) (node (lf 846779546229620890) (lf 16241639538) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 113810124972175) (lf 1558296054712647754) (lf 113810124972175) (lf 113810124972175)) (node (lf 6509830169) (lf 1925351) (lf 6509830169) (lf 6509830169)) (node (lf 7583703057) (lf 3359083) (lf 7583703057) (lf 7583703057)) (node (lf 1876173) (lf 15033811040) (lf 1876173) (lf 1876173))) (node (node (lf 87421443301523) (lf 14832853197) (lf 87421443301523) (lf 87421443301523)) (node (lf 1417379) (lf 134156727894226) (lf 1417379) (lf 1417379)) (node (lf 8929061900174174208146) (lf 3383707) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1053962173398212746) (lf 16241836146) (lf 1053962173398212746) (lf 1053962173398212746)))) (node (node (node (lf 89070240874630) (lf 14698586323) (lf 89070240874630) (lf 89070240874630)) (node (lf 102815008792731) (lf 1876195) (lf 102815008792731) (lf 102815008792731)) (node (lf 15637749927) (lf 16376496348) (lf 15637749927) (lf 15637749927)) (node (lf 101717107875993) (lf 1425566) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 13624369291) (lf 1843413) (lf 13624369291) (lf 13624369291)) (node (lf 88521357615255) (lf 1630361895557480490) (lf 88521357615255) (lf 88521357615255)) (node (lf 11611234445) (lf 3359055) (lf 11611234445) (lf 11611234445)) (node (lf 102816283967642) (lf 1491107) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 113810124955783) (lf 121510733439131) (lf 113810124955783) (lf 113810124955783)) (node (lf 123705863954589) (lf 1695919) (lf 123705863954589) (lf 123705863954589)) (node (lf 132503030849705) (lf 3457393) (lf 132503030849705) (lf 132503030849705)) (node (lf 15503843527) (lf 15704899690) (lf 15503843527) (lf 15503843527))) (node (node (lf 10671562903) (lf 15101305037) (lf 10671562903) (lf 10671562903)) (node (lf 1876137) (lf 2007157) (lf 1876137) (lf 1876137)) (node (lf 12685090997) (lf 12214992912) (lf 12685090997) (lf 12685090997)) (node (lf 8707854109071898132620) (lf 15033909344) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 13355835527) (lf 16309182611) (lf 13355835527) (lf 13355835527)) (node (lf 102815008776339) (lf 1892455) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524425) (lf 134156258083004) (lf 12416524425) (lf 12416524425)) (node (lf 1116994424628740264) (lf 13825720398) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 918828892453732493) (lf 2040033) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 87971601760398) (lf 62129722712109) (lf 87971601760398) (lf 87971601760398)) (node (lf 15906349229) (lf 3375457) (lf 15906349229) (lf 15906349229)) (node (lf 12685107357) (lf 15033720928) (lf 12685107357) (lf 12685107357))) (node (node (lf 10403111059) (lf 120410617757850) (lf 10403111059) (lf 10403111059)) (node (lf 1008894837687255184) (lf 1657386792527921200) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 100617462112403) (lf 3359091) (lf 100617462112403) (lf 100617462112403)) (node (lf 1646791) (lf 1523894) (lf 1646791) (lf 1646791))) (node (node (lf 12282159251) (lf 8265136760400524181660) (lf 12282159251) (lf 12282159251)) (node (lf 1026919682631073954) (lf 16712114389) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 101717107957927) (lf 10939990040) (lf 101717107957927) (lf 101717107957927)) (node (lf 1504246261309030414) (lf 16107651184) (lf 1504246261309030414) (lf 1504246261309030414)))) (node (node (node (lf 92918464454791) (lf 16443416787) (lf 92918464454791) (lf 92918464454791)) (node (lf 120409073901723) (lf 1908841) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816082665643) (lf 3547567) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399648939) (lf 1876126) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 96216999387275) (lf 15101239449) (lf 96216999387275) (lf 96216999387275)) (node (lf 2214830097) (lf 8855504637150434525356) (lf 2214830097) (lf 2214830097)) (node (lf 11745452175) (lf 3514795) (lf 11745452175) (lf 11745452175)) (node (lf 11953940565911115726914) (lf 1523886) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 14161436819) (lf 123709890977997) (lf 14161436819) (lf 14161436819)) (node (lf 1466531) (lf 1666395641519816754) (lf 1466531) (lf 1466531)) (node (lf 133603213631667) (lf 3375481) (lf 133603213631667) (lf 133603213631667)) (node (lf 58829979639883) (lf 1876150) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 12282159239) (lf 1585320401323032608) (lf 12282159239) (lf 12282159239)) (node (lf 100616656707719) (lf 206716307144808) (lf 100616656707719) (lf 100616656707719)) (node (lf 101167352135830) (lf 10604478492) (lf 101167352135830) (lf 101167352135830)) (node (lf 53331750412305) (lf 15369715802) (lf 53331750412305) (lf 53331750412305))))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ca204c14706d9 0xd9c1a1440b83fa 0xc7e18f83288687 0xd32194c36306c1) (w 0x722206c36106c6 0xd8c19c440f8476 0xbfa19cc28106c2 0x4340bf42ff8542)) (q (w 0x10461b3834a86c3 0x3a209c1ef0391 0x2e20b1c0df02c6 0x4c4188441580fa) (w 0x1bc05b4417825a 0xef402883d88833 0xebc024800e8837 0xcfc19e441d877a))) (q (q (w 0xcce1b38332883f 0xed40074421866e 0xede1db800e876b 0x7221d8c3b1001d) (w 0x103a136c26f04da 0x6e418842338466 0x3cc07a8293052a 0xa4c14a830e8373)) (q (w 0xebe1d7800e881f 0xc42211c2670391 0x2d2212c293052a 0x19c05944278092) (w 0xa40d74429812e 0x36c06f81828857 0x26c04b83b4885b 0x12405c43b5813e)))) (q (q (q (w 0xeba218c09b085f 0xba2219c09b012e 0xd9c197443585e2 0x10e60fb8337086f) (w 0x3a198c3630661 0x10b40074363875a 0xece1d9800e875b 0x10b61d382870745)) (q (w 0x10ee147829505cd 0xc22084c0db0211 0x5fa21ec291052a 0xc741a7443f82ba) (w 0xd1e1b38346863b 0x6660cd80ed0331 0x6aa0cdc36706ad 0xc621a7c16902de))) (q (q (w 0x66c1af431986ca 0xa3c145435785be 0x1044197428b81c2 0x98e1318422865f) (w 0xc4a1afc22305f5 0xd441a4436785de 0xc3c0ba82fa8823 0x89c18a4423862a)) (q (w 0xcac1b2832c8883 0xd8a0f1c1bf03c6 0xf42196c04f00a2 0x89403244438812) (w 0x722030c06102e2 0xd840844065845e 0x6400d822c82e3 0x8bc11a81c8844b))))) (q (q (q (q (w 0x7460e8822c845f 0x60a1b0c0eb0339 0xddc007444582e2 0x418c832a86ef) (w 0xb2414441bf837e 0x3940074319859a 0xcae0af818281cb 0xa22223c15f035d)) (q (w 0x8141404289851e 0xcfe19f83528893 0x6fe0ee81e1037d 0x7760b682e305f5) (w 0x8fe121823f0391 0x90e1a483510669 0x5d60b681750351 0xcd615083390605))) (q (q (w 0x9f20e7c1cf0459 0x2da124c2490842 0xcfc19e433981a2 0xcfe0af82e8867b) (w 0x80e151820305a9 0xa8e12d81b70705 0xa6216ac42104fd 0xbc418742998542)) (q (w 0xd46183817e8693 0x912087c10f054d 0xa02225c22d00e2 0x28412b44398872) (w 0xe3c03e83bc8143 0xe3c04f83be84af 0xcc61988344889b 0x59a144c0e10511)))) (q (q (q (w 0xa5417d416781be 0xa36070828c85f7 0x4aa0b2c0df02c9 0x374094412b81ba) (w 0xafe14982be8253 0xa9a152c2910549 0x12c19642918522 0xcb614a835e854f)) (q (w 0x77218cc0e10631 0x36408e41dd852a 0x4760de81be81b3 0x38a000c31b0001) (w 0xd9419240e38646 0x61ae8000837b 0x3a06dc0db001d 0x38400740e981d2))) (q (q (w 0x37606e800e81c3 0x3a06fc0df001d 0xe3400740e781ce 0xc6e1dd800e837f) (w 0x3a191c381001d 0xdac00743258772 0x1e00380f6801f 0x3da005c00b01ed)) (q (w 0xa3c146400d801a 0xa36147831881ef 0x37a0eec21f03b9 0x4a210fc00b000e) (w 0x4b60d781ab025a 0x5fa18cc00900ba 0xf2c03243458456 0xc4c09b82be80cb)))))) (q (q (q (q (q (w 0x77c16583c286bb 0x34003836286bf 0x85c11643658016 0x74e0e9822c86d7) (w 0xd8a08ec20d0239 0x2da1c0c07900e6 0x34c20c438d8082 0xbdc1ae830e8773)) (q (w 0xeee00b822c86bb 0x7221b2c3cb06c9 0xba2139c27304ea 0x1fc0e942f585ea) (w 0x6b40b5816483a7 0x2540d64419835e 0x114602d817e889f 0x9b218cc05f0631))) (q (q (w 0x51c16d4453846a 0x57c0be44558402 0x11660da836488af 0x99613482650391) (w 0x60c0c0816902cd 0x8e411881c884d3 0xa2e163828a88b7 0x36607181bd01b1)) (q (w 0x192071c15d0305 0x472032c1c3038a 0x1084125411d8416 0xd4417441bd84fa) (w 0xd460af81aa8417 0x72222ec16f08b1 0x824116435d86ba 0x70e0e1827688bf)))) (q (q (q (w 0xbce10882f305cd 0x5c60af81710655 0xafa230c21b0431 0xcf416d4463838a) (w 0x6aa19ec2050892 0x1cc059446582c6 0x11a6120826c88cf 0xfa2235c1350621)) (q (w 0x2c1d7446d8312 0x8ba237c3df001a 0x96c124447183d6 0x11be003846e88e7) (w 0x91a23ac1b70359 0x11ba210c27d0842 0x16c0d443df87be 0x45c010446f835a))) (q (q (w 0x98c1294087810e 0x94e1778310822f 0x45e11681d7022d 0x37a23bc46103a1) (w 0x75c0ea447980b2 0x106223ec22d08f7 0x4140c04419824a 0x120603a80b288ff)) (q (w 0xc4c18881ed04ed 0xa22241c2e90342 0xc4a242c2c30582 0x11ea0b5c16b02da) (w 0xa9223dc22d002e 0x1e423c42a583b2 0xc52243c18102fa 0xbc419f4489857a))))) (q (q (q (q (w 0x123610082da8917 0x7960f2825f04a9 0x97e12d82d50495 0xfc400580070761) (w 0x1ac02680b685ab 0x12460ef825e891f 0x862249c09b0359 0x6fa127c24f043a)) (q (w 0x12561cf80070016 0x12520fac32f03e9 0xc02197c39f001a 0x11ec0a1435786ae) (w 0xc441898135049e 0x125e1778356892b 0x5dc1d3842d092a 0x6b40a9815f02f2))) (q (q (w 0xa840da81a908de 0xb3416283a1074a 0xcbc08f82c9059e 0xe3c0c283930752) (w 0xe440c781930316 0x77c0ff825e892b 0x126e04280b68933 0x42600a80510211)) (q (w 0x592060c0c10931 0x5960d4831105e2 0xe3224ec16f0351 0x110417d438d81a2) (w 0x7b416282be8883 0x105c18983110252 0xafc1628128882f 0x71411383150262)))) (q (q (q (w 0x214059449f882e 0x48c18c4085892a 0x107405a4319835e 0x1b403580670106) (w 0x1272033c495010a 0x824124408382d2 0x127616783d8810b 0x22409383e30932)) (q (w 0x1ac1c6836f0176 0xef424780d307ba 0xf6c04783850866 0x19c24a83d7013e) (w 0x128404183d68943 0x44408681428947 0x6c415a8164894b 0xc7c18e81bb05b2))) (q (q (w 0x81413f83410676 0x65c16283e5028e 0x96c25084a3094a 0x2ec069836f07ba) (w 0xf6c1c2848f071a 0x25c047806b009a 0xef41eb8433013e 0x1ae0338495030a)) (q (w 0xcac0b2c4410621 0xbbc18b419780da 0xca413f830104b2 0xb6c1a9834d083e) (w 0xdc41f782a1040a 0x65c1fd83f707e6 0x52424780bb01a6 0xb340a28133026a))))))) (q (q (q (q (q (q (w 0x61408182c50286 0x1ac0c9818b092a 0xe1c24c83ec832f 0xc061fa83eb06e2) (w 0xc5e044809b013a 0x22404b80990601 0xec424c83b48603 0x3c19283b30646)) (q (w 0xc0604483170602 0xfbc04d8097076d 0x3440698301062f 0xb3c05b80bb0196) (w 0x1b403381970592 0x11ea065c49500d6 0x144035806d020a 0x16c02e8183092a))) (q (q (w 0x19c065806b00da 0x13402480e7092a 0xc42065c4950196 0xbec11f845d057a) (w 0x11ea032c0f300ca 0x96c042819783a6 0xcac05f8065078e 0x13c020801506da)) (q (w 0x1b40c7818b0112 0x11341e2806b0326 0xe0c04b809b06c6 0x19c24a83bf011e) (w 0x1b424d40658196 0x19424a806b010b 0x25c1f8800c80cb 0x64e02683ac8197)))) (q (q (q (w 0xb5404d806d010a 0xd940c5818f0196 0x63c0c5806700ca 0x126a032c49500d6) (w 0x69406e8183002a 0x32e036802d012e 0x2120e9c04d0109 0xeb402d81830276)) (q (w 0xb406583bf03a6 0x19c035806d00ca 0x8dc0ce4065892a 0xb3c0ea406781ae) (w 0x75c02d8183020a 0x1f41d6805d045a 0x414029405b877e 0x73c084405388f6))) (q (q (w 0x5cc14682e880d7 0x86418b80d500ce 0xe1c1f6821b08e6 0x224032847d0412) (w 0x2ec04e808d0012 0x1f402d8027016e 0x5dc1df8105021a 0x11aa046c3bf059e)) (q (w 0x11f417182d50266 0x12940a182cd059e 0x60c1348169077e 0x24013802d011a) (w 0x60a02dc07d00b6 0x14423d805f0282 0x105403e8049075a 0x7fc21c405b80b6))))) (q (q (q (q (w 0x16e166805a811b 0xefa084c2050669 0x5a40c1405b80b6 0x1941df819d0206) (w 0x50c164812a839f 0x44408683bf009a 0x4220e9c00301d6 0xf341e383d1018a)) (q (w 0x3161ea837906da 0x16c0e9807d039d 0x7411c80868213 0x4c41038412810f) (w 0xbcc09581e701e6 0xb14164828d059e 0x79c209412b8286 0x4d4164828d05e6))) (q (q (w 0x4ac0a8820701e6 0x2a404880a7039a 0x2e400180d7010e 0xb9a043c04d016e) (w 0x3340434091860e 0x24410980a5019e 0x2dc16282cf051a 0x40c02682690172)) (q (w 0x140e98109077e 0x19403e805b0006 0xb34167847c80b7 0x8b40e5808c810f) (w 0x2460ef81f2811b 0x10ca02dc05b07ad 0x29605b80b500f6 0x25c24040a780b6)))) (q (q (q (w 0x114024800e8153 0x1f4053400f809a 0x16c054800f016e 0x5a40b781a6814f) (w 0x494084c4a5032a 0x1ec03e80af075e 0x3c053805b00ca 0x4c623082248257)) (q (w 0x97a0a8c1fd0921 0x49c20b41a783fa 0x26c0b9816f0106 0x16c007812b0172) (w 0x77c0d383dc839b 0xf6c1f183e501aa 0xb141b783d9070a 0x65425282cf024e))) (q (q (w 0x22405d8065039a 0x4ac05c808f013e 0x49e053805b001e 0x100c1b98149043d) (w 0x10140a88400834f 0x87c1fe83ff0712 0x19c05d80d50292 0xb1416482cf034e)) (q (w 0x5a40d284a50286 0x49c1d681030306 0x22404d809f011e 0x194007812b0172) (w 0x6ba053c0a700b6 0xdbc0ae81830276 0x25c03a80b9008a 0x2e2053c05b014e)))))) (q (q (q (q (q (w 0x2e2093c07b009a 0x49c06e8075027e 0x4ee02d81250257 0x10ca0a8c07d0759) (w 0x6620d3c097075a 0x60a0e6c065046e 0x69c0e681cf8206 0x29c02a806501ae)) (q (w 0x4ec0d280af024a 0x23c09540af80b6 0x2be02d8125015e 0x294095c04d0839) (w 0x64c05b40a58152 0x2a4052813b80fa 0x2be02d8125015e 0x1f409d809b0165))) (q (q (w 0x4ee02d80a9014a 0x26c02484150211 0x129404181948213 0x19402d80af0256) (w 0x129404780668257 0xeb402681270106 0x29c02a812b00fa 0x16c057813b0212)) (q (w 0x2341ee412b80ca 0x38a046c0390836 0x2320c9c00500a6 0x1540c98199046e) (w 0x4ec08480bb014e 0x25c05c8051015e 0x194095807500b6 0x23602f81ae80a3)))) (q (q (q (w 0x2bc095809700a2 0xa8c124405180b6 0x2ec11b83c5078e 0x5411280b70412) (w 0x26c04f8097075a 0x6bc0d4819d0112 0x16c08681770106 0x1441de807d00ca)) (q (w 0x2be0db80d6814f 0x16c071832b08c1 0x42602883bd00fa 0x60c0b4819108b1) (w 0x11c4211412b877a 0x674077826104aa 0x6840b4832b0256 0x4ae1de80650306))) (q (q (w 0x1f401e80410759 0x83c09580ae8083 0x2e402080b30212 0x1f407181830342) (w 0x1441de805b00ca 0xc9c21b81f8815f 0xf141e181bb06be 0xb0c1638443079e)) (q (w 0xac02580a103aa 0x72c0eb8017075a 0xe402080af045a 0x68405980b90176) (w 0x16c07181850362 0x1441de807d0306 0x13c23081968143 0x2c40d6404f875a))))) (q (q (q (q (w 0x2be02d80a70142 0x2cc04d809f009d 0x29c071832b015e 0x16c02883bd00fa) (w 0xa0c1968312809f 0xcac02780b7046e 0x1f40c1816900b6 0x29c0508051077a)) (q (w 0xc8401d81f6809f 0x78408e800103f6 0xcdc21b83330496 0x11cc12d820d04fa) (w 0xf4c1e18383078e 0xf241e083ab078a 0x4411681d10396 0xeb406b805508c2))) (q (q (w 0x22404d809f011e 0xcac05b84150176 0x194053805b01c6 0x13c02883bd00fa) (w 0x4604f81ac8003 0x8b400b84930759 0x284000801108c2 0x16c053832b01c6)) (q (w 0x602883bd00fa 0x5e01480170759 0x6941d682250305 0x8b400b84150136) (w 0x334029401780fa 0x18405c810d00d6 0x25c054815d01c6 0x1f400b80050012)))) (q (q (q (w 0xc641a78364802f 0x38c08683bd02ba 0x400b807d012e 0x19402d8051077a) (w 0x4bc13280ac8077 0xd94033823901e6 0x2b2027c065033a 0x9140e0803504d6)) (q (w 0x7941174035819e 0x644094803501ae 0x18c02780eb01de 0x60c050821902d2) (w 0xeb400a821b0656 0x2cc05c80290082 0xef4000801700fa 0xec032805b00a2))) (q (q (w 0x4a415882e8806b 0x1940ce80f102e6 0xd940918288809f 0x864027818d0416) (w 0x60c083810d0436 0x26c04f81a5075a 0x400b803b006a 0x16c03283bd00fa)) (q (w 0x4e4041400180a2 0xd60f682be802f 0xc4a01dc0a50779 0xe4201ac311006a) (w 0x10c0a1403b8076 0xcba027c14d01fa 0x6a2028c14f0296 0x7640874053836a)))))))) (q (q (q (q (q (q (q (w 0x7f413f40558612 0x18615082d680b7 0xc22031c2c5071d 0xe82033c2f902de) (w 0x9b41ae406b885a 0x28610b82ec8107 0x6fa02fc05f02cd 0x25c1d640a580ee)) (q (w 0x29e03e84150136 0x11e2054c073087d 0x2b60d581ad024a 0x87a02ec05d049d) (w 0x1fc0e740af801a 0x15621e8054819b 0x1062067c013032d 0x4c1dd40e38012))) (q (q (w 0x43e08182688213 0x60208ec00102fd 0x8ac173412b8026 0x1cc2288466825f) (w 0x52e03680b28277 0x53e243810301b5 0xea20b3c25b0379 0x1c41ba41738542)) (q (w 0x65e03e847e8327 0x5fa0d3c0490829 0x5dc0d441bd80e2 0x73e01381cd8286) (w 0x1c005800d01c1 0x55405741d1851e 0x3600680da83a7 0x11bc0d6802f0145)))) (q (q (q (w 0x75614582b2805f 0x6a20f0c07f0301 0x1dc0bf41e582be 0x115c00c817e83e7) (w 0x74c0bf41f782be 0x660f0801901fe 0xe3a07fc2370735 0x9c0df405180a2)) (q (w 0x60c0d7801300ae 0x94c16f41f98726 0x20a0fdc34b0336 0x9ec1cd824104de) (w 0xbbc16f835b083e 0xc5418883a904b2 0xe941cf82db0542 0x7ec041c3a3050e))) (q (q (w 0xe5c0a982870402 0xb3c0d483a30742 0x4d40a282c9059a 0xda40788051074a) (w 0xe440f283a70292 0x1461c98133023e 0x33c0df4133871e 0xa6a067c1f1004e)) (q (w 0x73407c805502e6 0xbbc10480cf0286 0x10b40a982df05c2 0xb240d481ad08de) (w 0x7941d3829705a6 0xd0c0cd81330726 0xe4c1c7811f0722 0x7e40a98082819f))))) (q (q (q (q (w 0xad4169813f0282 0xb2424583a705b2 0xea41c7828d0722 0x8040a382db0542) (w 0x17418940838726 0x7e40a1405d83ba 0x15c06681be81f3 0x60a099c18300af)) (q (w 0xe4c1c781a9027a 0x5ce0da832e8283 0x33c1a5416f82de 0x6fc02183690106) (w 0x1441d281cd039e 0xe5c0d683a1058a 0x74c167811f059a 0x5bc1c7839f02ba))) (q (q (w 0x49402b40438726 0x10c0d481ab0282 0x10e1c9838f02de 0x4341c981330355) (w 0x105a028c043071e 0x57c1d3842d092e 0xe4c092805102a6 0xe8415082c9030a)) (q (w 0xe940c883a9059a 0x146021838f058a 0xafc1ab81ed06cd 0x5941d3842d02a6) (w 0xe4c02881e50352 0xb2407580ed030a 0xea416683a10542 0xe3c16283a50322)))) (q (q (q (w 0x86423d40518086 0xc340e281eb04aa 0x16c1cd4057857e 0x8641ad8261083e) (w 0x11ec104821d05c2 0xbbc02b830f04b2 0xe9c21680bd06ae 0x5740bc81a106fe)) (q (w 0x50c0db815302be 0xdd40c2839301f2 0x44408680eb00ca 0xa8416783970592) (w 0x6441d482cd0742 0x10c1c782c5074a 0x334052405780a2 0x4940cf81830107))) (q (q (w 0x4341c7805100ae 0xbea021c3930086 0x14601a816508c6 0xba021c0430721) (w 0xb341c7402f84a2 0xb2c03582de80af 0x77c19b83970336 0x7541d1816704fa)) (q (w 0x7b4061831105de 0x7241bf802f0732 0xe9c1cf827304c6 0x96404481a902a6) (w 0x8841c981ad03ca 0xe6a017c2390722 0xbe1cf802f08d2 0x7f412d825d03c5)))))) (q (q (q (q (q (w 0xaac140827d004a 0x104420f82030552 0xb7c1ac835b063a 0xae41d283a3085a) (w 0x8e40e481e90576 0xe741ca839f0186 0xbbc0d48153074e 0xc5415a831305ee)) (q (w 0xe440f283a1005e 0x9607f837f0726 0xe4c1cf82bd0031 0x4aa00cc3910086) (w 0xe7c22d406b802a 0x6b404a81bf0032 0xbc18a802508de 0x3fa00cc0570726))) (q (q (w 0xd4c012c41f0892 0xda40a380bf091a 0x4c1cb81bf007e 0xa7c08a8143059e) (w 0x18c1d281b706fe 0x3ec0be818100b2 0x6cc0da832f071e 0x10c1c883930032)) (q (w 0xb7c012835a8027 0x961b4842d017e 0xbe1d3803f0592 0x50c164814d0049) (w 0x6dc1bf81bf005e 0x115c1d38063074a 0x5f40a9818100b2 0x6d4197838f01f6)))) (q (q (q (w 0x15c1d083930366 0x10c009830905de 0xe42009c0190722 0x3ec009804303c2) (w 0x6cc0da838f065e 0x4e1c883930032 0x7ca00cc07f037d 0x10c0f9402582ba)) (q (w 0xbe1c9839102ba 0xe3c07d81b302e5 0xe44021839302fa 0x50c01f836880af) (w 0x7d202cc145028e 0xfc1b4848d0402 0xadc06c40398072 0x6ec15782a9030e))) (q (q (w 0xd541a5831f068e 0x5341b480bf091a 0xe741c580390286 0x8c08580130752) (w 0x3ec02c82cf072e 0x99c12a40238722 0x50c018814d006e 0x6ec0c481928063)) (q (w 0x2fc2468355063e 0xe64018803f06d2 0x10b401181db03be 0xe5c02c82c90746) (w 0xe4407d837f059e 0x4c1d483a10542 0x10c0c0802f0032 0xe94166839101f6))))) (q (q (q (q (w 0x6dc0da81d3058a 0xe440af81b1073e 0x661c980570342 0xe3a011c06b037d) (w 0x4d40b240198032 0xb241c7403180a2 0x10c0138022806f 0x5ec23e40238722)) (q (w 0xc402e81430206 0x55401782cf0046 0xb340d4803705a6 0xe440f281ad071e) (w 0x4e00c83930026 0x4e00980630749 0x10c0ae808302fd 0x4c1c981250722))) (q (q (w 0x6fc08181e08033 0x4941c880430032 0x4e0098393071e 0x5fc0c0810103a5) (w 0x6340c881d08033 0xbe0d981aa8047 0xbd2018c213022d 0x48c0f2403782b6)) (q (w 0xfe0af82ea8073 0xeb2021c0f106c1 0x11405a40578056 0x176178831280b3) (w 0x113a04ac1d90521 0x11b41bd40a5824a 0x2fe06d817c817b 0xbe00581d3005d)))) (q (q (q (w 0x2fa067c16d015d 0x6d401c40bf81be 0x62c0ac81bc8073 0x8b400d847c81b3) (w 0x1fc070401b8302 0x72c22f40ed80ee 0x2c003800c81f3 0x36178812e8017)) (q (w 0x3fe11681d70489 0x121a02ac2f100a9 0xeb2085c0bf020e 0x10ec018406b80d6) (w 0x472018c213013a 0x12741de410d80fa 0x20e03e80828223 0x2c404f8131014d))) (q (q (w 0x42623081088163 0x6a08ac2a10679 0x1aa00dc17f00be 0x2cc05b80270276) (w 0x103417f402780fa 0x4541f7405f80c2 0x1861fb83f306e2 0x53c0818049014d)) (q (w 0x434000815d0302 0x4013406b80fa 0x4560b081f2804f 0x1dc175822301fd) (w 0x31208bc21702c2 0x3161bc82790312 0xdf2007c0c9001d 0x1ac009411d818e))))))) (q (q (q (q (q (q (w 0x57403b84448247 0x2a4218831a80ef 0x2a6032801300da 0x2ec036800f016d) (w 0x4ae0688428801f 0xce2097c0710759 0x51c0304131808a 0x11c053406186e2)) (q (w 0x31419a81fd0786 0xe3c1bc80c70312 0xcf41b64047879a 0x26c0a540c58812) (w 0xe3c09580d106c6 0xdb406480c4818f 0xf341508047018e 0x3160af810c808f))) (q (q (w 0x31e0d681b5005d 0x6dc022c04501ad 0x25c0d580b90166 0x11e09180468193) (w 0xcd40fe82cf07d5 0x3461f9837d0312 0x344036813100c1 0x11c00983bf04f2)) (q (w 0x3c045838680c3 0x2ec08e80c30296 0x11c1df801300c2 0x35c0a68142801f) (w 0x2d406381b702f6 0x26c02480ad035e 0x1014039831b024a 0xc6c0ae80c8808f)))) (q (q (q (w 0x4c05480470862 0x9e400783f707a2 0x31c090802e801f 0xa423a80d6805f) (w 0xf605c80b3007a 0xdda023c09902a1 0x3740d74049825e 0x3a4040819c80c3)) (q (w 0x12602480bf01ca 0xea2036c00f07a9 0xfec036800f00d6 0x118423d400f801e) (w 0x69c03e804b02e2 0x12e0098009082a 0x11f2036c2c5001d 0x1dc024407388c2))) (q (q (w 0xefc00782c50096 0xefa025c00f058a 0x5741b1406d80da 0x99c1194081825a) (w 0x105401e802b04aa 0xb041e5808104ae 0x3c0258279071e 0xb141df800f058a)) (q (w 0x26c031402b801e 0xf6015800f0092 0x3c01e809700c5 0xb141df400f8056) (w 0x3e007806c8057 0x105201ec09d008d 0x11da008c0110052 0x140844029800a))))) (q (q (q (q (w 0x12e0b080a0808f 0x15a031c4a50339 0x11f405c8255042a 0xdaa01ec07d007a) (w 0x15e07b80e101da 0x29c0af809b0855 0x3bc0ca843c80db 0x11541f2408181ea)) (q (w 0xefa045c3d906de 0x7040e14099859a 0x29e0dc84528143 0x1b603e806d0759) (w 0xcaa054c0a508c9 0x37203fc10700fe 0x7941a8802d0126 0x24c06e81a8815b))) (q (q (w 0x24e05280a902c6 0x57c011810102f9 0x2a60478126814b 0x2d610e8227007d) (w 0xea05fc27508b5 0x3e2063c3d70506 0x244123824500de 0x16c19b84370666)) (q (w 0x4441f281df03fa 0xec05d82c50442 0xf741ed83bd0722 0x96406380a107c6) (w 0xb241de403b87ae 0x24a01dc03b018f 0x6dc1de83910152 0x2e201dc3d70076)))) (q (q (q (w 0x120c00680b3008a 0x8dc1108289047a 0xf5c1de8391059a 0x116063803b05e2) (w 0x9d40db842508b5 0xee1eb803b008a 0x8840e582090895 0x10dc199840b048e)) (q (w 0xac1fb805b066e 0x30c1f581df04b2 0xe1c05380a107de 0x1161fa83ed0076) (w 0x62419a809907e5 0x7f411d837d023a 0xfbc1fd802b07ee 0xfac022827104e6))) (q (q (w 0xa54229404587e2 0xa3c229405b867e 0x11401d805b80b6 0x7dc06580428127) (w 0xb402481290146 0xcfc185835103ca 0x28e16284850096 0xb61a8802d03c9)) (q (w 0xb3403f806d071d 0x122053c03b008a 0xcfc066830b005a 0x57c053828905a2) (w 0x12601d80450146 0x12c02b829d08f9 0x2408b821700d2 0xec0498049000a)))))) (q (q (q (q (q (w 0x4a411980428013 0x109401680cd03ee 0x9d40db80ad03ca 0xec022815f0012) (w 0x10e16483be8013 0xec02d80458012 0x63c00381708093 0x91403880d9037a)) (q (w 0xb1c13b81c70592 0x2d40af80490142 0xec02280090072 0xd44047838e8093) (w 0x11402481b70592 0x1082004c03b0012 0x26414482e70412 0xbc412c83870186))) (q (q (w 0xfac1f683f503be 0x2fc004823707de 0x10e02183f10012 0x6cc0da80a503a1) (w 0x122c03f80e1005a 0xb6178803f042e 0xa2401c80230689 0x122c0af803f005a)) (q (w 0xec004804305e2 0xa6419880908013 0x26c01740238402 0x3c417c8034805b) (w 0xe60fe8334805f 0xee13781b50911 0x105201fc07d0025 0x4341df815d054e)))) (q (q (q (w 0xd8c06280288087 0x27c04b809b0702 0xa600983bf077a 0xf0c01480430779) (w 0x10e16780298026 0x444021806b07d5 0x602014c0130052 0x1160c88043807e)) (q (w 0xa2024c00500ed 0x26c008404b8182 0x3e17e800e8023 0x50a02bc0970161) (w 0xc3a02dc04d01fa 0xa5414984070012 0x1c60b580ae80d3 0x1de1be818907f5))) (q (q (w 0x1741a48137015d 0x7dc0b8405d886a 0x6000801280ff 0x23e01d80f3045d) (w 0xf4a048c005021d 0x65a049c3bf018a 0x35402c40998002 0xfe01f83d680b3)) (q (w 0x1052049c0930779 0x1f40248073008e 0xefc1de802903e2 0xf9a023c09305ba) (w 0xfe400983d300d6 0x14407d80448093 0xd40d4817503a6 0x40c082800e808b))))) (q (q (q (q (w 0x24e14a80ce80a3 0xfa2050c2ed0091 0x56402440a3888e 0x29e1738048814b) (w 0x862056c2e50091 0x84402440af85ba 0x2ce17180488163 0x38a05ac32b0091)) (q (w 0x120c02440bf85ba 0x30e21a80488183 0x6a01bc0370091 0x34024401b85ba) (w 0x15602a8048801b 0x15a018c0310091 0x454024405785ba 0x1ce16e8072818b))) (q (q (w 0x122004c0090091 0xb74230406d80da 0x17602e8048818f 0x24203fc07f0091) (w 0xb74022409185ba 0x1260518048808b 0x1a405980530015 0xb3c14680370182)) (q (w 0x3f405480b1027a 0x27c0028225018e 0xec1174053824e 0x14c01b80690016) (w 0x1407e8225018e 0x49c04f82cf051a 0x93412182ac8017 0xa41f183db03be)))) (q (q (q (w 0x7bc0a182b50236 0xec01080330226 0x8d4114822f003a 0xc0f38089050a) (w 0x1a400482090592 0x1410d80af059e 0x2c093809f0152 0x1ec05b80d50772)) (q (w 0x17c1f2401d809a 0x16c0a283e107d2 0x29c0d2807105de 0xf92010c40f0142) (w 0xf6c14383e90046 0xa41f183e106de 0xcc0f782b50042 0xa14207822f0076))) (q (q (w 0x8b411b81cb0506 0xb1414680a9003a 0xc16781e7059a 0x3541648127013e) (w 0x76026807b016e 0x6840d284250089 0x7405a80cd011e 0xb24162807b024e)) (q (w 0x12c1ed401d8016 0xf8c1c283dd06de 0x602010c2c90112 0x2a406b8021010a) (w 0x27c026807b016e 0x8600e800b024e 0x3340b481a500c5 0x24c01a40238302))))))))) (q (q (q (q (q (w 0x6940a1804f0292 0x6cc1ef40338342 0x50c0d4804f0292 0x3fc05780368077) (w 0xc212849f000e 0x7c08c4003800a 0x4e408f81a30006 0x8c0cc80330076)) (q (w 0xb34162828d054a 0x2c093809f0592 0x1ec0108131003a 0xc1c08c4003809a) (w 0x1c00f8035060a 0x4e408f81a3005e 0x1a002c2c9058a 0x13c0a4809500ce))) (q (q (w 0x49c00281430352 0x20400582cd058a 0x840988003009a 0x5c184400580f6) (w 0x52404a8093000e 0x140d28143009e 0xb3416281270102 0x1ec01081310016)) (q (w 0xe0358003009a 0x394074806d07bd 0x25c04d800301ce 0x1cc0418432800b) (w 0x1406f809f059e 0xb3400180970136 0x1406f8060800b 0x23404340078006)))) (q (q (q (w 0x1c03a80b9027e 0xeba001c003000a 0xc7c0dd400782a2 0xdbc045814706aa) (w 0xa8401c83dd00b2 0x2f401483e107ca 0xb34146800d0092 0x109c05d806f059e)) (q (w 0x10c416281b1017e 0xc09281ad034e 0x10bc06d4003800a 0xc1de4005824e) (w 0x4c03583f08017 0x3d407783df06ca 0x2bc004400d81e6 0x5e00682628013))) (q (q (w 0xb200cc00d0031 0x3402e401d801a 0x7e03e8030801b 0xfda010c0990025) (w 0x672011c3d10246 0xb60c1806502d2 0xbe1eb80270025 0xa84181840d08a9)) (q (w 0xc601483fb00ee 0x1c039809d0009 0x24400d81570302 0x7c403e810d0002) (w 0xefc1eb80130052 0x6e0008180800b 0xce1eb801300fa 0x7c05680090019))))) (q (q (q (w 0x8c4003847d014a 0x1f40868001018a 0x14009802903e2 0xb1402a400787ae) (w 0x1a004c3bf000a 0xf5c1df80330206 0xf5c02883be800f 0x3600383fb07de)) (q (w 0x602007c079001d 0xfec006800f005a 0xf5c00983ef000e 0x34c01883f2800f) (w 0x4c01780d506e2 0xf5c003802b0046 0x240bb80c2800f 0x1400382c90512))) (q (q (w 0x6a002c3d7077e 0x841eb8005007e 0x10a002c3bf07ae 0xefc1eb800501f6) (w 0x3ac00e40058002 0x1f401280190216 0x35a003c0050026 0x2ac13080170476)) (q (w 0x1041b1803d0022 0x15c20a8047002a 0xc012818100fe 0xa40f8807d004e) (w 0x400380050026 0x980050016 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  intro h31 h32 h55 h59 h61 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2021,Z4134,(R (R u1 Z18 1) u2 2)⟩,⟨Z565,(R (R (R Z2460 u44 44) u47 47) u64 64),Z565,Z565⟩,⟨Z952,(R (R Z3093 u59 59) u64 64),Z952,Z952⟩,⟨(R (R Z1392 u95 95) u123 123),Z3942,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z193 u66 66),(R u108 (R u98 Z2154 98) 108),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z664,Z2652,Z664,Z664⟩,⟨Z1057,Z3385,Z1057,Z1057⟩,⟨Z1479,(R Z3975 u15 15),Z1479,Z1479⟩⟩,⟨⟨Z331,(R u108 Z2266 108),Z331,Z331⟩,⟨Z792,(R u127 (R u119 Z2834 119) 127),Z792,Z792⟩,⟨(R u119 Z1174 119),Z3764,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u98 Z1735 98),(R Z4020 u23 23),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z455,(R u126 Z2358 126),Z455,Z455⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2938 u59 59) u61 61),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1277,Z3860,Z1277,Z1277⟩,⟨Z1867,(R Z4044 u27 27),Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z618,(R Z2537 u97 97),Z618,Z618⟩,⟨Z966,(R (R Z3119 u123 123) u128 128),Z966,Z966⟩,⟨(R u32 Z1413 32),Z3954,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u108 (R u107 Z2198 107) 108),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z701,(R (R Z2721 u55 55) u61 61),Z701,Z701⟩,⟨Z1072,Z3619,Z1072,Z1072⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3979 u15 15),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z340,(R (R Z2299 u47 47) u61 61),Z340,Z340⟩,⟨(R u32 Z797 32),(R u127 (R u119 Z2847 119) 127),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1211,Z3806,Z1211,Z1211⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z4026 u23 23),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z541,Z2364,Z541,Z541⟩,⟨(R u82 Z903 82),(R (R Z2960 u123 123) u125 125),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u82 Z1316 82),(R Z3897 u15 15),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1905,(R Z4048 u27 27),Z1905,Z1905⟩⟩⟩,⟨⟨⟨Z88,(R u107 Z2093 107),Z88,Z88⟩,⟨Z648,(R u98 (R u82 Z2583 82) 98),Z648,Z648⟩,⟨(R u82 Z1007 82),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1429,(R (R Z3964 u15 15) u27 27),Z1429,Z1429⟩⟩,⟨⟨Z244,(R u108 (R u107 Z2252 107) 108),Z244,Z244⟩,⟨Z752,(R u119 Z2739 119),Z752,Z752⟩,⟨(R u82 Z1109 82),Z3683,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1500,(R Z3986 u29 29),Z1500,Z1500⟩⟩,⟨⟨Z346,Z2311,Z346,Z346⟩,⟨Z808,(R u119 Z2855 119),Z808,Z808⟩,⟨(R Z1234 u96 96),Z3830,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u107 Z1790 107),(R Z4030 u23 23),(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩,⟨⟨(R u107 Z548 107),(R u126 Z2371 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u82 Z910 82),(R u126 Z2992 126),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1328 82),(R Z3902 u29 29),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1958,(R Z4058 u29 29),Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2115 u97 97),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z657,(R (R Z2615 u55 55) u59 59),Z657,Z657⟩,⟨Z1021,Z3317,Z1021,Z1021⟩,⟨(R Z1443 u96 96),(R Z3971 u15 15),(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩,⟨⟨Z300,(R u108 (R u107 Z2257 107) 108),Z300,Z300⟩,⟨(R (R Z776 u95 95) u111 111),(R u126 Z2787 126),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u119 Z1159 119),Z3760,(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R Z1547 u96 96),Z4008,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),Z2329,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2883 u55 55) u64 64),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1265,Z3839,Z1265,Z1265⟩,⟨(R u108 (R u98 Z1839 98) 108),(R Z4038 u27 27),(R u108 (R u98 Z1839 98) 108),(R u108 (R u98 Z1839 98) 108)⟩⟩,⟨⟨Z555,Z2435,Z555,Z555⟩,⟨Z917,(R u126 Z3004 126),Z917,Z917⟩,⟨Z1370,(R Z3922 u23 23),Z1370,Z1370⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4062 u29 29),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2028,Z4144,(R u65 Z24 65)⟩,⟨Z597,(R u108 Z2474 108),Z597,Z597⟩,⟨Z960,(R (R (R Z3096 u44 44) u59 59) u64 64),Z960,Z960⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3943 u23 23),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z194,(R u108 (R u98 Z2157 98) 108),Z194,Z194⟩,⟨Z666,Z2653,Z666,Z666⟩,⟨Z1058,Z3488,Z1058,Z1058⟩,⟨Z1481,(R Z3976 u15 15),Z1481,Z1481⟩⟩,⟨⟨Z332,(R u108 Z2267 108),Z332,Z332⟩,⟨(R u32 Z793 32),(R u127 (R u119 Z2837 119) 127),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R Z1176 u95 95),Z3784,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u98 Z1736 98),(R Z4022 u23 23),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R Z509 u66 66),(R u126 Z2361 126),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2948,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1280,Z3861,Z1280,Z1280⟩,⟨Z1874,(R Z4045 u27 27),Z1874,Z1874⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2070,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z645,(R Z2538 u97 97),Z645,Z645⟩,⟨Z970,(R u126 Z3222 126),Z970,Z970⟩,⟨Z1423,(R Z3961 u15 15),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z233 65),(R u108 (R u107 Z2200 107) 108),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z713,(R (R Z2722 u55 55) u61 61),Z713,Z713⟩,⟨Z1074,Z3632,Z1074,Z1074⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3981 u23 23),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z341,(R (R Z2300 u47 47) u61 61),Z341,Z341⟩,⟨Z804,(R u127 (R u119 Z2849 119) 127),Z804,Z804⟩,⟨Z1212,Z3826,Z1212,Z1212⟩,⟨Z1746,(R Z4027 u23 23),Z1746,Z1746⟩⟩,⟨⟨Z543,(R u126 Z2365 126),Z543,Z543⟩,⟨(R u82 Z906 82),(R (R Z2961 u123 123) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1319 82),Z3899,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1937 98),(R Z4053 u29 29),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u107 Z2102 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z650,(R u98 (R u82 Z2586 82) 98),Z650,Z650⟩,⟨(R u82 Z1008 82),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1430,(R (R Z3965 u15 15) u29 29),Z1430,Z1430⟩⟩,⟨⟨(R Z294 u66 66),(R u108 (R u107 Z2253 107) 108),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2751 u125 125),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z3733,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u126 Z1533 126),Z3994,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z349,(R (R Z2325 u111 111) u125 125),Z349,Z349⟩,⟨Z810,Z2859,Z810,Z810⟩,⟨Z1235,Z3831,Z1235,Z1235⟩,⟨(R u107 Z1792 107),(R Z4031 u23 23),(R u107 Z1792 107),(R u107 Z1792 107)⟩⟩,⟨⟨Z550,(R u126 Z2374 126),Z550,Z550⟩,⟨(R u82 Z912 82),Z2994,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u82 Z1329 82),Z3913,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z4059 u29 29),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u108 (R u98 Z2145 98) 108),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z658,(R (R Z2616 u55 55) u59 59),Z658,Z658⟩,⟨Z1023,Z3321,Z1023,Z1023⟩,⟨(R Z1445 u96 96),(R Z3972 u15 15),(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u108 (R u107 Z2258 107) 108),(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨Z777,(R u126 Z2793 126),Z777,Z777⟩,⟨Z1167,Z3761,Z1167,Z1167⟩,⟨(R (R u32 Z1632 32) u64 64),Z4010,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z2333,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2884 u55 55) u64 64),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1268,Z3840,Z1268,Z1268⟩,⟨Z1852,(R Z4040 u27 27),Z1852,Z1852⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z2456 u44 44) u47 47) u64 64),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z948,Z3015,Z948,Z948⟩,⟨Z1381,(R Z3923 u27 27),Z1381,Z1381⟩,⟨Z2016,(R Z4063 u29 29),Z2016,Z2016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2031,Z4146,(R u65 Z25 65)⟩,⟨(R u108 Z610 108),(R u108 Z2479 108),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z961,(R u108 Z3111 108),Z961,Z961⟩,⟨Z1394,(R Z3944 u27 27),Z1394,Z1394⟩⟩,⟨⟨(R u1 Z213 1),(R u108 (R u98 Z2158 98) 108),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z669,Z2694,Z669,Z669⟩,⟨Z1063,Z3517,Z1063,Z1063⟩,⟨Z1490,(R Z3977 u15 15),Z1490,Z1490⟩⟩,⟨⟨Z334,(R u108 Z2275 108),Z334,Z334⟩,⟨Z795,(R u127 (R u119 Z2841 119) 127),Z795,Z795⟩,⟨Z1182,Z3787,Z1182,Z1182⟩,⟨(R u98 Z1739 98),(R Z4024 u23 23),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R Z511 u66 66),Z2362,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u82 Z901 82),Z2958,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1285,Z3866,Z1285,Z1285⟩,⟨Z1886,(R Z4046 u27 27),Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2083,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z646,(R Z2539 u97 97),Z646,Z646⟩,⟨(R u82 Z998 82),(R u126 Z3223 126),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1424,(R Z3962 u15 15),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u107 Z2222 107) u111 111) u123 123),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z722,(R (R Z2724 u55 55) u61 61),Z722,Z722⟩,⟨(R u82 Z1107 82),Z3661,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3982 u23 23),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z343,(R (R Z2302 u47 47) u61 61),Z343,Z343⟩,⟨Z805,(R u127 (R u119 Z2850 119) 127),Z805,Z805⟩,⟨Z1214,Z3828,Z1214,Z1214⟩,⟨(R u107 Z1781 107),(R Z4028 u23 23),(R u107 Z1781 107),(R u107 Z1781 107)⟩⟩,⟨⟨Z544,(R u126 Z2367 126),Z544,Z544⟩,⟨(R u82 Z907 82),(R (R Z2964 u123 123) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),(R Z3900 u23 23),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1948 98),(R Z4055 u29 29),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u107 Z2103 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z652,(R u98 (R u82 Z2587 82) 98),Z652,Z652⟩,⟨(R u82 Z1009 82),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1441 u96 96),(R Z3967 u15 15),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u108 (R u107 Z2254 107) 108),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z774 u95 95) u111 111),Z2753,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z3738,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u126 Z1535 126),Z3998,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z353,(R (R Z2326 u111 111) u125 125),Z353,Z353⟩,⟨Z812,(R (R Z2880 u55 55) u64 64),Z812,Z812⟩,⟨Z1262,Z3832,Z1262,Z1262⟩,⟨(R Z1795 u97 97),(R Z4032 u23 23),(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u107 Z551 107),(R u126 Z2375 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u82 Z914 82),(R u126 Z2998 126),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u82 Z1332 82),(R Z3919 u15 15),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z4060 u29 29),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z2148 98),Z139,Z139⟩,⟨Z659,(R u119 Z2632 119),Z659,Z659⟩,⟨(R (R Z1044 u23 23) u29 29),Z3335,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R Z1446 u96 96),(R Z3973 u15 15),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z328,(R u108 (R u107 Z2259 107) 108),Z328,Z328⟩,⟨(R u32 Z789 32),(R u126 Z2799 126),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u119 Z1168 119),Z3762,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z4017 u23 23) u27 27),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2342,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2912,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1273,Z3854,Z1273,Z1273⟩,⟨Z1854,(R Z4041 u27 27),Z1854,Z1854⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z2458 u44 44) u47 47) u64 64),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z949,Z3071,Z949,Z949⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3924 u29 29),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2019,Z4107,Z2019,Z2019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2062,Z4148,(R u65 Z26 65)⟩,⟨(R u108 Z611 108),Z2499,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z963,(R u108 Z3113 108),Z963,Z963⟩,⟨(R u32 Z1407 32),(R Z3945 u29 29),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z2160 98),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z699,Z2696,Z699,Z699⟩,⟨Z1064,Z3614,Z1064,Z1064⟩,⟨(R Z1494 u95 95),(R Z3978 u15 15),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z335,(R (R Z2297 u47 47) u61 61),Z335,Z335⟩,⟨(R u32 Z796 32),(R u127 (R u119 Z2843 119) 127),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u32 Z1202 32),Z3801,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u98 Z1740 98),(R Z4025 u23 23),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z539,(R u126 Z2363 126),Z539,Z539⟩,⟨(R u82 Z902 82),(R (R Z2959 u123 123) u125 125),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1286,Z3881,Z1286,Z1286⟩,⟨(R Z1904 u97 97),(R Z4047 u27 27),(R Z1904 u97 97),(R Z1904 u97 97)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u107 Z2091 107),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z647,(R u98 (R u82 Z2577 82) 98),Z647,Z647⟩,⟨(R u82 Z1000 82),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1428,(R (R Z3963 u15 15) u23 23),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z238 65),(R u108 (R u107 Z2250 107) 108),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z751,(R (R Z2726 u55 55) u61 61),Z751,Z751⟩,⟨(R u82 Z1108 82),Z3680,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3984 u27 27),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z344,Z2309,Z344,Z344⟩,⟨Z807,(R u127 (R u119 Z2852 119) 127),Z807,Z807⟩,⟨Z1215,Z3829,Z1215,Z1215⟩,⟨(R u107 Z1789 107),(R Z4029 u23 23),(R u107 Z1789 107),(R u107 Z1789 107)⟩⟩,⟨⟨(R u107 Z545 107),(R u126 Z2369 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u82 Z909 82),Z2965,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u82 Z1325 82),(R Z3901 u27 27),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1955,(R Z4056 u29 29),Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u107 Z2106 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z656,Z2594,Z656,Z656⟩,⟨(R u82 Z1010 82),(R (R u126 Z3229 126) u128 128),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1442 u96 96),(R Z3969 u15 15),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩,⟨⟨(R Z299 u66 66),(R u108 (R u107 Z2255 107) 108),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z775 u95 95) u111 111),Z2757,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z3758,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u126 Z1536 126),Z4000,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2328 u111 111) u125 125),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z829 u96 96),(R (R Z2881 u55 55) u64 64),(R Z829 u96 96),(R Z829 u96 96)⟩,⟨Z1264,Z3833,Z1264,Z1264⟩,⟨(R u108 (R u98 Z1827 98) 108),(R (R Z4034 u27 27) u29 29),(R u108 (R u98 Z1827 98) 108),(R u108 (R u98 Z1827 98) 108)⟩⟩,⟨⟨(R u107 Z554 107),Z2377,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u126 Z3003 126),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1369,Z3921,Z1369,Z1369⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4061 u29 29),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨Z173,(R u98 Z2151 98),Z173,Z173⟩,⟨Z660,Z2647,Z660,Z660⟩,⟨Z1051,Z3339,Z1051,Z1051⟩,⟨Z1478,(R Z3974 u15 15),Z1478,Z1478⟩⟩,⟨⟨Z329,(R u108 Z2262 108),Z329,Z329⟩,⟨(R u32 Z791 32),Z2802,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u119 Z1171 119),Z3763,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z4018 u23 23) u29 29),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2357,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2934 u59 59) u61 61),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1274,Z3858,Z1274,Z1274⟩,⟨Z1866,(R Z4043 u27 27),Z1866,Z1866⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z2459 u47 47) u64 64),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z951,(R (R (R Z3092 u44 44) u59 59) u64 64),Z951,Z951⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3940 u15 15),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2020,Z4126,Z2020,Z2020⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
