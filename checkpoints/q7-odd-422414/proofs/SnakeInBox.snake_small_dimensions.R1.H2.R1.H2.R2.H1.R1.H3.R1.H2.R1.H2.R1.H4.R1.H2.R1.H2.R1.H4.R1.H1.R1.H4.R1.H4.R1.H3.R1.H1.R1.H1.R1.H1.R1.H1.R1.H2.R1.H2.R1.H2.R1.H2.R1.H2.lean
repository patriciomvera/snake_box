import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7852171315) (lf 70375254491216) (lf 13087653934)) (node (lf 6493974569610265067656) (lf 70373106745400) (lf 15906726093) (lf 14362124374)) (node (lf 221203) (lf 15906513101) (lf 136905573990584) (lf 221203)) (node (lf 1515657) (lf 14564384967) (lf 3211631) (lf 1515657))) (node (node (lf 13355835527) (lf 101167352037526) (lf 133056343859394) (lf 12214640694)) (node (lf 7748434236364146507923) (lf 1859779) (lf 15839396016) (lf 133056611369066)) (node (lf 8117288054694580748428) (lf 13893197967) (lf 15839494332) (lf 8117288054694580748428)) (node (lf 3288703019) (lf 103972048106303450790821912) (lf 117657408552976) (lf 3288703019))) (node (node (lf 11476787339) (lf 12953526425) (lf 1044962122311188646) (lf 12885450816)) (node (lf 5838921751) (lf 127007486173319) (lf 134156727763122) (lf 5838921751)) (node (lf 123708011454617) (lf 14027432081) (lf 3350935) (lf 123708011454617)) (node (lf 792729753094504590) (lf 9150593986187843240136) (lf 123155503644696) (lf 792729753094504590))) (node (node (lf 3154239495) (lf 102816283967642) (lf 61030076604459) (lf 15435874371)) (node (lf 396347555212083208) (lf 8560262142083443769480) (lf 7986896983) (lf 396347555212083208)) (node (lf 11745419399) (lf 16443416787) (lf 3277117) (lf 11745419399)) (node (lf 1581233) (lf 6510321693) (lf 128653330300956) (lf 1581233)))) (node (node (node (lf 1204363) (lf 31339772796951) (lf 15101304993) (lf 11677769774)) (node (lf 7674638256168252850312) (lf 106115490054320) (lf 7449960527) (lf 136353804124246)) (node (lf 102814874558603) (lf 8707854109071898132620) (lf 1007731) (lf 102814874558603)) (node (lf 1400875) (lf 14430134423) (lf 3252619) (lf 1400875))) (node (node (lf 7305658333200028598407) (lf 66524816023607) (lf 893029) (lf 136351656640566)) (node (lf 116558434312338) (lf 1679561) (lf 67627817787443) (lf 116558434312338)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 1007735) (lf 8117414157133615890572)) (node (lf 26941189349391) (lf 123709622509769) (lf 133050571571216) (lf 26941189349391))) (node (node (lf 13624500363) (lf 1531963) (lf 1621353597059760200) (lf 123158187999296)) (node (lf 118207768879239) (lf 8486466154191170060422) (lf 13724904574675183108148) (lf 118207768879239)) (node (lf 1008911880453062800) (lf 15101206673) (lf 3178789) (lf 1008911880453062800)) (node (lf 96218677297294) (lf 8255152203) (lf 133051108442136) (lf 96218677297294))) (node (node (lf 96216999387275) (lf 35738222026781) (lf 4501501008774590709802) (lf 16241279043)) (node (lf 119307280507017) (lf 129206509478091) (lf 7986667575) (lf 119307280507017)) (node (lf 15503515783) (lf 16443482325) (lf 3260741) (lf 15503515783)) (node (lf 32439284441139) (lf 15101305037) (lf 12482723875) (lf 32439284441139)))) (node (node (node (lf 2617319431) (lf 531455546046693414) (lf 123709890896033) (lf 136351119769646)) (node (lf 10403094675) (lf 1597507) (lf 7449731119) (lf 136354475212896)) (node (lf 102264984453258) (lf 495439944778072078) (lf 1007675) (lf 102264984453258)) (node (lf 102816082649227) (lf 53332287348809) (lf 85771570872336) (lf 102816082649227))) (node (node (lf 13490069641) (lf 11511308765289750364184) (lf 4353927054535982596134) (lf 113262180548666)) (node (lf 1677910023) (lf 1630279) (lf 4501537042520552914994) (lf 1677910023)) (node (lf 1745010702) (lf 14027448525) (lf 8658034785) (lf 1745010702)) (node (lf 61026049810447) (lf 136903762043033) (lf 95667712540696) (lf 61026049810447))) (node (node (lf 112159850864778) (lf 549472143847800858) (lf 136904835915977) (lf 133053792796736)) (node (lf 819738705199775878) (lf 14564270279) (lf 16443662549) (lf 819738705199775878)) (node (lf 811043) (lf 133605092925651) (lf 3309861) (lf 811043)) (node (lf 1369121227842879504) (lf 8255004699) (lf 102265050841116) (lf 1369121227842879504))) (node (node (lf 113811198713999) (lf 11658617006051033448476) (lf 129758144512202) (lf 117661569302606)) (node (lf 7969822190145161576596) (lf 1053955576127045770) (lf 4722911483303528562744) (lf 7969822190145161576596)) (node (lf 127005875298439) (lf 1761367) (lf 3211609) (lf 127005875298439)) (node (lf 102816619585683) (lf 1008927826794610844) (lf 15435874339) (lf 102816619585683)))) (node (node (node (lf 10134560903) (lf 101717107957911) (lf 106993846205060452603936802) (lf 13087719478)) (node (lf 14161207443) (lf 811075) (lf 15906513073) (lf 16643981413)) (node (lf 121506840682645) (lf 14027448519) (lf 15906611389) (lf 121506840682645)) (node (lf 102266259726474) (lf 53332287332377) (lf 105562780467216) (lf 102266259726474))) (node (node (lf 2885804043) (lf 136902151184567) (lf 128108608413863) (lf 126456320278586)) (node (lf 3691175955) (lf 127007486189767) (lf 134706483585203) (lf 3691175955)) (node (lf 106113677893777) (lf 15101206735) (lf 3187075) (lf 106113677893777)) (node (lf 495421800352890894) (lf 136904298930377) (lf 10201096216) (lf 495421800352890894))) (node (node (lf 5301739535) (lf 102816351084699) (lf 2040041) (lf 14362001475)) (node (lf 963870385950048390) (lf 15638077641) (lf 8121147495) (lf 963870385950048390)) (node (lf 56628540203047) (lf 6241853525) (lf 3244337) (lf 56628540203047)) (node (lf 106114751783057) (lf 67075712827418) (lf 113260167282716) (lf 106114751783057))) (node (node (lf 927837190414786698) (lf 12953559197) (lf 129207784521898) (lf 128656685744206)) (node (lf 1269787) (lf 14832738507) (lf 136905641107641) (lf 1269787)) (node (lf 1908903) (lf 531473140380385302) (lf 3195235) (lf 1908903)) (node (lf 102266796662930) (lf 15034138830) (lf 100067235512366) (lf 102266796662930))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 70375254458448) (lf 113261375242286)) (node (lf 7674566190327676371080) (lf 70373106745392) (lf 15906726093) (lf 126458199326806)) (node (lf 221195) (lf 15906611405) (lf 136904768684216) (lf 221195)) (node (lf 1908921) (lf 14564384919) (lf 3285391) (lf 1908921))) (node (node (lf 11208417415) (lf 100617260679318) (lf 133056612294850) (lf 126456051843126)) (node (lf 10182981059645553156114) (lf 11953940565911115726914) (lf 15570960560) (lf 136355146301546)) (node (lf 8117414157133615939732) (lf 13893165199) (lf 1056891) (lf 8117414157133615939732)) (node (lf 4094009387) (lf 123709622509781) (lf 123154966773776) (lf 4094009387))) (node (node (lf 13624270987) (lf 16711688377) (lf 127558852591782) (lf 13087801408)) (node (lf 100615582834835) (lf 127008023044231) (lf 1099011914909499570) (lf 100615582834835)) (node (lf 123708011454609) (lf 15101206729) (lf 3178773) (lf 123708011454609)) (node (lf 96768768688294) (lf 8265118743802991411352) (lf 10201374744) (lf 96768768688294))) (node (node (lf 5301723143) (lf 1548349) (lf 4501501009324950700106) (lf 15436636262)) (node (lf 119307280507029) (lf 1663051) (lf 7986896951) (lf 119307280507029)) (node (lf 15503581351) (lf 14832836821) (lf 3350935) (lf 15503581351)) (node (lf 1450129) (lf 53332555767837) (lf 133051376877596) (lf 1450129)))) (node (node (node (lf 1597579) (lf 65424767508519) (lf 15101272273) (lf 126455514972206)) (node (lf 7674638256168252833928) (lf 106115490054304) (lf 7449960495) (lf 126458870415456)) (node (lf 85772310036618) (lf 1695823) (lf 8255332411) (lf 85772310036618)) (node (lf 32438747504683) (lf 14430036119) (lf 3187075) (lf 32438747504683))) (node (node (lf 84122371432583) (lf 66524279136281) (lf 958565) (lf 105565599039546)) (node (lf 116558702747794) (lf 1745097) (lf 64329148424243) (lf 116558702747794)) (node (lf 213014) (lf 53331750412361) (lf 1007727) (lf 213014)) (node (lf 26941189316623) (lf 136904298930391) (lf 136349106503696) (lf 26941189316623))) (node (node (lf 86321394720907) (lf 32439015923739) (lf 16712016103) (lf 12885729344)) (node (lf 118209782161559) (lf 5973286983) (lf 13724918087123332661300) (lf 118209782161559)) (node (lf 1008911880453030032) (lf 8265082710607389065360) (lf 3195173) (lf 1008911880453030032)) (node (lf 1450033) (lf 8255152155) (lf 136349643374616) (lf 1450033))) (node (node (lf 113809185431691) (lf 33539064438813) (lf 130307900334283) (lf 16241942642)) (node (lf 119309428072601) (lf 129206375243915) (lf 2039929) (lf 119309428072601)) (node (lf 100617059360903) (lf 14832803989) (lf 3293509) (lf 100617059360903)) (node (lf 32439284424723) (lf 15101304989) (lf 12885426211) (lf 32439284424723)))) (node (node (node (lf 2617368583) (lf 531455546046693398) (lf 1013430876934635680) (lf 102266795671606)) (node (lf 12013707411) (lf 581699) (lf 13503516619794991923246) (lf 15435874405)) (node (lf 1286173) (lf 495439944778039310) (lf 16443613405) (lf 1286173)) (node (lf 129205167055019) (lf 66526963769431) (lf 95667175669776) (lf 129205167055019))) (node (node (lf 13490135177) (lf 11511308769138242387992) (lf 4353927053985891008550) (lf 117660227125306)) (node (lf 3691192343) (lf 56630687948871) (lf 4501537041969656250418) (lf 3691192343)) (node (lf 88521223381137) (lf 114912858316945) (lf 8658034753) (lf 88521223381137)) (node (lf 495422350444281894) (lf 136904298930389) (lf 100065759117336) (lf 495422350444281894))) (node (node (lf 112160656171146) (lf 549471593488007194) (lf 16712016103) (lf 136352327729216)) (node (lf 963853893275631750) (lf 15638012103) (lf 16712114389) (lf 963853893275631750)) (node (lf 1315106070263595042) (lf 133605092909203) (lf 3326245) (lf 1315106070263595042)) (node (lf 12953460911) (lf 67076383981642) (lf 105563585773596) (lf 12953460911))) (node (node (lf 113811198697611) (lf 106115557187741) (lf 129758144512170) (lf 123159127523406)) (node (lf 7969822186296669536392) (lf 6241755211) (lf 4722911483303528431672) (lf 7969822186296669536392)) (node (lf 1450151) (lf 65426915254295) (lf 3277145) (lf 1450151)) (node (lf 133603213631667) (lf 1843415) (lf 15704342563) (lf 133603213631667)))) (node (node (node (lf 13355786375) (lf 100617327796375) (lf 106994141352965631956762658) (lf 113261912113206)) (node (lf 12013756563) (lf 1630403) (lf 15638077617) (lf 128658296356966)) (node (lf 121508719763613) (lf 114912858267791) (lf 16376496348) (lf 121508719763613)) (node (lf 128654538793098) (lf 66526963769417) (lf 9664225296) (lf 128654538793098))) (node (node (lf 10403029131) (lf 12416639129) (lf 127008828350631) (lf 128655343566906)) (node (lf 5838659603) (lf 127008023060679) (lf 133605898215603) (lf 5838659603)) (node (lf 123708011454621) (lf 14027448465) (lf 3285391) (lf 123708011454621)) (node (lf 97318524510375) (lf 123709622395033) (lf 13087473688) (lf 97318524510375))) (node (node (lf 43433863553039) (lf 103366643826858) (lf 1908937) (lf 14362894422)) (node (lf 1253401) (lf 15638143177) (lf 8121147479) (lf 1253401)) (node (lf 10847144907794593103878) (lf 7852433429) (lf 3162419) (lf 10847144907794593103878)) (node (lf 12953460911) (lf 1810525) (lf 117658213859356) (lf 12953460911))) (node (node (lf 927837190414786694) (lf 105565801365660) (lf 1941613) (lf 133054732320846)) (node (lf 3959660571) (lf 15906480331) (lf 136904835801273) (lf 3959660571)) (node (lf 1515697) (lf 531472590289027094) (lf 3178857) (lf 1515697)) (node (lf 133053122240658) (lf 1843297) (lf 102266258800686) (lf 133053122240658))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 15101305049) (lf 117659421818926)) (node (lf 7674638247921714299016) (lf 70373106712624) (lf 1941709) (lf 128657222615126)) (node (lf 483355) (lf 14832738445) (lf 1121530463204868280) (lf 483355)) (node (lf 1908873) (lf 119311441649815) (lf 3195253) (lf 1908873))) (node (node (lf 13355901063) (lf 1515577) (lf 827491) (lf 128655075131446)) (node (lf 86321931657363) (lf 1646787) (lf 129757943038128) (lf 136355683172466)) (node (lf 8117414157133615939724) (lf 936862535504150670) (lf 1056887) (lf 8117414157133615939724)) (node (lf 7315365933) (lf 136903762043093) (lf 126453501706256) (lf 7315365933))) (node (node (lf 11476885643) (lf 16711622809) (lf 127008761233574) (lf 113262583201856)) (node (lf 118207768879251) (lf 7896134315035445444742) (lf 133605831098546) (lf 118207768879251)) (node (lf 1008894837687255184) (lf 123709085524113) (lf 3277077) (lf 1008894837687255184)) (node (lf 96768768688270) (lf 9150593986187708924056) (lf 126454038577176) (lf 96768768688270))) (node (node (lf 43433863536647) (lf 35738222026805) (lf 4501501009324950700074) (lf 15704342595)) (node (lf 88520954929289) (lf 7181295691) (lf 7986798679) (lf 88520954929289)) (node (lf 12282290311) (lf 16443449557) (lf 3178821) (lf 12282290311)) (node (lf 12953460881) (lf 53332555702301) (lf 136349911810076) (lf 12953460881)))) (node (node (node (lf 1597587) (lf 65424633258023) (lf 15101272225) (lf 128654538260526)) (node (lf 3422724115) (lf 106115489988768) (lf 7449927759) (lf 128657893703776)) (node (lf 102265051635858) (lf 61028331806795) (lf 1007723) (lf 102265051635858)) (node (lf 32438747488267) (lf 972895731106496662) (lf 3219847) (lf 32438747488267))) (node (node (lf 10268778631) (lf 66524816023605) (lf 1892455) (lf 12482797626)) (node (lf 1237015) (lf 1745101) (lf 4501537042520553046098) (lf 1237015)) (node (lf 213006) (lf 53331750412305) (lf 974959) (lf 213006)) (node (lf 61026184060967) (lf 136903762043081) (lf 85772107743256) (lf 61026184060967))) (node (node (lf 112710479093899) (lf 549472143847866410) (lf 15638257865) (lf 126456722931776)) (node (lf 118209782145171) (lf 7047028745) (lf 16712114419) (lf 118209782145171)) (node (lf 319523) (lf 1728595) (lf 3227941) (lf 319523)) (node (lf 35737416622125) (lf 5570650139) (lf 95667980976156) (lf 35737416622125))) (node (node (lf 96216999387271) (lf 35738221977629) (lf 130307900334251) (lf 16643981379)) (node (lf 6789122479188201341064) (lf 129206509461643) (lf 66528440164409) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 16443416725) (lf 3342661) (lf 127005875364007)) (node (lf 63225878470707) (lf 14832803997) (lf 13825064995) (lf 63225878470707)))) (node (node (node (lf 2617434119) (lf 531455546046595094) (lf 1859683) (lf 105565330604086)) (node (lf 10403111059) (lf 614467) (lf 15906709713) (lf 15704342629)) (node (lf 121506840682651) (lf 495439394686681102) (lf 16443613373) (lf 121506840682651)) (node (lf 129204361715851) (lf 53332287348761) (lf 100065222246416) (lf 129204361715851))) (node (node (lf 900803498022609030) (lf 12953526455) (lf 128108608643271) (lf 123157785346106)) (node (lf 5838675991) (lf 98531217785703672605851654) (lf 134706483716307) (lf 5838675991)) (node (lf 106113677893785) (lf 14027448521) (lf 8657838145) (lf 106113677893785)) (node (lf 495422350444281870) (lf 123709622493337) (lf 102264782405656) (lf 495422350444281870))) (node (node (lf 1171471) (lf 103916399648939) (lf 15638257865) (lf 13825065027)) (node (lf 963870386017198226) (lf 13490512009) (lf 136355885498580) (lf 963870386017198226)) (node (lf 1368103) (lf 963886882651390098) (lf 3162407) (lf 1368103)) (node (lf 11879702673) (lf 67076383981594) (lf 10469531676) (lf 11879702673))) (node (node (lf 113811198697607) (lf 12953559227) (lf 129758144315562) (lf 13825253454)) (node (lf 7969822190145161576584) (lf 7315497035) (lf 4722911483302723125304) (lf 7969822190145161576584)) (node (lf 1515687) (lf 531473140380483654) (lf 3318163) (lf 1515687)) (node (lf 133602945163411) (lf 1843407) (lf 16241279011) (lf 133602945163411)))) (node (node (node (lf 10134610055) (lf 101167352135846) (lf 133606435250403) (lf 117659958689846)) (node (lf 14161240211) (lf 1663171) (lf 15839592656) (lf 133056342933606)) (node (lf 121508719730837) (lf 14027448463) (lf 16376496316) (lf 121508719730837)) (node (lf 128655344099466) (lf 53332287234073) (lf 13087408144) (lf 128655344099466))) (node (node (lf 13624254603) (lf 16711622839) (lf 127558852821190) (lf 133053390143546)) (node (lf 3691175943) (lf 118210990497927) (lf 134156727894226) (lf 3691175943)) (node (lf 106113677861009) (lf 15101206733) (lf 3293443) (lf 106113677861009)) (node (lf 97318524510351) (lf 136904298930329) (lf 113259898847256) (lf 97318524510351))) (node (node (lf 3154239499) (lf 103366643826842) (lf 16712016073) (lf 15033172035)) (node (lf 48932092846103) (lf 14564270217) (lf 8121147447) (lf 48932092846103)) (node (lf 10847144912192639614982) (lf 14564368595) (lf 3277107) (lf 10847144912192639614982)) (node (lf 11879702673) (lf 6510321749) (lf 123155772080156) (lf 11879702673))) (node (node (lf 1187857) (lf 1581121) (lf 1639370194458083372) (lf 136353267253326)) (node (lf 237595) (lf 13758980237) (lf 136905574121688) (lf 237595)) (node (lf 1450121) (lf 14564384979) (lf 3211625) (lf 1450121)) (node (lf 133053390676114) (lf 576514084792107088) (lf 105564793733166) (lf 133053390676114))))) (node (node (node (node (lf 1597575) (lf 31339772796967) (lf 15101305041) (lf 123156980039726)) (node (lf 7674638256168252850316) (lf 106115288670369) (lf 7449960551) (lf 133055269191766)) (node (lf 102814874558611) (lf 15906480269) (lf 8255332459) (lf 102814874558611)) (node (lf 1044936280432230536) (lf 14430134471) (lf 3309941) (lf 1044936280432230536))) (node (node (lf 13356032135) (lf 35737953558553) (lf 860261) (lf 133053121708086)) (node (lf 117108525703317) (lf 1745091) (lf 1990771) (lf 117108525703317)) (node (lf 8117414155484147122316) (lf 1712209) (lf 1056879) (lf 8117414155484147122316)) (node (lf 1433647) (lf 119311441764505) (lf 128652524994576) (lf 1433647))) (node (node (lf 13624369291) (lf 1116998273120780440) (lf 1908841) (lf 117660629778496)) (node (lf 100615582834823) (lf 8486430125394151096454) (lf 2007157) (lf 100615582834823)) (node (lf 1008911880453062808) (lf 14027399313) (lf 3293461) (lf 1008911880453062808)) (node (lf 96768768655502) (lf 6241804363) (lf 128653061865496) (lf 96768768655502))) (node (node (lf 5301985295) (lf 35738222026797) (lf 4501501009324950503466) (lf 15705071722)) (node (lf 119307817394327) (lf 7181262859) (lf 7986798647) (lf 119307817394327)) (node (lf 15503646887) (lf 14564368533) (lf 3195205) (lf 15503646887)) (node (lf 1466419) (lf 15101305045) (lf 12214255651) (lf 1466419)))) (node (node (node (lf 106662426919046) (lf 65424633159703) (lf 15101206689) (lf 133052584837166)) (node (lf 10134659219) (lf 106115221553312) (lf 7449927727) (lf 133055940280416)) (node (lf 102265051635850) (lf 495439944778072134) (lf 8255266875) (lf 102265051635850)) (node (lf 58827831894059) (lf 1777753) (lf 83572547584016) (lf 58827831894059))) (node (node (lf 10268844169) (lf 66524816023577) (lf 4353927054535982596166) (lf 13087752250)) (node (lf 1677910035) (lf 116561924391106) (lf 4501537042520553046066) (lf 1677910035)) (node (lf 180238) (lf 53331750363153) (lf 70376932425838) (lf 180238)) (node (lf 61026184060943) (lf 119311441666201) (lf 10200834072) (lf 61026184060943))) (node (node (lf 112710479126669) (lf 549472143847866394) (lf 1908967) (lf 128655746220096)) (node (lf 118209782145159) (lf 14027399367) (lf 136905641320661) (lf 118209782145159)) (node (lf 417827) (lf 7718232147) (lf 3260709) (lf 417827)) (node (lf 35737416622097) (lf 8255070235) (lf 100066027552796) (lf 35737416622097))) (node (node (lf 113809185431687) (lf 35738221912093) (lf 129207851638955) (lf 16644595832)) (node (lf 7969714099905612644488) (lf 927853687049044106) (lf 4722911483303528562776) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 9003002018649834406036) (lf 3162439) (lf 127005338427527)) (node (lf 92487031319405306755432466) (lf 14832738461) (lf 14362001443) (lf 92487031319405306755432466)))) (node (node (node (lf 4764917767) (lf 531454995955236886) (lf 63229100089443) (lf 12214362166)) (node (lf 12013723795) (lf 680003) (lf 15906709681) (lf 16241279077)) (node (lf 86322065875085) (lf 14027448523) (lf 16443482301) (lf 86322065875085)) (node (lf 129205167022219) (lf 66526426882073) (lf 102264245534736) (lf 129205167022219))) (node (node (lf 1138699) (lf 106115288719513) (lf 128108608643239) (lf 12483076154)) (node (lf 47832447000599) (lf 98531217821732469624815622) (lf 134706483716275) (lf 47832447000599)) (node (lf 123705863938201) (lf 114912858284177) (lf 3162371) (lf 123705863938201)) (node (lf 495422350444249102) (lf 136903762026649) (lf 105563317338136) (lf 495422350444249102))) (node (node (lf 3154255887) (lf 103916399583387) (lf 16712016073) (lf 13826023502)) (node (lf 963870386017198214) (lf 14564335817) (lf 8121147507) (lf 963870386017198214)) (node (lf 30239724199943) (lf 1089987672217763986) (lf 3211559) (lf 30239724199943)) (node (lf 1450159) (lf 67076383916058) (lf 13087506460) (lf 1450159))) (node (node (lf 927820697673220230) (lf 12685107357) (lf 1062978719843958954) (lf 126457662455886)) (node (lf 7969822190145161560200) (lf 14027432139) (lf 136905641238745) (lf 7969822190145161560200)) (node (lf 1368201) (lf 531473140380483606) (lf 3162467) (lf 1368201)) (node (lf 133603213598867) (lf 1761487) (lf 16643981347) (lf 133603213598867)))) (node (node (node (lf 11208351879) (lf 101167352135830) (lf 128658297348290) (lf 123157516910646)) (node (lf 14161436819) (lf 1728707) (lf 15839592624) (lf 136354877866086)) (node (lf 6936696433977169445004) (lf 13893198023) (lf 16376365244) (lf 6936696433977169445004)) (node (lf 1053944579064422538) (lf 66526963769369) (lf 113259361976336) (lf 1053944579064422538))) (node (node (lf 10403045515) (lf 136901614297241) (lf 127558852821158) (lf 136351925076026)) (node (lf 5838659591) (lf 127008023109831) (lf 134156727894194) (lf 5838659591)) (node (lf 123705863905425) (lf 123709085556881) (lf 3326211) (lf 123705863905425)) (node (lf 96218744414351) (lf 136903761928345) (lf 117657945423896) (lf 96218744414351))) (node (node (lf 5301723147) (lf 103366643761306) (lf 1925227) (lf 15033983072)) (node (lf 396347555212083220) (lf 15638012041) (lf 7986896999) (lf 396347555212083220)) (node (lf 12282355879) (lf 14832804051) (lf 3211577) (lf 12282355879)) (node (lf 12953460881) (lf 6510321741) (lf 126454307012636) (lf 12953460881))) (node (node (lf 114909770817679) (lf 576496490458316848) (lf 1941739) (lf 123159664394326)) (node (lf 3959660571) (lf 14832771277) (lf 136905574121656) (lf 3959660571)) (node (lf 1908913) (lf 119311441748119) (lf 3342701) (lf 1908913)) (node (lf 3825639475) (lf 70375254491224) (lf 11677491246) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6d2353c2d7055d 0x73c14246a980ae 0x1ab60ac84328d57 0x18fc357c1050255) (w 0x1ace16b83c48d63 0xaba35ac41d0879 0x144429743af875e 0x1ae60ba821e8d6f)) (q (w 0x8a410846bb8446 0x1afe15084708d7b 0x89410f46c1853a 0x1b1617b86a68d87) (w 0x6ca363c1930391 0x5ac11046c982b2 0xc9c20146cb818e 0x1b3e25a84708d9b))) (q (q (w 0x87a368c0c10d5d 0x136c34146d38186 0x139434446d589b2 0x4b236ac6d50d3e) (w 0x136c30246d7820a 0x13a431446d98c22 0x137430e46db89b6 0x188a36ec6db0d12)) (q (w 0x1a7a36fc4d909ba 0x1b8636f862909ce 0x3a371c18f0369 0x162c2ad46e583ee) (w 0x71402184748ab7 0x1ba623f849c8dcf 0x140a375c16d087d 0x133426046ed8762)))) (q (q (q (w 0x1bc623f84708ddf 0x1bce13c82770c55 0x97237ac45709f9 0x196c00746f784ee) (w 0x1bee0f0828e8df3 0x18d237ec2770c69 0x3a37fc62b0a6a 0x197c00747018c86)) (q (w 0x1c16317800e8e07 0xfa4383c3e7055d 0xebe1d383ae8e13 0x43608780090219) (w 0x186a087c1e7049d 0x362385c67d09ba 0x13a430a470d812a 0x1864007470f8c8e))) (q (q (w 0x187411486888e23 0x5b411147138c8e 0x18741c986288e2b 0x8a434847178c3e) (w 0x152a38cc61f0c92 0x157e0a9855f0b1a 0x1c6e33f84db0d21 0x153c0f7853b0ab9)) (q (w 0x15762b282a28a77 0x159631984db0c7d 0x15060a985410aa5 0x14022a9c03f0391) (w 0x5e4281471d899a 0x974022825a8e3f 0x181c0c887028e43 0x1c960c981c28e47))))) (q (q (q (q (w 0x11d2393c4850939 0x135c32847298326 0x1374329472b8ca6 0x1374348472d8c2a) (w 0x1384328472f8c3e 0x76c14447318c8e 0x1cd626684be8e67 0x13f239bc41d08e5)) (q (w 0x112c3414739899a 0x1cf624284a08e77 0x1cfe32485310ca5 0x1cfc29a85330d21) (w 0x1d0622784428e7f 0x14c4314474382c6 0x112c30547458c3e 0xdac08e80aa8e8f))) (q (q (w 0xdae14d82c8823b 0x1d2628685110c75 0x7223a5c16d0885 0x9a42ef474d82da) (w 0x9a431e474f8c72 0x124432247518bc6 0xa8422247538bfa 0x157c11847558536)) (q (w 0x97a3abc6990463 0x3a2a9c1910aa6 0x123434147598c02 0x195c007475b8ce2) (w 0x1d7e07e85dc8ebb 0x1d8634585310d3d 0x128a3b1c1910389 0x74c0e3476582f2)))) (q (q (q (w 0x139426f86868ecf 0x18e407d85de8ed3 0x30c0f8821e8ed7 0xb5c16d84a28edb) (w 0x18141c986108edf 0x181c245868c8ee3 0x1dd61cb84f28ee7 0x13ca3bbc1ed049d)) (q (w 0x6240dc4779873e 0x1df60c781b88ef7 0x42a4858b0a6d 0x111c278477f82a6) (w 0x1e060e781b489e3 0x14de29c85370001 0x85229cc22b0ef1 0x1c4c14047798456))) (q (q (w 0x1e160e582828f07 0xa023c3c1e70425 0x72c142478984c6 0x89c11485ca8f17) (w 0x18fc0c786108f1b 0x17e411485fc8f1f 0x1e4e19a82ae8f23 0x11e23cac1590371)) (q (w 0x11e23cbc045008e 0xa123ccc0410086 0x11fc239479b8452 0x1e7e26384ae8f3b) (w 0x7123d0c36907e1 0x7b410847a38326 0x1e9e23f851a8f4b 0x1ea632182290cdd)))))) (q (q (q (q (q (w 0x13523d5c1ed0965 0x5640db47ad86ca 0x1ec605982128f5f 0x5cc0e247b38456) (w 0x1ede23d84628f6b 0xa223dcc7790b81 0x7540e347bb846a 0x1efe16e81868f7b)) (q (w 0xa0a3e0c44d0939 0x9d428f47c384c6 0xb5416981868f8b 0x1f2611586528f8f) (w 0x1f2e24e817f0941 0x1f361b282dd055d 0xaba3e7c3b9055d 0x56421847d185a2))) (q (q (w 0x1f560f684b08fa7 0x14023ebc2250425 0x118a3ecc4fd0306 0x16ec00747db882a) (w 0x1f7e26384f28fbb 0x7a60f481eb0efd 0x7ae146817b0515 0x88a3bfc343055d)) (q (w 0x7cc13047e183e6 0x1f9613185208fc7 0x176a3f3c3650a35 0xc415747e981fe) (w 0x1fae16882c48063 0x12f23f6c1f30d75 0x9a414147ef86d2 0x1fce29182808fe3)))) (q (q (q (w 0x1fd622e83ad09f9 0x1fde2fc80570b29 0x4aa29dc53b02a5 0x137429c47f981f2) (w 0x1fee05a812a8a73 0x14ba3fec1f30989 0xb3c22147ff89ae 0x107425e480185b2)) (q (w 0x201607d87fa9007 0xa02403c4b909a9 0x78424f48098a66 0x203622584a29017) (w 0xf5a407c1350515 0xed41574811820a 0xecc3e743bb8776 0x1dfe19e877e8f9f))) (q (q (w 0xb94409c0fd07ad 0xb9423448158a1a 0x206602c812c902f 0x72240dc0fb0255) (w 0x124429747b58f6a 0x207e26c852e903b 0x7cc25f48218c16 0x10f40bc84449047)) (q (w 0x209e05b8378904b 0x4aa414c7870981 0xcb4188482b81fa 0x164097482d80b2) (w 0x4aa418c593105f 0xe943ec48338182 0xf841ff4835899e 0x20e60cb87e2906f))))) (q (q (q (q (w 0x20ee0b3844f087d 0xffa41ec32b0805 0x77c147483f873e 0x210e223842e9083) (w 0xffa422c4e50a5d 0x904420484787b6 0x212e246852e9093 0x9dc2e6484d8c16)) (q (w 0x882428c3e1109f 0x31c0b288538476 0x904139880e90ab 0x15b62b682a284e7) (w 0x203a42bc0f10b61 0x32c2d8485984f2 0x2176193840090b7 0x1b9242fc49509f9))) (q (q (w 0x9041474861832e 0x21960f0828890c7 0xb261fb82c90649 0xf52433c0b506f1) (w 0xacc1ba4869820a 0x21b60bd822090d7 0x140a437c099043d 0x21c6229843f02ea)) (q (w 0x114c439c167087d 0x10fc01382c490eb 0xb042224877887a 0x21ee082825090f3) (w 0x13f243ec25503f1 0x133428d487f8896 0x94a441c8471103 0x2cc0954885820a)))) (q (q (q (w 0x15ae2b582a2910f 0x17e2444c4150979 0x116424e488b8442 0x223e206828a911b) (w 0x41407e884f0bf5 0xf261e48310909f 0x164290884f0259 0x224e29883fc9123)) (q (w 0xd0430188910b25 0x11fc3e5833105fe 0xffa448c601055e 0x3041094895871e) (w 0x20462888810912f 0x10ba44cc85d0941 0x3fc1eb489b8566 0xd8c3ec489d8a22))) (q (q (w 0x2244267847f1102 0x2286053836e913f 0x11cc238804905dd 0x1e44117885a9147) (w 0xf9c28d47918bfa 0x181c452c4d110b7 0xf6c28d48a78a62 0x1f2c19388931153)) (q (w 0x184442d86070ee2 0x134423f8891113e 0xf6c20048939122 0x229c3e583270a36) (w 0xfcc30384d10c22 0x11fc448889f1126 0x224e384851a9123 0xa1244fc44b0939))))))) (q (q (q (q (q (q (w 0x8c10e48a7844e 0x1642c948ab843e 0x10861508420915b 0xd52457c0930155) (w 0xa6c1624355853e 0xd5e14f8356858b 0xb1a177c29d05dd 0xa7417842c78536)) (q (w 0x1b1614e86c485e3 0x11223f5c29b0fd5 0x10ac2644449884e 0x22c629a84028993) (w 0x132a15bc293056d 0x53c0f744cb8856 0x10a6214847c83df 0x56a0aec14d02b9))) (q (q (w 0xa4c15a415b829a 0x106e0a8841a856b 0x14e20a8c1510831 0x17dc3ab44198a62) (w 0x14e629a83fe88fb 0x14ba3abc395104d 0x14f4000482789d2 0x629f80008a7b)) (q (w 0x54a29fc54902a5 0x15340a945498a96 0x15362a781528a97 0xa8a0a9c55102a5) (w 0x15a4151454f8ace 0x124e2c084928547 0x15ba2a8c58b0aed 0x162c2aa45678b16)))) (q (q (q (w 0x15a62c685788aab 0x15222b7c58d0b09 0x16342a745498b1a 0x152e2c4854a8a9f) (w 0xa8a2a6c5830a99 0x15d42a342a38b06 0x14f62ba853c8a8f 0x22b5c5750ad5)) (q (w 0xa6420d40018ac6 0x54614c81508837 0x54220dc4250835 0xa8420f4151884a) (w 0x15d61b088068ac7 0x3a2bbc2a1001d 0x198c00745798522 0x160e335800e8b03))) (q (q (w 0x3a2c2c5d7001d 0x199c00745898cde 0x16362ce800e8b17 0x1f2a2cec4dd0d79) (w 0x14ba35ec47105ee 0x14342974807890e 0x22d618184a09167 0x66a45bc4850f95)) (q (w 0x11408548b9808a 0x97245ec25d1177 0x66c13048bf8216 0x230e004809d1183) (w 0xf62462c105049d 0x139440348c785ca 0x232e07e88329193 0x13123f7c35f0fdd))))) (q (q (q (q (w 0xf62466c4bf06c2 0x12f41a6851f109e 0x107c15787ef09a2 0xfd430182e50c02) (w 0x233e448860d0a1a 0x233c468c33d116d 0x234e24488b2919f 0x14ba46ac4890a5d)) (q (w 0x136c29748d78db2 0x236e117828091b3 0x21fa46ec8d50c19 0x22b418848df899e) (w 0x2222456c3270692 0x11ec1ec8463069a 0x134428f885b109e 0x122430082af0e12))) (q (q (w 0x14341fa860305ca 0xd5242dc8910c1a 0x27c1aa48898132 0x238e0b8822091c3) (w 0x1282472c1830441 0x137429748e78f16 0x23ae120828a91d3 0x23b60f3834d0981)) (q (w 0x96a477c47b0fb5 0x1f8245cc25d1172 0x3f43fd48f182ce 0x4ec2d885cd11e7) (w 0x79c36148f58282 0x23de13a85208d87 0x14ba47cc0c1025d 0x5cc10e48fb8a1e)))) (q (q (q (w 0x22b6456841291fb 0x121447fc44f0939 0x216e42d833d119e 0x14ba480c4170959) (w 0xfcc302490389c6 0x1c1e3008706920b 0x226a483c0ff07a9 0x1424297489b890e)) (q (w 0x242e14085fc9213 0xe5c486c0b506ed 0x17341b68122921f 0x3e442780fd0a3e) (w 0x244e28487fe9223 0x215a48ac2770a3d 0x17f41128791045e 0x245e26b890c90af))) (q (q (w 0x147a48cc01f001d 0x131c256491b8f12 0x4b248fc415123b 0x16430082af1222) (w 0xfd41a485930c06 0x245a383c7070826 0x183c302834f071e 0xe8c1da85b110b6)) (q (w 0x184430082af0e0e 0xed607e812c8747 0x4dc2c985cd00b2 0xe5c2d88707827e) (w 0x1c1c48685b09223 0x180c26b834f1222 0x216c307890507ea 0x21ae1a7886a8e0f)))))) (q (q (q (q (q (w 0xe8e30887070745 0xa12383c5070a5d 0x142c2974905844a 0x1ffe3ff8610921b) (w 0x1f62488c34f0959 0x2d4097491789a6 0x248e1d989169243 0xe8e30082af0746)) (q (w 0x20ca492c4e10a5d 0x2b4095492781f2 0x24ae24283a29253 0x24ac496c4d50a35) (w 0xe8c1f4885b055a 0x24be17c84709257 0x180a498c785093d 0x1b64307889111ba))) (q (q (w 0x9e449885fc9267 0xf6c242852104c6 0x24c249ac3e10b9a 0x98c13c85fd089e) (w 0x17341ed84850a42 0x23bc25e493187c2 0xabc26883511152 0x23fa477c6011262)) (q (w 0xc9c47f493785fe 0x24e624283fd87fa 0x12f420a87b707f9 0x24e415784d106a2) (w 0x235426c860b11de 0x183c300848905ca 0x24e6448860c8f6f 0x24cc30786110f6e)))) (q (q (q (w 0x214429047b78c06 0x1af4451485187b6 0x24e2499c47f0c02 0x183c3db89398a1a) (w 0x24ee23f88dc8f6f 0x127c24e81e30695 0x14243ff493d889e 0x24f6156893c8fff)) (q (w 0x182c306847f125a 0xf6c3ff848d0912 0x181c1ff84a70c06 0x242a3dbc6070f6e) (w 0xdb4131827910ae 0x1844454892d0a42 0x11fc1f085cd07b6 0x1dc43ff84890c1a))) (q (q (w 0xfbc1574857894e 0x2506290893f87da 0xcb425081e30b25 0x17324a1c401064e) (w 0x180407e884f1282 0x11fc4a1494587ae 0x215c48984890c1a 0x251242bc6110c06)) (q (w 0x250e448860d05ca 0xd443edc7db0979 0x183415782e509a2 0x180423d847f090a) (w 0x1dc449c86031286 0x24ca4a2c8570c1e 0x1224305860d083a 0x22824a3c603091a))))) (q (q (q (q (w 0x3d2450c4d106a2 0x89449a8791030a 0x9e42fe82630502 0x17341ed84850a42) (w 0x173445082af07c2 0x251c4a283db07c2 0xe7c2d888570c1e 0x181c30087b70ee2)) (q (w 0x59c42947918c22 0x24ea42bc0cb0f6f 0x24d6284861109ae 0x24b23f3c3630fcd) (w 0x182c3f382af126e 0x129c49a8913091a 0x1f6a49ac6110c02 0x143417284d106ba))) (q (q (w 0x11fc242860d055e 0x182a49bc60108f6 0x184429784d907fa 0x251c49c8937071e) (w 0x180c30389350c1e 0x122448943fd8f22 0x24e623f860d126b 0x24e449dc7e71259)) (q (w 0x180a49cc611094e 0x24de3078947126e 0xabc28889311041 0x24dc42887e70bf6) (w 0xf6c49c860f128e 0x181c300879107fa 0x10f21fec6030c22 0x17323c8c2bb089a)))) (q (q (q (w 0x11341fe81331026 0xc34196849d0b26 0xc2c23f8401064e 0x1834246860b07f6) (w 0xe7c2d887ff0912 0x24f21fec3ff0c22 0x183423f892d0556 0x1ffc24684890c16)) (q (w 0xc2c25383fd07b6 0x250c30743fd87f6 0x10743c847ff87fa 0xb4c167849c9027) (w 0xc2c4a3852e9043 0x127a49bc3fd0c1e 0x214a49cc4a105b2 0xd4425e838d0876))) (q (q (w 0x180424282af09a2 0x59c221493d8196 0x24f44a1c44d0576 0x1ffc49ec60b0c1e) (w 0x24dc26c84dd0bf2 0x1dc4308839f0b62 0x87a3ffc3fd071e 0x1e441c684bb02f6)) (q (w 0x24f43ff88211272 0x137430585f90196 0x1dc41c7893709b2 0xe7c2d883fd0c1e) (w 0x79425147ff8c22 0x251624282ae927b 0x11c23ffc7ff07fd 0xd4425e4947883a)))))))) (q (q (q (q (q (q (q (w 0x10543c888ee9293 0x11fc30682e508c6 0x13444a448ef88f6 0x1ffc29688ee9293) (w 0x24dc36c84d90c16 0x23be1fe860f0c22 0x22a42688943055d 0x1ffc300893111de)) (q (w 0x182c36c83fd0c1e 0x24dc26e85f909b2 0x59c11043fd8c22 0x112622484ee8db3) (w 0x87a3ffc02f030d 0xb4c21f48a98476 0x89414048ef888a 0x11fc36787a6926f))) (q (q (w 0x250e29483748d9f 0x24ce3d384b51265 0x10744a382f91145 0x253618583f89297) (w 0x7ec130494f87f6 0x254e15e82ae92a3 0x255616b82db0dd1 0xe340f180ad1061)) (q (w 0x22444aa88211272 0x20c6185847f1266 0x1832499c6b90fc1 0x1424307850d1062) (w 0x1472418c94f07fa 0x42412f4957896a 0x183a4adc19712b3 0x143430685091122)))) (q (q (q (w 0x1fe412e495d87fa 0x14741c684b7015a 0x11fc41089551146 0x183c13b82a90c02) (w 0xfc4185894f0a12 0x257415583fb0552 0x17ec286860d1062 0x228a4a7c3fd0a22)) (q (w 0x9dc4a7847f12ae 0x257415482ab07e2 0x17ec307860d1062 0xff428885090a1a) (w 0xff6185860107f6 0x20ba418c09f1185 0x16c42c988c3816a 0x253e056812e8b27))) (q (q (w 0x1ba4451844d0841 0x18041a188dd08fe 0x24ac154861109ae 0xff430385090616) (w 0x7cc10e48a38c1e 0x183422686e89257 0x255e24684890c16 0xd0c4ab83f311ad)) (q (w 0xff430388a310b6 0x3dc04780aa91af 0x116c374408f81ea 0xd0c46b850d0c1a) (w 0xff430388a310b6 0xff617283108687 0x239a451c3cf0ff5 0x137c42548d788fe))))) (q (q (q (q (w 0x8e4144484b8c16 0x257607c812c92af 0xaba4afc48108e1 0xe94157496188ae) (w 0x114421e43a5875a 0x10f4168887692c7 0xefc1db82ae92cb 0xd8c17f86a692cf)) (q (w 0x25a6240849c8d4f 0x140a4b5c0fb04a1 0x25be24f896d82f6 0x12724b8c47f0896) (w 0xe3c23f844b0d9a 0x97c04d81fa92e7 0x7c4111497584b6 0x24760a8891c92ef))) (q (q (w 0x140a4b8c9710685 0x25ee2298979847a 0x25be23f845912dd 0x212a4bec02f01e9) (w 0x25c6307850912e2 0xe8e15582ad0745 0x17e24bfc48d0e8d 0x1dfc3744981816e)) (q (w 0x183c28488d49307 0x17e24b8c9710c1a 0x137c271860b12f6 0x25c61a1860f12e2) (w 0x14e221bc4370441 0x114c1a14985871e 0x26261c78402930f 0x261c4c483270e4d)))) (q (q (q (w 0x138430283a50c0e 0x18041a189710c1e 0x10de27d8436930f 0x262e284897f0a5d) (w 0xd0a4c6c3430c1e 0x10f24b9c97112e6 0x25cc21189650702 0xc2c3008987131a)) (q (w 0x21aa4b2c60712e2 0x2594425486b89be 0x262a425c60f0a12 0x212c1d5860509c2) (w 0x259630789710686 0x1f3c1d1877f12d1 0x25c41a1884b0c02 0x181427088dd12ca))) (q (q (w 0x14244b8884b0756 0x2242425c3430c1e 0x224246ec6b505a2 0x8f42fc496585b6) (w 0x237427f860b09ce 0x13343ec84cd12ca 0x12f24b4c3431096 0x1804216841f06fa)) (q (w 0x98c13c890a883f 0xf6c1f0851f0b9a 0x1d1c27f83ff044a 0xd0c266838f083e) (w 0x13943a3441f9096 0x242e11e84fe8e8f 0x181427485f90e8e 0xd0c42584cd083e)))))) (q (q (q (q (q (w 0x1f6220fc9690c0e 0x212c20f8747899a 0x31c471441f8686 0x25a60f9825c91c7) (w 0x107c42588dd1099 0xe942418882909b 0xd0c1c786070c02 0x7cc4c048839096)) (q (w 0x224426083bf0b62 0x250c2fd8379069a 0xacc426838f0a22 0x107c4b288dd0c16) (w 0x18144258343099a 0x107c45945fb9106 0x1d1c2fd860d0912 0x12fa20fc3431096))) (q (q (w 0x10542fdc4bd11c2 0x139c297484d885e 0xacc272884c9107 0x111c1d183f30c0a) (w 0x13f4228860b12fe 0x107c42d83b9099a 0xdd21a1c3431096 0xba415743a3869e)) (q (w 0x212e20b842e883f 0x132a426c42108e1 0x132e25684b30402 0x124c43f85691239) (w 0x5c15a4493885a 0x24b200bc37706ea 0xf0215ac2af0906 0x15a623f89550fce)))) (q (q (q (w 0xa3a46ec2e912bd 0x201c30548e1828a 0x247615583f0900f 0xa2a426c2e31099) (w 0xcc43c949438272 0x25543f382ae8f27 0x5ec251495f88fe 0xaa415683c092cb)) (q (w 0x25ce41985f892e3 0x9824bfc44f1015 0x21c4403498183ee 0xf4c249884c930f) (w 0x183c28483430a5e 0xe3c3b8847f08be 0x183c1a784e107fe 0x79c25943d38c0a))) (q (q (w 0xe3c4c387708927 0xf4c306842307fe 0x180430784e10a12 0xd0c30183f70c0a) (w 0xe3c3a3877087a7 0xd0c30183f707fe 0x21e21e9c60707a6 0xb04221484d82e2)) (q (w 0xd741ab487982e2 0x262e0b98442930f 0x18141a183f70c05 0x11cc1768198931b) (w 0x214623f885108e2 0xf6c428891f0f4d 0x138430383d30a12 0x180c307898d069e))))) (q (q (q (q (w 0x1214496491f8686 0x5cc21f492d855a 0x181c366844f0946 0x201c300891f0846) (w 0x1384284891f0c1a 0x140a403c60f131a 0x180a48fc453048a 0xf4c303834310a2)) (q (w 0x183420b84ca90a3 0x247c305842110a2 0xe542b585b10b0e 0xe3c1c987710722) (w 0xdc4270834f100e 0xf7c1ee8509131a 0xf4c30385ff0c12 0xae44b143918c1e))) (q (q (w 0x116c19a86e88ad7 0xd0c30183911122 0x1dc6229890a8c13 0x222a403c8b7055d) (w 0x5ec0958833015a 0xf6c28f884f02e6 0xabc15c898a90a3 0x1804251885109a2)) (q (w 0x59c4b942b9889e 0x110c268851f109e 0xae419a8319055e 0xfdc30283db0c02) (w 0xf4c1c88931089e 0xae61a186030c0e 0x181415c88c90c15 0x14341a1860307ee)))) (q (q (q (w 0xdda15cc6090c1a 0x1b542974391869e 0x1826372825c87a7 0x1384427c0b50721) (w 0xad638482b490a3 0xae41a183f50c05 0xd0e0f084a28573 0x184429a85fd08b2)) (q (w 0xd9427f488b8a62 0x121415782431123 0x180416b84591016 0x14c430885350bfa) (w 0x145414448c99116 0x126412185051217 0x222c46484591016 0x14c430885350bfa))) (q (q (w 0x242c27f45058c0e 0x13f2445c1e10486 0x1ec2464c51b0d4e 0x2054306490b83da) (w 0x146c27b849c9263 0x213c3074963890a 0xee41de885b0b62 0xfcc302838f0a4a)) (q (w 0xa3a2d8c2b90a0a 0x24ec24b884f8306 0x17f41a182db10b6 0x102c2d886110a66) (w 0xae42828405081a 0x1416445880a881b 0x17f40a081430b25 0x141622c85048b27))))))) (q (q (q (q (q (q (w 0x183c4b7884b0c19 0x115c30588cf0566 0x149c29284470896 0xfcc30283f50c06) (w 0x14142fe85350c0e 0x25922d8c2b9081a 0x13f428184d30efe 0x14d430385b10c17)) (q (w 0xae430085050bfa 0x126c42745b1881a 0x14cc2c9449b8826 0xfcc30283f50c06) (w 0x16c430885310c0e 0x116c38445938572 0x103430085930936 0x14cc2fe85310c0e))) (q (q (w 0x126e15c85b10c22 0xb9420685271159 0x126c405847f0c1a 0xfd430185330bfa) (w 0x16c430885310c0e 0x14cc2fe88f50572 0x14c430383f30c0a 0x103615c85b10c22)) (q (w 0xfac37489310b99 0x126c20683db080e 0x14c430383f50c06 0xae615c85b10c22) (w 0x10360118099001d 0x189224dc8370b9d 0x65423a45938a1a 0x17361f085388b63)))) (q (q (q (w 0x18a2306c1890369 0xf842004611845e 0x213e0c982609097 0x165242dc3950805) (w 0x19c096488b83ba 0x233e0e6853e915b 0x23d608081030a79 0x54a39ec3410e79)) (q (w 0x137c4864931839a 0x122c0eb85f892e7 0xb6c37486250ede 0x262c251498d85ae) (w 0x113c31284870c46 0x263e31284870c46 0x3f42fc88191115 0x173c1fb861b0922))) (q (q (w 0x24b415a83ef0ad2 0x1f9c30c895f131a 0x24bc3d342b588fe 0xad422584f70842) (w 0x1ba423f895f0942 0x12f215ac98f0c32 0x257a27bc36506ba 0x123430d861905d2)) (q (w 0x1b5c30947e78c46 0xd7426086e51117 0x11d2496c61906ca 0xabc24084a1037a) (w 0x1540398075125a 0x186c2fc87e7064a 0x1864311848d091e 0x1f9e15a898f131a))))) (q (q (q (q (w 0x186c0dd84910bf1 0x120446e84a10e6e 0x107422284f7055e 0x263430c82b50fce) (w 0x9dc12f41bb931e 0x1f9e02a812c856b 0x2062496c06d038d 0x16543948613020a)) (q (w 0x6ec1a0830105ee 0x1e9a497c4910bf2 0xabc1b281bb0d4e 0x24be30c898d125e) (w 0x24be49783f50c35 0x26224c7c42108f1 0x262630f83270a4e 0x184a497c1bb125e))) (q (q (w 0x52407649918d5e 0x262619c89889327 0x1894244861b0376 0xd741aa41bb925e) (w 0x1c9e2258726925f 0xab430c8331100d 0x265e0b1843e932b 0x257a4cac98d1329)) (q (w 0x7224cac9950c32 0xfd41e04999833a 0x1a9c1578303113e 0xafc4c6861906c6) (w 0x265431284870c46 0xfd44b8499b8376 0x18942438623057e 0x128a4b8c1bb132a)))) (q (q (q (w 0xa0c0e5899d889e 0x189424386230a4e 0xc8c0e3499f932a 0x10e60ed84a30872) (w 0xabc1b2899b0a3d 0x267c1318619131a 0x121c31184390c2a 0x2654312848b0bf2)) (q (w 0x128a21cc9710376 0x121c311844b03ae 0x122c2fc89890872 0x100a21cc9950c4a) (w 0x25c60ee8595065a 0xabc1b183650f4d 0x263424486250c32 0x12824c4c4390c36))) (q (q (w 0x25c424486250902 0x263624885f90a4e 0x25c424f843508e1 0x12040dd898d05ee) (w 0x188c24885f91312 0x186c2448625091a 0x6ee1c785270872 0x1234311840b11fd)) (q (w 0x10e430d81bb0c3e 0x186c244862508fe 0xd7444441bb8872 0x11cc17d82ee886b) (w 0x7dc12e443988f2 0x262629a852e92e3 0x24609280910251 0x2636037806b0e21)))))) (q (q (q (q (q (w 0x96a4cac1630385 0x1f2a4cdc25f0136 0x13841c8499f8606 0x268617283d68723) (w 0x132610085870991 0x6da2c3c18f08c9 0xbdc1a549a382aa 0x269e04b800e934b)) (q (w 0x25424d4c1f90989 0x5b411049518322 0x73c19d85a29357 0x26be1618444935b) (w 0x110a4d8c19908f1 0xafc22249b385b6 0x26d63898284857f 0x14744dbc30307e1))) (q (q (w 0x72c0d949b98a3e 0x26f60c7824c9377 0x26fe00f80210889 0x128a4e0c1550371) (w 0x56434549c38306 0x271e225843e938b 0x10fc43881751121 0x1de605b87789393)) (q (w 0x20221b5c2d106d5 0x105c25749cb84d2 0x273e22b849c939b 0x147417c887d08ed) (w 0x17ea23bc4830a36 0x27c23b829f074a 0x13dc26684bf097a 0x11e223bc4cd0fb2)))) (q (q (q (w 0x167a17dc47305f6 0x4ba43ec06700ae 0x274e05989d180ce 0x17624e2c9c50c3d) (w 0x275e31889d581f6 0x19124ecc17b09fd 0xfc48c49db80ce 0x97c4cd81c50386)) (q (w 0x27761a784b09233 0x148428e836909a9 0x2786196840093bf 0x191a4f1c8ef0589) (w 0x10fa4f2c64d0566 0x5d40e149e7883a 0x5d40e049e982f6 0xe7c2d641c182f6))) (q (q (w 0x1dfc25149eb8bca 0x18d41f085d093db 0x27c623f849e93df 0x174a4f9c16b0445) (w 0x7ec12e49f5906e 0x27e6266851c93ef 0x47c091830500a1 0xc160c98438823f)) (q (w 0x1efa4fdc19308f1 0x27426047bf85b6 0x9d414649fd92e2 0x28061f9835493ff) (w 0x26fe4df816f038d 0xaba501c1611259 0x71a1a2c33f068a 0x269c502c01d0046))))) (q (q (q (q (w 0x2826110821d140f 0x24fc17f870907e1 0x5e427f4a0b86d2 0x283e156834a941b) (w 0x28460e380410339 0x5ec509c17513d2 0x285e13a8288942b 0x148250cc5350509)) (q (w 0x127a505c51d1416 0x14444834a1b8896 0x28760bd84a4920f 0x258a50fc1e1142d) (w 0x1472510c7cf067a 0xd1c1574a2388fe 0x289e26f842e944b 0x28a631f83970b69))) (q (q (w 0xe5e1c983970b81 0xe5c2e583950d21 0x19fc1cf85be872f 0x70a1cbc3970d12) (w 0x25c0fe40418082 0x57c515c221043a 0x28be0af8220945b 0x71a373c1950dcd)) (q (w 0xc1c02840418082 0x48c09485210076 0x5fc0bc81c69463 0xe3c28183969467) (w 0x28de0b18562946b 0x97412f8191134d 0x28ee01e80529473 0x186a51ec6dd0a5d)))) (q (q (q (w 0x122c2974a3f80ce 0x1b8e24586e29483 0xf0a521c27b0a41 0x108a522c2a9055a) (w 0xa7c20644238542 0xdfe1bf8434881b 0x132221ac13d1091 0xcd44e744a98952)) (q (w 0x27ce06789f28993 0xe8a1d3c3a71141 0x143c2c343a389c2 0x219e1ca88668b0f) (w 0x100a450c53111b5 0x14cc47348db8a62 0x1e4001807a948f 0x35400280d680f3))) (q (q (w 0x11cc02482ee80f7 0xfb41d340d588e2 0xe9e0fb89fc81af 0x25422c3c48b0b0d) (w 0x122440b49518012 0x243e26d890e902f 0x57c4feca110385 0x292e0aa81c69493)) (q (w 0x882526c4470861 0x11642814a4f803a 0x294e2668a0c94a3 0x17ea52ac09d0989) (w 0x1240cc4a578fde 0x296623984710093 0x12639b8049128d 0x13fa39bc1731455))))))))) (q (q (q (q (q (q (q (q (w 0xd3c1ec4a5b8896 0x278e4f1844494bb 0x10252fc0950215 0xc1c0294a6182be) (w 0x298e0af81c280a7 0x972532c3830785 0x11fc47b4a67812a 0x1eee0f087ba94d3)) (q (w 0x127a535c0cb043d 0x15342b04a6d88da 0x158612187328a9b 0x266c12f80470215) (w 0x266e0588000808f 0x96a537c1670841 0x8c10f4a7183e6 0x1192539c1f31256))) (q (q (w 0xb0c2214a75882e 0x11742814a778ac6 0x29ee0ef814494f3 0x140a527c01f149d) (w 0x34a16bc2d905ae 0x25410f42d9877a 0x5b410e4a7d84c2 0x2a060b389e294ff)) (q (w 0xffa541c173142d 0x5041474a858726 0x5d42214a878482 0xe0c1c585031513) (w 0x27243e84a8b8896 0x13023e8c44b10e2 0x8ec51748319062 0x2a360b081c29393)))) (q (q (q (w 0x2a3e33b81590c35 0x2a46247848b0d35 0x226e26f84171135 0x116427f85151015) (w 0x133427f4a9390ca 0x63c2458466952b 0xb943394a978a1e 0x2a6e28782509533)) (q (w 0x224a54ec50b0eed 0xb944084a9f88ae 0x2a8e13a825a9543 0x2a960aa81890385) (w 0x16fa553c4e70d39 0x84a554c0c10166 0x1892555c1ed09c6 0x14ba556c613031e))) (q (q (w 0x14c441f4aaf8a62 0x1c0a41fc6350b6a 0x142558c58507c2 0x2ace09481230076) (w 0xc00f819d0389 0x2ade07e85d0956b 0x2ae62da80b50c65 0x2aa42d980b50c39)) (q (w 0x18941fe861a9577 0x2af602b87ae87fb 0x174455fc0570769 0x2b0e0f686a49583) (w 0x2b1631481590d3d 0x1aa6245818f0d51 0x442563c33b0945 0x852564c00b001a))))) (q (q (q (q (w 0x3ec4434acb8182 0x2b3e1138280959b 0x3a568c1650441 0x6da062c0c50192) (w 0x14ba569c49100ce 0xed42ee4ad5891e 0x2b6602b812e95af 0x1ba23eac34f0fa9)) (q (w 0x15ac1574adb8f26 0x138c274868695bb 0xacc172869a95bf 0x19e2570c3130622) (w 0x20a571c4910916 0xa32043c08702fa 0x1cca0ecc14303b2 0x7cc2604ae5846a))) (q (q (w 0x18fc0c986a295cf 0x4aa574c5110a1a 0x8b413f4aeb9576 0x71a576c52504ca) (w 0x14d43e14aef82c2 0x2bce19c867f15e3 0x41457ac0570259 0x2be602a86d695ef)) (q (w 0x20f257dc75b0a5d 0x4c0ae439b8736 0x1be2009c1b3036a 0x41c12e415d820e) (w 0x2bf647782ae907b 0x4e29f85550025 0x139c56f841d0d05 0x2bfe0ca81c48aab)))) (q (q (q (w 0x26623b1c0690ec5 0x58c4e3499980ea 0x11d2581c41d1603 0xd52582c48105d2) (w 0x218a583c4c5119a 0x28444ca4863826a 0x2c2640c85a09423 0x93a431c1d310c5)) (q (w 0x220c3414b0b8fd2 0x259c46f82ae9107 0x237e4068341068e 0x1aba3ebc7d70511) (w 0x116454a4b0d9576 0x2c461128713161f 0x2c563238b138502 0x2c5258bc44f13e1))) (q (q (w 0x4dc323867f0a6a 0x148449c893e9633 0x121c0b186829637 0x2c7623f868513fa) (w 0x98c0eb865b1636 0x72c5784b199632 0x147c18189669637 0x1c4c266850113f2)) (q (w 0x72c58d8285044a 0x2c6e32385350cb6 0x2c52278c4c709e1 0x2c56323853504c6) (w 0x11fc36e88fb0d09 0x18cc28f8521099a 0x130c44480f291f7 0x27f451b8033142a)))))) (q (q (q (q (q (w 0x1dbc49c851308fe 0x23ec1f6893f0232 0x2c5432385350cb6 0x4dc33f8b191636) (w 0x146c26887928233 0x24e4227893f0eb6 0x196c58e84a1093e 0x281403b44c383ae)) (q (w 0xabc1e0834101ea 0x134402087930efe 0x60c0bc8a33030a 0x127c49c851b1102) (w 0x12fa1e0c65b0942 0x145423f89fd146e 0x146449c43c18782 0x75c32d83c1127e))) (q (q (w 0x29406c43c18232 0xcc55a80f501ee 0xabc4fe8a150ede 0x1484268848508fe) (w 0x128a3adc65b0a3e 0x196c22683f90f26 0x19fc28885351106 0x1d6c1f6893f07d6)) (q (w 0xf0430e86330cb6 0x191c08c84c303ae 0x14ba1e0c27b0233 0x13343c144c38a66) (w 0x19fc29a851f0eb7 0xd7c1f847838c8e 0x1e0c28e83030982 0x1d6c32385db04d2)))) (q (q (q (w 0x176c134867f0a6a 0xbfc250475b8c8e 0x158c4b3847f0f4e 0x133439a844b0a02) (w 0x196c1128713152a 0x140423f8a128f07 0x1a2426689f9077a 0x191c3c182810a66)) (q (w 0x9a40eb83c10eb6 0x191c31981190bb6 0x2aec35786328233 0x1d6e0bc89fc8783) (w 0x10fa08cc1190781 0x121c34143c182fe 0x220e4b385028f07 0x914242888988b2))) (q (q (w 0x1a1a509c65b11f7 0x18cc0f381ed0232 0x144446241198c3a 0x2c5622b89ec956b) (w 0x2f429b803904a5 0x1444095812d0172 0x1a0432c853f020a 0x2ad413382650bde)) (q (w 0x18cc08c86470c3a 0x142c0f68b0a8073 0x2c2e266851e8233 0x8ac14581410b7d) (w 0x27c450a4b19844a 0x218c5864b1b8306 0x2262586c0390c66 0x14441f0852f163a))))) (q (q (q (q (w 0x16fa44cc5310c66 0x22642ed4acd959a 0xe40e986dd161a 0x2b3244cc6890cfe) (w 0x187413c85db150e 0x2b340ec8b08959b 0x22641fa8671020a 0x226601c863303a6)) (q (w 0x1a0c566c4531529 0x2262584c4e715be 0x2b5201cc0390a0a 0x834126489989ce) (w 0x10542c341b38366 0x9361a080d4841b 0x107435a88dd0fa1 0x1f4655d82148d6b))) (q (q (w 0x2b1a3d2c7a50d0d 0x139c4c44b0d83ca 0x191c33f8511091e 0x262433f4b1d8c3a) (w 0x2c8624784e7163f 0xe43028b1d0c65 0x12623f8048963b 0xe4302848b0d0a)) (q (w 0x19fc29a852f1647 0x1e9630e86330f4a 0x1e9429781ad04fd 0x19fc29a80390c0a) (w 0x2c7436e85110d06 0x1e9631986470e26 0x286c3b7835d1289 0x63c0d981cb10fe)))) (q (q (q (w 0x1cd426085550d0a 0x6ce266865b03ce 0x155630e855508ed 0x6cc2aa89bd0d09) (w 0x2c8c341861d0a5e 0x181433f85350d06 0x1e4a0d9c6330072 0x227c4648b2589a6)) (q (w 0x1cec3388b2788fe 0x1cee341865b0922 0x2b7c52086850a5e 0x181430e81b31653) (w 0x6ce33f85350072 0x1a1c23bc41d08ed 0x6cc287850b0d0a 0x18cc58e86830f4a))) (q (q (w 0x14d456a41b38c8e 0x24fc2268ada8f4b 0x19c423f852107da 0x196c24584910d0a) (w 0x1e94341852f15b7 0x19fc29a80390c0a 0x6cc13485db04c6 0x144436e86470c66)) (q (w 0x161c3424b1d8c66 0xfb42fd8415083a 0x13344fc8b0b08f6 0x1cec3424b2b8d06) (w 0x2cac594473b8916 0x98c33f85351642 0x2c7428882690bb6 0x187431986470366))))))) (q (q (q (q (q (q (w 0x2b6a0d9c0390c0a 0x2c8c343811904f2 0xe4302861d0c66 0x2b54341852f0366) (w 0x14c436e80390c0a 0x18cc288867f0d12 0x18402e853c8233 0x6cc282811880bb)) (q (w 0x19fc557868880c3 0x7e208cc48f09ce 0x141408c453d813e 0xe4302861d0366) (w 0x2c7623f89de8233 0x18142458b230d0a 0x18603082630072 0x14ba590c4d10a3d))) (q (q (w 0x1a2436e853100c2 0x18608c86830cfe 0x144403085050365 0x11fc25040618c66) (w 0x6ce24784c28233 0x73c2d083490231 0x14cc342827f0396 0x1a1c59184c29653)) (q (w 0x191c0d9868303da 0xe430286890dba 0x2ca2596c6330c3a 0x191c3898b2d137a) (w 0xe430280610d12 0x134457e49bd8c66 0x12bc3434afd883a 0x14fc2a8815115fa)))) (q (q (q (w 0x17bc340859d02aa 0x131c34286830cb6 0x1a14290851f0906 0x2cb452083eb0366) (w 0x99c13482650bb6 0x191c29989bd04c6 0xe4302861d0c66 0x54636e868900c2)) (q (w 0x18142478b230d05 0x22943bf41b38072 0x196c0f0847f0232 0x21ee0c7887a895f) (w 0x7b434384af0d0a 0x12bc34349bd8c3a 0x1f463e8861c895f 0x1f42475c14111d5))) (q (q (w 0x1f4613188eb0dba 0x9ac0f482e71021 0x19641ed83eb0bb6 0xd0a135c5ef0d02) (w 0x13443bf82af089a 0x196c290851f090a 0x5640ab868304d6 0x98c25786850fa2)) (q (w 0x18740f68687137a 0x8944dd828e82af 0x9ae11585bf0282 0x92c0f480650261) (w 0x1964135818d0316 0x82410385ef0d02 0x6cc0ab83f50ce2 0x187431981ed0d0e))))) (q (q (q (q (w 0x1a2403080390c0a 0x2aec109406582a2 0x231413188eb0c3a 0x18cc46282631632) (w 0x1b7434480610c3a 0x2a72032c06502a2 0x10543cf4131820a 0x1a1423f879d0a3a)) (q (w 0x98c1298189031e 0x55e19c84a282a3 0xef427e8a13153d 0x41457584cd0cb6) (w 0x4140a881308317 0x1a1c56f861d03da 0x181430e86330316 0xe603280610072))) (q (q (w 0xe2030c2631539 0xa0201cc6330a22 0x15c41d040658a6a 0xd0451241518a9e) (w 0x63629a82828317 0x6d402d81e30b41 0x10450341b38396 0x7a60b689ab043a)) (q (w 0x71a104c7691481 0x75c58d424b863a 0xb9e0208a0884d7 0x196c0eb84af82be) (w 0x1e2a3cfc03904d6 0x24e450547d18a6a 0x282a4ddc4a111d7 0x24a410f49bd84f6)))) (q (q (q (w 0x282622c89f0940f 0xd52512c7690a5d 0x2a7e25e84f703ea 0x2bae26684bf0e3a) (w 0xf4a57ec4d70d0d 0x14444c443d38a6a 0x2c6e0bf8a949633 0x2a5458582db127d)) (q (w 0x57c0e34b238e3a 0x25ce4b986869653 0x1f423cfc79f0c09 0x60c4f84b2d844a) (w 0x1e245054b2d965a 0x21ce0c18872965f 0x2aba596cb2d0cfd 0x123c33f86330a22))) (q (q (w 0x1b54344879f0d06 0x2cce1a387c09663 0x12401c8b2d0e6d 0x12443384737834e) (w 0x14d45798b2d8a5e 0xcec5964af38cfe 0x282c57981cf0b42 0x142c39b81191272)) (q (w 0x2cc4024868709ae 0x14d4319865b08fe 0x1e7c34481a70cfe 0xf4c33f47378c8e) (w 0x1a1424586330a1e 0x18cc2878b1e87a7 0xbd42144af38916 0x4a17ac58708d2)))))) (q (q (q (q (q (w 0x2bcc576818d04ce 0x19fc10285ef0d02 0x18cc0c7848b0d12 0x832009c039085a) (w 0x59c24f843f08f6 0xd1c251420d889e 0x8343194429889a 0x1a1400981cb0072)) (q (w 0x211c290401387a6 0x191c39b801287a7 0x1f0c4fc40138f3e 0x18cc4b9847f0a6a) (w 0x282239bc6830a6a 0x1a0c24787370396 0x196c11e8b228e6f 0x9a42ed8a25108f))) (q (q (w 0x123c01c828304c6 0x2baa4b9c6330a1e 0x143c1048039126e 0x105c17a42098c66) (w 0x1504423857f0d0e 0x98c13482650bb6 0x63c4b981cd0412 0x1cdc34285630a1e)) (q (w 0x17bc3408683091e 0x73629a80390c66 0x62428186c508e9 0x1e4c33881b3047a) (w 0x27c446484d30cb6 0x1cec32d847f0dd2 0xe40e6844b085a 0xa0c0e5820c8367)))) (q (q (q (w 0x82634280390c66 0x2cac106c42310e9 0x82413182690bb6 0x18cc0e6842d0366) (w 0x4c01c867f0a6a 0x2502009c79f0c8e 0xefc28141b39666 0x127a0e6c23f08a2)) (q (w 0x19c36b42098306 0x114622d82ae85eb 0x2bea2bfc48f0e75 0x5b43de45ef8daa) (w 0x19c2d086050bde 0xe436b881900aa 0x14cc31985110ce2 0x18cc08286470d12))) (q (q (w 0x18122f7c01307ea 0x134c4b04681915a 0x1f3c11e85010a06 0x1cde32d84850d8b) (w 0x146c38484050de9 0x1dfc0eb84a08e77 0x196c39b873b09a6 0x1a042f780130072)) (q (w 0x18cc1fa81050ce2 0x22dc1dd40138026 0x8a414045ef8826 0x1a84244867a8d03) (w 0x136c27086a48e6f 0x1e7e0e7879a8e77 0xb9a423c05711f1 0x256243ac00702d6))))) (q (q (q (q (w 0x113c56348b78322 0x2586465862892b3 0x3e449449738bca 0x15c54881b69413) (w 0x5540b38197039e 0x1db410e87030e46 0x1c8e130823b10aa 0xdee149829706f5)) (q (w 0xa0a512c4590945 0xdcc0954aeb839e 0x1534138437387fe 0x1a74471858284e3) (w 0x1ed22a6c4e509c2 0x13843134aed80e6 0x13a444b4af389d2 0x2bee4f08594912f))) (q (q (w 0x280a58fc06711f1 0x276c0974a0383aa 0x1d40e44b2b8572 0x2cce46585dc9663) (w 0x123c2638a5b0d15 0x13841a7852f0962 0x12c60f381f30d1e 0x87c08480c70e05)) (q (w 0x10fa59ac76d0e46 0x15c2c84b37896e 0x16aa59cc8cb11f2 0x88259dc3ff0726) (w 0x123c33b4b3d82f2 0x20ac2f24b3f8922 0x2d0e22984429683 0x19445a2c3930721)))) (q (q (q (w 0x8a41094b478ca6 0x45412e4b498182 0x1394311411b8236 0x89c3f94b4b89d2) (w 0xd8c16d83c28fe7 0x128a5a6c50109fe 0xcec5a7c45903c6 0x2d4e1b883f896a3)) (q (w 0x18463c686110b65 0x1e363c687c90b6d 0x140a3e4c3711575 0x7545944b558896) (w 0x57c43681c696af 0x1ad622586b496b3 0x41c08a8b0b03f5 0x9145284b5b84ee))) (q (q (w 0x49c241805096bb 0x7ec00480a50336 0x2d72093cb0b0a42 0x25c0794b5f871e) (w 0x1c7426981fb115e 0x2d8601782450fb2 0x2d8e30a88470b31 0x3e45ad88330935)) (q (w 0x2d9e26685fa96cb 0x24fc150800d03f6 0xefc1db83f7024e 0x9dc099825f16ba) (w 0x2c2c4db89f896d3 0x158c5828966936f 0x2a542fd84530542 0x2dae1db83f7099a)))))))) (q (q (q (q (q (q (q (w 0x2da45b6cb510291 0x174a5afcb5f16ca 0x211c2d14b659196 0x2ccc30f813316d3) (w 0xae45af8b338c3e 0x2dbe23f819a96bf 0x46c12d87210a42 0x14343504b7184ee)) (q (w 0xa7420f4b738a12 0x2d9430a441f88e2 0x2d7c5b88b6c96eb 0x2a46548852e96bf) (w 0x14245b9895b0b05 0x29425bcc52f16ef 0x2dee1c78a51847e 0x12c634785090961))) (q (q (w 0x128a5bdcb7b16bd 0x5e40b98b7d8d9a 0x8fc52880e70442 0x12c60f984b094a3) (w 0x153434e895b0419 0x8fc3b684e509c2 0xae452884b08a9b 0x12c65af8b7b047e)) (q (w 0x87c10e80e70e3d 0x2d7c11f84b10e3f 0x294629a8b628963 0x4cc5288b690c3d) (w 0xabc242852094a3 0x134c22b8b5f927e 0x258a5b4c5010a06 0xedc4b3893f0f26)))) (q (q (q (w 0x190c5bdcb69077e 0x2dea5bfc23f0a6a 0x294411f8b7f0cbe 0xae42588b6d04ee) (w 0x294624787ae8963 0x73c5ad860d04bd 0x183613b857f00ae 0x73449f8a130a41)) (q (w 0x14bc3b481cd8d06 0x18340f986870a12 0x4cc2d0857f04ee 0x183629a865b0572) (w 0x120c174825508e9 0x1c741db8967136e 0x142428686870d0a 0x14ba174c3f70cb6))) (q (q (w 0x18742bf82e91612 0x3ac5b042e987ee 0xfdc33f853505d2 0xf8444a897a81d7) (w 0x1a1c48487690d06 0x7cc29a85db0afe 0x18340a480eb07ee 0x12c433f86470572)) (q (w 0x20c449740eb87ee 0x1554266871d0982 0xba61fb861d15be 0x242434388950e39) (w 0xf8415c857f05d2 0x2dc42ed824507ee 0x1c7a174c3f70cfe 0x14d407582e9047e))))) (q (q (q (q (w 0xfdc258867f0c8e 0xba65a4869e81d7 0x11fc4a38317148d 0x2b642d585a70452) (w 0x304247848b05d2 0x16ac5a285a885d3 0x30429782e915b2 0x107c0b488ee85d3)) (q (w 0x277c4b8841d0e22 0x256c290811507da 0x122c311862508fe 0xba42978277091e) (w 0x1b6c0f3873f0572 0x2d2442385aa822b 0x24e40bf849c85d3 0x1484268893f0f26))) (q (q (w 0x1c44003847f0a3a 0x189c31281f712b6 0x454284850d05d2 0x9dc36d81e70572) (w 0x3ac09982b916c6 0x2d2446585e4822b 0x126a20fc6db03ce 0xfdc20f84b18e2e)) (q (w 0x232c30a441f8e7e 0x45420f8b748aab 0x11fc351411581d6 0x14bc306c48b083f) (w 0x169a38fc6a50a12 0xa5c00b483188fe 0x15ec2be85670a9e 0x131c2778449084e)))) (q (q (q (w 0xf7c1ee832f0a3e 0x20c41ff88b107b6 0x5e1c9848f0916 0xcbe297885516ed) (w 0x1cec15c871f002e 0x193a224c27713be 0x14bc2a7c48b08fe 0x112439d86510a12)) (q (w 0xae4099827713be 0x15ee19d88fe8893 0x17822bec2ed08e9 0xe4c23f871f906e) (w 0x1a7a509c41f11ff 0x2154007457b8af6 0x11cc23a82a105da 0x9542bd83930e3e))) (q (q (w 0x123c2458a1313be 0x1a92584c1f103e6 0x20dc2f14b459212 0x1cec5a283931212) (w 0xae45848b6183e6 0x7cc0f884490292 0xc2c075873f022a 0x96c3908b6e822b)) (q (w 0x2c2619d8a468893 0x23fa5b1c3930e3d 0xc7c41248ff8916 0x126a18fc41d128e) (w 0xe4c47f8a470452 0x23fe15c833b12e6 0x193c060831f168d 0x23fc30a854f0c9a)))))) (q (q (q (q (q (w 0xc7e15c848f0916 0x14bc286847f0bc1 0xe4c24d86db1196 0x126c1148b08928f) (w 0x126e4b98393128e 0x2dc40a4831f16ea 0xc7e08a80eb0e7e 0x15f24a3c1670ac5)) (q (w 0x11b4262457d832e 0x96c390810b013a 0x2824130497384ba 0x12fc11d846d043e) (w 0x1a8a4b9c9730a2a 0x2d144b98a099166 0x15ea306c2b90c1a 0xdcc297457b891e))) (q (q (w 0x21543b6858892e7 0x1434351857d0476 0xdcc306857b12e6 0xae42f283e101fa) (w 0xae42458a128af7 0x20ac45985e08c1b 0x2b423f8b4589b6 0x1c7a306c60d1152)) (q (w 0x161238fc2b90916 0x161645480c70186 0x2d1e41580ad1151 0x1c7e38f857d0b0a) (w 0x1e243efc7df0a39 0x2d14056821f044a 0x16125a2c39309b6 0x1c7c5a2857d106e)))) (q (q (q (w 0x78c08c471f8726 0x1c7a5b7c33b16db 0x174a2bdc57b0c1a 0x2dc40a4857b168e) (w 0x3ac39f8115063e 0xc7e286868c822b 0x14bc2bdc47f0ee5 0x7cc34789df0a12)) (q (w 0x1c7c11d8b348e3f 0x92409986fd0b46 0x2d1e5b78772966b 0x2dc60f9868f1226) (w 0x1d7c5b889291151 0x1a445998b350292 0xfdc08a86490e36 0x456075873f0572))) (q (q (w 0x2cce323879f0b41 0x122c342833b11ad 0x2dc65b7868491af 0x2ccc46b852f0a1a) (w 0x191c30e87130dba 0x3ac39f81150d12 0x1a0a599c3f70572 0x2dd613b848f15b6)) (q (w 0x1c8408388550df1 0x244c34381f304ba 0x1a240a4827716ea 0xae4075873f022a) (w 0x2dc25bacb3307ee 0x24a25b8c3f70916 0xfdc09985db01fa 0x244c34381f31152))))) (q (q (q (q (w 0x1a245998b7516e2 0xae4075873f022a 0x49c12e40eb87ee 0x19e4283867a822b) (w 0x11640f1849e824f 0x2cce07583f89253 0x120c4b34b7586e2 0x114c2fd85630542)) (q (w 0x9143ec8a95076e 0x11fc5714b7b899a 0x2e06286867896ff 0x22525c1c8b30c9d) (w 0x24242d4489587b6 0x24a647d8928970b 0x2e1e33e879f0b3d 0x113c43b4b898c36))) (q (q (w 0x2e3622d84a29717 0x2b4611f80c715a1 0x3a5c7c4e11211 0x7cc0b284d5054e) (w 0x2c5a5c8c21f0442 0x2b8c247867703c6 0x19c1da4b938922 0xdb61b688ae972b)) (q (w 0x276c5cbc3b50ba5 0x2e6e01f810a9733 0xe32575c26315d5 0x2e1c3224b9d858e) (w 0x25bc5714b878c36 0x2e86266887e973f 0x294427186770cf6 0x11fc4fc4ba38a5e)))) (q (q (q (w 0x2e8c2848b810cf6 0x19142cf81cf173e 0x9dc15c887d0c36 0x16945d085a8973f) (w 0x27e25d1c4e709c6 0x142428685a91062 0x12444f08ba30a5e 0x16625d1cafb0572)) (q (w 0xf1c2654ba593c2 0x109434b84e30a12 0x15cc2b882a30ade 0xbcc1ac82cb0742) (w 0xc441898403052a 0x97a1acc491065a 0x112208ac277022a 0xf6c290811516b6))) (q (q (w 0x52413b8b9f1746 0x4560758b330762 0x20c437484f10a39 0x100428683270b4e) (w 0x16ac11484dd0a5e 0x124413b8afb13c2 0xae45c382b9174a 0xb943cd841e8743)) (q (w 0x124419681cf0622 0x10964598830878f 0x12441e385ab09ba 0xff21e3c3db0a42) (w 0x1654196849108fe 0xf1e1ed8521078e 0xcb41fec3c90a5d 0x12441e385990e5a))))))) (q (q (q (q (q (q (w 0x21f413b8b870742 0x1a221e3c2b90292 0x4541e344498f3e 0x25bc327411581d6) (w 0xcb402d831105ca 0x191c32285990762 0x454293873f0a6a 0x45615c8b7501d6)) (q (w 0x24e21e3c65f11f5 0x148449f845712da 0x9dc32f83b1078e 0x2dd408a867f0292) (w 0x1cfc3cf86908997 0x192430f85a30996 0x1c7208ac2b9022a 0x116437644cb848a))) (q (q (w 0x15be1fc824509e3 0xf8e1f283e30ad9 0x19dc290894b13bd 0x195c571848f16fe) (w 0x78c1a0811887cb 0x148428e836907e2 0xf942978b8108fe 0x186c33e84dd0266)) (q (w 0x191433e82290f12 0x173a2b8c73f0c36 0x234c2f04573876a 0x1e825adc4dd15f7) (w 0x464290851d0682 0xa140e58b5b08fe 0x2e543d0c5e50452 0xae403385730572)))) (q (q (q (w 0x2d6e15c873f1732 0x2e1e03383b50bc9 0x19c5c386810ae5 0x1cfc5ad82631732) (w 0x15bc2b885738572 0x3ac15c81150266 0x1bb40658b3c822b 0xfe25adc23f0ae3)) (q (w 0x45411f80eb0ae2 0x2e6627682848ae3 0x29c43f081891381 0x19ec0f98a6a9383) (w 0xf941428913044a 0xae433e859f039e 0xbcc1ee8150973f 0xc4420084030596))) (q (q (w 0x1a442d5832d0626 0x546248866d0d32 0x277c19684ed0849 0x29ac0f9840107fe) (w 0xb2e2488285044a 0x16a2179c0cb1381 0xbcc16581cf1226 0xae443e8b9f0922)) (q (w 0x9c0b382c68597 0x1eb426a838d0556 0x32c53582210aea 0xb2c1ed851f0476) (w 0x2e7c248887d05e6 0x1a3a165c2b904ee 0xb2c59a82f309ae 0x9dc5cf849102a2))))) (q (q (q (q (w 0x15c439f811501b6 0x3ac599887d0292 0x19420a8cb750572 0x194c45481f31226) (w 0x1cfc07581510ea6 0x45459980cb0ae2 0xb2e0f988a882a3 0x2e4c48984258cf6)) (q (w 0x15d606582b90cfa 0xb2a4e0cb870571 0x244c2f14b358196 0x2cd403383b50922) (w 0x270615c89c116eb 0x8ec0f187650441 0x3ac4e085748ecb 0x45459985710e7e))) (q (q (w 0x6ea075c1510266 0x211c2cb411591f2 0x414288897282a3 0x30435785968ae3) (w 0x184a2bac7f700ae 0x2cce36b89c191f2 0x165a5c3c2b90aea 0x1fdc02b84e90d6e)) (q (w 0x4a599cb330572 0x2e7e0758b87970e 0xcec5d2c47f113d 0x2ea631c863b174f) (w 0x1b443118ba70c49 0x123c2458ba99752 0x2eb646585d09757 0x209c2e74baf8c26)))) (q (q (q (w 0x2ebc2b8851107c2 0x2eae15c85351756 0x187c5d7c6d10c69 0x4cc5d5c0131756) (w 0x2ec61fc80eb173e 0x2c7e3098b1f0c61 0x3044e8881b0bb1 0x3ee07d812c9037)) (q (w 0x16520a8c1510c25 0x173a5d9c6d115ee 0x1b445d64bb58b9a 0x2ee60d7812c976f) (w 0x2edc30f87171769 0x2ec45cf81330026 0x1b4430a4b9f81d6 0x3ac5cf80130c56))) (q (q (w 0xc5c35f8792973f 0x11fc35fc6e909a6 0x18e431d844b14b6 0x2cf25d8c48f0916) (w 0x18f438e8a9501ce 0x8fc5d8852f0a12 0xedc21b85fa967b 0x133438e8a9501ce)) (q (w 0x139427086390c7a 0xfe411f8013167a 0x39e07582b9173e 0xa14136826f0461) (w 0x112c35f42318506 0x16942d3883114b6 0x14b429589dc886f 0x2cf657b84368d7f)))))) (q (q (q (q (q (w 0x8fc15c848f0916 0x169456685a8976b 0x144429784e509c2 0x2ede11f82b900ae) (w 0x17ea486c4e11219 0x133459183b70542 0x2edc36b4bbb8e3a 0x2e7c0758013176a)) (q (w 0x2e9c2f04bb581ce 0xa0a3a7c2690e9e 0x122c082874f1772 0x178a3a7c2b9091e) (w 0xa0c1318b0b124a 0x21142ef49258a22 0x24940e5833b101a 0x14442b883db07c2))) (q (q (w 0x2ed4099874f124b 0x39e07380eb0026 0x2ed633b88df0cf5 0x227a073c0e707f1) (w 0x15ec3458a5b164a 0x1a3a592c65f091e 0xa0c48682631776 0x8fc2d18149039e)) (q (w 0x26b41e384a0976f 0x177413482830396 0xae45928bb70266 0x18d45cf823f0026) (w 0x1772592c0eb01ce 0x1a3a5dbc13301f6 0xa0c48682631646 0x197c2d18149039e)))) (q (q (q (w 0x19cc2488067176e 0x8fc00982b9164a 0x3ac0738635173e 0x59c11d8a2a81cf) (w 0x243631c863b0092 0x2c8e15c848f0916 0x464592c17f0dd1 0x22c43a48327176f)) (q (w 0x18fc1c98b230a5e 0x2e7c07580130aca 0x6bc36b4b2381ce 0x2efe0b38a2a977b) (w 0x2bdc2d385a50092 0x241415c848b091e 0xae45918b9f177a 0x113c3744b9f81d6))) (q (q (w 0x11fc1e94bc18676 0x17942f083931787 0x122c141826304d2 0x2e7c0998bbd0572) (w 0xae400980e71646 0x1d242974b9f81d6 0x2f1e57b85aa978b 0x17925e4c51111b2)) (q (w 0x14442b883e111b2 0x2c8c5cf8bc90266 0x39c07580130572 0x2e7e57b85a29647) (w 0x17725e5c6350572 0x18d45e581330fe2 0x26b408c47f181d6 0x1dcc3f88bcb8396))))) (q (q (q (q (w 0x18d4288852f0572 0x39c0758b230e36 0x165c19688b081cf 0x2c8e08c86788fe3) (w 0x13ba5e6c1190bc1 0xfe2213c42b084e 0x124435b40e781ce 0x13be32f89288857)) (q (w 0x3ac37f82b9173e 0x127a5e7c5350e7e 0x2f3c0734bd182e6 0x2f3e57b859881cf) (w 0x122c3268ba70c9d 0x174c1f08571091e 0xae41fc8bcf0266 0x39c31586490026))) (q (q (w 0x4cc4fa4ba781d6 0xe4c31582b9179e 0x3ac0098ba70ca6 0x2f3a5d3c0e70c92) (w 0x3ac31582b916a2 0x39e5d3873f01ce 0xfe2537ca6f1455 0x24e44d240e781ce)) (q (w 0x269623f84750232 0x36c4f0874706b1 0x8821acc4eb0a6a 0x32c11f89a39346) (w 0xdc41d883590c26 0xfdc31881cf0922 0x278426e83fc86b3 0x278619684910a6a)))) (q (q (q (w 0xf6c1c686cf0c75 0x18f415882e305ca 0x244c18983110802 0x184c06587f1071e) (w 0xcb41ac863f13c2 0x21f431885970922 0x1b5a171c53507ee 0x1fc61fb835990fa)) (q (w 0xfdc5c44ba78572 0x1fc41714b898a6a 0xb8e07380eb0572 0x2f3e31a82f50ce5) (w 0xfdc07582b905c6 0x2e542e842e381ce 0xfdc5c94bd38c62 0xa0c0d4825097ab))) (q (q (w 0x27542ec851104d2 0x1b5c29a83f700ce 0x173c26e85e48353 0xae40d48bd293ab) (w 0x4cc07383f701d6 0x3ac15c8bcf05c6 0x29aa171c0e707ee 0x43e1408225021e)) (q (w 0xb8c31589db0dad 0x3ac15c80e707ee 0x163400386b481cf 0x97408f80a503f6) (w 0x20cc07c827712b6 0x15c2d085a50b4e 0xae4245848f0fee 0xae447c857e81d7)))))))))) (w 0x47c0dd8b5c823f 0x1c842bb40eb81d6 0x47e0f98a73160e 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(9,117660630597718),(11,2642894222294503760171417113451151308972630063),(24,954875284208885897),(28,117660227911766),(32,96768768655499),(35,914334090999971996),(36,1094503917570965678),(41,130302598029450),(46,14942159963120948363279),(48,851243555451494426),(50,53330676514872),(60,113261375783055),(61,117659959230615),(67,936836693155233932),(71,65289816507427531120648328),(72,8117414157133615882380),(98,968380582781444234),(106,1062978719843991756),(107,1094492921246490777),(115,1008911881325519001),(117,338956798501063788652254775886337610481775),(125,3959660558),(134,12483526811),(135,4361171197085623106546600377802778),(138,977381182147321870),(140,15772287152),(141,995398333932773533),(142,121508719665298),(143,73450139594831816683872402),(147,1089999766509543502),(152,63225945612343),(168,6863008529722810777647),(169,1819509228529090594),(171,127558450012336),(173,1324114368627269638),(174,64684431138816591129526358),(197,116562259886225),(198,53330676514864),(212,7932802566567653498927),(217,8707903640970076594321),(221,119309226336310),(224,101716571013262),(230,5050849888285919129646805900116054),(236,1013416031648342161),(244,8523269561548874842287),(245,12953551008),(247,11289920815357093109778),(260,15839207600),(262,1121529363827581111),(280,2596445565102386115847306002800664),(293,941366133386502310),(294,8707921672962181808273),(309,12483764399),(312,30225396254380090575831068),(313,106115422724249),(337,14794739153262386675778),(346,102815746990234),(347,12027736550504451858438),(348,1425454),(351,1040455773166624934),(354,963883583378350214),(355,1035941177416278150),(356,569515289851756770775348134022),(357,1094477526070403222),(363,136903225057464),(364,75263934283242612441890950),(371,7158165463547868733606),(372,614061785168878193301109751855),(375,113263389532298),(376,128656686538890),(377,4929157904730662054951379100098574),(378,5302083631),(381,129207784546474),(386,8670987641421523443850),(399,128657893843040),(407,40212960428544080511326227914464084078),(417,15570960577),(418,1013426478418247825),(426,117661972979858),(427,133055135768722),(428,113259361820719),(437,1035947225669755014),(438,134702188167317),(441,4722902464557790978074),(445,64877025058838),(447,14564352151),(456,63227824889878),(459,1117015867252736089),(461,576527279267110985),(464,337594339501148105827753303772394102202460),(465,63227824889926),(466,1121515618656944322),(467,1099011912359174291),(471,977399330331181209),(474,237582),(477,1013429226861772953),(480,127008761061542),(483,1121526614376783968),(484,4538394489224220499982),(489,1062952874743177304),(497,123314123386407213708361757),(498,9150512905444718657583),(510,38689980154716620715581454),(518,116009685147786),(524,544999333096251417),(525,194621209362531),(527,136355347628138),(528,16242229475),(529,16242262243),(530,62266579616679824385261646),(531,576527280676577368),(532,127007083331729),(533,576525628791545903),(538,12953264273),(539,75263270051798685267574800),(540,1058470171071824010),(548,614082941739651827186230747153),(552,128107333386434),(571,1121529913650503862),(574,74957828291419568188260376),(585,6604483882421463040082),(589,41210266778777675712771469158524837953),(596,1819521877275213875),(599,873799495061995695),(600,614085967227473240034116378678),(609,549505682912428097),(612,136905037045961),(613,136905506881689),(631,1121519462786408544),(632,136903627571353),(635,133605831155925),(642,2040001),(667,14351864145614343323654),(668,53332488683585),(669,282280554242613596177798807570),(670,116010960470195),(671,1747451634491162658),(672,1842027226665943074),(675,3318037),(676,1769969632628015138),(677,1787984031137497122),(678,5050919211114693488032109070049367),(679,1067458672252682287),(680,3187043),(681,846779546028261515),(682,864791189852258333),(685,3186995),(686,14315123807345938333762),(687,1409681662438375458),(688,136902151209135),(689,15705358563),(690,1117010367815278650),(691,3187015),(692,1117021915238310102),(693,1121523315976560841),(694,15052993570294320398402),(695,136904231731353),(696,4722861932161144643643),(697,5030592241109978195130580254990415),(698,56221766010628592739147791),(699,124804368777350),(700,80273610948675),(701,1067476268666970208),(702,1062978718568767627),(703,1121513962409213999),(704,1035908187906162790),(705,1089951383434608754),(706,6752310057483543592988),(707,486447590205251631),(708,1116972981198831736),(709,1053922586415644778),(710,657604719695413264),(713,128655075270710),(718,544971292731129894),(728,1062978718233125003),(742,53332220059677),(759,8302025739449549455513),(765,1099011914909532372),(772,73449401725068866288173190),(773,1121523865665339586),(774,337599490077067800604672895325172277190743),(776,1116992773347090489),(832,576527277119471671),(851,121510599205058),(852,481917598943272977),(853,576496490189807633),(854,35667370426252419142180911),(855,483350),(856,136351925075990),(857,9150593986187708997784),(859,70376663924795),(860,100617260687510),(861,12282380438),(862,129758144512205),(863,522480786143371314),(864,15839617219),(865,100615380738099),(866,1121520015965175991),(867,1058448728514674830),(868,4058747597217511890986),(869,828762948495417479),(870,114907555831896),(871,1094503916832973002),(872,5838954551),(873,828762948696744083),(874,136354878636151),(875,483342),(876,127005942538390),(877,136351656632407),(878,136353804632183),(879,126456051998839),(880,136354878374007),(881,481917598943272974),(882,8965991420966902775942),(883,1062978716488294539),(884,15772483792),(885,1044962122311065775),(886,1121523864993988761),(887,136905506832562),(888,15772434634),(889,103914385440826),(890,136905573990601),(891,102816283861146),(892,963850593868234838),(893,12953518240),(894,1008910230916694074),(895,1008911882130563130),(896,864771402066083904),(897,1008886590141939808),(898,837749804301860922),(899,576525631207882859),(900,123709890822338),(901,1117005969500332110),(902,963870386218524806),(903,963875885588340800),(904,819735405792378934),(905,9150548936445525671993),(906,1040432131183337622),(907,9150593984536427307062),(908,9150593972441799458873),(909,1117015867252465760),(910,136905506881720),(911,41210611594605588839877521306064699488),(912,103366643826827),(913,4543722796107590889084983601274897),(914,1058448728581857446),(915,136904701509837),(916,1062978718233223343),(917,1117025761380720704),(918,1116998272918937664),(919,1117015865104982112),(920,1089988770453708864),(921,106115490054319),(922,136905506963634),(923,1089999766509469807),(924,136905507012824),(925,136355683164247),(926,13758759057),(927,136354475802753),(928,15503769766),(929,15503769775),(930,1117015865105063990),(931,16712098008),(932,15704998011),(933,1044962120432017583),(934,1040432130981970062),(935,41376420288159751083260693783358480443),(936,8929061886975671803965),(937,927847088032440384),(938,15503745190),(939,4353868498392762998809),(940,783706608773414958),(941,1053970418393022639),(942,927821796849270862),(943,123155772080155),(944,1117019166458519654),(945,842269899086766219),(946,936849338075889809),(947,106114617491598),(948,133055269232743),(949,1035930179346415643),(950,842274297670213779),(951,14564270256),(952,136905574113463),(953,1053965469784858720),(954,38690090871222504845148185),(955,4501523500931586908186),(956,4464643538426188316697),(957,770176012574310414),(958,4058765613814977445902),(959,123709286916290),(960,4058576456033222402062),(961,1035945569489346646),(962,97315369525308),(963,806209208243904534),(964,103912439291960),(965,97315369525304),(966,1116998270905163831),(967,9150422825756194070571),(968,127008761372873),(969,116562259992770),(970,4058747597217444741134),(971,129207784136843),(972,129207784038539),(973,576527277119430704),(974,15772434602),(975,4722911454162376318993),(976,41210611594596218262593222516008214556),(977,1058448728581857422),(978,4501537035372519235631),(979,16376488156),(980,1116999922856960055),(981,36876591447815424003498039),(982,136355885498585),(983,4058747597217511890958),(984,531455546046693401),(985,545000429789265945),(986,11745443982),(987,127005875183766),(988,554643081245639262437437128726),(989,12953551031),(990,96218408689806),(991,977391632407462054),(992,129757875929289),(993,103912439291952),(994,134155184119995),(995,905332938857906342),(996,100065759387671),(997,1933520),(998,1103501219409182857),(999,1121520016837673154),(1000,97313289150520),(1001,35667370430758769427669039),(1002,36876591452328369815248951),(1003,58337607564875981765623830),(1004,16712106200),(1005,604188189162989173466075062346),(1006,684627416971264024),(1007,71333559909562116775542840),(1008,1094477526070509718),(1009,1094477526070542490),(1010,15839494205),(1011,1171482),(1012,963856087936098331),(1013,977398780709625990),(1014,133603213631638),(1015,133605831188693),(1016,118207164145711),(1017,553978492321456153),(1018,136905573982409),(1019,819750799357165583),(1020,1269782),(1021,5838684185),(1022,1094498968359362743),(1023,8560118009300832690321),(1024,127007620407462),(1025,1099011915513651410),(1026,47832715468825),(1027,116562192826562),(1028,66524816048184),(1029,15839592641),(1030,136904701509808),(1031,869298094524833945),(1032,6174621755),(1033,1094503917571203273),(1034,58830046748701),(1035,549497984988602410),(1036,5301813265),(1037,7600761167742920745007),(1038,576527830432210991),(1039,576527830633791591),(1040,15839338695),(1041,1099011914909311159),(1042,15503999174),(1043,576527829895405623),(1044,73753441059932999191552022),(1045,237590),(1046,495449290626908177),(1047,5301780497),(1048,130301792436240),(1049,5838921754),(1050,136905506873557),(1051,70375254458397),(1052,8966176068551893532811),(1053,15503999159),(1054,846779546229514387),(1055,8264979098123574673466),(1056,106115221422225),(1057,8596714223584733315142),(1058,576527829895536727),(1059,47832447180817),(1060,106113610752145),(1061,70375254392861),(1062,1040455772629557383),(1063,1058448728716075162),(1064,63227824889881),(1065,100616455266454),(1066,12282175623),(1067,127008022913177),(1068,106115221397657),(1069,576514084456497177),(1070,114907555831900),(1071,1121530463540412625),(1072,73450914385104509913620614),(1073,106114617417881),(1074,12953551032),(1075,531478088182710297),(1076,67076383981627),(1077,517970587902730319),(1078,100617193570454),(1079,950360688727310483),(1080,136904701657304),(1081,127008761127095),(1082,828762948562706567),(1083,70126220951341723301773506),(1084,1044962121035997319),(1085,549497982438301743),(1086,113259361722383),(1087,136905574113496),(1088,136905507045596),(1089,9187523495984113320089),(1090,67074169126954),(1091,3691200537),(1092,1121508470421913753),(1093,102266795638798),(1094,16712040656),(1095,1013429226123526328),(1096,1121523865128444088),(1097,1099008066551611586),(1098,121510598541409),(1099,47832514355250),(1100,576527829425381423),(1101,4243233079294843084879),(1102,50582501416989),(1103,136905037242576),(1104,544988885588344857),(1105,67625804259353),(1106,133606502310101),(1107,576496490122706969),(1108,100617260572822),(1109,101167352135815),(1110,5301985306),(1111,116560246309013),(1112,53332220182593),(1113,70376663924843),(1114,121509995192496),(1115,846779546028187787),(1116,1053945679448522926),(1117,94018714427538),(1118,6936818042713121456274),(1119,6936818042712114741386),(1120,8633918497494601515146),(1121,47834057613329),(1122,67074236309554),(1123,549497983914860570),(1124,9187577556774378152130),(1125,5838921757),(1126,133605831123122),(1127,117269494144196338226946082),(1128,1843405),(1129,70376663900239),(1130,576527830432440399),(1131,4340948206186005445618539241603119),(1132,576527830633791575),(1133,66526963761232),(1134,129207784562893),(1135,75264598429068667330437265),(1136,67706967170390784600113296),(1137,1040432681274515591),(1138,128105386918038),(1139,1062963869859192888),(1140,576527830633791543),(1141,1062964424045199536),(1142,134156726722611),(1143,127008761258150),(1144,1094501715594895510),(1145,5838708761),(1146,1823994135250690054),(1147,129757137608891),(1148,5838921742),(1149,136905104048281),(1150,101167352135857),(1151,337594505451791288605611423347758741512257),(1152,36876591452328371157786706),(1153,576527830231138359),(1154,101713416036400),(1155,50583038287901),(1156,70376663965806),(1157,4353949547791953354777),(1158,56221802904121689236095034),(1159,66526292623385),(1160,4501537042520553046103),(1161,70376865292398),(1162,134155184070813),(1163,16711876821),(1164,7158183480145401471146),(1165,1098999263947923512),(1166,1008927826257715356),(1167,136904701575321),(1168,5838675982),(1169,16711950549),(1170,41376420213874582980770360069160706107),(1171,10402586679),(1172,136902218031249),(1173,1094477526137757862),(1174,792729752825897095),(1175,119311374639250),(1176,122105197422654854925770786),(1177,1094477526070608022),(1178,576527280475299919),(1179,101713416036412),(1180,15839338672),(1181,1117025764334338265),(1182,127557309046929),(1183,121509458231453),(1184,1062959476242874525),(1185,869298094524833937),(1186,130306356609218),(1187,128658095661223),(1188,133605831139541),(1189,73450951463264434129584322),(1190,15034138703),(1191,1237006),(1192,8929066404873044705419),(1193,7933054826979652026503),(1194,15772360905),(1195,1121502422705299632),(1196,127007485984913),(1197,1058449279075721355),(1198,1269774),(1199,129207180558530),(1200,1116992771199787037),(1201,1121517268058636493),(1202,15570960569),(1203,1121515617918664857),(1204,1094478076094898330),(1205,549472143847800861),(1206,136904768684209),(1207,16712032472),(1208,1094478076094660755),(1209,38690127728671410220621850),(1210,1089974476467519658),(1211,842273746773524627),(1212,136904768684215),(1213,136904701575351),(1214,7969822190145161576593),(1215,15839584449),(1216,1094477525197996179),(1217,1058473470882119874),(1218,119303521927233),(1219,133055471313042),(1220,549504033108009025),(1221,127558852591793),(1222,7637771781922016583734),(1223,1090000317876617386),(1224,102266795638806),(1225,4543735175809403536546901261418632),(1226,127005405601962),(1227,127558852821167),(1228,70729798237268071574225031),(1229,123615100178949695544115210),(1230,15503851696),(1231,14832763085),(1232,549497984585949210),(1233,55617339886204340199088142),(1234,8670978634221530464400),(1235,873796744135131270),(1236,8966135548799832473746),(1237,1040432681274695830),(1238,67707557569739948162424879),(1239,1040455773166289031),(1240,8670987639222433071242),(1241,1040450824424702118),(1242,614082944101267448821977718832),(1243,9187573046576338665628),(1244,1099001468609331356),(1245,129755392737456),(1246,71334334997112522888659100),(1247,1040455770549117063),(1248,837769592087986190),(1249,13960159408),(1250,8486511180284925698087),(1251,136904701657254),(1252,100617059246230),(1253,544971292999614493),(1254,36876591452328371157786674),(1255,136905037054153),(1256,5301985302),(1257,43434400669721),(1258,1116992773615968284),(1259,927843788289327131),(1260,136905574121649),(1261,927847080649941007),(1262,4501537042520552955954),(1263,136355684122812),(1264,299610808873066009144686944270),(1265,8523413693231168536710),(1266,8486466149785069477952),(1267,1094503917638443174),(1268,12416573610),(1269,9150287705671201398812),(1270,1044958822836748464),(1271,1008908581582118970),(1272,15772483760),(1273,968374537145409671),(1274,7084252356221592076352),(1275,8929070911221920907410),(1276,136905507045564),(1277,1058470170803527855),(1278,1053944579198673062),(1279,106115422879904),(1280,123709286932626),(1281,11745239175),(1282,96768768532615),(1283,101167352135706),(1284,9150638973249540505710),(1285,1062964424447901884),(1286,136905573728423),(1287,8265100726655300206736),(1288,8634116660276386717862),(1289,74962145275429864887558231),(1290,128655344214191),(1291,106115422945456),(1292,53330676482096),(1293,136905037242544),(1294,129757943038137),(1295,12953542840),(1296,1121520017039106242),(1297,16376488124),(1298,16711811248),(1299,4243246590093725286470),(1300,9150422813659485626426),(1301,1089973376754573478),(1302,1089973376754573487),(1303,101167352111254),(1304,8117414157133615890576),(1305,15637799054),(1306,8560298174177856389209),(1307,128658095595687),(1308,58639839069350577686372486),(1309,112163810410637),(1310,9150548930944343949422),(1311,927841582420713487),(1312,576527830432440367),(1313,1062970471224918172),(1314,1008925627905581208),(1315,1062963869389430840),(1316,1053944579668443311),(1317,96768768458791),(1318,8596714223584733315110),(1319,101167351849095),(1320,463901001410535438),(1321,136905506619559),(1322,1094498966211616915),(1323,1099011914909589718),(1324,1062978719843827886),(1325,136905574113464),(1326,549502382296875034),(1327,85772310077578),(1328,100617126535307),(1329,100617126535338),(1330,8265118742702674083991),(1331,846779546229465235),(1332,129207381795003),(1333,968375087236792473),(1334,1058473471016042667),(1335,1089995916877168823),(1336,1094478076094898346),(1337,1094477526137757831),(1338,36876480744838482845556778),(1339,8634121186418619629703),(1340,136903694819512),(1341,8265010637067546493080),(1342,6899911046516069187731),(1343,1040432681274720431),(1344,8523413693231168675974),(1345,106115422945447),(1346,576527279267217495),(1347,123708011577497),(1348,127558852591801),(1349,136904701567127),(1350,96768768688263),(1351,8486430115490425069607),(1352,8634112124787297796143),(1353,16711688376),(1354,136905507012792),(1355,486447588594638895),(1356,1008919573410086987),(1357,481918149437243418),(1358,517946946456313882),(1359,73753441132045029659304115),(1360,58830046748731),(1361,106115422896298),(1362,96768767647783),(1363,1089997561647743031),(1364,117657945169943),(1365,517946396499173398),(1366,8633913996085943459883),(1367,549505682912428129),(1368,8264843986837359870045),(1369,66498447197151379519078544),(1370,4027015218),(1371,102265050841115),(1372,963872585039691799),(1373,117659959230487),(1374,4058747597217511890961),(1375,3154354193),(1376,837755296490577937),(1377,9150674997644418801715),(1378,9150620988537844391975),(1379,127557241798801),(1380,13087752347),(1381,531472588544073766),(1382,136905507004600),(1383,576496490458308633),(1384,136901479833735),(1385,43433930907686),(1386,576527830432407599),(1387,123155772080142),(1388,3154296849),(1389,69823362135971431585595439),(1390,75264155684702797849788610),(1391,133055269232695),(1392,70730646445173506249973774),(1393,128656685785135),(1394,106115490046127),(1395,1099011913835569335),(1396,1116988926331936888),(1397,851250702679662609),(1398,113811198918795),(1399,96768768458887),(1400,103910358917168),(1401,133053121749079),(1402,3154329617),(1403,3959808017),(1404,1171515),(1405,8633778858414603624476),(1406,1089988765688979542),(1407,1058442681200525451),(1408,136904701657263),(1409,1121529913650503855),(1410,129206509478058),(1411,1094498968627724434),(1412,8707795527636487774264),(1413,136905506914492),(1414,127557241938065),(1415,16712097976),(1416,8966081495708430155833),(1417,601703543708413646072986476604),(1418,9187491975185238081712),(1419,15772475568),(1420,531485235679338555),(1421,136905506619569),(1422,136355684114620),(1423,7600896327960423252015),(1424,133605428469948),(1425,936861984002752590),(1426,15772287153),(1427,9187537022178641436866),(1428,100617126535310),(1429,927847088032055318),(1430,64685131984468859614314543),(1431,71334334997112518592700472),(1432,932341341542989959),(1433,56221766010628595491127383),(1434,1094492919501873305),(1435,9039999098385983758502),(1436,702640712545919023),(1437,74958714054914321974747152),(1438,616556708264334829711973113903),(1439,126457662529583),(1440,136349911810070),(1441,136904701427878),(1442,321265438004364329573779225181755485642817),(1443,8265073685811988127840),(1444,4464643538426859544626),(1445,126456051982423),(1446,75264635291046463315312792),(1447,16711811217),(1448,16711803025),(1449,15034073175),(1450,136904701575352),(1451,100617059180686),(1452,100617059221646),(1453,136903627563161),(1454,16711876761),(1455,954873085185982621),(1456,5030500626595267881741321350422615),(1457,70727916408134083971653719),(1458,864776896201097271),(1459,1121529913046384852),(1460,9187451432892114600093),(1461,75264598366025419909841049),(1462,15772287121),(1463,15772278929),(1464,932324844908494895),(1465,16242262139),(1466,4361181109673914194012873274548271),(1467,73146948904716231641186427),(1468,4908808646061550547800877064700014),(1469,1121529913784582297),(1470,1044931879163928664),(1471,130305953226799),(1472,128656685883470),(1473,8633940988001189216320),(1474,8928872720398428258320),(1475,7896071256942939848848),(1476,614083245963616317176273182767),(1477,8523413693231168815298),(1478,13960290480),(1479,70376462598231),(1480,614092313091911058901106311306),(1481,113259429355567),(1482,5301985309),(1483,105563585773582),(1484,4722911483851472117808),(1485,85772310036623),(1486,569517707998579937309006938246),(1487,1008885487811125295),(1488,136905507004632),(1489,41376602834800362621153542719543148623),(1490,136904970133712),(1491,118209178107963),(1492,616556708338292964233396928599),(1493,338958460178084907646986383806669503209537),(1494,837755298436825143),(1495,1008908577555537975),(1496,75263270060827875090055215),(1497,819734302857584687),(1498,5050830081244847706590049976762446),(1499,1925328),(1500,61026184060954),(1501,75264598352504175667159193),(1502,61026855165999),(1503,1089998115900424375),(1504,129208120107153),(1505,1058449275115806808),(1506,1053944575976980590),(1507,1116971880478629935),(1508,74958714054921468464554031),(1509,71032656976002389679415343),(1510,936845489986158620),(1512,15839592615),(1513,927843788289163311),(1514,118207231680559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1602171caf50571 0x1a8235ac69b12b6 0x15fa5e7c58312b6 0x296c2638bcf0d7e) (w 0x9740f388550d6a 0xb8c07c8af1023e 0x8fc3b68437039e 0x39c247848b01d6)) (q (w 0x62415a40eb8572 0x4b40e780f9036a 0x2eec2d442b580ae 0x13a44c446bf8a12) (w 0xae415a85a10b2a 0x2bc412286be95e3 0xad613b82b9056a 0x2dda578c1cf0319))) (q (q (w 0x2b4611f876d15a2 0x1da42a6865b0399 0x98c08f8ad10a5e 0x8fc3b6853515e2) (w 0x1afc2a6852e839b 0x168411f876d023e 0x3ac15a81cd04ee 0x1892075c5350572)) (q (w 0x1f020e6c7171786 0x277c268893f0f26 0x107c34f851d0a42 0xf4a15ac2770cde) (w 0x9dc15a8393002e 0x14d4245848f0a5a 0x9dc56d40178572 0x3ac24780170d06)))) (q (q (q (w 0x81c17440178572 0x81e02b81cf036e 0x81c297850d0399 0x1b7429a8277050a) (w 0x14d40e789b5039e 0x1f7c2868830839b 0xe4c11482770a5e 0x7342d085950b56)) (q (w 0xcba0e6c5350dba 0x8943b6811f0e76 0x73429a8277050a 0x47a103c2b9039e) (w 0x1a1c14282250eda 0x81c344891304ee 0xae40e68535039e 0x1db408f8b84840f))) (q (q (w 0x16ac26d82770476 0x5c0e682070b42 0xfe429a82b901d6 0x3ae29a86aa802f) (w 0x18842f382310b9d 0x36c0e788470a6a 0x73627580170572 0xae40e68b390b29)) (q (w 0x2afc2ed41cd802e 0x5c15c81cd0b42 0x14d459c8448839b 0x16844658590840f) (w 0xae40e684b1040e 0x17820e6c0170a6a 0xf8419385df174a 0x2d741c783ff1162))))) (q (q (q (q (w 0x14d415c848f0916 0xad629a8b8e840f 0x17d42f186970461 0x2bc4131811f056a) (w 0x73c10280db040e 0x1db427582b90a6a 0xed42ed411f847e 0xae402b811f040f)) (q (w 0xc9c5928bcc823f 0x17942f083931162 0x10743fe42e98916 0xe4c352869f0d46) (w 0xf541ff834d069e 0x122c17480fd07c2 0xba629a852b091e 0x18345a2857d0b09))) (q (q (w 0x14d42f285e303e6 0xed415c82e9056a 0x47c10382b900ae 0x10da08fc2b900ae) (w 0x2b9a103c48f0916 0x16a4266871d125e 0x8fc3b682071212 0xf842d080fd06e6)) (q (w 0x16842c883e11676 0xfe429a82b9023e 0x10f200bc017039a 0x4aa08fc2a10536) (w 0x26da0e6c3ff0796 0x5a103c71d076e 0x9dc0d942e996a2 0x1ea434f86a308fe)))) (q (q (q (w 0x122c0d78a190452 0xffa197c2b9091e 0x2db435143738796 0xe4c19d89890a1a) (w 0xf4c0e6852e87a7 0x23e40608535065e 0xf4e5b78624865f 0xf4a224c2b90916)) (q (w 0x14d4224852f0a1a 0xba436e8017065e 0x14d40d78284865f 0x112629a88d687a7) (w 0xcec08c88b30d09 0x1c4c22482850396 0x5c29a82b9065e 0x23fa197c2e90dba))) (q (q (w 0x14d424d44498a6a 0xf4c1da44498892 0x126e23f8b0887a7 0xf4c297850d0d0a) (w 0x112434487130bb6 0xae417486dd065e 0xcbe1fc80170a6a 0x7cc5398577160d)) (q (w 0x112613b8b7887a7 0x424083823b07a5 0x1536542869e8963 0x15344718a850b11) (w 0x576084815c8a9b 0x2e4423f80c70b15 0x15341ed851f0a42 0x8ec083810904ee)))))) (q (q (q (q (q (w 0x20ea2c2c48b091e 0x277c35a847f0846 0x9740f981f110aa 0x122c13b8b710b0a) (w 0xc9c0414585891e 0x3b41c781170806 0x1cec297460d81ea 0x183238bc5350d7f)) (q (w 0x112401580c700de 0x14d411d873b020e 0x1a24489868680df 0x14d4258806f0893) (w 0x183619d808280df 0x1be2025c04b00d6 0x7c45bb804b0d7e 0x974017885503e6))) (q (q (w 0xae42c2806f04ee 0xbc306404b8a6a 0x1db4085806b0076 0xcbc174804b0476) (w 0x22ba037c0e7002e 0x22ac07a80ed06ce 0x15321b3c02b018e 0x251a2a6c76d1562)) (q (w 0x7cc4958b071072 0x18365b186a28b0b 0x15343068a130af9 0x1536247848b16e2) (w 0xf4c2c489130b05 0x18365b9871687a7 0x18340cb8b6104c1 0x15341e985850892)))) (q (q (q (w 0x14d415c876d06ce 0xba4037823b0096 0xfe4197801701ce 0x140884017929a) (w 0x20cc30d404b8006 0xccc035808680df 0x29408b89670222 0x2b2401780ed01ea)) (q (w 0x2e1a025c04b0e1a 0x122c24780131752 0x1ae00b83f90572 0x12e5c382450095) (w 0x21c02a88f91319 0x21e0098889009e 0x259c49f804f0241 0x29401780f7077e))) (q (q (w 0x2bcc5e24087810e 0x3414e89a91362 0xba6150829f0016 0xabc4b384d30a01) (w 0xba404383370666 0x2e1c02582450026 0x39c03583f90a6a 0x29e4157404b802e)) (q (w 0x8fc444406b92ce 0xba604d86d2810f 0x1c1433381cf0d51 0x3414e89b10b1a) (w 0xcbe15080070016 0x140c38e81791455 0x2dac0fe8a068667 0x44402280f90666))))) (q (q (q (q (w 0x7f2174c23f05d2 0x38c10f822114a6 0x2154007804d0242 0x1361f7823f0666) (w 0x30c110817701d9 0x21c174804d014a 0xae45a8823f065e 0x12c00b80e707f2)) (q (w 0x13629a8b328097 0x2ec45ae86d10375 0x1b44075859481c7 0x15d407189c1044a) (w 0x4c15c8bab009a 0x1ba026c0170096 0x3ec2e7406f93ae 0x1bc0338b1f1036))) (q (q (w 0x5c00982b9009a 0x2cf45d8404d8096 0x8fc15c848f0916 0x17440e7823080df) (w 0x14d42f486370b2e 0x81c15a85e281c7 0x3ae11f826304d2 0x2bc42c883e10ae1)) (q (w 0x36c03780e301d6 0x81427585350572 0xae43a78bb080df 0x261438e40e38a6a) (w 0x3f44b985090c7a 0x249429a85d113de 0x8fc29a806f01c6 0x4c025804d07f2)))) (q (q (q (w 0x126c31d404b802e 0x8a40e689890916 0x184c31f80c10726 0x1892026c53502a2) (w 0x122c36886231782 0x1b740268bb3091e 0x13458c82b90026 0xfe436e80130572)) (q (w 0x14ac0d88252809b 0x2b410f86d703ce 0x41450c82250d5e 0x123c245890d0572) (w 0x5c025804d0572 0x123c245890d177a 0x5c025804d0572 0x14bc1b9812c80df))) (q (q (w 0x38e1c9853500ae 0x3ae29a81cd1311 0x38c2cb833b0ec9 0xe4c07580ad0572) (w 0x1a8a071c5650c7e 0x81423e40eb8f1e 0x14d41338265050a 0x1b52076c0db031a)) (q (w 0x72c5638b19089e 0xae429a8bc901da 0x3ee26d898881db 0x38c07684db1631) (w 0x12c026801300de 0x1bb200bc3f9002e 0x19dc025c44b048a 0xfdc15c8491091e))))))) (q (q (q (q (q (q (w 0x12441fb83e4809b 0x1be29a87c30572 0x1bc0e78b930b3d 0xfdc15c8491009a) (w 0x241438e404d802e 0x2624271867b00df 0x186c1d8804d0a6a 0x19ea071c01707ee)) (q (w 0x2ed2076c5090996 0x262432b84e709c6 0x38c0e581cf0b3e 0x3b402682b90c36) (w 0x2d6c00b83f70762 0x82c56940e3802e 0x48629a828501db 0x14d4142822509e1))) (q (q (w 0x21c415088de82a3 0x97c00a877a831b 0x4bc09680f911ea 0x83c0dc40159262) (w 0x6c612f81890572 0x13340fd800d1251 0x9740d885950fb2 0xec4097812d01f2)) (q (w 0x13c20d8c2b900ce 0x6c41318207926e 0x5440e785351312 0xae400b804d01c6) (w 0x46423f824c8363 0x1c742258b730842 0x9141d883f70dda 0x98c09683cb1746)))) (q (q (q (w 0x72c03383b10a6a 0x5440d882070572 0x2d6c07180170a6a 0x4844c440e3802e) (w 0x121406b82ae82a3 0x138c21481b30d4a 0x2624314866f0dc2 0x73c2d5857304ee)) (q (w 0x19f402681510396 0x18a415c801707ee 0x2b14569415181c6 0x98c20f85211296) (w 0xae41fb867d0cde 0x1424352850d0d46 0xa0c071801702a2 0x9dc50541b18a6a))) (q (q (w 0x16ac08c89390ae6 0x6c40e581cf083e 0xae40a8850d0d46 0x38c33783f70cfa) (w 0x59c34f4151802e 0x1b620d8c4df0442 0x6c43524207844a 0x262445481f30476)) (q (w 0x5c02681510196 0x2cd435241b181c6 0x38c0a881b10a12 0x13744c440e3802e) (w 0x6c61148a1882a3 0x167c1a3847f165d 0x6c40e581cf1646 0x8a40a88b810a1a))))) (q (q (q (q (w 0x19ea0d8c6570a6a 0x1424212420b89ae 0x25f2107c0cb07ee 0x135c21242318476) (w 0x83c4c480cb07ee 0x6c61fb81b10c36 0x83e21489450365 0x68c20d84650c49)) (q (w 0x9c42a88b6d034a 0xf841ee85950aba 0xffc193832d0652 0x136426b84ed1162) (w 0x188411682491312 0xa1411486170bce 0x10020d2c5350736 0x2db42ca424d87fa))) (q (q (w 0x18941268327065a 0x8a40d285290a1a 0xae40338535050a 0x46400388ea834b) (w 0x93634d86b508fe 0x35c1268755041d 0x2c745b9424d92e2 0xfdc12683a0856b)) (q (w 0x14d43d08590849b 0x11fc3aa81b285d3 0xe841268b730d3a 0x6e40aa815905d2) (w 0x3e41e5825f0312 0x13ac29a83b5025a 0x14240e7826300ce 0x72c1fb81510a1a)))) (q (q (q (w 0xae400b81b1034a 0x2092126c04d01c6 0x83c15082e98536 0x1b7c26b862701ae) (w 0x13ac1fb85731312 0x9342ca81cb04c6 0x5c0d881a5039e 0xcbe15c804d01c6)) (q (w 0x282c19bc2a101a9 0x11fc08c89390682 0x1654197850d0c4a 0x6940e581cf049a) (w 0x38c0d883f704c6 0x69615c8017009a 0x52126c5350d01 0x561408067045a))) (q (q (w 0x13ac1fb857304ee 0xa0c0e785950c42 0x93429a85e70c2e 0x13407181b1034a) (w 0x1a720d2c2b9002e 0x244c26c82250db2 0x93629a8989050a 0x136426b87b70d39)) (q (w 0x32c13182f31312 0xbcc15a82b900ce 0xae403384eb04c6 0x19a434b8014865f) (w 0x9344c484d70bea 0x14d4065806705e6 0x2dd200ac32f0572 0x14d400a824d84ee)))))) (q (q (q (q (q (w 0x38c15c81b1034a 0xad200ac017009a 0x69400a824d05e6 0x38c27581b100ce) (w 0x5c29a82b9009a 0x18c45ea8ba6802b 0x1361fb82b90922 0x2624273891f0ced)) (q (w 0x19f41d885110c36 0x165a071c3f70c62 0x63431e41a5974e 0x73c0d282f50c72) (w 0x48427384e30396 0x184a090c3b10572 0x2624090818d85ea 0x5c00a804d01c6))) (q (q (w 0xbd431f41218572 0x5402680e30242 0x1d1a026c2b9002e 0x18fc31e80e38762) (w 0x19f2090c5110a12 0x1345ad863f05ea 0x5c1fb82b90242 0x2dfc0d9404d802a)) (q (w 0x1e9433b89890243 0x2e2430d84dd0352 0x13ac1fb86310cae 0x54430941a584c6) (w 0x6940a8c2f50922 0x14d4340861a834b 0x5461fb81a502a2 0x24e20d2c0d7041d)))) (q (q (q (w 0x354150893f03c6 0x6c623f852107de 0x278411485970f12 0x18c45e9861300ce) (w 0xae40a887490a22 0x26220a8c3f70a6a 0x8944d1424d8922 0xfdc31884910196)) (q (w 0x18c40338535050a 0x93415c42b587ee 0x35c317820e849b 0x136426b86390c7a) (w 0x72c0e78597049a 0xfdc3188bd3056a 0x83e13182b902a2 0x123c3f881210ced))) (q (q (w 0x19da090c3f70cae 0x262414284d9040e 0x81e06583f70a6a 0x135c33b81a50cf5) (w 0x81c0e5852f09b2 0x195c0d481210fe2 0xae413183f70a6a 0x1340a8820f05ea)) (q (w 0x48615c8017002a 0x35c39e862f055d 0x135c31c863d0852 0x73c2cb824d09b2) (w 0x18c45e982830396 0x69615c83f70a6a 0x6940828535021d 0x5402681510242))))) (q (q (q (q (w 0x5cc4f84121802e 0xa14112822102f2 0x165a0d2c7490a6a 0x98c0d281cf0362) (w 0xcdc15741a58e92 0x4642cb89390682 0xa0c0e581cf08fe 0x142431e80d7034a)) (q (w 0x32c1fb853517a6 0x54409085110e92 0xae400b8015009a 0x5e27785a2802b) (w 0xae430f88f900ae 0x13600a867f0d22 0x21c1f7833112c5 0x2b5c13b823f16d2))) (q (q (w 0xfe427785a300ae 0x54348865f0572 0x136c5a4404d809a 0x35e493825c810f) (w 0x1a2c090c1e312b1 0x2b642d184c3091e 0x5415c861f0182 0x12c44ef415189b6)) (q (w 0x13ac2bd871f0e46 0x19fc26d85330a5e 0x2b5c15c853315d6 0x54415c85a300ae) (w 0x5433f804d07f2 0x1c0c0f8883c82a3 0x2d1c29741a592b6 0x136c29983f902a2)))) (q (q (q (w 0x13600a867f009a 0x30456c8b6f0b45 0x143434682b90c3e 0x69406388a882a3) (w 0x92437e815103e6 0x143434685090d1e 0x54433f41a5802a 0x42a0a8c015009a)) (q (w 0x22a412e87210186 0x1424347815103e6 0x54026867f034a 0x14343468bcb0f86) (w 0x13429180150572 0x187c5d7804d87f2 0x2c1a0a8c0150cfe 0x18d20d2c21f0186))) (q (q (w 0x5e15c801715ee 0x2e7a0d4c73f0a5d 0x6a20d8c2b9168e 0x13431a81b1002e) (w 0x2b343474017802a 0x1394270823f0d16 0x19fc0a880170e36 0x237c2d14017802a)) (q (w 0x54632f81cb039e 0x2a0200bc01707f1 0x144400b41a9883a 0x5e00a804d0c6a) (w 0x1a4434581510d1d 0x13626e84e709c6 0x1aa0a8c341075d 0x14841f683ef048a)))))))) (q (q (q (q (q (q (q (w 0x197c1da85dd0dfa 0x2004505406b878e 0x14bc035873e8363 0xfdc33980670922) (w 0x1a44025868a80d7 0x187c03584dd09ce 0x12e00a82b9002e 0x214a035cb5b0e7d)) (q (w 0x19c24881b702aa 0x32c15c83f70ce6 0x81e00a80170096 0x32c11881510ec9) (w 0x81c0e785a302a3 0x197c15c80e70096 0x1ba025c015002e 0x1c64142406f8762))) (q (q (w 0x5d421f406f80de 0x5a44d742078306 0x148c037420f883a 0x5c02585090d1e) (w 0x47407b406f802a 0x1e9c017818303ee 0x282c1a884d10982 0x46449c83af055e)) (q (w 0x168c23f89f10e7a 0x8c632f81cb039e 0x1a341188b3500dd 0x12c284850d0d1e) (w 0x5c15c80e70c6a 0x1b8c346404b802a 0x23a4348406f88ee 0x240c34742318c3e)))) (q (q (q (w 0x2944345823100de 0xfdc33980670922 0x227a037c61f0a22 0x5540ac868b0362) (w 0x1bc39f83c7036e 0x19cc03384910cbe 0x1a3a037c61f07ee 0x8c43bb868b08ee)) (q (w 0x1b8c346861f14a2 0x1cfc1d8896e8363 0x98c371868d0362 0x19cc033849100de) (w 0x1be082851107ee 0x1a2a0d8c81f0d15 0x884297816709b2 0x2d6c03586910476))) (q (q (w 0x19cc248806f0196 0x12c28882b907ee 0x10aa035c015002e 0x54430f404d809a) (w 0x19cc277873f009a 0x197c0e785a307ee 0x5400b804b00d6 0x27e200ac0e70572)) (q (w 0x122c459401796f6 0x1cec57e86888097 0x1ae0f988b8809b 0x1be005800d0b01) (w 0x39e30d82290cf9 0x187207bc0a701ed 0x5465a5868309ce 0x1a72118c7990871))))) (q (q (q (q (w 0x9363b4868309c2 0x12fa15ac34f0965 0x6a2179c4bd0a7a 0xa744d841a990aa) (w 0x1472197c2a10016 0x62423d825b096e 0x1054211846908c6 0xcde35e80d48663)) (q (w 0x91454a436788fe 0x11fc46486e886e7 0x1bcc2e9439b8896 0xf1e23b86508743) (w 0x22642fe43cb8a12 0xf4e326864f0a1a 0xf9630a88990c99 0xff632983930399))) (q (q (w 0x185400b86f316c9 0x142432883fd06e2 0x185432480c10a22 0x111c4f8401787ca) (w 0x10540db84310396 0x191c1fb89db06ce 0x564273848f002e 0x17f41e986150c9a)) (q (w 0x1cfa00bc0150c2a 0x24a42cc43d38ade 0x8ca1f2c64300ae 0x85c0d081ff0abe) (w 0xf940db81b91596 0xf4c1fb86470182 0x123c2f5864b01b6 0x1854326815909ce)))) (q (q (q (w 0x5c32485310e7e 0x25ba00bc0150bfa 0x36e32188dd12ce 0xec44388ba10845) (w 0x193a0d0c01707f2 0x68439685fd0096 0x1c3c45941a1802a 0x193c24581a107ee)) (q (w 0x14ba0d0c0150bfa 0x138c1e341b78ea6 0x5c1e58615036e 0x6da0ffc0150342) (w 0x218417d41b78e5a 0xaec1c382af098a 0x18ac4a4820f104a 0x1074321851107f2))) (q (q (w 0x7fc0db85090ca2 0x6860d08017002a 0x17f402b81210b31 0x7fe47c8646836f) (w 0x6840db861507ee 0xdca0d0c017002a 0x5cc50d41b78896 0x83e225843f11f6)) (q (w 0x276c48f83b103fd 0xe6c37484d30f26 0x112c0db820f0846 0x185400b81a10e7e) (w 0x5e00a86430bfa 0x207a0d0c3b10e39 0x283410e41b7891e 0x137c48441ff847e)))))) (q (q (q (q (q (w 0x542fe848f041f 0x8ce00a86510c9a 0x13fa17dcad50bf9 0x6843234373896e) (w 0x5c00a823f16a6 0x1444165862a8343 0x17f40db864c8597 0x2d4c32380cb0596)) (q (w 0x5c11981a10ca6 0x242432841a1802a 0x191c27285fd091e 0xbea0dbc64d07ee) (w 0xfdc326864709ca 0x7fa119c0150342 0x2b40e642cb899a 0x144431581f3043e))) (q (q (w 0xb2c32983930476 0x8cc288862b03e6 0x6841fb8647036e 0x68600a80170c92) (w 0x1cfc0dbcb5b07f1 0x1f2a119c0170342 0x7fc26988fb0f26 0xb2e0c7888483ff)) (q (w 0x148c32684170569 0x79c5ad86470a4a 0x68439f823303fe 0xad600a8643002e) (w 0x194438e84cd153d 0x8fc3278563056a 0x1cfc11981ff16b6 0x5432180170342)))) (q (q (q (w 0x7cc49f827a856b 0x1084264888113f2 0x7fc15a80db08fe 0x190c0d0873f0466) (w 0x5a06dc017002a 0xb2c31541a1836e 0x1e4c39341b783e6 0x296c28184d312ce)) (q (w 0x7fe11f86430896 0x682119c44b164d 0x36c00b801503fe 0x7fe49a86448343) (w 0x79c0ff81b70ca1 0x684329873f14d6 0x5428685fd002e 0x7fe1f08814836f))) (q (q (w 0x5c1fc823b036d 0x22ca0dbc0150c9e 0x6dc1fb864709b6 0x1cfc2fe864f0916) (w 0x6de00a81a10ca6 0x194439f87531211 0xad600a81a10e56 0x107400b88e31501)) (q (w 0x8ec0db80db056a 0x36c00b8857002e 0x1db42be8700856b 0x238c297854f177e) (w 0xfdc32384db0bfa 0x8ec32885090ca6 0x36c0db82b50e7e 0x5600a81a1002e))))) (q (q (q (q (w 0xfdc0d281f30091 0xad400a823b083a 0x5600b80db036e 0x5e27184df0c45) (w 0x36e00b8aa70c4d 0x68634385070d09 0x69613c8241101d 0x285a0dbc5050d45)) (q (w 0x90450f42b58482 0xbee0c7896a8597 0x169a1cdc50d0d45 0xe3c1c643c79032) (w 0x113c07281868797 0x52072c1670f6e 0xed42e843d39092 0x21f442c835907cb))) (q (q (w 0xd6600a82b907a6 0xf921e9cbc70c7d 0x21f409a83e58dae 0xd6400a813d0572) (w 0xff626e8aae86b3 0xd6600a824106b1 0xff630d83fd0cf9 0xb2e1ac82cb0029)) (q (w 0x18ca1acc4db0cf9 0x2a0c110441b8fd2 0x10ae1fb8a3c884b 0x10c631288cb0bc1) (w 0x3ca224c5050029 0xc004811d01b2 0x11d426881990f4e 0x61418b87930842)))) (q (q (q (w 0x2c5c4f8811914b2 0xfdc197847f0ad2 0x179417d86a281b3 0x1d2421585310c7e) (w 0x784144826301b2 0x5412088590572 0x90450f84490596 0x15c08a411d802a)) (q (w 0xfdc2bf8b5d086e 0x122c24784350482 0x36414441158572 0x10c412081e1142e) (w 0xae4245824110b2 0x54165811d022a 0x36450f803881b3 0x5412082cb07ee))) (q (q (w 0xfdc419867e81b3 0x216406c861f0ebe 0x36600a82410596 0x45612e87210215) (w 0x14bc2888ac10b2d 0x47611b8a1710b2 0x123c2d28abf0bbd 0x1b5411b8859023a)) (q (w 0xf4a08ec50507ee 0xa3c072811d0a62 0x78428282b9142e 0x10d406c82370596) (w 0x2afc2d140e5802a 0x8dc42c85dd086a 0x394303801501b2 0x1424288863c802b))))))) (q (q (q (q (q (q (w 0x39635b85b481b3 0x172208ec5110b69 0x144430942378a12 0x14bc1ca81cc851f) (w 0x13343b841cd816a 0x1cc432684db0ca6 0x191c0e682cb89ca 0x2c5c0bd8a2a85f7)) (q (w 0x148413b804902ce 0x24fc19a87c08093 0x153c326864f0092 0x174c17d848f0916) (w 0x191c32180b51056 0xfec0d380150b6e 0x2424343404987ee 0xcbe11c8a9285f7))) (q (q (w 0x28aa1e9c2790f75 0x10ae0b38453152a 0x4ac20d84e50ed5 0x13345068221015a) (w 0x8e413a842b049a 0x10c653d828a8837 0x8e420d843792ae 0x20ac2ed441b87f6)) (q (w 0x172a224cb4109b6 0x176a232c4db016a 0x1124232847d906e 0x69c00a841b072e) (w 0x734072441b87f6 0xfec1cb847d01cb 0x10c621882888893 0x10c2232c8b30b8d)))) (q (q (q (w 0xfec2248275046a 0x69c00a80e48893 0xccc1c7847d07f6 0x106c224823904ea) (w 0x69c00a83f707a6 0x112411c843707f6 0xfdc0d380150836 0x25fa072c3fb07a6)) (q (w 0x177c2f0833388fe 0x171405a86828837 0x106c41580ad0db2 0x122c24781a7002a) (w 0x3941fb823507f6 0x1762024c04907a6 0xe7c33e40e5906e 0x27ac5ca841b8b7a))) (q (q (w 0x39403383e4886f 0x69c00a843081cb 0x392224c23507f6 0x5421b844904ea) (w 0x39619783fb034e 0x18fa197c50d1341 0xe7c31f4437820a 0x16ac1cf858e8893)) (q (w 0xffc200841b065a 0x3961e980e488fb 0x2df224dc3270945 0x5ec0c18653073e) (w 0x69c00a85b7047a 0x12c602480e507f6 0x5e411080ad1655 0xcb42cc81e30936))))) (q (q (q (q (w 0x194224dc6450806 0x25ec38e864d041e 0x126c1c7839f0ca6 0x3943a985b70962) (w 0xfec0d380150092 0x18cc1fb86308093 0x83e22485b481cb 0x11262de89d70ff5)) (q (w 0x1bea24dc0b50d5d 0xd6433844b1846a 0x132602b892086b3 0xf0a265c2791285) (w 0x2a5438e84f708ba 0x13be23f8a5889db 0x18fa278c01d0fc1 0xf1229ec63909b2))) (q (q (w 0x33c2bb454d855a 0x136434e454f819a 0x137c352455189ae 0x15a626b85aa8abf) (w 0x15be33d832d0b51 0x15462a8855f0d3d 0x19ea105c20b0cf9 0x1df22afc67709be)) (q (w 0x1444318457180ce 0x15d60b383c08ae7 0x11e209ec13d1081 0x9f40244047808e) (w 0xa74176800e8af7 0x15fe26c86a28afb 0x205a2c2c2050f91 0x25c53346078a1a)))) (q (q (q (w 0x18ce26d87748c1b 0x1de2165c3710595 0x14243ea46a989ba 0x1af61558b148d6b) (w 0x13ca215c23d0855 0x117c19844f38a62 0x1ad627486b48663 0x1e7a35ec2a50d79)) (q (w 0x14cc3cd46bf8a66 0x1b7e1558a0e8da7 0xa4c33483a30cb1 0x109611a84248747) (w 0x1962379c29f0979 0x57c39246fb86f6 0x1c360f8800e8dfb 0x1c5e0b6875503d1))) (q (q (w 0x1c6635084870d39 0x19ca38dc7830d09 0x18e238fc68b091a 0x241a391c63b090e) (w 0x7a2395c24f11da 0x19da398c23503a6 0x144431c474f8912 0x18d4287868c8ea7)) (q (w 0x1d7e07f832e8a1f 0x25da3b4c06915fd 0x24aa35cc1f10d72 0x98401f815f0382) (w 0x193a0e0c1f30322 0x1c3412e476b8a1a 0x1db6284867a8e1b 0x1c123b8c6b70c61)))))) (q (q (q (q (q (w 0xd4426047058a22 0x1dd6066897686a3 0x1c323bbc5110c55 0x121c327477984ee) (w 0x121c2c5477b8c9a 0x75c530477d8b02 0x1e3e0eb8a628f07 0x1e6e31c848d0c61)) (q (w 0x3ca04fc09f10dd 0x191216ac2d105aa 0x1d3c34d479f93ca 0x116c01882e08e9f) (w 0x121c24686788063 0x52c559474f8e9e 0x1e8604d8a548297 0x93e14086c3049d))) (q (q (w 0x2662361c22f0d55 0x5ec0e347a582d6 0xaa424188928f53 0x117622e89788f6f) (w 0x13121a8c4d106a1 0x1f260fa87c186a6 0x2efa169c2d3058d 0x105c51347d590e6)) (q (w 0x1fa630882848fbf 0x1ed2355c2270d55 0x344d447f18322 0x352407c2a1053e) (w 0x1374312481788fe 0x20de3c686149037 0x276c32687af0c29 0x20e626e88d28f5f)))) (q (q (q (w 0x136633e84d90ced 0x234a41ec34d10d1 0x2a64408484789ce 0x214e23e88498d1a) (w 0x1a8a42bc0b3105d 0x2cc357481b9036 0x1914244864e90b3 0x21be0f388c490d3)) (q (w 0x221603681f5001d 0x1932444c2ff1169 0x267a449c645091a 0x25c5ce489985fe) (w 0x11644bc48a9800a 0x22be40c85aa9157 0x22d633b84e70c35 0x1a3417283db1021))) (q (q (w 0x9245e248118ce6 0x15fe2bf869a918b 0x206a46bc2f50571 0x1d2429789d50ebe) (w 0x2a6444e475f8492 0x231244ec68d0bba 0x2a842bf48df8e7e 0x19cc244868c91c7)) (q (w 0xf5c2308a9a91d7 0x9a408282490e92 0x1caa230c5d90cf2 0x10a444482af06d2) (w 0x17842d3826903ba 0xae423084891032 0xf6c462886915c6 0x41439f82490e92))))) (q (q (q (q (w 0x228408785bc88c3 0x19f42ec870b04d2 0x43e1f9873f0c8a 0x19e6296873f0ebd) (w 0x54395c0cb1391 0x9a445085c70ebf 0x2a841f985e10d46 0x193c0ff85d284d3)) (q (w 0x2124087867904d2 0x9243a483db08c2 0x1d7a087c10507e6 0xcbc26c426987e6) (w 0x43c3a788c50afe 0xfcc39f83db020a 0x2b441e838c821f 0x41412487490256))) (q (q (w 0x1d3c3b844618576 0x9241ed893f08c2 0x118608783f30e7e 0x10a226cc3f311bd) (w 0x20642d3893f03ba 0x2b8c24482b9020a 0x1186230810f09b2 0x1d24230874f0a5d)) (q (w 0x11861f9873f0492 0x1c2c1ff82690835 0x13661f983db0ce6 0x4141ed832f1035) (w 0x11343a588d68cf3 0x136449f86790576 0x136447183f30e7e 0x1cfc1ed810f08c2)))) (q (q (q (w 0x11fc49c410f87e6 0x6c638f81b088c3 0x1074181894907e1 0x20f440144d99296) (w 0x14441ed894b0a26 0xfcc39f86910362 0x24720d8c10f0a22 0x21743e546798552)) (q (w 0x1f2a3afc3db08fe 0x1d7a3b8c47f137a 0x43c0d883fb0e7e 0x6c60eb82b8821f) (w 0x1d1c087475f967e 0x19f455081b6821f 0x19f2401c8490a62 0x1a3242ec6730a62))) (q (q (w 0xae40c780eb0a62 0x10ec4fe48d78492 0xd440fc8097071a 0x76c44483f10fde) (w 0x7fc38548df87e6 0x1cbc471c81b13aa 0xae45718803118a 0x9241f983db11be)) (q (w 0x26a445484c4918b 0x19e412488c50ac6 0x200c42948c587e6 0x22240f281db002a) (w 0xf6c462835f07e2 0x7e2462c3f3021e 0xd7c1a888a99152 0x231426c889907e2))))))))) (q (q (q (q (q (q (q (q (w 0x23161f986790492 0xa3409c813510a5 0x9e41f983db03b6 0x130209ac10f118a) (w 0x34404b897f0a26 0xaec1c684430046 0x11361f98015089a 0x144c04b88210719)) (q (w 0x158c25e89a9098a 0x4d441e893f089a 0x1d24462810f07b6 0x43c1ed88030492) (w 0x784230409787e6 0x231404b8135927e 0x1cc42b14097821e 0x76c44483f10fde))) (q (q (w 0x200c2bd483d87e6 0xf6c41e82b91092 0x79c55a483d87e6 0xfc4505835104c6) (w 0x20f444c847f0f96 0x43c04b83f30cf2 0x20f41e98096907b 0x1c2204bc747021e)) (q (w 0x14e4322410f8752 0xd8c44c83f08753 0x21221e9c097080a 0xe3c1ed83ff12aa) (w 0xf4c49f84050e7e 0x43c44e4539812e 0x2042087c09707b6 0x257a087c10f07d6)))) (q (q (q (w 0x25c08788119132 0xf6c4018894821f 0x14e408783fb012e 0xf4c1f7895e821f) (w 0xf4a087c097021e 0x25c08783ad127e 0x11c41978666812f 0x195c25e81050a26)) (q (w 0x25c150829f053a 0x20542e9409787b6 0x2052087c6450c9e 0x174431d863107b6) (w 0x1e5430a432f812e 0x18221e9c9db0c9a 0x72c3f443fb916e 0x19cc20d83a88a73))) (q (q (w 0x18260b7892c8753 0x184a3cac107001d 0x200e318863b1072 0x1b94460483d8c7e) (w 0x5c406787e09093 0x25a4022879490a7 0x211c30f488994e2 0x185244ec68d0d16)) (q (w 0x23164ed864d14a2 0x15da13fc61104fd 0xe243f048df820e 0x2d0a476cae702ce) (w 0x5bc22248f582c6 0x1e541fd44458586 0x42446f43fb916e 0x246246fc25d0f2b))))) (q (q (q (q (w 0x23ee14081cb04c6 0x23fe1af836915cd 0x1f62481c3ff0ce5 0x1bfc41e436986d2) (w 0x18ec4238638907b 0x225644a8634908f 0x211c26686ff10fe 0x184c31886ff107a)) (q (w 0x200a41ec09707e6 0xfcc31a863f0a62 0x200e41e8505012e 0xd7c1a883631151) (w 0x19e426c889907e2 0x11821afc80307e6 0x18d431f85310f16 0x8a41af893f09b3))) (q (q (w 0x18fc30988030c56 0x2aba3c5c09707e6 0xf46416881907a2 0x200c3c5813506bd) (w 0x133444a87d886bf 0x1fd449f46ff8dfe 0xd7c28286fe8f17 0x193a1afc09707e6)) (q (w 0x205435146ff91a6 0xc0c52348038bca 0x29dc372481585fe 0x24640c88163089e) (w 0xa1414081cb04c6 0x20541f887ef06a2 0x1c2c5578ae30c06 0x2e04322867d01ce)))) (q (q (q (w 0xfcc1af873f0ce6 0x15645ca81d08c07 0xa04137826d0a96 0x1a5407e8819050a) (w 0x2bec11488d30be6 0x27520e8c3db1006 0x1cbc2a5c81b03fe 0xf6c39f810f03a2)) (q (w 0xff2087c60307e6 0x234a0e8c6731702 0x7fc2e743fd8e7e 0x43c30d86250c3e) (w 0x19e4403410f87e6 0x158c4a483f105fe 0x1da2087c3f3021e 0x1ca436f82ef03ba))) (q (q (w 0x2020ffc47f0f96 0x614177803d0086 0x544f88475028e 0xd440ff81e304aa) (w 0x1f2c50583f10dbe 0xf633c847f1132 0xd7a040c8fb0509 0xf61f9810f007a)) (q (w 0x5bc222845514ed 0x1702087c27707f6 0x22cc2d3414793a6 0x2b8c0e581cf0852) (w 0xcc20ffc611050a 0x7fc294881b05ca 0x541d48ae30f22 0x1cfc13b810f0572)))))) (q (q (q (q (q (w 0x2e04557867c83ff 0x100444e43318ce6 0x116c0eb84a3064e 0xcc439f845587b6) (w 0x24fc0ff86e10e9e 0xf6c1af803d07d6 0x15664e985c68663 0x15641fec6e107f9)) (q (w 0x15641fe86248ab3 0xcc415c80150752 0x24fc1f583db03fe 0x1ca20ffc03d06be) (w 0x14e4230433188fe 0x256c1778331002a 0xfac39f83ef03fe 0xf41af8277127e))) (q (q (w 0xbbe4348b8283ff 0x1662198c72d0e7e 0x64c48c81d507a2 0x544e985b68753) (w 0x204c44983a90572 0x1854324872d0662 0x24fc0ff86450ca6 0xd7c01e827707d6)) (q (w 0x7fe28685c6807b 0xcc613a88bd1545 0x240a1d4c8190b29 0xf46339885d0836) (w 0xff61e8847d1139 0x51c23ec5310b95 0x8941fe87450f62 0x19c18943fd942e)))) (q (q (q (w 0x71c15c8ae303a2 0x110c193807f0562 0xa1c2278175127a 0x7ac13a8431028a) (w 0xd7c01e83f304ea 0xfc417f880680ff 0x19e403f85631292 0x904399407f87e6)) (q (w 0x1fc00a81d184ea 0x1fe1f9835f007a 0x1702143c3f308a9 0xa1c3a287b108fa) (w 0x894146811b03ce 0x1ccc0ed86e107a2 0x24fc1f983db021e 0xd7c01e827500fe))) (q (q (w 0x11340f0876e821f 0xa1e3c8811b0976 0x1b841e881e107f9 0x4e408d828703ce) (w 0xf6c08782b903d6 0x9d403f893f07e6 0x1fc139835f007a 0x1f2a03fc03d06be)) (q (w 0x2462087c47f1416 0x46e13a819303a6 0xfc417c830308e1 0x19e408742879292) (w 0xfcc1af803d04ea 0xf403f813500fe 0x1fe0bd8b1a807b 0x2a5209ac36306d1))))) (q (q (q (q (w 0x146417f8459143a 0x133409a89b907e2 0x13343c5803d07e6 0x32c3b2403d807a) (w 0x20b42cb8347107e 0x18d431d84890c7e 0xfac49f863b05ca 0x25c1ed8631065e)) (q (w 0x22ec5384135807a 0x1f24411851712d2 0x25a40228a7085ff 0xe2c2a78824865f) (w 0xd7e0b681c10fc2 0x7cc390851711d9 0x23c4066810a86d3 0x214c1af83691092))) (q (q (w 0xd7c2b182fe86bf 0x66a17fc03d026a 0x2224538832f13e6 0x4d40f982ff04ee) (w 0x19e43b84135807a 0xe3217fc3f3026a 0x16d40658a6b0976 0x208406a8225045e)) (q (w 0xf423f84d91022 0x24fc04b83f30c7e 0x25c31582ff07de 0x153c3f642ff826a) (w 0xc0c17c8475032e 0xf447f828707e2 0x5943f0428787e6 0xa1c13b8889019e)))) (q (q (q (w 0xbe601e813505fe 0xae4395820f07fd 0xfcc31a85310092 0xbe431f827d07b6) (w 0x1092107c097007a 0x4d41438889019e 0xf417c820f04ea 0x83e266878a826b)) (q (w 0x1f641b1827b1371 0x4d4266820f07e6 0x1c741bf821e841f 0x13340f98ae7047a) (w 0xa1c282820e850f 0x20e201ec03d026a 0x11c433341358a62 0x19bc1f9865f026a))) (q (q (w 0x12f43888513099a 0xa7432b862f0ffa 0x1c14f800b001a 0xf604b803d0542) (w 0x25e26e84e30d49 0x25c31384d70c51 0x19f424486a2841f 0xf5c1868400850f)) (q (w 0x27cc066800e85f3 0x27a411042ff8446 0x740e4430d82be 0xd7e0f8821b001e) (w 0xda635e845712d9 0x245c157437f8772 0xf46446866b090a 0xf443e784851119))))))) (q (q (q (q (q (q (w 0x1dfa1bfc66b06fe 0xae21e8c66b1246 0xf441bf43d78f52 0xf4615086f286ff) (w 0x22042668485055e 0xff6150877e87e3 0xfc2212c3b907e1 0x109621284cd0dea)) (q (w 0x10941d984cf0fb1 0x1f3c1b4442586fe 0x13341e883e90e12 0x19c444b861a86d3) (w 0xdfc1b484248863 0xdfe0bc81c286d3 0x11361728ae10d09 0x115609586af156d))) (q (q (w 0x11a23ec5270369 0xfdc56f40478326 0x81448f80da89b3 0x137604b8adf0762) (w 0x19ea28bc82f0b51 0x172405984d913a2 0x11b44f4451989ba 0xe945aa88710846)) (q (w 0x77450d84a30602 0x2b7c04b866b0896 0x81406d85190572 0xe641ce856c812f) (w 0xe66292840281b7 0x145a28cc5250509 0x2cc26c867b012e 0x1c9a04bc4dd0b92)))) (q (q (q (w 0x19ac36284d9867a 0x93226ec0970c4e 0x4ba26ec4dd07e6 0x14e63a6851780aa) (w 0x108a1abc36106ad 0x26ac0bd88730dfa 0x13741f9804c86c3 0x25c4bd862689bb)) (q (w 0xe3c1b8873b049a 0x13740d380148ab3 0x19c1fb867a8adb 0x37414245f38d0e) (w 0x15b42e485f3025e 0x14942bd86510ab2 0x137434780970c4e 0xe7c00a85c881bb))) (q (q (w 0x2e6435245598d4a 0x189c292857b0ca2 0x285c516456d812e 0x189c292857b0572) (w 0x74c26e868f012e 0x1a3c292857b0572 0x25c313823909ba 0x1cc42a842398ca2)) (q (w 0x15ec15c866b0472 0x25c31385250ca2 0x189a11cc4dd0d1e 0x160a2f9c09702be) (w 0x8845278603819a 0x9342f981c70082 0x19ac04b862703d2 0x17ce1fb824c83d3))))) (q (q (q (q (w 0x1d3410e819103f9 0x2404b862702da 0x180a0fec5f300e6 0xb0447a4603819e) (w 0x9340b6821d134e 0x189c33581fd0c06 0x1644a741fd812e 0x7f433d81dd0b52)) (q (w 0x25c3138a2f03d2 0x7a604b8627047a 0x28b20fec0af0001 0x253c4d5467982f6) (w 0x7a42a8874d00aa 0x70c0bd80970c4e 0x189c0f4855102da 0xaec4a04695812e))) (q (q (w 0x108c3a5875108da 0x19ac439818306c2 0xa041318695009a 0x5b411082250a4a) (w 0x25c31381e90aa2 0x19e402043618472 0x1a541b086030322 0x7a42a8804d02da)) (q (w 0x183a0f4c0970c4e 0x2b1a06ec1e901ba 0x17cc1fb804d0896 0x183c0e785a90396) (w 0x1a3a1b0c23903d2 0x28921ccc4dd0732 0x26742a846038396 0x72c1cc83270c06)))) (q (q (q (w 0xf8c37182708c07 0x80c26e868f0a82 0x8e429282850506 0x19a42fa81e90c1e) (w 0x68c0da42038d2e 0x14b429282830406 0x7a430780670472 0x19ec195847f0d42)) (q (w 0x180c26e868f0732 0x14943f282828347 0x180c0d183db0472 0x1374347852507fe) (w 0x12142118adc8347 0x296c5aa836508fe 0xa14112866b113e 0x1320dac2390a4a))) (q (q (w 0xe6419381b507ee 0x6d60d185f30346 0x80e44f847f0419 0x68e0d183610369) (w 0x15420dac3f70d0d 0x83604b86271156 0x189a138c1a3071e 0x1a3c2b680970406)) (q (w 0x80e0f4860f09ba 0x59c227823b0ffd 0x2034352839f0b92 0x73c2d484dd0d1e) (w 0x72c11c81e90c1e 0x189c13881a30406 0x134c43f4097812e 0x137434785590407)))))) (q (q (q (q (q (w 0x73c2d4818b071e 0x7a430781a301ba 0x83433580970472 0x14bc04bc1a3071e) (w 0x68e40e867a81bb 0x104a0f4c0670629 0x4fe09f820d8776 0xcec06a8b170841)) (q (w 0x16a423f81190682 0x8e65b981cb039e 0x282c1f082770bc5 0x19ac19383470802) (w 0xaba138c47f16da 0x10fc2b581751122 0xe3c366432b88a6 0x1a1c0e685c886c3))) (q (q (w 0x1a3c04b83f7002a 0x14c428286a486cb 0x8741af82208733 0x19421afc19302be) (w 0x72c0e985530f86 0x1bf40af89e906be 0x2dcc0c985230cd6 0x11fc5b9435f81b2)) (q (w 0x104e13a81ea87c7 0x1176202845d0e11 0x1f0c33589df0a42 0xd7c30785230472) (w 0xc9c187423987c6 0xd7e02c8314861f 0x3a26ec16b0d8d 0x9822a0cb3100e6)))) (q (q (q (w 0x29f22acc1f1012a 0x1054303456b83e2 0x17ce02486488adb 0xfd406a83e90a41) (w 0xc1445b80468beb 0x110c3d7404787ea 0xb5c3c983c30702 0x134c15c80150a06)) (q (w 0x72c0b981d702f6 0x149c22c849f1192 0x2992301c6430e7e 0x134c16b8221002a) (w 0x8f4455817303ae 0x1164301849f1192 0x1cfc44686430e7e 0x181e446873e8c07))) (q (q (w 0x5428182d70785 0x116424f81d702f6 0x8844e9861e85af 0xb5c2e086730706) (w 0xae400a85030f26 0x5cc0eb817b09a6 0x197c22c849f1192 0x1cfc30186070a6a)) (q (w 0x15403383d685af 0xacc221868a87af 0xe3c29283790562 0x8f430f80b702ea) (w 0xe9433f849509fe 0x121442f89670b82 0xde639f82d70cbe 0xae434589ad1579))))) (q (q (q (q (w 0xc642d181c70886 0xde43398ac7063a 0x13fc0ba823d0c3e 0x125424c873f0a4e) (w 0x187a1bcc64905ae 0x22ac5ae85c110ae 0xabc2d186730ede 0xde4269818b0f26)) (q (w 0x121432f873f0932 0x2764251437985ae 0x259c5ae460388b2 0x19fa334c65f0c0f) (w 0x168c1d6805b1242 0x78c15782b90a06 0x128c26981d702f6 0xde432f84590c06))) (q (q (w 0xb5c24286690b82 0x28d442843ad8e7e 0x128c266817b0d1e 0x19fc2e084590c06) (w 0x19a41d6867307ee 0xb5c39f848506f2 0xabc1ae882886f3 0x1f6430a876f016e)) (q (w 0x1334112817b047a 0x190c2428525152a 0x1cfc29a82d708b2 0x214432843ad86f2) (w 0x14d43238395075a 0x20bc2cc43ad86f2 0xabc25183470cd3 0x1854269817b0166)))) (q (q (q (w 0x19144bc84fd0a06 0x16dc1d683f7074a 0x121432184590c0e 0x1cfc16b83790a6a) (w 0xde622c860a85af 0xde61bc84051441 0xaa4156833d100d 0x134e2288982875b)) (q (w 0x134c45289110ca1 0x11fc1d680d5082a 0x191c32185250a46 0xeb616b83f507e6) (w 0x148c43b89010c99 0xd3c1fa86430a4a 0x14d616b83f30c8e 0x113c326879f0fbd))) (q (q (w 0x19442118535088e 0xfd429382ab09a2 0xeb432782d707e6 0xac41af4535898e) (w 0x5f40f182e10b32 0xb94293845b13da 0x191426383ad0c9e 0x190c29a877f07ea)) (q (w 0x14d43bf880705ae 0xe82158c64305ae 0x19421afc10501fa 0xf641a6834f0fb6) (w 0x11ec32782e506be 0xac428d87a70a3e 0xfcc32385270a46 0xac616b83f50c8a)))))))) (q (q (q (q (q (q (w 0xae42cc805b0259 0x128c07e81d703c6 0x1c2420385d308b6 0x191432182b107d6) (w 0x2482158c2d707ea 0xae42cc85b700b6 0x12140eb81e30776 0x191c321849d0946)) (q (w 0x102c1fa864507e6 0x194202dc2d70562 0x4642b1886b09ee 0x116c0bf864d100e) (w 0xe3c205805b089e 0xfcc32386430562 0x16e16b83f50c8a 0xac629285230959))) (q (q (w 0xac408f841700dd 0x1c32d8667069e 0xfcc22c842506f2 0x105c5c5869e86bf) (w 0x108c26a82b10556 0x19bc26384a7069e 0x23e431442b18d12 0x21f4371863f1256)) (q (w 0x75c0bd81e30572 0x116c4f681cb02e6 0xac435284d1055e 0xd7c3378689083e) (w 0xfd41f9848508fe 0x147c26385210a66 0xb5c1f5805b0563 0x180c20587d88743)))) (q (q (q (w 0x3045618216875b 0x57c51b862905e6 0xae40eb89fd02aa 0x107c33e82e5152e) (w 0x11ec1fa8525075a 0x18fc31783788777 0x4c3d3851b0776 0xb5c02d853307e6)) (q (w 0x127c205896c8777 0x1454212c459093a 0x14d61a488ae895b 0x1666299817f0942) (w 0x1a9451586b50c51 0x1dfc0b9817b09a2 0x4142cc849d093e 0x12b4337867d0c7e))) (q (q (w 0x4c1dd84c70a2a 0xfd41f983a104ee 0xb5c1f5805b0a66 0x105425e86a48743) (w 0xf64231834d069e 0x19c0d884a28777 0x1c24203812d08b6 0x14cc33e866f0562)) (q (w 0x14d43e542b187ea 0xeea256c3f50cfa 0x145417285270a46 0xac4256847b083e) (w 0x1794344867d01fa 0xac629983f507e6 0xeee172852314b9 0xe8415885150759))))) (q (q (q (q (w 0xac2256c2d700b6 0xb5c02d83a1084a 0x226c2c544ad895a 0x196c32b85f500de) (w 0x111c003800b001a 0x227c24e87090842 0xfcc2908407139e 0x199a037c4a707ea)) (q (w 0x111c22b87091136 0x11fc202851309fa 0xeee07e83ba89fb 0x11fc28f84c706bd) (w 0xd7e158836900de 0x21fc34d83bb0bbd 0xd7c202851309fa 0xac41b4806f08fe))) (q (q (w 0xfcc32d837880df 0xfd432b837886bf 0xac4256835f00de 0x16e1d0805b05ae) (w 0x47a037c45912c9 0x184441b42b18896 0xd7e360866685af 0x21da1b4c77f113d)) (q (w 0xeee22583a1823e 0x1ce4438896f0845 0xc9c18844ad88b2 0x80e101836889fb) (w 0x14ba037c06f0a05 0x1164037436980b6 0x2d9c5b9884480df 0xa9c15083f70cb6)))) (q (q (q (w 0x14ce1af848708be 0x1ce433584df0e0d 0x11fc24a86670efa 0x2c00686630a66) (w 0x1e4a299c05b000e 0x12b40378533122e 0x187c56785c080df 0x1a32299c05b0c92)) (q (w 0x1b045054535890e 0xbdc06a459988fe 0x22d429740d588e2 0x16c256806f1156) (w 0xbdc4b7874e85ef 0x49a17bc06f095a 0x1bc17b896f0e8e 0x49e1ac852e80df))) (q (q (w 0x20217bc23d095d 0xb3c21e43598326 0x50c4ff443d90ee 0x39e0738644895f) (w 0x140a2efc7b70f9d 0x177c28045f5911e 0xc4622683108bbf 0x46a226c24d0a5d)) (q (w 0x11e13a80470542 0x5042c888c30b59 0xcec250411b8286 0x64c0eb89948c0f) (w 0x193613b85da8c17 0x22408b801d01dd 0x4ba015c02b0116 0x2cdc27f408987ae)))))) (q (q (q (q (q (w 0x146208bc17b02e6 0x229c2df40ed81da 0x3b433883f5002a 0x3b60d3861d0a4a) (w 0x114c19187a91529 0xae436e816311ea 0x187456f815101da 0xd8430140ed87f2)) (q (w 0x16fa1b0c4cd0e72 0x8941138503077a 0x14940768453050a 0x3b630e86dd02a2) (w 0x2b7a162c0210589 0x1b74121861d152a 0x54422980ed0c8e 0x541e140ed8dba))) (q (q (w 0x114c32d89ec8a33 0x1a543b785188d2b 0x2b7c0768ba10396 0x1a560a886dd0c3a) (w 0x1a541d983610cfd 0x187456f85251742 0xd860a886dd08a6 0xc8c01087eb0e71)) (q (w 0x2c0451b88f5038e 0x54422983611606 0x72c30e8adf0dba 0x54629780ed81da) (w 0x26521b0c1410029 0x24221e0c1630782 0x259c38e469581da 0x1a6e253898e8d2f)))) (q (q (q (w 0x1a1a35acabb025d 0x5bc59846958d2a 0x128c18d84408d7b 0xc6e2278163038e) (w 0x64c3ce46c583ae 0x1b4e369861c8dc7 0x1a1c341871b14e9 0x14ba379c1a10d0a)) (q (w 0x19c237ac6e30342 0x1bcc37a84890d8a 0x24640c489df08f6 0x1b4c32381db04ea) (w 0x1b8c34280ed0cb6 0x19c2369c4eb0072 0x50c2d086c5105e 0x1bce13a81db051a))) (q (q (w 0x11ec3798a750d05 0x24644ef81891576 0x76c0e882750cfe 0x196c293805b0a62) (w 0x1b8c0d086850d0e 0xc6a0e8c4eb0072 0xc6e0e886d30396 0x71c22082cf0589)) (q (w 0x11062278163133a 0x3b418d88d50ce1 0xe437181a10d0a 0x1c6c297431b83a2) (w 0x3b40e8831b09d7 0x74601c86e30342 0x141402d80ed09d5 0x6840e886891602))))) (q (q (q (w 0x10820d0c0390dc6 0xe40d084230c16 0x277c35384ac8343 0x113c374847f0a42) (w 0x1f0c0e8c4230842 0x72c323805b0cb6 0xc6e2118421162e 0xc6c282827513bd)) (q (w 0xc6e211803908fe 0x1682275c2291011 0x3b459646a78d7e 0x1662369c1a10c0a) (w 0x122c34286d3066a 0x5460d0860502a2 0xc9c01c884b0c99 0x54436983390cfe))) (q (q (w 0x1a520a8c6870a12 0x68430286710922 0xce64da8646866b 0xd0c19c832b10e1) (w 0x122c341868511ba 0x128c0e58695091e 0xc6c0d086050cb6 0x546227833502a2)) (w 0x544341848f05f5 0x5460d0860501da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(9,117660630597718),(10,15033811097),(11,126456051982451),(21,4381515510643743258064598974210183),(24,534854177714488233604045881489),(28,117660227911766),(30,133605495595214),(32,96768768655499),(35,1058469620443734191),(36,824229107063062575),(37,70376663900207),(38,136355683942519),(41,130302598029450),(45,1572993),(46,14942159963120948363279),(48,851243555451494426),(50,53330676514872),(53,8966171565502290649262),(55,136903694745678),(60,113261375783055),(61,117659959230615),(63,16712097969),(64,58639802121816484214218808),(67,544983388030165042),(68,101715966287894),(71,65289816507427531120648328),(72,8117414157133615882380),(75,16241320050),(79,116010826260627),(98,968380582781444234),(106,1062978719844016334),(107,846779546228940855),(108,16241868923),(109,123314123386405014953541657),(110,1089941486756053102),(113,136905506873497),(114,102260353384506),(115,9150512907648506642489),(117,9150639005139001606187),(118,117659958960214),(123,65289853400915678606860424),(125,4501550550019692224577),(134,12483526811),(135,129206039625916),(138,846779546229506194),(139,9187573050975660171441),(140,15772287152),(141,68009198521700650716880924),(142,102264782938136),(143,15571148995),(144,15503843473),(147,74961296950382456690557006),(152,63225945612343),(154,544994385294123063),(158,106115221364881),(159,68010194857576208979402897),(163,8264825944947099623471),(165,4543804506497560939118584090755216),(168,1089988769782693974),(169,1819509228529090594),(171,127558450012336),(173,1324114368627269638),(174,7896048723000072126550),(197,116562259886225),(198,837769591551082543),(208,1089988769783078998),(209,73147612721771263837487151),(210,12953297049),(212,73450914551752541345341593),(216,1450030),(217,8707903640970076594321),(218,133054799429718),(219,128655813443690),(221,119309226336310),(224,1094477526070583435),(230,4722897968105324732441),(232,133056142262460),(236,1013416031648342161),(244,495439394686681135),(245,12953551008),(247,11289920815357093109778),(254,123615100178949695544049670),(255,128653062004760),(257,9187541525228110414018),(259,15503999161),(260,15839207600),(261,1117025762320244814),(262,68010194857576208979460249),(263,136355683680375),(280,1058470171071824015),(281,1121525515335360706),(283,133051108515864),(284,8929237542205150609473),(293,941366133386502310),(294,133056343752823),(295,453131393819600686969470279706),(308,14429905049),(309,12483764399),(312,73148682898652562061148257),(313,106115422724249),(319,74960116115567355575631920),(323,1117021364273741935),(327,102266796204086),(337,14794739153262386675778),(344,16711999683),(346,106115422879897),(347,12027736550504451858438),(348,1425454),(351,1040455773166624934),(354,963883583378350223),(355,1035941177416278150),(356,569515289851756770775348134022),(357,864791741755744320),(361,1049465170840576134),(362,7416487435122425118868),(363,1116998272919207993),(364,75263934283242612441890950),(369,11677155345),(371,7158165463547868733606),(372,15503999171),(375,8634004073581015646272),(376,128656686538890),(377,1099011914909302966),(378,5302083631),(379,1121502972125511855),(380,38690127733175009847926810),(383,64986920965243517535568010),(386,8670987641421523443850),(390,100617059385494),(391,941312800562167878),(392,70730646913560511880224782),(399,128657893843040),(407,1094478076094898315),(408,869297544366358674),(409,15772475585),(411,129758144512206),(418,1013426478418247825),(424,133605092925618),(426,117661972979858),(427,134706416476306),(428,71031550081329409496195128),(431,15839289450),(432,106114550341785),(434,73148277160370875917025390),(435,15772434638),(436,105561304514670),(437,1035947225669755014),(438,134702188167317),(441,9187573050975391776947),(444,16711950530),(445,64877025058838),(447,128104917229738),(456,63227824889878),(459,1117015867252736089),(460,1089977221353717857),(461,136355146326136),(464,8560329705974331457736),(465,133055268978755),(466,1121515618656944322),(467,1099011912359174291),(468,819734302320672794),(470,16712106209),(471,977399330331181209),(474,237582),(477,9187519004480456212680),(480,127008761045162),(483,1053921484756082714),(484,4538394489224220499982),(485,968389381894357081),(488,16376553667),(489,569514684835354519770178641962),(491,101715966287887),(497,16242286715),(498,12483526670),(504,1121529912643715272),(509,73449401725068867697614982),(510,124809670983889),(518,116009685147786),(521,12953542816),(524,544999333096251417),(525,9150512885652569923662),(527,136355347628138),(528,16242229475),(529,16242262243),(530,16712040673),(531,576527280676577368),(532,127007083331729),(533,136904701329591),(536,7896134305131719491634),(538,12953264273),(539,136351925075995),(540,1058470171071824010),(542,70126220951341723503149250),(544,8523413693231168618671),(546,1040455773166362759),(548,7600896313671134404686),(550,8929260077246053302382),(552,128107333386434),(554,12483526678),(558,1121520017106026679),(560,15772229808),(562,8633760844016094396440),(571,1121529913650503862),(574,580990743364321294),(585,6604483882421463040082),(589,5838954521),(596,1819521877275213875),(598,16711999704),(599,1013416031581241489),(600,12953510048),(609,549505682912428097),(612,47831910129681),(613,106115221397649),(617,1058469621718941890),(620,136904701649101),(622,8670811988390866698375),(629,66524816048183),(630,75264598406567164418392216),(631,129207784390830),(632,8965959893569615552647),(633,4464643554371925901368),(635,133605831155925),(638,941312800562167822),(642,2040001),(647,1053965470590263392),(651,1171478),(652,8265118743802991411374),(665,8265006136216093720636),(666,1053965465556934752),(667,14351864145614343323654),(668,1040432130981969942),(669,282280554242613596177798807570),(670,1117019163908300858),(671,1747451634491162658),(672,62569069289981063516536975),(675,3318037),(676,1769969632628015138),(677,74962034712074406977085519),(678,9150593986187239162008),(679,1022435325195247754),(680,136355684073591),(681,846779546028261515),(682,864791189852258333),(684,842273747041968275),(685,3186995),(686,14315123807345938333762),(687,1089997567486255182),(688,136902151209135),(689,15705358563),(690,1117010367815278650),(691,3187015),(692,1116971880411979792),(693,842274297670353043),(694,124801751048234),(695,8929151952371149709393),(696,4058765624810899103782),(697,113262180917326),(698,127008761110705),(699,124804368777350),(700,80273610948675),(701,869295341987176495),(702,1058459725509836934),(703,1117021365884346474),(704,1035908187906162790),(705,1089951383434608754),(706,83568722632727),(707,486447590205251631),(708,1116972981198831736),(709,1053922586415644778),(710,657604719695413264),(713,128655075270710),(716,129206643654844),(718,544971292731129894),(728,1062978718233125003),(742,53332220059677),(751,9187577556224152453304),(759,8302025739449549455513),(761,8265006136764238659631),(762,9187523507528918335672),(765,1099011914909532372),(769,16712106192),(771,129756265054353),(772,1040428282691068039),(773,129208119943343),(774,103366643605651),(776,1116992773347090489),(793,4722911482202070384665),(820,864770298594459670),(828,1089973376687415471),(832,576527277119471671),(843,9187573035580014395545),(845,1058472369826644083),(851,64682844556658727471996975),(852,544983387358937113),(853,4722659247085148381201),(854,35667370426252419142180911),(855,483350),(856,136351925075990),(857,9150593986187708997784),(858,117659959230478),(859,70376663924795),(860,102816619348115),(861,12282380438),(862,1040445325121503367),(863,544971292731105297),(864,15839617219),(865,4722911454161839267857),(866,127008761307311),(867,1058448728514674830),(868,4058747597217511890986),(869,828762948495417479),(870,114907555831896),(871,1094503916832973002),(872,5838954551),(874,136354878636151),(875,483342),(876,127005942538390),(877,136351656632407),(878,136353804632183),(879,1008923428546789520),(880,136354878374007),(881,129207784399023),(882,8965991420966902775942),(883,1062978716488294539),(885,1044962122311065775),(886,1121523864993988761),(887,136905506832562),(888,15772434634),(891,102816283861146),(892,963850593868234838),(893,117655663566870),(895,8633940988001188962368),(896,864771402066083904),(897,1008886590141939808),(898,837749804301860987),(899,576525631207882859),(900,123709890822338),(902,58639839069354975732777094),(903,963875885588340800),(904,819735405792378934),(905,9150548936445525671993),(906,1040432131183337622),(907,1040432681274704047),(908,1089999768120082543),(909,1053968771004096598),(910,136905506881720),(911,1035951073422860384),(912,103366643826827),(913,1053968769125048378),(914,1058448728581857446),(916,1062978718233223343),(919,1117015865104982112),(921,106115490054319),(922,136905506963634),(923,1089999766509469807),(924,136905507012824),(926,13758759057),(928,15503769766),(929,15503769775),(930,1117015865105063990),(931,16712098008),(932,15704998011),(933,1044962120432017583),(934,1040432130981970062),(935,128658297176175),(937,126456320450662),(938,15503745190),(939,4353868498392762998809),(940,783706608773414958),(941,1053970418393022639),(942,927821796849270862),(943,126457663070319),(944,1117019166458519654),(945,842269899086766219),(947,106114617491598),(948,1058442681200550027),(949,128655746359360),(950,133054732394574),(951,14564270256),(953,1053965469784858720),(954,968376736504135827),(955,105565599522880),(956,58639802157838136153030790),(957,1053968769527701568),(958,8634112134683976319087),(959,123709286916290),(960,4058576456033222402062),(961,12282355851),(962,97315369525308),(963,806209208243904534),(964,103912439291960),(966,1116998270905163831),(967,12282355882),(969,116562259992770),(970,1022419930287661190),(971,129207784136843),(972,129207784038539),(973,1035941176476033082),(974,15772434602),(976,133605830647955),(977,1058448728581857422),(978,70729798237272470224715911),(979,16376488156),(980,101716570980494),(981,36876591447815424003498039),(982,136355885498585),(984,531455546046693401),(985,545000429789265945),(986,11745443982),(988,554643081245639262437437128726),(989,12953551031),(990,96218408689806),(991,977391632407462054),(992,1094498968694833299),(994,134155184119995),(995,905332938857906342),(997,1933520),(998,1103501219409182857),(999,1121520016837673154),(1000,97313289150520),(1001,35667370430758769427669039),(1002,1089998118584795319),(1003,58337607564875981765623830),(1004,16712106200),(1006,684627416971264024),(1008,1094477526070509718),(1009,1094477526070542490),(1010,15839494205),(1011,1171482),(1012,9150404799263593209904),(1013,977398780709625990),(1014,133603213631638),(1016,102816082411659),(1017,553978492321456153),(1018,136905573982409),(1019,819750799357165583),(1020,1269782),(1021,5838684185),(1022,1094498968359362743),(1024,127007620407462),(1026,47832715468825),(1027,116562192826562),(1028,66524816048184),(1029,15839592641),(1030,136904701509808),(1031,133603750527158),(1035,129207784554700),(1036,5301813265),(1038,576527830432210991),(1039,576527830633791591),(1041,1099011914909311159),(1042,15503999174),(1043,576527829895405623),(1045,237590),(1047,5301780497),(1048,130301792436240),(1049,5838921754),(1050,136905506873557),(1053,15503999159),(1056,106115221422225),(1057,8596714223584733315142),(1061,70375254392861),(1062,1040455772629557383),(1063,1058448728716075162),(1064,63227824889881),(1066,12282175623),(1068,3959873561),(1069,576514084456497177),(1070,1117015866715676750),(1072,73450914385104509913620614),(1073,106114617417881),(1074,12953551032),(1075,531478088182710297),(1076,1053955575388168256),(1078,100617193570454),(1079,98414478458939),(1081,127008761127095),(1082,828762948562706567),(1084,1044962121035997319),(1085,549497982438301743),(1086,113259361722383),(1088,136905507045596),(1089,9187523495984113320089),(1090,601697498747260694643942219914),(1091,3691200537),(1092,73449401725068868234485894),(1093,102266795638798),(1097,1035941176878686272),(1099,47832514355250),(1104,544988885588344857),(1105,67625804259353),(1106,133606502310101),(1109,16711876791),(1110,5301985306),(1112,53332220182593),(1115,846779546028187787),(1116,1053945679448522926),(1119,6936818042712114741386),(1120,8633918497494601515146),(1122,69520835551190734189494319),(1123,549497983914860570),(1125,5838921757),(1126,133605831123122),(1127,117269494144196338226946082),(1128,1843405),(1129,70376663900239),(1131,74962034901235487602073643),(1132,576527830633791575),(1133,66526963761232),(1134,129207784562893),(1135,8375668589010365948038),(1136,67706967170390784600113296),(1137,74962034820175094168346721),(1138,128105386918038),(1139,1062963869859192888),(1140,576527830633791543),(1141,1053965471932342368),(1143,127008761258150),(1145,5838708761),(1146,136904701427887),(1147,129757137608891),(1148,5838921742),(1150,101167352135857),(1154,101713416036400),(1156,70376663965806),(1157,4353949547791953354777),(1159,66526292623385),(1161,70376865292398),(1162,134155184070813),(1164,7158183480145401471146),(1165,1098999263947923512),(1167,136904701575321),(1171,10402586679),(1173,1094477526137757862),(1177,1094477526070608022),(1179,101713416036412),(1181,1117025764334338265),(1183,121509458231453),(1186,130306356609218),(1188,133605831139541),(1191,1237006),(1192,8929066404873044705419),(1193,7933054826979652026503),(1197,1058449279075721355),(1198,1269774),(1199,129207180558530),(1200,1116992771199787037),(1203,1121515617918664857),(1204,1094478076094898330),(1207,16712032472),(1208,1094478076094660755),(1210,1089974476467519658),(1211,842273746773524627),(1212,136904768684215),(1215,15839584449),(1216,1094477525197996179),(1217,1058473470882119874),(1219,133055471313042),(1220,549504033108009025),(1221,127558852591793),(1224,102266795638806),(1225,4543735175809403536546901261418632),(1226,127005405601962),(1227,127558852821167),(1229,123615100178949695544115210),(1230,15503851696),(1234,8670978634221530464400),(1235,873796744135131270),(1236,8966135548799832473746),(1237,1040432681274695830),(1238,67707557569739948162424879),(1240,8670987639222433071242),(1241,1040450824424702118),(1244,1099001468609331356),(1245,129755392737456),(1247,1040455770549117063),(1249,13960159408),(1250,8486511180284925698087),(1251,136904701657254),(1252,100617059246230),(1253,544971292999614493),(1254,36876591452328371157786674),(1256,5301985302),(1257,43434400669721),(1262,4501537042520552955954),(1263,136355684122812),(1265,8523413693231168536710),(1267,1094503917638443174),(1268,12416573610),(1270,1044958822836748464),(1271,1008908581582118970),(1272,15772483760),(1273,968374537145409671),(1274,7084252356221592076352),(1275,8929070911221920907410),(1276,136905507045564),(1277,1058470170803527855),(1278,1053944579198673062),(1280,123709286932626),(1281,11745239175),(1282,96768768532615),(1284,9150638973249540505710),(1288,8634116660276386717862),(1290,128655344214191),(1291,106115422945456),(1293,136905037242544),(1297,16376488124),(1300,9150422813659485626426),(1302,1089973376754573487),(1304,8117414157133615890576),(1305,15637799054),(1307,128658095595687),(1308,58639839069350577686372486),(1309,112163810410637),(1311,927841582420713487),(1312,576527830432440367),(1313,1062970471224918172),(1314,1008925627905581208),(1315,1062963869389430840),(1316,1053944579668443311),(1317,96768768458791),(1318,8596714223584733315110),(1319,101167351849095),(1321,136905506619559),(1323,1099011914909589718),(1325,136905574113464),(1327,85772310077578),(1332,129207381795003),(1334,1058473471016042667),(1335,1089995916877168823),(1336,1094478076094898346),(1337,1094477526137757831),(1338,36876480744838482845556778),(1340,136903694819512),(1343,1040432681274720431),(1347,123708011577497),(1348,127558852591801),(1349,136904701567127),(1350,96768768688263),(1351,8486430115490425069607),(1352,8634112124787297796143),(1354,136905507012792),(1356,1008919573410086987),(1358,517946946456313882),(1360,58830046748731),(1361,106115422896298),(1362,96768767647783),(1364,117657945169943),(1365,517946396499173398),(1366,8633913996085943459883),(1367,549505682912428129),(1372,963872585039691799),(1373,117659959230487),(1383,576496490458308633),(1386,576527830432407599),(1388,3154296849),(1393,128656685785135),(1394,106115490046127),(1395,1099011913835569335),(1396,1116988926331936888),(1398,113811198918795),(1399,96768768458887),(1402,3154329617),(1403,3959808017),(1404,1171515),(1410,129206509478058),(1411,1094498968627724434),(1413,136905506914492),(1414,127557241938065),(1415,16712097976),(1416,8966081495708430155833),(1417,601703543708413646072986476604),(1419,15772475568),(1424,133605428469948),(1428,100617126535310),(1439,126457662529583),(1441,136904701427878),(1446,75264635291046463315312792),(1447,16711811217),(1450,136904701575352),(1451,100617059180686),(1452,100617059221646),(1454,16711876761),(1455,954873085185982621),(1459,1121529913046384852),(1465,16242262139),(1471,130305953226799),(1472,128656685883470),(1473,8633940988001189216320),(1478,13960290480),(1479,70376462598231),(1483,105563585773582),(1485,85772310036623),(1494,837755298436825143),(1499,1925328),(1500,61026184060954),(1506,1053944575976980590),(1512,15839592615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c004804513ed 0x9d44ef897508fe 0x6840a8805b0a0a 0xe5c46d41518072) (w 0x2c820d0c6890cfe 0xc9c0d089ed0822 0xa34282865b0946 0x78414481830482)) (q (w 0x68601c815104ea 0x1d4146c8d30ce1 0x24640c886f915de 0xe9c23f868503ae) (w 0xbee02d865b0a3a 0x116c25187930519 0x134402d8485055e 0x75c48c81930d0a))) (q (q (w 0xbec0eb89bb0cb6 0xe40a880ed0cb6 0x2c4c0a840398342 0x98c0d0864700b6) (w 0x62c35340398072 0x128a146c65b11ce 0x16840e582fb8316 0xabc22d86bf050a)) (q (w 0x1a24389828d090a 0x187432d84cd09a2 0x684323805b02a2 0x1a12146c0390c0a) (w 0x181428e847f0096 0x68402d86470f12 0x5441468b1101da 0x129201cc0390342)))) (q (q (q (w 0x1dbc4a2404b8316 0x13040bd835d093e 0x133422c8a950e72 0x54624786c881db) (w 0x1d0c0e388010589 0x1fdc09741a1946e 0xc6e2848650851b 0xda2195c47f1485)) (q (w 0x9e40f5433584fa 0x10342b187fc8673 0x6440c9892b02da 0xe9e28389cc8687) (w 0x25a206c95f12dd 0xd341ec441189be 0x147604b881c8a0f 0x11e20dac0c10369))) (q (q (w 0x1002302c2ed032a 0x15bc29585230792 0x148c13885090eda 0x1db4033850901b2) (w 0x5cc363427196e6 0x189a1e4c193038a 0xfcc34382391196 0x8da2b7c3eb0bc6)) (q (w 0x9d4145824111e6 0x10242f1856f0636 0xfcc34380d907d6 0x15be4e882b8846f) (w 0x36411b83e311ed 0x8e447c8626846f 0xfcc34382370636 0xf8e1fa876d00ce))))) (q (q (q (q (w 0x72c4ca84210461 0x25d413183c90506 0x8e41f1860f0326 0x148c1fa82370636) (w 0x212a118cb7301b2 0x9dc5db85e3064e 0x364291847f0a42 0x366118868f16e6)) (q (w 0x14ac291836504e1 0x8de15c82310d1e 0x10045b983270231 0xf6c118868f0a46) (w 0x75c11b40d981b2 0x26c5cd40d981b2 0x8c61fa80148137 0xd7a06cc50901b1))) (q (q (w 0x16043be848708fe 0x162c02d8706846f 0x9c605685168473 0x1df424786c70c01) (w 0xb6428c431b8b02 0x277437c42d98706 0xd962c183f301b2 0x34c1fb89d10eb9)) (q (w 0x14042638365002a 0x2b40f3875905b2 0x104415382a50432 0x3c3aa81f30b02) (w 0x8e2153c1f10436 0xc6c15389fb0ece 0x86c3aa85810822 0xa740f985830aee)))) (q (q (q (w 0x8e613881f1001e 0x21d2138c0d90a5d 0xa9e10c823903ae 0x17d216cc7cf14f1) (w 0xc6e13a8a1702fe 0xd9611c800706f1 0x33c12680d91521 0x16a1edc1f30472)) (q (w 0xf6e1ed83e38a0a 0x108400388dd0819 0x33c1fc83db03e6 0xa9c15c83650472) (w 0x8e4012821b1686 0x8e62708096819f 0x3641b442a78a5e 0xf6e06c844c86cb))) (q (q (w 0x93217ec2fd1475 0x1692208c8ab0706 0x15c2d385a9074e 0x12921d3c1e3025e) (w 0x1f3401a84850682 0xd60c382dd01d2 0x75c15c8411074d 0x22ac27f84c7006a)) (q (w 0x2b40f981e708b2 0x33c00580030436 0x7cc21189c70432 0x257c5aa40358436) (w 0x11fc23a842105d6 0x7cc01a81970f3a 0xd610c80cf0016 0x33e4c383570a01)))))) (q (q (q (q (q (w 0x34e00a83f701a5 0x11ca074c2750f75 0xfdc01e41878326 0xb9c360819c807b) (w 0x57c11a80410386 0xb9a10cc0e903a6 0x57c11a8a2d07a2 0x864572851503a6)) (q (w 0xb9427e421981d2 0x2d41fb867e8437 0xae417a86af0ce6 0x542e080e90c6a) (w 0xf43d342dd8432 0x29bc26883f905d7 0x464277818b0676 0x1eec13c814503c2))) (q (q (w 0x19bc11a84b1002a 0xae416e857b0a62 0x516282821901d2 0x2a8434483f710b9) (w 0xf840a286a3100a 0x172c3dd82790bca 0xb742bd85310c7e 0x5407482b90a0a)) (q (w 0x14c431a41458432 0x2172075c0eb11ae 0x24dc49542198a0a 0xbd620d840285bb) (w 0xa221a0c38506d5 0x14c42d5435782ea 0x4ec224436b8b46 0xfcc33884b1150e)))) (q (q (q (w 0xe160f0814507ea 0xe1201ac0350441 0x7c27840e981d2 0x15dc14f87fc803f) (w 0xe9e3068385801e 0x872208c45113d9 0x12c2d34035806a 0x1a02025c667039e)) (q (w 0x8f401a41cf8a46 0xd0c10f444982ca 0x12960b382dc88a3 0x193c5b982630a46) (w 0x13f61c48b0689e3 0x158c46080090fda 0x13c612b84f116e6 0x1454268804b0505))) (q (q (w 0x59c495817b0306 0x13c457387fd0ac6 0x98c5b985230c9e 0x24da025c2750572) (w 0x13f43fe44f18a46 0x87c0b385590ac6 0x9d432784f11256 0x12e1318b730096)) (q (w 0x12c5b9815f1255 0x95e025825713d2 0x89411a82810c9d 0x95c3f687e30686) (w 0x2dcc29182630096 0x171c3fd86848097 0x11440af823b05fe 0x3e4538832f0cce))))) (q (q (q (q (w 0x22e45b9804b12d2 0xcbc1d3404b8096 0x1d24286804a846b 0x95e1cc805a8097) (w 0x12f2197c14500b5 0x14140374343899a 0xe6601e8a5680df 0x7a210cc21900b5)) (q (w 0x1c11b41e98922 0xe9e19785f2846f 0x34a101c2b10405 0x47c21e40d387ea) (w 0xae099802a887b 0x1102018c2ab0061 0x113c08b413383ae 0xaae29382f8822f))) (q (q (w 0xa0a17cc89307a5 0xd021e9c27d00b6 0x2c11b4025804a 0xc61a38030846f) (w 0x1daa1a0c07515dd 0x114c2b143478502 0x11460ac86a88883 0x199a278c1d30335)) (q (w 0x1e401444fd8a1a 0x178413b80d680f3 0x12c2c987491196 0xd4c08a40d78a1a) (w 0x10b42b184c50e92 0x155c10881ab02b6 0x129c29485490a76 0x2dcc02580d70072)))) (q (q (q (w 0x4ac09680b9017a 0xa14131826d04de 0x109c08985230502 0x272c2c985290a46) (w 0x52407a40b98096 0xf5c0e381d502fa 0x5421d812d00aa 0x2cc1c681ff07e6)) (q (w 0xfdc5c0812b015a 0x35c01c84c50ac6 0x164c089827d16e6 0x2e605c838f0096) (w 0x1d2408982630229 0x2e41a985230502 0x2dcc02580d70072 0x5342ce85e68173))) (q (q (w 0x2e602580b9029e 0x2f602582290b25 0x14342f040b98172 0x9dc46f84c481eb) (w 0x9720a6c74916e6 0x5341a9858b0212 0x2dcc02580d70072 0xf1a084c74904ee)) (q (w 0xaa0a6c50d00da 0x206415785a70602 0x53401482bd0fa2 0xe7c0ff80c9005a) (w 0x199c29484f3071e 0xfdc5c081610a1a 0xac1f9831e8057 0x974290851f098e))))))) (q (q (q (q (q (q (w 0x35c01c83510336 0x9dc05e8b730096 0x143408480030e92 0x9dc12d80b901ea) (w 0xf405c80f50e92 0x12c5b980d70072 0x11427882b48057 0x1d24551827504ba)) (q (w 0x12c4438592805b 0xac3b5802d03fe 0x98c13a83468057 0xb611287490a46) (w 0xb458583ef1371 0x1ce454a83a50756 0x1334150856308a6 0xd44015839b0e6a))) (q (q (w 0x2dcc02580d70072 0xac07c825c8057 0x2a2454a402b8e92 0x38c0ff402d88a6) (w 0x2dcc11482270736 0x12c2c980d70072 0x1d2401582750ed6 0x1dac13185230502)) (q (w 0xae3a4802b04ea 0xfcc09d811b0bb5 0x3a40a28045876a 0x12c0f987488173) (w 0xfcc3fd85a08097 0x164407e81410b1e 0x3a405c80590276 0x2e625881450286)))) (q (q (q (w 0xf2205ec1431081 0xf2a06bc3050f32 0x12d446d8021140a 0x3540c58a3300ee) (w 0x2edc4f886e7064e 0xfdc23f84d103ae 0x1a7c33183f30d16 0xbac24882b9091a)) (q (w 0x1074227899681ab 0x35624882b901aa 0x354071c4cd05d5 0x1b941a882ae81ab) (w 0xb0c4fe8041090a 0x1d0c0b1849f0576 0x199c074c44f03ae 0x122415c80d50e9e))) (q (q (w 0x1d3a06ac3f70922 0xae406a865701d2 0x27c207ac3f715c6 0x2be40eb81099466) (w 0xfdc06a80f50c62 0x75c1bf89f081ab 0x35607a80d50326 0xd9a08dc481066d)) (q (w 0xae459f8145883a 0x3561fb80f501aa 0x3d621c879704bd 0x3ca0a6c0d10719) (w 0x6c01080270f52 0x246200dc0c9071a 0x9e0c8855302e6 0x444086803b0251))))) (q (q (q (q (w 0x113c5e8843e8077 0xa6c15d82af090a 0xfea086c949104a 0xbc4184414f84ee) (w 0x6ae082863082b7 0xf92136c105118d 0x9f615c826f90fa 0xad61b687c10155)) (q (w 0xaee1a981f70989 0x44215ec17310d9 0x2403b403f807e 0x24c3e04111800a) (w 0x9b431f40938152 0x2a63a48bc50a62 0x5421a81110389 0x78431f88590b96))) (q (q (w 0xb0e02d85310e8a 0x7141bf82fb0221 0xb0c29742eb83ae 0xd344d48009033a) (w 0x2a637087490152 0x1d24054885d0a5d 0x67417540a98dc2 0x2abc351419d8012)) (q (w 0xfcc37087490152 0x26a2054c3f701aa 0x676407819d0a0e 0x67415c89c50ae1) (w 0x1a3431a810505ca 0x3541f980a90ce6 0x13343a483f71292 0xda2054c10d05e6)))) (q (q (q (w 0x15fa0cec0b90e92 0x98c0ce853d10f6 0x67615c87490a42 0x14bc43e86d70a79) (w 0xabc1be83870062 0x1d2428a83d1097a 0x67424282b9065e 0x3544a4810d1492)) (q (w 0xb0e1fb83f3007a 0xbae157818b1719 0xfdc43e814b07c9 0xfcc00a80b9007a) (w 0x198c40f866e85e3 0x121416182f105d6 0x5415c8093033a 0x252406a803d1492))) (q (q (w 0xfcc1978749021a 0x21f4097419d8152 0x75c0f180ad0572 0x2a40ce83f7057a) (w 0x13343fa83f08153 0xd9c4a4803d0152 0xdf43ec40a987ee 0x16da0cec4cd0686)) (q (w 0xa04161c6150f62 0xfdc06b801505ae 0x208c37084bf03ce 0x16c131810d033a) (w 0x2a401e87c50a3e 0x194161428187e6 0x14cc03282ee8587 0xfcc02d83f705ae)))))) (q (q (q (q (q (w 0x3c4017814885d7 0xbac00a89e901e6 0x9dc12a80ab0502 0x147c3e286e104c6) (w 0xf41f984bf1046 0x2a415d810d1292 0xda2055c389033a 0x35c01580f181aa)) (q (w 0xfdc05483f3002a 0xcc2079c0ab0972 0x2a415d80f304e6 0x14ba079c0ab0972) (w 0xbae06b82818056 0x19417c42ef80b6 0xb5c131853300cb 0x11cc015836885e3))) (q (q (w 0x45428a82f10312 0xfcc19882ef0572 0x2a415d83f701aa 0xbbe086819d0dc2) (w 0x22b430d88870b79 0xbc417582b885e3 0x52a175c05b0dc2 0xc624282af0062)) (q (w 0x9dc12e80f905d5 0x5cc0be80788297 0x1f9c014407983a6 0x1e414481750302) (w 0x3c0a581eb0272 0x9dc12e872101f2 0x35437080f305de 0x2a415d83f7021a)))) (q (q (q (w 0xe1c1c4829f033a 0x12e449980ab0972 0x1e605483890156 0x12140c582cf0695) (w 0x2ae14d849f0946 0x95412389e90029 0x2aa079c52111ee 0x4e61fb894907e6)) (q (w 0x62c12f887d12b9 0xae41b384a30336 0xfdc4a48007140a 0xe3425e85150152) (w 0x84c388414b8272 0x13140f382bb0296 0x67405487fd0dc2 0xe340568225021a))) (q (q (w 0x54068414b8272 0xe340a580030aa6 0x60c07985150272 0xf41f9817b02ea) (w 0x12f4262819d0576 0x4e605480790ffa 0x7540be8149011d 0x154c020827704ea)) (q (w 0x4d42c5414b802a 0x1624381875d0e22 0x67415d83f307ee 0x52209ac0a90ffa) (w 0x9d40e2808f00d2 0x9c0b9817704ee 0x4d400581910296 0xfdc00a80c901ae))))) (q (q (q (q (w 0x2a403c894907e6 0xb0c29940c98272 0x5260f383f304c6 0x66c12f803114bd) (w 0xb5c0a4852106ce 0xf41f98a17038e 0x67437084c507ee 0x24c1c58139021a)) (q (w 0x8c00380031292 0x1ff406480d1003a 0xc605482bb00f2 0x252424c82e1100d) (w 0x1c1c5803d0a42 0x1ff406480d10032 0xc40bf80a90576 0xb5c0a4401980f2))) (q (q (w 0x131400c803184ea 0x2a403c87fd0dc2 0x66064810d033a 0x75c157845b0155) (w 0x24e290829b090a 0x11943d885930a5d 0x326370805b05ae 0x3d4241895310c1)) (q (w 0xa6c05483f71292 0x322068c03d0a42 0x35401880d110ca 0x1ff437084c503ce) (w 0x4e4086819d0152 0xc603c8019071a 0xc400a803d0125 0x1e400c838d07e6)))) (q (q (q (w 0xb1a049c94907ee 0x9dc15a82d50036 0xe3401880150126 0x1e425e81390032) (w 0xfdc086894907e6 0x1a44c940198152 0x6e0e181c502ee 0xc60be81d51325)) (q (w 0x70c00d81610269 0xad413a83830062 0x954239894904ee 0x1ff425e851501e6) (w 0x67400c837d098a 0x6e1f9803d0152 0xf1435982db0939 0x6c00a403187e6))) (q (q (w 0x25241f985150062 0x641be84bd033a 0x42c00580268037 0xc61be8134804f) (w 0xc40038485075d 0x35c01e85210063 0x9c12f819107ee 0x2a400d82bb0032)) (q (w 0x9c45b8030804f 0xf400d85210032 0x6e1fb80a901ae 0x6c1e281d70edd) (w 0x640ce894907e6 0x543b783c48037 0xfcc0ce89490036 0x78406440278032)))))))) (q (q (q (q (q (q (q (w 0xa94154802712be 0x79c00d8015078a 0x641be84c50ffa 0x4344a480d507e6) (w 0x18d200cc19d0152 0x274c15c401b8dae 0x9c47485ca804f 0x19c44580278e92)) (q (w 0x216431440318572 0x221411140798c7e 0xa840af8b570a9e 0x1f1c16340938032) (w 0xe343df83c48153 0xfcc1fb82470152 0x2944ae80a08153 0x71c02a8a030152))) (q (q (w 0x12dc268894f03aa 0x1484440851b04f6 0x71c0c9846d00aa 0x24c20e803d0386) (w 0xa84501800f06a6 0x24e0ea87690032 0x24c050c17913e1 0x11b41bf409383aa)) (q (w 0xdca054c4a10946 0x8f417b821d02fe 0x822064c15f0542 0x57c3c782e708da) (w 0x2ba2068c1d70542 0x1b3c1c6838f11b6 0x8400d803d01e2 0x11bc03b8055140a)))) (q (q (q (w 0x70c02081c70326 0x107437083f307ee 0x640eb80d10142 0x2a407183270126) (w 0x187a00dc01903ae 0x192049c673028e 0x26940c4809305ae 0x1940c58bb680cb)) (q (w 0x43c3d3826309a2 0xf41fb89f108b6 0x5400c841d0542 0x19600d82b907e6) (w 0x874049c4b70f4d 0xf44f881790306 0x23f2032c0650032 0x2312049c17b0126))) (q (q (w 0x1484131805b04fe 0x1940e5809308fe 0x6420e803d07ee 0x6c15c83f3002a) (w 0x16c48d401b81c6 0x292415c8225074e 0x88c3f08221096e 0x158c0b3803d057a)) (q (w 0x1961f980190036 0x59c032838b0e81 0x19600c801b0ac6 0x140a049c18d0c35) (w 0x19ca050c8f50702 0x238c29740e38806 0x19c15c40f18056 0x642b182a101d2))))) (q (q (q (q (w 0x12dc45c40f38036 0x43613b891501eb 0x72c0bd8a950fd1 0xfcc00a844f00b6) (w 0x158c15080e900ca 0x532087c01b0032 0x14ca09ac4bb03ee 0x4d445c80f104c6)) (q (w 0xb4221876f02d2 0x1b7c24280ab055e 0xfdc08784a3093e 0x54086844f00b6) (w 0x3a406a806507e6 0x6400d85630542 0x152c161402d807a 0x79c28f82630a66))) (q (q (w 0x20d41a884d105ae 0x78c214873d055e 0x3cc0868b97005a 0x3a400a8065007a) (w 0x6c00c85630542 0x16c013402d87e6 0xfc408b876e804f 0x9c41a80ed095a)) (q (w 0xb404980d5007a 0x3a415c83f3002a 0x642b180650542 0x38a013c3f70036) (w 0xc9c0c588350836 0x2b642cf81e30946 0x19cc30d85bd0166 0x3a400a82b9004e)))) (q (q (q (w 0x6c2b18065089e 0xa841f983f700b6 0x217417a401b8032 0x9d407a40278ce6) (w 0x10dc096402d8f8a 0xae403380310a62 0x118a013c0b9004e 0x11ec013868d1532)) (q (w 0x54193802d0e92 0x158c4bf80e9133a 0x35401e83f307ee 0xa8428281e1082a) (w 0x1662013c01b0032 0x7845db846104f2 0x60c0c588e0805b 0x1e9c4f8802d09a2))) (q (q (w 0xa8401e83f3176e 0x9c00d81e10032 0x18d446d863e805b 0x841c6838f0dae) (w 0x28cc062807700aa 0x1e9c4f886e7096a 0xf41fb8a6908fe 0xc9c21a82a10a0a)) (q (w 0x9c1f980150152 0x6c0f0802d0032 0x158c51b8a108033 0x9e07c87e68037) (w 0x1a7a016c03b0245 0x722018c67d091a 0x26b4141403b8a82 0xf605c805b0c92)))))) (q (q (q (q (q (w 0x108425981e70e29 0x188a032c4a7082a 0x14a43ab40938182 0x4c05c80388153) (w 0xe6420e87488027 0x1a5a055c0d9099a 0xa3a062c2a9048a 0x6400980c91196)) (q (w 0x32649f85d101b2 0x73408e8015018a 0xacc31883f50c6a 0x14ac29180ab0c72) (w 0x18bc00c80130a52 0x2ae06c84cd0732 0x2d3411e80a9051d 0x36400c8013023a))) (q (q (w 0xefc06480148153 0x1f6420286350152 0x36426683990c5e 0xa3a054c5110156) (w 0x14a429587530fa6 0xc9c458803c8157 0x15cc069801d064a 0x14ac3a9842f0566)) (q (w 0xe3c58582630a52 0x9405c83a703ea 0x70c15c80ab0442 0x11ac377817f08da) (w 0xf0c1ae84ed082a 0x259c22387cf05b6 0x4c1e888810906 0x114c0bc84fb0032)))) (q (q (q (w 0x36426680a90fb2 0xa3c3f98776804b 0x259c5858263023a 0x13341e887d90906) (w 0x2a54440823d0486 0x1d2406c80a9004a 0x9dc5398888804b 0x2a615d89e2807b)) (q (w 0xcfc02783f502b5 0x11fc1af84d28157 0xfa41f3874f08be 0x183408a40c587ea) (w 0x97c04d825a8193 0x195c40c858c8137 0x356003800b001a 0xf9c1f5817b011d))) (q (q (w 0x270a071c4050812 0x1024202808f080e 0x23e07183eb07ce 0x38e07e81050ba1) (w 0x3a61f585d70e11 0x352076c02f011d 0x1c2407480fd07ea 0xce047803301da)) (q (w 0x2aec0f5827508a9 0xfac20480330172 0x23e06c836907e6 0x108a06acbb715c5) (w 0x1d5438488ef09a6 0x31406a82b902c6 0x101c1f483e707ea 0x196c22e8038818b))))) (q (q (q (q (w 0x3561f98239009a 0x23e06a80c5011d 0x10440eb81e304f9 0xfd43e5851307a2) (w 0x23c20383e907ce 0x2643f040c587d6 0x356573816706aa 0x78c15c887d0d69)) (q (w 0x158c06a841103ae 0xf9c1fa83d10bf6 0x3141f9803307d2 0x144c3e54033811e) (w 0x452019c4070066 0xca047c0c90d72 0x4a019c407176e 0x31607183f30ff6))) (q (q (w 0x171a064c2cb0e1d 0x123424485c5028a 0x13942e240d58b7a 0x13a42e585b30856) (w 0x4c06a836909b6 0xcac2e340d5823a 0x35411c83690912 0xfd406285bd023a)) (q (w 0x3161f980130066 0x11fc21181330e9d 0xfd45bf82b907e6 0x16c29780330a42) (w 0xfcc009823901b2 0x1d3c210836681ab 0x35613d80d481d3 0x128a076c345027d)))) (q (q (q (w 0x113c4cb81d70342 0x3c6571874f0572 0x75c524880f0821 0x199c26d88d281e7) (w 0x9ba07ac6570cde 0x3cc15c80f501da 0x2c2c23f848509a2 0xfd413d85210a3e)) (q (w 0x16c1f980130066 0x4fa062c0d5018a 0x121420840d58692 0xea2086c1e101e7) (w 0x115455d80c1086a 0xfcc05c80e30026 0x7844ce40e3818a 0x2a1c40285bc821f))) (q (q (w 0x38c2ec863103c2 0x3141f9801307ea 0xae40328366818b 0x14bc24484910b8e) (w 0xd3c05c805b0b7a 0x2b455d80b50b92 0x8e406c83f50d5e 0xda2032c3f30026)) (q (w 0x126c00940e38172 0x4ec19c411587e6 0x4ce08a811c822f 0x16cc2e2842b0b95) (w 0x14bc27284db022a 0x45c02d83f30026 0x2eda08ac133018a 0x1e9c268836707fa))))))) (q (q (q (q (q (q (w 0xfd4078803307ea 0x19408a813387e6 0x45602d86b680cb 0x4d623f88a509a5) (w 0x31408b81330229 0xfcc009806509d2 0x4e655585c8822b 0x2b3a09dc4e91215)) (q (w 0x194439b847f0fca 0x16c01983f50276 0x4543c683650272 0xfcc00984e90b0a) (w 0x4e6062811700ca 0xd945bf826b0571 0x148209dc01309d2 0x516019813f88fe))) (q (q (w 0x1d3a0a3c4e906c9 0x51421181470776 0x1941f9801307ea 0x31409c8117022a) (w 0xa9415482d8828b 0xfd4290813b028a 0x45403283f30066 0x51609c80c5022e)) (q (w 0x136415887cf0405 0x51428a814701d2 0x1941f9801307ea 0x31409c8117022a) (w 0x4ec52d80e8828b 0x45c01981450a36 0x19408a80c50272 0x16c29783f507e6)))) (q (q (q (w 0x13a408a80d9022e 0x3141f9801300ca 0x16c012852e80cb 0x13942158638822b) (w 0x4c4138613022a 0x94032805b07e6 0x11fc4af8202822b 0x1e6c244863b09b2)) (q (w 0x194318862f022a 0x228c261411587ea 0xddc1c8863d0266 0x454514863f0aca) (w 0x2ae42da80130c56 0x31408b83f300ca 0x45606281a500cb 0x254028802f01dd))) (q (q (w 0xb409181290012 0x13543d682ad014e 0x12143bf820c805b 0xfcc00983f501ea) (w 0x1344290811500b6 0xcc03281370a3e 0x6a44d44051818a 0xfcc1fa8051083a)) (q (w 0x4dc51880a51402 0x147c26880c500ca 0x4541b440518066 0xb402886d50266) (w 0x31403281370a3e 0x1d22028c3f30066 0xcc290805108fe 0x19bc38288d880a3))))) (q (q (q (q (w 0x3b4003800b001a 0xfcc00980330906 0x29608a805b00ca 0xfa077c0f501d9) (w 0xc1c04181250122 0xbc05280ef0602 0xb4268813300a2 0xcc1fa85210a3e)) (q (w 0x19409b83f30026 0xb608a805b018a 0x5fc0b982c50885 0x17ec041808b0ac6) (w 0xaa41568301060e 0xfd428a83d101aa 0x31409b803307e6 0x131201fc065005e))) (q (q (w 0xa8414f862f10de 0x20c021830880a3 0x3b41a2804f0156 0x1d2401f88a500a2) (w 0x98c06281370066 0x142017c065005e 0x1c005800d0e0a 0xbc4688134800f)) (q (w 0x17ba017c263000e 0x31403281370066 0x136c2c3841e807f 0x11ec009852f0aca) (w 0x10f420a81a10572 0xc9c02d80590622 0x10e3a484950932 0x10c2cb826d1061)))) (q (q (q (w 0x1d241a681270e92 0x2294053813506de 0x102c3bf833d09a2 0x4cc003802f007e) (w 0x1941f9803307ea 0xb4131811500b6 0x4541b24007818a 0xfcc00980070472)) (q (w 0x5ec0be80f6805b 0x2c5c08f89831276 0x3a4078844f08fe 0xcc1f983f5005a) (w 0x1c0628065026e 0xb60c18442800f 0x19400383bd16b9 0x5d4044806e800f))) (q (q (w 0x11644bc85031576 0xc6a017cb5d07e6 0x13e41d6403f8486 0x2a542ef84408087) (w 0xfcc2668b6707a2 0x364229844c809f 0xecc02783da80a3 0xfcc003803f00b6)) (q (w 0x120c21140658086 0x19408f83a10f9e 0x13c02883b907ea 0xfc02d80430766) (w 0xd201fc3f3000e 0x3a401f403582ce 0x13c1bc84250562 0xfd401783b30086)))))) (q (q (q (q (q (w 0xfcc23f80f0805f 0xb8c2cf403f87ea 0x3f458b834903ae 0x9dc2ec80f10f96) (w 0xfd4074803f0a42 0xfe003803307e6 0x3c4021c1d7162d 0xae41f983f501d2)) (q (w 0x270a01fc03f0922 0x7840f58289081e 0xbc02680d906d2 0xda2027c03f07e6) (w 0x364003804f04ea 0xbc01f83f3009a 0x4d41508816807f 0x13f446c404f87ea))) (q (q (w 0x14602d865b0cde 0x13c1fa80f106d1 0x1c13a83f3007e 0x164c0e7839a80cb) (w 0x20ec36a40838096 0x20c03240898dba 0x22401f804f04c6 0x2245c183f3005e)) (q (w 0x13c1fa80f100b6 0x9d41f9802f007e 0x3245c14065800e 0x14ba044c05b0c8e) (w 0x129436e408b81e2 0x158c04480830116 0xfd402780f100ca 0x98c01f802f07e6)))) (q (q (q (w 0x2344003827500b6 0x59c016892a809f 0xed447c85ce805b 0xcc027813e80cb) (w 0x191406486ff0107 0xfcc1fa805b0c8e 0x74c1ab87668113 0x22e02a80670572)) (q (w 0x154c0f38111117d 0x8940ba82130ece 0x7640e981170512 0x1b74003804f07ea) (w 0x2e401c80c1005e 0x77c257409187e6 0x11414540a5800e 0x22e40f387d702f6))) (q (q (w 0xbc36e808b0122 0xe40608007009e 0x432022c3f30172 0x134429083f50cae) (w 0xcc01f804f0a3e 0x18640864045808a 0x2e42688521008a 0xcc01f804f0a3e)) (q (w 0x21f405c8064808b 0x45c02280470572 0xfd405c8039014a 0x23a022c00707e6) (w 0x14341b4404783e6 0x21c31240658dba 0xfcc01c80650d46 0x3c4044825b03ce))))) (q (q (q (q (w 0x11404183f5009e 0x1961f98007005e 0x1482043c8d30b4d 0x3c402884d101e6) (w 0xfd4019804f0a3e 0xbc01f80450106 0x1b74140403387e6 0xfcc04180f1005e)) (q (w 0x964022805b07ea 0xca045c065000e 0x1e04043408f83c6 0x39c21840878dba) (w 0x21e02d887d010e 0x21c15c81d70065 0x22c12e81e7011e 0x3c404480650312))) (q (q (w 0x11404183f5009e 0xce1f98007005e 0xf4444817b1409 0x7cc35d806b008e) (w 0x20c07880510066 0xbc01f804f008a 0xbe00383f307ea 0x8bc2e780b90ba5)) (q (w 0x6436a40338456 0xcc2d6403d8aa2 0xa8414e84788067 0xc04406403f8326) (w 0xfb459040459436 0x13e01783f8808f 0x10ca032c6e5109d 0x362035c159091e)))) (q (q (q (w 0x112c43c40838032 0x22608283d8810f 0x22e05c83f5074d 0x1d4047c1d7038d) (w 0x24605c870102d6 0x246048808b0571 0x29ca052c07509b9 0x29e0b580750f52)) (q (w 0x362055c39306e9 0xb4211404b8096 0x2a42016c2c1109a 0x16c15c802d0daa) (w 0xb6224804b0172 0x38c38c83910e35 0xe5c36a804b14e6 0x2e402d8905015a))) (q (q (w 0x5ac0e38b590396 0x31406389c8818b 0x21340538422818b 0x11240168075018a) (w 0xfd400180050122 0x29e2278878805b 0x2e402d826305b9 0x2c1c0b28a6d14e2)) (q (w 0x29cc0bd800503e6 0xc0028091005a 0x1a7442885c4818b 0x16c06c8ad50d06) (w 0x31e36a83970172 0x31c53981830189 0xae400a80a70892 0xb61fa802d014a))))))))) (q (q (q (q (q (q (q (q (w 0x5fc0bd8a950cf1 0x1d40b581c7005a 0x960128988814b 0x9424780870c71) (w 0x93435783f50c6a 0xc0028091010e 0x2b405282b9005a 0x8f40b28b0f0442)) (q (w 0x3440cc402587ee 0x11fc2388475010f 0x3640018019005a 0x29618b8bb68123) (w 0x1e92048c04b0122 0x144431a40a78006 0x31e04c87ec818b 0x3260f987fd160e))) (q (q (w 0x172a06ac0950d71 0x14ac3448691039a 0x20ac01940e38a52 0x16c26680e31012) (w 0x98c15c808b0ef2 0x25a442780ad0186 0x2e457380d50fda 0x7cc01583f50122)) (q (w 0x2400c80c90542 0x7040694009818e 0x32400485770fda 0x2606c80910032) (w 0x24438281f50d75 0x472019c0d90012 0x14a42958015039a 0x6400983f5018a)))) (q (q (q (w 0x1cc5ac408b81b2 0x2e402d80330116 0xbb42d840338012 0x26406884c4818b) (w 0x1b040628705134e 0x24402d808b08fe 0x2402580d90066 0x14c40db40098172)) (q (w 0x1cc3f8403380b6 0x22e16f84428097 0x81427480190071 0x29c2048c4e3012e) (w 0x95c297409984ee 0x31e06c80dc818b 0x2b62062c0c50d1d 0x10d42d440d18166))) (q (q (w 0x178a069c60f15ea 0x34e069827301fa 0x31c245847f0d41 0x189a063c1e50c0e) (w 0x16a42e480b901a2 0x68c30780d3018e 0x31e307809701b2 0x25c5b98a410d41)) (q (w 0x95c017868e81a7 0x1c34740c7818e 0x1472003c0c704ae 0xfd433d40d581b2) (w 0x79423f860681c7 0x25c297848b0d42 0x1c06c860f0cf6 0x39c57b85a881cf))))) (q (q (q (q (w 0x2074063863d0c1e 0x36404b80070c1e 0x31e28e860e800f 0x37204bc0970189) (w 0x16c06340c580b6 0x1c06240c7800e 0x183c5db80d281bb 0x34e19d800700b6)) (q (w 0x34c33d84910189 0x31600380d90c1e 0x1a7436182330d49 0x19ac245848f0d42) (w 0x19442e4805b0c1e 0x19ec06285a9000e 0x24355862681a7 0x16c33d80d301ba))) (q (q (w 0x194406285a90b92 0x183a062c60f000e 0x314003805b01aa 0x36406380e2800f) (w 0x1b1a003c007002a 0x1cda00ec023003a 0x1c0c984230d8a 0x189c0da812a8047)) (q (w 0x1cdc38c80c582da 0x31e003811913fa 0x71a069c4610b31 0x1c64062c7e7018a) (w 0x1c06380d30e6e 0x75c00340c784c6 0x92412880c701ab 0x3640178096818f)))) (q (q (q (w 0x64c0118718812f 0x27ec38c4023800e 0x7144ca83210842 0x18f404b80070046) (w 0x265434e4023820a 0x19ec39b848d0326 0x1c082863d0046 0x11e2011c0d5012e)) (q (w 0x18f206ec1c50642 0x3740c48193018e 0x1c64246867b01aa 0x14ac003869d0842) (w 0x1a063c023012e 0x1e0638023018a 0x1c39b8b17018d 0x36a003c0d5012e))) (q (q (w 0x34c08c402383fa 0x3160bf898a812f 0x29fa063c49706fd 0x5ec0e140d393d2) (w 0x19a206ac19302da 0x293c056800f00d2 0xec32280d51356 0x5b4363864303e2)) (q (w 0x64c06980b90326 0x1c5a06ac6790077 0x5b44f3817f0306 0x21c43940d581aa) (w 0x35438b81c30082 0x2e42fe816d0076 0xec21187d48077 0x28e42ba8a04810f)))))) (q (q (q (q (q (w 0x21c12a825911ca 0x108c375816d0c86 0x21e05c85fd0076 0x108c043887314fd) (w 0xf0405c85fd0076 0x2e401d85fd0846 0x7d44a78714810f 0x17f403a80730e02)) (q (w 0x1da06ac0870172 0x60c3a580210f06 0x8605c80d50bfa 0x8406ac1d70e2d) (w 0x5b404780b90bfa 0x352010c0b90bfa 0x1540b681c702f6 0x8605c85fd0042))) (q (q (w 0x8405c81d50bf9 0x8f446c865281bb 0x7d401582ff0c8e 0x1824038870110d2) (w 0x37438b81c70082 0x5b401d80870042 0x2e4321805b0bfa 0xee00c80068043)) (q (w 0x1572020c75b0945 0x172a038c3dd07be 0x81a043c5310a0a 0x16430d40dd8846) (w 0x92c25140e38b2a 0x9d4144818302ea 0x1702073c04f03a6 0x2e455d40e9810e)))) (q (q (q (w 0x27143dc861e81db 0x141415c86dd0d22 0x3b407380b9005e 0xe422882b881df) (w 0xa22078c0e70172 0x9d40f28b0d0306 0x16ac07885a481e7 0x19f2078c50501e6)) (q (w 0xae40788a8f0d52 0x39c05c80390a0a 0x2e401c82b90992 0x3b4073856f01ce) (w 0x16f4079858e81e3 0x3c4097806700ae 0x3b607680e70572 0x123c3a281cd0b65))) (q (q (w 0xe401782b90c46 0x141436e80ef01ce 0xa32076c0ed0172 0x186c07980b901ce) (w 0x3be05c8abb0172 0x17e40778abb13a1 0x22e2077c0e70172 0xa241128b170f0e)) (q (w 0x1b74073827503c2 0x141407680ef0172 0x21c366810e81e3 0xe5c07880b70b82) (w 0x3b405c85050072 0xa2a043c02f01de 0x39c13a824106c2 0x14140754087810e))))) (q (q (q (q (w 0xcc017868c81d7 0x69c075805a81db 0x3ac209805a81d7 0x644ba40ef805e) (w 0x16c05c8275010e 0x3442cb40f18312 0x3ac0a081430b6a 0x16c05c80f1155a)) (q (w 0x34607780ed031e 0x1a32074c0e900b5 0x78402d40338066 0x3b60e5847c81d7) (w 0x3be31a85310c7d 0x1ad2078c1cb02a1 0xdac02b801507ee 0x141410c80b9034e))) (q (q (w 0xb2202bc02f00b6 0x14c17e80030016 0x2cc0978055010a 0x16c09e84cb01d2) (w 0x48422d8183030a 0x79458686070676 0x2e4282874500ae 0xe017821900b6)) (q (w 0x2e32f85310cdd 0x14e02d8019010d 0x119a02bca750ec1 0x34417285270a46) (w 0x3b2042c0330006 0x346001806701a2 0x19c293821b0941 0xcc042847b01a2)))) (q (q (q (w 0x16a001c02f0006 0x25a042c0030666 0x16c05c874501e2 0x1e740c480850ec2) (w 0x346001802f07c6 0x16c068827509dd 0x1792068c003034e 0x202a074c5dd0a62)) (q (w 0x11fc2938525149a 0x1d143b081590006 0x16c05c802f07c6 0xe04280d1082a) (w 0xae40ed800b1375 0x15a005c05b0006 0x14c0c4800701ba 0x2c23d826b13d2))) (q (q (w 0x76c39980970066 0xc15c85270a46 0x2aa2005c02f00b6 0x158415c405387e6) (w 0x2e02d800b0006 0x3ba02bcabb0721 0x2c13a802f0dae 0xae2042c05500b6)) (q (w 0x141404280030212 0xc15c81d300b6 0x184005408580b6 0x118c1e684b280c3) (w 0x148c0f6841700c2 0x11ec01985270a4a 0x127c4fe81630ec2 0x21402d82750eb6))))))) (q (q (q (q (q (q (w 0x2c00182b901d6 0x3fc0744033805e 0x16c0058279005e 0x1c00c80391066) (w 0x141402d80b90066 0x14143a2403380b6 0xcc017805b0172 0x164029812e8067)) (q (w 0x1d6c2cb81570c62 0x3bc13580bd150e 0xcc30981d307c6 0x2e40058275010a) (w 0xe02d80030572 0xc344b0400b8a5e 0x179404a83f70d12 0x75c0e14033820e))) (q (q (w 0x3041fb868880a7 0x55413081e7042e 0x1ed403a85890066 0x14c0af862915da) (w 0x1f8c3a6855080b7 0x1841fb86dc80c3 0x1622042c05b00e6 0x1b8410786bd1302)) (q (w 0x162204ac08500b6 0x154403a816d0eea 0x2543f18061009a 0x1b52030c05b010a) (w 0x1b72042c6bd07ee 0x7241fb86d502da 0xcc042858900e6 0x1b72019c05b00c2)))) (q (q (q (w 0x16e3c7820f0032 0x18602a894f0579 0x20bc06080190d11 0x1d8c2d586290cfa) (w 0xcc02987e302e6 0x98c3c28a8c80a7 0x216329800304be 0x1b9404281d31519)) (q (w 0x14e337826100a6 0xcc018805b04e1 0x7ea018c00300a6 0x1dc088801d1356) (w 0x279c4f483c904c2 0x26540ea816302fe 0x760c980330062 0x279c00e806112a1))) (q (q (w 0xf244ca816302fe 0x7601381930062 0x9e03680690b11 0x64400781bd137d) (w 0x108c337805b0aa2 0x7c0074031803a 0x19bc02d86db0322 0x14e0018a08803f)) (q (w 0xf4344856d0889 0x6240c8800f003e 0x1a8c337805b0062 0x1f4088867d003a) (w 0x7e00e828700a6 0xc60268775041d 0x6fc018856d0151 0x1b402d803d0312))))) (q (q (q (q (w 0x9c00e86a30cfa 0xa1c297801f0b56 0x76001801d0736 0x2b406089770c51) (w 0x6fc1fb86890a2e 0x1cc03a85890066 0xc4fa401d803a 0x8fc38e401f8c92)) (q (w 0xe4c1ca86530b6e 0x1924323801f071e 0x174c2aa802f0032 0x195a00cc0190c8e) (w 0x131c511401f80ce 0xc625f8006804f 0x1a01ec4c1000d 0x1b94003405b883a))) (q (q (w 0x19e253842280c3 0x100a034c0030509 0xc1ff406d8006 0x1de266800680e7) (w 0x13d203ec4d1000d 0xc20040858006 0x2a60f98006812b 0x1a05ec4cf000d)) (q (w 0x7d400340d183ee 0x3a6253842081bb 0x1a075c00311a5 0xc48940ed919a) (w 0x3c62fd800681df 0x1a079c4f7000d 0x27e400340f592e2 0x3fe001863281ef)))) (q (q (q (w 0x1a083cae7000d 0x2c2c0034109952a 0x43e23b8006821b 0x1a088c0030d6d) (w 0x129c02641158dde 0x45e00181cc809b 0x12208ec4a70499 0xbcc00340498006)) (q (w 0x4862538550823f 0x82a091c4a70abd 0x129c1d14125894e 0x4a62768006824f) (w 0x29ba099ca53000d 0x129c5164135894e 0x4e6001824e826f 0x83a09dc7a1000d))) (q (q (w 0xc3f4413d894e 0x5064448006827f 0x1a040c0030101 0x1fc0034143901e) (w 0x5160018b8e80ff 0x1a0a3cb67000d 0xc42d414987a2 0x53600189088297)) (q (w 0x7420a8c00306b1 0xc1534157894e 0x129c06c4003894e 0x33e25380ce81b3) (w 0x1a0adc385000d 0x8d400341618fda 0x5a62538b7282cf 0x1a0a7c14f000d)))))) (q (q (q (q (q (w 0x11c00341778e8e 0x26604c8006808f 0x1a032c065000d 0x6400340c98192) (w 0x6626f800a800f 0x2a0bcc4e30015 0x122431d417d8912 0x3ac30d41818c62)) (q (w 0x62e24582b8830b 0x1ca0c2c1850c49 0x2a0c6c63513de 0xf84039418f8376) (w 0x666196806c80e7 0x23d20cdc38f00e5 0x66c30f419d8702 0x5320cdc5cf0756))) (q (q (w 0x66c0d0c13d0376 0x68e154854c8337 0x51601c81bb0289 0x6ec001419b8336) (w 0x123400540038072 0x6a6382800a834b 0x6d61028bad0071 0x26ca0dbc26307a5)) (q (w 0xc9c03641bd85a2 0x4f41d28038837f 0x3640c7861909c2 0xfdc51f86d6831f) (w 0x7062fc81450c26 0xaa430c82ad16bd 0x63c0cd81c104ee 0x120c00b81848383)))) (q (q (q (w 0xfbc13b8521033a 0x7040c7819b07ee 0x66e0ee8044830b 0xbc0d181850785) (w 0x6160c782ad0552 0x6140d083b10005 0x66c071400381b2 0x514088801707ee)) (q (w 0x6ec0c780030c26 0xc30986d70382 0x38c09e811081c7 0xe0dd80030c26) (w 0x1a2a010c3a70041 0x237408d40e38a6a 0x285c287800a8223 0x76c346868b090e))) (q (q (w 0x46e05c85050e5e 0x46c50b816313f9 0x19ca08dca1503b6 0x46c07383f701d6) (w 0x2e4282872f0d1a 0x97413184ea81cf 0x14ca075c89703ce 0x98c2298109048a)) (q (w 0x110c0b7814e8237 0xabc168800b0316 0xd8c18189b90882 0x21c08d810d01ee) (w 0x13a434680770cbe 0x43c18f861f0072 0x43606086fa81ef 0x3041bd410f8cb2))))) (q (q (q (q (w 0xfdc32c40918122 0xec32c40918122 0x5f408dc4e309d2 0x7a20a2c6550a1a) (w 0x5120c2c2950526 0x6bc03441458122 0x2654536899680d3 0x75c04b418f889e)) (q (w 0x18b204bc1450cca 0xfe401d860b0262 0x98c04881450cca 0x7a42ff4097812e) (w 0x24432a80970263 0x43a048c2950526 0x24608d809107e6 0xa5c14c80d90f55))) (q (q (w 0xa5c14a8088812f 0xa5c14980aa8113 0x22628880888157 0x24433084e70219) (w 0x25a086c03b0cb2 0x204320410f89ce 0x61c06384a303b6 0x20607482910326)) (q (w 0x139c04080970c59 0x20608680910cc2 0x18b44fd831701ad 0x4340748661021e) (w 0x17fa040c0810122 0xa64149808100d6 0x206048866109ce 0x139c14c829300d5)))) (q (q (q (w 0x128a035c0910cc2 0x64c3d1837f063a 0x2c141488882812f 0x2f4280410f8326) (w 0x115c0c382af01d2 0x259c0878193018e 0x8a4113866d0b72 0x2c1404b81db0c82)) (q (w 0xa4403585ff0326 0x1ae04082250122 0x89c33688830b71 0x76c24086410452) (w 0x89414884a3093a 0xa4c42140818102 0x198424684e70532 0xc3c04040978122))) (q (q (w 0x123414a8293012e 0x17fa040c0910cc2 0x195424680810d5a 0x139c14c829300d6) (w 0x1962035c0910cc2 0x18b432a83f70da2 0x142c086408180d6 0x19842738081034a)) (q (w 0x1ae035862d0122 0x1ae03581450cc9 0x13a040c05b1075 0x1752027c03b0616) (w 0xb40b3882b04ee 0x1ac30b865507ee 0x185c0b0804f015a 0x224316404f80d6)))))))) (q (q (q (q (q (q (w 0xa64259404f809e 0x13a044c04f052e 0x8fc5aa409181b2 0xe3c1ca866d0b72) (w 0xa4c32c83750156 0x14b40358617052e 0xe3c455866c812f 0xfdc32c81270156)) (q (w 0x195402784df0cba 0x1ac30b8661091a 0x24400c804e8157 0x16e2048c0ab0cc2) (w 0x1974149801510ce 0x2ae02784e1034e 0x196205ec95b0e19 0x61432a83f70156))) (q (q (w 0x135c4e3866c8157 0x13c22f806702da 0x2ac2ff806b0c2e 0x62406940c78122) (w 0x31c044846903ce 0x1ac30b8299052a 0x22605585ff0122 0x122432a82bf012d)) (q (w 0x13c22f80670112 0x2ac2ff816d0cba 0x22603586170122 0x13c14b82990925) (w 0x65429c40c78a5a 0x25c4f980cd0af2 0x19740638715015a 0x2ac2ff806b0c2e)))) (q (q (q (w 0x22604486650122 0x16402a87bd0b35 0xfdc32a8059862a 0xa4c00584e10cb2) (w 0x185c0b6804f052a 0x24405585ff00d6 0xa4c02c404f8112 0x1954295816d052a)) (q (w 0x185c02780910012 0x2432a813100d6 0x185c14a8293009e 0x42a027c02f00d6) (w 0x40c09640598276 0x2bc4cd406b80be 0x58c0474089809e 0x24601d83f8811f))) (q (q (w 0x25e0cb8165001d 0x4241db844101e1 0x91401d817700ee 0x91451981088157) (w 0x1b5c0c640c7802a 0x51c236851b127e 0xefc0a481c30e4a 0x1dc099838f076e)) (q (w 0x914063805502ee 0x1fc00a80ab0076 0x88455d407f805e 0x110408440ab815a) (w 0x1b407b40c78252 0xc643f5800503f2 0xd7408a8603064e 0x81c22181bd0786))))) (q (q (q (q (w 0x8f403b8177071e 0xbc06381750306 0x51a063c03b00fe 0x158a066c03b01e6) (w 0x257c0bb80cd018e 0x5dc03b8a450292 0x1de017807f0076 0x30419a8069025d)) (q (w 0x1fe3a7800a80d3 0x3a418583670e9d 0x60278000818f 0x14da066c04f0545) (w 0x13c02e40d3809e 0x36e02780da80bb 0x8a038c04f00e1 0x5740094023809e))) (q (q (w 0x3c605c83a6809f 0x2a010c0b90041 0x47400540f389b6 0x6606c801881ef) (w 0x40c1ef84ab07a9 0x34c06684a903de 0x150c2a285470ab6 0x44046835b0146)) (q (w 0x80407080df059a 0x1ec420c8085042a 0x16f2008c39f0166 0xae2042c67d0456) (w 0x26c40cf408d891e 0x7e00f81b88147 0x336007857705d1 0x137c15c848f0299)))) (q (q (q (w 0x7a06cc0cd0b02 0xae43888159091e 0x28c0ad81890616 0x3642bb800f053a) (w 0x1f7200fc0cd0b02 0xec11886f9022e 0x7c32b83f50e06 0x28c0ad871109ce)) (q (w 0x15dc15c848f01b2 0x3342c0800f053a 0x1dc0438050803f 0x13940d4803b007e) (w 0x3342c0803b0df2 0x33411b801f001e 0x33411b401f801e 0x6400f403b801e))) (q (q (w 0x7e01d80cd0b02 0xee0c780e901ad 0xfe03389970e9d 0xfdc048845913e2) (w 0x11420640a387e6 0x12445718b3f0cae 0x11405182b8808b 0x5fc050404587ee)) (q (w 0xe0422140a182f6 0x5cc0bf875f16aa 0x11602283f702f6 0x124415c818f0e3d) (w 0xfcc1fb867311d6 0x19cc24882b903ae 0x6ca051c3f307ee 0x4b42ec887d036e)))))) (q (q (q (q (w 0x195c59f85cd16fe 0x33612484910356 0x186c06bc1ed0f65 0x106c33e80cd0042) (w 0x542488b3f0b7a 0x2440e581d70572 0x11429683f307ee 0x2ee406640d98146)) (q (w 0x6ac06b861b0092 0x12442de841b0cfa 0x14b404882b9002a 0x15459440cd8492) (w 0x28c06c80cd025a 0x4141fb83f3008a 0x178443185c680ab 0x94a06fc18f10d2))) (q (q (w 0x37c070c59d154a 0x122429681ed01ae 0x41415583e1018e 0x11406c8083019a) (w 0x28c1fb83f30122 0x37e0c7862481af 0x37c06b818f050d 0x33402a8489018e)) (q (w 0x24402280a301b2 0x1912063c3f707e6 0x186c0f6867d01c2 0x8940aa821081af) (w 0x98c0c482890386 0x35c0f68a9d04a6 0x15408280c70c36 0xfdc04880d9019a)))) (q (q (q (w 0x114296808307e6 0x113c01f40558146 0x1d3a01fc9950326 0x24401dc03f0076) (w 0x15407283f307ee 0x2c5c59f403f86e2 0xfdc01f82b915c6 0x124401d82b8807f)) (q (w 0xfdc1f98091007e 0x1e6c0c781808077 0xfc24882b90076 0x6c201dc05507ee) (w 0xea01fc03b0922 0x98c013403b83ae 0x106c450822f09e6 0xae400a8ae30b7a))) (q (q (w 0x28c29683f30076 0x2e432280450cfa 0x42013c3f7007e 0x16f404280b31056) (w 0x9c30d803b002a 0xfc33a85ed0cfa 0x11429683f307ee 0x2a013c0550146)) (w 0x28438b403b8106 0x138c092861b047a 0xfdc1f980910246 0xfe01380830016)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(1,119309226369078),(3,105563586183232),(4,13893034107),(5,8188248174),(8,20106967008197409923056361667995861017),(9,14362820694),(10,15033811097),(11,126456051982451),(12,7718420583),(13,1053967119858139311),(14,1116995523670302840),(15,94018043199622),(16,127008626892864),(17,2028481147634191950828891317288966),(18,136903090692231),(19,1761391),(21,15704932475),(22,963884132261617799),(23,225),(24,134155586650226),(25,9150517408498885935224),(26,1121523313359126711),(28,14362787926),(29,14429372526),(30,134154512908402),(31,14429839438),(32,1053956674497675439),(33,15772475567),(35,117110606110834),(36,100611824025647),(37,113812004266123),(38,136353804116083),(39,963856642323038294),(40,9150639020533574271086),(41,1117021358502363246),(43,7896026202250471473239),(44,1017899288095703154),(45,129208120270962),(46,1823983689890152463),(48,7158178972145177116786),(50,581890458266250536891381235826),(51,15705333875),(52,36876591321696490750402607),(53,647179),(54,6510280784),(55,16711876686),(56,1747451637511462984),(57,6510280733),(59,2039922),(60,1116994974384062489),(61,117659959230615),(62,16443416690),(63,1053968770467315830),(64,129208119910514),(65,1761403),(67,14362878139),(68,1841990940970115082),(69,1040442028130091145),(70,11677851751),(71,15503581326),(72,15034073202),(73,1035927976699158551),(74,6510313552),(75,71031550081333810429223058),(76,842273747042017394),(77,846779545692635279),(79,116010826260627),(82,15772278987),(83,8634008573885799587975),(84,102816619585650),(85,963871486468358167),(92,1581239),(94,581890458303198084178522620038),(98,15503769777),(100,1017931176080760946),(103,1121512318041210995),(104,102816350888050),(105,1751918947952836614),(106,127005942538415),(109,15052993577442018426905),(110,100617327632498),(113,1053968771675185248),(115,1053965471060451424),(116,15436898419),(117,56522964209142004489584695),(118,124259109585010),(119,8121114734),(120,123157583757359),(121,67078330368087),(122,846779544618819698),(123,1035945570227609710),(125,4501550550019692224577),(127,544999332425170969),(131,1098993770350174322),(136,15772434637),(139,531485235679518745),(140,15772287152),(142,126458199466099),(143,1099002566376079474),(144,136354877857907),(146,1117005965272440910),(154,1022419382344015987),(155,837770698043023475),(156,55313890820066290302410778),(158,136351656632435),(159,1116992773347090480),(160,58639839069354975934070898),(161,107214867447922),(165,53332153073689),(166,7919788142),(167,7158178969947428929650),(168,8670843515787280916536),(169,1819509228529090594),(171,124807590412403),(176,102816619348082),(180,15704481907),(188,67077927714871),(190,67078129016911),(197,11677851755),(204,53332220174353),(213,113262180548635),(218,963872585308127287),(223,14026547288),(255,128653062004760),(308,14429905049),(347,12027736550504451858438),(348,1425454),(350,12282372246),(361,1049465170840576134),(363,1116998272919207993),(416,113811266068615),(456,63227824889878),(459,1117015867252736089),(484,129205167054990),(489,4362567728),(518,136904969912514),(533,136904701329591),(589,5838954521),(598,16711999704),(609,549505682912428097),(631,129207784390830),(633,4464643554371925901368),(671,1747451634491162658),(689,15705358563),(691,3187015),(692,1116971880411979792),(693,842274297670353043),(702,1058459725509836934),(708,1116972981198831736),(713,128655075270710),(770,1058470171138973835),(776,1116992773347090489),(845,1058472369826644083),(855,483350),(856,136351925075990),(866,127008761307311),(869,828762948495417479),(872,5838954551),(875,483342),(876,127005942538390),(877,136351656632407),(881,129207784399023),(886,1121523864993988761),(888,15772434634),(891,102816283861146),(892,963850593868234838),(906,1040432131183337622),(909,1053968771004096598),(913,1053968769125048378),(916,1062978718233223343),(929,15503769775),(953,1053965469784858720),(957,1053968769527701568),(958,8634112134683976319087),(961,12282355851),(963,806209208243904534),(967,12282355882),(969,116562259992770),(970,1022419930287661190),(997,1933520),(1006,684627416971264024),(1020,1269782),(1021,5838684185),(1030,136904701509808),(1045,237590),(1049,5838921754),(1053,15503999159),(1064,63227824889881),(1066,12282175623),(1104,544988885588344857),(1127,117269494144196338226946082),(1159,66526292623385),(1167,136904701575321),(1171,10402586679),(1224,102266795638806),(1230,15503851696),(1252,100617059246230),(1272,15772483760),(1290,128655344214191),(1305,15637799054),(1315,1062963869389430840),(1317,96768768458791),(1349,136904701567127),(1373,117659959230487),(1419,15772475568),(1447,16711811217),(1454,16711876761),(1455,954873085185982621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x19d4133826502a5 0x138c30d80490bda 0x20c01386310016 0x19cc01f82b90122) (w 0x17409c83f307ee 0x1242f680ad015e 0x6ac00584e30c36 0x9c00a85bd0c62)) (q (w 0xfdc33980910106 0x4ac01f82b907e6 0x18c436b83f70356 0x8f401a404587ee) (w 0x19da022c045006b 0x9c04880450032 0x19f2022c3f307ee 0x12402281250986))) (q (q (w 0x19cc01380830122 0xfdc1f9803f0572 0xfc0bc861a807f 0x20c1f983f70122) (w 0x404069403f804e 0xee013803a808b 0x2d3c09081e31339 0x1261f983f70122)) (q (w 0x169401ac0350855 0xec26f80490ad2 0x1261f983f70122 0x1564068a8b0579) (w 0x66403683270091 0x8c0954049807e 0x8e18983df00be 0xadc01181030089)))) (q (q (q (w 0x8e1ce80710ace 0x8c03180b1025d 0x9c01f803b09be 0xdc41f983f70122) (w 0xd42fb40238092 0x135c26f80230be2 0xfcc1fb80910076 0x2240954023812a)) (q (w 0x8c19480db00d6 0x4ba022c03f0092 0x404044800100c6 0xca406d80450206) (w 0x6024803f0046 0x42f880550bed 0x135c26f8023064e 0xfcc1fb80910076))) (q (q (w 0x4f400184ac8003 0xec2718001002e 0x61f983f70122 0x1a4c26b80350d31) (w 0xec271862109be 0xfcc1fb80910002 0x6600c85c48003 0xb4c1c6809f019d)) (q (w 0x8fc36586ed0762 0xd400c80150196 0x9c1f983f70122 0x41431540198002) (w 0x9a407785ca8047 0xfcc1fb80910032 0x16ca00cc001004e 0x247c00b403f82f2))))) (q (q (q (q (w 0x24409e84e30006 0xfc01d83f307ee 0x20c01380010032 0x61f983f70122) (w 0x137c34880350d15 0xfdc048800b01de 0x41f980270106 0xc0bc861e8007)) (q (w 0x20c1f983f70122 0x29a000c001004e 0x40434003805a 0xfe4185806e802f) (w 0x660008397071e 0x19fa013c0870c91 0xee31a80010936 0xfe000804d0299))) (q (q (w 0x1c6a00cc02f0031 0x9dc0ab80bd1076 0x4009804f0cb6 0x11403985da808b) (w 0x19fc00983f9005a 0xc9c52340458002 0xe42024c14b08fe 0xfc02280b50032)) (q (w 0xc64062403f8032 0x11658b847f148e 0x291c07483170de1 0xe2022c47f008a) (w 0x2aec00c80010722 0x8e01187fa809b 0xfe000803f0099 0x582026c2770281)))) (q (q (q (w 0x1342ed882b015a 0x4c32d8091005a 0x1ac2027c03f0002 0x2c02780b509b6) (w 0x15601f80910012 0x136c415804d0bc9 0xb400580c90542 0x24400480b500aa)) (q (w 0x13e027803f0002 0x15623f81bf148d 0x13202ec0b50d61 0x179402e804d805a) (w 0x1a2404880b51056 0x8a02ec66f0002 0x8e00080130172 0x18ea02fca1501a9))) (q (q (w 0x4c02f818b0936 0x122031c0810002 0x126c3914049845e 0x18c00080130092) (w 0xfc027805d0046 0x131c1a681068047 0x3f427983d500c7 0x98c450406b87c2)) (q (w 0x8bc03585db0282 0x32415080b90c8e 0x243c03180fe80d7 0xb40358063845e) (w 0x4295852d0122 0x2640c9877a80d7 0x3c400380210572 0x17405c802300d6)))))) (q (q (q (q (q (w 0x8600c803f009e 0xea011c0a900bd 0x19fc01f80630042 0x8432486910002) (w 0x1b6c08b40218172 0xee01080010072 0x6d4008c1130021 0x13e30985e90c6e)) (q (w 0x28ca02ec22b1321 0x18e08c89f1063a 0x2aec02e86af009d 0xe436d80790002) (w 0xae2027c0010042 0x4fc0a88215035a 0x176308866f0c52 0x17400080490071))) (q (q (w 0x401c86db1576 0xee01d8021009e 0x14a024c6e30571 0x2dc3c340538db6) (w 0x14c07985930056 0x184400080390db6 0x292a015c03b0042 0x7409f82150396)) (q (w 0x1b6c31486a30316 0x455d86110072 0xa40458b5e803b 0x11c03a816f0582) (w 0x188c014c277029e 0x20ac243818b0b9e 0xfc04886190c4a 0xac000807b1576)))) (q (q (q (w 0x11e010804f0076 0x7402387f901d5 0x13c00080391576 0xac01d80210c22) (w 0xae0438652803b 0xaa01dc0870c29 0x8401d402b8002 0xee00e804f0002)) (q (w 0x17ac3258011000d 0x412480870456 0x1b6c01f802b0076 0x13c00080210072) (w 0xf3c4194007803a 0x18d2008c0b706ee 0xe430f80b70d5e 0x1a4024401d8002))) (q (q (w 0xae000803900b6 0x1a2c24781510571 0x9c30f865f0056 0x401c86db0016) (w 0x192449380ea804f 0x74013877301ce 0x187c11580110016 0xfc00c80070d22)) (q (w 0x401080390db6 0xe442df4007805e 0x4600380190002 0x4ac07c87870ded) (w 0x16d402685b305ae 0x136c2dd80110d5e 0x16b400085bf0b96 0x13ba008c0071056))))) (q (q (q (q (w 0x1a6a00ec135026e 0x7c436c857d012e 0x2ac10f801d005a 0x1c05685bb044a) (w 0x172c02280011576 0xae200ec0070b6e 0x99c1e9815f119e 0x16d42d785c30a7e)) (q (w 0x2342e240218152 0xdc3ee817102d6 0x374005802101a6 0x89411680ab043e) (w 0x2b42e584db0b5e 0x16fc05f80bb1576 0x7402a8001000e 0x1c2db85cb0032))) (q (q (w 0x440008abb0012 0x1c00085c107f2 0x41fc4009805e 0x16cc36885be8023) (w 0x2404385b50172 0x5f2004c0070002 0x42df85cb09b6 0x1c00481690b8e)) (q (w 0x62c36285c4803b 0x742de80fb090e 0x42df802f0b82 0x19c2db85c70b96) (w 0x76003800902d2 0x136c24481ff0015 0x171c00085bf0b96 0x130a010c0070012)))) (q (q (q (w 0x42df85cb09b6 0x1c00481ff0b6e 0x4026805e804f 0xae00480070b76) (w 0x1ec35780290b69 0x16ec41585ad0056 0x842de801d0002 0x9c24385c50316)) (q (w 0x8600380090b8e 0x2b455d80230e29 0x121c0c585c50042 0x242e38001004e) (w 0x16d2004c01d000e 0x455d80870d5e 0x1e00380090172 0xe408e8009806a))) (q (q (w 0x760a6800109c2 0x1da010c00700ee 0x64000801310a2 0x15ac37c4013800e) (w 0x123c15c81930c0a 0x438d823d0d06 0x1c00c8851004a 0x24074800107f2)) (q (w 0x2601780130042 0x6400088510071 0x2600380770012 0x15a009c00101ed) (w 0x16fc0038019006a 0x103200cc0090002 0x7424385c70222 0x171407485bb000e))))))) (q (q (q (q (w 0x1c03b80090032 0x2603386c4800f 0x2400380430029 0x260088007002a) (w 0x3a400880a50de1 0x8ec09b40118012 0x47403f4019800e 0x440b48012803b)) (q (w 0x6400a40138012 0x400e4019800e 0x1c6c005401d82d2 0x64401940218002) (w 0xe3c1c98b5d0b12 0xe4400389c90186 0x8400189c9015a 0x408e8169003a))) (q (q (w 0x2a001c007002a 0x47400c800301c6 0x440b480010012 0x2e0eb80408007) (w 0x6634f84870d45 0x24c06084870c49 0xe4c5ae8018803b 0x440718007071e)) (q (w 0xc01c80090026 0x4c00e83910002 0x400480030072 0x7a001c02f0022) (w 0x21543c1878f0186 0x1c00a80071392 0x23c19187428013 0x1e4a008c007002a)))) (q (q (q (w 0x6c005811f00fa 0xc0a181d700c6 0xc0488007002a 0x4404840098012) (w 0x145401e400b8006 0x1940308729013a 0x1d4190809b001e 0xa842b181930792)) (q (w 0x3a008c04b0006 0x6000877d00a2 0xc43c985150f95 0x3406880f501da) (w 0x12c0eb83410002 0x4402c80030dc6 0x5400180910096 0x1dc0058009000e))) (q (q (w 0x1e54032400f8006 0xa842b183c900ea 0x40eb83408023 0x12c00886e300ee) (w 0x24005800f0122 0x600380150006 0x4002800d029d 0x54004800f0006)) (w 0xbc0048017000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h31 h45 h79 h84 h95 h109 h119 h120 h123 h125 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1297 18),(R (R (R Z2459 u16 16) u47 47) u176 176),Z4021⟩,⟨Z400,(R (R (R Z1629 u16 16) u31 31) u160 160),(R u120 Z2782 120),Z4116⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u111 Z2201 111),Z3820,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),(R (R Z2538 u81 81) u114 114),Z4042⟩,⟨Z455,(R u98 (R u65 Z1695 65) 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4159⟩,⟨Z719,(R u111 Z1999 111),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z719⟩,⟨(R u18 Z1077 18),Z2247,Z3907,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1437 84),(R Z2643 u119 119),Z4065⟩,⟨(R u15 Z531 15),Z1791,(R (R Z2961 u123 123) u125 125),(R u15 Z531 15)⟩,⟨Z822,(R u120 Z2053 120),Z3328,Z822⟩,⟨(R Z1176 u95 95),Z2270,Z3931,(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1499 u95 95) u125 125),Z2716,Z4091⟩,⟨(R (R Z590 u16 16) u140 140),Z1850,(R u63 Z3030 63),(R (R Z590 u16 16) u140 140)⟩,⟨(R u84 Z949 84),(R u98 Z2151 98),Z3602,(R u84 Z949 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u45 Z2333 45),Z3956,(R u120 (R u84 Z1226 84) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1344,(R u111 Z2465 111),Z4026⟩,⟨Z404,(R (R Z1654 u95 95) u128 128),(R u63 Z2820 63),Z4122⟩,⟨Z652,Z1955,(R u63 (R u45 Z3136 45) 63),Z652⟩,⟨Z1023,(R u111 Z2209 111),Z3854,Z1023⟩⟩,⟨⟨Z139,Z1401,(R u34 (R u18 Z2560 18) 34),Z4048⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1735 98),Z2919,(R (R Z509 u66 66) u90 90)⟩,⟨Z723,Z2013,(R u63 Z3237 63),Z723⟩,⟨Z1132,Z2254,Z3915,Z1132⟩⟩,⟨⟨(R u65 Z239 65),Z1447,(R (R Z2670 u20 20) u56 56),Z4070⟩,⟨Z547,Z1796,(R Z2990 u62 62),Z547⟩,⟨(R Z827 u79 79),(R u120 Z2057 120),Z3488,(R Z827 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u45 Z2284 45),Z3937,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1503,(R Z2726 u181 181),Z4097⟩,⟨Z600,Z1881,(R u63 Z3037 63),Z600⟩,⟨(R u84 Z953 84),(R u98 Z2160 98),Z3637,(R u84 Z953 84)⟩,⟨Z1236,(R u126 Z2369 126),Z3985,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1363 u31 31) u155 155),Z2476,Z4032⟩,⟨(R u65 Z437 65),Z1659,(R u63 Z2826 63),Z4139⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1982 u47 47) u167 167),(R u63 (R u45 Z3140 45) 63),(R (R Z670 u79 79) u109 109)⟩,⟨Z1063,Z2228,Z3896,Z1063⟩⟩,⟨⟨(R u84 Z186 84),(R Z1418 u20 20),(R Z2616 u179 179),Z4053⟩,⟨(R u15 Z517 15),Z1746,(R Z2935 u185 185),(R u15 Z517 15)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u120 Z2040 120),(R u63 Z3270 63),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1145,Z2259,Z3922,Z1145⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1471 u31 31) u157 157),Z2681,Z4076⟩,⟨(R Z559 u79 79),(R u98 Z1827 98),(R u126 Z2997 126),(R Z559 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,Z3495,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u45 Z2296 45),Z3945,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z336,(R Z1525 u62 62),(R (R Z2747 u119 119) u125 125),Z4103⟩,⟨Z614,(R Z1904 u109 109),(R Z3093 u188 188),Z614⟩,⟨Z963,Z2170,Z3726,Z963⟩,⟨Z1273,(R Z2377 u109 109),Z4005,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1370,Z2511,Z4037⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),(R u120 Z2901 120),Z4149⟩,⟨Z710,(R u111 Z1989 111),(R u126 Z3223 126),Z710⟩,⟨(R (R Z1070 u81 81) u86 86),Z2236,Z3903,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z206 1),Z1427,Z2630,Z4059⟩,⟨(R u15 Z524 15),Z1778,Z2948,(R u15 Z524 15)⟩,⟨Z817,(R u120 Z2045 120),Z3318,Z817⟩,⟨(R (R Z1155 u31 31) u151 151),Z2266,Z3926,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u15 Z309 15),Z1490,(R u120 (R u84 Z2691 84) 120),Z4081⟩,⟨(R Z564 u79 79),(R u98 Z1837 98),(R u63 Z3023 63),(R Z564 u79 79)⟩,⟨Z935,(R u34 Z2128 34),Z3547,Z935⟩,⟨Z1216,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3949,Z1216⟩⟩,⟨⟨(R Z350 u79 79),(R u126 Z1542 126),(R (R Z2752 u119 119) u125 125),Z4109⟩,⟨Z618,(R u98 Z1936 98),Z3113,Z618⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2195 u47 47) u171 171),Z3767,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4017,(R (R Z1282 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),(R (R (R Z2460 u16 16) u47 47) u176 176),Z4022⟩,⟨Z401,(R (R (R Z1630 u16 16) u31 31) u160 160),(R u126 Z2787 126),Z4118⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u111 Z2203 111),Z3823,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z4044⟩,⟨(R Z484 u2 2),(R u34 (R Z1729 u2 2) 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4160⟩,⟨Z720,(R u111 Z2002 111),(R u63 Z3232 63),Z720⟩,⟨(R u18 Z1081 18),Z2250,Z3909,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1438 84),(R (R Z2645 u119 119) u123 123),Z4066⟩,⟨Z541,Z1792,(R Z2963 u125 125),Z541⟩,⟨Z823,(R u120 Z2054 120),Z3412,Z823⟩,⟨(R (R Z1177 u95 95) u119 119),Z2271,Z3932,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z318 15),Z1500,(R Z2721 u181 181),Z4092⟩,⟨Z595,Z1852,(R u63 Z3031 63),Z595⟩,⟨(R u84 Z950 84),(R u98 Z2154 98),Z3613,(R u84 Z950 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2342,Z3958,(R u120 (R u84 Z1227 84) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1350,(R u111 Z2466 111),Z4028⟩,⟨Z405,(R (R Z1655 u95 95) u128 128),(R u63 Z2821 63),Z4135⟩,⟨(R (R Z666 u79 79) u109 109),Z1958,(R u63 Z3137 63),(R (R Z666 u79 79) u109 109)⟩,⟨Z1025,(R u111 Z2214 111),Z3866,Z1025⟩⟩,⟨⟨Z172,Z1404,(R u34 (R u18 Z2561 18) 34),Z4050⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1736 98),Z2922,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z2016,(R u63 Z3238 63),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1135,Z2255,Z3916,Z1135⟩⟩,⟨⟨Z275,Z1464,(R u120 Z2678 120),Z4071⟩,⟨Z548,(R u34 Z1801 34),(R Z2991 u62 62),Z548⟩,⟨(R Z828 u79 79),Z2059,Z3489,(R Z828 u79 79)⟩,⟨Z1182,(R u45 Z2286 45),Z3938,Z1182⟩⟩,⟨⟨Z330,Z1508,Z2732,Z4098⟩,⟨Z610,Z1888,Z3071,Z610⟩,⟨Z960,(R u98 Z2161 98),Z3639,Z960⟩,⟨Z1247,(R u126 Z2371 126),Z3987,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1364 u31 31) u155 155),(R Z2487 u128 128),Z4034⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1663 1) 34),(R Z2829 u56 56),Z4141⟩,⟨Z671,(R (R Z1983 u47 47) u167 167),(R u126 Z3220 126),Z671⟩,⟨Z1064,Z2229,Z3900,Z1064⟩⟩,⟨⟨(R u84 Z187 84),(R Z1420 u20 20),(R Z2620 u179 179),Z4054⟩,⟨(R u15 Z518 15),Z1763,(R Z2938 u185 185),(R u15 Z518 15)⟩,⟨Z814,Z2041,(R u63 Z3271 63),Z814⟩,⟨(R (R Z1151 u31 31) u151 151),Z2261,Z3923,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1473 u31 31) u157 157),(R u84 Z2682 84),Z4077⟩,⟨(R Z560 u79 79),(R u98 Z1828 98),(R u126 Z3003 126),(R Z560 u79 79)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2106,Z3496,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1213 84),(R (R (R u45 Z2297 45) u47 47) u173 173),Z3946,(R u84 Z1213 84)⟩⟩,⟨⟨Z342,Z1529,(R (R Z2748 u119 119) u125 125),Z4105⟩,⟨Z615,(R u34 Z1910 34),(R Z3094 u188 188),Z615⟩,⟨(R u84 (R u82 Z997 82) 84),Z2180,Z3729,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1274,(R u127 (R u111 Z2414 111) 127),Z4007,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1381,Z2512,Z4038⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1689 65) 98),(R u120 Z2904 120),Z4153⟩,⟨Z713,Z1991,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z713⟩,⟨(R (R Z1072 u81 81) u86 86),Z2240,Z3904,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1428 84),Z2636,Z4060⟩,⟨(R u15 Z525 15),Z1780,Z2958,(R u15 Z525 15)⟩,⟨Z819,(R u120 Z2047 120),Z3324,Z819⟩,⟨Z1156,Z2267,Z3927,Z1156⟩⟩,⟨⟨Z310,(R (R Z1495 u95 95) u125 125),(R u120 (R u84 Z2692 84) 120),Z4082⟩,⟨Z565,(R u98 Z1839 98),(R u63 Z3024 63),Z565⟩,⟨(R Z940 u20 20),(R u34 Z2137 34),Z3553,(R Z940 u20 20)⟩,⟨(R u120 Z1217 120),Z2329,Z3950,(R u120 Z1217 120)⟩⟩,⟨⟨(R Z351 u79 79),(R (R Z1547 u86 86) u90 90),Z2753,Z4111⟩,⟨(R u15 Z621 15),(R u98 Z1937 98),Z3117,(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2196 u47 47) u171 171),Z3793,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2435,Z4018,(R (R Z1285 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R u111 Z2462 111),Z4023⟩,⟨Z402,(R (R (R Z1631 u16 16) u31 31) u160 160),(R u126 (R u120 Z2793 120) 126),Z4119⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1949 98),(R Z3123 u128 128),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2205,Z3843,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),Z1394,(R u34 (R u18 Z2551 18) 34),Z4045⟩,⟨Z486,(R u98 Z1730 98),(R (R u120 Z2911 120) u128 128),Z4165⟩,⟨Z721,(R Z2007 u119 119),(R u63 Z3233 63),Z721⟩,⟨(R u18 Z1094 18),Z2252,Z3912,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1440 84),(R (R Z2646 u119 119) u123 123),Z4067⟩,⟨Z542,Z1794,(R (R Z2964 u123 123) u125 125),Z542⟩,⟨(R Z825 u79 79),Z2055,Z3417,(R Z825 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2275,Z3934,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z319,Z1501,(R Z2722 u181 181),Z4093⟩,⟨Z596,(R u45 Z1866 45),(R u63 Z3035 63),Z596⟩,⟨(R u84 Z951 84),(R u98 Z2157 98),Z3632,(R u84 Z951 84)⟩,⟨(R u120 Z1228 120),Z2344,Z3959,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1356,(R u111 Z2468 111),Z4029⟩,⟨(R u1 Z414 1),(R (R Z1656 u95 95) u128 128),(R u63 Z2823 63),Z4136⟩,⟨(R (R Z667 u79 79) u109 109),Z1961,(R u63 (R u45 Z3138 45) 63),(R (R Z667 u79 79) u109 109)⟩,⟨Z1037,(R Z2220 u123 123),Z3868,Z1037⟩⟩,⟨⟨(R u84 Z175 84),Z1407,Z2594,Z4051⟩,⟨Z512,(R u98 Z1739 98),(R Z2933 u185 185),Z512⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z2020,(R u63 Z3241 63),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1136,Z2257,Z3918,Z1136⟩⟩,⟨⟨Z282,(R (R Z1469 u31 31) u157 157),(R u120 Z2679 120),Z4073⟩,⟨Z554,(R u34 Z1815 34),(R u126 Z2992 126),Z554⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3491,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1184,(R u45 Z2294 45),Z3943,Z1184⟩⟩,⟨⟨Z332,Z1512,Z2733,Z4099⟩,⟨Z612,Z1894,Z3081,Z612⟩,⟨Z961,(R u98 Z2163 98),Z3641,Z961⟩,⟨Z1248,(R u126 Z2374 126),Z3993,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1366 u31 31) u155 155),Z2488,Z4035⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),(R u120 Z2897 120),Z4143⟩,⟨Z701,(R (R Z1984 u47 47) u167 167),(R u126 Z3221 126),Z701⟩,⟨Z1065,Z2230,Z3901,Z1065⟩⟩,⟨⟨(R Z189 u66 66),(R u84 Z1425 84),Z2623,Z4056⟩,⟨(R u15 Z519 15),Z1769,Z2946,(R u15 Z519 15)⟩,⟨Z815,(R u120 Z2043 120),(R u63 Z3274 63),Z815⟩,⟨(R (R Z1153 u31 31) u151 151),Z2262,Z3924,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z300,Z1478,(R u84 Z2683 84),Z4079⟩,⟨(R Z561 u79 79),(R u98 Z1829 98),(R (R Z3015 u90 90) u114 114),(R Z561 u79 79)⟩,⟨Z917,(R Z2112 u109 109),Z3498,Z917⟩,⟨(R u84 Z1214 84),(R (R (R u45 Z2299 45) u47 47) u173 173),Z3947,(R u84 Z1214 84)⟩⟩,⟨⟨Z345,(R u126 Z1530 126),(R (R Z2750 u119 119) u125 125),Z4106⟩,⟨Z616,(R u34 Z1911 34),(R Z3096 u188 188),Z616⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2191 u47 47) u171 171),Z3756,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1277,(R u127 (R u111 Z2416 111) 127),Z4011,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),Z2525,Z4039⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1692 65) 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4155⟩,⟨Z716,(R u111 Z1993 111),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z716⟩,⟨(R (R Z1074 u81 81) u86 86),Z2241,Z3905,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z227 65),(R u84 Z1429 84),(R (R Z2641 u119 119) u123 123),Z4062⟩,⟨(R u15 Z529 15),Z1781,(R (R Z2959 u123 123) u125 125),(R u15 Z529 15)⟩,⟨Z820,(R u120 Z2051 120),Z3325,Z820⟩,⟨Z1158,Z2268,Z3928,Z1158⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1496 u95 95) u125 125),(R u84 Z2693 84),Z4085⟩,⟨Z575,(R u98 Z1840 98),(R u63 Z3025 63),Z575⟩,⟨(R Z941 u20 20),(R u98 Z2145 98),Z3559,(R Z941 u20 20)⟩,⟨(R u120 Z1218 120),(R u45 Z2330 45),Z3952,(R u120 Z1218 120)⟩⟩,⟨⟨Z353,Z1606,(R (R Z2779 u56 56) u62 62),Z4112⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u111 Z2197 111),Z3794,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2456 u47 47) u176 176),Z4019,(R (R Z1286 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1343,(R u111 Z2463 111),Z4025⟩,⟨Z403,Z1649,(R u63 Z2817 63),Z4121⟩,⟨Z650,(R u98 Z1950 98),(R u63 Z3135 63),Z650⟩,⟨(R u84 Z1021 84),(R u111 Z2207 111),Z3848,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1400,(R u34 (R u18 Z2557 18) 34),Z4047⟩,⟨Z498,(R u98 Z1732 98),Z2912,Z498⟩,⟨Z722,Z2011,(R u63 Z3234 63),Z722⟩,⟨Z1129,Z2253,Z3913,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R Z1443 u90 90),Z2647,Z4068⟩,⟨Z546,Z1795,Z2965,Z546⟩,⟨(R Z826 u79 79),(R u120 Z2056 120),Z3418,(R Z826 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u45 Z2281 45),Z3935,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z320 15),Z1502,(R Z2724 u181 181),Z4094⟩,⟨Z598,(R u45 Z1872 45),(R u63 Z3036 63),Z598⟩,⟨(R u84 Z952 84),(R u98 Z2158 98),Z3633,(R u84 Z952 84)⟩,⟨Z1235,(R u126 Z2367 126),Z3983,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1361,(R u111 Z2470 111),Z4031⟩,⟨(R u65 Z434 65),(R (R Z1657 u95 95) u128 128),(R u63 Z2824 63),Z4138⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1979 u47 47) u167 167),(R u63 Z3139 63),(R (R Z668 u79 79) u109 109)⟩,⟨Z1038,Z2223,Z3895,Z1038⟩⟩,⟨⟨(R u84 Z184 84),Z1413,(R Z2615 u179 179),Z4052⟩,⟨(R u15 Z513 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2934 u185 185),(R u15 Z513 15)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z2029,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1139,Z2258,Z3920,Z1139⟩⟩,⟨⟨Z288,(R (R Z1470 u31 31) u157 157),(R u120 (R u84 Z2680 84) 120),Z4074⟩,⟨Z558,(R u98 Z1826 98),Z2994,Z558⟩,⟨(R u18 (R u1 Z838 1) 18),(R u45 Z2076 45),Z3493,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1190,(R u45 Z2295 45),Z3944,Z1190⟩⟩,⟨⟨Z333,Z1514,Z2745,Z4100⟩,⟨Z613,(R Z1900 u109 109),(R Z3092 u188 188),Z613⟩,⟨Z962,Z2166,Z3642,Z962⟩,⟨Z1260,(R u126 Z2375 126),Z3995,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1367 u31 31) u155 155),Z2499,Z4036⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),(R u120 Z2898 120),Z4147⟩,⟨Z702,(R u111 Z1986 111),(R u126 Z3222 126),Z702⟩,⟨Z1069,Z2233,Z3902,Z1069⟩⟩,⟨⟨Z194,Z1426,Z2624,Z4057⟩,⟨Z522,Z1770,Z2947,Z522⟩,⟨Z816,Z2044,Z3317,Z816⟩,⟨(R (R Z1154 u31 31) u151 151),Z2265,Z3925,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u15 Z308 15),Z1481,(R u120 Z2690 120),Z4080⟩,⟨(R Z563 u79 79),(R u98 Z1836 98),(R u63 Z3019 63),(R Z563 u79 79)⟩,⟨Z934,(R Z2115 u109 109),Z3500,Z934⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R u45 Z2300 45) u47 47) u173 173),Z3948,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R Z348 u79 79),(R u126 Z1536 126),(R Z2751 u125 125),Z4108⟩,⟨Z617,(R u98 Z1932 98),Z3111,Z617⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2193 u47 47) u171 171),Z3765,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1280,(R u127 (R u111 Z2425 111) 127),Z4013,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),(R (R Z2537 u81 81) u114 114),Z4041⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1694 65) 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4156⟩,⟨Z718,(R u111 Z1995 111),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z718⟩,⟨(R Z1075 u81 81),Z2242,Z3906,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),Z1430,(R (R Z2642 u119 119) u123 123),Z4063⟩,⟨(R u15 Z530 15),Z1789,(R (R Z2960 u123 123) u125 125),(R u15 Z530 15)⟩,⟨Z821,Z2052,Z3327,Z821⟩,⟨Z1167,Z2269,Z3929,Z1167⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1497 u95 95) u125 125),Z2700,Z4086⟩,⟨(R (R Z588 u16 16) u140 140),(R u98 Z1841 98),(R u63 Z3029 63),(R (R Z588 u16 16) u140 140)⟩,⟨(R u84 Z948 84),(R u98 Z2148 98),Z3582,(R u84 Z948 84)⟩,⟨(R u84 Z1225 84),(R u45 Z2331 45),Z3955,(R u84 Z1225 84)⟩⟩,⟨⟨Z388,(R (R Z1628 u31 31) u160 160),(R u126 (R u120 Z2781 120) 126),Z4115⟩,⟨(R u45 Z628 45),(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),(R u45 Z628 45)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2200,Z3817,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u18 Z1290 18),(R (R (R Z2458 u16 16) u47 47) u176 176),Z4020,(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
