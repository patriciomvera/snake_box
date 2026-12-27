import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2084689 : Store4 := (node (node (node (node (node (lf 155655) (lf 101167352037526) (lf 128108608643271) (lf 136353804124246)) (node (lf 7674566190327676371080) (lf 11953940565911115726914) (lf 136905641238745) (lf 7674566190327676371080)) (node (lf 8117414157133615939724) (lf 1712209) (lf 136349106503696) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 136904298930391) (lf 12483739702) (lf 129204361715851))) (node (node (lf 11208417415) (lf 105565532897432) (lf 130307900334283) (lf 16644915320)) (node (lf 117108525703317) (lf 7896134315035445444742) (lf 3260675) (lf 117108525703317)) (node (lf 35736342732817) (lf 14027399313) (lf 10469228572) (lf 35736342732817)) (node (lf 26391433527310) (lf 1810525) (lf 14362820694) (lf 26391433527310))) (node (node (lf 13624369291) (lf 106115557187741) (lf 16980484301) (lf 13624369291)) (node (lf 819738705199775878) (lf 15638012041) (lf 3260741) (lf 819738705199775878)) (node (lf 1008911880453030032) (lf 14832836821) (lf 548894) (lf 1008911880453030032)) (node (lf 11879702673) (lf 1135030266232471708) (lf 16241918016) (lf 11879702673))) (node (node (lf 96216999387275) (lf 106115490054320) (lf 133605831098546) (lf 96216999387275)) (node (lf 1269787) (lf 14832771277) (lf 3342709) (lf 1269787)) (node (lf 126455515504774) (lf 972895731106496662) (lf 1982499) (lf 126455515504774)) (node (lf 7852171315) (lf 123709890896033) (lf 16643981379) (lf 7852171315)))) (node (node (node (lf 1138823) (lf 35737953558569) (lf 127558852821190) (lf 16242180192)) (node (lf 7674638256168252833928) (lf 1679561) (lf 136905574121656) (lf 7674638256168252833928)) (node (lf 18144022470681) (lf 53331750395921) (lf 95667712540696) (lf 18144022470681)) (node (lf 1400973) (lf 123709622493337) (lf 113261912113206) (lf 1400973))) (node (node (lf 84122371432583) (lf 103916399648939) (lf 129758144512202) (lf 16913465464)) (node (lf 30238650343447) (lf 5973286983) (lf 3195173) (lf 30238650343447)) (node (lf 53330676293657) (lf 5839167571) (lf 105563585773596) (lf 53330676293657)) (node (lf 96768768688270) (lf 6241755165) (lf 1917114) (lf 96768768688270))) (node (node (lf 9731940491) (lf 139100906021021) (lf 15839592656) (lf 9731940491)) (node (lf 88520954929289) (lf 129206509461643) (lf 3227975) (lf 88520954929289)) (node (lf 811043) (lf 14832803989) (lf 15033171998) (lf 811043)) (node (lf 12953460881) (lf 1761487) (lf 13826023502) (lf 12953460881))) (node (node (lf 113811198697611) (lf 581699) (lf 136905641320661) (lf 113811198697611)) (node (lf 85772310036618) (lf 8707854109071898132620) (lf 83572547584016) (lf 85772310036618)) (node (lf 3825606697) (lf 53332287348809) (lf 12483674158) (lf 3825606697)) (node (lf 7852236853) (lf 133606435250403) (lf 117661569302606) (lf 7852236853)))) (node (node (node (lf 1597579) (lf 66524816023605) (lf 1908841) (lf 1982565)) (node (lf 12013707411) (lf 1630279) (lf 139104664527037) (lf 12013707411)) (node (lf 18144022437905) (lf 14027448521) (lf 10201096216) (lf 18144022437905)) (node (lf 1941681) (lf 136904298930329) (lf 15704965174) (lf 1941681))) (node (node (lf 109961364447366) (lf 103366643826858) (lf 16980484331) (lf 109961364447366)) (node (lf 47832447049751) (lf 5973286921) (lf 3326245) (lf 47832447049751)) (node (lf 106113677893777) (lf 963886882651390098) (lf 15704752156) (lf 106113677893777)) (node (lf 35737416622121) (lf 123709890928797) (lf 12885450816) (lf 35737416622121))) (node (node (lf 13758603405) (lf 16980091037) (lf 129757943038128) (lf 13758603405)) (node (lf 119309428072601) (lf 6241755211) (lf 3162467) (lf 119309428072601)) (node (lf 30239724199943) (lf 48384350765126) (lf 16643981342) (lf 30239724199943)) (node (lf 133603213631667) (lf 53332488683552) (lf 15033983072) (lf 133603213631667))) (node (node (lf 2951695242168969052172) (lf 1630403) (lf 136355885498580) (lf 2951695242168969052172)) (node (lf 3394471143134332141580) (lf 43985767284750) (lf 100065222246416) (lf 3394471143134332141580)) (node (lf 163830118498314) (lf 66526426882073) (lf 113261375242286) (lf 163830118498314)) (node (lf 30790016974870) (lf 827491) (lf 15705161806) (lf 30790016974870)))) (node (node (node (lf 11208302727) (lf 106115288719513) (lf 15638257865) (lf 16242229350)) (node (lf 12013756563) (lf 113812943986823) (lf 139104060407996) (lf 12013756563)) (node (lf 53328528793617) (lf 15101206733) (lf 15704719384) (lf 53328528793617)) (node (lf 1062952877965000844) (lf 761939) (lf 12886425664) (lf 1062952877965000844))) (node (node (lf 10403045515) (lf 1548349) (lf 15906726093) (lf 10403045515)) (node (lf 118207768879239) (lf 15638077641) (lf 3211577) (lf 118207768879239)) (node (lf 123708011454617) (lf 7852466261) (lf 11677319198) (lf 123708011454617)) (node (lf 11879702673) (lf 139103053717661) (lf 123158187999296) (lf 11879702673))) (node (node (lf 43433863553039) (lf 35738154893344) (lf 133605898215603) (lf 43433863553039)) (node (lf 7969822190145161576596) (lf 14027432139) (lf 3285391) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 14564384979) (lf 548899) (lf 127005338427527)) (node (lf 133053122240658) (lf 15101305041) (lf 1916995) (lf 133053122240658))) (node (node (lf 114909770817679) (lf 598083) (lf 66528238960728) (lf 114909770817679)) (node (lf 121508719763613) (lf 14027448463) (lf 117657408552976) (lf 121508719763613)) (node (lf 15772115115) (lf 103972048106303450790821912) (lf 15704899630) (lf 15772115115)) (node (lf 101717107957911) (lf 57731273252903) (lf 123159664394326) (lf 101717107957911))))) (node (node (node (node (lf 548871) (lf 100617260679318) (lf 128108608643239) (lf 16913186902)) (node (lf 7674638247921714299016) (lf 1646787) (lf 136905641238713) (lf 7674638247921714299016)) (node (lf 8117414155484147122316) (lf 53331750412365) (lf 16912613392) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 136903762043081) (lf 105565330604086) (lf 129205167022219))) (node (node (lf 13355901063) (lf 136352328261814) (lf 130307900334251) (lf 2064618)) (node (lf 116558434312338) (lf 8486430125394151096454) (lf 3285391) (lf 116558434312338)) (node (lf 53328528777233) (lf 15101206673) (lf 95667980976156) (lf 53328528777233)) (node (lf 26391433494542) (lf 6510321749) (lf 15033909344) (lf 26391433494542))) (node (node (lf 13624500363) (lf 139101174472891) (lf 15906709713) (lf 13624500363)) (node (lf 963853893275631750) (lf 1663051) (lf 3293509) (lf 963853893275631750)) (node (lf 319523) (lf 16443449557) (lf 1597470) (lf 319523)) (node (lf 12953460881) (lf 1135030266232406172) (lf 136352327729216) (lf 12953460881))) (node (node (lf 113809185431691) (lf 106115490054304) (lf 2007157) (lf 113809185431691)) (node (lf 2080612379) (lf 15906611405) (lf 3252619) (lf 2080612379)) (node (lf 126456052375686) (lf 1777753) (lf 16643981347) (lf 126456052375686)) (node (lf 4094107701) (lf 1013430876934635680) (lf 16644595832) (lf 4094107701)))) (node (node (node (lf 1204359) (lf 35737953558553) (lf 127558852821158) (lf 136354475212896)) (node (lf 5570453523) (lf 1745097) (lf 136905573990584) (lf 5570453523)) (node (lf 18144022470673) (lf 53331750363153) (lf 100065759117336) (lf 18144022470673)) (node (lf 1941675) (lf 136903762026649) (lf 117659958689846) (lf 1941675))) (node (node (lf 110511187370119) (lf 103916399648923) (lf 129758144512170) (lf 110511187370119)) (node (lf 47830836387863) (lf 7047028807) (lf 3227941) (lf 47830836387863)) (node (lf 53330676293649) (lf 5839151123) (lf 113260167282716) (lf 53330676293649)) (node (lf 96768768655502) (lf 53332555767837) (lf 1982650) (lf 96768768655502))) (node (node (lf 10537246859) (lf 12953559197) (lf 15839592624) (lf 10537246859)) (node (lf 101715631349911) (lf 927853687049044106) (lf 3293511) (lf 101715631349911)) (node (lf 1315106070263562274) (lf 16443416725) (lf 15435874334) (lf 1315106070263562274)) (node (lf 1466419) (lf 15034138830) (lf 14362001475) (lf 1466419))) (node (node (lf 113811198697607) (lf 614467) (lf 139104664576213) (lf 113811198697607)) (node (lf 102264984453258) (lf 1695823) (lf 85771570872336) (lf 102264984453258)) (node (lf 7046832169) (lf 66526963769431) (lf 105564793733166) (lf 7046832169)) (node (lf 1499191) (lf 128658297348290) (lf 123159127523406) (lf 1499191)))) (node (node (node (lf 1597587) (lf 66524816023593) (lf 13282128667113555558440) (lf 16643981413)) (node (lf 14161191059) (lf 56630687948871) (lf 139104597410012) (lf 14161191059)) (node (lf 35736342749209) (lf 114912858284177) (lf 113259898847256) (lf 35736342749209)) (node (lf 1548429) (lf 136903761928345) (lf 16241836086) (lf 1548429))) (node (node (lf 1138699) (lf 103366643826842) (lf 15906726093) (lf 1138699)) (node (lf 100615582834835) (lf 14027399367) (lf 3244331) (lf 100615582834835)) (node (lf 123708011454621) (lf 1089987672217763986) (lf 16241623068) (lf 123708011454621)) (node (lf 35737416622097) (lf 139103322218701) (lf 13087801408) (lf 35737416622097))) (node (node (lf 1171471) (lf 1581121) (lf 134706483716307) (lf 1171471)) (node (lf 119309428007049) (lf 6241787981) (lf 3342691) (lf 119309428007049)) (node (lf 56628540203047) (lf 48384350765078) (lf 2064414) (lf 56628540203047)) (node (lf 133602945163411) (lf 53332488618016) (lf 827459) (lf 133602945163411))) (node (node (lf 2951695242168969052168) (lf 1663171) (lf 138554908754132) (lf 2951695242168969052168)) (node (lf 88521223397525) (lf 43435675926542) (lf 12483428368) (lf 88521223397525)) (node (lf 12550791339) (lf 66526963769429) (lf 117659421818926) (lf 12550791339)) (node (lf 30790016876566) (lf 860261) (lf 16242032718) (lf 30790016876566)))) (node (node (node (lf 13355786375) (lf 136902151184567) (lf 136904835915977) (lf 136354877866086)) (node (lf 14161240211) (lf 127008023060679) (lf 1139544861982818492) (lf 14161240211)) (node (lf 53330676293663) (lf 14027432081) (lf 16241590296) (lf 53330676293663)) (node (lf 1433647) (lf 761931) (lf 1523779) (lf 1433647))) (node (node (lf 11476787339) (lf 35738221977629) (lf 16980484301) (lf 11476787339)) (node (lf 118209782161559) (lf 14027399305) (lf 3277117) (lf 118209782161559)) (node (lf 1008894837687255184) (lf 14564368595) (lf 12214255646) (lf 1008894837687255184)) (node (lf 1450159) (lf 139103053652125) (lf 12885729344) (lf 1450159))) (node (node (lf 43432789794827) (lf 35738154827808) (lf 134156727894226) (lf 43432789794827)) (node (lf 7969822186296669536392) (lf 14832738507) (lf 3178869) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 14564384967) (lf 13825064995) (lf 127005875298439)) (node (lf 133053390676114) (lf 15101304993) (lf 1917123) (lf 133053390676114))) (node (node (lf 114909770817677) (lf 630851) (lf 66528238960696) (lf 114909770817677)) (node (lf 6936696433977169445004) (lf 13893198023) (lf 123154966773776) (lf 6936696433977169445004)) (node (lf 15771984011) (lf 103972048137830297449857048) (lf 16241770542) (lf 15771984011)) (node (lf 100617327796375) (lf 57181517660230) (lf 14362124374) (lf 100617327796375))))) (node (node (node (node (lf 548875) (lf 1515577) (lf 128108608413863) (lf 126458870415456)) (node (lf 7674638256168252850316) (lf 1679555) (lf 136904835801273) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 53331750412361) (lf 85772107743256) (lf 8117414157133615890572)) (node (lf 1450155) (lf 136903762043033) (lf 12214362166) (lf 1450155))) (node (node (lf 13356032135) (lf 136351858475160) (lf 130307900137643) (lf 16644980856)) (node (lf 116558702747794) (lf 8486466154191170060422) (lf 3350935) (lf 116558702747794)) (node (lf 53330676293661) (lf 8265082710607389065360) (lf 100066027552796) (lf 53330676293661)) (node (lf 25841342136334) (lf 6510321741) (lf 1523813) (lf 25841342136334))) (node (node (lf 7453250302387237781643) (lf 12685107357) (lf 15906513073) (lf 7453250302387237781643)) (node (lf 963870385950048390) (lf 5302231115) (lf 3342661) (lf 963870385950048390)) (node (lf 352291) (lf 14564368533) (lf 13825064990) (lf 352291)) (node (lf 1581233) (lf 1843415) (lf 16913006656) (lf 1581233))) (node (node (lf 96216999387271) (lf 106115489988768) (lf 1675403389523623988) (lf 96216999387271)) (node (lf 102814874558611) (lf 14832738445) (lf 3187075) (lf 102814874558611)) (node (lf 3288670247) (lf 53332287348821) (lf 2064419) (lf 3288670247)) (node (lf 3825639445) (lf 1859683) (lf 2064451) (lf 3825639445)))) (node (node (node (lf 1597575) (lf 66524816023607) (lf 127558852591782) (lf 16913268832)) (node (lf 10134659219) (lf 1745101) (lf 136904768684216) (lf 10134659219)) (node (lf 35736342749213) (lf 14027448525) (lf 12483493912) (lf 35736342749213)) (node (lf 1548465) (lf 136904298930377) (lf 123157516910646) (lf 1548465))) (node (node (lf 110511187435657) (lf 103916399583387) (lf 129758144315562) (lf 110511187435657)) (node (lf 47832447000599) (lf 5973352521) (lf 3260709) (lf 47832447000599)) (node (lf 88521223381137) (lf 133605092925651) (lf 117658213859356) (lf 88521223381137)) (node (lf 96218677297294) (lf 53332555702301) (lf 16644522104) (lf 96218677297294))) (node (node (lf 10537279629) (lf 16980123837) (lf 15839396016) (lf 10537279629)) (node (lf 119307817394325) (lf 1053954476615417994) (lf 3277145) (lf 119307817394325)) (node (lf 1368103) (lf 9003002018649834406036) (lf 1916958) (lf 1368103)) (node (lf 1378130076700524562) (lf 1843297) (lf 14362894422) (lf 1378130076700524562))) (node (node (lf 927820697673220230) (lf 680003) (lf 139104933028053) (lf 927820697673220230)) (node (lf 1286173) (lf 43985767317574) (lf 9663922192) (lf 1286173)) (node (lf 3825541129) (lf 53332287348761) (lf 11677491246) (lf 3825541129)) (node (lf 31339772796967) (lf 133056343859394) (lf 13825253454) (lf 31339772796967)))) (node (node (node (lf 106662426919046) (lf 66524816023577) (lf 13282196222757233557544) (lf 2064485)) (node (lf 10403111059) (lf 98531217785703672605851654) (lf 139104597409980) (lf 10403111059)) (node (lf 53328528793625) (lf 15101206735) (lf 117657945423896) (lf 53328528793625)) (node (lf 1941693) (lf 8265118743802991411352) (lf 136351656640566) (lf 1941693))) (node (node (lf 10403029131) (lf 103366643761306) (lf 1941739) (lf 10403029131)) (node (lf 118207768879251) (lf 15638012103) (lf 3162419) (lf 118207768879251)) (node (lf 106113677861009) (lf 1744981) (lf 136349911810076) (lf 106113677861009)) (node (lf 35737416572945) (lf 123709890863261) (lf 113262583201856) (lf 35737416572945))) (node (node (lf 25840603766799) (lf 35738222010417) (lf 134706483716275) (lf 25840603766799)) (node (lf 6789122479188201341064) (lf 5436448781) (lf 3211625) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 48384350666774) (lf 12214255651) (lf 100617059360903)) (node (lf 133603213598867) (lf 53332220182560) (lf 1597541) (lf 133603213598867))) (node (node (lf 97316511015053) (lf 1728707) (lf 138555110105300) (lf 97316511015053)) (node (lf 103914654638235) (lf 14027448523) (lf 105562780467216) (lf 103914654638235)) (node (lf 15772016811) (lf 66526963769417) (lf 123156980039726) (lf 15772016811)) (node (lf 30239925518358) (lf 958565) (lf 136353267253326) (lf 30239925518358)))) (node (node (node (lf 10134610055) (lf 136901614297241) (lf 16712016073) (lf 16913317990)) (node (lf 14161436819) (lf 127007486173319) (lf 3162371) (lf 14161436819)) (node (lf 35736342732825) (lf 15101206729) (lf 136349643374616) (lf 35736342732825)) (node (lf 26941189316623) (lf 680011) (lf 1597626) (lf 26941189316623))) (node (node (lf 13624270987) (lf 173726931255324) (lf 2072813) (lf 13624270987)) (node (lf 118209782145171) (lf 15638143177) (lf 3178821) (lf 118209782145171)) (node (lf 1008911880453062808) (lf 14832804051) (lf 1523742) (lf 1008911880453062808)) (node (lf 106114751783057) (lf 1135030266232471756) (lf 126456722931776) (lf 106114751783057))) (node (node (lf 43432789794823) (lf 35737886392352) (lf 134156727894194) (lf 43432789794823)) (node (lf 7969822190145161576584) (lf 15906480331) (lf 3277173) (lf 7969822190145161576584)) (node (lf 100067236438150) (lf 14430134471) (lf 14362001443) (lf 100067236438150)) (node (lf 3825639475) (lf 15101272273) (lf 1982531) (lf 3825639475))) (node (node (lf 97317584773257) (lf 696393) (lf 66528238829624) (lf 97317584773257)) (node (lf 8117288054694580748428) (lf 13893197967) (lf 15704653840) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 136903762043093) (lf 136351119769646) (lf 102816082649227)) (node (lf 101167352135846) (lf 57181517660198) (lf 15705227350) (lf 101167352135846))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737953558581) (lf 127008828350631) (lf 15705309280)) (node (lf 7674638256168252850312) (lf 1745091) (lf 136905574121688) (lf 7674638256168252850312)) (node (lf 1318945) (lf 53331750412305) (lf 10200793112) (lf 1318945)) (node (lf 1548459) (lf 136904298930389) (lf 13087719478) (lf 1548459))) (node (node (lf 7305658333200028598407) (lf 136352328261784) (lf 129207851638955) (lf 2064626)) (node (lf 1237015) (lf 5436416071) (lf 3178789) (lf 1237015)) (node (lf 53328528744465) (lf 1728595) (lf 12483526684) (lf 53328528744465)) (node (lf 96768768688294) (lf 6510321693) (lf 15436562534) (lf 96768768688294))) (node (node (lf 1155085) (lf 16980091067) (lf 15638077617) (lf 1155085)) (node (lf 1253401) (lf 129206509478091) (lf 3211591) (lf 1253401)) (node (lf 417827) (lf 16443482325) (lf 14362001438) (lf 417827)) (node (lf 1450129) (lf 1843407) (lf 13825065027) (lf 1450129))) (node (node (lf 113809185431687) (lf 106115221553312) (lf 139104933028083) (lf 113809185431687)) (node (lf 102814874558603) (lf 15906480269) (lf 3219847) (lf 102814874558603)) (node (lf 3825541159) (lf 66526426882133) (lf 100067235512366) (lf 3825541159)) (node (lf 7852204085) (lf 1594329250314862626) (lf 2064579) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 66524279136281) (lf 127008761233574) (lf 1917029)) (node (lf 10403094675) (lf 116561924391106) (lf 139104664527069) (lf 10403094675)) (node (lf 53328528793629) (lf 114912858316945) (lf 105563317338136) (lf 53328528793629)) (node (lf 1450125) (lf 123709622395033) (lf 12214640694) (lf 1450125))) (node (node (lf 109960827576454) (lf 102816351084699) (lf 129207784521898) (lf 109960827576454)) (node (lf 30238650327059) (lf 7047159881) (lf 3309861) (lf 30238650327059)) (node (lf 106113677893785) (lf 133605092909203) (lf 123155772080156) (lf 106113677893785)) (node (lf 1450033) (lf 139103322218709) (lf 2064570) (lf 1450033))) (node (node (lf 112710479126669) (lf 139101174472861) (lf 15570960560) (lf 112710479126669)) (node (lf 101715631349897) (lf 1679437) (lf 3318163) (lf 101715631349897)) (node (lf 30239724216359) (lf 1761367) (lf 1982494) (lf 30239724216359)) (node (lf 102816619585683) (lf 53332488683600) (lf 15033172035) (lf 102816619585683))) (node (node (lf 927837190347636870) (lf 811075) (lf 138555110105330) (lf 927837190347636870)) (node (lf 3394471143134332141588) (lf 43985767317518) (lf 95667175669776) (lf 3394471143134332141588)) (node (lf 1400875) (lf 66526426882121) (lf 13087653934) (lf 1400875)) (node (lf 30790016974886) (lf 133056612294850) (lf 126457662455886) (lf 30790016974886)))) (node (node (node (lf 9597689991) (lf 94300641405253634983526424) (lf 16712016103) (lf 15705358438)) (node (lf 12013723795) (lf 127007486189767) (lf 139104597278908) (lf 12013723795)) (node (lf 35736342749201) (lf 14027448465) (lf 123155503644696) (lf 35736342749201)) (node (lf 1941645) (lf 9150593986187708924056) (lf 16912924726) (lf 1941645))) (node (node (lf 11476770955) (lf 102816283967642) (lf 16980484331) (lf 11476770955)) (node (lf 100615582834823) (lf 14564335817) (lf 3277107) (lf 100615582834823)) (node (lf 123705863905425) (lf 6241853525) (lf 16912711708) (lf 123705863905425)) (node (lf 12953460911) (lf 139103322218653) (lf 117660629778496) (lf 12953460911))) (node (node (lf 43432789811215) (lf 35738154893360) (lf 134706483585203) (lf 43432789811215)) (node (lf 7969714099905612644488) (lf 6241755149) (lf 3342697) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 47834259308566) (lf 1523747) (lf 127005875364007)) (node (lf 102266796662930) (lf 15101305049) (lf 15436636262) (lf 102266796662930))) (node (node (lf 114908697059465) (lf 1859779) (lf 2039929) (lf 114908697059465)) (node (lf 121506840682651) (lf 114912858300559) (lf 113259361976336) (lf 121506840682651)) (node (lf 12550758539) (lf 66526963769369) (lf 126455514972206) (lf 12550758539)) (node (lf 101717107957927) (lf 1892455) (lf 16913121358) (lf 101717107957927)))) (node (node (node (lf 11208351879) (lf 136902151184537) (lf 136355080093896) (lf 1982698)) (node (lf 86321931657363) (lf 127008023044231) (lf 3227907) (lf 86321931657363)) (node (lf 53328528777241) (lf 123709085524113) (lf 16912678936) (lf 53328528777241)) (node (lf 26391433527334) (lf 50583038410778) (lf 13825949774) (lf 26391433527334))) (node (node (lf 11476885643) (lf 12953559227) (lf 1941709) (lf 11476885643)) (node (lf 118209782145159) (lf 14564270217) (lf 3195205) (lf 118209782145159)) (node (lf 1008911880453062800) (lf 16443416787) (lf 12885426206) (lf 1008911880453062800)) (node (lf 12953460911) (lf 1008927826794610844) (lf 15705047104) (lf 12953460911))) (node (node (lf 43433863667727) (lf 106115288670369) (lf 134156727763122) (lf 43433863667727)) (node (lf 7969822190145161560200) (lf 13758980237) (lf 3309941) (lf 7969822190145161560200)) (node (lf 126456052433063) (lf 14430036119) (lf 1916963) (lf 126456052433063)) (node (lf 4094074931) (lf 15101206689) (lf 1982659) (lf 4094074931))) (node (node (lf 114909770817673) (lf 827465) (lf 66527433523256) (lf 114909770817673)) (node (lf 8117414157133615939732) (lf 936862535504150670) (lf 16241524752) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 119311441764505) (lf 16912859182) (lf 129205167055019)) (node (lf 101167352135830) (lf 56631426072614) (lf 16242098262) (lf 101167352135830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x682315c2b7051d 0x6cc12e462d80aa 0x18c60a983fe8c5f 0xf52319c3e90811) (w 0x74c00a46358236 0x18e610681ee8c6f 0x18ee13982770851 0x6b231ec2d90c55)) (q (w 0x554100463f82fe 0x7441184641816e 0x191605981fe8c87 0x191e08d811709f5) (w 0x12d2324c1d50029 0xc3414744b589ca 0x112a325c2b30546 0xf4216464d8376))) (q (q (w 0x6ec21a864f8352 0x62c24a465182ea 0x10c42244653830e 0x195e20b844a8cab) (w 0x117a32cc3850919 0x9042d7465b88ce 0x9242cc465d8b8a 0x121a32ec65d049e)) (q (w 0x173400a465f883a 0x168c124860c8cc3 0x19962f380148cc7 0x52333c5b30029) (w 0x167400a46698ba2 0x98c0c682668cd7 0xa0425284c48cdb 0xebc147466f8962)))) (q (q (q (w 0xf4c2dc46718766 0x19d62c380148ce7 0x180233bc1b704c9 0x19e62db858b041a) (w 0x16342c5836b0b29 0x16e4106860a8cf7 0x139c254467d8b1a 0x12da25cc14b0972)) (q (w 0x128e25681cd0946 0x12960a584a50961 0x122a258c0390359 0xfc118467f88ce) (w 0x5fc21646818466 0x1a160df82608d07 0x10aa343c46708b9 0x105c30e468987d2))) (q (q (w 0x1a3623384868d17 0x934347c1c504c9 0x1a4e0ab81ac8d23 0x8d210bc4b9042d) (w 0x52258c17d0962 0xae420f44b98b92 0x7fa34ac44d0896 0x113a34bc0b3039e)) (q (w 0xfba34cc2b7057a 0x1a6e0088041085a 0x1a762b9836b0af9 0x61c34fc1950859) (w 0x1a8e1b8847c8d43 0x1a960b781cb0461 0x8da353c16f0349 0x1272354c233030e))))) (q (q (q (q (w 0x104423d449d89ca 0x1ab605481f28d57 0x7d2357c14d07fd 0x6bc12d46b18396) (w 0x1ad611c82588d67 0x5340f946b78466 0x1aee0d7825c8d73 0x1af6105820d0a39)) (q (w 0x1afe2b3820d0ad5 0x692360c311051d 0x10421746c382a6 0xae419246c5807e) (w 0x972363c44b089a 0x10c421546c9841a 0x1b361a383be8d97 0x178a367c4310925))) (q (q (w 0x68a368c5b3041a 0x2a40f846d382a6 0x61c0c681a88dab 0x1b6620c84488daf) (w 0x96a36dc1cb03dd 0xd1c24c46dd8472 0x1b86231847c8dbf 0x170a371c243092d)) (q (w 0xd0414746e5841e 0x107e20f84488dcf 0xff21c6c38d051d 0x12f2374c41102a6) (w 0x12761408007093a 0xa3a25ec22504c5 0x74410146eb863a 0x1bbe0e882368ddb)))) (q (q (q (w 0x124a337c66f0295 0x119c24943438686 0xf0414683c28de3 0xf0e1a3845a8783) (w 0x13c2379c36d07a1 0x52a37ac56700aa 0x1bde0f084a38946 0x1be617082e50105)) (q (w 0x118237dc3a107a1 0xfa422d46fd83a2 0x104423184788dff 0x113a380c40908b6) (w 0xca424e4703882e 0xe24147449d8656 0x10442274389871e 0xe3e12e847f035e))) (q (q (w 0xe1c1c64705842a 0xe3618c86ea870f 0x113c375c1910891 0x112c21f828e8e0f) (w 0xc1c1ea47098d32 0x21400b80308e17 0xdac1a8470d8112 0x1c460e8845c8e1f)) (q (w 0x113a389c0ad06a9 0x2c41aa47158602 0x1c661d383d08e2f 0xf5238dc1830ddd) (w 0xddc1e8471d860a 0x131626282808e3f 0xf4a390c0250815 0x110c24347238602)))))) (q (q (q (q (q (w 0x1c9e0c186488e4b 0xbfa394c21d0915 0xf42152c3c9054a 0x840b0472b86c6) (w 0x15aa396c1fd03fe 0x1cbe083811b04ca 0x119426184cf09bd 0x1a741e847318502)) (q (w 0x102c01282a08e67 0x105c24347358812 0x130e26182808e6f 0xfea39cc47508b5) (w 0x4541e8473b8526 0x125416d86a08e7b 0x113239fc4670de2 0x1cfc2bf4741830a))) (q (q (w 0x1cfe2b7828f086a 0xf4c1cdc39b05dd 0x14e408c80570e87 0xc6c2b8857509de) (w 0x107c180830d071a 0x15bc14784350e7e 0x1d1602b82f08e7f 0x4642b581c909dd)) (q (w 0x9742b547478236 0x1d2e05881f08e93 0x15a23a6c7230899 0x10d42bf8495048e) (w 0xd323a7c73f08d2 0x10c165434d8142 0x124a3a8c42b0852 0x1d562358753875e)))) (q (q (q (w 0x15fa3a9c7530afd 0xc041e783a10926 0x1d4c2ba869d083e 0xf3e21a873f0e9e) (w 0xf3c3a9c46b0afd 0x1d1c34a43cf8e7e 0x1d5e1d083d28e8f 0xc043a3857f0926)) (q (w 0x15d43a98539083e 0x1cfc3a783cf078a 0x104422543cf886a 0x10c2b782ca8e7f) (w 0x1d3e14683c70e8f 0xb6c3a9c4990afd 0x61c2b7874f051e 0xf3c34483e90852))) (q (q (w 0xa343a3474f886a 0xa7431b86be8e8f 0x15bc34e870108fa 0x15f422d846308c2) (w 0xbd41e4844d038a 0x1a2402184690e8e 0x10d41f4842908b6 0x15f63a78575079e)) (q (w 0xb6c34481870ea5 0x10a42b7857d051e 0xf3e1e7843507d2 0xbc22bec4170891) (w 0x82c12e46bf8522 0x7fc01081fc8e03 0x1d4e10d848a8e8f 0x2921f6c27707d9))))) (q (q (q (q (w 0x9d419840918122 0xa8613882a08663 0xb2a199c2750665 0x9c415142cb84e6) (w 0xb3613982cc8547 0x104a31ec2730c79 0xfd4232441387e6 0x5c60a2817088cb)) (q (w 0x73220ac3f30829 0x9a414a41cd828e 0x5260a483e6852b 0x1bda1f3c2710c95) (w 0x9b424e464b87ea 0x127e24f8006893b 0x52a003c4a1000d 0x12a40a544a1894e))) (q (q (w 0x12a6255814a894f 0x52a255c4ad0295 0x12fc140414b895e 0xa062608280895b) (w 0x129a257c4e509a1 0x139c25644a789ce 0x12fe27184c8895b 0x12a224fc4e3093d)) (q (w 0x136400344a989c6 0x12ae26c84aa800f 0x132a140c4d90501 0x133c26144c1899e) (w 0xfc413781488987 0x9be13b83ea8293 0x521f8c2770029 0x150c00a44c98baa)))) (q (q (q (w 0x133e2eb80148997 0x52268c5df0029 0x176c00a44d98bc6 0x13960a3864a89c7) (w 0x1c2a273c03f0d35 0xd9c26145d78232 0x2c41ab436786de 0x5414f83308c97)) (q (w 0x7e40eb469b813a 0xcc404e845c8def 0xb8c226470b88b6 0x8cc01f80e88eb3) (w 0x1d7607482328eb7 0x107a3afc09b0d51 0xcf41e147618876 0x117419f84608787))) (q (q (w 0xde01b80fc8ec7 0x9923b2c4690e6d 0x1bac38147678496 0x1d3c2bc46eb882e) (w 0x1da635d844c8e9f 0x12623b5c4410931 0x10d4226476d8486 0xdc405583528edf)) (q (w 0x1dce00f80148ee3 0x104a3bac23f0d1d 0x972209c4a709aa 0x86c33644a7840a) (w 0x1dde3a7857a89ab 0x112a3bcc7250925 0x94424c477b886a 0x1dfe0c6844c8efb))))))) (q (q (q (q (q (q (w 0x114c20f82e10d9d 0x5e4215445387d2 0x10c43be4781886a 0xee41dd828e8efb) (w 0x13ba3c2c4990f07 0xc04183844d038e 0xa3c22987808f0f 0xd32229c3cf065a)) (q (w 0xd0a1a6c46b065a 0x106420443438682 0x72413247898536 0x1e36127856a8f17) (w 0x112214dc29b0811 0x112a159c2b50566 0x113a3c7c44d0572 0xfa439c47918392))) (q (q (w 0x1e561f484288f27 0x79e23f81e708c9 0x1e5e235832d08b5 0x9620f3c1e708f1) (w 0xad420547998236 0x81412c479b881e 0x1e5416d87508f3b 0xbac1e5479f87d2)) (q (w 0x19523d1c3cd0f43 0x12623d2c2b7057a 0x15a43d3c431048e 0x114a3d4c5790afe) (w 0x8d2229c4310ade 0x1eb60c187ab81ce 0x114c2b447af8492 0x1e8c2bc857f0af6)))) (q (q (q (w 0xb2c0bc842c88a7 0xbac14484310f5e 0xf3414483bf0afe 0x15e43d484530516) (w 0x2743af44538ad2 0x1d7e0bc82348ad3 0x10641f647a3847e 0x1ebe21886550ea2)) (q (w 0x15da3d8c1d103f9 0x1e7c20883e50e76 0x10c432a83e30ea2 0x15bc18e85790f4a) (w 0x1d3c144857f05d6 0x15d41e285730af6 0x234052457788a6 0x15da046c0dd01be))) (q (q (w 0x114c2ba87a907b6 0x15de10d826088a7 0x57239dc1c90899 0x1d462058409004a) (w 0xa3a3d4c41d051d 0xa6a1c1c38306fa 0xe2c147429b8836 0x87c13347b38726)) (q (w 0xd04170862a8f6b 0x1ede10f848c8c57 0x1ee611a809903b1 0x73c10147bb8462) (w 0xcfc20283608f7b 0x2ec246848b0402 0x4ac1e947bf843a 0x1dde14587768f83))))) (q (q (q (q (w 0x11323e1c38d0ca9 0x5e411847c58602 0x125a3e4c1d10f8f 0xc0438347cb832a) (w 0x4942b547cd87a6 0x1f3e1288523049a 0x11223e8c1d10465 0x10f424a47d3886a)) (q (w 0x1e1a3e7c7cf0fab 0x1f3c1e985790862 0x15ec2bf84670aea 0x1f2c378457988a6) (w 0x119c2bc83a10f0f 0x15e6229857b0afe 0x1cb23e5c23f04c1 0x107438347cf83a2))) (q (q (w 0x1ddc2b7838d0e0f 0x114c2bc857b0e9e 0x15e6163828e88a7 0x1d223a7c41702c1) (w 0x12523a4c205043e 0x71c2264777886e 0x8743a847d7886a 0x12b426347d9891a)) (q (w 0x131e14583be895b 0x148a3edc2430461 0xb6c373478d8f1a 0x1f7e1e885748fbb) (w 0x1c1a360c30d0d81 0xa3a383c28f0622 0xd0e21887a50686 0xf3e367833d079d)))) (q (q (q (w 0x1bc41e783eb0785 0x15bc1868725051e 0x119c243841d0e6e 0x1b3e00c802e879f) (w 0x992392c1c50899 0x1e960e2844d032a 0x1f661f484170fb1 0x1c1e375830d0e0d)) (q (w 0x46427781c30e5d 0x1d22277c11b0ad6 0x1424226848b035e 0x1a741b683cf08ce) (w 0x15cc21887df06c6 0x15ec22985710792 0x1d2a1e7c5750afe 0x11742b3869d8396))) (q (q (w 0x14241f58205043a 0xd8c1b687370916 0x1ccc2b7846707a2 0x15cc2ba857b079e) (w 0x114c2b885390792 0x1e3427743cf8afe 0x15fc1e7811b021e 0x10321e7c5750a72)) (q (w 0x12621f5c15b053a 0xe8412884ef887a 0xf3c2bf83a70a46 0x137c0f343cf8aea) (w 0x192411941e78986 0x114c1e3857089bf 0x105c20443cf879e 0x142638c852488a7)))))) (q (q (q (q (q (w 0x1652291c16f0341 0xe9c1e94567842a 0x15d61f4842e8adf 0x19ba2bdc36d07a9) (w 0x1acc0d4464986e6 0x1cbe0d884a08d67 0xec61da83b1051d 0xf421dac2130949)) (q (w 0x6ec0d447338236 0x1e360e081a88e93 0x6b23efc33b0661 0x6140d647e182c6) (w 0x7040d547e38356 0x10ac16e82ca8fcb 0x70c3b347e7885e 0x1fae0ea82328fd3))) (q (q (w 0x1fb6080808f0209 0x1c3604482c10e19 0x1fbe0c681910931 0x1fc611a80990461) (w 0x14823f9c2e3083d 0x1ae420747f58246 0x1fde0dd86948d73 0x523fcc2d90649)) (q (w 0x75c23047fb812e 0x1ffe0c5844a8ffb 0x13ea400c15d081d 0x10a2401c1b3062e) (w 0x972402c42f0316 0xb8c1df48078cf2 0x202e24b84951013 0xff2406c45d0456)))) (q (q (q (w 0x7143e5480f8822 0x204e20b840a9023 0x1c4240ac1b304b5 0x1074224471188ce) (w 0x10dc1238494902f 0x117422d809d03ae 0xb74217481988ce 0x17c27642dd8856)) (q (w 0x15427b481b80b2 0xd4a40dc81b0a8a 0x46427a481d8162 0x10aa40fc5b90a7e) (w 0x1e040eb4821886a 0x208e22d845d013a 0x20962da805f0a7d 0x7c01c87f10995))) (q (q (w 0x5cc11a81a9034e 0x69c01c8772904f 0x8d43f887738352 0x11c2415c1731053) (w 0x1264416c495068e 0x20c60dd8772905f 0x20ce22e876308e9 0x9a41ac30707a5)) (q (w 0x6541184837853a 0x20ee1f4840e9073 0x20f62de82930b6d 0x91c21b882d0f4d) (w 0x20fe12387ba905b 0x11c2420c33d0661 0x10f43fb44718dbe 0x11be238846e8dbf))))) (q (q (q (q (w 0x1a52238c3a70a6d 0xddc2824843886a 0xe3422748458a6a 0x168c1d38526908f) (w 0x212e218844a9093 0x1252426c1550405 0x11c4306484f88ce 0x1fac04d845e90a3)) (q (w 0xb8433883be8fd7 0x2082429c3470f06 0xa34192485582ea 0x150c338855290af) (w 0x216e121826090b3 0x214e24a88530931 0x14fa3bfc43d0efd 0x152418081c50f82))) (q (q (w 0x1e3c19084ed063a 0x1f0621e84990742 0x10f43e0818d0f1d 0x217620181a68f83) (w 0x214c42fc2470a79 0x1f062a1843d0f82 0xcc2430c321051d 0x20a431c2a10016)) (q (w 0x8040eb4865835e 0x10cc20c828e90cf 0x1f063e0844c90d3 0x20840c581850aa6) (w 0x104075486b87d2 0x1e0c128849a90db 0xdac1b885168937 0x14741b6860a90df)))) (q (q (q (w 0xddc28a486f90de 0x21be43786010bf2 0x982438c2c10105 0x69a439c1b7049a) (w 0x25c0ed403b8076 0x193a0fec20103fa 0xec0d5464f8302 0x13b409585488077)) (q (w 0x43c38c46478c8e 0xfbe13b83ee90eb 0x1f7240fc647103d 0x2fc42647dd84e6) (w 0x1a6e13a869a909b 0x1efa1a6c37f0699 0xa0c3d7437f86fa 0x10ac02182ca8f5f))) (q (q (w 0xee41a647bf8852 0x1fae0ea87ea869b 0xa823d7c2890f5d 0x1c8631983e90e42) (w 0x21de2fb83070a05 0x58243cc2d90595 0x18720edc1db0016 0x80243dc5f70526)) (q (w 0x26c230487d803a 0x22061e1870a90ff 0x1252441c1850d11 0x105c24446e18dc2) (w 0x1f0621e87c0910b 0x1a12443c3df0899 0xb040184889847e 0x222e04a82328063)))))))) (q (q (q (q (q (q (q (w 0x7fa446c1c504c1 0x5dc074488f8176 0x224611982310ad2 0x117a449c1d11065) (w 0x20ba448c1d11122 0x62c1184895887a 0x226600580e8912f 0x3a225dc4ab0975)) (q (w 0x226e3f882350082 0x7fa44ec2450469 0x860e887b10042 0x8fc0bc86431059) (w 0x9bc14f840c913f 0x228e20b848c9143 0x21f2452c41d0919 0xadc246487d803e))) (q (q (w 0xa6417f42b78572 0xae6452828e8533 0x8da452c1d108e5 0x2540ff48a7812a) (w 0x22ae05e81fe9153 0x19ba456c72b0919 0xb5c0b682b106ca 0x1cc12e863507a6)) (q (w 0x5cc3f8407180e2 0x5b6429844c80e7 0x1222158c24d1119 0x120c3ea42d788ce) (w 0x9340e282b10896 0x2a428a4635887a 0x2ac2c548af8162 0x13ea457c8af0a16)))) (q (q (q (w 0x186a458c111022a 0x3aa459c59502a6 0xbca45ac0110026 0x22e614988b780be) (w 0x1b2a45dc0b103e5 0x5bc0cf48bd82f2 0x22fe0a988ba833f 0x2306105811304b1)) (q (w 0x230e05a80b90029 0xef2462c05f0345 0x13e07f80fb009e 0x1de15d8077005d) (w 0x3fe17882930c2d 0x69a15dc1bd04c9 0x1ce2463c23103ee 0x232613b8275050e))) (q (q (w 0xbc2465c1d108bd 0x10c439d48cd8526 0x1c761ba871c8e77 0x362467c0e50cc1) (w 0x1a40d448d1816e 0x235603587e291a7 0x113246bc3910915 0x1b0422648d98646)) (q (w 0x10cc163842c91b7 0x11843b18330858f 0x7e00f81628ec7 0x69a0b1c12f0ecd) (w 0x1b5c1324767829a 0x1ecc3b2828e91bb 0x1c0e381831b0642 0x10f424c878f0f05))))) (q (q (q (q (w 0x1aae23186aa8ecb 0x1f5246fc3730989 0x119c3c348e188ce 0x238e20e88468f0f) (w 0x213a472c467092d 0xaac20a48e7886e 0xa3a155c3fd07fe 0xffe226869905c6)) (q (w 0xaaa20ac14907f9 0x129426984d70292 0xaae02f81a48293 0x220c21482f50899) (w 0x151a269c43107d2 0x11b436044d78236 0x220e1f488188d33 0x125a474c09d03ad))) (q (q (w 0x10c422648eb88d6 0x23be457854691db 0x10b21ffc34107fd 0x1ea2478c1850322) (w 0x1ea6226844f087e 0x1ea4430c31b10c1 0x23d6026808491e7 0x113447bc78f10a5)) (q (w 0x239415e878291f3 0x214a47dc67f05ae 0xc8436c48fd8d6a 0x1e3c0c3885291ff) (w 0xce4232490191da 0x113a481c47b08fe 0x1262482c4190642 0x23fc3c249078df6)))) (q (q (q (w 0x106c1c9848c8f0b 0x4342a348ff843a 0x962485c52d1213 0x17142cb890d841a) (w 0x244600c80da921f 0x1ac2489c1730351 0x72c35b4915829a 0x165c2a9820d0e96)) (q (w 0x1ac33246b78b8a 0x1adc07380e50796 0x18a235bc34f0c52 0x1adc489491786d6) (w 0x1b22489c13f020e 0x17142cb89198366 0x244c1e7891b8c52 0x1b242cb4913820e))) (q (q (w 0x18a40d7891d8b8a 0x79a489c1071226 0xb4c22784110746 0xf441ea83010616) (w 0xb4e2f286150c52 0x2272227c17d0f55 0x8431347ab830a 0x199407387aa923f)) (q (w 0x245c1698697123e 0x41c09f891305a7 0x245e42883d09227 0x22ea489c9130a05) (w 0x1aea490c1ab029a 0x1adc4904923840a 0x154c491891b0afe 0x4fc2e282050b2e)))))) (q (q (q (q (q (w 0x1ade2818913020e 0x231a48dc62f079d 0x81435d8173048a 0x4fc10281071236) (w 0x22740c481029237 0x246c2e24921848a 0x1ade28189130d6e 0x8341ea8301071d)) (q (w 0x19ba1c7c36b0b2e 0xe3c31442d585aa 0x19be1b58916871f 0x8d2353c14d0d4d) (w 0x245e0ca89138316 0x8d435082c90795 0x744354491b8306 0x41c3378628924b))) (q (q (w 0x1ade35b812d124f 0x1832494c2450465 0x9b41ab46b78d6e 0x6ac1e7492b84d2) (w 0x6bc029814d033a 0x6cc3b983ce833b 0x6d412e41ab835e 0x12ec11e41b58412)) (q (w 0x12b62568294847b 0x12ee1e8839906a5 0x6ac103823d04b5 0x18540e5822f0e96) (w 0x165c0da800d0aca 0x18b60d9862c8357 0x188c496c17f079e 0x6ac118816f125f)))) (q (q (q (w 0x39c07280f50cca 0x4b428180ed020e 0x1d9c0fa40f58aa6 0x96c0d781b30afe) (w 0x72c05882350472 0x6ac0b7892c8357 0x4b428181070c46 0x3d42cb89290aa6)) (q (w 0x122c066892081eb 0x28449040cd843a 0x33649480cd114a 0x1a5c073891f0cc9) (w 0x1adc07a80cd043a 0x36c2348090819b 0x10e421640f58916 0x10e614986308357))) (q (q (w 0xd5c14782cf0939 0xf3c14882b502a2 0xe423484b105fe 0x7640a680110066) (w 0x8ac0fa889b01d2 0xad60e5822f0132 0x3c40f2816905a9 0x8e4077825b04b2)) (q (w 0x38431187c701df 0x14dc2b286150bca 0xd94245848d056a 0xf44180836306d2) (w 0xd3c42883cb07a6 0x165c05885650c2a 0x120401180f482d3 0x79622a840b081e))))) (q (q (q (q (w 0x8c415ac18d11e5 0x1adc083816885ab 0x195c30e44b1819a 0x5cc0c583cf02a6) (w 0x9640d782390462 0x1d2c0e588bb04ba 0x41c25882050b2e 0x1a7c11844b18d6e)) (q (w 0x12c625885528c63 0x13c22f7c4170bdd 0x63432b469f906a 0x54c30e4767832a) (w 0xa40bf81e5079e 0x7d43328235029a 0x72c0ea848b01de 0x246c1b1836906ca))) (q (q (w 0x188c31383d10d52 0x17941a780e307a6 0x2c429b85650c2a 0x1a7435441e590a2) (w 0x41c09f81e5040a 0x1adc06684b10b2e 0x1a7642883d28963 0x1992258c4b10aa5)) (q (w 0x7fc11880b7007e 0x71c47947c78d2e 0xcd41b480ee9237 0xb5442883d307a2) (w 0x2dc11686650022 0x1a5c08381ff0f8e 0x159430a85e5043a 0x38609f80e10a6e)))) (q (q (q (w 0x384077c1d10c4d 0x8b60bc81aa81c3 0x38416ac9250c4d 0x171435b80cd0962) (w 0x38603581ac819b 0xcd611b8915034d 0x2042066c0cd0c19 0x4bc49344b1843e)) (q (w 0xdac28044b18962 0x12c406646b787a2 0x74430440cd8c1a 0x171449785028963) (w 0x3e407b823502de 0x7c23e3c0cd027e 0xf020f8c0b1041a 0x154c06687c7025a))) (q (q (w 0x3e407b82328f8f 0xb4e16985029023 0x3343e3812f0781 0xd0415e8394819b) (w 0x1e3215ec48b0912 0xadc438448982e6 0x1e361a783ca856f 0x142e35e85670a15)) (q (w 0x159e35e86e50a1d 0xd3c45780ad0a0d 0x3dc47281d88d7b 0x8f2372c24901ca) (w 0x20543a581e30412 0x5e4233861e8f8f 0x1c8c04146538ca6 0xe84067819110e3))))))) (q (q (q (q (q (q (w 0x19fc4278063006a 0x76409f80e911ca 0x41c11580990dca 0x62c24c4915819a) (w 0x24543298234923f 0x24861b180cd048e 0x119c16b84011019 0xa4428487170a9e)) (q (w 0x1ecc18782a505fe 0x344004801100c6 0x4fc44d83930716 0x264372891501d2) (w 0x334083822f0456 0x8be233870a8457 0x213a200c18b120d 0x8d2404c8e51012))) (q (q (w 0x91c06681070802 0x8ae490822b019a 0x8d427d816f0c59 0x334124812d0dca) (w 0x18b633f86088803 0xe2c30482471011 0x10043a582050c5a 0x8ac2a485b90b1a)) (q (w 0x8ae06683cf0396 0x2044200c91f0461 0x8c2406c2490c5b 0x8ac48ac2470ca6) (w 0x1eac3e2422b819a 0xe8407b848f07a6 0x122c124810709de 0x187c3d684d08f57)))) (q (q (q (w 0xd8c10e87aa89a3 0x8ac0e880cd0c12 0x24861d084ee8f57 0x924083892787a2) (w 0x8ac06687ab0962 0x8ae06682490c5a 0x5e421b889b0859 0x24b621e844c8f57)) (q (w 0x4fc0668317038e 0x91c340422b8456 0x1e0c3b5828e925f 0x122c246846d083a) (w 0x23ce03e88f29263 0x8d2499c2050c5d 0x1540d986e50a46 0x7442ff49358492))) (q (q (w 0x4b427c8603126a 0xf243014935879e 0x24e63d585fc926f 0x24dc1e4893b848e) (w 0x8ac2db8547126a 0x8ac30149358792 0x1cac33f422b8792 0xf241d385ff126f)) (q (w 0x24d448a822a927b 0x158c3e385008457 0x1b2a3e3c1f10c26 0x10c424a84550a46) (w 0x1bd42c985910366 0xf3c08387c709e2 0x148e12480ed0396 0xca4184830b0959))))) (q (q (q (q (w 0xd541ea815102a6 0xdac05881f506a6 0x16c42e184f50b06 0xbac08385230b76) (w 0x13b2256c1cb079e 0x14fc29d85511232 0x334083812d095a 0x15d2256c3cf0456)) (q (w 0x103c17d829d0e4e 0x7d40a688b307d2 0x7c431285e30c42 0x52a0f8c1cb0162) (w 0x1422108c2130422 0xf240f882fb8cf6 0x148e1b5871883e3 0x7c42d8c5c30a52))) (q (q (w 0x1544291852083e3 0xf3c08384ad03e2 0x10c431041f18456 0x1bd621884fc895b) (w 0x10b2393c82d0c3d 0x74439349358592 0x7c611580cd03e2 0x24fe10683170ed1)) (q (w 0x18844a0c1c711d9 0x14d41d383d30602 0x1c6421885309287 0x24fc284494586d6) (w 0x14264a1836b128a 0x41c406813f0b62 0x16c60f880cd0456 0x24d249fc247112d)))) (q (q (q (w 0x91c3d541838306 0x250e12387c8926b 0x14c24a2c6250c42 0x251e49a836b0e32) (w 0x25124a4c3171281 0x16c44068107128e 0x7c6066822b03e2 0x6bc40188ed0c0d)) (q (w 0x16e4083867d04ba 0x198c258862c8b63 0x12c449a86068963 0xf3c06681f10b62) (w 0x246427c41f18456 0x200e2db81070b63 0x162c40189490bf9 0x8ac0f886030c02))) (q (q (w 0x18b2115c3c9079e 0x4fc12485ff03a2 0x8ac1e481f10c06 0x96c02388648c5b) (w 0x1a04031823901e2 0x2cc1e986610602 0xe9c08380c9016e 0x151c096852d01c6)) (q (w 0x14c0d240478792 0x5bc0c283bf0df2 0x53424c864308d6 0x91c49f8891019e) (w 0x74402381ff0dda 0x8ac316812d0bfe 0x7c42fc85b70c06 0x1ee2023c3c9079e)))))) (q (q (q (q (q (w 0x91c3af40f18316 0x8ae02383ca83e3 0x91c489462d869e 0x1cae1d0872a8df3) (w 0x1ea23afc30111d9 0x1f540c2846d11ee 0x1ee612386f9046a 0x13da277c24709dd)) (q (w 0x13ea401c5f51232 0x104438a480d8c5e 0x74437c882e8e2b 0x219612386f98466) (w 0xc0430687430bed 0x115c11881850f52 0x6c1b0833f08e6 0x36c160802f001a))) (q (q (w 0xe1424586591036 0x2e4332433f8796 0x39407983cb067e 0x41c09f824501ce) (w 0x11a400888f28173 0x1fc40ec80e901ea 0x3ce245812d0462 0x1bc1b082b70545)) (q (w 0x624074800b0ad2 0x4b4079803f030a 0x196420b8659070a 0x23c1a580a480df) (w 0x36c03f844c811f 0x23c037818d032a 0x1be09683850916 0x122c0ec84691235)))) (q (q (q (w 0x1a040c6887081e7 0x44024803901e6 0x1bc05a80c901d2 0x1261c2812d020e) (w 0x226c0ec8455085d 0x1132037c2310fe2 0x2d406d807f00fa 0x1a840ca804101d2)) (q (w 0x4b4047817900de 0x1bc024860680df 0xf2c42883850916 0x11c1e780b9025a) (w 0x6cc36985ee8093 0x206c2c485b509ee 0x230c35f836080df 0xa34142847308ae))) (q (q (w 0x10742268301064a 0xe141e7881b00de 0xe1432c848b0796 0x6140bb818b0796) (w 0x11c12282350466 0x242037c13f0092 0x41c391407d8696 0x214430681c7089a)) (q (w 0x1240378917025a 0x16d431784f68093 0x1fe317850280df 0x1fc047c83509e9) (w 0xb84192407f879e 0xa0205ac78f089a 0x18bc26682d10b76 0xaa419b837905de))))) (q (q (q (q (w 0xc1c3a285d704d2 0x1bc03f85030aa6 0x1fe1e7881b08ee 0x31c03f880d0b71) (w 0xf3c3168047020e 0x3a203fc049040a 0x32604180b98072 0x11340c581970fe2)) (q (w 0xf4c11c81af0602 0x3ce2e2825904ba 0x9741e981af0f89 0x540bb804481eb) (w 0xd840138275013a 0xbbc17882c30522 0x57c180807b00f2 0x245c0e38657089a))) (q (q (w 0x1e648b80f4804f 0x9a03dc10701e6 0x3cc354807b104a 0x41c30188510bee) (w 0x1fc096860d079e 0x81406880cb019e 0x9e31680470092 0xd82024c2391029)) (q (w 0x200c2da407b8546 0x2464281407f8b12 0x41c2e286290b2e 0x8ec1818648813b) (w 0x1c741e983d10362 0x14dc106825d121e 0x18542b286290b2e 0x21442fb85c50bca)))) (q (q (q (w 0x274096860d0197 0xf3c0238107004e 0x17c447385f2804f 0x1bd4427409d8492) (w 0x34641a80cf89fe 0x3ce124891f0469 0x126407986e5112d 0x92404e80d10742)) (q (w 0x9c0238107027e 0x19543558494813b 0xf4c18084fd0dea 0x1a7c41a8501041a) (w 0xf3c03f808f0492 0x6cc36484ac811f 0x3ce1d084990dea 0x126407984310b21))) (q (q (w 0xc1c1cd40f38742 0x1fc04780f309ea 0x41c09f881b0492 0x2464300407f879e) (w 0x11c04e807e811f 0x3dc3dc407f804e 0x9242e8843d0932 0x276013807f027e)) (q (w 0x13ec04e89190c15 0x41c03f85b90b1a 0xc6c1df407f879e 0xc0c46f409d889a) (w 0xeb41d584c481e7 0xf4c07983d081eb 0x13bc1a3809c81e7 0x1b3204ec7d5087a))))))))) (q (q (q (q (q (q (q (q (w 0x23b424c84950636 0x71c04e415f8862 0x5140a181a4813b 0x76611d84a4828b) (w 0x4b404ec2470139 0x582013c02700fe 0xe141bf80a11222 0x1fe10e80bb0402)) (q (w 0xe1409f848b114a 0x87402383cb111e 0x9c44984281804e 0x1fc124833306c2) (w 0xe1405d813f03a2 0x11c14083cb111e 0x1fe013821d0d2e 0xa06202833306c1))) (q (q (w 0x36c014816106fe 0x744245820100fa 0x223c1c280bb0cb2 0x1a5c03f812d0456) (w 0x3ca03fc027043a 0x97410984a50e3a 0x223a079c25b0476 0x3be12e820501de)) (q (w 0x84e32186a70dd9 0xf3c07781b30a05 0xaa6072801481df 0x8142f981d1111d) (w 0xf3c27b81b304ba 0x20bc18386f4856f 0x81444781d107a6 0x2ec10942d184ba)))) (q (q (q (w 0xb440d984fe8427 0xf3c40d82b70426 0x3bc25882491242 0x4fc03f8027020e) (w 0x170203fc0470456 0xe8424c893f03a2 0xc1c2e2865d07a6 0x1fc2dc85b509ea)) (q (w 0x9c0238107027e 0x223c11c879c80ff 0x17c31381d10426 0x84a077c5f70aa6) (w 0x6bc0af42b7848e 0x1774308861f01e6 0x3ce12385330ac2 0xadc07983a109dd))) (q (q (w 0x27407740f380be 0x8ac1e78047020e 0x57e03f812d004e 0x16fc18081af0edd) (w 0x1bb40a683d30346 0x14a441283a70b82 0x1fc096815f0b72 0x9c1e7822b0176)) (q (w 0x16bc013c107008e 0x16a444185aa808f 0x154279407f8b4e 0x54c03f415f879e) (w 0x160427981b30346 0x11c03fc3cf02be 0x11e013853d004e 0x57e18b84310af9))))) (q (q (q (q (w 0x1ba2115c3170ca9 0x206424385a707ca 0xd8c2d484671106 0x160429387190b56) (w 0xb462d785a3079e 0x9c0838047025a 0x3d420b88ac808f 0x54c10284a50b4e)) (q (w 0x155c0d1825d029e 0x185a0a7c5a50b36 0xc962ed861f0e06 0x13ca199c1af0f81) (w 0x41c2c085ad1232 0xcde0138047079e 0x168c2d685230a4d 0x22c272433f8b42))) (q (q (w 0xcdc096833e86f3 0x16640138107008e 0x1e0c3be4047804e 0xe4c1c5870b04ee) (w 0x16a42d584670cfe 0x11c09f821d0b5e 0xb1c3d94337804e 0x1c2c4048277030e)) (q (w 0x16ac33f84670716 0xcfe10e85af0b52 0x68c11d8167042d 0xf2a10bc25b04ba) (w 0x9c19b812d067e 0x9dc3854047808e 0x19fc23388fb0716 0xe842188498866f)))) (q (q (q (w 0x16a41d0877c867f 0x41c2d7813f07a2 0x4b438c8526827f 0x41c2d6836b027e) (w 0x11e02380270b42 0x16a209fc431120d 0xeae226837f8862 0x11e01380470b45)) (q (w 0x11e21d6c8ed0be1 0x1fe2217c3f507e6 0x10c421688ed0f1e 0xc1c1cd883488e7) (w 0x41c2cf84f30737 0x80223cc3c91036 0x68c12e814d040a 0x9c23c83ce8963))) (q (q (w 0x11e601385a3008e 0x97412d81e3029d 0x6bc47685ae829f 0xf4c180814f09cb) (w 0x53c2728216829f 0x16942ab80c708ee 0xed20a7c3d30602 0x6bc12e825b03c6)) (q (w 0xdcc26285af11da 0xc0c182814f0b5a 0xf4c1e885a90602 0x167c293805f1092) (w 0x53e2ab859b0b4a 0x53a181c8ed0b21 0xf2401383cf020e 0x168c23c812d008e)))))) (q (q (q (q (q (w 0x1664013853d004e 0x1a041f84027804e 0x11e0e880210ec6 0x175430a88fb0c21) (w 0x8140f18239047a 0x18bc12d814302ce 0x6cc076811b0346 0x92419b416780aa)) (q (w 0xc16124850283c7 0x59c18280cf0a05 0x46c12d40cf879e 0x247431441678366) (w 0x19ec09f8590860b 0x68c0f687c6827f 0x4fc02a81b30236 0x46c182824904ba))) (q (q (w 0x6cc40381b301da 0x1bd4370413f8236 0xdac10685030492 0x4fc27c84f10a02) (w 0x24cc08d82d2827f 0x11c39341ed8236 0x92412e82050d2e 0x6cc09f811b03da)) (q (w 0x1a5c02341ed879e 0x9242ff825d040a 0x46c0d981ed0c06 0x13fa0f6c3cf027e) (w 0x140c12484fd0f92 0xf3c067813f03da 0x4fe08d862e819f 0x3d4261836507a1)))) (q (q (q (w 0x12940a583090616 0x8ec104807180e2 0xd5a07ac8150c5e 0x12a4195827f052a) (w 0x5c425984bf093e 0x8d43f880e90066 0x54449581a102de 0x81c0d1814302a6)) (q (w 0x1540d980b10412 0x155410b85248067 0xca0a8c11b0b1e 0x15409f81510092) (w 0x46c1e780c70366 0x13f2019c477019e 0x33c0198503126a 0x81449e86028067))) (q (q (w 0xcc27c852d0c5e 0xce067811b079e 0x14ac2c481b301e9 0x156c2f6881b09ee) (w 0x12608d85e90b8e 0x184c2b180710a69 0x83410482070bc2 0x1540d9811b027e)) (q (w 0x13aa038c11b011e 0x1c427c85010a46 0xf3c024803305f6 0x85a019c0cf0236) (w 0x11c2b085330c22 0x7ac06381670472 0x46c1e780550366 0x12610e869708ee))))) (q (q (q (q (w 0x46c29a89470a6d 0x184c2b1821680e3 0x1c41d383d106d6 0x1540d981eb018e) (w 0x18ba038c11b079e 0xdcc18484c30422 0xe9c1e883d306ea 0x17ec2ae86010a5a)) (q (w 0xf3c02480710b96 0x1f7c46540498236 0x140c038c4670cfe 0x1adc10e869709fe) (w 0x12427c84eb074e 0xce06780330236 0x1a2c31183170fa5 0x23e078893e8093))) (q (q (w 0x33e13b82710811 0x3c6472808f0931 0x3d644181790f75 0x4fe30a81e30c21) (w 0x5c618b81c711e9 0x4fc0a441a180a6 0x6c40a381dd040a 0x54c0d181f51176)) (q (w 0x924473413f88ee 0x165c2c885930293 0x4fe0d0813f03bb 0x4fe09f80b103b9) (w 0x3d630c80f50c3d 0x20720eec24911c2 0x1220f1c3d10732 0x4fe1e7813f03ba)))) (q (q (q (w 0x180c2fe81490bfd 0xe2c404413f827e 0x5a40f241498cfe 0x72c48a81698236) (w 0x2c445d81f5040a 0x187c0af861883bb 0x96c10282390292 0x52608d804904ba)) (q (w 0xf3c0ee819d02a6 0x165c49a859082bf 0x81445f415f82be 0x1261e781690092) (w 0x5240d789350649 0xf3c02481dd02a6 0x1260198027027e 0x5440d783030b2d))) (q (q (w 0x14941d383d30602 0xf3c063815f0092 0xcc09f84770236 0x24ec3014049804e) (w 0xcc013813f0092 0x4fe08d825c8093 0x1e140d788b30345 0x924256831711da)) (q (w 0x5262f186210c52 0x5240a8c36b03c5 0x52608d83cf0342 0x9242c8833f0e65) (w 0x9c0a4867b0b2e 0x23b20a4c0490066 0x6bc30185fd062e 0x19e408d815f84ba))))))) (q (q (q (q (q (q (w 0x52602480330292 0x46c1c7811b0a11 0x5a433c815e82d3 0xcc08d80490292) (w 0xfc43b140498796 0x11a0a4c1d10042 0x8743138697048a 0x1ecc187808082bf)) (q (w 0xa405b80dd009a 0x5dc44e4169843a 0x340b4419d81ce 0x1a5c12484d100ce) (w 0x57c1248337043a 0x1b74023415f843a 0x1c8c04240478236 0x189c023c047035e))) (q (q (w 0x46c0748063006a 0xb54238821d0d2e 0x9c019804902be 0x1c449a861e82d3) (w 0x87434b815f02d2 0x1c60248033004e 0x2dc033815b106d 0x39c467415f8052)) (q (w 0x9bc12287c882d3 0x7443b183f102be 0x189c0afc0e501ce 0x68412488948343) (w 0x744494415f82be 0x1be20d0c15f0c4e 0x57e0af81a10492 0x1f5a0d0c0091131)))) (q (q (q (w 0x74449741dd862e 0x11e08d804683c7 0x79610286b50c85 0x3a40318035008d) (w 0xfc0f240478d2e 0x58420187cc83cb 0x79407480b30f7a 0x11c431380471126)) (q (w 0x57c04e81a10236 0x9c019804900e2 0x13643378660808f 0xd1404841e58d2e) (w 0x2dc3a380dd01aa 0x1c8c17f40918052 0x8dc1378043080e 0x7443d887630e36))) (q (q (w 0x794031869708e2 0x246313811b0122 0x11c4048820500f1 0x124038815f0236) (w 0x219402380270066 0xf2c0248071008e 0x8d40c480fa8067 0x1fe42264047848a)) (q (w 0x1e8401940498f1e 0x2400580ea8067 0x1e601985ae80e3 0xa1416d80450029) (w 0x3ec08080a1077a 0x2140148185031a 0x1d92022c04d0102 0x1fc45a8251038e))))) (q (q (q (q (w 0x20400e80c48123 0x1e0c3d9802d01ba 0x44335415f8776 0x248c04441e5801a) (w 0x1e0c189802d02be 0x3ec080809f03ca 0x3ee08d8251009a 0x3ea0afc46d0915)) (q (w 0x1e41e5807f0122 0xae203cc033004e 0xbc06f407f8f66 0x1ecc03f828b0142) (w 0xba43f6886c805f 0xb6c01c82a48123 0x1cb410080910ff6 0x1ea42be874f031a))) (q (q (w 0xc34028843f0892 0x8740178289051a 0x1912028c071116a 0xd1c1de40718132) (w 0xe40b880508123 0xcc013807101d6 0x234201cc079043a 0x1ecc03f802f0142)) (q (w 0xb1c2d4402f843a 0xa3418687a9030a 0x4c332402f805e 0xbc028c00d0022) (w 0xc4c0168088805f 0x404050818d051e 0x122c048804d01fa 0x21f400a40718f66)))) (q (q (q (w 0x13a022c04500c6 0xc3c022809f056a 0x14410e8071051a 0xcc0138039005e) (w 0x372017c3cb00f2 0x23fc160872d03f6 0x1234245846d051e 0x1daa01cc21d0f66)) (q (w 0x19aa022c2510776 0x13e00680110026 0x11419b803903f9 0xbc027821d04a2) (w 0xbe03c8033004e 0xcc017811b05a1 0x212449b85aa8073 0xe42d7821d0236))) (q (q (w 0x16b2017c033005e 0x168408d858102a2 0x12ec05384b08073 0x13e1b5811b00aa) (w 0x13cc18b89410b51 0xeaa027c3cf009e 0x6bc0d984f3062e 0xf3c2d785ad009e)) (q (w 0xcc01780390b42 0x129c33f402f8796 0xe612388e68067 0xf242f885f70be6) (w 0x1b4c345404f805e 0xfb432986ca80a3 0x15633f861f082e 0x196402a80510b2d)))))) (q (q (q (q (q (w 0xe1408d825d040a 0x1a2a028c3cf00be 0x10d4311406381e2 0x18e031844b01e2) (w 0x1cbc20884af0829 0x96410282070cb2 0x1a940d2407182a6 0x18740a9807983de)) (q (w 0x165c31386230fb2 0xc9203fc239079e 0xe8442780d10862 0x1e40a9806301ea) (w 0x18e1e7805f0236 0x1fc03188e10b25 0x17c1c2823904aa 0x1872031c3cf035e))) (q (q (w 0x189c31187d900e2 0xe142cb85650c2a 0x15432c4071879e 0x18c038879d070a) (w 0x13c017811b00a2 0xd2c1408160809f 0x37406c801903a2 0x7fc34b86590916)) (q (w 0x13c05d821d0402 0x660178027070a 0x12643cf88b31189 0x17d42f18239095a) (w 0x188431483cf0792 0x96c00c802f0c4a 0x92442940278236 0x1404476878f013a)))) (q (q (q (w 0x9c0d781b3095a 0x178c1e786290c42 0x46c25840278032 0x18a415b8624809f) (w 0x642fa805f004e 0x6601783c9079e 0x23f2013c20d027d 0xeb427b83210862)) (q (w 0x17dc01381af0366 0x172408d820d0be2 0x17dc4a185f2804f 0x9c2c483c90be2) (w 0x250427840278792 0x16443a18301060e 0x46c12e820d0b2e 0x11ea028c3cf00be))) (q (q (w 0x7a402ac7430e2a 0x32c30a80ed047a 0x17c23b83c90236 0x1bd4076809c80c7) (w 0x118c0f48495047a 0x18c02a823907ea 0x9540d9805f0236 0x9c02881af0362)) (q (w 0x51400c83cf005e 0xbc00c802700be 0x9dc3df4051879e 0x1e3c18d885300ab) (w 0x1c608d890c80c7 0x10c4476824900c5 0x13c42cb8591013a 0x1c412d81af0366))))) (q (q (q (q (w 0x641e4811b00a2 0x189a028c3cf005e 0x8e4031c213112a 0x1c61e7805f08ee) (w 0x13fa03cc3c901dd 0x92407982b702ce 0x144038806300f2 0x6423b802700be)) (q (w 0x66017811b079e 0x9e21b8251109d 0x53c2d685ab0b5e 0xf3c1e4811b0b52) (w 0x2502028c019005e 0x1efc13b87830642 0x18e21884990776 0xe6c10684f30d6a))) (q (q (w 0x53c2c085af00be 0x46c1e785a90b3e 0x17c02740718792 0x18c279404f8b3e) (w 0x16a411c804f0366 0x154147404f8b5e 0x23b4279878f0636 0x96c0d781b30862)) (q (w 0x16bc2d5834d009e 0x2ec1e4811b029e 0x6402880710b52 0x5200cc3cf005e) (w 0x19a2017c6810e8e 0x13ea027c0e701ca 0xf3c33e862f03ba 0x198c47387c90c0e)))) (q (q (q (w 0x6430386090c1a 0x643068607126a 0xc4c14c40518796 0x108c21384990f06) (w 0x394027876300ce 0x1562e882330462 0x72c2c6867d0e95 0x181c473805503a2)) (q (w 0x17e430686630c12 0x434323852f0796 0x642d1801900a2 0xce1c2803280a3) (w 0xce019867d04b9 0x5e421b82cb0859 0x1eb402ac3c9008a 0xcc086852f0cc6))) (q (q (w 0x181c304860d0b46 0x214a019c01900a2 0x23b43c78051848e 0x18e2e881af0862) (w 0x181c03189430065 0x642d1860d0c12 0x153a019c5530033 0x1b6a031c54d11ce)) (q (w 0x67c1184071841a 0x21ac2a5815300e2 0x18c2a8854f0a9a 0x49409584ea80c7) (w 0x64031853880e3 0xcc29e80190a76 0x1f242a740638032 0x18c29e80190a9a)))))))) (q (q (q (q (q (q (q (w 0xccc2a940638032 0x217a031c01900c6 0x6601980630032 0x10aa019c1950895) (w 0x23a422e4063830e 0x9cc402407988b6 0xb6c24c407f84ee 0x24603187bf0852)) (q (w 0x10a414482d9083d 0x8ca04ec4310f7e 0x72c23087630136 0x43c294824903ea) (w 0x20642e1836b0976 0x2c41a781530b72 0x17042cc85830a7e 0xe601c8598813f))) (q (q (w 0x207c1fe84110455 0xe42e1836b0976 0x1e342e0809f07ca 0x54c29f85b90162) (w 0x27201cc5830b7a 0x212a04ec5c11032 0x68c1fe81af0822 0xf24412809d07ca)) (q (w 0x16f40a980390b6e 0x15ac2df85c50b06 0x71c27a40398032 0x2761808307089a) (w 0x16fa04fc6b10461 0x22f42cc40a78032 0x642e285c107d2 0x1f5a01cc0a70072)))) (q (q (q (w 0x43c29440cb8602 0x17144a1859881a3 0x6401c80a70b82 0xe61d385288033) (w 0x24204ec43d0139 0x23c4174091886e 0x464275408f8486 0x2d427740a7821e)) (q (w 0x1dd409a81c5087a 0x9ba05ac0190b52 0xc0434e40ef882e 0x2d431140f1889a) (w 0x29c3fa84ec816b 0x167c02f853c814f 0x3d6336801881e7 0x12621a80490d41))) (q (q (w 0x4d405a81c504c2 0x3ee00c80f581ea 0x4d412f890108e5 0x3f603f84310d22) (w 0x154c2cf805f05dd 0x1f5c35083010586 0x4d609a81c904ca 0x3c2024c04904c9)) (q (w 0x1240978107086a 0x3ec07e83cf026a 0x640e28019016a 0x3ec05a80fd0c1a) (w 0x4bc13240498032 0x15d434a40f18482 0x5e421a87bb1136 0x3c43e5821f047e))))) (q (q (q (q (w 0x12400c80b5038a 0x12410c80f48093 0x71447640498032 0x12541a386c1016b) (w 0x1fc218824d0932 0x16a402480190b5e 0x3c6097877480ff 0x216c21e82050dc1)) (q (w 0x90c310836b038a 0x3c412187ab0c6a 0x90c49c801900fe 0x1fc07880490792) (w 0x11ac46d40f18032 0x71404787d5087a 0x90c31a80f10ba2 0x23e024801900fe))) (q (q (w 0x3363ba80cd0c05 0x1fc04780490792 0x8fc3c5407f8032 0x3c61d38520811f) (w 0x1fc00c82190561 0x8cc34080e880ff 0xf2406685ae81eb 0x66024807f0032)) (q (w 0x143a024c2bd092d 0x141a03fc11b022a 0x12ea066c11b0252 0x16dc07dc0ab06da) (w 0x6429f850f00fe 0x3f61e483cd0336 0x1e2a094c21b0561 0x93c49341358262)))) (q (q (q (w 0xf340cd801910de 0x13a209fc3c90252 0x51608c81150386 0x51429e889f0a99) (w 0x41c13282630436 0x66c00c824f027e 0x1c6429a413f879a 0x53e38c852c828b)) (q (w 0x14320a8c4110ca9 0xf34437814f01f6 0x98c0e1813a829f 0x74449f413b84c2) (w 0x227c0a286e10c3e 0x53c121813b040a 0x4fc09483cd10de 0xf340cd80190792))) (q (q (w 0x141c07886f2828b 0x66c00c81450a8e 0x3c61e6813f0792 0x51608a810f0a09) (w 0x514283811f0a41 0x6409f80f1023f 0x1a3a078c3cd0336 0x3c407e413f820e)) (q (w 0x144c1bb85f481e3 0x516256872481fb 0xddc28c873b09d1 0x15bc1808307028a) (w 0x64493884501fa 0x4a412683cd0336 0xf340cd8019023e 0x10f40e286c68253)))))) (q (q (q (q (q (w 0xf341278045026a 0x5161bb85ac808b 0x13a2022c0450251 0x3f4183850106ee) (w 0x16fa07ec3d107a6 0x2741e983a10efa 0xf340cd801900fe 0x3c4022853f0b6a)) (q (w 0x1fc04e856e8253 0x14a41e6819b0032 0x11429f85b50252 0xddc314404581e2) (w 0x514286409d8a3e 0x4a643b83d481e3 0x51628f836d0c05 0x32204ec09d0251))) (q (q (w 0x65c0d087f10062 0x1e4422689170316 0x11c41e981c90602 0x66c00c809d026a) (w 0x223410d85af079a 0x180c05584ba8063 0xf242a9886f0a3e 0x64446821b0062)) (q (w 0xc609f83cd0336 0x2760ca84710e99 0x2ae018824b031a 0x64055824b023d) (w 0xc601883cd0336 0x2ae08c81270a0d 0x2ac276811509d1 0x11401885c48157)))) (q (q (q (w 0x11611f87c88063 0xef2064c2530061 0x4c43f4411985c2 0x17cc18384fe824f) (w 0x1cb40ed81fc8253 0x7140198264826b 0x4fe125868e8067 0x1af200bc01700ed)) (q (w 0x25c445407783d6 0x1560ce8054829f 0x79a0b3c28b11c5 0xa0c0b34171885e) (w 0x67e087856e82cf 0x116a0d1c28b10ad 0xdc428c41b184ea 0x61413241c38bfa))) (q (q (w 0x776121864303b7 0x19da0f2c1cf0029 0x42429741e78496 0x7a612586848213) (w 0x22aa099c13301d1 0x74c45541ed839e 0x1fc066853e83df 0x81e0b086ec83fb)) (q (w 0x14fa0b0c1610f79 0xcb422f40d181a2 0x49408d85208413 0x132a068c0d10423) (w 0xa3a109c6670236 0x10d43fb42178ec2 0x8ae41e85b4843f 0xb2a125c09910fd))))) (q (q (q (q (w 0x135c2db424f85ee 0x97e1e183bc84ab 0x1c4294812309e9 0x48e0aa88d480e3) (w 0x1182104c46b0411 0x23ba131c1d3065e 0x142c12e407780ee 0xa06110848a84ff)) (q (w 0x1f8214cc2210919 0x4c3fe417d82fa 0x35a152c27704ea 0x10c43df42b5814a) (w 0xae62b38582856f 0xb1e08b810d09d5 0x152208cc1a30231 0x2ae05585171162))) (q (q (w 0xb46303811b0b7d 0x13da169c1130a2d 0x4ae2f585b50256 0xb562a6810d0a61) (w 0xba6144828b0779 0x1e7c1f482e304bd 0xbde170875884bf 0xbda17dc2e10fe5)) (q (w 0xef4181c2db11e2 0xc1e0f483ce860b 0x1ee005809700f5 0x1c32184c2fb0779) (w 0x72409884510f6a 0x72617282e305c2 0x1d4c03dc07b03ad 0xb9619e834708be)))) (q (q (q (w 0x13da185c0970ded 0xc362da8545022e 0x16e4297810d0a91 0x10c43c740d181a2) (w 0xb8c3cb83be861f 0x131a189c79f07d2 0x1074338431b8512 0xaec0554325890e)) (q (w 0x71418742bb820e 0x86443943338f06 0xcfe1068768866f 0xd1618d831305f5) (w 0xef21a1c3430776 0xa1e1428287078a 0xd3629b810d0b89 0x1b0a1b9c3c50781))) (q (q (w 0x5cc11a405980b2 0x3e607b80f906eb 0x9fa1bbc44f09bd 0x9141ba427f835e) (w 0x56c05f86ec86eb 0x1f4401f82a8817f 0x46c2a643858c86 0xba4184438f8b7e)) (q (w 0x39607283f08613 0xe6614f8159081d 0xaa622782a906ed 0x892072c0e701c9) (w 0x8e441440e7825e 0x1a0a1bbc259035e 0x87a1cdc2e305b6 0x87e31183c504be))))))) (q (q (q (q (q (q (w 0x154c28f850b0da9 0x117c0e585c50b2e 0xbec1de833d068e 0x97c174821f0032) (w 0x107a1d5c623078a 0x4c411a81190846 0xef41e184bd01ee 0xeac12082fb0032)) (q (w 0xba410f85af06e6 0x46631183c504be 0x87e19e83471195 0x464311825f0612) (w 0x11a08cc5af078a 0x117c0ea80f91062 0xef419e8349068e 0xa02023c17f0736))) (q (q (w 0x8b41c140f9868e 0x334380422d8fba 0x18342cb851f035e 0x3e41de82f70b8a) (w 0xdcc0238019045a 0x4641e285af05d2 0xe0c17240478c46 0x97c1748119077a)) (q (w 0x8b602383c50c46 0x6fc2798059079d 0x10b40b782f70392 0x160411682e305b6) (w 0x4641b9859f0b4e 0x11c31183c504be 0x1e8c07b813e80b3 0x188c1b9804700b2)))) (q (q (q (w 0xb2c478874c808f 0x7e41b082a30012 0xcf41a3848b08be 0xe8421a8303077a) (w 0xe0a02cc5a305d2 0x14f408d80590606 0x11c311825f0232 0x1662cc83c50b46)) (q (w 0xf1402c821f0609 0xc1a02cc0470c46 0x3de10d85a30192 0x3dc0e88241005d) (w 0x11c02c821b03de 0xbe1b98119078a 0x168c29381250e55 0x1661a2802e808f))) (q (q (w 0xcf4104834100f5 0xc6c1898059077e 0x1662d483c5005e 0x46c03dc6bb061d) (w 0x83402c87830a7a 0x16042d4802f0b32 0x3de1e285a30b5a 0xbc07b833300b1)) (q (w 0x1ad442740598b52 0x49433f82050862 0x16642d18527008e 0x1e0c1c1865e808f) (w 0x119c02380f78776 0xf142d480590c6a 0xb8c3b44047805e 0x67a02cc20d05c2))))) (q (q (q (q (w 0x8e43ea41198602 0xefc1a3812584b2 0x16fc310820d00b2 0x16441e2802f01a2) (w 0xbc1e2831280b3 0x148409084ec827f 0x14420f41c9858e 0x146017831b0862)) (q (w 0x11a116c37704b9 0xf1402c813f00a2 0xe6420c88a080a3 0x16612482a902b2) (w 0x6bc0d9890509f9 0xf3c00c850b04ba 0x1e0c36f805980b2 0x11c028802f076e))) (q (q (w 0x14640a986ac827f 0x142c2c8854d0c2e 0x16409f83cf0032 0x1440238783076e) (w 0x1942444059805e 0x1522032c2490552 0x6409fc0cd05a6 0xedc02c881f00ca)) (q (w 0x1660178051008e 0xc3a032c4310d05 0x19400c813f04fe 0xeec02c87ad0596) (w 0x11c1248783076e 0x16fa02cc02f00a2 0x11c028805900aa 0x1d6c3ed4051805e)))) (q (q (q (w 0xcbc22b80558486 0x19607e860680b3 0xf1412182250275 0x3f6017804700a2) (w 0x6412181bf1055 0xbc023805101fa 0x4c403240fd878a 0xf141d084bd020e)) (q (w 0x11c028824301fa 0x79c00c4065805e 0x14407e8065025e 0xccc07e4065878a) (w 0x146017805100ca 0x202a032c34101f1 0xf142338065048e 0x213c0c8882880cb))) (q (q (w 0x19400c824702e6 0xbc0288047078a 0x3dc01780510c6a 0x11e017805108ce) (w 0xfe3e8803f0c85 0x24bc11381ef0029 0x85c05f81bb0032 0xf1410f81d105ee)) (q (w 0xf1418d83bf05c2 0x11c2d4821f005e 0x8400c822680a3 0xedc1248385109a) (w 0xbc2d481d100a2 0x46420f4051808e 0xc4c293853d0862 0x168c028802f0636)))))) (q (q (q (q (w 0x11641b04065878a 0x85428680bb111e 0xd0c15987bf040a 0x11c017843100f6) (w 0x168c29e811b0b5a 0x1941dd8783078a 0x196028802f0b32 0x1940178943008d)) (q (w 0x3c439e405180a2 0xc41e783370a1a 0xf142d1853d04a6 0xe840238051005e) (w 0x101c1cb836080cb 0x98c3de821904de 0x15402c81ed017a 0x87c0e8880b0636))) (q (q (w 0x20440ee40558486 0xbc02883c500aa 0x114023806503a2 0x146023805100ca) (w 0x168c29380cb033d 0xbc0288027078a 0x84441a84f30a7a 0x16a401383c50b46)) (q (w 0x1441d0859f0b32 0x78c1f84027805e 0x232c1978711017e 0x250c137405588ce) (w 0x9a02ac71100aa 0x11c02880550c6a 0x10a42ed4027805e 0x9cc143845b091e)))) (q (q (q (w 0x9e013827704ea 0xbe0b38191102d 0x14ea023c2770361 0xe32028c8af00ee) (w 0x10d43df405584ee 0x154017867080b3 0x119c02383af0e16 0xbc1c08324805f)) (q (w 0x150a017c467008e 0x110c3df40658e96 0x7c0d440778632 0x1ee0ba801f834e) (w 0x112c18a83ed00ed 0x17f205dc44d0cae 0x90c3dd40bd81fe 0x20c026813c817f))) (q (q (w 0x32e08d854e8107 0x30e004800f0185 0x1cda041c083010d 0x4542a740f188da) (w 0x4dc1c483e281ef 0x3f61b8870481f3 0x14ca07fc2d9049d 0xf4c42983a70492)) (w 0x25042ef83010642 0x3ec28d41198862 0x18241e480190bfe 0x237))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(11,14026924169),(12,15033811097),(15,1035927981665935530),(16,1094477526137757831),(19,133605495595214),(23,1139547611231690973),(24,100611824025647),(25,15570837664),(27,66497229585940075653529739),(28,864776896872423488),(29,96768768655499),(31,1094478076094898315),(34,1094503915020837047),(35,16376553667),(36,626472924513693461712236642456),(39,8264983604474263158880),(40,117659959230487),(42,124809670983889),(44,129207784554700),(49,129758144512189),(50,878249759851601970),(55,62266763908438938018504736),(56,864776900026572833),(57,103366643802259),(59,8671019177616581730510),(60,1099011914909302966),(61,1058472368484516015),(62,134702188167317),(63,864774697848676383),(65,554660008826812765283393061000),(70,65289816507427531120648328),(71,106115422748817),(72,139103993348302),(78,9298010290246680059936),(79,6936818038307289350166),(83,85771571437601),(85,123155504037921),(90,139103993200833),(92,85772310036623),(93,9187568549575324868784),(94,8634112172063478898702),(95,9335142478522279706794),(97,117657945956491),(100,106115153797167),(101,133047417053217),(102,83569393803297),(103,15571148995),(104,123158188490785),(112,932341341542989959),(114,1022419930287661190),(115,9150454357005060808861),(119,136904903041251),(120,1139547610426310869),(121,113262180294671),(122,846779546229506194),(123,133047416791065),(124,68010194857576208979402897),(125,436896994758483993),(126,7674390518051203448857),(127,114912589373578),(132,8264843959342521901081),(140,76473487373205697223991328),(141,8929233051803084652575),(143,85772108308513),(145,113811735830663),(146,1139544850505859104),(147,12953297041),(148,1089984369185792081),(149,8265069192107898028065),(153,8301904116418469838986),(154,8929260061856649109678),(162,1135024764042879065),(164,73450139590326567721648266),(165,1819509228529057826),(167,103366643605651),(168,139103993200745),(175,1139547609419653304),(176,69520134534379144305860742),(177,106114684526745),(180,7896048723000072126550),(182,9335115460773275992240),(184,36573843362472815919431746),(190,69520134529876093897367686),(193,1062978718568767627),(206,12550643851),(208,10470252679),(209,1008923428546789520),(213,129206375235754),(218,292764215100571665),(225,1053959970750406745),(228,85771571175457),(230,168228769128466),(236,123616354697178088592392221),(237,106115489947808),(242,7158178974346951868550),(243,106114617442461),(244,106115221545117),(248,139103993028762),(254,105563317608481),(259,73450729886136376067539078),(260,1139544310817661106),(265,7084207325725359611937),(277,8486466157489234174016),(278,58639802121816479986286624),(279,9335174031210079502548),(286,3689623562909166878748),(293,133605830647955),(298,963875879883816993),(311,15705358563),(330,12027736546106405347334),(332,9187523502581048852632),(333,1121523315976626377),(336,963883583378350214),(337,1035941177416278150),(338,133603750527158),(341,355810211904405535),(344,16980123832),(346,534854175943384603354314457224),(347,1139539913509290188),(348,9150449851754151936057),(349,8265010643115799937057),(350,75264635291046463315312792),(357,113263389532298),(358,128656552321162),(360,1053965470992179231),(362,128653329965089),(363,1139547611231748280),(366,129207784546474),(385,15772393677),(389,102266997989527),(390,927847086018904097),(391,139103993143472),(397,123160135016604),(408,117661972979858),(410,56523776109121263293095958),(415,8707800018038217433120),(422,1135012669682884639),(435,122408203798455938494070850),(442,102816082534554),(444,64327000678440),(447,16980484282),(449,1121515618656944322),(450,73449401725068868234485894),(451,1121520016837673154),(452,1013429226861772953),(454,123709286916290),(455,128655746146337),(460,1040455773166362759),(461,1058467422225785007),(472,1013431425616593053),(487,1425454),(499,1035944476555141254),(501,1044962121035997319),(502,16242229475),(503,16242262243),(504,124804368777350),(511,995414828620726448),(512,1139531664621789362),(521,31738066351074601230204962),(527,1117022465396703432),(535,8121000024),(540,3800470679781707800623),(553,136904701657286),(562,204517015191604),(567,1117027414004564156),(580,102816082436238),(589,9335151509361906958493),(590,247614305056154502556540813318),(592,1747451634491129890),(593,3689583029962764730386),(594,1842027226665910306),(597,1805998429646946338),(602,3186995),(604,927821796849270862),(606,9150454358654328242328),(608,3318087),(610,15052993570294320398402),(612,80273610948709),(615,1035908187906162790),(617,1139544312159985871),(618,136902151168160),(620,1116972981198831736),(625,128652659474566),(627,1090000867430719627),(631,16980345019),(645,1116992773347090489),(699,1121502422705299632),(700,8670924591577570017474),(701,436896997979717657),(702,136905037242576),(728,529881862608148295450599219232),(789,121510599205058),(791,292764765259038737),(792,1058456975657287850),(793,1094503917638443206),(794,16980582593),(795,8965991418767879520390),(796,544971292731129894),(797,15839617219),(798,119311240405195),(799,1058448728514674830),(800,828762948495417479),(801,1094478076094898346),(805,391858252256043039),(806,15839592623),(807,1062978716488294539),(808,15772016779),(811,136905037242544),(813,1139547611231568050),(819,864771402066083904),(822,12953518240),(824,1139534415615557826),(825,8265006086733238370336),(826,819735405792378934),(828,9150548936445525671993),(830,9150593972441799458873),(831,1139547611231617208),(832,103366643826827),(833,1062978718233223343),(835,1139547611231699122),(836,1094504467595583658),(838,1139547611231748312),(840,16980123808),(841,1040432130981970062),(842,136355281420464),(844,9335174032308450222274),(845,8523350641186648252554),(848,15772238013),(849,544999332425170969),(852,12550815898),(855,91816133935174),(856,98409981984790),(857,6457126115804684189728),(860,8523413684425008275478),(861,97311141593120),(864,116562259992770),(866,129207784136843),(868,544971292731113504),(869,139103993348266),(871,109962371137673),(872,1116999922856960055),(874,252231819058208793),(875,12685009038),(876,129757875929289),(879,139104865796271),(881,1139544860908855483),(883,995414828352340162),(885,16711999696),(886,1094477526070509718),(887,1094477526070542490),(888,1139547611231781084),(893,121502545149984),(894,1094498968359362743),(895,1099011915513651410),(898,7674390518600959262745),(899,1121523315037036738),(900,1044954424790237360),(901,1099011914909532372),(903,544988887064920134),(905,396364600662482969),(907,396364600662482975),(911,544988887400054809),(912,73450914556265487358607560),(916,1121530462130856089),(918,1035929081647349934),(920,35364769950886800243834932),(922,70126220951341723301773506),(923,136905574113496),(924,9298276039463033012434),(927,15839133801),(928,15839396011),(929,436893149621911566),(932,11745443982),(933,391843957598208031),(936,1044962122311057582),(938,1139544312227045589),(939,121502545084448),(942,6936818042712114741386),(943,139103992938577),(945,1094498968627724434),(947,16711999677),(948,1062963865631260704),(950,1139540462862344379),(952,544983389170819097),(953,7158129430352400441490),(954,12953542816),(955,139104597401788),(956,9335174031759432679633),(957,15772483760),(959,16980246717),(960,15772434619),(963,139104933011676),(964,127008761372873),(969,76171477315286115515269330),(970,1094504467595583690),(971,1139544311555875029),(972,436884902009831455),(973,127008761258150),(975,73450951463264434129584322),(978,13960224928),(979,139103993299131),(983,9335142501613433372873),(984,1094477526137757862),(985,1121515617918664857),(986,1121502421899804825),(987,1121523865061171353),(989,1089974476467519658),(991,1062978719843991756),(993,9335110974767915237570),(996,1094503914685292727),(999,8966153550553824026798),(1000,1094478076094898330),(1002,16980541628),(1003,15772287121),(1005,1139516821147631786),(1008,8486322025257252274310),(1009,11745411214),(1010,96218408689806),(1011,1058470171071824010),(1013,1099011912359174291),(1014,8117414157133615882380),(1015,16980345009),(1016,103366643761299),(1022,8966135548799832473746),(1023,15570698411),(1024,8523413684433464967302),(1026,15772434634),(1029,9335151502765642449052),(1031,128100017651750),(1033,136904701657254),(1036,9335174031210683580598),(1037,113259361722383),(1038,396364601467789343),(1039,123158188392481),(1040,15772434602),(1041,1099011915513610422),(1043,846779546095443998),(1044,7158183480145401471146),(1045,873801694353686703),(1046,1139547061408850107),(1049,1135043461848514738),(1050,436899746691678225),(1052,130304678707370),(1053,1094503917571063974),(1055,1139543759182545066),(1056,121510397894802),(1057,136355214311600),(1059,1044958822836748464),(1063,1139547611231781052),(1065,9335115465721481019580),(1066,15772434607),(1068,123709890822174),(1069,1139516821147680944),(1070,8597223194668955984042),(1072,116562259886225),(1073,7896161342680993431751),(1074,1139547057717436570),(1075,6863017556168821358738),(1076,8744815164959368052930),(1077,133606435250206),(1079,1117015867252736089),(1081,139101174431919),(1082,53332219781149),(1084,114912791191690),(1085,1135033563759697991),(1088,1099011914909589718),(1090,136905574113464),(1091,129757473013921),(1092,106115422945455),(1098,139104865894588),(1101,914334090999971996),(1105,136904701575352),(1107,842270998262898835),(1108,828762948696760467),(1113,9150620988537844391975),(1115,355825057190502431),(1116,3800421135787424604191),(1117,391843957598109727),(1118,139103993348283),(1120,292766964819157017),(1123,56826413437437686773571754),(1124,138555110088899),(1125,1099011913835569335),(1126,463918595744325646),(1129,932341891634380939),(1131,1121530462734844057),(1132,129757473013905),(1134,869291496851112078),(1138,1139547611231649980),(1141,1139544311153205436),(1142,139103993200816),(1144,15772238001),(1148,1139540461117472944),(1153,1675405588815085620),(1156,963817603619627037),(1157,963856087936147489),(1163,15906332826),(1165,136903426326673),(1167,139102986404011),(1170,133603213631642),(1173,5839020054),(1174,16980246704),(1178,139103993028764),(1183,139104127246514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084689,get4 s2084689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c1cd84e70595 0x10dc3d388bd03e2 0xfb417e86928263 0x10dc45e81310d06) (w 0x16ac313861f02fe 0x4de0aa863e8263 0x229a09dc3271195 0x5540f2413d839e)) (q (w 0x4ea09fc20103fe 0xc42dc413b88c6 0x6340c980888063 0x64e1ec877e82cf) (w 0x1d220cfc2db0595 0x33a0d8c1bb0ffe 0x142c15c41b3882e 0x78e31d85da83bb))) (q (q (w 0x1cd20f2c38d0af9 0x7920f6c417019e 0x18bc2b841e581e2 0x195c27b812b0376) (w 0x16d421e891b03ca 0x81420b80cf01e2 0x105c06787071146 0x1b2c30f40f181e2)) (q (w 0x11340c2884f07da 0x4ae078843d0efe 0x7960f184310bb5 0x207c18082590ce5) (w 0x8e40958317062a 0x8140af86c083df 0x57e09581e503de 0x794188843d10a5)))) (q (q (q (w 0x145a0afc12b02be 0x7be2dc858d1182 0xe840f286990ef1 0x214a095c12b02be) (w 0x1efa0afc4310c76 0x4920f2c42905b2 0x126c289852b023a 0x122c20e8205043a)) (q (w 0x47621e85c9090e 0x17ca092c1bb1055 0x4ac2da811d08ce 0x84640c85f2823b) (w 0xfb442782470b3d 0x4ac08e84310422 0x3c609585f101e2 0xf8a08ec17f0459))) (q (q (w 0x22401680d30762 0x43412e404d809a 0xebc247870a81a7 0xfa41e283c70f3e) (w 0x7c4020819e8257 0x522108c8f10f4e 0x11320a4c1d11152 0x8fc4144217862e)) (q (w 0x111c42e421f837e 0x7042e6882a8483 0x7060e0844d032a 0xc8c2fc808f04a9) (w 0x70608385a10382 0x23a127c1130a8d 0x16da129c5a1020e 0x132127c253049e))))) (q (q (q (q (w 0x41c2e680190646 0x242c12785150382 0x16da12ac2530b6e 0x3e2129c2531212) (w 0x21c173802d0762 0x5a448b402d810a 0x3741738388810b 0x214014801d0112)) (q (w 0x64191844d005a 0x145412a82530a5a 0x70408385cd049e 0x58a016c1c70b42) (w 0x151c08b85b7038a 0x151a042c02d09f2 0x13e4042852d0216 0x4442a34085805a))) (q (q (w 0xb427c80850a2a 0x2161a480a4805b 0xe52052c173043d 0x1d9c09240f98032) (w 0x58e09c80188223 0x19fa0b4c09b0661 0x213c3dd41c18f66 0x38210fc1850322)) (q (w 0x1064423415982b2 0x104a127c671075e 0x5cc00f425382d6 0xac40b1822484ab) (w 0x90c2e681250eea 0x21020b1c6350b42 0x97e371845f0fd6 0x17343b488610b61)))) (q (q (q (w 0x15cc3008679005a 0x1f54092884f08d6 0x162c2e68247087a 0x58c2db85a10bfe) (w 0x58e19e8168805b 0x952016c02d0c05 0xda426241698376 0x12741a8425586ca)) (q (w 0x9fe1f487e684c7 0xa062d6820d0b31 0x152203fc07f0b71 0x10f434a42878e96) (w 0x5cc11f88c68553 0x1c4a159c889036e 0x4a43a142b986e2 0x17c2d581190be6))) (q (q (w 0x466313861f0be6 0x187c33883d90f5d 0x1e9c1e386270bbe 0x4a62d586270c3e) (w 0x187c31387a70b55 0x187c3af8626858f 0xe84094860907a6 0xc3c0af42c7858e)) (q (w 0x46c08c415f91da 0xf3c09486090a9e 0x146a08cc2c70376 0x4a4304801901ee) (w 0x32c2e040f78232 0x3dc0bf8131017e 0x16ac09486090232 0x2e205fc61f0c4e)))))) (q (q (q (q (q (w 0xafc37340b98132 0x3fa065c0d501b2 0xf1c00c40d5807a 0x3de327862281b3) (w 0x1fa07fc62b07fd 0x7f428b85490226 0xf3c064860880ff 0x181a08cc2b303a2)) (q (w 0x8fc11881790192 0x46615983cf0232 0xf4208dc3c9004d 0x86408d886f0576) (w 0x12641d0846f10e6 0x4a621e824d092a 0x86413381bd014d 0x41c0f3811f020e))) (q (q (w 0xf3c09485ae814f 0xbe422641298232 0x4a60cd81288263 0x2720cdc1950261) (w 0x86c43980a703d2 0x168c09481b70aee 0x4642d1409d8232 0x27604e83cf0192)) (q (w 0x15c1e7848909e1 0x1232053c05300be 0x17da08cc21d0722 0x6f604e8129878e) (w 0xaa421e824f0931 0x17240de8635049a 0x6f60e2809d078e 0x1bf20f3c2590b89)))) (q (q (q (w 0x7a600a83f104ea 0x91c31141fd829e 0x86c0b986428437 0x213c311424f8c3e) (w 0x181a133c61f044e 0x99c06481db0266 0x1f440a781fd016e 0x32630f8643007e)) (q (w 0x4ce0b782ab0379 0x69402f82170be1 0x214a133c62f09fa 0x13f40268623063e) (w 0x43408b85190a62 0x99c08382d10226 0x4cc2df82050bb6 0x1bb40a6818502de))) (q (q (w 0xf3c321818b0192 0x153430f821b049e 0x840fe81fe809b 0x187c10d803f009a) (w 0x32601f81fc809b 0x89a099c36b08f9 0x1342d440d981b2 0x14fc08584f4809b)) (q (w 0x1002085c1c90a52 0xb542d48249076e 0x7261c786070b7e 0x76e12181db0fb5) (w 0x188c2d481070392 0x3c631a80f08393 0x5820fec11b1101 0x6cc08841618016))))) (q (q (q (q (w 0x6ce1f982528223 0x3ea10dc18d043d 0xc5403b40fb822a 0xd4c1bc847c80ef) (w 0x87e12c85be822b 0x76e31181db0b51 0x181a127c24304bd 0x8141ed86210266)) (q (w 0x119c23181db10b6 0x188c30f834f049e 0x93e0c5876c83b7 0x188c3ed818503b6) (w 0x1884351851883b7 0x76e0ed85a884a7 0x187c34380ef0d19 0x3be1b186210c46))) (q (q (w 0x1342a8881d0b29 0x213a077c0ef064e 0x91c147849705c6 0x8ca12fc4670836) (w 0x119c1a7849702c6 0x91c30f86230b52 0x3be2d4862301de 0x3bc311865b0c41)) (q (w 0x91c24b40ef8c3e 0x8ce1fc829482c7 0x4119808b06ad 0x138425a8903039a) (w 0x52c25284a10982 0x96412e816503be 0x83405888bb0e96 0xdbc0b281148003)))) (q (q (q (w 0x1d2c0f9800104ba 0x8f2000c0b1041a 0x96412e81df02ca 0x22e058874b03e6) (w 0x1342c881c90001 0x153407781db0b7e 0x22a000c60f0abe 0x76c2df820d0392)) (q (w 0x1342c8854d01de 0xe7a045c60f0abe 0x7341d482c50656 0x52c08a84b706ce) (w 0x97411d81650956 0x38c3a581f304b2 0x183c2ec80010116 0x16fc10681c90abe))) (q (q (w 0x153405880ef03b6 0x6ca000c04d0b22 0x9bc23283f704fa 0x118c252845d09c2) (w 0x187c23f847d02d6 0x96411d81c904ba 0x6ca045c42f0392 0x96412e82af0476)) (q (w 0x9bc1fb80e388f6 0x72422f846108c6 0x732077c08b0c3e 0x5940f98639015e) (w 0x136c26e84b50956 0x38c1fa833908ca 0xfdc12c825d0476 0x22c02685910392))))))) (q (q (q (q (q (q (w 0xf3c01d875c8117 0x18e401dc14d02a6 0x6bc1f9816b0946 0x97423d82390476) (w 0x164407681c904b2 0x185c077832f0b52 0x22c137845d08c6 0x187c0268001005a)) (q (w 0x2be0268591015e 0x97411c81af0075 0x185c05781f304b2 0x1644077832f0116) (w 0x401681c90b52 0xee076861f009a 0x51c0a186390aa9 0x164201dc04d0076))) (q (q (w 0x1532045c04d041a 0x247a01dc08b0076 0x188c2d485310492 0x16a412482310076) (w 0x46c01d85310c46 0x13430f8001005a 0xf24013824e8077 0x13430f8001005a)) (q (w 0x16fc31185a90fb6 0x90c10f40278076 0xee10285a90472 0xec47283bb1015) (w 0x1a3416b83830702 0x119c13b826f04be 0x9c2d486210d0e 0xb431182090392)))) (q (q (q (w 0x630f804d0002 0x2fc31180450b5d 0x2741ef80b4804f 0x814158403b804e) (w 0x125a022c5190d46 0x4e40228463049a 0xec013809d07b6 0xec04e83c50bfa)) (q (w 0x1340e885a8804f 0xec0138620808b 0xee0db88dc804f 0x6f4175881b079e) (w 0xea026c053004e 0x3ca01dc02700a6 0x9c02682eb011e 0xee0de803b079e))) (q (q (w 0x1a8431081c308fd 0xcc20882ef0586 0x8643d28301078a 0x7143368265040a) (w 0x9c01d809d037a 0x221a019c4d5004f 0x7140138577032a 0x187a013c09d0066)) (q (w 0x16bc3e783ed0f02 0x11c07f40338ece 0xee233867f0de2 0x6340198247026a) (w 0x188a019c1950ece 0x11340c3863d085a 0x18da026c195031a 0xcec0d1845f00c2))))) (q (q (q (q (w 0x11c1ee82f9009a 0x6342258481089a 0x233425c404d832a 0x5540264061899e) (w 0xec0c38749034e 0x1360c681950066 0x4c045c86100d9 0xd840fd8460811f)) (q (w 0x9d413780610b9a 0x23c00a8273085a 0x11a41f3830100a6 0x4c407b81550916) (w 0x1d240d38767009a 0xcc01d844d030e 0xce05f818d032a 0x169c2cf88b90a79))) (q (q (w 0xc2c22f403b8b42 0xb0c01d832d06c2 0xa8c22584850906 0x10b422688790012) (w 0xfb4031403b8516 0x6540c680330076 0x1e02019c767030e 0xcc377803b87da)) (q (w 0x61c21688790082 0x6540c6844d0ece 0x11340c3842d05ea 0x1d241e78195031a) (w 0x634216844d01aa 0x145a019c195030e 0x1542026c11f0212 0xe9c3c385490e3e)))) (q (q (q (w 0x47c2a985490a42 0x46c1e285070a92 0x604434868880a7 0xcb41cc8633002a) (w 0x1bfc1f4832f06ba 0xfa442a4061808e 0x27643c842c811f 0x5d432881bb089a)) (q (w 0x7943a040af886a 0x16205ac2dd0866 0x8d206ac28d0792 0x188a071c7e70d8a) (w 0x188a06ac79701aa 0x11d41ae880100c2 0x1860e880d50e72 0x186030811b09dd))) (q (q (w 0x11c076c48106c1 0x33e13a8271019e 0x122a076c0ed08b5 0x884076835908ae) (w 0x33c2048801014a 0x3be0ea81d10182 0x105c3a880a50531 0x18406780ef06b6)) (q (w 0x3060ea81d10182 0xf1406081110031 0x2a4358406180c2 0x1642054c40f029a) (w 0x29c0d2816f04fe 0x7441e480a90b12 0x1462053c40f029a 0x17c0d2816f04fe)))))) (q (q (q (q (q (w 0x53400480a70a26 0x641e7829f081e 0xf241e280610732 0x184435854c80c3) (w 0x11841ae845280c3 0x2a61238400814f 0x117405480a708e9 0x18606a811b00c2)) (q (w 0x421b80630931 0x29e08d80a71066 0x5ec34484370b5d 0x9d40ad8015008a) (w 0xd7419781d7081e 0x112060c061014e 0x10f424c81870d12 0xd7c10040cf8236))) (q (q (w 0x3be205840f0906 0x3ce1ad84050919 0x3cc076c0ed0811 0x116c07781fb03ee) (w 0x3bc067847481df 0x30422d80a701aa 0xa3c05a85a8819f 0x3541e482a50f36)) (q (w 0x1b5a077c061019e 0x12640ae877f0116 0x3bc3c4828f0876 0xa9406a811b0792) (w 0x33c3fe800f0016 0x1932045c0610182 0x204c0ae8405087e 0x1ce414d828f01da)))) (q (q (q (w 0x1ff400580970116 0x29c06080cf054a 0x10a2030c0d500c2 0x162045c2e705be) (w 0x16631183c9016a 0x1b6005800f00d9 0x1e423387ef0551 0x11402c80610236)) (q (w 0x1e6140858080c3 0xf2402c809100c1 0x160c36a850e80c3 0x13bc03040918f32) (w 0x41202cc11b00b2 0x107a030c0a30282 0x10443c82cb0512 0x8d41e4819111e2))) (q (q (w 0x25e02c826f1086 0x58c04b83e90c45 0x25e08d805908aa 0x28e02c82770249) (w 0xb7c44d87d700c1 0xe0c1be81ab05b2 0x1861e282210916 0x1134216803510f1)) (q (w 0x71421a80358332 0x75413b83c900c2 0x6404b823503a2 0x16422a80a3078a) (w 0x71438440618236 0x221420b837d0442 0x64030826f0e6e 0x9dc1e280970146))))) (q (q (q (q (w 0x18602c845503a2 0x58c03081790c45 0x18608d805908aa 0x14c0f781dd0121) (w 0x113422582410032 0x7440e5826f0cae 0x6540c682290472 0x164030823f048a)) (q (w 0x18f42264053878a 0x88434a848b06fa 0xfa4350807b0032 0x8fc0c6819500a6) (w 0xf1422a81d100c2 0x21e4226405380b2 0x6340ca86a10082 0x1aa41e481790462))) (q (q (w 0x2a4311404180a6 0x106020811b00a6 0x63415440538b5e 0x9bc21b849900c3) (w 0x16a2048c11b0f0e 0x14c02c809107d2 0x14e05f80418082 0xf8c21482db0f7d)) (q (w 0x16e409084fa80b3 0x213a038c0710a5e 0x16bc2d484370d42 0x22ec29e4091817e) (w 0x160400f83cf02a6 0x704102821d031a 0xb6c2ce80410b42 0x213c1f485a7084e)))) (q (q (q (w 0x119c0fe85a90842 0x25e05f85af0122 0xbe05f802f0b5d 0x9341df80330441) (w 0xbc23382bd04a2 0x16a4210884f012e 0x119c0fe809105b6 0xbe05f80410b5e)) (q (w 0xbc2d7837f0de1 0x2462d6802f817e 0x2fa04bc21d11ad 0x6340c880a3909e) (w 0x2a621e88d8814f 0x97405ac2050119 0x33e3d7854c8183 0x35604686430445))) (q (q (w 0x65c0b38189109e 0x61406a40ed8112 0x3d206ac0a7031a 0x35407640ef829e) (w 0xebc1db83c7019e 0x21641eb83db07b2 0x1d405440cf8a7a 0x8d405c823080eb)) (q (w 0x8e40c285270153 0x6bc102852904ae 0xf601e819e8173 0x34c01e88f10b7d) (w 0x1d404481af0172 0xf6c1ec83b7078e 0x21a01ec205019e 0xf6401e8081031e)))))))) (q (q (q (q (q (q (q (w 0xebc1db808d07b6 0x176a01ec3d707b6 0xfea03ac277056e 0xf9420885bd0456) (w 0x1ebc15b87c30256 0xebc1e283c70b7e 0x20633883d90766 0x1d404080b501a5)) (q (w 0xf6c1d983af078e 0x2060d783b707ae 0xebc04080c10a51 0xedc08583d707b6) (w 0x88a01ec03d035e 0x91c07781f90436 0xad40c287f08103 0x14f404682470102))) (q (q (w 0xf6c1d783b7007a 0xf64496403d87ae 0x16a201ec03d0103 0x167433840878f86) (w 0x22416080868113 0x21e01e83af0b3a 0xecc1e380750ce1 0x1fc40c2808080eb)) (q (w 0xa0c0158015048e 0x20601e808700ea 0x314044c6431129 0xb041eb80cb091a) (w 0x3c0bb8247010a 0xecc1ed82830056 0x21c03a83b7078a 0x874044400f807a)))) (q (q (q (w 0x88a015c087048e 0x3c015883f0d1a 0x21c1eb808102ee 0x1a4401e80750582) (w 0x29c25e400f87b6 0xf6c013824d04ca 0x84401a402b801e 0xf1c21b81f102f2)) (q (w 0x118c1294035848e 0x2fc01a870b045e 0xf61e283af001e 0x52203ac43d0db1) (w 0x9ba01fc865007e 0x19c41ec803d00ea 0x77201ac0350bb6 0x91c102867f007e))) (q (q (w 0x190c49f8740807b 0xf401a802d03a2 0x3c1eb83d9048e 0xd605f83c50056) (w 0x67c216403d8b52 0x7fc39680c302ea 0x213c24a822708aa 0x143201fc3e9086e)) (q (w 0x125423180910d46 0x3c01e84370326 0xd601a83c50b42 0x10dc02c877f007d) (w 0xf141ed83d9078e 0xf5c102867f03ba 0xd4015800f017e 0x1dc2d4400f807a))))) (q (q (q (q (w 0x634226844b00aa 0x2fc21e84990eaa 0xe741ab402b801e 0xe743254035916e) (w 0x1154071403d85e6 0x13bc015403f8462 0xfa4125400f801e 0x1661dc88ea8057)) (q (w 0xaf203ac2870b19 0x119c0e0867f070e 0x21620b83ea8103 0xc2043c1550fc9) (w 0x199a018c027078e 0xf3a044c0270246 0x4da018c0890062 0x9c40f408980d6))) (q (q (w 0x11602280be811b 0x110c21640a782f2 0x3f428d40b585ea 0x6441686030c4a) (w 0x2c01880a7016a 0xf1c044808d0012 0x56c14e883b07d6 0x2261f58417008a)) (q (w 0x1f24354824501d1 0x2c004803b03a2 0x8201dc0450112 0x21c05f802701b2) (w 0x122a010c03b00ce 0x37406d812d00fa 0xe4c1c580f880fb 0xec014807d0722)))) (q (q (q (w 0x7fc0068009027e 0xa6010821d016e 0xbfa03ec3c70105 0xa34166807d0036) (w 0xc5c48d8781038e 0x3401381d107da 0xec01480670012 0x62c41c401b8042)) (q (w 0xec00d81c7042e 0xbc00dc021010a 0x190400c40218792 0x24410282150a1a) (w 0x1e540c282a88053 0x6c2d78431085a 0xee05f80210082 0xf1c3eb808d0ed1))) (q (q (w 0xbd4004800b0062 0x16bc01484310076 0xf1c020801b0062 0x1140058009017e) (w 0x1d8c04d89248053 0x582018c1d10dfa 0x109c09e86430dae 0xa416482fd07e2)) (q (w 0x4020803107d2 0x5fc318403b83a2 0xfa40e8809502c2 0x449280410062) (w 0x60a01dc03b03a2 0xec1f88681032a 0x74402080010062 0x1432014c0bf0052)))))) (q (q (q (q (q (w 0x168c29e801901f6 0x2fc02085a1078e 0xa42d7802f0dbe 0x2fc01485af09a6) (w 0x1a40be4029808a 0x2f4037403b8012 0x44400f40679036 0x4bc054407d82e6)) (q (w 0x8fc3a4807d044a 0x9c0b987751112 0x20e03484d880fb 0x2fa03ec1bf00f9) (w 0x33428b40859076 0x226121882a810f 0x5cc11881cb00c9 0x2240138587040a))) (q (q (w 0x90c013802d04c2 0x1960078019037e 0x19415886350449 0x3c2cb4065804e) (w 0x23641980be8113 0x1a42048c461017d 0x18d401382b101ce 0x43c1e3860a812b)) (q (w 0xbf434140a78a6a 0xac31487e10922 0x2fc000802908be 0x26404d800b0fe2) (w 0x170c11c86b28003 0x6bc19a402b847e 0x1ac26c800104b6 0x8e42ca802b00d2)))) (q (q (q (w 0xae014823f0b86 0xac04f4099846a 0xae0a680290b2a 0xac07080830359) (w 0x1802015c0990002 0xae1e4802b0162 0x16541228551014e 0x43f88237039e)) (q (w 0x234c03580148003 0x178c11a818d0dae 0x6343b9406b8002 0x2fa041c5e30002) (w 0xac2ca80998c86 0x6e42e18501022e 0x1ac3b98083014a 0x62a885e30002))) (q (q (w 0x344015c00f0aa5 0x434007853680d7 0xd32035c0d100d6 0x344035853f001e) (w 0x171449a859880d7 0x3c31140838b7e 0x27e35787b08137 0x1334106820b06f5)) (q (w 0xf3c00382ad023a 0x17c02d805d05da 0xf41ce832b0652 0x2c438b85af06ae) (w 0x179c2f2859710f6 0xf34041806b0aca 0xac04d800f078e 0x3c2fb8041005a))))) (q (q (q (q (w 0x8e40f34007878e 0x1ac0bf8643007b 0x814003809b001e 0x81c01e80c880b7) (w 0xf9404f820500b6 0x1ac49280310342 0x180c1e3887b0c3a 0x16bc020800f000e)) (q (w 0x3c2d74007801e 0x1c1f48781007b 0x6411040078136 0x644220882b0102) (w 0x9dc1238163092a 0x10600780410c6a 0x37c00e821d0189 0x5e036801701ae))) (q (q (w 0x761e3830d00dd 0x81400e88cd0c39 0x11a404b848b005a 0xf3c05d86571036) (w 0x1ed404d80af086a 0xf7c180800f078a 0x19a00ec3dd078e 0xf141e383ed03ca)) (q (w 0x574206405b8602 0x23c416580090542 0x42c02d81ed07de 0xf3c0c7818d020a) (w 0x11141ef83d9078e 0xf74223848d040a 0xd2c00b8749078a 0x4643db848708d2)))) (q (q (q (w 0xa3400e8447030a 0xf7c1e283c70516 0x794271401787ba 0x111400680110026) (w 0x361e3838d00aa 0x461c6844303c5 0x5c00785e70719 0x1dd42d740138646)) (q (w 0x5ec07540178442 0x763f681990202 0x740c4804b0139 0x9c01980070f92) (w 0xf1c2238435002e 0x4c1ef83d9001e 0x11c1c683dd090e 0x91411f80068027))) (q (q (w 0x5e1e38179007e 0x120c234800d0ef5 0x2fc00786230026 0x11a405d809a801b) (w 0x111c221848b0022 0x3600683dd091a 0x461f480770e41 0x4e06b86cf0405)) (q (w 0x187200ec00f0a05 0x233418e80bf0022 0xf14016801d00ae 0x188c1e3800f0602) (w 0x460078553001e 0x4400ec00f0251 0x1dc409d86a28023 0x1bba019c215017e))))))) (q (q (q (q (q (q (w 0x2cc1f880e5006e 0xe340508013016e 0xf7c1ee83d9063a 0x1c007800d1192) (w 0xf401881d1004e 0x4e05f8011078a 0x13a201bc0270b89 0xf1427c85010066)) (q (w 0xfa443d82f08067 0x2fc02280310c06 0xdc01e803300ae 0xc040068011003a) (w 0x4c1e3800f078a 0x2fa006c3230056 0x117c05f40118d12 0x761f480be8027))) (q (q (w 0x2fa019c455017d 0x11ac05f403788ce 0x1160e980be807f 0x2fa023c6ed017d) (w 0x1e5405f404b8f26 0x15e38580be80ab 0x2fa02dc823017d 0x232405f405d8e42)) (q (w 0x19e3b180be80bf 0x2fa035c6ff017d 0xe1405f406d8496 0x1de0fe80be80df) (w 0x2fa040c1e9017d 0x16405f40838f0e 0xc601880be80b3 0x2fa047c08f017d)))) (q (q (q (w 0x10405f4007800e 0x5e00b80be8083 0x95412d81b503b1 0x158c29a85c30a02) (w 0xf441b585e10c26 0x1882038c3cd00e2 0xf2a04bc5bf067e 0x10f400781c7042e)) (q (w 0x41c0078691103e 0x10f4051409b80a6 0x834099409d84a2 0x14c30385bf005a) (w 0xedc24a846303d6 0x1884128843d0932 0x8c42cc409f813a 0x203c22440a18d92))) (q (q (w 0x22cc41a85f50d82 0x28430d860b0a02 0x1b2c00883e50066 0x71c0dd8185079e) (w 0x27c0af81e3035e 0x16404e809b03d6 0x125424c83b70742 0x4604a843d04a2)) (q (w 0xa1422683e1077d 0x4e418d816c8067 0xd1c01982b1044a 0x18d421e8499092a) (w 0x7ac1268691038a 0x83423d40338022 0x16b40c6873f00b3 0x25621e84ef0932))))) (q (q (q (q (w 0x1e402c86bb0e7d 0x25a02cc1eb0b5a 0x12541a383bf05c2 0x26c21e8059048e) (w 0x16604a80330022 0xcf43bb806b00c1 0x16418183bf007e 0xb201fc011012a)) (q (w 0xefc167805300e2 0x23e41a381af038e 0xe41238499092a 0xfc2d985990b72) (w 0xcc008843d03d6 0xfe123802e8073 0xe621e80390146 0x1134180809b0ead))) (q (q (w 0x10f424987d5031a 0x1d202cc03908c6 0x14c01680590cfa 0xefc19e80130396) (w 0x440c6844d05c2 0x118c3ea843d0926 0x460f580330072 0x118c008803f0fa9)) (q (w 0x1522008c00f0072 0x24c0484013823e 0xe612288268067 0xf242e580b11255) (w 0xfc05785d8807f 0x16445b856c80b3 0x9ac134803f0b8e 0x9a4387403f8a82)))) (q (q (q (w 0x1ca4288405984da 0xfc2c2836306da 0x1642f0803704c6 0x15642e9827b04d2) (w 0x172c13c80050006 0x14c2f2800f0b9e 0x1600b81d68007 0x15c14682cb1009)) (q (w 0xf1c0298067000a 0x2c042815b003a 0x23c40040058012 0x40a004c005003a) (w 0x18c022806d0066 0x67c21280150116 0x20143f382730596 0x20140218820802b))) (q (q (w 0x741e38007002a 0x160048027000a 0x15e2004c01d1041 0x219a00ac271052e) (w 0x2c01280230906 0xa8402e80170122 0x741e2805710c6 0x1a6c046400b800a)) (q (w 0x1efc144800b0096 0x3c002801d002a 0x1600480550086 0x1414683c70f7d) (w 0x10944024005803a 0x1600e8009000a 0x262004c0530795 0x3ec306400b848a)))))) (q (q (q (q (q (w 0x3ec2a940158a3e 0xe941d187308047 0x8c30140258006 0x16c00b860d0067) (w 0x5e0f586230b5e 0x7ac31181bb00f5 0xfc21c857e807f 0xcc30683c70bee)) (q (w 0x1874301801707ca 0x5c0298623003a 0x14311401780a6 0xce122806e800b) (w 0x11f41e881e10049 0x1c5c1ea874b054e 0xe0018170804b 0x342009c04d0025))) (q (q (w 0x108c3a0403f878e 0x188c01880070016 0xf14006800f004e 0x49c0094007807a) (w 0x31c1e6807f0156 0x4e05881f48017 0x10e0c2818d0469 0x3c2022c3010e09)) (q (w 0x21bc1b183cb05d6 0x12e029814500a6 0x1254020818b0131 0xdc020c077048e) (w 0x12c2d1404d8106 0x154026860c80ab 0x12e029804b10de 0x13602980070059)))) (q (q (q (w 0x5e00780170b2d 0x147c0258055800e 0x22025c04b001e 0x1142bd40578052) (w 0x16600885ae808b 0x160200ec01d0d71 0x18a202cc05700b2 0x11402b85950022)) (q (w 0x15c0258053005a 0x14fc03285528023 0x14c02b802d01f6 0x11fa008c01100b2) (w 0x7430281f307f2 0x83c30382b90522 0x44305858d015a 0x14c02b802d0096))) (q (q (w 0x1fa005c00b0023 0x14c2d1860d00ca 0x1712005c0110016 0x12c00b80270e0a) (w 0x3c314800f001a 0x44c2a9400d8016 0x3401380118b8a 0x2c00b800b001e)) (q (w 0xe940a880028017 0xc041a983d10652 0x14741aa83d5054e 0x2c02580530a2a) (w 0x142001c00b0a3e 0xf2c00180530052 0x143c0298517010e 0x3c28f40038016))))) (q (q (q (q (w 0x1432001c00b0006 0x2c029800300ca 0x2c28c800b0a3e 0x84019852c8007) (w 0x1342fc83cb10ea 0x168401680030096 0x15a005c0530b9a 0x91c0244007800e)) (q (w 0x540018053006e 0x1c110800b005e 0x20a005c0550006 0x36001804b0df6) (w 0x14c005802b0795 0x15240068552803b 0x2e005801d078e 0x3c008400d80fe))) (q (q (w 0xb2005c00b001a 0x18d402980270046 0x1522006c0030016 0xc31a800d002a) (w 0x2c0138053005a 0x2e0058027002e 0xdc04180410a19 0x2c28f80030016)) (q (w 0x1a8417e86d68007 0x105c17c81b08017 0x46004800d8dd6 0x1f8c05980690101) (w 0x14c0ab801b008e 0x2a40d440158006 0x5e0b981bb048e 0x6ec092819b0e91)))) (q (q (q (w 0x6400b805f02e6 0x5e00480590006 0x19d41b586d10049 0x1cc01c82130992) (w 0x6ec0ac8001024a 0xb40ce8173048a 0x6402c8009002a 0x4400b80530006)) (q (w 0x9ba000c0030032 0x14c01880990016 0x1cc074400b82e6 0xec00f8043031a) (w 0x6400481730016 0x5a2008c0590006 0x6402c80010016 0x19f2000c0090006))) (q (q (w 0x16e40b9822d001a 0x6402c80150ba2 0x2401f80010006 0x13c0b98158801b) (w 0x164001801906ea 0x3600680090002 0x72c00940118022 0x384118858d029a)) (q (w 0x13c0b982450016 0x17e42a4800906ea 0xc00c805900a6 0x6000800d0022) (w 0x4001807d0031 0xe01e800180b2 0x16000800f0009 0x14001800702d1))))))))) (q (w 0x2c414980348007 0xf1c007861d0bee 0x40038089005a 0xc1e7800500a6) (w 0x800f0aa6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h45 h61 h64 h79 h84 h86 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u53 := (R u63 (R u61 (R u45 Z3138 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2084689 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1392 u95 95) u123 123),Z2623,Z4122⟩,⟨Z401,(R u34 (R Z1729 u2 2) 34),Z3111,Z401⟩,⟨Z721,Z2011,Z3916,Z721⟩,⟨Z1065,Z2255,(R Z4034 u29 29),Z1065⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1441 u84 84) u90 90),Z2732,(R Z4160 u53 53)⟩,⟨Z498,Z1794,Z3323,Z498⟩,⟨Z791,(R u120 Z2056 120),(R Z3940 u79 79),Z791⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2329,(R Z4054 u29 29),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1529,(R u86 Z2799 86),(R u65 Z238 65)⟩,⟨(R Z559 u79 79),(R u98 Z1841 98),Z3637,(R Z559 u79 79)⟩,⟨(R Z828 u79 79),(R u98 Z2154 98),(R Z3967 u79 79),(R Z828 u79 79)⟩,⟨(R u120 Z1218 120),(R Z2378 u109 109),(R Z4076 u57 57),(R u120 Z1218 120)⟩⟩,⟨⟨Z329,(R (R Z1654 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z329⟩,⟨Z618,(R u98 Z1942 98),Z3849,Z618⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2220 u123 123),(R Z4011 u57 57),(R (R Z966 u81 81) u84 84)⟩,⟨(R u18 Z1297 18),Z2476,Z4099,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1399,(R (R Z2641 u119 119) u123 123),(R Z4138 u57 57)⟩,⟨Z405,(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),Z405⟩,⟨Z778,Z2026,Z3922,Z778⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2262,Z4038,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z172,Z1478,(R (R Z2747 u119 119) u125 125),(R Z4167 u62 62)⟩,⟨Z518,(R u34 Z1801 34),Z3489,Z518⟩,⟨Z796,(R u45 Z2065 45),Z3946,Z796⟩,⟨(R (R Z1179 u95 95) u119 119),(R u45 Z2338 45),(R (R Z4060 u29 29) u53 53),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u86 Z276 86),Z1536,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u86 Z276 86)⟩,⟨Z596,Z1894,Z3645,Z596⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),(R Z3972 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u120 Z1228 120),(R u127 (R u111 Z2425 111) 127),Z4080,(R u120 Z1228 120)⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1663 1) 34),Z2994,Z342⟩,⟨(R (R Z666 u79 79) u109 109),Z1955,Z3895,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z981 18),Z2228,(R Z4018 u29 29),(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),Z2525,Z4103,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1407,Z2647,(R Z4147 u57 57)⟩,⟨(R u65 Z440 65),Z1746,Z3221,(R u65 Z440 65)⟩,⟨Z782,(R u120 Z2043 120),Z3926,Z782⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2268,(R Z4045 u53 53),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1495 u95 95) u125 125),(R u120 Z2781 120),(R (R Z191 u66 66) u84 84)⟩,⟨Z531,(R u34 Z1814 34),Z3496,Z531⟩,⟨Z817,(R Z2112 u109 109),(R Z3956 u53 53),Z817⟩,⟨Z1187,Z2368,Z4065,Z1187⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1546 86),(R (R u120 Z2911 120) u128 128),(R u86 Z293 86)⟩,⟨Z610,(R u34 Z1910 34),Z3765,Z610⟩,⟨Z934,(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3979 u79 79),Z934⟩,⟨Z1274,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4086,Z1274⟩⟩,⟨⟨(R Z377 u136 136),(R u98 (R u65 Z1689 65) 98),(R (R Z3015 u90 90) u114 114),(R Z377 u136 136)⟩,⟨(R Z695 u142 142),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3901,(R Z695 u142 142)⟩,⟨(R (R (R Z1048 u22 22) u29 29) u53 53),Z2233,Z4022,(R (R (R Z1048 u22 22) u29 29) u53 53)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R u34 (R u18 Z2551 18) 34),(R Z4109 u53 53),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1426,(R u120 Z2679 120),(R Z4155 u57 57)⟩,⟨(R u65 Z449 65),Z1779,(R (R Z3227 u125 125) u128 128),(R u65 Z449 65)⟩,⟨Z786,(R u120 Z2051 120),(R Z3935 u53 53),Z786⟩,⟨(R u86 Z1126 86),(R u61 (R u45 Z2282 45) 61),(R Z4050 u29 29),(R u86 Z1126 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1500,(R u86 Z2789 86),(R u65 Z231 65)⟩,⟨Z547,(R u98 Z1837 98),Z3582,Z547⟩,⟨Z822,(R u34 Z2131 34),(R Z3963 u79 79),Z822⟩,⟨(R u86 Z1211 86),Z2374,Z4070,(R u86 Z1211 86)⟩⟩,⟨⟨Z310,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2958,Z310⟩,⟨Z614,(R u98 Z1932 98),Z3823,Z614⟩,⟨Z962,(R u111 Z2197 111),Z3989,Z962⟩,⟨(R (R Z1285 u81 81) u90 90),(R u111 Z2463 111),(R Z4093 u53 53),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z388,(R u34 Z1714 34),(R (R (R Z3092 u59 59) u64 64) u188 188),Z388⟩,⟨Z713,(R u111 Z1993 111),Z3907,Z713⟩,⟨(R u86 Z1058 86),Z2247,(R Z4029 u53 53),(R u86 Z1058 86)⟩,⟨Z1370,Z2604,Z4115,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1393 u95 95) u123 123),Z2624,(R Z4123 u62 62)⟩,⟨Z402,(R u98 Z1730 98),Z3112,Z402⟩,⟨Z722,Z2013,(R Z3917 u62 62),Z722⟩,⟨Z1069,Z2257,Z4035,Z1069⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1442 u84 84) u90 90),Z2733,(R (R Z4161 u53 53) u62 62)⟩,⟨(R (R Z509 u66 66) u90 90),Z1795,Z3324,(R (R Z509 u66 66) u90 90)⟩,⟨Z792,(R u120 Z2057 120),Z3943,Z792⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u45 Z2330 45),(R Z4056 u29 29),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1530,(R u120 Z2897 120),(R u65 Z239 65)⟩,⟨(R Z560 u79 79),Z1852,Z3639,(R Z560 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),(R Z3968 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u86 Z1222 86),(R Z2379 u109 109),Z4077,(R u86 Z1222 86)⟩⟩,⟨⟨Z330,(R (R Z1655 u95 95) u128 128),Z2965,Z330⟩,⟨(R u45 Z622 45),(R u98 Z1948 98),Z3854,(R u45 Z622 45)⟩,⟨(R (R Z967 u81 81) u84 84),Z2223,Z4013,(R (R Z967 u81 81) u84 84)⟩,⟨(R u18 Z1299 18),(R Z2487 u128 128),Z4100,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1400,(R (R Z2642 u119 119) u123 123),Z4139⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),(R u1 Z426 1)⟩,⟨Z779,Z2029,Z3923,Z779⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2265,Z4039,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z176,Z1479,(R (R Z2748 u119 119) u125 125),Z176⟩,⟨Z519,(R u34 Z1802 34),Z3491,Z519⟩,⟨Z797,(R u45 Z2077 45),Z3949,Z797⟩,⟨(R (R Z1180 u95 95) u119 119),Z2342,(R (R Z4062 u29 29) u57 57),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u86 Z281 86),(R u86 Z1540 86),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u86 Z281 86)⟩,⟨Z597,(R Z1900 u109 109),Z3649,Z597⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z2163 98),(R Z3975 u79 79),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1235,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4081,Z1235⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1666 1) 34),Z2997,Z345⟩,⟨(R (R Z670 u79 79) u109 109),Z1958,Z3896,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z983 18),Z2229,Z4019,(R u18 Z983 18)⟩,⟨Z1341,(R (R Z2537 u81 81) u114 114),Z4105,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1412,(R Z2670 u56 56),Z4149⟩,⟨(R u65 Z441 65),Z1763,(R (R Z3224 u125 125) u128 128),(R u65 Z441 65)⟩,⟨Z783,Z2044,Z3928,Z783⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2269,(R Z4047 u57 57),(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z194,(R (R Z1496 u95 95) u125 125),(R u120 Z2782 120),Z194⟩,⟨Z541,(R u98 Z1826 98),Z3521,Z541⟩,⟨Z819,(R Z2115 u109 109),(R Z3958 u57 57),Z819⟩,⟨Z1190,Z2369,Z4066,Z1190⟩⟩,⟨⟨Z300,Z1606,Z2946,Z300⟩,⟨Z611,(R u34 Z1916 34),Z3774,Z611⟩,⟨Z935,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z3980 u62 62) u79 79),Z935⟩,⟨Z1277,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4087,Z1277⟩⟩,⟨⟨(R Z378 u136 136),(R u98 (R u65 Z1692 65) 98),(R (R Z3016 u90 90) u114 114),(R Z378 u136 136)⟩,⟨Z698,(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3902 u29 29),Z698⟩,⟨(R u86 Z1051 86),Z2235,Z4023,(R u86 Z1051 86)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R u34 (R u18 Z2557 18) 34),(R Z4111 u57 57),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1427,Z2681,Z4156⟩,⟨(R u65 Z450 65),Z1780,(R Z3229 u128 128),(R u65 Z450 65)⟩,⟨Z787,(R u120 Z2053 120),(R Z3937 u57 57),Z787⟩,⟨Z1129,(R u61 (R u45 Z2284 45) 61),(R Z4051 u29 29),Z1129⟩⟩,⟨⟨(R u65 Z232 65),Z1512,(R u120 Z2793 120),(R u65 Z232 65)⟩,⟨Z548,(R u98 Z1838 98),Z3602,Z548⟩,⟨(R Z825 u79 79),(R u98 Z2145 98),(R Z3964 u79 79),(R Z825 u79 79)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z2375,Z4071,(R u120 (R u86 Z1212 86) 120)⟩⟩,⟨⟨Z315,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2959 u123 123) u125 125),Z315⟩,⟨Z615,(R u98 Z1936 98),Z3842,Z615⟩,⟨Z963,(R u111 Z2201 111),Z3993,Z963⟩,⟨(R (R Z1286 u81 81) u90 90),(R u111 Z2465 111),(R Z4094 u53 53),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z394,(R u34 Z1715 34),(R (R (R Z3093 u59 59) u64 64) u188 188),Z394⟩,⟨Z718,(R u111 Z1995 111),Z3909,Z718⟩,⟨(R u86 Z1059 86),Z2249,(R Z4031 u57 57),(R u86 Z1059 86)⟩,⟨Z1381,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4116,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1394,Z2630,Z4135⟩,⟨Z403,(R u98 Z1731 98),Z3117,Z403⟩,⟨Z723,Z2016,Z3918,Z723⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2259,Z4036,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1444 u84 84) u90 90),Z2736,(R Z4165 u57 57)⟩,⟨(R (R Z510 u66 66) u90 90),Z1796,Z3328,(R (R Z510 u66 66) u90 90)⟩,⟨Z793,Z2059,Z3944,Z793⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u45 Z2331 45),(R Z4057 u29 29),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z244,(R u86 Z1534 86),(R u120 Z2901 120),Z244⟩,⟨(R Z564 u79 79),(R u45 Z1854 45),Z3641,(R Z564 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2158 98),(R Z3969 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u120 (R u86 Z1223 86) 120),(R u127 (R u111 Z2414 111) 127),(R Z4078 u62 62),(R u120 (R u86 Z1223 86) 120)⟩⟩,⟨⟨Z332,(R (R Z1656 u95 95) u128 128),(R (R Z2990 u57 57) u62 62),Z332⟩,⟨Z650,(R u98 Z1949 98),Z3866,Z650⟩,⟨(R u18 Z971 18),Z2224,(R Z4015 u62 62),(R u18 Z971 18)⟩,⟨(R u18 Z1302 18),Z2488,(R Z4101 u62 62),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1401,(R (R Z2645 u119 119) u123 123),(R Z4140 u62 62)⟩,⟨(R u65 Z434 65),(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),(R u65 Z434 65)⟩,⟨Z780,(R u120 Z2040 120),(R Z3924 u29 29),Z780⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2266,Z4041,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z185,Z1481,(R (R Z2750 u119 119) u125 125),Z185⟩,⟨Z522,(R u34 Z1810 34),Z3493,Z522⟩,⟨Z814,Z2093,Z3950,Z814⟩,⟨(R (R Z1181 u95 95) u119 119),Z2344,(R Z4063 u29 29),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1541 86),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u86 Z287 86)⟩,⟨Z604,(R Z1903 u109 109),Z3729,Z604⟩,⟨Z917,Z2166,(R (R Z3976 u53 53) u79 79),Z917⟩,⟨(R (R Z1260 u29 29) u57 57),Z2435,Z4082,(R (R Z1260 u29 29) u57 57)⟩⟩,⟨⟨(R Z348 u79 79),(R u34 (R u1 Z1668 1) 34),Z3003,(R Z348 u79 79)⟩,⟨Z671,(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3897 u79 79),Z671⟩,⟨(R u18 Z984 18),Z2230,Z4020,(R u18 Z984 18)⟩,⟨Z1343,(R (R Z2538 u81 81) u114 114),Z4106,Z1343⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1413,(R Z2673 u56 56),(R Z4151 u62 62)⟩,⟨(R u65 Z443 65),Z1769,(R (R Z3225 u125 125) u128 128),(R u65 Z443 65)⟩,⟨Z784,(R u120 Z2045 120),Z3929,Z784⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2271,Z4048,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1497 u95 95) u125 125),(R u120 (R u86 Z2783 86) 120),(R u65 Z225 65)⟩,⟨Z542,(R u98 Z1828 98),Z3553,Z542⟩,⟨Z820,Z2117,Z3959,Z820⟩,⟨Z1199,Z2370,Z4067,Z1199⟩⟩,⟨⟨Z308,Z1617,Z2947,Z308⟩,⟨Z612,(R u34 Z1918 34),Z3794,Z612⟩,⟨Z960,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3983,Z960⟩,⟨Z1280,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4089,Z1280⟩⟩,⟨⟨Z382,(R u98 (R u65 Z1694 65) 98),(R (R Z3017 u90 90) u114 114),Z382⟩,⟨Z700,(R u111 Z1986 111),Z3903,Z700⟩,⟨(R u86 Z1053 86),Z2240,Z4025,(R u86 Z1053 86)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R u34 (R u18 Z2561 18) 34),Z4112,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1430,(R u120 Z2690 120),(R Z4157 u62 62)⟩,⟨(R u65 Z452 65),Z1791,Z3317,(R u65 Z452 65)⟩,⟨Z789,(R u120 Z2054 120),Z3938,Z789⟩,⟨Z1135,(R u61 (R u45 Z2293 45) 61),(R Z4052 u29 29),Z1135⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1525 u22 22) u29 29) u62 62),(R u120 (R u86 Z2794 86) 120),(R u65 Z233 65)⟩,⟨Z554,(R u98 Z1839 98),Z3632,Z554⟩,⟨(R Z826 u79 79),(R u98 Z2148 98),(R (R Z3965 u29 29) u79 79),(R Z826 u79 79)⟩,⟨Z1216,(R Z2376 u109 109),Z4073,Z1216⟩⟩,⟨⟨Z318,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2960 u123 123) u125 125),Z318⟩,⟨Z616,(R u98 Z1937 98),Z3847,Z616⟩,⟨(R (R Z964 u81 81) u84 84),(R u111 Z2207 111),Z3995,(R (R Z964 u81 81) u84 84)⟩,⟨(R u18 Z1290 18),(R u111 Z2466 111),(R Z4097 u57 57),(R u18 Z1290 18)⟩⟩,⟨⟨Z396,(R u34 Z1720 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z396⟩,⟨Z719,(R u111 Z1999 111),(R Z3913 u53 53),Z719⟩,⟨Z1063,Z2252,Z4032,Z1063⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4119 u53 53),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1395,Z2636,(R Z4136 u53 53)⟩,⟨Z404,(R u98 Z1732 98),(R (R Z3118 u123 123) u128 128),Z404⟩,⟨Z777,Z2020,(R Z3919 u79 79),Z777⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2261,Z4037,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z139,(R (R Z1446 u84 84) u90 90),Z2745,(R (R Z4166 u57 57) u62 62)⟩,⟨Z512,(R u34 Z1800 34),Z3488,Z512⟩,⟨Z795,Z2064,(R Z3945 u29 29),Z795⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2333 45),(R Z4059 u29 29),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z247,(R u86 Z1535 86),(R u120 Z2904 120),Z247⟩,⟨Z565,Z1881,Z3644,Z565⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),(R Z3970 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u120 (R u86 Z1224 86) 120),(R u127 (R u111 Z2416 111) 127),Z4079,(R u120 (R u86 Z1224 86) 120)⟩⟩,⟨⟨Z333,(R (R Z1657 u95 95) u128 128),Z2992,Z333⟩,⟨Z652,(R u98 Z1950 98),Z3868,Z652⟩,⟨(R u18 Z972 18),Z2226,Z4017,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),(R (R Z2513 u53 53) u57 57),(R Z4102 u62 62),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1404,(R (R Z2646 u119 119) u123 123),(R Z4143 u53 53)⟩,⟨(R u65 Z437 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3220,(R u65 Z437 65)⟩,⟨Z781,Z2041,Z3925,Z781⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2267,Z4042,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1490,(R (R Z2752 u119 119) u125 125),(R (R Z190 u66 66) u84 84)⟩,⟨Z524,(R u34 Z1813 34),Z3495,Z524⟩,⟨Z815,Z2106,Z3952,Z815⟩,⟨Z1182,Z2367,(R (R Z4064 u29 29) u62 62),Z1182⟩⟩,⟨⟨Z288,Z1542,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z288⟩,⟨Z608,Z1905,Z3756,Z608⟩,⟨Z922,Z2170,(R (R Z3978 u57 57) u79 79),Z922⟩,⟨Z1273,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4085,Z1273⟩⟩,⟨⟨(R Z352 u79 79),(R u34 (R u1 Z1669 1) 34),(R (R Z3013 u90 90) u114 114),(R Z352 u79 79)⟩,⟨(R Z694 u142 142),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3900,(R Z694 u142 142)⟩,⟨Z1023,Z2231,Z4021,Z1023⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2539 u81 81) u114 114),Z4108,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1418,(R u120 Z2678 120),(R Z4153 u53 53)⟩,⟨(R u65 Z446 65),Z1778,(R (R Z3226 u125 125) u128 128),(R u65 Z446 65)⟩,⟨Z785,(R u120 Z2047 120),Z3931,Z785⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2275,(R Z4049 u62 62),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1499 u95 95) u125 125),(R u86 Z2788 86),(R u65 Z226 65)⟩,⟨Z546,(R u98 Z1836 98),Z3559,Z546⟩,⟨Z821,(R u34 Z2128 34),(R Z3960 u62 62),Z821⟩,⟨(R u86 Z1210 86),Z2371,Z4068,(R u86 Z1210 86)⟩⟩,⟨⟨Z309,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2948,Z309⟩,⟨Z613,(R u34 Z1923 34),Z3800,Z613⟩,⟨Z961,(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3985 u29 29),Z961⟩,⟨(R (R Z1282 u81 81) u90 90),(R u111 Z2462 111),Z4092,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z386,(R u98 (R u65 Z1695 65) 98),Z3071,Z386⟩,⟨Z701,Z1988,Z3906,Z701⟩,⟨(R u86 Z1057 86),Z2242,Z4028,(R u86 Z1057 86)⟩,⟨Z1369,Z2594,(R Z4113 u62 62),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1439,(R (R Z2697 u84 84) u114 114),(R (R Z4159 u53 53) u57 57)⟩,⟨Z486,Z1792,Z3321,Z486⟩,⟨Z790,Z2055,(R Z3939 u62 62),Z790⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R u45 Z2298 45) u47 47) u173 173),(R Z4053 u29 29),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),(R u86 Z1528 86),(R u120 (R u86 Z2795 86) 120),(R u65 Z237 65)⟩,⟨Z558,(R u98 Z1840 98),Z3633,Z558⟩,⟨(R Z827 u79 79),(R u98 Z2151 98),(R Z3966 u79 79),(R Z827 u79 79)⟩,⟨(R u120 Z1217 120),(R Z2377 u109 109),(R Z4074 u53 53),(R u120 Z1217 120)⟩⟩,⟨⟨Z320,Z1649,(R (R Z2961 u123 123) u125 125),Z320⟩,⟨Z617,(R u98 Z1938 98),Z3848,Z617⟩,⟨(R (R Z965 u81 81) u84 84),(R u111 Z2214 111),(R Z4007 u53 53),(R (R Z965 u81 81) u84 84)⟩,⟨(R u18 Z1293 18),(R u111 Z2470 111),(R Z4098 u57 57),(R u18 Z1293 18)⟩⟩,⟨⟨Z397,(R u34 Z1721 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z397⟩,⟨Z720,(R Z2007 u119 119),(R Z3915 u57 57),Z720⟩,⟨Z1064,Z2253,(R Z4033 u62 62),Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4121 u57 57),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
