import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2088077 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524510375) (lf 116562394103954) (lf 3211625)) (node (lf 113811198697611) (lf 35737953558553) (lf 6510321749) (lf 548894)) (node (lf 6789122479188201341064) (lf 106115557171361) (lf 61030211084387) (lf 133053792796736)) (node (lf 123705863938193) (lf 1053954476615417994) (lf 7986798679) (lf 123705863938193))) (node (node (lf 13355786375) (lf 106114751783057) (lf 16443416725) (lf 9663922192)) (node (lf 7674638256168252850316) (lf 16711688377) (lf 53332488618016) (lf 15435874339)) (node (lf 102814874558603) (lf 1859779) (lf 129207784521898) (lf 16644595832)) (node (lf 30239724199943) (lf 14027432077) (lf 7315628093) (lf 30239724199943))) (node (node (lf 9597722763) (lf 16308920467) (lf 66526426882121) (lf 10200793112)) (node (lf 1243039678521843730) (lf 102816283967642) (lf 133606435250403) (lf 136351119769646)) (node (lf 6936696433977169445004) (lf 127007083520135) (lf 15839592656) (lf 128657893703776)) (node (lf 32438747504683) (lf 13893197967) (lf 3178789) (lf 32438747504683))) (node (node (lf 112710479126669) (lf 1499191) (lf 1008925627771322520) (lf 100066027552796)) (node (lf 100615582834823) (lf 4362592315) (lf 128108608643239) (lf 113262180548666)) (node (lf 53328528793617) (lf 14027399305) (lf 133605831098546) (lf 53328528793617)) (node (lf 7315234859) (lf 14027448465) (lf 3227973) (lf 7315234859)))) (node (node (node (lf 1138823) (lf 96768768688294) (lf 6241820755) (lf 3342701)) (node (lf 927837190347636870) (lf 66524279136281) (lf 6510321693) (lf 15033171998)) (node (lf 7969822190145161576584) (lf 106115490054320) (lf 495455339820105802) (lf 704579)) (node (lf 123708011454617) (lf 5167996941) (lf 66528440393785) (lf 123708011454617))) (node (node (lf 11208417415) (lf 105564995960976) (lf 531473140380483654) (lf 102264245534736)) (node (lf 5570453523) (lf 33539064487979) (lf 15101304993) (lf 100067235512366)) (node (lf 102264984453258) (lf 1679555) (lf 15906717900) (lf 126457662455886)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 7248511036) (lf 127005875364007))) (node (node (lf 10403045515) (lf 133603213598867) (lf 53332287332377) (lf 105563317338136)) (node (lf 117108525703317) (lf 4362575931) (lf 827491) (lf 13087719478)) (node (lf 8117414155484147122316) (lf 1646665) (lf 1990771) (lf 15704342629)) (node (lf 90068884478223274941366282) (lf 53331750412365) (lf 3309861) (lf 90068884478223274941366282))) (node (node (lf 17043571204107) (lf 4353710855362368126998) (lf 6174687306) (lf 13087506460)) (node (lf 100065759912070) (lf 4228341815) (lf 127558852821158) (lf 126456320278586)) (node (lf 53328528777241) (lf 1663051) (lf 136905641320661) (lf 53328528777241)) (node (lf 4094009357) (lf 15101206729) (lf 3162439) (lf 4094009357)))) (node (node (node (lf 1597579) (lf 1450033) (lf 7852433429) (lf 3277173)) (node (lf 97316511015053) (lf 11511308765289750265880) (lf 123160135106716) (lf 16643981342)) (node (lf 2080612379) (lf 1597507) (lf 495454789460115498) (lf 1597541)) (node (lf 1008911880453030032) (lf 6241755149) (lf 545000433883217976) (lf 1008911880453030032))) (node (node (lf 40134926082057) (lf 63225878437907) (lf 531472590289027094) (lf 113259361976336)) (node (lf 12013723795) (lf 279255615845777434) (lf 123709890961569) (lf 13087653934)) (node (lf 3394471143134332092428) (lf 1745101) (lf 7449927759) (lf 15033172054)) (node (lf 126455515504774) (lf 495439944778072134) (lf 7919747134) (lf 126455515504774))) (node (node (lf 13624369291) (lf 2007219) (lf 136904298930389) (lf 123155503644696)) (node (lf 47830836387863) (lf 4362575917) (lf 1892455) (lf 12214640694)) (node (lf 18144022470681) (lf 5973352521) (lf 531488535422451762) (lf 133056342933606)) (node (lf 129205167022219) (lf 53331750363153) (lf 3211569) (lf 129205167022219))) (node (node (lf 43433863553039) (lf 101717107859607) (lf 1810525) (lf 126454307012636)) (node (lf 3246879176145877778452) (lf 4228309023) (lf 13282128667113555558440) (lf 12885450816)) (node (lf 35736342700049) (lf 7181295691) (lf 136355885498580) (lf 35736342700049)) (node (lf 61026184060971) (lf 8265082710607389065360) (lf 3211601) (lf 61026184060971)))) (node (node (node (lf 4765048839) (lf 35737416622097) (lf 14295916693) (lf 3187075)) (node (lf 114910844559497) (lf 106115288719513) (lf 1835214) (lf 12885426211)) (node (lf 2080595987) (lf 811075) (lf 129207851638955) (lf 15705071722)) (node (lf 811043) (lf 15906480331) (lf 136905573990584) (lf 811043))) (node (node (lf 109961364447366) (lf 12282388627) (lf 48934106603545) (lf 128652524994576)) (node (lf 14161436819) (lf 846779546229620890) (lf 1859683) (lf 11677769774)) (node (lf 121506572230805) (lf 56630687948871) (lf 15906709713) (lf 16241279062)) (node (lf 3825606697) (lf 14027448523) (lf 3326211) (lf 3825606697))) (node (node (lf 42333143965709) (lf 1548437) (lf 123709622395033) (lf 133051108442136)) (node (lf 30238650327047) (lf 106115557187741) (lf 61029808136231) (lf 136351656640566)) (node (lf 18144022437905) (lf 15638012103) (lf 134706483716275) (lf 136355683172466)) (node (lf 1053944579064422538) (lf 14027448521) (lf 3211577) (lf 1053944579064422538))) (node (node (lf 113809185431691) (lf 101167352037526) (lf 6510321693) (lf 11677319198)) (node (lf 119307817394327) (lf 292768064666533920) (lf 136904835915977) (lf 123158187999296)) (node (lf 88521223381137) (lf 129206509478091) (lf 8121147447) (lf 88521223381137)) (node (lf 4058562945784431853606) (lf 7718232147) (lf 3318163) (lf 4058562945784431853606))))) (node (node (node (node (lf 155655) (lf 97318524510351) (lf 133055068520594) (lf 3342697)) (node (lf 113811198697607) (lf 66524816023607) (lf 53332555767837) (lf 1597470)) (node (lf 7969714099905612644488) (lf 106115557105825) (lf 61030211084363) (lf 136352327729216)) (node (lf 123708011454621) (lf 1679437) (lf 7986798647) (lf 123708011454621))) (node (node (lf 10134610055) (lf 12953460911) (lf 9003002018649834406036) (lf 9663963152)) (node (lf 7674638256168252850312) (lf 16711622809) (lf 53332220182560) (lf 15704342563)) (node (lf 85772310036618) (lf 630857) (lf 1941613) (lf 13825130574)) (node (lf 56628540203047) (lf 15906611405) (lf 7785513052) (lf 56628540203047))) (node (node (lf 10403029131) (lf 102816619585683) (lf 48934106505241) (lf 95667712540696)) (node (lf 86321931657363) (lf 1548349) (lf 128658297348290) (lf 102266795671606)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 15839592624) (lf 133055940280416)) (node (lf 58827831877675) (lf 13893165199) (lf 3195173) (lf 58827831877675))) (node (node (lf 112159850864778) (lf 65424767508519) (lf 1117015867454554264) (lf 102265050841116)) (node (lf 819738705199775878) (lf 4362592311) (lf 128108608413863) (lf 12482953274)) (node (lf 53330676293663) (lf 15638143177) (lf 2007157) (lf 53330676293663)) (node (lf 4094042157) (lf 15101206733) (lf 3260741) (lf 4094042157)))) (node (node (node (lf 1204359) (lf 96768768688270) (lf 7852433491) (lf 3162479)) (node (lf 1187857) (lf 35737953443865) (lf 123709890928797) (lf 15435874334)) (node (lf 7969822190145161560200) (lf 106115490054304) (lf 495455339820105770) (lf 1597526)) (node (lf 123708011454609) (lf 6241787981) (lf 66528305946681) (lf 123708011454609))) (node (node (lf 13355901063) (lf 1466419) (lf 396364601467912214) (lf 105562780467216)) (node (lf 10403094675) (lf 279256166205636650) (lf 15101272273) (lf 102266258800686)) (node (lf 1286173) (lf 1745091) (lf 7449960551) (lf 128656685744206)) (node (lf 127005338427527) (lf 1695823) (lf 974959) (lf 127005338427527))) (node (node (lf 11476787339) (lf 1515699) (lf 66526963769417) (lf 13087473688)) (node (lf 14295474325) (lf 4094124077) (lf 860261) (lf 113261912113206)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 64329148424243) (lf 16241279077)) (node (lf 102816082649227) (lf 53331750412361) (lf 3326245) (lf 102816082649227))) (node (node (lf 17043571204103) (lf 4353710855362368028694) (lf 6174687258) (lf 113260167282716)) (node (lf 100065692762246) (lf 4228341807) (lf 127558852591782) (lf 128655343566906)) (node (lf 35736342732817) (lf 5302231115) (lf 16712114419) (lf 35736342732817)) (node (lf 7315365933) (lf 123709085524113) (lf 3211591) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 35737416622125) (lf 14564368595) (lf 3309941)) (node (lf 114909770817679) (lf 12953526455) (lf 123160135041180) (lf 11677319203)) (node (lf 1946378259) (lf 581699) (lf 130307900334283) (lf 15435874371)) (node (lf 319523) (lf 7315496973) (lf 545000433077911608) (lf 319523))) (node (node (lf 84122371432583) (lf 11289920813158002606098) (lf 1777753) (lf 9664380944)) (node (lf 14161207443) (lf 103916399648939) (lf 123709890896033) (lf 113261375242286)) (node (lf 88521223397525) (lf 116561924391106) (lf 7449927727) (lf 827478)) (node (lf 126456052375686) (lf 495439944778072078) (lf 3162371) (lf 126456052375686))) (node (node (lf 13624500363) (lf 1548473) (lf 123709622493337) (lf 10201374744)) (node (lf 47832447000599) (lf 4362575901) (lf 61029942616135) (lf 126456051843126)) (node (lf 18144022470673) (lf 5973286921) (lf 531488535422320690) (lf 136354877866086)) (node (lf 102266259726474) (lf 12396576851988690042896) (lf 3162419) (lf 102266259726474))) (node (node (lf 25840603750407) (lf 100617327796375) (lf 6510321749) (lf 128653330300956)) (node (lf 3246879176145877778440) (lf 4228243487) (lf 13282196222757233557544) (lf 13087801408)) (node (lf 53328528744465) (lf 5302214667) (lf 8121147507) (lf 53328528744465)) (node (lf 61026184060967) (lf 1728595) (lf 3244369) (lf 61026184060967)))) (node (node (node (lf 9597689991) (lf 35737416605713) (lf 14832836821) (lf 3219847)) (node (lf 114910844690577) (lf 136902151184567) (lf 1843297) (lf 13825064995)) (node (lf 32437673615371) (lf 1630403) (lf 129758144512202) (lf 16241279043)) (node (lf 1315106069726691362) (lf 13758980237) (lf 136904768684216) (lf 1315106069726691362))) (node (node (lf 1138699) (lf 16308953267) (lf 53332287348809) (lf 133050571571216)) (node (lf 1220629) (lf 103366643826858) (lf 63229100089443) (lf 126455514972206)) (node (lf 121506572230797) (lf 98531217785703672605851654) (lf 15906709681) (lf 16643981398)) (node (lf 3825541129) (lf 14027448519) (lf 3350935) (lf 3825541129))) (node (node (lf 9887797121270329483274) (lf 2007229) (lf 136904298930329) (lf 136349643374616)) (node (lf 47830836371463) (lf 12685107357) (lf 4353927054535982596166) (lf 105565599039546)) (node (lf 35736342749209) (lf 13490512009) (lf 134156727894226) (lf 35736342749209)) (node (lf 3288703019) (lf 114912858284177) (lf 3350935) (lf 3288703019))) (node (node (lf 96216999387271) (lf 100617260679318) (lf 761941) (lf 12214255646)) (node (lf 119307280490633) (lf 292768064666468384) (lf 16712016073) (lf 12885729344)) (node (lf 106113677893785) (lf 129206375243915) (lf 7986896999) (lf 106113677893785)) (node (lf 4058562945784431853582) (lf 5839151123) (lf 3162467) (lf 4058562945784431853582))))) (node (node (node (node (lf 155659) (lf 97318524477583) (lf 1744981) (lf 3244397)) (node (lf 783705509597364358) (lf 31339772715033) (lf 6510321741) (lf 13825064990)) (node (lf 7969822190145161576596) (lf 106115288670369) (lf 61030211084331) (lf 13825065027)) (node (lf 106113677861009) (lf 5436448843) (lf 7986667575) (lf 106113677861009))) (node (node (lf 11208351879) (lf 11879702673) (lf 65426915254355) (lf 95667175669776)) (node (lf 7674638256168252833928) (lf 136902151184537) (lf 15101305049) (lf 16241279011)) (node (lf 102265051635858) (lf 11953940565911115726914) (lf 13429720636300764741676) (lf 123159127523406)) (node (lf 88859811120682653817520134) (lf 14832738445) (lf 7785513020) (lf 88859811120682653817520134))) (node (node (lf 11476770955) (lf 133603213631667) (lf 66526426882073) (lf 100065759117336)) (node (lf 14295408787) (lf 35738222026797) (lf 133056343859394) (lf 105565330604086)) (node (lf 8117414157133615939732) (lf 927851487757353094) (lf 15839396016) (lf 136354475212896)) (node (lf 32438747488267) (lf 936862535504150670) (lf 3227941) (lf 32438747488267))) (node (node (lf 112160656171146) (lf 65424633258023) (lf 1117012018828214424) (lf 105563585773596)) (node (lf 83573018345606) (lf 4362592303) (lf 127008828350631) (lf 123157785346106)) (node (lf 18143888220177) (lf 14564270217) (lf 8121131123) (lf 18143888220177)) (node (lf 3288702989) (lf 123709085556881) (lf 3293509) (lf 3288702989)))) (node (node (node (lf 1597575) (lf 96768768655502) (lf 6241853525) (lf 3285391)) (node (lf 2951695242168969052172) (lf 66524816023593) (lf 123709890863261) (lf 15704342558)) (node (lf 1269787) (lf 106115489988768) (lf 495455339819909162) (lf 15033172035)) (node (lf 1008894837687255184) (lf 7315529805) (lf 545000433883349080) (lf 1008894837687255184))) (node (node (lf 13356032135) (lf 32439284424723) (lf 531473140380483606) (lf 9664225296)) (node (lf 14161191059) (lf 279256166205636634) (lf 15101272225) (lf 105564793733166)) (node (lf 3394471143134332141588) (lf 1679561) (lf 7449960527) (lf 133054732320846)) (node (lf 127005875298439) (lf 61028331806795) (lf 974911) (lf 127005875298439))) (node (node (lf 13624270987) (lf 1548467) (lf 53332287234073) (lf 113259898847256)) (node (lf 1237015) (lf 4094124061) (lf 893029) (lf 12214517814)) (node (lf 17044242358287) (lf 5973286983) (lf 65428660052019) (lf 16643981413)) (node (lf 129205167055019) (lf 53331750412305) (lf 3211559) (lf 129205167055019))) (node (node (lf 25840603766799) (lf 4353710854812276670486) (lf 6174621722) (lf 10469687324)) (node (lf 1253401) (lf 4228341791) (lf 127008761233574) (lf 133053390143546)) (node (lf 53328528777233) (lf 7181279307) (lf 16443662549) (lf 53328528777233)) (node (lf 7315234829) (lf 14027399313) (lf 3162443) (lf 7315234829)))) (node (node (node (lf 106662426919046) (lf 35737416622121) (lf 14832804051) (lf 3342709)) (node (lf 97316510998665) (lf 12416639129) (lf 121510263619740) (lf 12214255651)) (node (lf 3959660571) (lf 614467) (lf 130307900334251) (lf 15436636262)) (node (lf 352291) (lf 14027432139) (lf 136905574121688) (lf 352291))) (node (node (lf 110511187435657) (lf 11289920815357025861650) (lf 53332287348821) (lf 123154966773776)) (node (lf 12013756563) (lf 103916399648923) (lf 123709622460577) (lf 11677646894)) (node (lf 103914654638235) (lf 1630279) (lf 7449731119) (lf 15435874390)) (node (lf 3288670247) (lf 495439944778039310) (lf 3187075) (lf 3288670247))) (node (node (lf 7453250302387237781643) (lf 1515669) (lf 136903762026649) (lf 126454038577176)) (node (lf 30238650327059) (lf 4094009373) (lf 57731273252903) (lf 128655075131446)) (node (lf 35736342749213) (lf 14027399367) (lf 531487984525656114) (lf 133056611369066)) (node (lf 128654538793098) (lf 14027448525) (lf 3277107) (lf 128654538793098))) (node (node (lf 43433863667727) (lf 101167352135846) (lf 6510321741) (lf 133051376877596)) (node (lf 88520954929301) (lf 1581121) (lf 16712016103) (lf 113262583201856)) (node (lf 53330676293657) (lf 7181262859) (lf 8121147495) (lf 53330676293657)) (node (lf 61026049810471) (lf 5839167571) (lf 3293521) (lf 61026049810471)))) (node (node (node (lf 10134560903) (lf 35737416572945) (lf 16443449557) (lf 83572547584016)) (node (lf 7674566190327676371080) (lf 136901614297241) (lf 53332488683600) (lf 704547)) (node (lf 3959676955) (lf 1663171) (lf 129758144512170) (lf 16241942642)) (node (lf 1368103) (lf 14832771277) (lf 1121530463204868280) (lf 1368103))) (node (node (lf 2885787659) (lf 12550824083) (lf 66526963769431) (lf 136349106503696)) (node (lf 15944596496403) (lf 103366643826842) (lf 106993846205060452603936802) (lf 128654538260526)) (node (lf 103914654638221) (lf 127007486189767) (lf 15906513073) (lf 15033213024)) (node (lf 7046897705) (lf 14027448463) (lf 3326221) (lf 7046897705))) (node (node (lf 86321394720907) (lf 2007189) (lf 136903761928345) (lf 10469228572)) (node (lf 47832447049751) (lf 12953559197) (lf 4353927054535982596134) (lf 12482797626)) (node (lf 53328528793625) (lf 14564335817) (lf 134156727894194) (lf 53328528793625)) (node (lf 4094009387) (lf 15101206735) (lf 3178821) (lf 4094009387))) (node (node (lf 113809185431687) (lf 1515577) (lf 761933) (lf 12482723870)) (node (lf 119307817394313) (lf 292768064398032928) (lf 136355080093896) (lf 126456722931776)) (node (lf 123705863938201) (lf 129206509461643) (lf 7986896983) (lf 123705863938201)) (node (lf 4058562945784431820814) (lf 102158438002440724053245970) (lf 3309923) (lf 4058562945784431820814))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 5973385299) (lf 3309933)) (node (lf 927820697673220230) (lf 66524279136297) (lf 53332555702301) (lf 704542)) (node (lf 7969822186296669536392) (lf 869298094524989600) (lf 59930564976683) (lf 13826023502)) (node (lf 123705863905425) (lf 6241755211) (lf 2039929) (lf 123705863905425))) (node (node (lf 13355835527) (lf 12953460881) (lf 65426781003847) (lf 100065222246416)) (node (lf 1204243) (lf 1531963) (lf 15101305041) (lf 16643981347)) (node (lf 102265051635850) (lf 1646787) (lf 15906726093) (lf 13825253454)) (node (lf 100617059360903) (lf 15906480269) (lf 7785381948) (lf 100617059360903))) (node (node (lf 13624254603) (lf 133602945163411) (lf 66526963769429) (lf 102264782405656)) (node (lf 10537345173) (lf 35738222026781) (lf 133056612294850) (lf 12214362166)) (node (lf 8117414157133615939724) (lf 1035937878814244998) (lf 15570960560) (lf 15435874405)) (node (lf 58827831894059) (lf 1712209) (lf 3260709) (lf 58827831894059))) (node (node (lf 1171471) (lf 4353710855362368127014) (lf 1117015867454455960) (lf 10469531676)) (node (lf 100065759912082) (lf 4362592287) (lf 127558852821190) (lf 12483076154)) (node (lf 35736342732825) (lf 15638012041) (lf 13724918087124272316500) (lf 35736342732825)) (node (lf 7315267629) (lf 14027432081) (lf 3342661) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 96218677297294) (lf 7852466261) (lf 3309935)) (node (lf 2951695242168969052168) (lf 66524816023577) (lf 123160135106764) (lf 16241279006)) (node (lf 32437673631771) (lf 106115221553312) (lf 486447590205374506) (lf 15033983072)) (node (lf 1008911880453062800) (lf 7315628109) (lf 545000433883349048) (lf 1008911880453062800))) (node (node (lf 7305658333200028598407) (lf 63225878470707) (lf 531473140380385302) (lf 13087408144)) (node (lf 10403111059) (lf 279256166205571098) (lf 15101206689) (lf 11677491246)) (node (lf 3394471143134332141580) (lf 1745097) (lf 7449960495) (lf 136353267253326)) (node (lf 100067236438150) (lf 61028197556295) (lf 909375) (lf 100067236438150))) (node (node (lf 11476885643) (lf 1466517) (lf 66526963769369) (lf 10201251864)) (node (lf 30238650343447) (lf 35738221912093) (lf 958565) (lf 123157516910646)) (node (lf 1318945) (lf 7047028807) (lf 531488535422451794) (lf 128658296356966)) (node (lf 129204361715851) (lf 53331750395921) (lf 3326251) (lf 129204361715851))) (node (node (lf 43432789811215) (lf 101717107957911) (lf 5503533082) (lf 123155772080156)) (node (lf 31338296188951) (lf 4228309039) (lf 1908841) (lf 136351925076026)) (node (lf 53330676293661) (lf 5167996939) (lf 16712114389) (lf 53330676293661)) (node (lf 1433647) (lf 15101206673) (lf 3342667) (lf 1433647)))) (node (node (node (lf 1105927) (lf 26941189333009) (lf 16443416787) (lf 3252619)) (node (lf 97317584773257) (lf 16711622839) (lf 1843407) (lf 12482723875)) (node (lf 32437673615379) (lf 680003) (lf 130307900137643) (lf 15704342595)) (node (lf 417827) (lf 14832738507) (lf 136905574121656) (lf 417827))) (node (node (lf 109960827576454) (lf 12550856883) (lf 66526426882133) (lf 126453501706256)) (node (lf 14161240211) (lf 102816351084699) (lf 1013430876934635680) (lf 123156980039726)) (node (lf 121506840682651) (lf 47834058006599) (lf 13503516619794991923246) (lf 15704342614)) (node (lf 3825541159) (lf 495439394686681102) (lf 3285391) (lf 3825541159))) (node (node (lf 1155085) (lf 2007225) (lf 136904298930377) (lf 128653061865496)) (node (lf 47830836371475) (lf 12953559227) (lf 61029808365639) (lf 133053121708086)) (node (lf 53328528793629) (lf 14564270279) (lf 134706483716307) (lf 136355146301546)) (node (lf 128655344099466) (lf 114912858316945) (lf 3326259) (lf 128655344099466))) (node (node (lf 96216999387275) (lf 101167352135830) (lf 794717) (lf 136349911810076)) (node (lf 101715631349911) (lf 292768064666533936) (lf 15638257865) (lf 12885606464)) (node (lf 53330676293649) (lf 99740291179273090748661770) (lf 8121147479) (lf 53330676293649)) (node (lf 2287612463763440320526) (lf 7718215763) (lf 3162451) (lf 2287612463763440320526)))) (node (node (node (lf 11208302727) (lf 11215841098488869093392) (lf 16443482325) (lf 85771570872336)) (node (lf 7674638247921714299016) (lf 12953526425) (lf 53332488683552) (lf 15033172003)) (node (lf 102814874558611) (lf 1728707) (lf 129758144315562) (lf 16643981379)) (node (lf 30239724216359) (lf 15906513101) (lf 7852499005) (lf 30239724216359))) (node (node (lf 5033385995) (lf 16308986035) (lf 53332287348761) (lf 85772107743256)) (node (lf 1243039678253408274) (lf 103366643761306) (lf 106994141370980030466244642) (lf 133052584837166)) (node (lf 121508719763613) (lf 113812943986823) (lf 15638077617) (lf 126458870415456)) (node (lf 1400875) (lf 13893198023) (lf 3277077) (lf 1400875))) (node (node (lf 112710479093899) (lf 1098981675520901268) (lf 1117015867454554312) (lf 95667980976156)) (node (lf 100615582834835) (lf 105565801365660) (lf 4353927053985891008550) (lf 13087752250)) (node (lf 35736342749201) (lf 15638077641) (lf 134156727763122) (lf 35736342749201)) (node (lf 3020251149) (lf 123709085573265) (lf 3195205) (lf 3020251149))) (node (node (lf 113811198713999) (lf 35737953558569) (lf 761885) (lf 12885426206)) (node (lf 119309428007049) (lf 106115557171377) (lf 1925227) (lf 128655746220096)) (node (lf 106113677893777) (lf 927853687049044106) (lf 7986896951) (lf 106113677893777)) (node (lf 4058562945234340462606) (lf 133604958691475) (lf 3342691) (lf 4058562945234340462606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ea3adc35d0665 0x86417e475d80da 0x1d8608682bc8ebf 0x1aa23b1c4c109cd) (w 0x128a3b2c2e505c6 0xc8428d476782c6 0x15e42c74769863a 0x1db60bb84a28ed7)) (q (w 0xf6e1eb83db0665 0x7e23b7c1cd041d 0x69c13c47718346 0x91415d477381c2) (w 0x19e40e6867c8eeb 0x1de606f82768eef 0x1ab23bdc4ef0b19 0xbc433f477d85d6))) (q (q (w 0x15dc39a477f8d8a 0x160439d47818aea 0x1ad23c1c7810ea6 0x1b623c2c6c10aee) (w 0x1b323c3c5770b0a 0x1e263c3873b0af2 0x1e2e2ba85790da5 0x1e2c36c85830ea5)) (q (w 0x1e360e381fa8f17 0x1e3e0b1815f0c69 0x1e4617282e10d55 0x174a3c9c2490029) (w 0x8cc2e085d38c32 0x138c27e47958336 0xb2417b479786b2 0x1d8616187608f33)))) (q (q (q (w 0x58c3cdc2c905f1 0x1e7e27a85428f3b 0x1bf427a81a909d1 0xbea3d0c6ad0d8a) (w 0x88c18747a385ce 0x1e9e0be86888f4b 0xbea3d4c70b0029 0xba433e47ab85c2)) (q (w 0x47c090801485d3 0x1ebe37980148f5b 0x523d8c70f0029 0x3c09247b38dbe) (w 0x8ac1564125824e 0xb84176867e824f 0x1ede05780ea8f6b 0x1ee637b85850d89))) (q (q (w 0x1eee33d85850d0d 0x1cea3dec6c90029 0x1efe37b86cd0506 0x1b623e0c1a904f5) (w 0x1f0e36786cd087a 0x1b3c37c82830e89 0x176430d85c28f8b 0x15dc3a247c78336)) (q (w 0x16dc2ea47c98e62 0xc9211ac5c7046a 0x15dc37745b78bba 0x15dc34845d58dc6) (w 0x116c3c447cb8d0e 0x19ec2bc86908f9b 0x66c2dd85ca8f9f 0x172e19285e70b77))))) (q (q (q (q (w 0x1f460e58081041d 0x19ea3e9c049041d 0x15ac2cc47d585c6 0xaf402782ba8faf) (w 0x1adc0e587b08fb3 0x1f760e682088fb7 0x147a3efc2ef0d59 0xb8c36747e1839a)) (q (w 0x15cc38047e38df2 0x15e43a247e58e06 0x15f438047e78d9e 0x88c18447e98dee) (w 0x1fb6260851c8fd7 0x11aa3f7c4c10ac1 0x13d434547f187f2 0x1fd627a87348fe7))) (q (q (w 0x16623fbc4f50d75 0xc2c22d87f984b6 0xd1a3fdc2990312 0x93413a47fd8636) (w 0x19e417686aa8fff 0xbcc175867c9003 0x6a427548039002 0x201e0d4820e900b)) (q (w 0x202634585310d09 0x1a32405c3f90ea1 0x83a406c6850a5a 0xb4c32f480f8396) (w 0x204e16986729023 0x205635685350de9 0x205e33f82e50cf1 0x205c17382f30d59)))) (q (q (q (w 0xc6c19084ec902f 0x206e17382fc9033 0xa4240ec4f51011 0x1f4c15f47c78f8e) (w 0x1ac400a47d38396 0x208621786f6903f 0x208e39185310e69 0x1a32412c7070029)) (q (w 0x19ba413c68f0976 0x72c10548298222 0x7f2416c0811057 0xd7c27e482f85e6) (w 0x1ce2418c5450a86 0xaea419c5810af6 0x90c13b4835846e 0xd8c2a3483781be))) (q (q (w 0x10f4360483986ba 0x14bc3a0483b8d6a 0x11fc337483d8d6e 0x21062b28590907f) (w 0xaba421c2d305f1 0x211e1668845838e 0x1642424c2bd0dc9 0x8bc156484b888a)) (q (w 0x213e12182bc909b 0x1542428c44f0b21 0x94c15e4853845e 0xb342d448558496) (w 0x21660df81fe90af 0x16ca42dc1d50581 0x1c2e0885d8c32 0x1594348485f8336)))))) (q (q (q (q (q (w 0x218e16182bc90c3 0x7f2432c0cf04d5 0xb342d348678422 0x16d42d9800690d3) (w 0x16d6115826c8b67 0x2142435c2c30b51 0x158c2d248518512 0x21be11782aa90db)) (q (w 0x82c438c1bf055d 0x21d610882fa90e7 0xbe243bc22b04d1 0x21ee15e88798586) (w 0xbf243ec19d04d5 0xa0c32d487f8422 0x71c36048818502 0xa0c35648838dde))) (q (q (w 0xb0c2d348858d52 0x22261448590910f 0x16a2445c3d90665 0x144290488d8a46) (w 0x148c2d2488f809e 0x224e446851e9123 0x136025804d0a41 0x99a44ac28305f9)) (q (w 0xa0c33f4897845e 0x1bcc14187209133 0x22760d181fc9137 0x1ad244fc0cf04d1) (w 0x13dc2a04845908a 0x228e16182fa9143 0x17742fbc6190bed 0x17b630c85ec914b)))) (q (q (q (w 0x164a453c4ef0b25 0x158c2c748a9888a 0x22b614487029157 0x1992457c33d09cd) (w 0x106c19948b1859a 0x22d627e85409167 0x153a45bc4570665 0x148c2d148b98aca)) (q (w 0x165412b859a9177 0x22fe2b2858e917b 0x1c0a460c22f0aa5 0x12e428448c38b32) (w 0x231e3258014918b 0x232618782530619 0xc94003885d0bb9 0x232e116885e90bb))) (q (q (w 0x9ea466c3e90665 0x91416048cf848a 0x234e2b185a691a3 0xd1246ac47f0b51) (w 0xcc424948d786ae 0x107c2ad44918922 0x236621f849e8927 0x172a11ac2350335)) (q (w 0xa34208839303da 0x4b409785a70b52 0x15e442848db85f2 0x2376122856090a3) (w 0x9da46fc4e50989 0xb2415642398472 0x15cc2d848e185da 0xdac1b9885c91c7))))) (q (q (q (q (w 0xb4c08888da86d7 0x13042ad437382aa 0x239608782ae91b7 0x151a473c3a30a51) (w 0x5ec18548e989ea 0x23b608e846c91d7 0x23be1fd83f510b9 0x23c622c84530665)) (q (w 0x23ce10884ef0a8d 0x23d614782fd0b26 0x233245bc451116d 0x44423648cd87c6) (w 0x239c2a048f786e2 0x23ee1b8851091f3 0x23f6128825b0575 0x164a47fc3cd0945))) (q (q (w 0x10fc2174901889e 0x54c31f490381a2 0x6c01c49058c3a 0x11b2483c0a50142) (w 0x10f4214490988ee 0x243629a85b09217 0x1582487c2450ab9 0x1572488c55b04a2)) (q (w 0x15b42ad49138476 0xc3a48bc4c1122b 0x34c2174919844e 0x1bc1e683b29237) (w 0x247e1e38546923b 0x1662490c2f10b61 0x37421749238496 0x249e23b849e924b)))) (q (q (q (w 0xf841e2492982ba 0x24b623c849e9257 0x16c2497c1d111a1 0x113c24f49319006) (w 0x9142b6855e9267 0x1ab414f8918926b 0x5840b186430c4a 0x249c49bc14f02ba)) (q (w 0x125c33c86b71076 0x24ee29885b09273 0x24a433c493d8d76 0x22dc22a86b70c86) (w 0x15a42af89230866 0x24c2494c3310d62 0x1acc2988575126a 0x24c449086a89263))) (q (q (w 0x1acc29885750cf2 0x179e2f383249243 0x24a436089391241 0xbc435449218d76) (w 0x24c601684e89253 0x227a48bc9171241 0xf1c250489f85e2 0x24d629c85949243)) (q (w 0x136a49fc4770939 0xa7c18749418972 0xec619c83b09287 0x251616681150559) (w 0x12724a3c175093d 0xa742cc4949878e 0x253613e858e9297 0xc2a4a7c4451111))))))) (q (q (q (q (q (q (w 0x11fc23649518312 0xac13c49538cbe 0xd1c1e24955805a 0x255e219849e868f) (w 0x9d413b80290361 0x256e068842e92b3 0x200c17882450d51 0x257e293833292bb)) (q (w 0x11aa48bc6b1122e 0xce42144961823a 0x17ec30c85dc92c7 0x10fc4a345dd864a) (w 0xa8c15086430d5a 0x1ad420b84130b32 0x1ac4293833308ee 0x24dc24f45fb922e))) (q (q (w 0x11dc2fd883b0cf2 0x259e40b85b092cb 0x10a24b4c5990542 0x14f4187496b8b02) (w 0x205c14f8189096e 0x25ac22286430b62 0x1acc19c89690d82 0xfcc4b286b7092e)) (q (w 0x160420a84170826 0x1ac429383330d6a 0x1ada4b2c6bb122e 0x14c435984970bf6) (w 0x127a2fdc6bb12ca 0x11dc2fd89699076 0x125c33c86b7126e 0x1aec4b285310d66)))) (q (q (q (w 0x259615085988bf7 0x14824b5c0b304ed 0xac13d496d86d2 0x74c290496f89da) (w 0x244e2b5891292e3 0xd122f0c5e10649 0x25ce27384e9005a 0xd0c276497589de)) (q (w 0x25e608e82ae92ef 0x25c24bdc4f50b29 0x6bc276497d86fe 0x25f4004834512ff) (w 0x24e4260823b047e 0x104c20b855d12f6 0x245c35885270666 0x11a22fdc5fb0982))) (q (q (w 0x434235491788ee 0x25f623b84a09273 0x157a4c0c11d0561 0xc924c1c56b0476) (w 0x15ac2af45e58bca 0x261e1f38544930b 0x22d24c4c1630cf1 0x10cc491498b87c6)) (q (w 0x24dc2b5855f093e 0x263635b84770cf2 0x9344c7c4ad0615 0x15ac150855f0b32) (w 0x1acc2c0853112ce 0x1aec4c684970d6a 0x189403783b492cf 0x22964528324931b))))) (q (q (q (q (w 0x9a24c8c2fd0d59 0x454236499381ba 0x25264a488b4932b 0x19e24cbc189102d) (w 0x58c24f495d92ba 0x146c029837e9333 0x24a433c499b8a3a 0xfbc1e3898c9253)) (q (w 0x14c419c88b5131b 0x1aec24b86b30cf2 0x20ec23b8948933b 0x259c35a899d0d6e) (w 0xb6415e49498bf6 0x2676277854292cf 0x25244cfc4c11221 0x268627a85409293))) (q (q (w 0x197c4d1c11108d5 0x269e14082fc934b 0x26a613b802904e9 0x22d44d5c29b0b31) (w 0xce417886a9131a 0x125c3598679102e 0x104c35d85fb0b5e 0x25243588333082e)) (q (w 0x125c49d86b2931b 0x1aec35a8581131a 0x131619084c4931b 0x100246fc31b11bd) (w 0xc6c1a24401863e 0xdfe18e837e868b 0xe02201c31f0805 0xc6c46b4381863a)))) (q (q (q (w 0x6560ca81c891af 0xdda0e4c4cb09e1 0x132c2794377862a 0x13c626785668997) (w 0x1492119c1970465 0xc5c1fe44f3899a 0x6960c981a487fb 0x12f219dc3130675)) (q (w 0x66425f44bd8332 0x14961708798897f 0x1e722b3c1970f29 0xbc4134479585ce) (w 0xdae18a836a8f33 0x23ba3cec2ed11c9 0x161449248e5862e 0x26b62c285b091df))) (q (q (w 0x1a1b9c2e706e5 0x17040cd40078b72 0x17062e1819a8b73 0x66a2e1c5c50335) (w 0x17240cd45c58b8e 0x171e2ef83248337 0x14da192c5e30649 0x182c29b45c98c1e)) (q (w 0x177e30c85e88a6f 0x170229bc6190a6d 0x186c2e345c18c36 0x170e30b85c28b8f) (w 0x17122f0c6170bc1 0x183419245c58c1a 0x178e2fc85f4864b 0x16f22f2c5f90bc9)))))) (q (q (q (q (q (w 0x176c2e745bd8bb6 0x175e2ed85d68b9f 0x12f2003c5db000d 0xc6425f44bd8632) (w 0x12f626484bc8633 0x130a18cc4c90631 0xc8400a44bf8642 0xc4618880148bb7)) (q (w 0x522f4c7110029 0x1c5400a45f58d06 0x182e38e80148bf3 0x52306c6690029) (w 0x1c6400a460f8e42 0x186631780148c2f 0x23fa175c2eb108d 0x16544c5461b82c2))) (q (q (w 0x10a426d843309de 0xfcc2fd855d0972 0x1aec2c08949131a 0x110421b85e489b7) (w 0x10c40a683b68e23 0x146c1b4814d88de 0xfcc2fd84db0aae 0x100405c85810cf2)) (q (w 0x14c44a4898d0662 0x1ad424b86b30672 0x37421844db8d76 0x262e05c8400908f) (w 0x6bc4c6c25704ed 0x2e41a2855d09da 0xcc4200800b0166 0x146c029849706fe)))) (q (q (q (w 0x252426d84c10fda 0xdc41d844db8bf6 0x2e42ae43b18a56 0x16c24d7c55b0802) (w 0xa3c42149b18a56 0x13c0ea49b38cbe 0x3c05b885a936b 0x169c3b0846a90b7)) (q (w 0x26de16487aa8ec3 0x11ba4dcc11d0559 0x26f608e89bb86e2 0x124a4dfc7110335) (w 0x105c2b04493882a 0x26cc32149c18aba 0x62c0c381810d5a 0x12dc3608625029e))) (q (q (w 0x10742b483c700de 0xfcc2ad83b1076e 0x124c4e0895d029a 0xdc42c086790a56) (w 0x23dc32f46258672 0x125c3598471091a 0x216c20049b38cf2 0x257440185611387)) (q (w 0x130c31285b1138b 0x1acc2c0852b0d62 0x1af435d86b5092e 0x3743cc44c389b6) (w 0x26ce4d986bc8c4b 0x15024e3c52d0b61 0xa3c17c49c98a52 0x273602281429397))))) (q (q (q (q (w 0x23524e7c2d10b75 0x271c35e48d5859a 0x274e2b4897a93a3 0x254a4eac47f11ed) (w 0xb0415d810d05b2 0x254e25c8511037e 0x200c4ae88171382 0x16c435e83710a5a)) (q (w 0xccc26189d30f0a 0x125c359852d0d62 0x11b24ebc4db0d7a 0x1aac08e82ad0b42) (w 0x26b43548509048a 0x157c25c822b12ba 0x275c209841d0ab6 0x1acc33c852d06e2))) (q (q (w 0x1ac419984970d6a 0x205a284c4db0d7a 0x25744e2880312a6 0x254e25c89748b43) (w 0x16824aec0b30801 0x136c35e83710a5a 0x25d611488e88b43 0x60c0c085b10f0a)) (q (w 0x26cc25b89d50cbe 0x19e429683e30b42 0xcc426184970d66 0x168626d86bd0a12) (w 0xc2a4d9c1ad04f1 0x119414c89c585ae 0x27662b5859693af 0x1aa44eb84f50536)))) (q (q (q (w 0x19e4401881705e2 0xc2a4ebc4c3095a 0xfcc2af49db853e 0x277e16e89da93bb) (w 0x148c462446588ca 0x231627a854112e6 0x14b425686b108ca 0x1acc4ea865f06e2)) (q (w 0xf8c19885a1092e 0x1af426186790a12 0x674275446589b6 0x164c135833509de) (w 0x1aa444280dd11de 0x14440df88fc910b 0x270c488855f0972 0xa342b34511848a))) (q (q (w 0xfec2af85630b22 0x11bc11581c307e6 0x47416482ad055e 0x221413085110d56) (w 0x152435c86c10f0a 0x231435686b50d7a 0x19e4296837108ca 0xf8c4eb84970d66)) (q (w 0x130c35885a10866 0x136c35e85090662 0x130e147859088cb 0x136e15e89b50575) (w 0x23e2284c4e104e9 0x21d42a3451189ea 0x11444e945a189ea 0x231625d854e910b)))))))) (q (q (q (q (q (q (q (w 0x19e44dac3f91345 0x12e42a749c38d6a 0x27864d1867893af 0x270a4f1c27d0615) (w 0xccc245865f08e2 0x270e23286bf0d62 0x15124f2c54b08d5 0x11aa4f3c5a90a46)) (q (w 0x27944a249e9822a 0x279608a82cd0b4e 0x1d863b0822b0aa5 0x11144f5c0d10859) (w 0x27be321867913db 0x169a4f8c9ed0c85 0x148c28d49f385a6 0x27de4f5867893eb))) (q (q (w 0x15cc1fc899713dd 0x15cc1fc89ec932f 0x27e62b989f693df 0x21024fdc0250029) (w 0xb5c4ed49fd8ae6 0x205c40189f113ff 0x25ca500c6790d6a 0x275c501c99b0a72)) (q (w 0x14c429686bb0d7a 0x153a502c5650b62 0x282625c8a078ac6 0x1ad41fc8a011409) (w 0x1ac424b84b70d66 0x1afc36085731386 0x10cc4fc4a0188ca 0x119435f86b507f2)))) (q (q (q (w 0x153c4a9858c93f3 0x27e432149538ae6 0x1ac41998a0108a6 0x11fc4da49f98d82) (w 0x36c06b836a936b 0x16c423783af0862 0x5f433c865f0222 0x1ae422284410c86)) (q (w 0xebc21440d78d26 0x197c08885b108de 0x280606b817d0cf2 0x35c50089f70c85) (w 0x1acc2b983f9132e 0x179430340d7892e 0x27de0f5899789e6 0xccc20280d70d69))) (q (q (w 0x35e23286bf0d62 0x27e24b1c3f912c5 0xbf206bc6c101ae 0x11fc43449f984fa) (w 0x2806086846e90d3 0x1662502c8e30d81 0x1aa414d8a0b8ade 0x283633c881705e2)) (q (w 0x1aec4bd8a091405 0x1acc25b85b10a62 0x1ad41fc857d092e 0x270c50684650d7e) (w 0x1ac419980d708a2 0x1acc2be8a0d13a2 0x119435f84970d6a 0x1ac419980d708a2))))) (q (q (q (q (w 0x280e23f89a29387 0x205c0c18a098cbe 0xfe435a4a0d8cf2 0x270c23286bf141a) (w 0x15362a68944941b 0x2782507c27d1085 0x197e0c1865f08fe 0x16c42d085310d75)) (q (w 0x25d435d48119022 0x20440c085b10a62 0x15f41fc865f0d5a 0x53c06b84af0d6a) (w 0x119435f8a0d1386 0x166206bc4970d66 0x11fc4f2465f8ac6 0x11c424689a49023))) (q (q (w 0x119435f83f901ae 0x26941f184b6934b 0x269606b86b50cf2 0x270e504817d13e1) (w 0x15cc35a867907f2 0x269423286bf0d82 0x149c3bd8540934b 0x1aea3bdc5650ae6)) (q (w 0xdc40a6833912a6 0xfe43bd86bd0a5a 0x1ac425586b50cf2 0x10cc2b986b301ae) (w 0x1b0423286bf0aca 0x5bc24f4953934a 0x229645283fc934b 0x16c423483ad0939)))) (q (q (q (w 0x6f60de81c893c3 0x238a0e4c3f913c1 0x15942d149e58a5a 0x26244ed86ac93e3) (w 0x169c0f584f29313 0x181427949db8b46 0x283612882bc9413 0x2622508c14f0941)) (q (w 0x26262b285a70586 0x1282509c3f308d5 0x18144ed49899312 0x1ae41e48a158bc2) (w 0x262250bc52d0d5e 0x112c2b28a171422 0x113c3218a05088e 0x89c18649898d82))) (q (q (w 0x17841fb84689423 0xf2c1e489db0c0a 0x12742b2852d075a 0x281436086af0d72) (w 0x12f42a843c99312 0xf2623b83c887ef 0x150a302c32d1335 0x9da4c4c54506be)) (q (w 0x267c49e499b852a 0x27841f983c90d7e 0xf263c289d11076 0xf224edc4c10a35) (w 0x6f42c843c988ee 0x6f62e386010b1a 0xb442d281e705f5 0x27860b182f88c03)))))) (q (q (q (q (q (w 0x2816276835909d1 0x126250bc27d05f1 0x93415f4a198756 0x48415f4a1b8582) (w 0x190a50fc1d1143b 0x2886219845913d6 0xdac19c80db0861 0x154c23784bd0462)) (q (w 0x11ec2f285fd0a9e 0xd2408e846b08fa 0x1abc35c89530cf2 0x159427f83ab0d26) (w 0x1adc35a878507f2 0x274435f86c10792 0x157206dc6ab0f0a 0x2cc05c81af131a))) (q (q (w 0x28143b18401005a 0xcbc260899f09ee 0x11943c2893d0463 0x27441e486b701b6) (w 0x3c20040db8f0a 0x11c43b0436b86fe 0x1adc4e186c08d57 0x1ad41fc87850792)) (q (w 0x1d8435584b68ec3 0xfe44a983e91442 0xeac35f85650cf2 0x36c3c286b50d82) (w 0x169a06dc3c90d6e 0x11fc1b9458b8b16 0x1aae3c2893c86e7 0x1aac27b82311391)))) (q (q (q (w 0x36c232832d07d2 0x216a06dc3c90d6e 0x13dc4e442318172 0x91413a43c9865a) (w 0x1b062bb85b08d57 0x12823b0c5bb0c29 0x24842d047858912 0x216e14d83088b43)) (q (w 0x13a4273802d035d 0x9ec125827892a7 0x270e2198598931b 0xcca4e4c5270a35) (w 0x13e42734a2189f6 0x139c1ab89729447 0x117422a8332944b 0x28a627a88bc944f))) (q (q (w 0xe7620d839d0eb5 0x15023adc4fb1179 0xa942cd4a2b8a4e 0x28be1af88bc945b) (w 0x1aea518c36913e9 0x36a519c5311452 0xa5c2cc4a359452 0xaf251cc56f146f)) (q (w 0x28f616d8a3b846e 0x28d435d857b0b61 0x28ce35f80db1466 0x35a49ec4f51279) (w 0x1fda06bc32f0662 0x72435a47f78a62 0x11dc51984330d7e 0x28d611b82768393))))) (q (q (q (q (w 0x1afc0e4857d0d69 0x15ec4b141c98d6e 0x1ad42be893c92c7 0x28aa49ec6bf01b6) (w 0x22dc06b8a2b919a 0x28cc06d81c90d62 0x1ad42be89d1127a 0x15ac51b40d78d7e)) (q (w 0x24f62b585948393 0x24224e8c2c90b41 0x10cc2514a33823a 0x26ce07089b2946f) (w 0x157a51fc2450579 0x25ea520c56b047e 0x291635d8a438ad6 0x24f2523c24512b1))) (q (q (w 0x35c232845709f6 0x10a206bc0db1432 0xde419940db87f2 0x87c2e085d08853) (w 0x16dc2f68376843f 0x174627a81b088cb 0x17b613e82a51321 0xb444c8c21d0b75)) (q (w 0x1ab417c82fd1493 0x16641e9827d054a 0x179c2e385630be2 0x1a4c35786b9142a) (w 0x158c15185988d27 0x1284349838d0b46 0x254a349c4ff01ae 0xaf235cc59b053a)))) (q (q (q (w 0x292e1288a1584b6 0x272235dc9b10d75 0x15942d349c986f2 0x293e2e385ea949b) (w 0x13c2528c29b0615 0x23aa309c5e50c26 0x1d842784a53854a 0x168c20786128ec3)) (q (w 0x295e24f86b694ab 0x1aa2445c3d51115 0x117a52cc5850392 0xda52dc32d0662) (w 0x96c1854a5d803e 0x22ba530c25714bf 0x92416048af89ee 0x10fc349864294c7))) (q (q (w 0x127c219843b086a 0x1ae2349c6b70d6a 0x190c35d86b989ea 0x131c24f8433087e) (w 0x1adc35886930d7a 0x1a4e35a86bf0afa 0x1adc349883b124d 0x1a4e33c86b7126e)) (q (w 0xcca35dc4c10d71 0x15a42ab883b9392 0x151410885ed0b32 0x24f427d89490bf6) (w 0x10fc32184a1078e 0x1acc358849f0866 0x14ac522455781ae 0x10cc52c85b10d7a))))))) (q (q (q (q (q (q (w 0x1a4c35a855714ae 0x24dc35b89690d6e 0x15522abc6790d6e 0xd0c27545ed8456) (w 0x1ada321c1ad0bf7 0x154a2abc55708ee 0xcf451146938ac6 0x1af61fc842c8d63)) (q (w 0x1af249bc7930579 0x36a49ec57d01a2 0x125c35940db8afa 0x165a06bc55701ae) (w 0xfe423445578542 0xccc1d185408d67 0x25a652f85989293 0x29162548a238542))) (q (q (w 0x169a52bc25b0b2d 0x2bc0724a598912 0x299e260855c94cb 0x18a534c4b909b9) (w 0x197c2d3439b8736 0xa4059801494d7 0x29be496866094db 0x29c636a852d0d95)) (q (w 0x7ea539c1cf0a3d 0xa3c36c4a75837e 0x29e60e682c094ef 0x249a53dc04f0029) (w 0x13042904a7d889e 0x2a0621f84a294ff 0x16e2541c8750415 0xcca542c213042a)))) (q (q (q (w 0x2692543c48d0916 0x8540cd49a588f2 0x159445d4a898426 0x1b2445b86d90a82) (w 0x1b4c3b186d7065a 0x14b436a83570a62 0x189a545c36306ba 0x20e4112849d079a)) (q (w 0x1b3c29a86a90866 0x2664362449d9516 0x189c0ba88fe9333 0x20e411182250d8a) (w 0x289c22b86450d9e 0x1aa419684330d92 0x12040de48ff8a6a 0x6f629885ab090a))) (q (q (w 0x1b3c22c84c30c89 0x1b1c11186c5037a 0xd242d584330da2 0x159424e85350d52) (w 0x1d8c36b88ff0db2 0x14c4369852d0daa 0xd8c2a3836306ae 0x8140d741bd86ba)) (q (w 0x1b4c2758547004a 0xf142898540840b 0x6f4365835d040a 0x1b4c1ab836309ce) (w 0x19ec11189988693 0xd8c219849d8a8e 0x14bc354847706ba 0xafa1a4c3490daa))))) (q (q (q (q (w 0x127435448ff85b6 0x10cc23b83490a66 0x1b3a1a4c35d06c6 0x6f43658349092e) (w 0x1b542958204837b 0x179c10d8990840b 0x12761cc83c48693 0x296c27a82050a82)) (q (w 0x1b2c24b852b0da6 0x11aa102c6d50a5a 0x584493499188f2 0x296e03f86271333) (w 0x894362878f124d 0xe04029820b0446 0x1b3c1028a5b078a 0x1aa436584970cf6))) (q (q (w 0x10cc36a852f0a5a 0x89c16e830c840b 0x55c31386c50cc2 0x296e0a7816102c6) (w 0x1912545c9270cf6 0xfe43bd88f113d6 0x2a2c36786cd0cf6 0x16ac21986c90db2)) (q (w 0x13d4369477b840a 0x1b2c515853113d7 0x1b2424b8451116e 0x2a3454586ce951b) (w 0x1b5c10284330ef6 0x1074209855a8ef7 0x2a3e2198926951b 0x19ec24b86cf14b6)))) (q (q (q (w 0x1b4c29886cb14b7 0x80429a86a89523 0x27242a287ed0d96 0x13b454683330a4e) (w 0x1b243bd8a910982 0x832102c205037a 0x73c02a477b80f6 0x1b3c1e3893e80ab)) (q (w 0x81610284330956 0xafa49fc2250415 0x1db43624a91839a 0x1f8429e820a8edb) (w 0x13045464a93839a 0x138429f820c952b 0x2a662098400952f 0x2a2a54dc1b3041d))) (q (q (w 0x2a42b34a8b8866 0x2a7e0eb820e953b 0x11462288a2b116d 0xf9c111876d0c4d) (w 0x149c4d08543078e 0x1b3c29a86a90866 0x14c436984f508a2 0x296c365852d0daa)) (q (w 0x894106476d8d92 0x83a1f8c3f11543 0xb41f889a10a2a 0x1db41a28973004e) (w 0x6f436484f508a2 0x1b4c29686d5040a 0x1b2c29a86a90a62 0x149c2a243f194b6)))))) (q (q (q (q (q (w 0x57c4db86c28edb 0x83c3628627039a 0xb41088223044a 0xd142a2867b004e) (w 0x1b5410281bd0956 0x1b3c29a86a90a5a 0x2a8e52d86cb1516 0x83411184c30d89)) (q (w 0x1b5c013802d0aca 0x23c454a83450c8a 0x1b3c55185270666 0x1aa41f886d91516) (w 0x14c429a86d50da6 0x81452d86cb0a5a 0x10cc36485ab037a 0x816209895c837b))) (q (q (w 0xdfa1f8c23f0575 0x1484261c51d0732 0x118c197846694b7 0x119e12482bc88c7) (w 0x16c2545c2dd0615 0x15ac2ae4aa385ce 0xaea553c23f154b 0x1af2554c2bf016a)) (q (w 0x18c0a146bd8afa 0x2ab627a84ea9557 0x11b2557c11505d5 0x5b432e4ab186e2) (w 0x142e0e3850a82db 0xea2559c19d03f9 0x165202bc0570a46 0x21f42764a07940e)))) (q (q (q (w 0x2ad6058801490fb 0x9e255bc1cb1435 0xf8431a4ab98352 0xd8c2754abb8432) (w 0x2afe3df82fc957b 0x13b2560c4ef09b9 0xcca013c025004e 0x68c39f4ac39072)) (q (w 0x2b1e2af8742958b 0x2af2564c22b0555 0xb442e54abd867a 0x2b3610c82fa9597) (w 0x4b24afc83912bd 0x150205ec113017a 0xe64290411389f6 0x1d431043998a3a))) (q (q (w 0x1b4318407180e2 0x1b12038c0710d0a 0x19ea3b2c7650fbe 0x1b3a3efc2f305de) (w 0x16142164ac5958a 0x5843154acf81ba 0x26ba568c6f90cfe 0x248c2ae4ad3951a)) (q (w 0x1972569cad31247 0x8843804ad582de 0xba433d4ad78c76 0x12455485f485d3) (w 0xafc1058209004a 0x82402489fa95b3 0xbb436149fb8416 0x2b761748adb85e2))))) (q (q (q (q (w 0x27ea3efc7df1251 0x1f52494c2bf1552 0x154a3bfc77f05ce 0x21842c747d587f2) (w 0x38413d4adf8d1e 0x95c2ae4ae1834e 0xa7c14a877e95c7 0x151c1cf852895cb)) (q (w 0xfe42a74ae78a86 0x12241e684a095d3 0x2bb6086890895d7 0xba3bec77d0db5) (w 0x28141a2402f8686 0x2bc626084ec95df 0x2bce37e83390ded 0xaea57ac4c109d1))) (q (q (w 0xcd42764af784a6 0x2bee20a840095f3 0x92c57b4afd8abe 0x1df63c8877c95ef) (w 0x198a3c8c8cd0a8d 0x1b3a57fc6e508f2 0x1cb2580c6b705de 0x159431d4b038aca)) (q (w 0x1b3417786b4960b 0x1ef417885f4960f 0x5141d280629613 0x73452d4b0b8282) (w 0x2c3e0e68520961b 0x18aa4eec56313b9 0x1252588c62705c6 0x20fa589c32d065e)))) (q (q (q (w 0xbc4367483f88ee 0xc343bf4b158d12 0x2c660e68ae6962f 0x2c5e58b82d70efd) (w 0x119e23380b70abd 0x1dfc3ef8223162d 0x2c6658c8208962f 0x9c58dc1ab0419)) (q (w 0xf941f58332963b 0x8c014820c87cb 0x9d458fcab507d7 0x14cc33c4b2184f2) (w 0x2c8e0d681a70d16 0x96c47e804f0579 0xa7433d4b2584a2 0x2c9e34387cb0b0a))) (q (q (w 0x2ca6106804b03ad 0xf22595c0350205 0x2cb61978327119a 0x1552597c4e10411) (w 0x119c0914b3187f2 0x2cce15d82bd009e 0x1fac3ef4b35847e 0xcca59bc2370496)) (q (w 0x16043f94b3987da 0x156a59dc6870f96 0x2a6259ec4c10ad6 0x130459e8aa50172) (w 0x13044e44b3d9486 0x125c4858688967f 0xccc48a868707e6 0x2cf434887cb167e))))))))) (q (q (q (q (q (q (q (q (w 0xcd42608683067a 0x262e4c58910922b 0x2454029837f0662 0x2c2004b3d8982) (w 0x18145a0c345167f 0x145c59e85611382 0x181648a84c10d06 0x2454197836b1221)) (q (w 0xdae26086050732 0xdfc59ec0090689 0x18141cc836b1687 0x2cf21b5c9150982) (w 0x2d044884605922a 0x8340e94b3d8982 0x14844ed853b047e 0x2cf426089c1004e))) (q (q (w 0x18144b9834509c6 0xdac48a84c10d06 0x1c4108809e8c0b 0x200c29a81ff03f2) (w 0x73c0e880450cf2 0x14840df8685009a 0x24541ad835506d6 0x13043028a05033a)) (q (w 0x222413b867a86d7 0x2b40838641088a 0x244412b80b914da 0xdac2fa89af0ac6) (w 0xd6c50286870f96 0x181419783570682 0x2b626086830d22 0x2b42608ad30ad6)))) (q (q (q (w 0xd0627b8332815b 0x8ec4e0835b8a4e 0x14c0e789db12fe 0x1d8c26086830012) (w 0x6ac2fa436b815a 0x156c2ae81d30172 0x74a302c56b154e 0x2e411f85f50356)) (q (w 0xd6a48ac55b0aba 0x13b434189150ada 0xdac05687630982 0x9dc59f897e967b) (w 0x1a0c2b6891114da 0xdac48a825104ae 0x2cfe26080ad09da 0x11dc32e87a70289))) (q (q (w 0x11bc234811508e2 0x2dc343894f0c82 0x7bc0d587770bea 0x9dc33d87cf167e) (w 0x97448883f314da 0x158c128825b04ae 0x1a0c30289150d22 0xdac05684c109da)) (q (w 0xdae59e89db06d2 0x190414480d310f9 0x25fc014801f020e 0x1816343867b09da) (w 0x17d402380510291 0x235432e86050356 0x93c3e782e90cfa 0x8ec11f824d0496))))) (q (q (q (q (w 0x1a442498a951382 0x13b434184f506b6 0x148c29080ad0ec6 0x1816260836b0a3a) (w 0x1a0c1ad82411381 0xdac28e80ad0ec6 0x4a2056c6050982 0x166c348436b80a2)) (q (w 0x269a302c433087a 0x2b9408247a782ea 0x1bbc22286468f9f 0x1b642228644922b) (w 0x2cfe1538adc967b 0x25a25a2c29b0b35 0x1a1c22286910536 0x2cfc17684330c82))) (q (q (w 0x10f4222865092d3 0x196c21f8744968f 0x113c3274b49968e 0x25a43da4b4b8e62) (w 0x2d245a5873a92d3 0x27a623c89e89693 0x2d36326843f0e45 0x195a5a7c25104e9)) (q (w 0x1d0a5a8c741087e 0x15825a9c659087e 0x221c3f54b55897e 0x822443c56308ee) (w 0x221c3444b578096 0x113c34889ab0536 0x221e32084330d12 0x158c17688690cb9)))) (q (q (q (w 0x221c0c184331356 0xbb44b487b5167e 0x1a442228686910f 0x200c1768641110e) (w 0x125425b4887854e 0xdc196832f06c2 0x9643e7810b01c2 0xc2c187822105ba)) (q (w 0x1faa12ccae50312 0x10f434889ab04b6 0x10cc12c86890d0e 0x19fc174888715ca) (w 0xa9c40182e105da 0xba65ab820c84b3 0x1c23e7c3a700c5 0x1a3a443c3dd07de))) (q (q (w 0x257a4b4c68b015a 0x166c5738597083a 0x2d5e152895092bf 0xaf25acc2930611) (w 0x72c55a4b5b847a 0x1bda5aec2bd057e 0x1a225afc6cd05c6 0x5de3c7862102ee)) (q (w 0x24b23c7c1cd11f9 0x6fc28f4b6182ae 0x2d962b7833296c7 0xda5b3c7890b61) (w 0x43c1564b69803a 0x31c0854b6b859a 0x2dbe03a86ca96db 0x97a5b8c52f0b61)))))) (q (q (q (q (q (w 0x169c05d822b0ac6 0x2ee166812d055a 0x2db23c6c52f0f19 0x42a5b9ca270546) (w 0x2dd627e836306ce 0x2dde196833108c1 0x29b2263c321098d 0x2c5c56d4a6d863e)) (q (w 0x11e023839a95b7 0x2b421cdc5350fed 0x5ec4ef47f782ee 0x2b465a38b4a93bf) (w 0x2292089c3d90225 0x133c30948a5862e 0x119618a84648c27 0x269a4a7c585129d))) (q (q (w 0xb842d849a785c6 0x1e9e17187a6968f 0x274243ec57910f9 0x15fc50342e185c2) (w 0x39c00580e893a3 0x1474029837e81cf 0x92423340e98a36 0x142e297850a88cf)) (q (w 0x23ea503c24d166d 0x15dc4f648fb8a5a 0x272e0ba89ca93db 0x293259bc1a71319) (w 0x24c41a24b4b88fe 0x6ca498c7630982 0x75a271c02d09c6 0x24b25bcc51700a6)))) (q (q (q (w 0x2ca41044b7b84b2 0xa6c2c986909653 0x16b416e830904fa 0x19742778b3f04b2) (w 0x2d6212cc2ed16f6 0x4c5904b7d85ba 0x53c12c4b7f8bea 0x9661e385471192)) (q (w 0x26aa3ffc7ff0611 0x21844344b81916e 0x82c28a855d0d1e 0x4c5c08497010e) (w 0x96c293865d0bea 0x1ffc0d38309049a 0x200c59f85450526 0x9da5c0c2ed054e))) (q (q (w 0x2e040078b8381ca 0xc2412687ff034e 0xa9c4018b3f0526 0x2e1619685289703) (w 0x1a240c188d50cb9 0x148c46482ed04b2 0x9663da83c70a8a 0x10ba46ac39506fd)) (q (w 0x93413b4b878b5a 0x2cfa5c4c2930612 0x20c25c5c7b50526 0xef40434b8d8352) (w 0x9e25c7c2e9041a 0x24c5c78b918046 0x24e2a28b8d041a 0x8341748b9116fd))))) (q (q (q (q (w 0xbb459f88031716 0x2e1427e4b7f854e 0x6a42a38b81170b 0x1e14344818b0312) (w 0x2df432e8093029e 0x2cfc153880316fe 0x2e2c18782ed04b2 0x1e1434484af0f6a)) (q (w 0xc3c0a78b7d0cba 0x1ed412c8b3f1716 0x12b4344409385da 0x197412d8b7b1356) (w 0x53c18482ed16fa 0x2cfc049829b061e 0x2dc2b040938f6a 0xbb6153880284b3))) (q (q (w 0x2cfe27783351009 0x74a5bdc493135d 0x147428d8b7d80a6 0x1fb45be89da96ff) (w 0x2e06149830a96fb 0x165a5c5c4c709cd 0xfe42374b8d89ea 0x165c1288276971f)) (q (w 0x2e5611d82749727 0x1cc2577caef09d9 0x1ce25cbc7430d7a 0x229c4024b998aca) (w 0xbb411187b49737 0xb5c3f540938126 0x19f43dac29305db 0xbb433e4b9d8126)))) (q (q (q (w 0x73456c4b9f8126 0x1a44277890095b3 0x9f42d682a115ce 0xc0456c8ae50c82) (w 0x2c5411180930cfa 0x1a442d68ade9743 0x2b9c2778257166a 0xa840c18ad904fa)) (q (w 0x19f45ce83011742 0x2b665cf82230126 0x88c58b8293061d 0x2b66049867d15b2) (w 0x10fc56fc14f124d 0x37c3da86470dc6 0x24c3da86e50126 0x88c14987fe966b))) (q (q (w 0xce424b86e08fff 0x1ffc0d486e9170e 0x2e1e04986e3019a 0x10cc48a87f90fd5) (w 0x2cd43ff8b8704e2 0x24c06f87b50dc6 0xbb418082bc8ff3 0x1fe405880af15ba)) (q (w 0x2cd657282ec8ff3 0x88c187829315b5 0x9cc0c48b8295b7 0x88c1f587b305d2) (w 0x2b6456d87f90526 0xfac0724b838126 0x10f44964b878446 0x1b8c2cc86ef173b))))))) (q (q (q (q (q (q (w 0x2e0c3728b8701f2 0x24c12d82dd0cc6 0x1fe414987eb029e 0x1fac16b8ad915b6) (w 0x2bac3304b838526 0x5ec36586270d9e 0x38c41681850312 0x1fe45c18add0f7a)) (q (w 0x53c178822307d6 0x2b72071cad915b6 0x16b448047f9966a 0x2409188549203) (w 0x240458a81830016 0x191456d8b1909de 0x88c15086d904fa 0x2b7416b87eb0ff2))) (q (q (w 0x20c23fccad905e2 0x88c5738223170a 0x6ac012820b039a 0x1fac11182a10ff2) (w 0x6323fccadd05ae 0x192480c3e107ba 0x1fc04f4adb874e 0x1b3423f87f095d7)) (q (w 0x119c36b8855021a 0x2b7416b87eb04ae 0x2b6417887f91612 0x2b6656c82f10cc2) (w 0x1faa58ccadd0396 0x2c6416c811f10aa 0x1fe456e81cb1612 0x2b7402482be9633)))) (q (q (q (w 0x2cd45548b08966b 0x82c3fc8add05b2 0xb5c59a47f98446 0x88c58c820b15ba) (w 0x1fe658c87f915b2 0x38c56cc2231711 0x2bc15e40e38ff2 0x207c17985f48ff3)) (q (w 0x9d401480e495bb 0x1f7c14982770ff2 0x38c4018a0705ae 0x3d4592825e9613) (w 0x1fe40148add1612 0xc2c503827704ea 0x1f7c149880305ae 0x14542a140e381c6))) (q (q (w 0x200e1228ae281eb 0x1552503c00b0245 0x11fc33a4add8976 0x2c662b286d89613) (w 0x2aa415f80510245 0x2cf659e86cc966b 0x1dfa5c1c1cd1251 0x1dcc2fa4b8781c6)) (q (w 0x1dc49f4b89906e 0x2e8611b82c0973f 0xae616d82370571 0x205a5d1c07b041d) (w 0x5fc1864ba581c6 0x2ea62198b44974f 0x914355802904ed 0x2eb60148a349757))))) (q (q (q (q (w 0x17d25d7cb49093d 0xa5c13a4bb1834e 0x17d25dac2371767 0x2ede01180af0092) (w 0x16425dcc3eb0be9 0x9f42d68bbb90c2 0xa5c34884450d22 0x1a1c57286410efe)) (q (w 0x73425f88030d1e 0x200e40b80930cfa 0x1a1c4028445114d 0x9ec05785f50056) (w 0xaf40e588030352 0x24c33e85ad0576 0x205c572864104fa 0x111435e48038d22))) (q (q (w 0x8dc14b8802977b 0x38c049867d04a6 0x442fa4803970e 0x13d42cd4bbf801a) (w 0x2f0e27d859a9783 0x2e425e2c237170d 0xcfc1e24b91804a 0x2f0e5e18332867f)) (q (w 0x9d25e3c45b01c9 0x24c33e8bc9846e 0x165a5e5cb871006 0x19f44018bcd91fa) (w 0x2eb413a4bcf8126 0x69c5d24bd1846e 0x1a3c21986bc974b 0x9e40668bab0d0e)))) (q (q (q (w 0x19f45c38803174a 0x2f2c2e88ba58126 0x28d433e4bcf979e 0x2f4e5c388030126) (w 0x24c33e89fb0581 0x48415c4bbf977e 0xae4496865c8573 0x1a245df822502ee)) (q (w 0x19fc21980930cfa 0x2f3c5e9827301c6 0x2f2c5c38ba50bea 0x2e965d28bd3178e) (w 0x166404988fd0cf9 0xb025d2c803174a 0x2f2e13b8bbf815e 0x19f45d28bcf8486))) (q (q (w 0x2e965c388030126 0x2e1c12188031795 0x205a5e5c0930cfa 0x19f416c81211762) (w 0x157a5d8cb870126 0x29343474bd39426 0x11fc47e8bd317ab 0x4341618ba50d22)) (q (w 0xb045e58bb10cba 0x2e1c13a80930cfa 0x24c33e8bc51006 0x2e1c049867d106a) (w 0xa405785f4974b 0x13c15b827504ee 0x2e1c40180930cfa 0x69c5e44bb1974a)))))) (q (q (q (q (q (w 0x19f44278b86978b 0x17d2427cbb10126 0x2e1c401884f178a 0x24c33e88170396) (w 0x2e14573484f974a 0x16b45608596970b 0x27f2560c8030b5e 0x1a4414789fd888a)) (q (w 0x19040ce825b1582 0x2e1c4018b8904ea 0xacc34781cb0cfe 0x205c0e68827109e) (w 0x209e5d280930cfa 0x1a2c560c1a904e9 0x213c1598687104e 0x2e9440b8b871006))) (q (q (w 0x2d52413c0930cfa 0x1aac13b81a914da 0x72c0e68827048a 0x200c049867d102e) (w 0x200e0718ba5170e 0x209e23589dd0b4d 0x1472427c4970d09 0x293434849dd9122)) (q (w 0x2e2619c868496ab 0x1a325d2c43d093d 0x2f163478bb1815a 0x243a5e5c9570b35) (w 0x13d44a94bd3942a 0x2f661618a4c97af 0x157a5edc56513e5 0x10d42e542318462)))) (q (q (q (w 0xe440f481bb06a6 0xbec17e87670942 0xaba046c08d011e 0x14bc3a7408f8126) (w 0x200406b41bb8a66 0xd4e049878c83d3 0xe460e3852f0a19 0x193c366857f113d)) (q (w 0x33c32748018e72 0x15fc1344bdd81ba 0x10c0314bdf845e 0x225a5f0c14b028a) (w 0x75c10548978126 0x19725f1c009004a 0x198a08ac115023a 0x3443664be58222))) (q (q (w 0x18d25eecbdd0c8a 0x151a5f3c15902ba 0x4c0944be987c2 0x1fdc5664beb8022) (w 0x1a2437c82e70c6a 0x2fbe03a83b697db 0xab25f8c0dd04d5 0x56c17c4bf38126)) (q (w 0x2eb413c4bf58502 0x1be4173868897ef 0x1474270854097f3 0x2fb40df852307c2) (w 0x47416482af0b4a 0x20f429a87250d12 0x256413a86b70ac6 0x2fe437c825704a2))))) (q (q (q (q (w 0x2fe65fc85b10dca 0x96c59287f90029 0x95c13a82770052 0x15ac3a14bfb84a2) (w 0x2fe439887c90afa 0x20ba5fcc70f17f6 0x18d25fec53500ea 0x844417806d044e)) (q (w 0x13d45d48b9697ff 0xe1c2324ba98ad6 0x10dc235846f1803 0x1d0c5cb83f90882) (w 0x267a21bc7310e7a 0x1d1421b856d12ba 0x1b40fb81c51752 0x20f429782270c6a))) (q (q (w 0x1a245fe811d17fe 0x96c5fc83090422 0x9d40ce89590d6e 0x95c1288277019a) (w 0x1c3c5fd86e50126 0x1d0c2b58744886f 0x19ba220c57f0af2 0x17724aec8eb1406)) (q (w 0x474424434d869a 0x9aa2eec689021a 0x21262d882af03ea 0x5140a08061091d) (w 0x2ea629985b0891f 0x27241a04bf98e7e 0x1c9439f84c112a6 0x1c3c41e85350a66)))) (q (q (q (w 0x2c042b685b10d6e 0xd0621b86cf0882 0xd325ffc90d0e49 0x2e5c21884bd081a) (w 0x11ac23783870a9e 0x14bc39880dd07f2 0x1d0c2ee85b10a66 0x158c39e870d0682)) (q (w 0x110458086b704a2 0x1a2412d84370d9e 0xd3610c881a8683 0x200a206c3f91181) (w 0xbcc401443785ce 0x14cc3f586b68883 0x23063f5883c8bbb 0x8cc27885d70c29))) (q (q (w 0x15fc2c287388baf 0x127c2b189c29603 0xdc43a74c038b4e 0xed61da83b30672) (w 0x301629a852f0e55 0x301e32a815b0d15 0x302621b80e30de9 0x2442605c2210619)) (q (w 0x157a606c321063e 0xeec2a34c0f848a 0x1b345ee8bde8777 0x125c3914bdf8126) (w 0x304e5cc858e9823 0x30560bc88430cd9 0x16c260bc4810bc9 0x12042f34c199046)))))))) (q (q (q (q (q (q (q (w 0x121460b4481890a 0x305e0708278890b 0x16ea60dc1ab12ed 0x47c3d44c1d850e) (w 0x308608f82bc983f 0x214e39c8b9910a5 0x160c58084c10e69 0x309607081049847)) (q (w 0x134613c1cf0415 0x20ae03b882a9853 0x1a1a615c0810415 0x20c54f4c2d823a) (w 0xbe42c5849e985f 0x30c65cc85508b17 0xb244bcc09312f1 0x46e08d85b29867))) (q (q (w 0x16c261ac211136d 0x8442924c378126 0x30ee22d85989873 0xbe2437c86f0e71) (w 0x58c16480930f7e 0x24c17c4c3d8dee 0x170c5044c3f8592 0x1a1c61986f68b87)) (q (w 0x125c60c4a09837e 0xd6c2a24c418126 0x1512622c8cd1887 0x148c3198c4787de) (w 0x282650486e29893 0x1572519c3691465 0x1fb4260852310da 0x31043984c4b8592)))) (q (q (q (w 0xb243438c4b13c2 0x312e37b87bf0126 0x1e54626c4970e61 0x147a627c8230f2b) (w 0x2882628c52706f2 0x289c2cc859b0ad2 0x9f4140864f18a2 0x2d1c3858823189e)) (q (w 0x2b4a510c7370d0e 0x1fb4260852310da 0xb243668c4b1442 0x2242436c7370dee) (w 0x308c569851d0ac6 0xb24366886d0f12 0x26e2436c7370dee 0x8bc16489b98126))) (q (q (w 0x1b3437b87391443 0x21b64368c4b8d0e 0x1bdc29687950e45 0x313e2b58b8c8f2b) (w 0x1e54629c27d0f7e 0x26f23cac52b0e6a 0x125c391856107e6 0xb2404989e10e62)) (q (w 0x26f627f84bf0d0e 0x12fc4de8aa50f7d 0x1cc24dec4ff0dee 0x30e43c849e193c2) (w 0x1e2438584f5110a 0xb2404989e1168e 0x1e544de8c530d0e 0x312c43686870dee))))) (q (q (q (q (w 0x1a1a3cac6e31412 0x2704200486d9372 0xa0c61f49bd8ac2 0x21cc1de89e693c3) (w 0x125c398822308ee 0x282608e80931046 0x103c552c3511149 0x12841e7846b0b4e)) (q (w 0x1cc43198477093e 0x103e399849700fe 0x88c4e0835b0f21 0x14b439b84c10fda) (w 0x6fc20787230932 0x1c2c15682af045a 0x282408e85490126 0x284c2b0440f8d0e))) (q (q (w 0xf1c27085469427 0x284c11184a1041a 0x1e4261cc11d08ee 0x130411189c1188a) (w 0x125c391852d0e6e 0x28242078c390e62 0x1b3437186870e16 0x265c52a440f8f2a)) (q (w 0x2b442268449079e 0x18cc32789270942 0x11dc186817f02f6 0x14ac24b87310446) (w 0x1ccc38487351046 0xe142038aa4889b 0x2424235849f0942 0x20404187a9014e)))) (q (q (q (w 0x282623b811d0e66 0x2b9a509c11d1425 0x88c1068aa589c2 0x11dc5048a130982) (w 0x28262a484970e62 0x60c61cc2230619 0x11345048499188b 0xb2c33686870a92)) (q (w 0x1b8c20782c3059a 0xd44309440f8f2a 0x128424f8385080e 0x2424504c46b0b4e) (w 0x24c2d8857908ee 0x2322625c11d0a92 0x209c23f866d0306 0x312c398811d0446))) (q (q (w 0x6ca625c7090d9a 0x8b41584c53804a 0x295439b88a50a0e 0xe141a88c23080e) (w 0x1284509846b093e 0x1ccc38484771212 0x15e408e85490126 0x3114398422d8d9a)) (q (w 0x19b404985b1045a 0x1a1c62582c3059a 0x22962c18c36845b 0x8b2439c09310e5) (w 0x8b63ca86e3081e 0x1faa207cb491111 0x19b44ef8bdf04fa 0x1a1c43682c3059a)))))) (q (q (q (q (q (w 0x1b8c39c86cd045e 0x8b63ca822d10db 0x222633689df0c9d 0x1cda509c15702ba) (w 0x88c4644bdf8a5a 0x5640a98888988b 0x1a1c46482210c66 0x8b63ca822d029e)) (q (w 0x25923cacc370dc5 0x8ac4dc48898ad6 0x1b8c37b82c9045a 0x2db400e80ea92cb) (w 0x904127824b020a 0x25964b28686803b 0x2daa625c0d90b65 0x140c2e44c558126))) (q (q (w 0x2b442688a550bca 0x12841c283510892 0x23b4493844d0756 0x1ccc384849908ee) (w 0x193c509849b03de 0x2e9a224c68713be 0xb2c224444d8442 0x315433689b90586)) (q (w 0x23a2224c5490d0e 0x1cd44be83c70446 0x112461b87890b06 0x8b41158a130d9a) (w 0x21b434389650dc6 0x92c185444992ca 0x172416189b88b93 0x8b411586e30306)))) (q (q (q (w 0x1124398868712ca 0x11245b5866c8893 0x8b411586e30126 0x92c3f5422d8d0e) (w 0xf0c2764449849a 0xd842a345c9841a 0x10cc25b436786ce 0x25964e1849e90db)) (q (w 0x166a509c52b0e69 0xfbc25b4b6b944e 0x315e27d8790974f 0x2542426c0931099) (w 0x160c5d44951853e 0x2f5a62dc09318b3 0x9941554c5d8982 0x30d2630c1f918bf))) (q (q (w 0x318e37b868702c6 0x31962b1843312f5 0x319e1648093142d 0x31a637b868702c6) (w 0x1c2c3fa895f0f3d 0x31a462d8c6b8e6a 0x1b343988c3d18c6 0x304261ec6870d6a)) (q (w 0x1e245a38c5b8a6a 0x316c35a4c638dee 0x31860498c6098b7 0xfbc35d88f9096d) (w 0x23e622d87350fea 0x2c021c8c3710721 0x193c3198b4711f2 0x30d40a7815b02be))))) (q (q (q (q (w 0x1a1c37b86cd114a 0x30f435a8c6318b6 0x1e42452c22d0dc6 0x1cd438587f5110a) (w 0x2d1c2c18b0111f3 0x316c37b88a50d9a 0x1b8c61e86b518c6 0xd3c26548a5845a)) (q (w 0x26821a7c4dd09be 0x166c513852707ce 0x132e268870b0fea 0x297a26ec09304cd) (w 0x137e260855d15c6 0x5ec52fcb49124d 0x53c3ce866d15c7 0x2b2426f4b478e62))) (q (q (w 0x2294564c6e30126 0x14cc39a852f0e6e 0x2d1c437822d0d6a 0x229437186cd0126) (w 0x318e5198a7e987b 0x16ac63188970e71 0x1b3461e81bf03ea 0x14bc39b87310dc6)) (q (w 0x8b435a85330e6a 0x5ec3ce866c987b 0x14bc56487368f3b 0x21bc35a85330e6a) (w 0x229437186cd0126 0x2294371879d045a 0x1a1c61e82890c9e 0x214a437c6cd0e76)))) (q (q (q (w 0x30742ff84bd18c6 0x30f443781bf0382 0x1b8c366869d0e66 0x1cdc2d587310d0e) (w 0x1ad429987350a5e 0x2b8a437c73b045a 0x1e62564c731029e 0xccc54a801d17ba)) (q (w 0x1c2c0fb819d140a 0x27242d586870d9a 0x1c8c29987350982 0x8ac29787370a6a) (w 0x28402281d2803b 0x18cc631822707c2 0x137c00e806700da 0x14bc39b87310126))) (q (q (w 0x14d439185330e6a 0x21bc166866d1592 0x8b435a88a50d0e 0x12f4429401d8dc6) (w 0x1a7439985bb0bfe 0xb2c299852f0b56 0x1140cf8266808b 0x24c00e8739045e)) (q (w 0x1ad42d586cd0dc6 0x76437873b045a 0x13045be853b12a5 0xb0c4f1801c808b) (w 0x21bc166866d1592 0x217a00ec6e3114a 0x225c06a80d9050e 0xaa4631873904da))))))) (q (q (q (q (q (q (w 0x740df81f5038a 0x1ccc384886f0596 0x1b3437180930d3a 0x1cdc2d587310d0e) (w 0x1ad429987350a5e 0x19b200ec73b045a 0x2b245a380d9859a 0x137c11584dc850f)) (q (w 0x229437186cd050e 0x1cd429787370b56 0xa1e11686b50a66 0x36656480d90f39) (w 0x36426f824d060d 0xa1c13e82890c9e 0x1cdc45286cd0dc6 0x1ad429987350a5e))) (q (q (w 0x225a143c73b045a 0x137639c81f30b56 0x16942ff81e71839 0xc1c1618551097a) (w 0x9f4144864f01b2 0x1ce45cc822f09ba 0x8440f881f3050e 0x1a74399873b003a)) (q (w 0x1a1c45286e30d9a 0x1ad429785330b56 0x24c155401d845a 0x317439c822f01b3) (w 0x1b3429787370e6a 0xfda143c6b50a66 0x16ec5c685ff0ac6 0x193c400828504fa)))) (q (q (q (w 0x19b416182cb14a6 0x317439c822f18aa 0x1a7436687370e6a 0x158c2ab42858e66) (w 0x6fc29084b90aa2 0x8bc5198285050e 0x743fa8c5d0e72 0x14bc29987370e6a)) (q (w 0x1ad436686e30b56 0x1cc434388a5045a 0x1b8c0498b66803b 0x317c0ff4285803a) (w 0x1fd45f442878126 0x318439182ab8422 0xa1c03a806d0c66 0x160c371822d0d6a))) (q (q (w 0x46a143c6cd0f2a 0x67c2dc82b1022e 0x24c0d0811784ca 0x1a74399870903fe) (w 0xb2c36686b50126 0x24c15581f88237 0x1ccc384811683f3 0x7e403980930d3a)) (q (w 0x1d403687230c66 0x160c14382cb0236 0x8b435a86cd0f2a 0x13e44a940738dc6) (w 0x2b4c2b483990666 0x45e2c18c230e6a 0x6fc0e387370f2a 0x1b34371870b00e6))))) (q (q (q (q (w 0x16c2039c22d0d6a 0x7414280731602 0x1a1c37186cd0126 0xb34087884c803b) (w 0x8b462d8c3680e7 0x46e00e86e30f12 0x23e206ac0d51895 0x7ec0ff82110346)) (q (w 0x1d460841f98d9a 0x1a1c04981f904cb 0x180c18c834e83f3 0x85c47c85bb0bfe) (w 0x1a7439981fd0422 0x232a10bc5870a92 0x7040e281a1033e 0x18cc0c588c8833f))) (q (q (w 0x67c0fe8211042e 0x24c34e87330e12 0x26e40e381c10d9a 0x6865ab8bdc833f) (w 0x68c39a804511f1 0xb0c15481a104da 0x1a1c3668093033e 0x46c0fc81c70e6e)) (q (w 0x1b8c452801d18b6 0x45a0cfc22d0d6a 0x67a08bc6cd0e16 0x71c39b811704ca) (w 0x1ad408d81f9037e 0x8b400e8c5b0d0e 0x2c0461b41178dc6 0x7408b8c5b0d9a)))) (q (q (q (w 0xc2a00ec22d0dc6 0x58c34341178542 0x67e5ee86868237 0x30ea0d0c3dd0a8d) (w 0x12fc4d741c1854a 0x11dc08e8826838b 0x85e2608aee83f3 0x1a1c0b184770b15)) (q (w 0x1b8c16487310126 0x49c0fc422d8e76 0x23b2132c093023a 0x1c2423b811d1412) (w 0x8b42c386e30592 0x1a1c39881630a92 0xa1e1f38b38850b 0x224a154cc350dc5))) (q (q (w 0x11dc61981bf1466 0xaae37182c90e62 0x9f463588331361 0xaac39b82a905f2) (w 0x8b437182c90126 0x16c2116c687050a 0x2c7a142c0931066 0x6a455c827505d2)) (q (w 0xa1614287348553 0x1bdc08d822d0ded 0xba4590422d8e62 0xc1e2b987388557) (w 0x1e8a18cc0df0f51 0x14d4391434f8586 0x238c39c43f78b62 0x13dc1f6854689bb)))))) (q (q (q (q (q (w 0x934129827487db 0x180e24b822c89bf 0x1e0c37180931832 0x84413e82a88f2b) (w 0xb2404989b705f2 0x20064db86e28f3b 0x1b8c385879d0f29 0x1e5635a801d0dee)) (q (w 0x24c39a87831751 0x16244ee48538dc6 0x16c415782f9037e 0x1c8c3438535023a) (w 0xb241168093092e 0x1cec26086f70dc6 0x30b4371458990a6 0x217e164808e90a7))) (q (q (w 0x162439b8853038e 0x16263ca86f70dc6 0x84410c8c490b49 0x8b42c48b99136e) (w 0x1cec37b86e30592 0x12ac3b645898f2a 0x200410881c9116e 0x742c486f70e16)) (q (w 0x20cc620476d845a 0x1db4371822d0e6a 0x114450b859a8edb 0x24c385876d09ea) (w 0x1bdc37182c9045a 0x70c54e45898b12 0x11bc04982af055a 0x15244db82f90372)))) (q (q (q (w 0x7413080930e66 0x70e39b86e30592 0x1c2c0e1879d0509 0xdc442286e3003a) (w 0x125c61687230a5a 0x1b8c164822d0126 0x70e2c487370dee 0x29407f82a909f9)) (q (w 0x163207fc2250a8e 0x2df439c8b990ae6 0x149c51588b509de 0x1cda142c73b0e16) (w 0x1ad403a82850f1a 0x23c422c806101fe 0x1c2c219845b08a6 0x1c8c0a7801d0126))) (q (q (w 0x55433686e30c06 0x18cc1f7815b0c9e 0x70c37b868702be 0x22344c44285845a) (w 0xd414a8b6c855b 0x12dc245848d0666 0x18cc32783ef050a 0x5540af815b0cda)) (q (w 0x8b400e870b0d0e 0xa1637b81c3029e 0x3fc39b83910d69 0x20e447880610a4e) (w 0x74371870b08b6 0x151429181c3029e 0xcca07fc22d07de 0x11c4245848d055a))))) (q (q (q (w 0x193c1f780ff096e 0x57c0ad866d0c66 0x125c343872302aa 0x1c2c16482850422) (w 0x8b40e1814f0dc6 0x55434340ff8dee 0x150a116c66d0387 0xa4c07f428592be)) (q (w 0xab607f8a8b003a 0xa6c27a822312b1 0x162614182f88723 0x180e3aa852d0e59) (w 0x1d623b6c2830cc1 0x41a3cac5770afa 0x6ac3a9479d803e 0x6742da48018a56))) (q (q (w 0x16c4400860e9073 0xb6c41c82bd023e 0x1f0c348875701ba 0x7340e58adf087a) (w 0x1dfc3c3820d0416 0x1f3c0a44801831e 0x151429185a90586 0x20c23b860f0186)) (q (w 0x1f3e24c882d077a 0xbec13f821b0335 0x874046484585f2 0x121442282d10b76) (w 0x242c4a10902 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(14,12483739734),(19,127008760782983),(23,69823103782471361639809159),(34,73450914551737146571890862),(35,13624279181),(38,129207784038539),(42,71031845175179849388621963),(43,8117504253868194504717),(56,113259361722383),(57,517946396431867933),(70,9135466937891829281239813917034985789306152558606),(71,32989308600346),(73,516155),(86,133606435250206),(93,465521068753485421481302401050),(94,3394471143134332133395),(106,117570471175457090184601610),(107,11677450286),(108,32989308665898),(109,63227824889926),(113,1581119),(115,12215058583),(116,1062978719843991756),(122,1058473471016042667),(127,12886425686),(137,136905037045961),(138,10469466139),(139,136902151209120),(141,53332085841953),(146,12483526811),(147,806178422186795034),(166,292187097941491954609080025119),(182,702614870398582801),(187,123154966519841),(202,10994736874783114616842),(205,1819509227992186914),(207,100065759379479),(208,127558450012336),(210,10847144912192706764806),(221,128658296397871),(222,119309226336310),(224,1121530462734917785),(225,47283362340893),(226,1099011915446534356),(228,136905506881719),(244,12483674158),(252,8965919313886854995999),(258,14564352151),(267,8966176092742692946054),(271,30224953478474727703199760),(278,85767678861345),(280,73753441168057331587858579),(281,1378164161762451474),(282,282280554242609088729612304402),(284,101167351906451),(300,1094498966211616915),(306,1094428039791992863),(322,1121523863584702640),(323,116562259886225),(340,8523269561548874842287),(341,7158165463547868733606),(342,102265320087638),(348,842273747042017419),(368,75264155103672465690681376),(372,96768768655499),(373,481917598876016666),(374,106115422945455),(387,133049028108374),(392,80273610948675),(396,6752197464743073595478),(402,14794739153262386675778),(413,12027736546106405347334),(415,7674777890850203615367),(416,134705208213600),(418,113263121064070),(419,569515289851756770775348134022),(420,2028448957264014187378789499289617),(422,2398328957002045448209),(423,851216066922414111),(425,481917598943272974),(429,8744815164959368052930),(435,13490323593),(437,111612913737874),(441,299611715309180812180947460125),(443,12175328513094859710474),(447,113263389532298),(448,128656552321162),(456,9187527993535688491185),(460,129207784546474),(461,1121524411997741135),(462,121510599205058),(472,481941790816600143),(474,70730646445173506249973774),(477,127557241987248),(484,128658364301513),(493,954878033860771985),(498,1013426478418247825),(501,96768768532615),(502,127007083331729),(504,133603280773290),(507,927806400196231215),(510,12470512451469814947858),(512,14228807826),(513,16242073746),(518,4353954082179986710583),(519,614085964939802234425335799833),(532,8670924591577570017474),(539,532543),(544,516143),(548,12953477295),(550,869298093920854161),(552,9187537022178238865602),(561,136354476007576),(562,262473514573395310948597170186),(563,1099011912359174291),(576,15052993577442286829634),(578,74837745155209866468857842288513410787466941479133198),(583,554661217604986372478236524689),(584,15034196124),(585,133605831188693),(590,8744693553474032943246),(606,194620672491619),(607,15705358563),(609,8670987641422597144714),(610,16242229475),(611,16242262243),(613,75264303281157988875903062),(621,1053945679448522926),(622,1089937637659820094),(623,12685074598),(625,128106460790951),(632,1675405039932162132),(633,1639370194860736556),(644,8597223194669492920498),(645,486447590205251631),(648,1121524965579661520),(658,35738087784496),(667,14352066847185631297582),(678,4390843049133914677277),(683,136905574121665),(691,34458075451054093767082002),(708,4464404833902378016800),(709,36573585126059736195104800),(720,616563958609284838938263388192),(729,14351864145614343323654),(730,6604465837232600956950),(731,14315123807345938333762),(732,1747451633954258978),(733,1842027226129039394),(734,3350797),(736,1769969632091111458),(737,32947139744644018567708706),(738,1805998429110075426),(739,14499591248083033849922),(740,8523413689380864647334),(741,247613398103517356856353030178),(743,3350827),(744,1121524411998199942),(745,3186995),(746,136351925067834),(747,36272091640008663909163026),(749,124804368777350),(750,67706967188409578135806048),(751,3187015),(752,14647165200672710262850),(753,3318097),(754,14942313105852063088706),(755,15052993570294320398402),(756,80273610948709),(758,806209212203679826),(762,80273610948638),(763,3187027),(764,1035908187906162790),(765,1044962121035858055),(768,522453295063998496),(769,1089999766509469807),(770,8560117965864955469854),(773,1089951383434608754),(774,702641815480746012),(775,1116972981198831736),(777,36272091640008665385730114),(779,1053922586415644778),(780,657604719695413264),(781,436897547668414481),(786,4353823445353052389407),(801,1044962121035997319),(815,136903694680181),(841,1103446787610001458),(853,1094477526137757862),(856,1121523315976560841),(857,63228093325386),(860,9187519004480590168217),(861,75264598447103409489559705),(862,63227824889878),(864,66527836168254),(904,122408203798455938494070850),(941,16711876809),(942,33247747651866065744683025),(943,2398355983548618637329),(944,297140974715023048830106271778),(945,1094503917638443206),(946,105565331505215),(947,436897547735801887),(948,15839617219),(949,544999333566021687),(950,6715317470896962609180),(951,1058448728514674830),(952,33249260347934903160397866),(953,828762948495417479),(954,1094478076094898346),(955,1058439924568932382),(956,828762948696744083),(957,792729752825897095),(958,105565599940671),(959,12886392895),(960,15436030071),(961,16644882551),(962,53331682918429),(963,136351656632407),(964,16644489335),(965,136354878374007),(966,3947882487389555646478),(967,134705946517679),(968,1044958822836748464),(969,8965991420966902775942),(970,136355683164247),(971,136355079839911),(972,4353683833214512390166),(973,292768064599425056),(974,65288783413194361027068039),(975,136905037242544),(976,75263971064079190686351406),(977,292766964349403167),(978,106115221545120),(979,436884901674221593),(980,80273610948694),(981,292766965087731744),(982,873801142584434822),(983,864771402066083904),(984,1008886590141939808),(985,837749804301860922),(986,106115422937263),(987,100065961238662),(988,105565331054656),(989,12214788126),(990,819735405792378934),(991,1116998272918667321),(992,1040432131183337622),(993,1117015865104736310),(994,9150593972441799458873),(995,297135834677153674679864803352),(996,136354475204704),(997,16643973150),(998,1013429225385042039),(999,22655773361570787826913703876312288340891694727265),(1000,932347938948300939),(1001,846779546028261515),(1002,531488535422361650),(1003,136905506881720),(1004,103366643826827),(1005,67706745750898610778406958),(1006,1058448728581857446),(1007,12215238719),(1008,1062978718233223343),(1009,1008911881861857343),(1010,1117025761380720704),(1011,1117015865104982112),(1012,133053792837696),(1013,106115490054319),(1014,1094504467595583658),(1015,1094503917571162290),(1016,63228093325338),(1017,136904834859038),(1018,136904834859094),(1019,123158188392481),(1020,846779546229465235),(1021,1121520015226888345),(1022,126457260597382),(1023,106115154436262),(1024,2765597329523823590510929554544351533463248983),(1025,516126),(1026,1044962120432017583),(1027,1040432130981970062),(1028,126457662529566),(1029,1089997560506671187),(1030,128656685785118),(1031,842269348726947979),(1032,63226079830045),(1033,1053928081825734717),(1034,927847088032440384),(1035,12886327359),(1036,15503745190),(1037,292764765326147615),(1038,1121524414145224734),(1039,783706608773414958),(1040,7084081197443707306006),(1041,126457662529622),(1042,927821796849270862),(1043,1094472572160409626),(1044,1008892084880662555),(1045,842269899086766219),(1046,932347939015483531),(1047,4058499894839288782862),(1048,136355281420464),(1049,16241320039),(1050,103366643867818),(1051,842274297670213779),(1052,6604686544401137590294),(1053,8670987644721400709314),(1054,1053965469784858720),(1055,15033663581),(1056,545000433816109112),(1057,292768064397901853),(1059,4353823459647710224415),(1060,2393477855931832759431817347678230),(1061,4464643554371254550553),(1062,517946946456313882),(1063,15100133406),(1064,544999333096251417),(1066,12550873242),(1067,59379802398749),(1068,6309281903255692296206),(1069,1121502422705299632),(1070,2028448957264014187361744988487686),(1071,35738087669786),(1072,136347294523422),(1073,102816283836477),(1074,35665599327128518891135001),(1075,6530642832140206915598),(1076,7785111581),(1077,12684460124),(1078,1013430876397371481),(1080,770149625167831066),(1081,6494042121949904592922),(1082,797172872333721632),(1083,6604465837232668205078),(1084,851216067862134816),(1085,56523849801464235422056480),(1086,571996609764109536384279568406),(1087,797172872333688864),(1088,1116976274834137143),(1089,9150422825756194070571),(1090,1121529913382019285),(1091,123709084262415),(1092,136905506881729),(1093,116562259992770),(1095,129207784136843),(1096,15905751100),(1098,4464404833902042415136),(1100,864757652734271518),(1101,1116999922856960055),(1102,33249260347934903160397838),(1103,4353683833214512390169),(1104,129757875929289),(1105,851216067862069280),(1107,1049405241550372920),(1108,4464643547774184783897),(1109,1103448437078949944),(1110,9150449786876590481433),(1111,127008761307337),(1112,864776894657568827),(1113,995414828352340162),(1114,1117022465396703432),(1115,1121520016837673154),(1116,545000433816191058),(1117,15905751132),(1118,16712007896),(1119,545000433816240184),(1120,70730425458098923123892320),(1121,9002983991055238496320),(1122,4353954082181329248338),(1123,684627416971264024),(1124,12953452704),(1126,123709286916290),(1127,1094477526070509718),(1128,1094477526070542490),(1129,16442425404),(1130,114912791191690),(1131,119310837670022),(1132,436899747228549145),(1133,1099011915513651410),(1134,1094498968359362743),(1135,133056142303399),(1136,292766414727798810),(1137,66528171900990),(1138,247614305056154502556540813318),(1139,15906717917),(1140,136904701509808),(1141,869298094524833945),(1142,50582501416991),(1143,396364600662482975),(1144,1013429226861772953),(1145,13959503921),(1146,515019630702589490791522238489),(1147,481935742965375005),(1149,58830449401898),(1150,16443203754),(1151,102815746990234),(1152,941366132379713688),(1153,4353868498392762802201),(1154,5756068777307792465944),(1155,62871522110311706454532236),(1156,6510166042),(1157,4464643543925894299718),(1158,64876488146991),(1159,1099011914909311159),(1160,16309305554),(1161,136905506963639),(1162,9150422813659485626426),(1163,6510231626),(1164,106115221422225),(1165,4353827965996116664345),(1166,4058720588815631900689),(1167,15570698321),(1168,114905475416096),(1169,1121530463943147736),(1170,4353827965996116664351),(1171,6510280736),(1172,7158183480145401471146),(1173,932356186828841102),(1174,53332219789341),(1175,8966176068551893532811),(1176,8966176093294126809288),(1177,544988887400054809),(1178,1121530463540412625),(1179,73449401725068866288173190),(1180,10402627666),(1181,64878098899006),(1182,517962341497954329),(1183,96218677125262),(1184,8375353294700285845574),(1185,106114684551321),(1186,34088820293661),(1187,436899747295928345),(1188,8560284662281073656002),(1189,1121530462130856089),(1190,833232459436818536),(1191,544999332425162777),(1192,123708011675801),(1193,1044962122311057582),(1194,109413756493959),(1195,119303521927200),(1196,1035929081647349934),(1197,4353827965996116467737),(1198,554655475207451287177797451807),(1200,50583038287903),(1201,517970587902730319),(1202,9187577528178015174688),(1203,869297544366366874),(1204,129200267509790),(1205,950360688727310483),(1206,129207784259659),(1207,8523413676186859257991),(1208,8670987639222433071242),(1209,8560329705973794537666),(1210,9187518994583374905488),(1211,1040455772629418119),(1212,32989308600351),(1213,136905574113496),(1214,6510215200),(1215,8523413684433464967302),(1216,279255615845777439),(1217,136905506832567),(1218,136905506832562),(1219,129756130836625),(1221,133605831114931),(1222,12282282134),(1223,1013429226123526328),(1224,53331817111578),(1225,35666521691354353029759007),(1226,50582501416989),(1227,269902968788159846498022473772),(1228,53332219781137),(1229,100617260572822),(1230,15839133801),(1231,133606435250386),(1232,136905037242576),(1233,50583038058525),(1234,53332220059677),(1235,292764215570333721),(1236,101167352135815),(1237,1121530462130938039),(1238,60478978506807),(1239,134156727894228),(1240,64878367531070),(1241,1040432681274515591),(1242,63227757322269),(1243,35738087718944),(1245,58829375660058),(1246,133605830836370),(1247,2454419176951518759556780346638370),(1248,133605831123122),(1249,136905573728345),(1250,106115422945440),(1251,64878367334462),(1252,129207784562893),(1253,4464548950739855573017),(1254,66497229585940075653529739),(1255,15089887047995372142626),(1256,75264192533101615365374007),(1257,1121529913381945557),(1258,58829173940253),(1259,1022381994384711762),(1260,136905507012792),(1261,1094504467595583690),(1263,12953297049),(1264,544971292999606304),(1266,544998784011722814),(1267,114361021202492),(1268,53331817357341),(1269,1121524412534538294),(1270,544983389170819097),(1271,544998782669152281),(1272,66528171884636),(1273,63777848959005),(1274,129207784521837),(1275,269902968788159846498022473789),(1276,833201669352587296),(1277,7158129430352400441490),(1278,544998782669357081),(1279,106115422748825),(1280,10402545738),(1281,5503180829),(1282,127008761258150),(1283,85772309971079),(1285,136903694917816),(1286,134702792401050),(1287,833201669352456221),(1288,106115489857681),(1289,126451287154774),(1290,134702725218458),(1291,833201669352685600),(1292,1835087),(1293,12550750362),(1294,846779545692643467),(1295,1058449279075721355),(1296,517949695235383327),(1297,136903694753952),(1298,8560329705974532784322),(1299,1121515617918664857),(1300,16711999704),(1301,8671014673466326098114),(1302,1121523865061171353),(1303,136903694885065),(1304,129207783759947),(1306,102816686727318),(1307,119303521828896),(1308,136903694917815),(1309,103366643867802),(1310,102816619405466),(1311,1094478076094898330),(1312,136905506832571),(1313,136905507004632),(1314,1121520017106206913),(1315,8966153550553824026798),(1316,123616354697178089196371985),(1317,16443203738),(1318,66528171753532),(1319,12064621030353373036610),(1320,1121502422705299616),(1322,2434171435411844410366175868420162),(1323,136904768463032),(1324,63778184462365),(1325,1058470171071824010),(1326,109962371137673),(1327,1117015863091535904),(1328,16443252896),(1329,1094477525197996179),(1330,85222352937094),(1331,1099011915513651378),(1332,8375353294700285845542),(1333,1121515066819838012),(1334,116009685147786),(1335,6715317457704366555168),(1336,1053955574717079606),(1337,1062978718233125003),(1338,6309281903255759478798),(1339,9150404751430072582169),(1340,1058448728716075162),(1341,873792346357121158),(1342,66526963302425),(1343,1094503917571096746),(1344,436896997979717657),(1345,52896777140671973016698912),(1346,14315123796898765725730),(1347,1013431425616593053),(1348,14905419607257471377442),(1349,106115221422237),(1350,133605831155925),(1351,14563418144),(1352,1058449279075868826),(1353,8670911078028834889870),(1355,8597223194671170576526),(1356,14564352146),(1357,8486322025257252274310),(1359,8633913992245169733770),(1360,96218408689806),(1361,64878568546335),(1362,1053969321632858279),(1363,136905506963643),(1364,103366643761299),(1365,544755278406032920444406988938),(1366,136904701427878),(1367,58827831894045),(1368,58830046748698),(1369,6161707950666083065870),(1370,873796744135131270),(1371,102816082509963),(1372,1040432681274695830),(1373,67707557569739948162424879),(1374,1040450824827379878),(1375,614076294639892306686871207968),(1376,1040432681274720431),(1377,977397681063739568),(1378,8486511180284925698087),(1379,9003020029747459407968),(1381,2028448957264014187378790304645154),(1382,2398355985747641892881),(1383,396364601467789343),(1384,123155503849561),(1385,136905574211810),(1386,702614872546091038),(1387,8929021365024385925136),(1388,106115154436246),(1389,130302598029450),(1390,4353949574183386759218),(1391,10805321816),(1392,824256600088977543),(1394,12416393279),(1395,15705374896),(1396,531488535422451799),(1397,62871780364736984255660168),(1398,10402668618),(1399,1040455772562309254),(1400,1094503917571063974),(1401,1035933472713662528),(1402,1094503917638443174),(1403,12550873258),(1404,127008760971335),(1405,14832787602),(1406,1099011914573693074),(1407,1008908581582118970),(1408,16241319991),(1409,1089984367642452046),(1410,1089950282781990928),(1411,100067235774527),(1412,133051376877661),(1413,56825417187140972093505674),(1414,8670987641421523443850),(1415,1058470170803527855),(1416,864791193677455376),(1417,14832705692),(1418,123157516910655),(1419,102816552321087),(1420,1116992770998689846),(1421,1040428282691043463),(1422,1040455770549117063),(1425,824250550090326046),(1426,16443203723),(1427,101715094200350),(1428,1053944579198673062),(1429,65289410570967669760229521),(1430,128658364440777),(1431,8597223194668955984042),(1432,531487984525697074),(1433,9003105586046356045980),(1434,914334090999971996),(1435,100617059221639),(1437,15637340190),(1438,1116992773347287094),(1439,1040432130981437511),(1440,954879133305340103),(1441,927853687049093319),(1442,1121523865061171383),(1444,136354475475033),(1445,66528171491357),(1446,927825092632322126),(1447,134702523932838),(1448,8634085116382599127127),(1449,8929233021562488823895),(1450,1116955935680987166),(1452,106115490046128),(1453,103366643630227),(1454,58639839069350577686372486),(1455,105565330784319),(1456,53332219781149),(1457,129758144315435),(1458,1121531011081502914),(1459,136351656558654),(1460,109961297395849),(1461,9187523495984113320089),(1462,7969822190145430036616),(1463,7600878243190485016591),(1464,64878367195183),(1465,75263159416379038799962248),(1466,74961998034774437586477204),(1467,123159866613912),(1468,130305752514731),(1469,134156727894237),(1471,1062978719843827886),(1472,106115490046112),(1473,8670843516337842946223),(1474,1117023015421132976),(1475,1491007),(1476,927798153926205470),(1477,1089999768255258822),(1478,136905574113464),(1479,63227757674522),(1480,101167351849095),(1481,1121523862913605782),(1482,133603012305062),(1483,1089994261569142806),(1484,133049028091990),(1485,571988146730213138588402122808),(1486,544988887064510493),(1487,96218677125259),(1488,102816619511962),(1489,788223404419457159),(1490,544988887400505376),(1491,1013430876934242449),(1492,64878098759727),(1493,1094477526137757831),(1494,842274297670328455),(1495,9150593950445862617120),(1496,133606165790750),(1497,136901480038566),(1498,136901748514982),(1499,85222285762590),(1500,6494042126903478927390),(1501,74957865459660830397628446),(1502,544998782669103126),(1503,842270998262898835),(1504,136904701575352),(1505,9187451442788793073848),(1506,127001244287006),(1507,9187491977930661314694),(1508,102816686727334),(1509,9187523484982486728736),(1510,1121523863114940586),(1511,842274297670353043),(1512,102816686727303),(1513,8966135536155247394970),(1514,1089937636451647518),(1515,1121523315976356014),(1516,103911969939548),(1517,544998783004975133),(1518,100065758928919),(1519,128650310238287),(1520,66498447197151379519078544),(1521,8633913992795529732231),(1522,837755296490446875),(1523,1008885483583037465),(1524,127557241798801),(1525,13087752347),(1526,8265006115321614401583),(1527,4058639521273291857951),(1528,35666521691354353029660703),(1529,32989308665882),(1530,2398355985748178755609),(1531,842274297670189191),(1532,8486511145100553732143),(1533,134703195054263),(1534,355810761995763743),(1535,8265069151422746443823),(1536,262473514905463726972644950026),(1537,9187307264371281330208),(1538,128656685785135),(1539,1035911484024561697),(1540,13825065023),(1541,869298093920878737),(1542,1990851),(1543,1099011913835569335),(1545,8928769132108500877368),(1546,398662939412435834765463453728),(1547,828762947891437703),(1549,1040455772629491847),(1551,6899789433930282745942),(1552,846779546229514387),(1553,1058470714988478519),(1554,65288783485255803557019783),(1555,1058442681200525451),(1556,1058470169058599051),(1557,932341891634380939),(1559,70729798237268071574225031),(1560,73144476730238887306903602),(1561,35738087669791),(1562,97311141617696),(1563,7919747131),(1564,106115489980576),(1565,1121530462734844057),(1567,35738087784480),(1569,71032989125545888780402864),(1570,12953444512),(1571,129757473013905),(1574,13892321366),(1575,136905507004600),(1576,129206509478058),(1577,126456052375695),(1578,32438948716573),(1579,9187491975185238081712),(1580,56629010030639),(1582,9187573052624927637678),(1586,136904700764249),(1587,101709188128800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088077,get4 s2088077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c3e7811f0c1d 0x12141e6872f105a 0x1d3435387030d22 0x10f421d87c30e3e) (w 0x53c4008067124e 0x22523e7c18f0efe 0x9fc56548018432 0x121440d87a3079e)) (q (w 0x1a4410c806d108b 0x1c7c3a686a70e06 0x10f421d84350f86 0x53c3e780d7124e) (w 0x46423547cf8efe 0xf3c2f388e5000e 0x1a403584770942 0x1a9c3818691108a))) (q (q (w 0x10d43e1871f0e9a 0x844493843d0876 0x1e0a7877f0f9e 0xaaa3e7c19d03ed) (w 0xae2155c00d034e 0x135c2aa48538396 0x21be0e58a1c89af 0x214c307488d869e)) (q (w 0xfc23248538556 0x16c4234846b0a5e 0x148c52a857d07f2 0x12841e383cf0a8a) (w 0x10ec24c83ab08ee 0x10f43a6871f086a 0x10f442980d7007f 0x22343074853886e)))) (q (q (q (w 0x8a410888370ee6 0x214e429888d8e06 0x249c21e87030d22 0x53c0c78007106e) (w 0x225e2cf849e9127 0x127a452c59105f2 0xa0c45248cb907e 0x53c3138b1111cb)) (q (w 0x23e621e85770c56 0x18f44afc43d15bd 0xf3c1a448939126 0x1d3438f8485108a) (w 0x21fa242c6a70693 0x23e431e484584fa 0x224c14a800711f3 0x10f44728a6e800f))) (q (q (w 0x23964d286609127 0x1e1c452843d0506 0x12624c4c43d0efe 0xf1c4f349b980fe) (w 0x19dc244814f0942 0x262433b82d302f2 0x21d40a7800702f2 0x5e44c4867705a6)) (q (w 0x26260a780070efe 0x27763818b9d0cc9 0x1f42a28adb013d 0x1dfc449409f87c2) (w 0x17941c685a89127 0x26244ee49e39512 0x26260038179029e 0x2a0a465c43d1195))))) (q (q (q (q (w 0x183c16981cb00ee 0x20dc3b988cb0cee 0x67442c49e7886e 0x1d5a42cc2750582) (w 0x38400a81d116e2 0x10dc41b82770582 0x279c06b82370e42 0x53c0bc88cb086e)) (q (w 0x1394495872e9413 0x2f4c029804b00ea 0x2eac1608859002a 0x1e0c3ca82450d56) (w 0x35c41b8a090b56 0x1a44390843713ce 0x21660a781791196 0x24ae0868245104d))) (q (q (w 0x24ac4f3c9b50eb1 0x1a4424482d310b2 0x5e40a788cb0cee 0x5e40a7898913ba) (w 0x9f44524859800e 0x277421e857715ca 0x1c0c42186769257 0x216413e8ae51256)) (q (w 0x1e0a7800702f2 0x10dc43b843710f5 0x21663e4868901ba 0x84443dc0830419) (w 0x200417e819d01ae 0x47c3d8849917e2 0x1b3c3e288590242 0x10dc34487450f92)))) (q (q (q (w 0xb6c15e48598df2 0xe3c0f389be9257 0x2bba1c7c5a505f6 0x15943ea49898352) (w 0x9144eec743137f 0x1d143e4892b0456 0x2eac11589dc9413 0x1ec414a80e104ee)) (q (w 0x21645048121023e 0x18d43a287c9029e 0x1f1442149dd800e 0x27740c74a098fc6) (w 0x1be4504866e93bb 0x74441e85b09413 0x9dc07080150396 0x287641b870f0582))) (q (q (w 0x148c1c7899d0b19 0x169c2d2828d0422 0x1d0c2b2884305f6 0x1cf450e838f848a) (w 0x19bc169870d0d3e 0x1be43378a0f0df2 0x283e4138742933b 0xe3c086883f149a)) (q (w 0xb4c386869f0e7a 0x28241c7c99d0cde 0x1d144ee8179086e 0x53c00387c90df2) (w 0xc4c18b8430800f 0xb0c23b8c02933b 0x8643d149dd857a 0x28ce0418b1a943b)))))) (q (q (q (q (q (w 0x294e1288a8f0b31 0x27740038a89829e 0x16624eec14f000e 0x82406b4a9584a2) (w 0x2a760ce821103e6 0x179c250838d0b45 0x2b2621d84350902 0x2b2e13f821d05f9)) (q (w 0x133456dc503132d 0x168c1c2843b086a 0x11dc484849f0942 0x97c2b186018c02) (w 0x4cc21b85b11512 0x53c086899d026a 0xfd456d4a8981ba 0xf44484846b0b46))) (q (q (w 0x11dc25085b1079e 0x2b8c1688c0295c7 0x16642b18ae388ee 0x1b443638627151e) (w 0x53c4ee810d1512 0x2776003843702f2 0x1a3a544c605124d 0x2c6e11f8b118fe2)) (q (w 0x2c6c12f856b1621 0x434099813508ee 0x2c6e29780d69623 0x1fca58fc4370b61) (w 0x294c15e47f38a56 0x1c0a78b1105b6 0x184c30049dd93ba 0xf3c235899d07f2)))) (q (q (q (w 0x10d421d80dd0942 0xa8c4ee460188ee 0x109423549dd800e 0x43423b8b11893e) (w 0x2c8411f892a9643 0x27742c2857d0dae 0x293c19d49dd829e 0xe0c1e8847309b2)) (q (w 0x289c251849f085e 0x2a7417d44d98866 0x6426c4a4f84da 0x3742c2826d085e) (w 0x184c57140198866 0xfe421d83cf0e96 0x127c250831507ea 0x11dc2c3890908d6))) (q (q (w 0x43414e843709b3 0x26cc3054a9d848a 0x2c862c0857d0ea2 0xa7441b8245153a) (w 0x10cc3ce8278953b 0x2a7430c8adf01c2 0x1e7614e8837029e 0x158c46e8b2115c5)) (q (w 0x186418885e90bb6 0x3e40708a6d0b32 0x4cc3ce827704ea 0x5e40a7810d0242) (w 0x28f414e8837086e 0xe62099c9dd000e 0x2d409143118982 0x1e761698c028bd3))))) (q (q (q (q (w 0x289c1eb8b8d068d 0x1264128859908ba 0x24008804900a2 0x1c099818f0bd2) (w 0x17a63f8867488bb 0x300a4eec2d30cd5 0x2b8e15d8a9d8586 0x290460182d30bd1)) (q (w 0x2b8c0278123016e 0x53c22e810d107e 0xf4a22ec133000e 0x17c61c285c70be2) (w 0x117600382a308b9 0x2b8e40680ad1011 0x10dc2cb881d0b61 0x13342dd8ac89673))) (q (q (w 0x158c60185a305a2 0x2b2624f84330b32 0x2d1e24f84330fad 0x16142a94b57907e) (w 0x2df41158a1496fb 0x1af421985990ac6 0x3743ce867507f2 0x286a50ac83f16ae)) (q (w 0x7345d14b57839a 0x11740a78a1496fb 0x1e725d1c0070266 0x30463308bd38912) (w 0x4cc003814f1746 0x30662c286249747 0x2e8e00382a31745 0x29662cb856314b1)))) (q (q (q (w 0x307629985a10d15 0x5407e8225013d 0x94411e8ab70b32 0x1fcc2cb409f8d06) (w 0xaf40e6825b0d1a 0x27c59c40fd8582 0x307406b80fd04a2 0x197416985b1031e)) (q (w 0x27e1718585029e 0x1a07eca270b31 0x2e8c22e8133013e 0x11dc33d80070546) (w 0x1a4c2cc409f9746 0xb4c3ba85e888bb 0x48c0278c030586 0xa7441b810d107e))) (q (q (w 0x1172349c14f0bd3 0x15f41fc89270866 0xaf411582450cea 0x300c14e82c305a6) (w 0x1a4c14e814f107e 0x1dc0e5893e88bb 0x4cc22e809e8d27 0x2904380409f800e)) (q (w 0x11dc23583f307f2 0x10cc54a4133821a 0x2d1c38086bd08bb 0x1fce362867f01ba) (w 0x1ee4362827d0c49 0x11dc33f822b0fe6 0x4ce0a781331256 0xe140db843b0b95))))))) (q (q (q (q (q (q (w 0x9b424f82d507ea 0x9f46018a0308da 0x122408884a11326 0x20542d842d581ba) (w 0x53c11582d48b97 0x199437886990df6 0x209c0f58ada85ab 0x10ec38087f394aa)) (q (w 0x127c1fa83f9070a 0x16c42508a0308da 0x122437886fb0222 0x19942c3814f05aa) (w 0x1ee4099877f0cfe 0x4ce04f80070d8a 0x3842cc8b250f5d 0xa7441b827701f2))) (q (q (w 0x27c0998007046e 0xdd42e185a2813f 0xfe42d984f106de 0x11ac23683fb07ea) (w 0xd0c57841338b72 0x1adc41e85330e7e 0xdbe041820e85ab 0xdbc16a87d50e85)) (q (w 0x18540ce81330b3e 0x5c4e782d104da 0x1ec424c827f149e 0x47c15b89930b62) (w 0x1a7c39e810d0242 0x1a2406e85850e1a 0x158c5c641338456 0x14cc39f8553056f)))) (q (q (q (w 0x1e642d8827d05ab 0x1cfa1bac0dd0b0a 0x1d041e2852b0686 0x73402380630742) (w 0x31c04182bf0292 0x293a023c7b105b6 0x3742c28aa90586 0xe9c4d0873e8aa7)) (q (w 0x1d0403183a10a56 0x154c15981cd0292 0x8ac36780470186 0xdd406b89ad156e) (w 0x126411f874307f2 0x8ac3678689029e 0x1b3c2c3814f0266 0x6741a18aac808f))) (q (q (w 0x1b429981f70e7e 0x6ac2fd40638432 0x1d04295873f09ea 0x6fc03180d7039a) (w 0x4d42d887b10576 0x12644958121023e 0x1c0c780470d12 0x1b3c2c287e30df2)) (q (w 0x822023c09f0c6a 0x2e32031c2c11072 0x9f439f80c391a6 0x20fc2d889930a66) (w 0xfe43a141338b0a 0xace4138a030293 0x20fc41481330456 0x140c3a041338cde))))) (q (q (q (q (w 0x293c0e6846d0b52 0x161441f88290b62 0x35c06e866f05a6 0x53c33782d30266) (w 0x20fc41482b286eb 0xdd411585538cde 0x5e4344866f05a6 0x1c36787e3008e)) (q (w 0x16c2023c09f0df2 0x1d0c2be83f905aa 0x1ec216ac22b048a 0x24ac13b812101c2) (w 0x27c11b8375906e 0x63c0238007053a 0x1dcc34987b08b3f 0xa7441b82d501ae))) (q (q (w 0x158c41f85a685ab 0xb5413b80f90b32 0x5e433782d3053a 0x1c04f859f0df2) (w 0x27c37c8437008e 0x11e1288b8c800f 0x127c04fc4251405 0x117622e849e8b3f)) (q (w 0x16ce0a782a514a5 0x280c11f83f90eb1 0x20fc24f843d0cee 0x17ee3e1849e8b73) (w 0x16cc0bd814f0b71 0x127c21e863c8d27 0x1f8e23b8ba48f33 0x16cc34989938d22)))) (q (q (q (w 0x2141a345b3829e 0x13ec1b4800b0026 0x13c484812309ea 0xb0c15e82bb021a) (w 0x12841e382a51806 0x21624f8433145a 0xbb2349c83f0932 0x6142d98693054a)) (q (w 0x1d62349c14f02f6 0x280c1f983f90fde 0x10f43ab87530cee 0x16c424f852f0a66) (w 0x293e06b8787107e 0x24241fc87f30eb1 0x18f40888a03079e 0x10ec21a874d0cee))) (q (q (w 0x2674250849f087a 0x53c06e87f38b62 0x20fc3c3814f0bf6 0x53c2d986931326) (w 0x16ce5c3818502f6 0xaf2529c4f515cd 0x26ac592812305ae 0x20dc0bd827701f2)) (q (w 0x1a54ac2370532 0x279c33b46938d26 0x91441f849f087a 0x2b6e299872893cf) (w 0x27c3f94b398a6a 0x33424f843d0cee 0x1a4c4f3883f04ee 0xa640c2817b029e)))))) (q (q (q (q (q (w 0x29ea04fc0070b66 0x9dc15e82bb01c2 0x27c16b8683046e 0x1c2d98299106e) (w 0x1d0a04fc00701c6 0x19bc50183f9047e 0x1fbc3a145b38d12 0x17741f983f90e7e)) (q (w 0x154c16188c112ba 0x1a2436785850b62 0x5ec04f85b3162a 0x16ce003829f000e) (w 0x3843d882d70fb1 0xa6441b823704ee 0x1e003809f0b66 0x1c0a7847108b9))) (q (q (w 0x4641e7885c813f 0x1a9c2d886010942 0x10ec21a871f0e9a 0x1ac0348927087a) (w 0x1c23887870efe 0x10d42424069829e 0x189414189270876 0x1e1c3bf814f00d2)) (q (w 0x1c0421e86bc80d3 0x17ec06e80690e06 0x8ac238814f047e 0x27c47c809f000e) (w 0x1ae0bc849080d3 0x1a2a034c00700d2 0x1ddc346852b008e 0x1a2c27a8a88813f)))) (q (q (q (w 0x2c7c153809f0a66 0x63c09f8137057e 0x1ac2c2867f029e 0x1ae034867b000e) (w 0x1a40358ba50d21 0x1a60038471029e 0x124409f81370579 0x1a6003806900d7)) (q (w 0x1c034824b00d5 0x214c31e4069846e 0x1a4035409f887a 0x5ec2484069800e) (w 0x1a600380690233 0x68c22ec0470e7d 0x161411586b704da 0x14ac22e448581ba))) (q (q (w 0x12140e68741135a 0x10dc09f8137057e 0x1c03486890df2 0x11762488006827f) (w 0x117409b8855027d 0x8dc3674137800e 0x18d209bc069026e 0x53c504885902f2)) (q (w 0x1ac09b823700d2 0x1e0038119000e 0x1a62c285810da5 0x1ae2d8890d15b5) (w 0x165c20d836308c1 0x2dbc33d41378b32 0x220453b8644827f 0x2204456864888bb))))) (q (q (q (q (w 0x2f740698640890b 0x146c18e84288923 0x177606e86bc8b67 0x1a3a349c1bb0b61) (w 0x1ade2cc85630faa 0x1cd23f7c5331139 0x9f43af47f3808e 0x53c36687ef0fe6)) (q (w 0x8dc06b806d0432 0x300a429c1790c66 0x19b4169873108f2 0x216633682d3142e) (w 0x205c429814f0dee 0x214e00386f70d0e 0x541a187cf09d5 0xaec3ec811f037e))) (q (q (w 0x1cd42d082c3057a 0x86403687ef0fea 0x1c2c0a781790c66 0x53c42c84770d0e) (w 0x1f623e7c6f70e62 0x20dc4d487a9153a 0x11dc3e786cd053a 0x1cc440b80d7029e)) (q (w 0x18923e7c853000e 0x17ac19d46258506 0xa34167819a8bd7 0x1f0c537428d85f6) (w 0x2176496867290a7 0x217206dc33501b5 0x2c442d8485d887a 0xdd614a83749103)))) (q (q (q (w 0x1efc4008c150c65 0x1cec37b814f0d9a 0xb442808996913b 0xbec2d185510b62) (w 0x91439c8b990ae6 0x140639987090456 0x158c5cc84c1121d 0x168c1688996915b)) (q (w 0x1cd439b88ad0b4e 0x1ccc38485330a5e 0xb0c53a82ba9183 0xf3c28088c10b16) (w 0x127c25084470896 0x140623b821900da 0x162a456c8ad0b4d 0x18cc0bc866d05a6))) (q (q (w 0x53c23b889d0a02 0x1cc4343873b0dee 0x205c06b87cf000e 0x3845fb458b8932) (w 0x15f42d847cf853a 0x23064e3868c913b 0x287247cc2db1419 0x200439d49e78586)) (q (w 0x121c24185e6941b 0x121e08f80148907 0x2872537c2371335 0x31743754a758592) (w 0xc8400c4a778dd2 0x18dc36987130e8e 0x9445c68ad30b32 0x8ac0f485330546)))))))) (q (q (q (q (q (q (q (w 0x11ac1f989848033 0x14cc53b8019023a 0x1df423b81e90a5e 0x180449340198756) (w 0x1bb431d86d7023a 0x9f42cd49858b56 0x1ba431484f5069a 0x11dc299895712c2)) (q (w 0x1df400c898507f2 0x1b9200cc1e90b0e 0x22024c2c63514ea 0x26b43614a77823a) (w 0x2a2623b8a7694f7 0x261400c8a9d94f6 0x162c3be81e9029e 0x9b40fa82b095b7))) (q (q (w 0x16ac06e822f03eb 0x162c56d80fe968f 0x2c7c1648c1c95b7 0x19ec33e858508ee) (w 0x7a40a78adb0d12 0x2b6e2c580ff0efa 0x198c37482d30b41 0xabc0f887aa963f)) (q (w 0x2dbe164811d055f 0x2e8e0f48533163e 0x29ee5d18a7714f5 0x1b3c33782d30265) (w 0x1df40f4883f14f6 0x30742d84a7b81fe 0x19f42c282c708f2 0x29ec344867b0cba)))) (q (q (q (w 0x7a40a78adb02f2 0x29ee2c580ff0efa 0x29d63708a750c61 0x2f2a53dca7b0931) (w 0x1f8c3774adb89ea 0x16c416482ae9747 0x264c3c38bcb823a 0x1a225fbc0ff1746)) (q (w 0x2fc24c2cbf7130a 0x26125fbc2fd03e6 0x29ec3be81e9029e 0x2e7433149858b16) (w 0x7a45e58c158dde 0x212260ec7870efa 0x1b943378829058e 0x7a406e8c1d0f8a))) (q (q (w 0x239260ec7870efa 0x3fc60e86cf0f86 0x19f4163858891cb 0x239432e86910cf6) (w 0x29ec4c281790efa 0x1c02163c58b029e 0x2d1c37e86ff18ba 0x4742d885330a5e)) (q (w 0x1c0a472c6c50cfe 0x53c47289858fc6 0x3fc36d877d03d2 0x162c16387b90df2) (w 0x14cc56d86e8858f 0x11dc2d8829d029e 0x20bc0db8ac891cb 0x11dc0368219069a))))) (q (q (q (q (w 0x53c33e88e50b56 0x1b7434b829d01fe 0x7a43be82c70c52 0x14cc58f46978b16) (w 0x239633181111102 0x29ee07f814f15fe 0x7f416781b70f8d 0x19f256dc2fb05fa)) (q (w 0x7a434b817914f6 0x2dba34bc58b0efa 0x29ee0f4877d029e 0x2a223eac5ab0fa9) (w 0x3fc0a78a7b0efa 0x7a253dc6970b16 0x20fc53b4aff96de 0x2d1e1158bf2963f))) (q (q (w 0xb8257fcaff163d 0x2c7e299868b08ee 0x16c42c082e10d15 0x53c170cb1f08ee) (w 0x2dbe2be8674963f 0x3fc34b8a7b163d 0x1a5e2c581e90efa 0x84c10a87c705f1)) (q (w 0x53c07682c90f56 0x7a434f873d04c2 0x1b9416385870efa 0x1bba34bc58b0d2e) (w 0x1a5c2c580ff12be 0x29ee0f88c3292bf 0x29ee53d82c90f45 0x257c0a78a89029e)))) (q (q (q (w 0x162c07f877d03d2 0x1f245e586e492bf 0x1df40f4814f12be 0x264a4afc6970b16) (w 0x1a5c2c580ff029e 0x1a5e4af868912be 0x26a407c85d10b35 0x257e14e827704ea)) (q (w 0xac451381bf18a1 0x257c27a822b0b36 0xa7437985330dfa 0x29fc1df84ec963f) (w 0x6fc0ce86fd0982 0x7ec0fe85810fd2 0x1e3437f8b1f0b62 0x1bf23c6c06d023a))) (q (q (w 0x16043f48a270d76 0x7c437f85b118a2 0x8ac15881bf038e 0x1bcc315878d12be) (w 0x8ac62a41f1823a 0x7c40bc866512be 0x3fc3be81e90932 0x162c34b86db058e)) (q (w 0x10f456f86f883e3 0x162c07f81f10e06 0x1a5c33f86970df2 0xb1e559827883e3) (w 0x218a2c5c2c904c9 0x1a5e13682fb0456 0x1df650f80c71615 0x1df416184770b41)))))) (q (q (q (q (q (w 0x1e3623b8ac88b43 0x16ac2c38601093d 0x11dc431c16305ce 0x2b26547859a92bf) (w 0x58c4af8adf8fea 0x35c3af827d0a66 0x2f024afc16305ce 0x9f44af86d3037a)) (q (w 0xb9c06b85330ebe 0x10cc4e8495f82c6 0x18ec25c83f90d7a 0x18641a18c5d09ce) (w 0x13d450f877d023e 0x18dc31c862701ba 0x14cc161895f0c66 0x186617380d70a5e))) (q (q (w 0x18cc31686230f19 0xbe410c821504fa 0x35c0b1861905f6 0x26743c6461985ce) (w 0x43406e86970326 0x1d7c13e8acb0432 0x9f43f9816305ce 0x14cc2d581630ebe)) (q (w 0xb0c15e82e701ae 0x8640b187a3021a 0x166a311c2e701ae 0x1a5e27a862d8546) (w 0x35c29986d3037a 0x18dc2d086388efb 0x1864086877d0c46 0x35c297853302c6)))) (q (q (q (w 0x13d456445a185ce 0x1f642ed46198c6e 0x188e1228bab137a 0xa740b185ab09b1) (w 0x2fec2cb44d985ce 0x188c26c870b0fea 0x14cc0b182fb0586 0x35c10c829d106e)) (q (w 0x58c1a744d985ce 0x86426c810d1476 0x14cc2d0829d0c32 0x58c17380d703e2) (w 0x136636887c6869f 0x77426c82631545 0x1d7c17d8193036e 0x58c17381fd03f6))) (q (q (w 0x3b403682190b0e 0x18cc4d6862683fb 0x7f617380d703fa 0x98e10c81630f45) (w 0x20dc11b87d91641 0x20cc56f84d9853a 0x98c16186230b62 0xa7441b816305ce)) (q (w 0x188c26c85b08b43 0xb6c319829d106e 0x35c1a781fd0b42 0x18043e141fd85ce) (w 0xb9c23b849f087a 0xd221a7c5ab02c6 0x10f43e1843b086a 0xb9c0fb849f0326))))) (q (q (q (q (w 0x11dc036821902c6 0xd3c08682bf037e 0x7dc50686cc83ef 0x58c4f3816305ce) (w 0x18cc3f1863c83ef 0x7de0b181f70693 0x22341a7c27d0699 0x11dc24f843d007e)) (q (w 0xfe0b182e701ae 0xfc280c5010e75 0x35c0fe81f702c6 0x7f40b1834905ce) (w 0x7de3c48aa2807f 0x58c41b809f124d 0x35c0fb8163069e 0x7dc0b1850105ce))) (q (q (w 0xfc1a482e701ae 0xfe24c816303fa 0x3044431810d1429 0x58c1a7816308ee) (w 0x7de0b1834c813f 0x27e173809f01ad 0x120c2f28435093d 0x16ec0cd83cf07a2)) (q (w 0xb9c4d6408d811a 0x1a5456d86608337 0x66c0b182e70da2 0x3b410c806d013e) (w 0x161c01f82e701ae 0xfe435d863a813f 0x14bc23586370c72 0x24b421985b10a66)))) (q (q (q (w 0x187c2c2811108f2 0xb9c06b809f0c4e 0xbea04fc03f02c6 0x18cc336821905a6) (w 0x58c17380d7013e 0xb3c046409f807e 0x1c7c3a686a70cee 0x7dc141827f143a)) (q (w 0x1b410c816305ce 0x2360b182e7141a 0x18cc31e8b9d0c3d 0x35c04f8853011a) (w 0x23601f816305ce 0x7ac1698667132d 0x158c2d185a7099a 0x10ec21a83cf0b32))) (q (q (w 0x11dc24f84a10866 0x58c17380d70a5e 0xb9c44e409f853a 0x19d43a58ada8337) (w 0xb0c311819b0d4a 0x984076809f04c6 0xb9c06b806d0432 0xa7441b858702c6)) (q (w 0x27c5e9866c813f 0x19da04fc163053a 0x7de0b1819b8fc6 0x1d4c3ab84c111b9) (w 0xfcc1fc843d0eb2 0x44423c846b093e 0x58c299852f03ee 0x1d343538ada83fb))))))) (q (q (q (q (q (q (w 0x7dc23c849f087a 0x86413080ed03fa 0x58c17380d700da 0x1794146875e83ef) (w 0x12842258447079e 0x1cec3368479093e 0x7dc38487330d3a 0xb9c06b8219013e)) (q (w 0x14cc30c409f82c6 0x18cc088829d1102 0x187c23c879908f2 0xb9c06b809f0c66) (w 0x2fec5c6409f82c6 0xfc04f808c83ef 0xf4c2f18606807f 0xb442d1838d09e6))) (q (q (w 0xe344fb408d9806 0x139a04fc5a30b4e 0x98e19081fd8636 0x16642b1808d0941) (w 0xb9c5fb408d82c6 0x232146c5ab02c6 0xa8c046c49f0876 0x35c297847712ae)) (q (w 0xb3e045816305ce 0x1662168c27d1035 0xb3c2d8434991f2 0x8fc26d42cf85ce) (w 0x11a21c6c2db069f 0x10ec21a84250be2 0x11dc0b1849f0942 0xb3c2c286d10d8e)))) (q (q (q (w 0x132c39b42cf8116 0x120e299852f0e6a 0x5042cc83a5144d 0xa8c16d88f9028a) (w 0x18404e43a5818e 0x120e15184828997 0x31741c645019546 0x140458085830e6a)) (q (w 0xb9c06b82cf0d9a 0xe36219892c859f 0x161433084770b3d 0x11dc4ab808c8a03) (w 0x35c297808b02c6 0x35c146827d05ce 0x58c28085b105ce 0x23601f82cf05ce))) (q (q (w 0x35c29989eb0c59 0x127c2198aa305ce 0x1404046866108f2 0x216401f82cf02c6) (w 0xfc0b182e7059e 0xb3e0b1881a811b 0x14060b189e30f45 0x179c27883850d65)) (q (w 0x27c28089cf0c2a 0xa0c0b184770942 0x9fe21a843b04fe 0x1d343538477093e) (w 0x58c297828d0506 0x35c06e899d0b62 0x58c493450185ce 0x2343c485010f86))))) (q (q (q (q (w 0x7ce0f9826a8a03 0x167e0b182e71036 0x168634e87331509 0x4140198c1f10a9) (w 0xd6c01d80c90206 0x16845f4854501aa 0x1c2421982cf0422 0x1cd4366870b0d3a)) (q (w 0xf8429787370a66 0xb9c2cf88a5019a 0x1efc55186cd02c6 0x35c0f885010e76) (w 0x2343c4803f05ce 0x19dc13f892c81ab 0xa0c38f874d0d4e 0x35c551852f051a))) (q (q (w 0x1b6213fc16305ce 0x9fe0b1827f1126 0x19b40b182e71085 0x1e2406a827f0f7e) (w 0x7f2046c499011a 0x25642ed80150ba2 0x48411b87cf04ea 0x35651e829d106e)) (q (w 0x9145d585db1379 0x20dc16d862283fb 0xa3616d84d884ff 0x17a226cc1210749) (w 0x58c601450182c6 0x11dc2808a3b0586 0xb9c06b8483053a 0x120e01f808d01aa)))) (q (q (q (w 0x58c17388a30c45 0x58c17388808a03 0x2822cfc10d08ee 0x140628082111242) (w 0x12fc5fd84e10b2d 0x26f40fe892f0642 0x22022d0c2450d56 0x168444e86750222)) (q (w 0x20dc0b182e70b3e 0x35423b8483053a 0x1e743364483811a 0xa740b184770906) (w 0x2e8206ac08d01aa 0xa540fe41d183a2 0x24ac0fec121023e 0x2e943a94483848a))) (q (q (w 0x26cc5d2860e8b3f 0xba2cfc4770b3e 0xcc070807d035a 0x47c14a859e805f) (w 0x25622cfc5330242 0x167c51e45a1846e 0x17460908c1e8b3f 0x1cd401785e3947a)) (q (w 0x16c22cfc5330b3e 0x1cea2f2c2e70f2a 0xb9c2f284dd89ba 0x35c2cf8a3d03fa) (w 0x2f220fec16305ce 0x29fc29083c511be 0x1e4027805107c2 0x232c09187530eae)))))) (q (q (q (q (q (w 0x24503459f906e 0x58c14a859e8bcb 0xb9c06b852f0a66 0x1cdc16988ac8b3f) (w 0x167c39d866d0e6a 0x23406a81fd08ee 0x35c2978533007e 0x37c4cd459f85ce)) (q (w 0x58c28045e98486 0x9f443c87748a03 0xb9c44084dc8be3 0x1402300c47702c6) (w 0x20dc09180790086 0x17c602785f08a03 0x48c05b8257181d 0x11dc30085010be2))) (q (q (w 0x167c086816305ce 0xfc04680d503fa 0x232c3d4450183e2 0x16822cfc8370c1e) (w 0x7f40b1859f005e 0x1686046803f01aa 0x74439b88cb0ead 0x3540fe81630b42)) (q (w 0x14bc280803f011a 0x23414a82e701ae 0x1686127810083a3 0x17c601980e11352) (w 0x14c27289210789 0x26f449782c1097e 0x20dc23b82450d56 0x58c2f8859f00f2)))) (q (q (q (w 0x19b446586768b3f 0x58c2cf86010222 0x3540fe81d1052a 0x14040f8803f011a) (w 0x23642e8756807f 0x168201fc03f0931 0x3844d48279003e 0xfe50c803e81ab)) (q (w 0xb9c06b801914e9 0x2c094401982c6 0x1b9c2f041d18012 0xf4c16185f3055e) (w 0xc4c204834b0296 0x1d9c238838300c2 0x255c5138925159e 0x31c0828433037a))) (q (q (w 0x7c45f581d10f6e 0x22c2d5810d02c6 0x35c01f80ff0032 0x2a720fec2a305ce) (w 0xfc07f816305ce 0x2dca0fec1fd055f 0xf4e00a80330996 0xc8418e85210e31)) (q (w 0x255a1e9c1d307a6 0x3ac0a1810508e2 0x58c1e9800900ba 0x2d942cc43d3818e) (w 0x10265b98a27006a 0x6bc2fc85db09d9 0xf4c03c807d0786 0x50c28881ba87a7))))) (q (q (q (q (w 0x74c204806118a2 0x14bc1e98013001e 0x35c29983e1018e 0x6424c82a305ce) (w 0x7f401f80ff03e2 0xb9c5e587b28033 0xcac20441bb82c6 0xa8c0a0848f00c2)) (q (w 0x6415741fd818e 0xabe03081428033 0x2f0a1e9c25b0295 0x31c0a1448f944e) (w 0x6650c80188997 0x324280c0370215 0x167e513848f065e 0x2d43bc45a1853a))) (q (q (w 0xf544ba83468bc3 0x7445f585a1065a 0x1784094804906d6 0xf4c5c645a1853a) (w 0x10241a38c510a22 0xf8404e8035018e 0x13c02180490b42 0x7442f0812906d6)) (q (w 0xa7401f81f117d6 0x32461243478032 0xa74513848f0b3e 0x11dc08e8b1086d7) (w 0x4400981bb0f66 0x15120ddc163001a 0xe9c26543d38452 0xdac1ea83d30746)))) (q (q (q (w 0xdae17380d70376 0x7f22cfc29d0811 0xe8c4d08959049a 0x167c1eb80610996) (w 0x7c41a381bb06d6 0xfc07f82e701ae 0x6624c8019053a 0x11dc0b182e711c9)) (q (w 0x58c17380d715fe 0x6601f80ff0032 0x35c53d81631745 0x6407f816305ce) (w 0x2a245d141bb807e 0x1d5a0fec16305ce 0x6ec0fe43479106 0x6601f801901fe))) (q (q (w 0x102201fc283059d 0x26840ddc5270546 0x2e320fec70f07c2 0xd3413e82cf8682) (w 0xb4c33781fd0c6a 0x20f439f82e701ae 0x16c417380d70a66 0x1b3c2c2874505ce)) (q (w 0x64398849903e2 0x1ec411b87d886d7 0xa7441b87cf07af 0x3541eb44098586) (w 0x7c41b5829d106e 0x35600c87450586 0x14cc41e81fd0e7d 0x26b420486ce83fb))))))))) (q (q (q (q (q (q (q (q (w 0x5540bb866f03fa 0x35c0f8849901aa 0x643a2873105ce 0x2a8c0fe813281ab) (w 0xb9c06b8a1d0c6a 0x1d140f884990b0a 0x6439886cf01aa 0xdae50e86348267)) (q (w 0x7f413f828d0b61 0x9fe14e873101ae 0xb9c41f82d50565 0xdac13f88290cde) (w 0x1cc417380d703e2 0x4cc00c874501aa 0x7f42d840d58932 0x1d1417380d70932))) (q (q (w 0x19bc0bb87310b0a 0x3540f886cf02aa 0x13643d841338032 0xa7441b870f0f9e) (w 0x3540aa866f0266 0x35600c81f10e8a 0x28a099c5770c49 0x5403e803310fe)) (q (w 0x4cc11582bd023e 0x18d4387883d143e 0xb6c17380d7069a 0x18d41f08aa31412) (w 0x7c436787c5069a 0x161c00c82e701ae 0x8ac1ba41338aee 0x120c3a185650faa)))) (q (q (q (w 0xb9c39885770b62 0x19bc1698bec84ff 0x4cc17380d704fe 0x6439880d50932) (w 0x1ec41218c2084ff 0x1cfc01782db143e 0x52146c533107a 0x16c2159c7d91352)) (q (w 0x15dc17380d7051a 0xb5624c8731051b 0xb542bb82e7071d 0x35424c813304fe) (w 0x97a099c0190e62 0x31c1a0857710ee 0xf1428c887c84ff 0x47c00a807d0686))) (q (q (w 0x287c13f885515ee 0xf8436787310e1e 0x14cc39f82db107a 0xb9c06b84990b62) (w 0x55433781770aee 0x1f1439886cf01ba 0x6409980d50b0e 0x48408f87b084ff)) (q (w 0x1cc414680d485ab 0x4cc0aa866f02ee 0x15dc5ff827f0032 0x1cc417380d701aa) (w 0xb9c5e540d58032 0x1b9417380d70267 0x1cc4367858501aa 0x1f14424427f8032))))) (q (q (q (q (w 0x7c41648aa303fa 0x1b3c08e82e701ae 0x37413f81770032 0x1b9439886cf0b0a) (w 0x23a20fec01901aa 0x1cfc3d582111576 0xb2409987c90b02 0xb9c06b827f8e62)) (q (w 0xa3600c80d50dca 0xdae13b80df1379 0x97a1bac4c11225 0xa541a080c7024e) (w 0x7f408e82e70592 0x49e00c80d50dca 0x49c337815504fd 0x35437282e701ae))) (q (q (w 0x7f416f41278032 0x14820fec12701aa 0x1e41e284e510e2 0x9dc06f87b106fa) (w 0xbc14a824d09be 0x14cc41e873f07c2 0x4742d882c301ae 0x7f414681770dca)) (q (w 0xb9c00c80d5024e 0x1cfc14e82ce81ab 0x1cc406a87c90b02 0x6624c81fd0032) (w 0x22f206ac2e50b61 0x13d43fb89270866 0x6433c85330d16 0xa8c47e80fc824f)))) (q (q (q (w 0x2f5c4d085150a4e 0x1a2c346812707c2 0x1a0c33c85330a5e 0x19e417285b10032) (w 0x3f600c867b0b0a 0x1a3405688410d1d 0x10f4299852f0d16 0x3f434882830b62)) (q (w 0x19f433d84990b0a 0x6433c82e50d0e 0x49e5b8868c81fb 0x91434741fd85ca) (w 0x1a1c341857d0566 0x17d213fc29d106e 0x269432e87cf143e 0x1a1c13f86b70866))) (q (q (w 0x1a0c15982450456 0x9fc0fe829d106e 0x3563e580d483fb 0xb940fe87cb024d) (w 0xbc2f485f4824f 0x3540bb85330d16 0x1a4421e8499124e 0x19740938a1f0d0e)) (q (w 0x1a1c348843d134a 0xc1c39d40d583fa 0x37c2fa41278f2a 0x6b42ed41fd81c2) (w 0x35433c427f897e 0x6407e867d0032 0x160c2bf896881ab 0xb3e15187d6851b)))))) (q (q (q (q (q (w 0x271a16fc527130d 0xb6c33542e78afa 0xe3e3b68676860f 0xf5e36582830e5d) (w 0x1a439a85830d99 0x120e16d80d48813 0x19744d28bfb1385 0x3f414e86830906)) (q (w 0xb6c32e40fd8032 0x1a1c348843d134a 0x19f406a801901fa 0x15f43a840d58032) (w 0x19b207ec8330e6a 0x15d4345448396de 0x6ec2a044cb8d22 0xb8427a817707c2))) (q (q (w 0x14bc342868b0d1a 0x1a0c17285350a66 0x136629389a08377 0x12e4272c22f1661) (w 0xb840dd8ad48b3f 0x19e417285b105ca 0xa9c07f81f10032 0x2b45ea41bb81aa)) (q (w 0x1a2c346847705c3 0xb242d885330a5e 0x19e40dd869105ca 0x25c20ddc0d50032) (w 0x16861908011063a 0xf1c1f387f70945 0x289c2d285231342 0x2e34302859b0ac6)))) (q (q (q (w 0x2c9c3e586831676 0x3fc16485810d16 0x6ec06a82a70032 0x6ee2be8adc81ab) (w 0x6600c80d50d11 0x1bf206ac9c9091d 0xaf21f3c6c518b2 0x17862b089bd016e)) (q (w 0x64356876507cd 0x13b441c856087cf 0x13d415189d88bd3 0x16d62da82ba8be3) (w 0x1bfc29787b90b61 0x17ce00c87650d5a 0x27d2300c19d15f1 0x11dc19985a306f2))) (q (q (w 0x2b4c35885630ad2 0x289a303c7010982 0x186637986b91392 0x12e42a78c650859) (w 0x3743dc83f90c32 0x126433f86c50dee 0x181c00c83e70be6 0xf9c2f984990de6)) (q (w 0x1b12303c0190df2 0x1c0c21e867f0bba 0x6437c86f70c0e 0xfcc19a85e88c33) (w 0x1c04260842d085e 0x181c381843d0c32 0x17cc37b87b901ba 0x19fc36287650df2))))) (q (q (q (q (w 0x1bf21f3c3e70032 0x1bdc2c086ad1752 0x17a600c86fd102e 0x19922f9ca0b091d) (w 0x71c4c0460782ae 0x12ee25d8b308c33 0x36e273843301b5 0x43408e83a50db5)) (q (w 0xfe4501846b0cca 0x17c437b86f30e02 0x7c42f486f908ee 0x13620f8c0190cfe) (w 0xe9622a8a271116 0x17c614e84f50b36 0x1bfc29786c10ded 0x7c438186ad102e))) (q (q (w 0x15dc2e546258032 0x640f887030dee 0x18b609087ae8b97 0x1b6a33cc837147a) (w 0xfe433f867912c2 0x199414a802f0dee 0x11dc24f81570fee 0x1bdc21e867f0e02)) (q (w 0xf9c2f488170b96 0x6437c81f10e06 0x130411d836a8033 0x17a43128019052a) (w 0x15fc33d401987ce 0x15ec369402f8d1e 0x10f421741f18afe 0x55c0b0861e86d7)))) (q (q (q (w 0x93412d855c87cf 0x17a60c289188b97 0x5b61f3816d0c41 0x16c21f3c4c10b95) (w 0xa3433d46258fbe 0x19e60c289fe851b 0x142b285f707f9 0x101c232809f0b6e)) (q (w 0xf44484846b093e 0xf3e3c28111079e 0x521fec5770e5d 0x17de13b89a901be) (w 0x259234ac1851191 0x264a34ec25b029e 0x93434e86b1949e 0x20fc0a7801d0fbe))) (q (q (w 0x64187801902f6 0x25e234ec019053e 0x1d043728689038e 0x35c161869d0d67) (w 0x2594358469d8fbe 0x20fc0b6825b049a 0xbfc3ef801d13be 0x1acc00c869d044e)) (q (w 0xbfe16187df01ae 0x19f432e811505d5 0x2a244c942eb8d1a 0xc34152814f1746) (w 0x2ea34ec01d0612 0x1ace33e865d022a 0x1aca35bc16d1539 0x89c0b686b7053e))))))) (q (q (q (q (q (q (w 0x277c41f869d8d3a 0x9943aa46b3803a 0x19cc1668c55045e 0x14bc34686d50dd6) (w 0x23a359c9df0d66 0x4744ef866f059a 0x1d043728689038e 0x643ef80d70d66)) (q (w 0x89c34a42ff85fe 0x1adc14685b08d2b 0x1a5400e87df13be 0x1812146c01905fe) (w 0x249c34582a509ea 0xe3433846059326 0x1ac41c6cb8d0b32 0x5b4129825b049a))) (q (q (w 0x35c146853313be 0x6434a801d0fbe 0x277c1268552851b 0x74161828d0d12) (w 0x277c00c428d8032 0x20fc34e801c8aa7 0x123c26c84c48d3b 0x15bc2b580d51116)) (q (w 0x4740fa40d5871a 0x17ec11580dd182a 0x5b430280d5149e 0x16ac41f801d0bd2) (w 0xa342a9869d0a66 0x35c24c82ff0b42 0x6414f80190fbe 0x1b3c2c2862481ab)))) (q (q (q (w 0x2574022814883eb 0x9f442440458612 0x7d4299873f008a 0x19bc06e8585059a) (w 0x1b3c37286891052 0x35c146855301aa 0xbfc00e80190fbe 0x3563c48624808b)) (q (w 0x1a3433981570119 0x2c045b8408d8e6e 0x1c1a786cd0e6e 0x11416b82a50616) (w 0x52600c87df01ae 0x14bc04641f581aa 0x35c2a9814903ea 0x308c5eb408d8fbe))) (q (q (w 0x1c2d886cd0812 0x6402287df13fe 0x264c2dc8a4e8293 0x7d60b680450fbe) (w 0x356046814901a9 0x27fc00387f30109 0x277c0b6883f054a 0x3543ef80d70a66)) (q (w 0x126400c80450cf2 0x1cec1e78632810b 0x19b434387090e66 0x20fc0b6808503ea) (w 0x12641d5867913be 0x23427f80450032 0x1e00389fe810b 0x6402280850e62))))) (q (q (q (q (w 0xaf43ec8122808b 0x29dc5f28880810b 0x53c545816c811b 0x52616e88ea81ab) (w 0x13d40facb4712b1 0x197408a82cd14b2 0xa344c98686851b 0x17a406a80070cfa)) (q (w 0x11414c81490d0e 0xb3460140d58032 0x17c20a4c66d0dc6 0x18dc31c828d8b42) (w 0x19c4146867285ff 0x158c3a3809e851b 0x10cc516859909ea 0x11ac24f831507ea))) (q (q (w 0x4443c283d108da 0x14cc29782ff051a 0x5b42208149011a 0x27fa0a4c2990bd2) (w 0x5264ef8149152a 0x3154166822b03f1 0x19b437184dd051b 0xa34377408d811a)) (q (w 0x127c1fc843d0eb2 0x66e0cd811108d6 0x112c0fc8b99013d 0x249c3c2822b088e) (w 0x1b8c39d8c55059a 0x66c33687090e66 0x5b4220808d0a5e 0x188c1618826811b)))) (q (q (q (w 0x14bc04f419b848a 0x101c0cd8b9909ba 0x1e141e8846b093e 0x1ccc384866d0222) (w 0x20dc00386330e76 0x17a40b68149011a 0x277c41f80d50532 0x126400c80450882)) (q (w 0x23607180d6808b 0x2514408822b141d 0x1c372409f859a 0x20a441f8731013e) (w 0x110434489df0cde 0x1e00c808d008a 0x660b1815d0c91 0x1160b181750c81))) (q (q (w 0x2360ae81570c7d 0x23432081690cb9 0x1934227872e811b 0x18f4227861c813f) (w 0x127c250809f079a 0x35648f84a2813f 0x297a04fc477013d 0x52624d81ef000e)) (q (w 0x26ac5a282510721 0x25620b4c9270866 0x66e489823b0982 0xc2c0a781690291) (w 0x26aa0a4c2930612 0x2ebc24d883f12ae 0x1c16e825b107e 0x5a60a4849b03de)))))) (q (q (q (q (q (w 0x1c0b482dd0119 0x5260a4849b03de 0x5a60b081730c81 0x5a4310815d0c39) (w 0x5ce1fe872282d3 0x19b20fcc43f0ca9 0x249a146c6770aee 0x1c0a4867f0032)) (q (w 0x1bda17fc49b03de 0x52432482ff087e 0xbfe24d81ef000e 0x16c21c6c56f08c1) (w 0x8c46743cf8882 0xab60bf82ac87a3 0x1d421fec0cb04bd 0x1d62220c5730aea))) (q (q (w 0xf3431d44478af6 0x219c5ac43cd8e5a 0x1bbc62a86768897 0x11042238752891f) (w 0x111e27a8b448883 0x8e226cc02b11ad 0x9344ac423981be 0x154e45f865889bb)) (q (w 0x1cda2bac57d0d0d 0x160433645a18aee 0x10fc37145b98ce2 0x10fc33645e98c8e) (w 0x125c60445f18c7e 0x124613084908bf7 0xac2156c2ad01fd 0x24c4a242b18126)))) (q (q (q (w 0x1536049854c8c0b 0x1fe2311c2971725 0x16145f840b18162 0x19e62bb884a8c4b) (w 0x1d7a34ec2e317e9 0x13344cb46b185ca 0x8c612482308d67 0x315a124c4cd0b85)) (q (w 0xb9440045c3865e 0x1ade17787ee85cb 0xd3235cc15f1439 0xb8c44a434d82be) (w 0x1aee049881085c7 0x28aa05dc0930175 0xbc431243298652 0xd761ae8a2e8c4b))) (q (q (w 0x170a206c5850819 0x16142724327864e 0x170e049861889cb 0x1e1230cc2f31219) (w 0x16843ab46d182ae 0x18cc2bb863c8b43 0x1d7e5c4868a8dcf 0x156a3b2c451088d)) (q (w 0x2454371455b863e 0x1db61668b4a8ecf 0x187a3bcc47f0cc5 0x2414320477d82b2) (w 0x1e140a8877c8f0b 0x96c1c885968efb 0x1c223c6c29b049a 0x111432b4799933a))))) (q (q (q (q (w 0x90c00a479d8e6e 0x1b8c21e86e48f6f 0x123e24786908f9f 0xaa23efc2d703d1) (w 0x1d423f7c1a91032 0x1cda3aac7550a56 0x2e1441847f39426 0x1cfc29887248ff3)) (q (w 0xde1b380369003 0xd9e62287df1701 0x1f7e375852b0dd1 0x1542408c1590c79) (w 0xa4c54545518aca 0x20e61088ab29053 0x692420c299061d 0x17042b385cd0006))) (q (q (w 0x13342854003832e 0x78c0da80030992 0xd4c2e1808f03fe 0xe08e852f038e) (w 0x48a0d2c52d0e51 0x59431041e38306 0x5963be87850cba 0xa1a9c7cf0ddd)) (q (w 0x133603a80038126 0x2d72285c52310ad 0x170e0728013015e 0x25822e6c2010575) (w 0x309a3bec47707f2 0x1af4380407780ee 0x64022867e8f0b 0x6c60d888ce8f9f)))) (q (q (q (w 0x18b2424cb610cc9 0x19fc0ab8665023e 0x1ede3db82bc8c5b 0x19fa425c2451379) (w 0x90c16046078c0e 0x58c32e4853839a 0x17d20b7c60702de 0x58c342460782c6)) (q (w 0x58c34548598dea 0x181c3d7485d8dfa 0x1bfc4dd86f490c7 0x18b408f860690cf) (w 0x6642aa460782de 0x14ac37f4197832e 0x14ac30b41998dfa 0x6440a2462d8bf2))) (q (q (w 0x1ba429886e090e3 0x2e605c896a90ef 0x1d3a43ccaf30de9 0x14c439541a5834a) (w 0x1a320d2c1a50a56 0x2f82440c68b0a56 0x2d412c41918322 0x220e08d86f684b3)) (q (w 0x22363468ab10d09 0x181e0b781210c0d 0x30ba449c1ad12ed 0x56c3264895834e) (w 0x22b60ea8af6914b 0x232e16482d30cc5 0x151a0cfc491033d 0x117417e449190fe)))))))) (q (q (q (q (q (q (w 0x237e27a8a2491af 0x1b12472c1cb1535 0x55430f4485890a 0x230434248eb82be) (w 0x19445f386889183 0xdc448e416982d2 0x216439249058a5a 0x1d040b186fe90b3)) (q (w 0xb7408b468d8d1a 0x19240a8867e9227 0x56c31f49158cca 0x247e0ad86f2923b) (w 0x1bfa490cab10dfd 0x2ca2492c6f50a5a 0x1bf2495c2250352 0x2302497c6f50a62))) (q (q (w 0x5fc46449458126 0x89c464417f844e 0x24760aa891c92af 0x1bd4342815f0c61) (w 0x19bc0aa868892bb 0x1d020b7c16f0df2 0x2ae24afc7250a5a 0x8941f64965942e)) (q (w 0x25a62c186ce87db 0x19724b5c11517e5 0x245448e864102ce 0x19ac501868482cf) (w 0x12345968332922b 0x21bc49b491d8916 0x25d611f82bc926f 0x121a3bdc1ab0ef5)))) (q (q (q (w 0x25de3ba8a3f009e 0x1b6c37281630cf9 0x18d635886349303 0x1cfa4c3c1a50b61) (w 0x47c2ed496992d2 0x181e30382d4932f 0x121e4378487126d 0x209249bc121132d)) (q (w 0x52090c121023e 0xb0c49449978396 0x303a4cec2f90422 0x291a20fc415083e) (w 0x23dc37f49bb852e 0x19740b5862091ef 0x267417e416b91d6 0x1b3c0b1867a933b))) (q (q (w 0xd3e111834e9387 0x1dd24e8c29f0fd5 0x1cba4f1ca3f009e 0x15fc3ac49e79606) (w 0x15cc36c45798af2 0x1d5a2bcc5790dae 0x12824fac72f0a5a 0x9da1d6c46d075a)) (q (w 0x156a4fbc23715ee 0x67c33d455b8642 0x88c06b419f97ba 0x282619088cc940f) (w 0x10b24cac47f1329 0x15ac4d74a0b87e6 0x19c416686e8941b 0xba4043820c941f))))) (q (q (q (q (w 0xa841764a138366 0xf8c29c80e8942b 0x287625685989433 0x2872512c4510b39) (w 0x314c1054a2b84b6 0x131450c4a2d8412 0x15143cf854307ba 0x1c8c1fc8914945f)) (q (w 0xdc41da87369477 0x293e1fc8430876b 0x29660e68b350a41 0x237a52fc05d0285) (w 0x28a422884c7092e 0x29d607e84f50e3a 0x4bc2d4836900ad 0x15e088847f08da))) (q (q (w 0x166253dc28b0b75 0x175a542c297169e 0x29d40934a8b87ea 0x3f414e8bc094eb) (w 0x2c0436b879516a6 0x1ce43cac43314ea 0x110414982a8952b 0x52406b82230e3a)) (q (w 0x29d43a18b010dae 0x3f254dc7010b5a 0x35c111871d0552 0x16b453a87430292) (w 0x1b5c3808a9b0536 0x11c13a4a9b9602 0x2c0436b81a9008f 0x2c0436b829701fa)))) (q (q (q (w 0x2ace125827a953b 0x1a3a55dc1a91319 0x2a740934ac982c6 0x11e14b8046953b) (w 0x2b2e004800f01c9 0x2a6c53a8ac90e85 0x29d406a8742959f 0xe8c0a540d5959e)) (q (w 0x118419980f9074e 0x19c1e2872c95ab 0x144c0ce882f17fa 0xd5c1e484e709d6) (w 0x19d414389a115aa 0x96c2b7825d134a 0x84414b8b8d1782 0x16ac38e84f501aa))) (q (q (w 0x29d43a18b010dae 0x3f454e86bf1536 0x1a3c39c8795024e 0xf3419e846081ab) (w 0x128c275841d01da 0x13d45e08b8d0522 0x3f409385770f2a 0x29d43a18b010e72)) (q (w 0x17042ec819d04fa 0xd34036882f036e 0x2b3c10c875d03ba 0x18ec35c85ad0b56) (w 0x1afc54d868f01aa 0x3563a586a5153a 0x3f409384f517d1 0x1afc10c863b0422)))))) (q (q (q (q (q (w 0x1d0a0dbca9b153a 0x86653a81dd8946 0x1c6c3a585bb0901 0x85453a87430d4a) (w 0x2a6c54e86bf0426 0x86439683cb093e 0x196210aca750e86 0x1d2c4e7828b000e)) (q (w 0xbec54e8a750d4a 0x120454d85ad05fa 0x29d43a1871b0e96 0x1d0c10c872d0796) (w 0x1d0c24f821514ea 0x26dc376421594ea 0x2c0436b8a350433 0x16b417e827d01aa))) (q (q (w 0x35610a81b71536 0x3520dbc23704f5 0x12244f940d5952a 0x2a6c56480d4842b) (w 0x16c406aca750e86 0xd5e486872c8523 0x2921e5c2830dad 0x3ee030814301f6)) (q (w 0x12da01cc3650071 0x23d21e6c18711e2 0x125c3a1441d886e 0xbe40da89ce8903) (w 0x1e8c34741b585fa 0xfcc60787008b83 0x2b9446c86488bb3 0x1dba352c47904ee)))) (q (q (q (w 0x24f438046b9834e 0x1dfc12b890f0e37 0x1b6c40b876f097e 0x19fc57286490126) (w 0x111414b87028ebb 0x2b94324877f0eba 0x69c3d68a3c8ebb 0x24c36d86f3036e)) (q (w 0x1e123cac77f102e 0x170c21f825b181e 0x1bdc53685f70c92 0x9cc13880cd034e) (w 0x1bcc04986db0df2 0x303a2fbc77f102e 0x17644c8478587e6 0x176604986db0d7a))) (q (q (w 0x1764219843d1185 0xae41608665021a 0x9cc2fb81cb164a 0x24c36d80cd04e2) (w 0x1dfc40b86f90dee 0x1b6c0e589f684e3 0x17663bf88170126 0x176400a82430d49)) (q (w 0x9c43ca866502de 0x24c36d86f3034e 0x1be437b877f102e 0xdbc040801484e3) (w 0xfe421f842c8bb3 0x9143b987010c92 0x16b4379826f156a 0x1dfc40b80930db6))))) (q (q (q (q (w 0x1c0a137c0cd0dee 0x1d7414b8805114e 0x6dc2d680230056 0x24c36d88170efe) (w 0x137c2e145f784fa 0x2b94324843f0bee 0x6dc37b826f04ea 0x24c36d88170efe)) (q (w 0x1b6c24c82710fa2 0x9be37c88170126 0x1c02121c243177d 0x1c0c23f8b4b104e) (w 0x2c941598c3b0586 0xae43328111046e 0x20dc3b987af0396 0x19fc04986db0de6))) (q (q (w 0x9c6137877f102e 0x734088847f1241 0x39416d82430cca 0x8dc13b89a90b86) (w 0x205c33f80930db6 0x9c413785fb0efe 0x119c5c787008487 0x1bdc08680930db6)) (q (w 0xac5cd875c84e3 0x1ebc0d3827b0046 0x1bfc222837104e2 0x21540e681cb0e06) (w 0x2bdc129829704ae 0x24c36d85ad046e 0x1bdc2fd877f102e 0x2b94324827d04de)))) (w 0x4df 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282282671486142927112155422734),(3,15033811097),(12,864774697848676383),(14,12483739734),(19,127008760782983),(23,133053121749022),(27,96766688043142),(28,119307213283462),(31,4464548950739385712671),(34,83569393803297),(35,136904701304998),(38,129207784038539),(42,71031845175179849388621963),(43,66498594847610178889834525),(49,3793246403673468017879206085451798),(52,126456051982423),(53,1035941171912228911),(56,113259361722383),(57,517946396431867933),(59,1058442681200550027),(66,846779546229506194),(70,85772108308513),(71,32989308600346),(73,516155),(79,9150512885655724105760),(86,133606435250206),(88,103366643605651),(92,116010826260627),(93,56826302338070299785011226),(94,3394471143134332133395),(97,1121523313157046332),(106,16241320050),(107,11677450286),(108,32989308665898),(109,8560329705974532038743),(113,1581119),(115,12215058583),(116,1062978719843991756),(122,1058473471016042667),(125,36558171682014199202284711022618157201),(126,16242229367),(127,12886425686),(137,136905037045961),(138,10469466139),(139,136902151209120),(140,1008927825519190169),(141,53332085841953),(144,7600900817820719300686),(146,12483526811),(147,16644980855),(153,4353724367809980661791),(155,9187577550176569983128),(159,927841582420713487),(164,106115153797167),(166,292187097941491954609080025119),(178,85772108693537),(179,105563586494497),(180,123155504037921),(181,85771571175457),(182,85771571437601),(183,123158188490785),(185,136353267245134),(187,123154966519841),(191,12953297041),(200,4543804506497560939118584090755216),(202,10994736874783114616842),(203,64878904229923),(204,1053968769527701568),(205,9187573052621773529262),(207,12215058455),(208,127558450012336),(210,128658297176175),(216,73450729886136376067539078),(218,1012665177679287414144933052448),(219,102816619479190),(221,4243233078744013488178),(222,119309226336310),(224,1121530462734917785),(225,47283362340893),(226,1099011915446534356),(228,136905506881719),(232,12483518599),(238,8929233000670022991904),(241,8301904116418469838986),(244,12483674158),(248,126456051982451),(249,292187399250492547794767044630),(250,69520023853914696008032282),(251,9187518986886458048695),(252,8486186877131357364311),(254,824242854582894622),(258,14564352151),(266,63778184503325),(267,8966176092742692946054),(268,8929061863882639147040),(271,30224953478474727703199760),(278,85767678861345),(280,9003105611335123452051),(281,1378164161762451474),(282,282280554242609088729612304402),(284,101167351931027),(289,105565464821823),(292,4021867631413578498082),(300,133605830647955),(305,15571148995),(306,1094428039791992863),(311,105565531930687),(319,8634098644228005576842),(322,1121523863584702640),(323,116562259886225),(326,136349911801884),(328,133048558272574),(340,8523269561548874842287),(341,828762948562706567),(342,102265118662742),(343,66498483964537087903039633),(344,32438948806682),(345,58639839069355527435075730),(347,136904701313141),(355,455617248347785962607578832910),(359,136905506881689),(360,833201668412932127),(362,8264983604474263158880),(367,129206375022737),(368,8671010112684039831582),(369,544971292731113504),(370,4464404830053214715921),(371,517972786858811454),(372,96768768655499),(373,1053944577855447070),(374,106115422945455),(383,100611824025647),(387,927845439637143580),(392,1094503917571121322),(396,6752197464743073595478),(402,14794739153262386675778),(403,136904298799280),(404,1058473470882119885),(413,12027736546106405347334),(415,7674777890850203615367),(416,134705208213600),(418,113263121064070),(419,9150639005139001606187),(420,9187451429043555246234),(422,292764765259030545),(423,8966171568251136860337),(425,1117015865373171770),(427,8929151938077498261551),(429,8744815164959368052930),(430,16711819465),(435,106115154313262),(437,4464643543925894201366),(439,932341341542989959),(441,299611715309180812180947460125),(442,1121529913650503863),(443,12175328513094859710474),(447,113263389532298),(448,128656552321162),(454,9187582053775929049240),(455,9150404801458388541468),(456,9187527993535688491185),(460,129207784546474),(461,1121524411997741135),(462,121510599205058),(466,75264303281176134442041497),(470,4095614084110212136986),(472,481941790816600143),(474,70730646445169657892134926),(477,127557241987248),(484,128658364301513),(485,8929043853335708835897),(486,68010194857576208979402897),(487,7919747119),(488,8965959893569615552647),(489,1062963874155053200),(491,9150512902143969075257),(493,954878033860771985),(498,1013426478418247825),(499,133606435250365),(501,96768768532615),(502,127007083323537),(504,133603280773290),(507,927806400196231215),(510,9002970478057333604509),(512,14228807826),(513,16242073746),(516,15436529783),(518,522480784532529207),(519,614085964939802234425335799833),(526,62868607263499693699891225),(527,1094496219781619895),(532,8670924591577570017474),(539,532543),(544,136355684073591),(547,1121523315305357495),(548,12953477295),(549,477901681429682434706994675726),(550,869298093920854161),(552,9187537022178238865602),(558,1116992773347090489),(561,136354476007576),(562,262473514573395310948597170186),(563,1099011912359174291),(576,133054799429728),(577,133051376918556),(578,9150449851754151936057),(579,73449401725068867697614982),(583,1116994972639232050),(584,8560226034662014124064),(585,133605831188693),(590,8744693553474032943246),(605,4353949574183386800178),(606,194620672491619),(607,15705358563),(609,8670987641422597144714),(610,16242229475),(611,16242262243),(613,136354877857822),(614,282282671486233001853951795231),(619,35667554929724702841167922),(620,119310837670039),(621,1053945679448522926),(622,1035931830493569198),(623,12685074598),(625,128106460790951),(626,517967839056322615),(632,1675405039932162132),(633,1639370194860736556),(640,534850550051387489403224064134),(644,8597223194669492920498),(645,130298302390301),(648,1121524965579661520),(658,35738087784496),(667,14352066847185631297582),(678,535991583146205213),(680,545000433816191026),(681,73145620441883905851064344),(683,136905574121665),(685,16376553667),(691,34458075451054093767082002),(698,7986896926),(700,136355683680375),(708,4464404833902378016800),(709,1094428040127537183),(719,8375353297447923703863),(720,136355146293354),(729,8707921672962383143112),(730,465521978325794411181817249814),(731,14315123807345938333762),(732,126454307151900),(733,1842027226129039394),(734,3350797),(736,8928737577771098046496),(738,1805998429110075426),(739,14499591248083033849922),(740,8523413689380864647334),(741,16309305533),(742,6936818042713524265127),(743,3350827),(744,842259452384034902),(745,3186995),(746,136351925067834),(747,36272091640008663909163026),(748,62569069289981063516536975),(749,124804368777350),(750,517962341498150943),(751,3187015),(752,1094498966882967730),(753,842273746169413718),(754,10470252679),(755,15052993570294320398402),(756,837753100084912186),(757,14462706763836066160646),(758,806209212203679826),(760,702645111263797276),(761,9187451438390075392153),(762,80273610948638),(764,1035908187906162790),(768,127008760193063),(769,1089999766509469807),(770,3959832605),(771,67706930290402990635401249),(773,1089951383434608754),(774,702641815480746012),(775,1116972981198831736),(777,36272091640008665385730114),(779,1053922586415644778),(780,64876488024095),(781,436897547668414481),(785,136904768413846),(786,391843957598109727),(790,8634112134683976319087),(794,67705158993093764248363040),(801,1044962121035997319),(815,136903694680181),(828,544999332425170969),(838,1053965470992777249),(841,1053968764561244207),(842,12953264273),(843,136904701575321),(846,292766964819157017),(853,1094477526137757862),(856,292764765259038737),(857,32947139672586426409041964),(859,463901001410535438),(860,8670811988390866698375),(861,7718002717),(862,63227824889878),(864,66527836168254),(872,53331682910237),(883,136349106495504),(904,122408203798455938494070850),(909,73147096032773969797177369),(938,1089999768120082543),(941,16711876809),(943,1035941169831927838),(944,297140974715023048830106271778),(945,1094503917638443206),(946,616565172516351441787011211447),(947,1116994972370542650),(948,15839617219),(949,544999333566021687),(950,66528171483165),(951,1058448728514674830),(952,33249260347934903160397866),(953,828762948495417479),(954,1094478076094898346),(955,1058439924568932382),(956,102265051127866),(957,1040428282691068039),(958,517967289300508703),(960,15436030071),(961,16644882551),(962,1099011912292032595),(963,136351656632407),(964,16644489335),(965,136354878374007),(966,1121502422772408497),(967,134705946517679),(968,1044958822836748464),(969,8965991420966902775942),(971,136355079839911),(972,7919394838),(973,292768064599425056),(974,1053925883809448025),(975,136905037242544),(976,75263971064079190686351406),(977,292766964349403167),(978,106115221545120),(979,436884901674221593),(980,80273610948694),(981,292766965087731744),(982,873801142584434822),(983,864771402066083904),(984,1008886590141939808),(985,837749804301860922),(986,106115422937263),(987,58639839069354975732777094),(988,105565331054656),(989,12214788126),(990,819735405792378934),(991,1116998272918667321),(992,1040432131183337622),(993,1117015865104736310),(994,9150593972441799458873),(995,297135834677153674679864803352),(996,136354475204704),(997,16643973150),(998,1013429225385042039),(999,105563317608481),(1001,846779546028261515),(1002,522480786143371314),(1003,136905506881720),(1004,103366643826827),(1005,67706745750898610778406958),(1006,1058448728581857446),(1007,1053968769125048378),(1008,1062978718233223343),(1009,66526963752992),(1010,1117025761380720704),(1011,1117015865104982112),(1012,133053792837696),(1013,106115490054319),(1014,1094504467595583658),(1015,1040432681274704047),(1016,63228093325338),(1017,128658296397910),(1018,136904834859094),(1019,123158188392481),(1020,136355147202736),(1021,1121520015226888345),(1022,126457260597382),(1023,106115154436262),(1024,1035951073422860384),(1025,516126),(1027,1040432130981970062),(1028,126457662529566),(1029,1089997560506671187),(1030,128656685785118),(1031,842269348726947979),(1032,9150233644879191466009),(1033,1053928081825734717),(1034,927847088032440384),(1036,15503745190),(1037,292764765326147615),(1038,1121524414145224734),(1039,783706608773414958),(1040,7084081197443707306006),(1041,126457662529622),(1042,927821796849270862),(1043,1094472572160409626),(1044,106115154313373),(1045,842269899086766219),(1046,932347939015483531),(1048,136355281420464),(1049,16241320039),(1050,103366643867818),(1052,6530899563708252807182),(1053,8670987644721400709314),(1054,1053965469784858720),(1055,15033663581),(1056,869295345208918169),(1057,292768064397901853),(1058,833263242205184032),(1059,4353823459647710224415),(1060,7084252339178557669407),(1061,1094498966815826066),(1062,517946946456313882),(1063,15100133406),(1064,544999333096251417),(1065,8670811988390866796691),(1066,12550873242),(1067,59379802398749),(1068,1008919579114192929),(1069,1121502422705299632),(1070,1035933474257379361),(1071,35738087669786),(1072,136347294523422),(1073,7084207325725359611937),(1074,35665599327128518891135001),(1075,8634004073577928196122),(1076,7785111581),(1077,12684460124),(1078,1013430876397371481),(1079,846779546028187787),(1080,4543804502870635766708869174296720),(1081,6494042121949904592922),(1082,797172872333721632),(1083,1035941176476033082),(1084,1035941176878358592),(1085,932341891634348167),(1086,571996609764109536384279568406),(1087,797172872333688864),(1088,128658296397854),(1089,105559626530849),(1090,1121529913382019285),(1091,123709084262415),(1092,136905506881729),(1093,116562259992770),(1094,1053955568676618266),(1095,129207784136843),(1096,15905751100),(1097,1040455772629557383),(1098,70729798237272470224715911),(1099,526974488622374944),(1100,864757652734271518),(1101,1116999922856960055),(1102,63229301284926),(1103,4353683833214512390169),(1104,129757875929289),(1105,851216067862069280),(1106,7600743148397011410975),(1107,1049405241550372920),(1108,4464643547774184783897),(1109,1103448437078949944),(1110,1053945129558458506),(1111,127008761307337),(1112,864776894657568827),(1113,995414828352340162),(1114,1117022465396703432),(1115,1121520016837673154),(1116,545000433816191058),(1117,15905751132),(1118,16712007896),(1119,545000433816240184),(1120,1053955570421710878),(1122,4353954082181329248338),(1123,684627416971264024),(1124,12953452704),(1125,102265050898493),(1126,123709286916290),(1127,1094477526070509718),(1128,1094477526070542490),(1129,16442425404),(1130,114912791191690),(1131,74960116115532720757932064),(1133,1099011915513651410),(1134,1094498968359362743),(1135,9187519004480657539266),(1136,292766414727798810),(1137,66528171900990),(1138,69520134529876093897367686),(1139,15906717917),(1140,136904701509808),(1141,702640711069343775),(1142,50582501416991),(1143,396364600662482975),(1144,1013429226861772953),(1145,13959503921),(1146,515019630702589490791522238489),(1147,70729244411554711910735901),(1148,134702725046426),(1149,58830449401898),(1150,16443203754),(1151,102815746990234),(1152,941366132379713688),(1153,4353868498392762802201),(1154,481938491744444433),(1155,62871522110311706454532236),(1156,6510166042),(1157,4464643543925894299718),(1158,64876488146991),(1159,1099011914909311159),(1160,16309305554),(1161,136902150979741),(1162,113260167315534),(1163,6510231626),(1164,106115221422225),(1165,4353827965996116664345),(1166,8634116681719883514013),(1167,878307482668359705),(1168,8633940968207362293786),(1169,1121530463943147736),(1170,1053955575388168256),(1171,6510280736),(1172,7158183480145401471146),(1173,8634116660276856479889),(1174,53332219789341),(1175,1035941176878686272),(1176,8966176093294126809288),(1177,544988887400054809),(1178,1121530463540412625),(1179,1022419930287661190),(1180,10402627666),(1181,64878098899006),(1182,517962341497954329),(1183,96218677125262),(1184,8375353294700285845574),(1185,106114684551321),(1186,1053955570421686302),(1187,436899747295928345),(1188,8560284662281073656002),(1189,1121530462130856089),(1190,833232459436818536),(1191,544999332425162777),(1192,123708011675801),(1193,1044962122311057582),(1194,109413756493959),(1195,12953321617),(1196,1035929081647349934),(1197,4353827965996116467737),(1198,927847086018904097),(1199,1053965471932342368),(1200,50583038287903),(1201,517970587902730319),(1202,571983612963129057768875982880),(1203,869297544366366874),(1204,1035951071812313184),(1205,85765933981746),(1206,129207784259659),(1207,8523413676186859257991),(1208,8670987639222433071242),(1209,8560329705973794537666),(1210,133603280773274),(1211,73449401725068868234485894),(1212,32989308600351),(1213,136905574113496),(1214,6510215200),(1215,8523413684433464967302),(1216,1008911882129981473),(1217,136905506832567),(1218,9150449805020545679392),(1219,1053968770467283006),(1220,8523413688831578595462),(1221,133605831114931),(1222,12282282134),(1223,1013429226123526328),(1225,1116946039740563486),(1226,4966539293),(1227,7158178969948368552070),(1228,53332219781137),(1229,100617260572822),(1230,480377258981920604048062873632),(1231,133606435250386),(1232,136905037242576),(1233,50583038058525),(1234,53332220059677),(1235,292764215570333721),(1236,101167352135815),(1237,1121530462130938039),(1238,60478978506807),(1239,134156727894228),(1240,64878367531070),(1241,1040432681274515591),(1242,63227757322269),(1243,35738087718944),(1244,123157047550095),(1245,9187573049873195786414),(1246,133605830836370),(1247,545000433816100914),(1248,133605831123122),(1249,1008906376451637281),(1250,106115422945440),(1251,64878367334462),(1252,129207784562893),(1253,4464548950739855573017),(1254,66497229585940075653529739),(1256,106115489980569),(1257,1121529913381945557),(1258,58829173940253),(1259,1022381994384711762),(1260,136905507012792),(1261,1094504467595583690),(1262,927827290380312637),(1263,12953297049),(1264,544971292999606304),(1265,1094478076094898315),(1266,544998784011722814),(1267,1117025762320228430),(1268,53331817357341),(1269,1121524412534538294),(1270,544983389170819097),(1271,544998782669152281),(1272,66528171884636),(1273,63777848959005),(1274,1117021364273741935),(1275,102816619511958),(1276,833201669352587296),(1277,7158129430352400441490),(1278,544998782669357081),(1279,106115422748825),(1280,10402545738),(1281,5503180829),(1282,127008761258150),(1283,106114750857262),(1284,124809670983889),(1285,950324398467506198),(1286,136905506963668),(1287,1035930179346415677),(1288,106115489857681),(1289,69520835506151446830776454),(1290,136902151200943),(1291,833201669352685600),(1292,8671019177616581730510),(1293,12550750362),(1294,1121530462734844065),(1295,1058449279075721355),(1296,517949695235383327),(1297,136903694753952),(1298,75264635340592107268620472),(1299,1121515617918664857),(1300,16711999704),(1301,1121520014958461089),(1302,1035927981665935530),(1303,9187568549575324868784),(1304,129207783759947),(1305,1040445325188653191),(1306,102816686727318),(1307,119303521828896),(1308,136903694917815),(1309,113260167585870),(1310,102816619405466),(1311,1094478076094898330),(1312,136905506832571),(1313,136905507004632),(1314,1121520017106206913),(1315,8966153550553824026798),(1316,123616354697178089196371985),(1317,16443203738),(1318,66528171753532),(1319,531487983787360278),(1320,1121502422705299616),(1321,136904903024816),(1322,2434171435411844410366175868420162),(1323,136904768463032),(1324,8670987631525918793884),(1325,1058470171071824010),(1326,109962371137673),(1327,66496823744058005491163275),(1328,16443252896),(1329,1094477525197996179),(1330,85222352937094),(1331,1099011915513651378),(1332,8375353294700285845542),(1333,1121515066819838012),(1334,116009685147786),(1335,102816619372694),(1336,1053955574717079606),(1337,1062978718233125003),(1339,272376128488502072054252830751),(1340,1058448728716075162),(1341,123616354697175889837572121),(1342,66526963302425),(1343,1094503917571096746),(1344,436896997979717657),(1345,52896777140671973016698912),(1346,136903694672038),(1347,1013431425616593053),(1348,33249039099599858358812703),(1349,297140974714964501485865820178),(1350,133605831155925),(1351,14563418144),(1352,1058449279075868826),(1353,8670911078028834889870),(1355,8597223194671170576526),(1356,14564352146),(1357,133048893849664),(1359,8633913992245169733770),(1360,96218408689806),(1361,64878568546335),(1362,1053969321632858279),(1363,136905506963643),(1364,103366643761299),(1365,544755278406032920444406988938),(1366,136904701427878),(1367,58827831894045),(1368,58830046748698),(1369,101717107851414),(1370,873796744135131270),(1371,102816082509963),(1372,1040432681274695830),(1373,127005875363990),(1374,1040450824827379878),(1375,614076294639892306686871207968),(1376,1040432681274720431),(1377,977397681063739568),(1378,8486511180284925698087),(1379,9003020029747459407968),(1381,10201784459),(1382,2398355985747641892881),(1384,123155503849561),(1385,136905574211810),(1387,8929021365024385925136),(1388,106115154436246),(1392,824256600088977543),(1393,133604488110110),(1395,15705374896),(1396,531488535422451799),(1397,62871780364736984255660168),(1398,10402668618),(1399,1040455772562309254),(1400,1094503917571063974),(1402,1094503917638443174),(1403,12550873258),(1405,14832787602),(1406,1099011914573693074),(1408,16241319991),(1410,1089950282781990928),(1411,100067235774527),(1412,133051376877661),(1414,8670987641421523443850),(1415,1058470170803527855),(1417,14832705692),(1418,123157516910655),(1419,102816552321087),(1420,1116992770998689846),(1421,95664961577022),(1422,1040455770549117063),(1425,824250550090326046),(1426,16443203723),(1428,1053944579198673062),(1429,65289410570967669760229521),(1430,128658364440777),(1431,8597223194668955984042),(1433,9003105586046356045980),(1435,100617059221639),(1436,126457662529583),(1438,1116992773347287094),(1439,1040432130981437511),(1440,954879133305340103),(1441,927853687049093319),(1444,136354475475033),(1446,927825092632322126),(1447,134702523932838),(1448,8634085116382599127127),(1449,8929233021562488823895),(1450,1116955935680987166),(1451,129205167055002),(1452,106115490046128),(1453,103366643630227),(1454,58639839069350577686372486),(1455,105565330784319),(1456,53332219781149),(1457,129758144315435),(1459,136351656558654),(1460,109961297395849),(1461,9187523495984113320089),(1462,7969822190145430036616),(1464,64878367195183),(1466,74961998034774437586477204),(1467,123159866613912),(1468,130305752514731),(1469,134156727894237),(1470,8670811983992216232071),(1471,1062978719843827886),(1472,106115490046112),(1473,8670843516337842946223),(1475,1491007),(1477,1089999768255258822),(1478,136905574113464),(1479,63227757674522),(1480,101167351849095),(1482,133603012305062),(1483,1089994261569142806),(1484,133049028091990),(1486,544988887064510493),(1487,96218677125259),(1488,102816619511962),(1490,544988887400505376),(1491,1013430876934242449),(1492,64878098759727),(1493,1094477526137757831),(1494,842274297670328455),(1495,9150593950445862617120),(1496,133606165790750),(1497,136901480038566),(1498,136901748514982),(1499,85222285762590),(1500,6494042126903478927390),(1501,74957865459660830397628446),(1502,544998782669103126),(1504,136904701575352),(1506,127001244287006),(1507,9187491977930661314694),(1508,102816686727334),(1510,1121523863114940586),(1511,842274297670353043),(1512,102816686727303),(1515,1121523315976356014),(1516,103911969939548),(1517,544998783004975133),(1518,100065758928919),(1519,128650310238287),(1520,66498447197151379519078544),(1521,8633913992795529732231),(1524,127557241798801),(1527,4058639521273291857951),(1529,32989308665882),(1532,8486511145100553732143),(1533,134703195054263),(1534,355810761995763743),(1536,262473514905463726972644950026),(1538,128656685785135),(1539,1035911484024561697),(1541,869298093920878737),(1542,1990851),(1543,1099011913835569335),(1545,8928769132108500877368),(1547,828762947891437703),(1548,391843957598208031),(1549,1040455772629491847),(1556,1058470169058599051),(1557,932341891634380939),(1559,70729798237268071574225031),(1560,73144476730238887306903602),(1562,97311141617696),(1563,7919747131),(1564,106115489980576),(1565,1121530462734844057),(1567,35738087784480),(1569,71032989125545888780402864),(1570,12953444512),(1571,129757473013905),(1574,13892321366),(1575,136905507004600),(1576,129206509478058),(1578,32438948716573),(1587,101709188128800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90a138c3f91401 0x11fc413424384de 0x23ea15cc66504df 0x17de0df85c38972) (w 0x1be22fdc5630f09 0x21bc52c42ff85fe 0x1d7624b8b0d0d4b 0x10c23bfc1ad12dd)) (q (w 0x2b1a300c26d0c02 0x27a23c2c3f307f2 0x231437e479587f2 0x20161b887568fa3) (w 0x98a40bc00f1555 0x784047482f89ea 0x117424241e183d6 0x1be03783b283d7))) (q (q (w 0xac222ec8791041 0x98c4b942b1845e 0x151a410c4f5090b 0xec438a483789f6) (w 0x21e608e846e8763 0x1d0221bc4370485 0xe5407448c38a56 0x56c4d343958a36)) (q (w 0x236657b8598918b 0x139a47dc1cd1339 0x1bd21aac97306aa 0x172c3ae43d787ae) (w 0x263c2cd475d8982 0x25ce0aa866a92df 0xeca4c8c4370b61 0x2ef437743b3876a)))) (q (q (q (w 0x96c126855e876b 0x273e0c18828934f 0x260c500c0b901c9 0x8ec13b89a90ff6) (w 0x209c161844a94b3 0x1e0456080d700ea 0x9d40ce81110b62 0x273c336847f0476)) (q (w 0x12641498a590e76 0x2b0406b444b8756 0x112c1d585351046 0x35a225c2930476) (w 0x2d641088bfd0fd6 0x29661498275033a 0x1cec50e878d1191 0x2964161825b149a))) (q (q (w 0x29661d584990526 0xc2c3b68a1d0e75 0x8dc12682510dc6 0x29644e7866d0526) (w 0x19b4225873908fe 0x112e1d58499139e 0x1512226c2d90899 0x14fc59746e387c2)) (q (w 0x1ec01980a294b3 0x1ea42e88b5a94eb 0x8944378a75152b 0x302c37b822d029e) (w 0xb6c3364a9d829e 0x2a7416b86f70386 0x3fc420801c953b 0x2aae16b8a109083))))) (q (q (q (q (w 0x2a741f787311106 0x2106112814f1082 0x1bda441c15b0d0d 0x193c0a788831556) (w 0xd9c00e48419082 0x53c0f7884101fe 0x193c0a886869083 0x89c336830f0532)) (q (w 0x53c07f801d055a 0xab60a789568533 0x220e15688830ded 0xb7c052813b0799) (w 0x92c2e884db0066 0x1c1f7885504a6 0xa64420814f0e16 0x1bdc11688830c9e))) (q (q (w 0x70c37b422d855a 0x12c47f41c3855a 0xf32025c05d0142 0x28c1d38035150e) (w 0x12c04448ff8142 0x1c47f84970ba2 0xe9c478404b8e16 0xcc01180a50212)) (q (w 0xfbc2a288ff0096 0x8b40e1866d000e 0x53c38588830c9e 0x40a025c2991082) (w 0x244011814b094a 0x4ec42a40898066 0x18447883cd16da 0xcc044809d0123)))) (q (q (q (w 0x242044c0c705b6 0x2242e88141012a 0x1a1c0ad864f018e 0xab437b814f0e16) (w 0xfbc14c804b05b6 0x12c08d87308097 0x19b2025c2ad0dee 0x23c2025c04b0386)) (q (w 0xaba044c4a5055e 0x8c04e4095891a 0x277c37b409d8206 0x12c319868702be) (w 0x19b40a986868213 0x42602586330212 0x42432781590d0d 0x222025c04b0c66))) (q (q (w 0x2263858179018e 0x844084cabf0ded 0x174401980a513be 0x116c47880610112) (w 0x5e458b804b0956 0x2e9a044c70b003a 0x129c04e411b82f2 0xcc08d813b0272)) (q (w 0x50204ec1790ba2 0x24415e811b849e 0x5e454384a7006a 0xf9209cc2db0e16) (w 0x4e40a284b70192 0x5e4044809d05b6 0xfaa044c70b003a 0x17445ae409d844a)))))) (q (q (q (q (q (w 0x7416d870b013a 0x157c5cc8590813b 0xa8c39d87891532 0x10cc13e82570496) (w 0x2c01981030202 0x21bc063809d152a 0x1c00e82db02f2 0x161436a40338112)) (q (w 0x94c52b40898e6e 0x290405b8014813b 0x4ee019864e8273 0x290a0e1c04b1145) (w 0x1024025849f0866 0x1cc43668b010f12 0x1fd2116c73108ee 0x119c54c42998b06))) (q (q (w 0x166c22d864e855b 0xa6417e827d0502 0x1e242d6804b045a 0xa844ec422d8d9a) (w 0x2c0411686f70533 0x1e243fa87890d9a 0x2b0a116c6cd0b06 0xe7c5208a430826)) (q (w 0x1024385879f11d2 0x743668b010f12 0x1a1a116c22d0422 0x1a157c6cd05e2) (w 0x172c2f043e58312 0x12c55f45d1847e 0x16c22f0c6f716be 0xa0409d4841845a)))) (q (q (q (w 0x2c1c420413b8cda 0x23fe172873a9107 0xb8a4ecc1ab06dd 0x1e5c1dd4a578096) (w 0x84446286868777 0x193c1508ae70dee 0x1cec27a85970546 0x9442e682848f2f)) (q (w 0x743cb825704b6 0x13d427486cd0e16 0x23f45c644e98e76 0x1cec27481cd15ee) (w 0x2d7c08444e9803a 0x12c2a382110446 0x1e5e3df858e8b9b 0x13bc29d892905ae))) (q (q (w 0x161c116870b003a 0x17341df8354918b 0x734290870b09ce 0x73428e88c5003a) (w 0x1bda1dfc587003a 0x12c108822305c6 0x8b43cb44e78d9a 0x25343f545cd8b0e)) (q (w 0x1efc421479785ae 0x23162c3804b0dee 0x2b9c27787970b99 0x13a45cc83bf09ce) (w 0x28b21dfc01d045a 0x7343fc44e98446 0x161c00e822309d2 0x1e5e27785cc89d3))))) (q (q (q (q (w 0x28b400e81cd15ce 0x25341088a56929b 0xefc36684e90dee 0x289c3d3864e89d3) (w 0x14ec512859d0e62 0xe6428e8af711fa 0x16c22cec2110e16 0x7342ce47a78fe6)) (q (w 0x253639d859d8f4e 0x1e9e51681cd0f4d 0x1b345af86f7129a 0x13a41df801d045a) (w 0x74274873b142a 0x253650a801c89d3 0x2d7c11687a70039 0x16742b2873b129a))) (q (q (w 0x1cec4a68b5f0dee 0x1b341df84e90aca 0xefe39c822d003a 0x169a273c4e70e75) (w 0xb0c16d866d08fe 0x1c2c5cc84e71252 0x2bdc47e8b8d0e76 0xefc26381cd098a)) (q (w 0x103c32743bf803a 0x139e39d8007081f 0x13a634386190e45 0x2e64273822d092e) (w 0x8b436689a10e76 0x139e26283bf0d6a 0x2e341158c310e75 0x145457b82bb11fa)))) (q (q (q (w 0x131425c8739045a 0x103a2cec01d098e 0x1cc4244866d13be 0xf741fb440f8b0e) (w 0x1cc420784a087ef 0xf1c0258b9907ee 0x15bc1f2846087ef 0x155c185896f1782)) (q (w 0x1cec27a835d0542 0x1b342ce84e707ee 0xefc35a8b07045a 0xfde00e82d7098a) (w 0xce01982e50c65 0x8b4025859115a2 0x1b3414183bf0d6a 0x19b45cc83f70dee))) (q (q (w 0xfbc3588632881f 0x85420744898096 0xefc35a84890e62 0xfdc37b86cd0506) (w 0x145457b42159732 0x1c2c27a879f050a 0x8a400e84c7098a 0x18cc47f83f7077e)) (q (w 0xefc35a86cd0096 0x1242207c3f70dee 0x1efc5cc82150f2e 0xefc583804b0e76) (w 0x4ea10ac3f70dee 0x12c17d82fd05a6 0x1bdc1df8b070d9a 0x25ea09dc40f07ee))))))) (q (q (q (q (q (q (w 0xfbc12b8731146e 0x8442a38285078e 0x103c10a84f50276 0x4ee025870b098a) (w 0x220a10acb990b99 0xefc35a87230a6a 0x103e1df888287ef 0x1cd409d83bf12a5)) (q (w 0xefc35a840f0a66 0x1cec2778214881f 0x304a244c40f09ea 0x13d439d84ef045a) (w 0x103c16b830904fa 0xda45764491803a 0x14bc39b851b057a 0x94424b87310b62))) (q (q (w 0x462273c2d70d6a 0x10cc327842312a2 0x100c2c7858d0512 0xaf4185823d049e) (w 0x7411686cd10aa 0x242462641199732 0x146c1b48119021a 0x1cec27382d709de)) (q (w 0x1224248853b09ea 0x2c1c09d83f7081e 0x46600e822d077e 0x464244cb710e6d) (w 0xefc35a8b07045a 0x14ec2d984888233 0x1ad4583822d0922 0x13dc1fb813b077e)))) (q (q (q (w 0x1cec10a8119081e 0x46620784ef09ea 0x8b408c8ba90e69 0x4661df86b5160e) (w 0x2bf208bc2d7022d 0x210a09dc467047e 0xb6c33686f70096 0x116c4968730842b)) (q (w 0xa042cc864f0866 0x19b410a827d0f7e 0x1b3402586f705b6 0x85600e82d7003a) (w 0xefe2d4850308d9 0x85612d8b870429 0x164c5a4846703c5 0x2bdc42a8257009e))) (q (q (w 0xc34184827d053e 0x13bc00e8119045a 0x23120f1c73b042a 0xcc33643f7855e) (w 0x1bdc366804b07ee 0x235c0f985b08067 0x8b4366804b17ba 0x1a1c3df86f7055e)) (q (w 0x121a019c73b0066 0x14b433687231466 0x1cdc3fc85b11086 0xcc06b8929039a) (w 0x1c2c0f186f70f7e 0x7408c822d0096 0x2b4a019c2af042a 0x464116856b14d2))))) (q (q (q (q (w 0x1b340d1853309de 0x2a9a0f1c0330fea 0x78c06b8b83097e 0x464385803309ea) (w 0xce1578215003a 0x78e15d81cd097d 0x2a9a0f9c23f154e 0x1ad40d1853314d2)) (q (w 0x1b3427a87f503e6 0x13bc00e8119045a 0x14cc3b843f7842a 0x122626085d0881f) (w 0x136c0df840f0e6a 0x1b340f7823f0576 0xabc10a801d0232 0x42210ac0330422))) (q (q (w 0xfdc10a80d70446 0x12c15780330422 0x426171873a8067 0x290c2b582ad1481) (w 0x46411182110bc2 0x84402588a3003a 0x85611186f716be 0x1bdc5af82110385)) (q (w 0x7cc08441c38446 0x88c37b82150386 0x7408c86cd0096 0x2dc435a41098422) (w 0x1cdc1168109160e 0x1cd426089528387 0xaec0df840f03e7 0x46436682d7047e)))) (q (q (q (w 0x2c1c1088033003a 0x8560e181090d6a 0x42401981f30231 0x6fc20741c38386) (w 0x12c45182110576 0x2c1c00e86f70422 0x1ad436681c3042a 0x7408c823f0212)) (q (w 0x14cc17788408213 0x130457341c38d9a 0x7bc0e1873512a6 0x70e08c80330212) (w 0x7ce4118b871081 0xb0408f86d10cd9 0x1e4c3d486870e62 0x151c1e3882d0342))) (q (q (w 0x734104820b004a 0x1c2c08c803315ce 0x740e186b50212 0x7cc2608354803b) (w 0x4242a38ae7003a 0x7638581190066 0xce0498b170d85 0x215c047852316c5)) (q (w 0x130452d4109859a 0x1be1b8806e8233 0x23720e1c15f05f5 0x1aac0d48a6d097e) (w 0x19ca0f9c1cb039a 0xa0c36d421588fe 0x1f2c2d8422d8dde 0x55433b42ad886e)))))) (q (q (q (q (q (w 0x12c36082af8e06 0xb5c4a842c1886e 0x6600c86f885c7 0x1a22177c7e70b61) (w 0x111448d43f79832 0x124648680d6881f 0x19643ac8a271781 0x1c7413e82810506)) (q (w 0xdf40e7852089cf 0x155e17888028a5f 0xc622cec1791655 0xa04133431981c2) (w 0x16ce140889e84cf 0x40408283651165 0x1086210810286cb 0xf122e6c497000d))) (q (q (w 0x56c00c45e18a2e 0x663e786510d12 0x1bda35ac57d01a9 0x1b4638086cd8d7a) (w 0x1a223b8c93b0c6d 0x73428e479388ee 0x1ec40a4881e8f2f 0x26a413b87d90162)) (q (w 0xa4c3da82d7046e 0x53c0bd8bae8f4f 0x175a0bdc4771052 0x169c054840b0a96) (w 0x123c166847713d2 0x1bbc0bd867704c2 0x53c1b340a98f4e 0x8ec560878282f7)))) (q (q (q (w 0x1192205c5731536 0x14ac1a88385080e 0x1284476896116c2 0x31541158ac10e6a) (w 0x19b401d844b186e 0xa4c3d486870e66 0x181433a43518126 0xd42203c22b0476)) (q (w 0x8ec4cd4351974a 0x8e420583508897 0x2a417a89df0ee6 0x2b4424f43518526) (w 0x7a40bd83510152 0x127a054c4770f4e 0x2a41a9847702f6 0xda44ca40a98f4e))) (q (q (w 0x240424c417b8a36 0xd9c111854501f2 0x280a1a8c1ef1356 0xb7412d866f0f0a) (w 0xa4c39884490fd6 0x7bc1b3440b8d12 0x102c0f780a8891f 0x126429c8aea8153)) (q (w 0x2b2c198806506a2 0x3e401c8461031a 0x2a404e89ab09f6 0x96c16e82ab15b2) (w 0xd9c14982230612 0x25ac372403983de 0x2a63e48c3680cb 0x2564219823b172d))))) (q (q (q (q (w 0x3440548b8d1356 0x1a241a0883d0e62 0xa4c00386e50ca2 0x7a40a487a70072) (w 0x7a2054c7a70072 0x3e601c87a70292 0x2d620a4c3f90375 0x131426e8b7f0a76)) (q (w 0xa4c0cd8b8d0b2e 0x2d2449e87308337 0x1d0c01c80070ca2 0x3e41a0819b0d12) (w 0x66e05487a70072 0x66c11d8a6712b1 0xa4c01c80f90682 0x255c0b440398152))) (q (q (w 0x4e207cc14f0153 0x4e651f89e30bca 0x20bc16182c90cc6 0x9f410882848337) (w 0x20bc0cd82f905f6 0xadc4f9419b89ea 0x6ee421827d08fe 0x84c0f4c4110ec1)) (q (w 0xaa406b812d13e6 0x1d3435387210222 0x16140dd86910db2 0x9f423f85770afa) (w 0xb4c17d81b90422 0x7b40f441bb9086 0x4bc09689f30b52 0x1a8434587470222)))) (q (q (q (w 0x210c17d81b90376 0x15dc2c0857d05a6 0xc407941bb88fe 0xa74219864901a2) (w 0x17145c6897b04fa 0x158c27886130c22 0x169c0f683930822 0x11fc097812d0b52)) (q (w 0x1bec37886990e06 0x4e436d40318222 0x1bf401882c3059a 0x1c0c36286f30cfe) (w 0x161421b812b0376 0x15dc2c0857d0d6a 0x1bd448286f88063 0xa1c44588cd0c56))) (q (q (w 0x29dc36d40f38de6 0x1be42098477181e 0x3cc442856913a6 0x1bfa079c5231342) (w 0x16ac21b80f306ea 0x1b142bb87030d6a 0x160437e867f0b0a 0x1c0c1ba86b481e7)) (q (w 0x1bf42c286c50aee 0x16ac286412d8b02 0x6ee24b86f48273 0x16142be8581099a) (w 0x4e41b881ba83d3 0x1b1437f8807037e 0x4e62c086fd0b0a 0x2043d782471765)))))))) (q (q (q (q (q (q (q (w 0x15dc38186b50106 0x1bf42c286c50352 0x109c1db41bb8b02 0x1bd4433837103db) (w 0x1ab409c80670376 0x47454486f903d2 0x1aaa09cc6ff0b56 0x136a0ddc1a9052e)) (q (w 0x1b6c12281bb05b6 0x1bf4079812d0272 0x1c0c33286c50cfe 0x160435a8585086e) (w 0x2e32079c0310aee 0x2b9c108856b05a2 0x15dc36c867b09ea 0x161420486b50982))) (q (q (w 0x15dc36c86b5154e 0x2114106412d8b0a 0x4e625f81a90d56 0x23744de82570171) (w 0x24da0ddc245121e 0x1dbc53c85b9034e 0x1ad412281390982 0x13044dd87828273)) (q (w 0x2e3433b41e98d6a 0x15dc12982db04b6 0x84e35a824509b6 0x12fa143ca170d55) (w 0x19c09c81e90426 0x16e40cd867680cf 0x1ad42bb8bab126e 0x19dc0d689368273)))) (q (q (q (w 0x160409c82970ea6 0x4e635a81bb0aee 0x24dc10883eb03a9 0x206c4f187750982) (w 0xb0c34887530cee 0x233c143827d052e 0x15dc2c081390d56 0x35a09cc6b50376)) (q (w 0x215413b81f303fe 0xb0c0df8287033a 0x19c09c8a3f11a2 0x10dc09682450376) (w 0x3cc01886b50b56 0x4b614b8b9480cf 0x166a09cc297189d 0x1bba0cdc29d08b6))) (q (q (w 0x19c36186e90272 0x15dc2c086b50b0a 0x1fb43cf875680cf 0x7ce14d87a483d3) (w 0x16e450784b500ad 0x22dc0f984b10306 0x1e0c2c087150812 0x10243c186b50392)) (q (w 0x280c54585a680af 0x283c23f80bd18aa 0x15f42c282a70b72 0x7d205ec5770b02) (w 0x2f40c1830b0586 0xa6c3fd865500ae 0x1cfc08e8409054e 0x16042d685ab1512))))) (q (q (q (q (w 0xcdc1bb40578f06 0x169422185070856 0x11ec23e84f10bce 0x141fd896108de) (w 0x16ec2b385ef0c2a 0x30fc4db81b903b6 0x15dc2be858501a2 0x1f1a002c2c9023a)) (q (w 0x30fc4db81e10372 0x1a842bb85850b4a 0x158c16485810e8e 0x1432a829d1876) (w 0x1a842048783011e 0x1cfc08e87470e26 0xb242d685ab1512 0x2fcc2c080570dfa))) (q (q (w 0x15c37e82c9023a 0x162c0868b0b02 0x166a02bc5570b61 0x2c415940bd916e) (w 0x7d6071843683e7 0x137c18541ff8b62 0x101c41342138526 0x28ec166847f0e5a)) (q (w 0x1b8408e89cf0cd6 0xa1e01c84970d0a 0xa4c16b81f304ed 0x1e9c24b8707046e) (w 0x941e841f3850e 0xaae4528684850f 0x2372159c2f90571 0xade00a85db063e)))) (q (q (q (w 0x91413b8253147d 0x1bdc25d87008573 0xd4607e86ff0dfa 0x18aa01fc03f0eb1) (w 0x5ac332867f02a6 0xca6198832886eb 0x25211cc2950471 0x14d45f740958302)) (q (w 0xede2c2884686ef 0x9aa0fdc2f303f5 0x98c1aa42f385e2 0xf462c0893a86ab) (w 0x3ea203c8031181 0x64c0da40fb82f2 0x24e04989648327 0x82a048c1790121))) (q (q (w 0x20bc46f41b5839a 0xf761ee8a188817 0x19ea142c4f50509 0x67417944119132) (w 0x7cc11184908827 0x21ac5ac44279006 0x109c2a2852308fe 0x1f2c25781830cba)) (q (w 0x200c2d844278072 0x1b9c2d844918f96 0x42446e85d48943 0x168409387830982) (w 0x280c23683f306d2 0xa3423f811113aa 0x109c0c181f30b62 0x1faa084c03901c6)))))) (q (q (q (q (q (w 0x9d45658a6d134e 0x624149823b04ee 0x7cc084853501ae 0x1d42258c03901c6) (w 0x12d64118671136a 0x12c425a81a90ffd 0x14c41d584270306 0x7cc084853501ae)) (q (w 0x123c084c03901c6 0xb0c23f82e0884f 0x271432e82eb09ba 0x42414989cf0616) (w 0x109c06b80750d22 0xa4e01c81f301c6 0x94c18788390425 0x4241b385350526))) (q (q (w 0x4245c080e303e6 0x4260df896c81c7 0x84e3388c550d15 0xf443368c550d0d) (w 0x13645c542138426 0x25641c884470272 0xa6c0f983ab04ee 0x62c48c429381c6)) (q (w 0x29443c6830e8317 0x1d92170c0e30536 0x25641c88293105e 0x88c01c80e30536) (w 0x3f430c867c8527 0x8dc13980470426 0x35c0c180e303e6 0xe417081f50446)))) (q (q (q (w 0xb1c149823b0456 0x88c06b853500e2 0x62c0f983ab0422 0xe40fa80e30536) (w 0x1a2c2c0868683e7 0xa1641782848427 0x216c01c8a2b05c1 0xe6071829b03e6)) (q (w 0x35a028c05111a9 0x1437440e383ea 0x29f434840058b02 0xa4e493868883e7) (w 0x215214dc1a909d9 0xba40eb82c79272 0x15741f984e10412 0xb8612b824b0abe))) (q (q (w 0xbae0a7814502cd 0x7ce32081f30d11 0x4a409280430295 0x1a1408e86e08087) (w 0x53c02182ea824b 0x4a6024812886cf 0xe46005800f010d 0x1a42213c7931119)) (q (w 0x8b436144118822 0x111e164869c845b 0x1b2c37086f50c9a 0x151428a8a2c891f) (w 0xbbe58a82ee8963 0x2cca25ac4470df1 0x2cca25dc23f05ae 0x136611f825704a6))))) (q (q (q (q (w 0x1d4a021c0430289 0x83a26dc72f0a62 0x2ad40e784dd8bb2 0x2ae456081a901be) (w 0x171c00085ea89e3 0x1af4218844308ca 0x258423d847d08de 0x1dcc00a4001823a)) (q (w 0x1a2a232c2950472 0x2522237c6d301ba 0x721cec41b073a 0x1a4207fc0ff0072) (w 0x4c220dc641051e 0x16fc2dd80bf03ca 0x16c205fc3250bce 0x125c46041318f76))) (q (q (w 0x3c40187b7005e 0x302c0b38487023e 0x11ee0058683029e 0x59a283c3ef0145) (w 0x141a286c2d705b6 0x83403d814f003e 0x21bc23d85f500f6 0xc3400c447b8a1a)) (q (w 0x894286814f08f6 0xbc0ce826688f7 0x8dc11f8b7d0cf6 0xaec2fa867f0456) (w 0x2a4450f8221023e 0x7bc23d87771706 0x190415386831006 0x302c0b3402f8a1a)))) (q (q (q (w 0xbe0a7850d005e 0x99e11082d70619 0x11ee347847116a9 0x9bc0868a79080d) (w 0x1f2c3488a4d0d1e 0x125c161847f1876 0x1974126825b04a6 0x53c017826702de)) (q (w 0x20ac232813084df 0x1a0c5c1880d1006 0x99c0b7849704de 0x4c6112814f005e) (w 0x99e34182251705 0x29d41f783e1084d 0x894341810d0f5a 0x8f45dc836484df))) (q (q (w 0xaf442a814500c2 0x31c112826f0282 0x99c0178683029e 0xbe09882db10de) (w 0x28a2098c9f30cfd 0x1a0c133c4f5073a 0xe45ed867e84df 0xe76348865d06cb)) (q (w 0x1002213c23b1581 0x19f41188c0f083e 0x35c2d38aaf0ac6 0xb4c401827d084e) (w 0x2ec4056865d0cfe 0x2a1c137839d0d1e 0x8c601c84710d06 0x148c1088c4702d5))))))) (q (q (q (q (q (q (w 0x9be2d482f705f2 0x197433f82d31006 0xe42388683150e 0x30c20842318462) (w 0xbd4169826f04fa 0x2a1c32e84711006 0xd3a061c2310d06 0x129c473854505ae)) (q (w 0x19f424b894485eb 0x2b411887bb05ea 0x11ea056c0c30cfe 0x30e34180ad04ce) (w 0x35c4718535109d 0x1a44401830d0446 0x19044a7801c85eb 0xb4c33f82f50312))) (q (q (w 0x1a4443080c30586 0x19ec056868f04ce 0x1a0c543865d0462 0x27c429188b4815b) (w 0x2b423884b30187 0xc32118c68f0d22 0x1ada133c69117b2 0x88c06180d7110e)) (q (w 0x200c11882670422 0x1a44056868b08e2 0x1972061c67b0d1e 0x2a1c23880c30262) (w 0xd94347868310c2 0x2a1c32e84710d22 0x30ea061c68f0d06 0x29140614131853a)))) (q (q (q (w 0x28c423440c3894a 0x1a1c1fc84070b52 0x13143478471092e 0xb4c056868b1066) (w 0x2a1c32e80c30cfe 0x1d7c4a040c38d06 0x125c28d84ef1012 0xe8c1cb81c50652)) (q (w 0x1a1c061868b0662 0x25020e2c0ad0426 0x20243af8b7b09de 0x71445b84970b2a) (w 0x1a1c06186830d16 0x30c2b580ad0426 0x200c40485b08187 0x125c05680c30996))) (q (q (w 0x30e5588736815b 0x198a058c0b10109 0x1bb208ac111022a 0xfcc4f641c58fe2) (w 0x8c622d8bc08427 0x99e33481550de5 0x23d217ac3ef0799 0xebc21842f7888a)) (q (w 0xd962bb8c36869f 0xe5e362815f0c4d 0xdd21cec5e51435 0x10421d1c16705ea) (w 0x1b621c7c38f02aa 0x111432043cd81ba 0x2f2407f44078d22 0xaac37a441f8d6a))))) (q (q (q (q (w 0x11ee14e89b28557 0x150c2a28a590a39 0xc8418e85208967 0x141e47d84cb839a) (w 0x9aa286ca0711d1 0xe7c47441938326 0x2bc3e0426b8f3e 0x6fc0f4439f848e)) (q (w 0x13042ae85631122 0x2fcc0e383470456 0x43c17d8211011e 0xe438181270f06) (w 0x17542d680d70f12 0xfde1fb86ce83d3 0x16c228dca2d000d 0x10f4216451d924a))) (q (q (w 0xfc616b83f08a87 0x19ea2b3c29d182d 0x8bc3ea4397872e 0x6642d845a18aca) (w 0x171627a86428b5b 0x160437e85770e06 0xe43d786f70072 0x175e0d38aa08b8f)) (q (w 0x7d424b82ff01ae 0xe43d7807d0072 0x17ae01c80188bb3 0x17be01c849705fd) (w 0x1c0c21981c90e01 0x25845d2849f07f2 0x125c37c87f708ee 0x19fc01c86db0072)))) (q (q (q (w 0x17bc06b46058072 0x12e42f645ef83ea 0x184604186b88bdb 0x176430287af0bde) (w 0x16b2309c0390dee 0xe40fa84c71126 0x137c19881908b5b 0x100420a841909b2)) (q (w 0x6466078ae1092e 0xe411585ad1756 0x64220ac563034e 0x69c01c8bab048a) (w 0x131c44983508323 0xe42b184150322 0x131c44987d086a3 0x105601c86ff0e02))) (q (q (w 0x6465d582570321 0x1c041fc83510829 0x17bc01c86f70322 0x171c2ec86050c26) (w 0xd4601c86f70f5e 0x1cca20ac2d30ce1 0x133c264874b15d2 0x1d4c3f1873e899f)) (q (w 0x171e01c87f68b5b 0x52631b81490c71 0x16b629985ad0e69 0x1ac431981490c75) (w 0x224c43f887b01ae 0x233c13e822b098e 0xd440fa827904f6 0x125c2e380090016)))))) (q (q (q (q (q (w 0x176634980d68293 0x9fc2ec884b01f9 0x7d40a481a7035a 0x2ed20a4c0090016) (w 0x2eaa0a4c1490052 0x2444984c7115a 0x9fc3c1869284ff 0x17660a481f501ae)) (q (w 0x16c43aa86bd0fe5 0x3345a487831756 0x8340db821113f2 0x340048465034e) (w 0x224c0c884c68bdf 0x5242ec80830bde 0x24005835103ea 0x1cc20a4c4970b8e))) (q (q (w 0x11c40ee87f1124e 0x954445810d0846 0x171c006885517f6 0x6b41a18af10806) (w 0x1c5a484630016 0xf1c24b81490c22 0x224c28c83c517a2 0x147a0c8c1490686)) (q (w 0xf4a0eec3b90a72 0x7741e285130072 0x18440db80230322 0x5240d683430c86) (w 0x64632184f51126 0x7765da82971759 0x26f411480f515ed 0x184401c8bab048a)))) (q (q (q (w 0x195207ac00b0292 0x1cd43a8868b127a 0xee63c18b491752 0x20c41ec8513067d) (w 0x3d411489bd09fa 0x7741dc8287048a 0x184406b80070322 0xe40fa84970292)) (q (w 0x5261f080f58016 0x1d6432d893d0d21 0x56c34841918e76 0x1e0c1e742298cb6) (w 0x1cfc42e85ac867f 0x35c01c833f0a66 0x9d219fc49703ea 0x9fc28c823715ee))) (q (q (w 0xd0c4498149078a 0x3d403e833f035a 0x77407a807d0bae 0x232c24f806480fb) (w 0x4dc43840f5907e 0x94426f80391542 0x69c0e88275049e 0x4de03e82970106)) (q (w 0x10fc2f48c550c81 0x232c07a80650be2 0x17ac07f8351026e 0xa5c13a822b0016) (w 0x159c00481a700fa 0x26dc3724065834e 0x4de032800681eb 0x52629985c50dd1))))) (q (q (q (q (w 0x2a8a13fc23b1351 0x2c8a0a4c67d0292 0x3f40a481ff0266 0x2c1a885c504fe) (w 0x19406b807d0012 0x125c09b85eb03ea 0x1d44000865484ff 0x1c4c3a3868b1016)) (q (w 0xcc41c084ff1752 0x165c1b184610292 0x171407e82510b32 0x3fc004800b06a2) (w 0x7d403280d700fa 0x26a424b81370756 0x9fc5ca8279019a 0x64aa8b91078a))) (q (q (w 0x2002c00501fd 0x1ac430e4001852e 0xf1c31a84a3087e 0x2c1a8800107c2) (w 0x35c03e80ff0012 0x4dc2f581f500ca 0x2ea432a4149892e 0x3f45fc80ff087e)) (q (w 0x7d421985990ad2 0x1cfc2c08ba884f3 0x9f413c84a303ea 0x35c2f5888b0292) (w 0x1f407f8065026e 0x340fa8001078e 0x2252000c4970b8a 0xdf453940658012)))) (q (q (q (w 0x2404088e4826f 0x1bd435886308293 0x69403883b304f3 0x9fe0708b3680e3) (w 0x1cfa19fc47d0bcd 0x72c40341f983f2 0xece11d89bc86c7 0x191a1dcc2230369)) (q (w 0xb5c4e843b5876a 0x231c43287bc87a7 0x183a1ecc19d0356 0x47c16a88c71266) (w 0x20c04f895e88c3 0x16c41ec820d08c2 0xb842bc409f823e 0x1fe40f9827d013e))) (q (q (w 0x28cc4af85b0813f 0x27c23b87e70fb6 0x259c15d886f023e 0x11243fc81ef03ea) (w 0xb643f5803907a6 0x53c1e9818d15ce 0x22fc3a1409f942a 0x1f9c3a287db08ce)) (q (w 0x29f42a941f383de 0x280c1fc801c85c3 0xb8433b86910eb2 0x33c209820885c3) (w 0x1a24367865103e6 0x1dec25d857905c2 0xe415087f904ae 0x614226814f09de))))))))) (q (q (q (q (q (q (q (q (w 0x2324180827d013e 0x1d4a04fc2ed15ce 0x61629582090352 0x183a0f9c0730ced) (w 0x7d44e342e18102 0xe42ab86d687b3 0xa46148844d886e 0x1ce2230c3430c15)) (q (w 0x125c396446396a6 0x113406a85b10a6a 0x5fc33a44bb8d7e 0x1c39c8b5316c2) (w 0x5fe34784bb0e86 0x1c39c8b531331 0x12ec3a1817f0c76 0x251c380417f8d1e))) (q (q (w 0x68c179417f82fe 0x118c23b817e8347 0xd5c24086590936 0x5fe35f844d01aa) (w 0x5fe0bf84bb000d 0x1dba1abc223013d 0x29e2231c0290046 0x1c743058ab5015e)) (q (w 0x2daa240c17f08c6 0x2bdc5e644bb8546 0x21cc0bf44fd839a 0x19d4347810f059a) (w 0xb342e0451f8dda 0x2c2405d45538422 0x154c38083050606 0x1a3c087814f0a3e)))) (q (q (q (w 0x182205dc6ed0cea 0x14140ca84f30b9e 0x16a40ef803d00b2 0x18ec5848059825e) (w 0x43c04781ef00fe 0x113406a85b1059a 0x6560a7867502fe 0x16c27985bd0c11)) (q (w 0x1640ef803d0726 0x14b4584812f0b52 0x23c0f781950e5a 0x53c2d882cd021e) (w 0x113406a86750d1e 0xf637680bb02fe 0x1d0c428844f112d 0xc343ac86590306))) (q (q (w 0x1fac36b82a1053e 0xb3438086750072 0x5fc04782c30592 0xf60c1803c80b3) (w 0xf404782c31871 0x1c0202dc2a702fe 0x16e02d80bb90be 0x16602c822302fd)) (q (w 0x2ea0cac3cb0eb1 0x2b0436b405980b2 0x2ee13e817f09ce 0x33e06784131651) (w 0x19643808ad71285 0x53c0ae816302c2 0xb6c376415d82fe 0x77e088811d0cea))))) (q (q (q (q (w 0x1d54519823d0c15 0x20b438e8b83057a 0x43414881df02fe 0x2a4214fc11d0dda) (w 0x1bb414f860303be 0x434148817f023a 0x1b5c14a8ab883bf 0x33406880dd0cb2)) (q (w 0x1184276429f82fe 0x80411e84c70c06 0xafc15e8ab71522 0x47433a86ed05b6) (w 0x434148817f0222 0xb6c54841df83be 0x44408e86750dda 0x5fc08681df0eaa))) (q (q (w 0xfc36b41df8522 0x120429d89f709fa 0x1d0c29781cd0f2e 0x844298872d092e) (w 0x5fc3a882230e02 0x86426282910eaa 0x5fc10882230e02 0x1cb424b874302ba)) (q (w 0xfe14887510a62 0x86610583c10a41 0x6fc0e680590dd9 0x1d0c0ae803f0432) (w 0x1d54298872d092e 0xa440bf8751098a 0x1f8c3ac403f83be 0x25f202cc15d11d2)))) (q (q (q (w 0x1ce40ae8059078e 0x16601f84970e86 0x2d4c21e86970eb1 0xeb210cc49b0866) (w 0x1cb40ef815d08ee 0x1bb20aec29100b2 0x5fc0df81cd00b6 0xc3c16b803c80b7)) (q (w 0x9f405d87010612 0x1b5c13682f30456 0x12cc0ce81a90a4e 0x113406a805b0412) (w 0xa7c0bf860303be 0xfc0ae87430e72 0x65201ec29100b2 0x1e3c2408a35171a))) (q (q (w 0xb2433a86ed10de 0x1e8c13e82c305a6 0x57c108803f1036 0x89431d82230e02) (w 0x249a02cc03d02fe 0x125c3a187390432 0x1c040af80590c06 0x5fc11282230c76)) (q (w 0x1a3c01e803f0522 0xba40d480ea807b 0x2df201fca33001e 0x6841aa40598356) (w 0x28b202dc4f511d2 0x2bdc56040bb8a76 0x57614a8aca81ab 0xe43d78ac10f82)))))) (q (q (q (q (q (w 0x157c22286d082ff 0x192414b82570e06 0x5fc05980df0dee 0x1f040668ac10072) (w 0xa5c454870282ff 0x192437b87e909de 0xac0708af109d6 0x1f04560827d02fe)) (q (w 0x19fa0bfc1a90072 0x65601c86f70e36 0x10cc2228a850e05 0xe437b81a9032a) (w 0x1c0c25c8550832b 0xa54278804715de 0x5fc11581a90de6 0x192413f87e9007a))) (q (q (w 0x65601c86ad032a 0x1ab40ca823b02fd 0x9843d0417f8072 0xe40bf84c709a2) (w 0x125c1b586f8832b 0x1c0c3f2851d0dee 0x90c4c680cd032a 0x131c14d83350352)) (q (w 0x65601c86ad02fe 0x11142c98b3f085d 0x192409c87030aee 0x1bdc06680df04fa) (w 0x1ebc12387c11582 0xe435680830102 0x57404341a1832a 0xd9437b40878046)))) (q (q (q (w 0x249404388cf0db6 0x6a40ca81a102fe 0x4e401c87030d5a 0xe40ca86ad084e) (w 0x1f040ae8426810f 0xe435681950476 0x19fc10986f682bb 0x19240ae8a9f181e)) (q (w 0x4e412b82950e06 0x1ab40d48087084e 0x21e01c819502fe 0x21c01c82250d59) (w 0x1fbc42a81d682bb 0x1ebc0bf839f0343 0x6a410482e9032a 0x1ab4043815d0ef6))) (q (q (w 0x1b0438140878072 0x5fe471803c82bb 0x2b9a0efc039086d 0x6a45e442198446) (w 0x90e578803c847b 0x16da123c4090b61 0x1942148c47308ea 0x99401e4045808a)) (q (w 0x18f40b0874484cb 0x71c36141618d22 0x71e00e85850112 0x13d45eb8299098d) (w 0x158401e429f8072 0xc0e24b8706857b 0x1032182c2630e29 0x11c44b0430d8cbe))))) (q (q (q (q (w 0xe4e501867686cb 0x1af21d6c9110079 0x103400e43cb833e 0x11362ae803c8827) (w 0xf2227c9c10079 0x248c01e4461941a 0x8ac16b82ba88e7 0x11d601c86d91832)) (q (w 0xbb623a827d05d9 0x7341118497013d 0x1a4401c801d05da 0x55c24b8744813f) (w 0x6e405f41578cee 0x11b417d82f90712 0x10d404f8703025e 0x1c7c5b0843f0876))) (q (q (w 0x7d408686a70e9a 0x1cec3488157014e 0x1d1423c8aa90586 0x27e08f8677092e) (w 0x1c0c16181f51505 0x84403140a785ae 0x183c348809f0f46 0x1b6405380810106)) (q (w 0xb5c38182c303ea 0x8440c2875680c7 0x27c3d185b110a6 0x204041860f0d22) (w 0x1c0c0318a8303ea 0x18e0fa82c305ae 0x18c15f40a7906a 0x18c0fa85b4817f)))) (q (q (q (w 0x18e0ce80a70db2 0x18c1b782e1041d 0x1cea031c0bf013e 0x286a053c06301ba) (w 0xf3439d40bf813e 0x55c03180cd13ee 0x88431e406385b6 0x196c11481590e06)) (q (w 0x183c014801f0202 0x29c0a7815710de 0x8dc125824f0db2 0x18c15d84dd13f6) (w 0x1a4405f87211436 0x2344403844080c7 0x29e03180810f12 0x15e44ec8a630c1d))) (q (q (w 0x29e05380630f16 0x18c05388d1024d 0x2fe4ec8782814f 0x83c3c181a90f11) (w 0x27c05f860f0102 0x1e22031c063014e 0x27e3c18049100e 0x29e1cf82870c1d)) (q (w 0x27c3c18807024e 0x27e3c48ba10f12 0x11fc2d481e7043d 0xb0c4ce82fb0372) (w 0x10dc15782251706 0x1c84353874d0e06 0x19dc0e6808b03de 0xb5c5c140bf8d22))))))) (q (q (q (q (q (q (w 0x2fe39080bf0442 0xb4c3a2817d0ced 0x40421982fb0c36 0x57c2d9865b020e) (w 0xbc412784490e06 0x27c11b86d915ee 0x8ac0e680630e5e 0x118c3908b830422)) (q (w 0x1ec00d863d0d22 0x12415a80b50c1e 0x70c38140b596ae 0x1ec3d680be82af) (w 0x55a05fcb570e42 0xe444fd82110446 0x18c39080bf0c7a 0x73405a82bb0586))) (q (q (w 0x2d60fa8b570d22 0x155c21b80390db1 0x541018b1c817f 0x1c8404f84410396) (w 0x520abc0b5098e 0x27c3c381cb050e 0xe440ab873b0e42 0x27d405f85b10116)) (q (w 0x170c577408b816a 0x27c3c181bf040e 0x2d43ab872f00f6 0x2fc2d8808b0c7a) (w 0x68203dc0b513ea 0x2d43c48783014e 0x20403181270406 0xf0c03d408b80f6)))) (q (q (q (w 0x249c21d8a54813f 0x148c287836d08ee 0x1d4c27685450972 0x1d3438f85b10a56) (w 0x18c1038203037e 0x1d141de873b0a92 0x22c04f849702c2 0x2d43ab80bf00fe)) (q (w 0x17243a9409f80f6 0x27c26387570a56 0x2d40318203040e 0x2fc04585b100f6) (w 0x23f405b842280f7 0x8c2045c0c51436 0x15dc37e82af053a 0x19fc15380ff0b02))) (q (q (w 0x27e3dc816f02ce 0xb7c1ad849305e9 0xfb411284850a8a 0x249449788150982) (w 0xdd461b83ef092e 0x29e379816f02ce 0x2fe33286bb0079 0x27e05f809f014d)) (q (w 0x290c37e81550b71 0x2c4c02580ad0b02 0x59c0a7845b096e 0x29e1ba816f07de) (w 0x1f2c0258577055d 0x25cc37a40a7814e 0x1aac2708a46815b 0x9f41c782250376))))) (q (q (q (q (w 0x9bc62385410cfa 0x10dc2d48523186e 0xb4c23f83ef014e 0x2fe1ba816f0cba) (w 0x2fc13e845b14d5 0xb4c24b8ae304de 0x59c21b865d08fe 0x116c16740bf82de)) (q (w 0x74c5fd81ae818b 0x2bc44d7822500a6 0x149c16f831113b6 0xcb41a283310982) (w 0x59c06282c082af 0xcca0b0c16f017e 0x13040ab82f50926 0x19c41128a7507da))) (q (q (w 0x14b429880d70ce6 0x125c05681610a6a 0x99c0aa83ef086e 0xdd40b3816f017e) (w 0x1d7440a40bf829e 0x55e24b8925125e 0x2fc04f86db0b62 0x27e21b816f014e)) (q (w 0x130436d850b01d1 0x125c2d8892f02ae 0x11fc018892108fe 0x10dc24b86f50222) (w 0xb3a053c6f70cfe 0x10fc38186490866 0x29c37c80bf887a 0x2d8437b809f0cca)))) (q (q (q (w 0x19fc04f80a70df2 0x212437c40a78cca 0x1bdc37c80bf0cfe 0x24c41ad817a817f) (w 0x55c49786db0982 0x23dc24b86f30b62 0x125c37a847f01e6 0x29c1968331017e)) (q (w 0x10dc33f86650dee 0x2f7c39140a7813e 0x7940dc8248817f 0x4bc2d4884305f6) (w 0x19cc40982150222 0xefa097c52d0d46 0x1cac23f81618222 0x4bc0bdc9dd0cd6))) (q (q (w 0x27c21b83831322 0xdca0c2c497014e 0x1a8c38b86730646 0x5ec296812f0e92) (w 0x2cb4199888513ea 0x6142d881a5181a 0x10dc04f80a7092e 0x19ac0188722825f)) (q (w 0xc423f80c282f7 0x6a409640c38222 0x5ea096c07501ae 0x27c24b812f0186) (w 0x4b40f688788187 0x161403383710cc2 0x16e4146866d0ce6 0x4bc2d5817b0186)))))) (q (q (q (q (q (w 0x30e24b809f086e 0x1a1c57180310b61 0x10dc061812d8cba 0x4b2061c497013e) (w 0x4b624b809f086e 0x16a410885231061 0x4be23f82d305f6 0x23440e68855148d)) (q (w 0x27c21b812e82f7 0x24ec338412f814e 0x10dc09781858cd6 0x8ec413412f892e) (w 0x10dc0c282d308fe 0x26420c2c497014e 0x31432a41a18812 0x14c420a86d30d3a))) (q (q (w 0x4b4053812f0342 0x31432641a18812 0x2774365812f0d3a 0x125c05384090342) (w 0x5ec08a40c5825a 0x31409680c3021a 0x1dd416182b2825f 0x30c04f8437039a)) (q (w 0x9f40628245025e 0x4bc0c280c48343 0x2bc5e387d6825f 0x6c2057c24504ee) (w 0x2bc0d0829d14ca 0x1e0c002817b0bca 0x30c04f80c5025e 0x16c0f4828c815f)))) (q (q (q (w 0xbe4108827d0fde 0x27c21b857705f6 0x6ec05388cb01fe 0x4b406180af0982) (w 0x243409986e080b7 0x85c11d877e818b 0x16c06280d70352 0x29c04f84370376)) (q (w 0x2bc260812d092e 0x14ec074405b8186 0x244457a84010662 0x13040058b1d0356) (w 0x3a429d820a825f 0x5419881cf009a 0x13041288241135e 0x24c4197898a8267))) (q (q (w 0x310a0bdc4c10266 0x464100879107ba 0x5ec4e089bd001e 0x31406b812f042e) (w 0x17442608497181a 0xc433041198982 0x16c00e81190b0a 0x10dc061812d015e)) (q (w 0x236a018c0a7013e 0x44423583f311a6 0x2be022864880b7 0x2360a789130119) (w 0x30ea08cc9b9000d 0x261a096c2a30ade 0x9e20bdc1f5092e 0x1c20c2c49712ba))))) (q (q (q (q (w 0xf1c24b84c5072a 0x6862ac850880e3 0x94412e89a90a01 0x1da41d887188363) (w 0xd7c0d841b98e0e 0x12bc0cd8131053a 0x14e40dc41b18956 0xf1c24b88cd09ea)) (q (w 0x74255859b0373 0xfbc151812d0362 0x6c603580d6825b 0x1b2c37080730cd5) (w 0x284c06b40738d0a 0xc420180710016 0x14fc5f0842302ca 0xf8c4bd89350372))) (q (q (w 0xa5c2ca801d07de 0xa8412b825504a6 0x129c0fa849704fa 0x1c609684af0956) (w 0x2f82096ca2f02f5 0x12bc253825d04b6 0xfbc25580710b32 0x6e4385416587c6)) (q (w 0x12ac038859b119a 0x594018812c82f7 0x14fc18785391782 0x12ac03884af0b36) (w 0x4b42b480fc825b 0x1c42cc8bc102f6 0xe845f040718956 0x4b612a82530296)))) (q (q (q (w 0x412079c0f30b61 0x2db4063836116d2 0x18840ad861c82cb 0x5c40af864082f7) (w 0x3034466417182f6 0xf74298830482f7 0x1c1c17387190b62 0x233407f81f5092e)) (q (w 0x5ec01e81271412 0x1c4248417b80e2 0x253c560867a8373 0x5945f08641049a) (w 0x1db432e80cb025a 0x202401e80d710c2 0x19f40dc8ae30a6a 0x129c0fa86910d0a))) (q (q (w 0x3fc03884af0956 0x6e624b817b0662 0x108c20180b7102d 0xcc40658be104b6) (w 0x12bc25584a70387 0x2e3a0f3c17b03cb 0x7b606e81e9869e 0x4742d5876d0cc2)) (q (w 0x7cc36c421587f2 0x1c401e81e7042a 0xc20f3c1b901fe 0x195a0f9c4af188a) (w 0x15b40b284230426 0x125c4fa80cb025a 0x1c425784ab094e 0x14b40dc817b01fe)))))))) (q (q (q (q (q (q (w 0x2f841f38654842b 0x85e19880cb02ca 0x15b410b82130845 0x12bc25584a70196) (w 0x5ec10a853101fe 0x7d429a80d703e6 0x4b2109c1b903ce 0x24c210fc4af094e)) (q (w 0x136a124c4c107ba 0x85410f82490426 0x14d406b81e703e6 0x5ec197807103ea) (w 0x59424741e7892e 0x32c0968be105ba 0x12bc25584a7092e 0x32e0dc817b0662))) (q (q (w 0xb34602805b1671 0x7cc33580d708fe 0x7d40dc81e70196 0x3245f0405b892e) (w 0xf44f3840c8197 0x1c40f386cb00b6 0x71202dc49701fe 0x9240e181150ef2)) (q (w 0x1b8443b852d0dd6 0x3fc25784ab094e 0x6e424b817b065e 0x24c06681e8838b) (w 0x21c16481c30746 0xcac25784ab094e 0x16c01c85ab0662 0xfe40e281b9023a)))) (q (q (q (w 0x35c0bd80ff007a 0x19c20f3c1f50a6a 0x79c26d876d0386 0x1c425784ab094e) (w 0x14c40e2849702f6 0x57c63341e7807a 0x69431c8925084e 0x85a0f4c52d0072)) (q (w 0x57c61f827d051e 0x92426d8637125e 0x129c0f3803103d2 0xcbc03884af0956) (w 0xe40dc849702f6 0x35c29881c500b6 0x19aa0f3c1f50a6a 0x129c01e876d0386))) (q (q (w 0x1c439784af0956 0x5ec24b81c503ce 0x26a4500827683cf 0x8ec09681650abe) (w 0x129c0f380310ada 0xe40bd84af0956 0x140202dc1c500b6 0x9f45604165852a)) (q (w 0x35c2d88c3f0f06 0xb244708acd0456 0xe407f80f3023a 0x3cc0af815c81e7) (w 0x9ea079c03901fe 0x1282081c10314ba 0x1c40dc805b01e6 0x17542d840f383ea))))) (q (q (q (q (w 0x16c03881f501e6 0x1c40fa805b16ce 0x3ce3c481fe80b7 0x280c30f415d80e2) (w 0x92401e83f90386 0x18dc31c83e9119a 0x18bc0ae85310a5a 0x129c24b86310c42)) (q (w 0x57600e84af0956 0x27ec29e80510fc1 0x129c24b808b1436 0x23340e684cb0956) (w 0x16c045c4cb00a3 0x11a40c9833e82f7 0xa0c1db83af066e 0x37420286ff02be))) (q (q (w 0x1c5c38c88cd188a 0x12bc0bd86d50e92 0x5740388789003a 0x7d429a80d70a5a) (w 0x86c10e823482f7 0x57c141881b1832 0x1a8c3a48c450dfe 0x22c00e82a70daa)) (q (w 0x12bc0bd83f907f6 0x14b40ae801d00b6 0x5ee0fa853501ae 0x5ec39080510ead) (w 0x7d429a852d01ae 0x1e242d8805b00e2 0x16c2028c1f500e2 0x22c06b417b95c6)))) (q (q (q (w 0x7d42d881938a6a 0x64e0fa81928373 0x1e240dcc1b900b5 0x125c02888c100e2) (w 0x146038878903ea 0x125c13e89c507ad 0x157a0e1c071095e 0x11141f9864d0842)) (q (w 0x23bc21880210056 0x6742758335068a 0x12ac60c86250456 0xfa4038872f095e) (w 0x1a1406e8707119a 0x8fc1fe4021892e 0x72096c56d025a 0x1b2c03887890042))) (q (q (w 0x1440e184c7092e 0xb6c096402180b6 0x12bc2538c450186 0x125c38388cd00b6) (w 0x35c4648184825b 0x70c010853f025a 0x16c25781f5098e 0xf5c3b5402180a2)) (q (w 0x125c096c6cb0e5e 0x279c4a7864d05c6 0x841aa84ef0ba2 0x1c4397801d00b6) (w 0x8624b80510d96 0x1c401081a501e5 0x267437a4021892e 0x734622895d07ae)))))) (q (q (q (w 0x16c03884af03ea 0x8424b80510e0e 0x32e16c80ca830b 0x2ef451d86f50c9a) (w 0x2ce4124803d05ca 0x16c25784a70b62 0x1c4397815d0f12 0x1c1c46683e307d2)) (q (w 0x1a1400e86cb01ba 0x61406b8021092e 0x19aa010c05103ea 0x5640a9864d0196) (w 0xf8c466802112ba 0x57402887070d0a 0x16c25784a7092e 0x3241838be08043))) (q (q (w 0xf8c02d84af094e 0x4ac24b8707119a 0x27b42fd867880a3 0xa3c5de80cb807a) (w 0x26d401e412b81a2 0x1c8c34280310cd6 0x4ac3268051092e 0x1a14391872f0dea)) (q (w 0xe402d8071092e 0x49c0dc40518042 0x280c339805100e2 0x7d401e82e707f2) (w 0x15d80a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136903090692231),(1,282282671486142927112155422734),(2,126456320417824),(3,15033811097),(12,123158188458017),(14,1491030),(16,123709085368464),(19,127008760782983),(23,842269347316768798),(24,133605763842204),(25,100066296062006),(27,96766688043142),(28,1581239),(30,1982578),(31,8523328103945447071883),(33,66497856892333821558685842),(34,1008889883777048600),(35,136904701304998),(37,704545),(38,129207784038539),(40,123709085057102),(42,71031845175179849388621963),(43,7919747127),(44,8671010148973494280327),(45,123709085401232),(49,9150517408498885935224),(50,8634008573885799587975),(51,864756555235934240),(52,126456051982423),(53,1035941171912228911),(55,4058765625361996963857),(56,16711950545),(57,7600896327965054230606),(59,1058442681200550027),(61,1116995523670302840),(62,113812004331655),(66,846779546229506194),(67,127005874454574),(68,128655075237994),(69,1058469621517476015),(70,1121502420288675873),(71,32989308600346),(72,4564057202517770604324835789217928),(73,571983612963129057768741756960),(74,8301958157414907936913),(78,16712007869),(79,133603548954657),(83,133603548954688),(84,1008912430141734945),(86,7600923335263932129311),(87,1008911879848075288),(88,846779546229506199),(90,9150643509288452087928),(92,116010826260627),(93,8744806156107557232810),(94,9187523507529656582328),(95,128656685785174),(97,1094503367412547740),(98,510087515589913122974311120927),(101,463044887513605116124761153561),(103,4746544414148297995590947351814169),(106,8523238035801391882410),(107,11677450286),(108,32989308665898),(109,8560329705974532038743),(113,1425454),(115,12215058583),(116,1062978719843991756),(121,16644489326),(122,8264979067333490638880),(124,123158255566881),(125,4462667441652123926058495919726737),(126,16242229367),(127,1523798),(129,4381495705719398972602154356998288),(132,129207783481387),(137,136905037045961),(138,102265050619931),(139,136902151200928),(140,123155571155087),(141,6936782004019558301836),(144,7600900817820719300686),(146,113262180548635),(147,16644980855),(148,102264984453263),(149,56524034120298279643373593),(150,74961001739456568965791822),(151,8966176092742693019783),(152,1121530462734835865),(153,4929207435934272357910775770505350),(155,1062978718568669323),(156,136905507004599),(157,1099011914573775035),(159,927841582420713487),(164,8486434621845811880075),(166,292187097941491954609080025119),(171,8966131035304666980416),(174,73148314062856328059740191),(176,4095659120105210765341),(178,534850550014494001255804960902),(179,105563586494497),(180,123155504037921),(181,85771571175457),(182,85771571437601),(183,123158188490785),(184,83572547919905),(185,136353267245134),(187,123154966519841),(189,1094487967068045342),(191,133049028034622),(197,123708011643025),(200,1117025758696374360),(201,8670983139471162990671),(202,1089998115698114606),(203,64878904229923),(204,1053968769527701568),(205,1121523865665069209),(207,12215058455),(208,74055672618481581798391991),(209,35667111960142563678347286),(210,128658297176175),(216,1035941175670784062),(218,1058448728581857422),(219,102816619479190),(221,133605830910135),(222,119309226336310),(224,1121530462734917785),(227,8633913996090305536043),(228,136905506881719),(232,12483518599),(238,136901748514951),(239,1499199),(240,59927343505434),(241,8486524694388450672815),(242,8929237558703596740752),(245,1116998272919207993),(246,2393609092990834344602391355318298),(248,126456051982451),(250,63),(251,9187518986886458048695),(252,8486511163792654278743),(253,4058499894839557218318),(254,824242854582894622),(255,966766),(258,14564352151),(268,128658431287471),(276,1116976278525190177),(278,9150449853955188408377),(280,1121523315909263513),(281,1378164161762451474),(284,12282175635),(286,1040434330609311919),(289,1058472919313989746),(291,126456051908670),(300,133605830647955),(305,15571148995),(306,513463687861198879),(309,136904701485232),(312,85219869384778),(319,100617059246215),(322,136904701313200),(323,1094477526070321287),(328,14315123814493904764994),(329,123151208153118),(332,136905507012801),(333,1040455772025577647),(335,1121524965579432110),(340,8523269561548874842287),(341,927847086555775009),(342,136352327647262),(343,9150449837458353037343),(344,517946396431958042),(347,8965959893568273334406),(348,1094477526070411414),(350,124258908258418),(355,102816753090642),(359,136905506881689),(360,833201668412932127),(362,8264983604474263158880),(367,129206375022737),(369,123708011667609),(371,517972786858811454),(372,96768768655499),(373,66498004475290311619412001),(375,1117015865104908384),(377,4353683833213707083798),(378,8302025737250526142609),(379,515019630702584987191894867993),(383,1008911881928704047),(385,15101091918),(390,75263602093176067845480503),(392,1094503917571121322),(396,824242854582894678),(402,14794739153262386675778),(403,136904298799280),(404,129208187363533),(413,12027736546106405347334),(416,134705208213600),(418,113263121064070),(419,9150639005139001606187),(420,9187451429043555246234),(422,292764765259030545),(423,35667407247674177034477590),(424,932345737978658880),(425,1117015865373171770),(427,1053965471060549807),(430,16711819465),(433,8523238035801190285451),(434,121501538279455),(435,544751652661722347974299893793),(437,4464643543925894201366),(439,932341341542989959),(442,105563586428961),(443,355825057190502431),(447,113263389532298),(448,128656552321162),(454,9187582053775929049240),(457,1116978477548584991),(459,864791193677381665),(460,129207784546474),(461,1121524411997741135),(462,102815746982023),(466,75264303281176134442041497),(470,15168323698),(473,133605830877330),(474,74960263689512799902842902),(475,391858252256043039),(476,1058452027854938254),(477,1117006520397463719),(484,128658364301513),(485,819738702783381591),(487,7919747119),(488,56630687948862),(489,106115422871705),(491,9150512907648506642489),(492,7919722575),(493,954878033860771985),(494,1058474020705149137),(498,106114550341785),(501,96768768532615),(502,127007083323537),(504,133603616317610),(507,8264961052936457617458),(512,14228807826),(513,16242073746),(515,1116976276444995614),(516,15436529783),(517,1121523315976642766),(518,522480784532529207),(519,4464643538427195088921),(520,1116998272918429726),(521,819718911573844023),(525,1116976274834137118),(526,62868607263499693699891225),(527,1089972277175697527),(531,1094501715393568943),(532,8670924591577570017474),(539,1572927),(547,292766415063343129),(549,133602944950422),(550,134155586650226),(551,124259109585010),(552,9187537022178238865602),(558,69520835551155551428149270),(560,136904365998194),(561,1058448728514551943),(562,873798944769122442),(563,1099011912359174291),(567,1035927976699158551),(569,1121530462802215026),(573,1121523313090437255),(577,133051376918556),(578,1044962122311254216),(579,73449401725068867697614982),(580,133606435250363),(584,16643899422),(590,8744693553474032943246),(600,71032878427064847245377711),(602,67706929880521541763194905),(605,1121523864255873177),(606,194620672491619),(607,15705358563),(609,8670987641422597144714),(610,16242229475),(611,16242262243),(613,129205704024239),(614,282282671486233001853951795231),(615,16241311845),(619,35667554929724702841167922),(620,133603213648028),(621,1117019165250486383),(623,12685074598),(625,128106460790951),(626,517967839056322615),(628,113257617211439),(638,1121525515402305711),(643,71031291772808704465240096),(646,9187518994583441096750),(648,1121524965579661520),(653,8486511180290295414937),(658,35738087784496),(663,1058470171138973835),(667,14352066847185631297582),(673,4464643543925894299670),(678,535991583146205213),(683,516151),(685,16376553667),(698,7986896926),(708,4464404833902378016800),(709,1094428040127537183),(718,65289410557456870878118033),(719,8375353297447923703863),(720,4464630040823593394231),(731,14315123807345938333762),(733,1842027226129039394),(740,8523413689380864647334),(741,16309305533),(742,13892960409),(744,16309305531),(745,3186995),(746,136351925067834),(749,124804368777350),(750,517962341498150943),(751,3187015),(752,71637525718743957326094478),(753,842273746169413718),(755,15052993570294320398402),(756,837753100084912186),(758,1022415529623576658),(761,9187451438390075392153),(762,80273610948638),(763,124806046244943),(764,1035908187906162790),(768,4685796203007814641245713563271190),(771,67706930290402990635401249),(774,702641815480746012),(775,1116972981198831736),(779,1053922586415644778),(780,64876488024095),(785,136904768413846),(790,8634112134683976319087),(838,1053965470992777249),(842,12953264273),(850,8670987631525918793867),(853,1094477526137757862),(857,32947139672586426409041964),(862,63227824889878),(864,66527836168254),(870,864754356279836694),(881,129756265054353),(883,136349106495504),(904,122408203798455938494070850),(941,16711876809),(942,8966176092743968186543),(945,1094503917638443206),(947,1116994972370542650),(949,544999333566021687),(950,66528171483165),(951,1058448728514674830),(952,8486150857129223241744),(953,828762948495417479),(954,1094478076094898346),(955,1058439924568932382),(958,517967289300508703),(960,15436030071),(961,16644882551),(962,9003020012149770215507),(963,136351656632407),(964,16644489335),(967,134705946517679),(968,1044958822836748464),(969,15033147422),(970,517967289300508701),(971,1062978719843836079),(972,7919394838),(973,292768064599425056),(974,1053925883809448025),(980,80273610948694),(981,292766965087731744),(982,873801142584434822),(984,1008886590141939808),(985,837749804301860922),(989,12214788126),(990,819735405792378934),(993,1117015865104736310),(994,9150593972441799458873),(996,136354475204704),(997,16643973150),(998,1013429225385042039),(1001,846779546028261515),(1006,1058448728581857446),(1007,1053968769125048378),(1009,66526963752992),(1011,1117015865104982112),(1013,106115490054319),(1015,1040432681274704047),(1016,63228093325338),(1017,128658296397910),(1019,123158188392481),(1020,136355147202736),(1022,126457260597382),(1024,1035951073422860384),(1026,1117021358502043723),(1027,1040432130981970062),(1028,126457662529566),(1030,128656685785118),(1031,842269348726947979),(1032,9150233644879191466009),(1034,927847088032440384),(1036,15503745190),(1037,292764765326147615),(1038,1121524414145224734),(1040,1121523315976552648),(1041,126457662529622),(1042,927821796849270862),(1047,16711999683),(1048,136355281420464),(1051,136903157948592),(1053,8670987644721400709314),(1054,1053965469784858720),(1055,15033663581),(1059,4353823459647710224415),(1062,517946946456313882),(1066,12550873242),(1068,1008919579114192929),(1070,1035933474257379361),(1072,136347294523422),(1073,7084207325725359611937),(1076,7785111581),(1078,1013430876397371481),(1079,846779546028187787),(1082,797172872333721632),(1083,1035941176476033082),(1084,45084943278111),(1086,571996609764109536384279568406),(1088,128658296397854),(1090,1121529913382019285),(1092,136905506881729),(1093,116562259992770),(1095,129207784136843),(1101,1116999922856960055),(1102,63229301284926),(1104,129757875929289),(1107,1049405241550372920),(1109,1103448437078949944),(1111,127008761307337),(1112,864776894657568827),(1114,1117022465396703432),(1115,1121520016837673154),(1116,545000433816191058),(1117,15905751132),(1118,16712007896),(1121,1053965465556934752),(1123,684627416971264024),(1124,12953452704),(1125,102265050898493),(1126,123709286916290),(1127,1094477526070509718),(1128,1094477526070542490),(1130,114912791191690),(1132,1121530462130888874),(1137,66528171900990),(1140,136904701509808),(1141,702640711069343775),(1142,50582501416991),(1143,396364600662482975),(1144,1013429226861772953),(1145,13959503921),(1148,134702725046426),(1149,581890458266250487958012887072),(1150,16443203754),(1153,4353868498392762802201),(1155,62871522110311706454532236),(1157,4464643543925894299718),(1158,64876488146991),(1162,113260167315534),(1163,6510231626),(1166,8634116681719883514013),(1167,878307482668359705),(1170,1053955575388168256),(1171,6510280736),(1173,8634116660276856479889),(1175,1035941176878686272),(1176,8966176093294126809288),(1179,1022419930287661190),(1181,64878098899006),(1182,517962341497954329),(1183,96218677125262),(1189,1121530462130856089),(1193,1044962122311057582),(1197,4353827965996116467737),(1198,927847086018904097),(1199,1053965471932342368),(1200,50583038287903),(1201,517970587902730319),(1204,1035951071812313184),(1208,8670987639222433071242),(1210,133603280773274),(1211,73449401725068868234485894),(1212,32989308600351),(1213,136905574113496),(1214,6510215200),(1215,8523413684433464967302),(1216,1008911882129981473),(1217,136905506832567),(1218,9150449805020545679392),(1220,8523413688831578595462),(1222,12282282134),(1223,1013429226123526328),(1224,12885868654),(1225,1116946039740563486),(1227,7158178969948368552070),(1228,53332219781137),(1231,133606435250386),(1232,136905037242576),(1233,50583038058525),(1234,53332220059677),(1235,16309174461),(1236,101167352135815),(1238,60478978506807),(1239,134156727894228),(1240,64878367531070),(1241,1040432681274515591),(1242,63227757322269),(1243,35738087718944),(1246,133605830836370),(1247,545000433816100914),(1249,1008906376451637281),(1251,64878367334462),(1252,129207784562893),(1253,4464548950739855573017),(1254,66497229585940075653529739),(1256,106115489980569),(1258,58829173940253),(1259,1022381994384711762),(1261,1094504467595583690),(1263,12953297049),(1264,544971292999606304),(1266,544998784011722814),(1267,1117025762320228430),(1268,53331817357341),(1269,1121524412534538294),(1270,544983389170819097),(1271,544998782669152281),(1274,1117021364273741935),(1277,7158129430352400441490),(1278,544998782669357081),(1279,106115422748825),(1281,5503180829),(1282,127008761258150),(1284,124809670983889),(1285,950324398467506198),(1288,106115489857681),(1290,136902151200943),(1293,12550750362),(1294,1121530462734844065),(1296,517949695235383327),(1297,136903694753952),(1299,1121515617918664857),(1300,16711999704),(1302,1035927981665935530),(1305,1040445325188653191),(1306,102816686727318),(1308,136903694917815),(1310,102816619405466),(1312,136905506832571),(1313,136905507004632),(1316,123616354697178089196371985),(1317,16443203738),(1319,531487983787360278),(1321,136904903024816),(1322,2434171435411844410366175868420162),(1325,1058470171071824010),(1327,66496823744058005491163275),(1328,16443252896),(1334,116009685147786),(1335,102816619372694),(1336,1053955574717079606),(1338,62870636662092568835793031),(1340,1058448728716075162),(1341,123616354697175889837572121),(1342,66526963302425),(1343,1094503917571096746),(1344,436896997979717657),(1346,136903694672038),(1347,1013431425616593053),(1348,33249039099599858358812703),(1350,133605831155925),(1351,14563418144),(1353,8670911078028834889870),(1355,8597223194671170576526),(1356,14564352146),(1359,8633913992245169733770),(1360,96218408689806),(1362,1053969321632858279),(1366,136904701427878),(1369,101717107851414),(1370,873796744135131270),(1371,102816082509963),(1372,1040432681274695830),(1373,127005875363990),(1374,1040450824827379878),(1376,1040432681274720431),(1378,8486511180284925698087),(1381,10201784459),(1384,123155503849561),(1393,133604488110110),(1395,15705374896),(1403,12550873258),(1405,14832787602),(1410,1089950282781990928),(1414,8670987641421523443850),(1415,1058470170803527855),(1420,1116992770998689846),(1421,95664961577022),(1426,16443203723),(1428,1053944579198673062),(1430,128658364440777),(1435,100617059221639),(1436,126457662529583),(1438,1116992773347287094),(1440,954879133305340103),(1441,927853687049093319),(1444,136354475475033),(1446,927825092632322126),(1447,134702523932838),(1448,8634085116382599127127),(1451,129205167055002),(1453,103366643630227),(1456,53332219781149),(1462,7969822190145430036616),(1466,74961998034774437586477204),(1467,123159866613912),(1468,130305752514731),(1469,134156727894237),(1471,1062978719843827886),(1473,8670843516337842946223),(1475,1491007),(1478,136905574113464),(1479,63227757674522),(1480,101167351849095),(1486,544988887064510493),(1487,96218677125259),(1499,85222285762590),(1501,74957865459660830397628446),(1502,544998782669103126),(1504,136904701575352),(1506,127001244287006),(1511,842274297670353043),(1515,1121523315976356014),(1518,100065758928919),(1521,8633913992795529732231),(1524,127557241798801),(1529,32989308665882),(1533,134703195054263),(1536,262473514905463726972644950026),(1538,128656685785135),(1539,1035911484024561697),(1542,1990851),(1543,1099011913835569335),(1549,1040455772629491847),(1556,1058470169058599051),(1557,932341891634380939),(1559,70729798237268071574225031),(1562,97311141617696),(1563,7919747131),(1565,1121530462734844057),(1567,35738087784480),(1569,71032989125545888780402864),(1570,12953444512),(1576,129206509478058),(1578,32438948716573),(1587,101709188128800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088077 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7458682630361 0x233450480110e32 0x16c24b815d03ca 0xf41738071024e) (w 0x23420aec05103ea 0x37c2ed8937139a 0x2334064810301c2 0x12bc25584a707d2)) (q (w 0x91401c8031181a 0x326010805b0376 0x64c02d410382ba 0x279439b88e300a2) (w 0x1440fa81030e76 0x40e03880c9007a 0x34422e8619010d 0x1c0c3248577088a))) (q (q (w 0x195a0aec0390dee 0x16c0fa89c70116 0x16a045c0510206 0x61601081a9036e) (w 0x4ac3ab807b1525 0x2b2c4e3808b11aa 0x57402d81f5030a 0x40c24b80710042)) (q (w 0x4ac32a407b80a2 0x1ec2d8853109b6 0x840ae805b03ea 0x144081849700e2) (w 0x271c283873680f7 0x1ec39d864f051e 0x16c0fa861901ae 0x84028815d02e2)))) (q (q (q (w 0x1ee081849700e2 0x18cc31e812b0c39 0x130403787368117 0x1e0c09381bb00ce) (w 0x1ec01c82a70b56 0x5740b8805b0116 0xf1c038802100a2 0xf2037c103092e)) (q (w 0x190420d89fd02f6 0x1a1c34881f5092e 0x1ee01c867f0f96 0x1bc24b81931019) (w 0x5fa028c05b00a2 0x1ec064805103ea 0x8403780710d22 0x3fc0dd801c80a3))) (q (q (w 0x1e0c260812680b7 0x1461f7805080df 0x131458786a50985 0x73416182bb047e) (w 0x1ee29d84fc80e3 0x1ec0da804d06fd 0x148c2d2856509b6 0x13143cb8b0f0732)) (q (w 0x1d3c03881cd007a 0x16bc29a80d70a5a 0x28b2026c3ab0a62 0x14c43a781cd11a2) (w 0x16bc29a80d70a5a 0x1e3c6078a2c80f7 0x73403d89fb016e 0x14b4298874f0e2a))))) (q (q (q (q (w 0x1342d7853501ae 0xbec0af8636809b 0x1c40268211044a 0xeac2d7853501ae) (w 0x13629685310e9e 0xf2038c23b0079 0x90401e407b847e 0x3262b5803c8117)) (q (w 0xf2081c56d0079 0x130401e415d8abe 0x5fe2a4857082f7 0xf20c2c549098d) (w 0x1524201419387fe 0x6d6122803c8363 0xf20dcc5490989 0x260c01e41c3919e))) (q (q (w 0x7964cf803c838b 0xf20f3c8850079 0x276c01e41e98ec6 0x84e4d7803c83e7) (w 0xf20e4c1c90079 0x119c01e4215951a 0x86e2a48b04842f 0xf210ec9310079)) (q (w 0x1aac01e421f8eea 0x8ee606803c846b 0xf211fcc0f0079 0x26f401e42419482) (w 0x92653f803c848b 0x49a12acae30079 0x152407e41278a92 0x9762a4848281fb)))) (q (q (q (w 0xf2133c5cb0079 0x121c01e425984b2 0x9e64bb803c84df 0xf2146c9750079) (w 0x15244f342b39486 0xb062ad803c856b 0xf2170c8890079 0x1d7401e42e58ba2)) (q (w 0xa6614c803c85db 0xf2178c3110079 0x269c01e413b8276 0x4e609c803c860b) (w 0xf2183cb7b0079 0xae401e42b7856e 0xa1e143803c8573 0xf2187c549083d))) (q (q (w 0x162c01e431189b2 0xcde1f8803c8647 0x133a19fc3b30079 0x15240c843558a92) (w 0x6ee0dd803c8323 0xf20cac5490329 0xb3c01e435b884e 0xd7e225803c859f)) (q (w 0xf20abc1570079 0x29c01e409f813e 0x30e061803c814f 0xf2097c12f0079) (w 0x122401e41338266 0xc6018803c86c3 0xf20d0c1a10079 0x8425b403d80b6)))))) (q (q (q (q (q (w 0x16e12b8b4e8043 0x1d12142c2230509 0x13d40d2436d88f2 0xdce4f588bc86e3) (w 0xe0e370852d0dd5 0x19da1c4c5af1635 0x1121c7c74513d2 0x6f444e417582ea)) (q (w 0x16c21c8cb87003a 0x1a5431343958066 0x19840a8864502a6 0x55433d41538cf6) (w 0x54e33081530d8a 0x23c21cfc9c30d89 0x277c3624095812a 0xe860a984971386))) (q (q (w 0xe7c1d1c9df02a5 0xe5e1d18396873f 0x1f343c4857d059d 0x116c16743a3803a) (w 0xece05b84008763 0x52c1d983910609 0x23c4229809500c2 0xe8c2d84095894a)) (q (w 0x53c01986a90a6a 0x52e1cf83a10d96 0xe7c0a786c90129 0x2560a980c7072e) (w 0x52e1cb82250295 0x5741fc834f0b61 0x1ef436180b311da 0x95c02e80910046)))) (q (q (q (w 0x29405180cd0496 0x2a1c01a859d16da 0xe8c04a84b708e2 0x53c01986c9018e) (w 0x1441d086cb02a6 0xe5c1cf801d0cf6 0x53c46440918296 0x19ec0ad86c5012b)) (q (w 0x189c11380910c8a 0x19ec0ad81590d8a 0x9ba048c0910c8a 0x6041ca40a394ea) (w 0xfb454340a58f12 0x12dc36980d70297 0x1b240de85310a6a 0x1b2c02881810066))) (q (q (w 0x89441b4153892e 0x1b240c084b7150e 0xd3e0288153014a 0x22dc0308225120d) (w 0x1b241a7845b08ae 0x54c05280510302 0x22dc0308906869f 0x1440c0845b08ae)) (q (w 0x12dc1938a86872b 0x1440c086c9072a 0x1652193c153014a 0x2a1c27c83958192) (w 0x102402886c9096e 0xcc0a980a50b62 0xcdc03343978302 0xbc436a81c7099a))))) (q (q (q (q (w 0xe5c45b81fb037e 0x8442d884090b02 0xd3c354813f064e 0xcc04886c9014a) (w 0x125c365867b0302 0x54c44e8153003a 0x2960c08033003a 0x24436281eb0f35)) (q (w 0xcc0c18436827f 0x6f40a9c5b10067 0x24ec36541818f12 0x7c43698033092e) (w 0x54c2be801c838f 0x228458c88ba82a7 0x1b242388a871452 0x7c602881c70722))) (q (q (w 0x191417b83730db1 0x840c1817d0d8a 0xe44019809103e2 0x14405285ab09a2) (w 0x54e00e81c702a6 0x1b120e3c091136d 0x32414c8b8d05a2 0x27ac0f387910422)) (q (w 0x24436483390da6 0x9aa0f8c01d0cf6 0x256c20482c910ea 0x10cc22d88b70c8a) (w 0x7401980910d92 0x54c365867b03e2 0x16c4514840883e3 0xcc36281f103f7)))) (q (q (q (w 0x13d414c41f18d86 0x2440f885b1000a 0x1b4a0f8c1530066 0x7c40de85310566) (w 0x7c624b81530d96 0x294097803716d9 0x14d436986d50d52 0x16c40de85310a5a)) (q (w 0x7c40a980330f0e 0x740be84970d96 0x26dc09f827d0422 0xcc04886c5187e) (w 0x1b4a01bc6c303e2 0xf441f986d503ca 0x277c32289ed138e 0x19ec01b801d0f12))) (q (q (w 0x7c436c81530066 0x1b5201bc4970d96 0x5ec4a9412f938e 0x24ec36984f705da) (w 0x4be3658789025e 0x6f42d8811700cd 0x7415380910042 0x115c27d8394822f)) (q (w 0x2940198117150e 0x45e0a980370d92 0x604010812f150d 0xcc3648117092e) (w 0x860528153006e 0x271c35488fb0da9 0x2443648789069a 0x125c0f586cb0cf6))))))) (q (q (q (q (q (q (w 0x29431380370066 0x840be81830d8a 0x7ec159804c814b 0xcc33d86cb095a) (w 0x840c186c5006e 0x8624b8153014a 0x1b8c271849d0a51 0x1fc10683e117d2)) (q (w 0x16c42c989f48067 0x1361b68676806f 0x29627782830b1d 0x1c3a08bc85d0e7d) (w 0x4be006801110c6 0x4fe00381191541 0x24da0a9c07b02b9 0x17400a418180b2))) (q (q (w 0x7ae1128a750142 0x10320f8c0d30d79 0x6ac3b741fb8aca 0xa6661b86e084d7) (w 0x21a168cb4d0e49 0x71c36242ed85fe 0xbc623b8744838f 0x10cc21f83410b31)) (q (w 0xc9e2658b8285ef 0xcde410840b0eb5 0x27d219cc8cb1161 0xd062d78c050a1a) (w 0xd36006801301c9 0x17d40fe8001080d 0x43e5842c869f 0x33456580e5069e)))) (q (q (q (w 0xd3e059868707e6 0x1a1c34887cb0a85 0x105c1a7894b0d12 0x33424b8a990802) (w 0xdd21a7c0b307e6 0x1cfa0a1c14f0286 0x2d24216436d9186 0x1f43c1849701fe)) (q (w 0xfcc06680e50002 0x2ad412243738166 0x6c41b980e10bb6 0x128a1b9c0b3063e) (w 0x125c1e3883d1692 0x1941c083c503fe 0x10040d883310486 0x13b42ed807d0002))) (q (q (w 0x2d2425187c8872b 0xe041e28497078e 0x6c41ca83310486 0x401180e10802) (w 0x2cc1b984ed0bb6 0x125c00c437394da 0x38424b87b0872b 0xd441b98163072a)) (q (w 0x58e1a780390166 0x12602480410285 0x26604c82950215 0x1dc01f84bf067d) (w 0x125c56580070132 0xcbc54c800902ca 0x2cc0d884010832 0x15201fc1631596))))) (q (q (q (q (w 0x97c25f813d026a 0x63c1ad8071067e 0x12fc12240558072 0x1dc3f7807184e6) (w 0x3dc02a809b05d2 0x105c20c83c5007e 0x20405981b10802 0x58c24b8acb000e)) (q (w 0x201c038820e807f 0x20401f837d00a6 0x58c5658497000e 0xa01fc0b30362) (w 0x1b41c485b10b02 0x5e452f405381ae 0x1b61b1800680ab 0x1b2038c0ff05ea))) (q (q (w 0x1541c7406d892e 0x252c40385d5009e 0x13e03c8497000e 0x1561ef8187096d) (w 0x15dc0368417009d 0xcd420c8a990862 0x1ff403c807107e6 0x2bec2008331065e)) (q (w 0x10ec600404f863e 0x25843a6887900a6 0xd4c2bb86e70f92 0x3fc0fa842b0862) (w 0x1c614a835a80a7 0x9841f983ab00a6 0xee202803b066a 0xea029c3c300d9)))) (q (q (q (w 0x13c24b80531296 0x6c419784170ffa 0xd3c0668a990802 0xfc059802b01ca) (w 0xec18f80148077 0xee059803f0056 0xfe19c88cb0db5 0x14645bc84731169)) (q (w 0xa41218023078a 0x3d437c404f8056 0x1fdc02783c712fa 0xfac1b782110446) (w 0x125c00384630052 0x2a64200832f082e 0xec07380eb0362 0x12fc172404f8166))) (q (q (w 0xfac617853f09d6 0x241c083c5000e 0x13c011802b0052 0xec07580e7092e) (w 0x2cc20083310362 0x154014813e809f 0x39c54c8afb009e 0xee01d80b301d6)) (q (w 0x15a027c5650ed5 0xcc420040538b06 0xe452981b280ab 0x1cfc4b489b080af) (w 0x1b3c2ab874114a6 0xbba036c2230072 0x1cfc295806d0072 0x8bc22640798e82)))))) (q (q (q (q (q (w 0x26610484e118aa 0x43c04c81bf011d 0x93416e825b0cde 0x1b3c57382d70dca) (w 0xb0c01c82230d12 0x194203cc0790fd6 0x88c34489d1019e 0xc0413e806d0fce)) (q (w 0xe43678c4500f2 0x285433e406d86ae 0x266017817680f3 0x1e62017c02f02d5) (w 0x1a0204dc70901ba 0x1b7418b831510f2 0x33e2c287088167 0xc5418983770d01))) (q (q (w 0x33c04d868081af 0x33e15082848137 0x245a072c2d7064d 0x242a073c317062a) (w 0x1c12075c3170626 0x53434040d781ae 0x3de18b83150626 0x1b1a073c0e70e19)) (q (w 0x6ea085c09b0272 0x4d604d86c702f6 0x14b4384857701ed 0x42c38f81350e2e) (w 0x3ac38641358e0a 0x4d609a80b281d7 0x1c242bb849701d5 0x3ae085871f026a)))) (q (q (q (w 0x3da085c2150425 0x160424b87050a62 0x1c2407380eb0e26 0x39c24b80d681d7) (w 0x77c36340d78d5e 0xb6c15d40f78136 0x280c0e68667046e 0x1c2438282e70e2e)) (q (w 0x39c18b8681092e 0x26c36380d701d6 0x28a204dc0b301ee 0x25c2059c4f508a2) (w 0x84c198837f06c2 0x5ec24b824504a2 0x2400582430356 0x5ec099824481af))) (q (q (w 0x113c62140e78476 0x3c52d82010116 0x14424b823b01ce 0x90c0f4817b12fe) (w 0x145c5bf40d781ae 0x39e0dd897114b6 0x125c073800f067d 0x90c06b81a902f6)) (q (w 0x3c20081e481af 0x924199833d06fe 0x35c18d817b0732 0x92424b8b4281cf) (w 0x39c19780d70732 0xbec36d40e782f6 0xcf421440d981b2 0x2d040f240eb8636))))) (q (q (q (q (w 0x3ac074832d01ef 0x3ae0f980d702f6 0x3ac198849701d1 0x8344b840e982f6) (w 0x9c016853b06c2 0x35c1a2821d0012 0x3a428b8497065e 0x35a013c17b01ce)) (q (w 0x74a074c02701ee 0x254c12281bb001e 0x1e44109820104a2 0xc6c0bd8a0506b2) (w 0x9e01380e701ae 0x9e013849701d1 0x35e25481410929 0xc1c2548a610061))) (q (q (w 0xeb4013831f123a 0x1bdc21f892681cf 0x3ae16d8b5a81d3 0x11aa07bc2db0519) (w 0x474332847f0a9a 0x87a099c6db0cfe 0x6cc3b7413585b6 0x50661b86e4827b)) (q (w 0xb3404781bf1459 0x88c0678039021e 0x43c0728876821f 0xeac29888090ce2) (w 0x392087c223019e 0x113c23040e58446 0x315402884b10456 0x1cc40486e10cd6)))) (q (q (q (w 0x88c08780e5092e 0x1ce0c18039019e 0x2a64067c1930665 0x274182859909f6) (w 0x19fa072c0c904a6 0x5c4324862b02b2 0x1a0c48f864a821f 0x4be009812e8287)) (q (w 0x265a0a6c1f5048d 0xb9a0b1c2bf01d6 0x7d41e8416583ea 0x5c60fa89ac82d7) (w 0x2d220bbc2db04f1 0x5d424f84330566 0x11dc24d803905da 0x5e60fc873482eb))) (q (q (w 0x60e586888f156d 0x22720c3c1f504d1 0x7d42c4419383ea 0x6ce1fc83648363) (w 0xbf20e9c18509d9 0x7d417d41df83ea 0x7e60fa82f883e7 0x238a100c1f504d9)) (q (w 0x26c388420983ea 0x85604d83248427 0x179a10ec09b0b6d 0x26c52a421f8136) (w 0x9160fa89ca8487 0x1aca123c1f510f9 0x7d430042498136 0x94e0fa88fa849b)))))))) (q (q (q (q (q (q (q (w 0x2a2212dc1f50ee1 0x7d4283426983ea 0x9ce0fa86c084db 0x2432062c1f50189) (w 0x26c14842bb83ea 0x1ae0fa806a8137 0x36201bc1f5006d 0xb0c0fc40d983ea)) (q (w 0xb401283c483eb 0xa4615380fe805b 0xbb215fc03905fd 0x15dc20742cd8072) (w 0xb9e2bb842c85af 0x12fa174cbe31651 0x15f452742ed8962 0xbe60d6898c85df))) (q (q (w 0x5ba17dc0fd03fd 0x64c00e42fd892e 0xc0621e858c85ff 0x151a189c78703fd) (w 0x15ec0ff4315914e 0xc9635e8026862f 0x71414b80b91531 0x201c0dc40b98392)) (q (w 0x7160e7852f0102 0x7e2023c1a9008d 0x152c0c3432d84fa 0x2a82197c2830b22) (w 0x7fa198c1a900fe 0x2acc5c843338f06 0x26ca011c0250046 0x23cc2924025852a)))) (q (q (q (w 0x94203841b0b26 0x3fc02887cb0d22 0x23c54f8346804b 0x7fc0938577004e) (w 0x6b401180ff0012 0x961648025023a 0x3fc01c82730e05 0x43c4db4025804a)) (q (w 0x2a84106821108ca 0x2401c80e3010e 0xaaa19cc1ad001a 0x205406282f901c2) (w 0xe419c81ef0a6a 0xce62d58023092e 0x2a8420d810f03f1 0x14d417c80e303fa))) (q (q (w 0xce433f86850592 0x125c0048039004a 0xed2012c1ad0046 0x38c17c827f019a) (w 0x3fc1c18535004e 0x7fc01284970dc2 0x7fa012c0250baa 0x1e0c03541f98a62)) (q (w 0x26420fec497004a 0x119408789b7125e 0x69c1068aa10422 0x2401c81fd01c6) (w 0x1e0c0118497001a 0x21dc0ff41fd804a 0x125c012878303fa 0x4c412889a8804b))))) (q (q (q (q (w 0x38a0fec025053a 0x83624b806b80d6 0x2ab2128cb3705f2 0x9412880290056) (w 0xbac01f80d885f3 0x1294115824f0086 0xa5c5428a1d1352 0x2c01c84df00b6)) (q (w 0x8440fe802503a2 0x8c10783eb037e 0x93c0a2400b8052 0x2a1450e89a9094a) (w 0x74426f805b052e 0x2c1064023804a 0x12005c25105f2 0x9607f8581180e))) (q (q (w 0xc401281ad0045 0x3fc01c800b0afa 0x4cc1e7400b83fa 0x21c29a80230062) (w 0x2c24b86f5035a 0x5ac37e40238072 0x125c37a8023004b 0x2e01c800b01fe)) (q (w 0xc401381d50269 0x1bdc00580090afa 0x7fc04381ef0072 0x125c37a80870a6a) (w 0x26fc39740238072 0x9ec11584970576 0xa60d6847b01c2 0x193409581dd0e5d)))) (q (q (q (w 0x125c01482bb0d0a 0x125c27480230016 0xa40ee81268053 0x118c0e940298016) (w 0x38c0db81ad0056 0xa60d6800b0052 0x81425b814f03bd 0x137c02d815d0276)) (q (w 0x8c02883eb0422 0x8d413e81c3036a 0x754014800b035a 0xa40188027026a) (w 0x8e00580090072 0xa625f82fb0375 0x12fc0ee806f03fd 0x8c59c800b0376))) (q (q (w 0x125c59c82fb092e 0xa4005402b8046 0xa60118497034a 0x2c343b781b9050d) (w 0xac07181a70052 0x2424b800b0046 0xb2c0f085a88013 0x8e62280e28017)) (q (w 0x3b424d80f90031 0x126c4ef81688053 0x13940bd402b82da 0xac3fb403f8972) (w 0x7344bf402b8936 0x16e11d80148087 0x67410080dd0d05 0x1be00a822f0afe)))))) (q (q (q (q (q (w 0x176c037831b09d9 0x1ecc3de805b002a 0x25c40ec406f84c2 0x1be03780fe810f) (w 0x1bc364829b010d 0x5418e831b0bb6 0xfe450185f480df 0x1bc15b860d0f52)) (q (w 0x31c14a825e81b3 0x29f4181870e81c3 0x3840a188c70576 0x20bc390817f0ae6) (w 0xa6c07180390656 0x36416d85db0636 0x1bc00a82b7046e 0x1c8444d804e81b3))) (q (q (w 0x176c1728357105e 0x38603d82bc809f 0x25fc13184ef009d 0x5418d85db0086) (w 0x13e06c87bd00de 0x185c24b83d91049 0xc6c2ed857f0086 0x3643de806f002a)) (q (w 0xc7c0704043809e 0x176c00a806f0086 0x38c29981fe8087 0x13e02185f90af6) (w 0x21c15b80530f79 0x176c0718533009e 0x10c2fc8015063a 0x1ec43be87a8809f)))) (q (q (q (w 0x18b40e687b3092e 0x5438385f50086 0x16a027c05b009e 0x13c02185f9062e) (w 0x13e02185f903f2 0x17e402785810f51 0x13843ee40438086 0xf1c20e404f8306)) (q (w 0x16e27a862280a7 0x58a037c11d0db5 0x3660d5808785b6 0x25411089df02d9) (w 0x3240ae4095800e 0x92c0ae408b8116 0x6940ff40e184ae 0x3e616c832681db))) (q (q (w 0x38a095c8110d21 0x55433e41338576 0x57c31c413b8cc6 0x8a43814143978a) (w 0x19603e8064828b 0x38a0aac49b0d19 0xcd416b4163980a 0x5fe16181b082db)) (q (w 0x23c425b84710b45 0x150429183030652 0x125c335817d00a2 0x6945968484834f) (w 0x19320d6c497030a 0x1a1450181a713de 0xad4397872307f2 0x16520d3c1ad092e))))) (q (q (q (q (w 0x69c45b80bd04ae 0x2f618181ad0652 0x69e14b8bfb0b31 0x6d600e80ff0e16) (w 0x126c5a484331451 0x6dc0d18178836f 0x1614320819f04fa 0x2d2414b843f0c8a)) (q (w 0x25ec56282f28347 0x68c34486cf0b0a 0x67c12b827d0866 0x6d40718b49052e) (w 0x16620d1c4331692 0x23e45a4843310aa 0x18fc4b085e9021a 0x193c1fc846b0222))) (q (q (w 0x6de320865108ee 0x7fa046c08d015d 0x70e01c81bf80ce 0x746327864104d2) (w 0x19120e9c8550691 0x194432781d102e2 0x2c281824883a3 0x23b44be83850486)) (q (w 0x10d43298641023a 0x2b4423b864f0876 0x2e0e881b70ca2 0x3241f982c70b31) (w 0x11dc21981d18482 0x6dc00585e91692 0x19445a4808d0ca2 0x23604686508017)))) (q (q (q (w 0x10fc21981b51691 0x64c39841b78016 0x64c02541d5836e 0x2d240e4801c83b3) (w 0x776005843f0866 0x10cc0e441e183aa 0x1cc20eacb4903aa 0x5c436741fd82e2)) (q (w 0x7560f0873103aa 0xdb40dc875b1075 0x2a1417b81a91002 0x2d2421982971472) (w 0x1cc438781d50016 0x16ec1458c3e83c3 0x21e44b08387043e 0x25e40ed81f28403))) (q (q (w 0x640f9c201058a 0x1a2439e869f0df2 0xfdc13e830c840b 0xe4367822f0e62) (w 0x110c5a48433040a 0x1cc400583f90872 0x6dc0f0420d836e 0xc9c29d879683c3)) (q (w 0x14cc1b681b901c6 0x177c45e833b09a2 0x211c00b847d043a 0xb6c08682d508d6) (w 0x10cc501866f03a6 0x110c39e85ab1692 0x12641d583f90872 0x1cc400581d50d12))))))) (q (q (q (q (q (q (w 0x784367820d0dca 0x28a40bc41b7836e 0x2d2421982d10a62 0x92c3c2417983aa) (w 0xb8406482050b32 0x2d2421986e50e62 0x77439884390886 0xcea0e9c00b036e)) (q (w 0x177c5a880170a56 0x215410e81cd05aa 0x11f421881a315ee 0x7441f98599107e) (w 0x7542d582410192 0x10e4221873d0756 0x1cc4005868901a2 0x7742198b4903a6))) (q (q (w 0x7fa005c179036e 0xebc1774017824e 0x34439783f910f2 0x1d9c00b8497088a) (w 0x5e600580ff080e 0x2b2c55a832d04e9 0x38c32a80930352 0x192429a85310592)) (q (w 0x240bc864b0c9a 0x1d9c00b84970072 0xebc42340938016 0x5e639783f910f2) (w 0x101c0498b3d0b42 0x2c24b876701fe 0x352049c017024e 0x14d407180d5839a)))) (q (q (q (w 0x1c8c05f88230347 0x68c26d41b7846e 0x68e11b89f50e5e 0x38c32a80d50f39) (w 0x193429a85310a5a 0x8dc0db81a3088a 0x24da06ac00b092e 0x60c5ab80b504d6)) (q (w 0x280c29a867701c6 0x27d439784db07f2 0x60a05ac01d088a 0x14b4071879d13ae) (w 0x19341fc85650a6a 0x7420380b50cb6 0x125c00b809301aa 0x6d2049c1270016))) (q (q (w 0x64c05ac0930866 0x2154525859881ab 0x1eac0ed808e8347 0x21dc35081f2811f) (w 0xe6c0d486fd0e8e 0x6d601c84970a62 0x1bd4164808f0401 0x494393869b0dc2)) (q (w 0xe424b83f9036a 0x22f2047c8bd150a 0x6d624b8125903a 0x69c11b834d04ed) (w 0x6b20d3c433052e 0x69c04741d186e2 0x24c0058433036a 0x2d421c844301aa))))) (q (q (q (q (w 0x47427a8876811f 0x27ac2d583f903da 0x135c42341a78a62 0x13d41fc822f0e52) (w 0x125c0d386e10d96 0x23620d3c8bd0b56 0x2ce20dac1cd0f1e 0xdc40da80e309ea)) (q (w 0x2d404781a7117a 0x125c04980d5024a 0x1952047c4330016 0x23c32685311452) (w 0x125c219809301aa 0x24e0ec808f8016 0x14d433b814b01c5 0x1c84095872f02a2))) (q (q (w 0x2d6222840709b6 0x56c5118a29125d 0x12c24b80b5024a 0x144047814f096e) (w 0x2d600580930866 0x43a06ac1b30c81 0x311450d81670302 0x3543b38183039a)) (q (w 0x38c32a86571452 0x193429a85310a5a 0x12c25b8093016a 0x144219808f029e) (w 0x7d2047c00b092e 0xc437b8279051e 0x1cec07f80390012 0x2c047823b003a)))) (q (q (q (w 0x9c40288788127 0x1d9c0ff8783084a 0x125c3978407011e 0xa9c0e140b58016) (w 0x111405a831301ab 0x5dc01840938126 0x3fc38580390012 0x1eec0ff40b5803a)) (q (w 0x2d415980688257 0x4340d140698392 0x1a603481fe8297 0x23c00584330126) (w 0x546139865a8127 0x1a404981678c9e 0x1a6047800b0866 0x24e4fa802709b5))) (q (q (w 0x2fe05f80271045 0x24bc43b84470041 0xb840e481b50062 0xacc59c81a501c6) (w 0x95421984450126 0x195a0c0c497017e 0x14c42968655004e 0x2c24b81810c9a)) (q (w 0xe4189400b811e 0x12c22281450303 0x2420d1c00b00d2 0x23c0d181c902e2) (w 0x2c034804b0866 0x2c034804b02a2 0x16140e4809082a3 0x2c034804b011e)))))) (q (q (q (q (q (w 0x2c0ff81510866 0x19b42f180fe8017 0x1264343807d16c2 0x642034c73101fe) (w 0x2c35e408f8016 0x68e005806902a3 0x34433f828f1775 0x1a401c81270346)) (q (w 0x72034c08f0016 0xf2a047c19f02a2 0x1a404741a38016 0x7fc0ba878080d3) (w 0x17520bac0690e76 0x3540ff817504d2 0x3560ba8039055a 0x3041628a7b01e1))) (q (q (w 0x87c11985bf17e6 0xfec1c585d3042a 0x10b424f809b07ea 0x47448184a30696) (w 0x1a9c3a682610dde 0x3445b080390e06 0x158c11f40c18d22 0xae416185a70076)) (q (w 0x1f449b827908ee 0x2d8433b80c10376 0x1c8439d84990d22 0xe407440c18b56) (w 0x16ac0298a8081e3 0x2aec01d80e080a7 0x2c029417586b6 0x35406080f101fe)))) (q (q (q (w 0x8fa029c00b00d2 0x1644235856307e6 0x912078c4790222 0x3c433682790586) (w 0xe437b8687051e 0x32a078c1bb0642 0x9e432e40cb851e 0x32c12289a50586)) (q (w 0x1f407881bb0642 0x66203ec5ab0932 0xb340718135039a 0x14c03e82bf014e) (w 0x1a406a80c10072 0x1f240a040538016 0x1f4065868880fb 0x1be43a2873100d2))) (q (q (w 0x7a203ec0530072 0x3442178335114e 0xa3c3e487310d12 0x30601c86f90e8a) (w 0x34421784d30b25 0x32e398873f0d12 0x30441e817512bd 0x1f24034800b0196)) (q (w 0xe437c8745051e 0xe400c805300fa 0x1f60bd824680a7 0x632060c00b124d) (w 0x32e111807f01f2 0x1a2417984d50b25 0xb5c19a807d0e7e 0x1f60b6807c81ab))))) (q (q (q (q (w 0xa2400e80d301a9 0x12d434440d58d9e 0x1b9406a883d00da 0x38a06ac6cf03fe) (w 0xd8439f853304a6 0xd8440040f18e1e 0xee40658c4481f3 0xd8439f853301c6)) (q (w 0x7fc07c80f10df2 0x13aa065c01d0f0e 0x6741de8247152e 0x23bc179841d066a) (w 0x1be434480d30512 0x20f41b6895f00da 0xa240ff80d50196 0x2c06087450d9e))) (q (q (w 0x14c00e878700d2 0x8a014c0290197 0x1f439f40d58a66 0x7fc0a7801901aa) (w 0xa43a2828901a6 0x743c380cb0122 0x62034c06900a6 0x1a40ff883d00da)) (q (w 0x743c380cb0052 0x6dc104402980a6 0x14e00e80ff092e 0x14c05f80270665) (w 0x1982034c4970e76 0x1b6010867b136a 0x2c01486bd00d1 0x32e129867c80fb)))) (q (q (q (w 0x34433f841b13f9 0x644036803900fa 0x1b6005802900d2 0x1f6397816b0ea5) (w 0x1b4a012c0250de9 0x34e24b86cb02d6 0x34c01c841d0049 0x9c24b80510016)) (q (w 0x1b4013878300fa 0x1b60148069092e 0x2c014806903e2 0x144005841c81a7) (w 0x88c18a40d58b0a 0x940ff8b3901c6 0x9c03e828901aa 0x1a4036858501a6))) (q (q (w 0xa424b80510016 0xe40f886d880d3 0x1b6025800b028a 0x12c5de80ef13f9) (w 0x5ac603406d80da 0x9624b82ab004a 0x2ce401140d38096 0x9c3c180d303fe)) (q (w 0x125c034814f00da 0x17dc09a40238052 0xe4029803d0186 0x1cec07f87230e6e) (w 0x1cba01ec497003a 0x2ef4029c75702ca 0x344406820880d3 0xf424b805300d2))))))))) (q (q (q (q (q (q (q (q (w 0xaa2029c0290046 0x13343d580e30422 0x5dc37740698592 0x1b643ab823b00d2) (w 0x9f461f81be80db 0x24c36c800900da 0x1c0c34884970e5e 0x24c0a281710186)) (q (w 0x1cbc0b5807d00a6 0xa4011803d092e 0xf424b80930302 0x1b602980290046) (w 0x1440ff841d1249 0xf40368577092e 0x1f601180290016 0x7fc12a815b1249))) (q (q (w 0x15dc029849700fa 0xa4011803d00da 0x1f653881fe80a7 0x38c10c84ef006d) (w 0x1f414481ff180a 0xf40368577092e 0x14c01c800b0046 0x11406040238052)) (q (w 0xa601186490ca2 0xde0b583250ca9 0x164201ecab90265 0x159432a803d04fa) (w 0x196c2bb800b12c6 0x195201ec0230c9e 0x67c01e802703f2 0x125c3268037019a)))) (q (q (q (w 0x196c2bb800b0052 0x10b2014c0230c9e 0x5ac32a403d865e 0x67c01b8498808b) (w 0xa401c864f0016 0x193a01bc0230756 0x8c01480390346 0xb64132864680a7)) (q (w 0x53c0b48a110586 0x2d8431f8053124e 0x193424b86510c82 0x8c0058029006e) (w 0x125c1ec864c8053 0x196c2bb80c10ca2 0xa401186570c9e 0x125c1ec82aa806f))) (q (q (w 0x196c2bb8037015e 0x8c01486570c9e 0x1b6011816680a7 0x195c0368c450711) (w 0x53c02980230052 0xa5c2cd4023806e 0x1c2c00e84f508a2 0xa40c283368053)) (q (w 0x97201bc3ab0932 0x43988b610bc6 0x2c01b8723092e 0x3fc00e80fd0046) (w 0x19b201bc1ff0afa 0x12645b0800102ee 0x8c00580b50e62 0xdc38580ff003a))))) (q (q (q (q (w 0x1b605c802280a7 0x9a4033407d806e 0xc2057c5850d9e 0x1f405780b58042) (w 0x7fc02980370b0a 0x14e0fe86ce806f 0x1f6005893d01fd 0x2052057c0d102a1)) (q (w 0x30e2d580e3018a 0x1f6011807d0171 0x61a062c0e90df1 0x166411581bd0502) (w 0x10b41f980e102ba 0x8c06485ab0016 0x24f406880c501a7 0x2c01b80ff00fa))) (q (q (w 0x24946338382818b 0x24ba06ac027171a 0x31424b80d501a6 0x24f406880230192) (w 0x2c01b80ff00fa 0x28d41a681f680fb 0x1ea2062c023052e 0x38c0e6852f179e)) (q (w 0x1fcc14b87350a66 0x8c005893d0002 0xdc06281b90932 0x2b2c13b400180fa) (w 0x2ce40718297161a 0x8dc06281b9034a 0xdc00084970046 0xe345e0400180fa)))) (q (q (q (w 0x2bc00e40c5971a 0x125c0e840018002 0x2c5058240815f 0x1b45ee801d0046) (w 0x403e80370b56 0x51c1d982408003 0x12b445b83a7013a 0x144441781e709ea)) (q (w 0x14401382b31342 0x33402d819e806f 0x1a1c011800b0d7a 0x1b62ba81fe80b7) (w 0x16a03ec4970525 0x202417d805b8002 0x2c03e805b0002 0x2e4095405b8002))) (q (q (w 0x95402d80010046 0x1a1202dc05b0002 0x1f600e868b02d6 0x16c24b80c10d11) (w 0x34403640018002 0x4025800b0d7a 0x93c252836680b7 0xc14045815d0b32)) (q (w 0x10b41f9824101c2 0x324048819f0b0a 0x8c025800b0272 0x16c000806d8032) (w 0x6600c800080b7 0x125c092881d08a1 0x894474408b815e 0x43c155853501c6)))))) (q (q (q (q (q (w 0x16c00c8051092e 0x6202dc0010046 0x16c000804b004a 0x6601c82fe8003) (w 0x401c80c100a5 0x6600c8000804b 0x8436589d50cc1 0x743dd85850112)) (q (w 0xa84182898e80a7 0x14c0ff405b85c2 0x401c8497004e 0xe40a680250032) (w 0xb40d740198002 0xd740898abd0a26 0x3145e08bd7053e 0x8c1508039050a))) (q (q (w 0x23a012c0010932 0x18da016c0010072 0x14cc345873f1332 0xc243f5822701c6) (w 0xa845bb82c101ca 0x8c00582e10192 0xb40008019004a 0x13d42288bc0804b)) (q (w 0x9400c882f015e 0x401182a10046 0x38c0398c4480a7 0x2bc02980739672) (w 0x125c00c80010046 0x9c1a04053804a 0x22403981a48113 0x94028849700a6)))) (q (q (q (w 0x401185870032 0x53c05480008033 0x2240ff40258032 0x2442c2858700a7) (w 0x401c801d0032 0x94016849700a2 0x62c12d40738046 0xc2c1f982dd122a)) (q (w 0x16140a782a100b6 0x8c016801d0122 0xe4039807d02b2 0x6401284970002) (w 0x406086508003 0x660008023011a 0x195c32580b30045 0x193c4b1865502ca))) (q (q (w 0x6400584970c9a 0x319c034400b8002 0x192c2c280670c8a 0x125c32686410c9e) (w 0x64013865709a2 0x7fc00086490016 0x2c01386570a5a 0x400c84970c9a)) (q (w 0x193c022800b00da 0x400c84970c9a 0x19540058052804b 0xe4322858502d6) (w 0x14424b864d004a 0x161c000864f0032 0xc3c0ff40018046 0x4003829d0352))))) (q (q (q (q (w 0x29ba005c2ff002e 0x6600080ff0632 0x2064011c1c508c9 0x9600080070352) (w 0x203c07f83530d79 0xf0c55d8465019a 0x206401281850536 0x9600080070352)) (q (w 0x741a985dd0d85 0x1b3406e803c805b 0x1f8c031403d81ba 0x4003802d039a) (w 0x11624c8025003a 0x43408f804d08d5 0x19dc23b89a2809b 0x18c4cb804d01d6))) (q (q (w 0x1c21e83f90e42 0xb4493801d0002 0x1c02281851836 0x9624c80250002) (w 0x6a440c80230001 0x61461a85c8808b 0x1c0d482cd008a 0x26c23540458002)) (q (w 0x10ec1fc811d0e9a 0x1b62026c291087a 0x177414840538fc6 0x13fc29b804d00a6) (w 0x1344000800703de 0x9402282910756 0x932026c00b0932 0x1f0c06e822f07f2)))) (q (q (q (w 0x61449380538522 0x9402285ab009a 0x14a012c00b0932 0x11614887c30b3e) (w 0x4003870f0045 0x11940e580f48047 0x17241e18211100e 0x6a401181850536)) (q (w 0x8e3878001000e 0x9b437280450d79 0x1b3c06e8001000e 0xb5404340458e62) (w 0x40038a030cde 0x13639883f90e1e 0x13437280530d79 0x37402281851836))) (q (q (w 0x1be401186cf0f8a 0x400380250e62 0x8e24c800b0b56 0x441783a51451) (w 0x11624c8023004b 0xfe42aa84b90499 0x28a2026c22f01ba 0x14e0c284f501b6)) (q (w 0x8c023801d008a 0x3aa011c001000e 0x264c3444045823e 0x16e0118687008f) (w 0x16a033c29d0479 0x16c0298499004a 0x2d5a011c0230d0e 0x400380590c0e))))))) (q (q (q (q (q (q (w 0x14e01187f702de 0x1264198804d0741 0x400380531302 0x1fdc025800b0b56) (w 0x1eb406c404d8046 0x14e0008007027e 0x14c4c0822f0499 0x306c1d083f901ba)) (q (w 0x61429688590662 0x4003804d0d1a 0x5bc025800b0b56 0x136011812f0fee) (w 0x1b8c49f83bb0bc1 0x1fc11283e1027e 0x1fdc029c001000e 0x126401280230932))) (q (q (w 0x28402e81d6804b 0x8941f0807f0416 0x19fc04c8025101a 0x53c0b787f7009a) (w 0x4003800b0046 0x6600c801c8017 0x17ca011c4650001 0x4012ca270546)) (q (w 0x1661a98926809b 0x16e00086df08c9 0x11dc11c89610be9 0xfe402d800104fe) (w 0x1c3c232405b8032 0x6e424c852f00b6 0x16e00080070016 0x1a42016c02d0cf9)))) (q (q (q (w 0xb4493843d0efa 0x6e424c852f0032 0x16c00080070016 0xc740218520805b) (w 0x1194006c00d0026 0x6e424c852f0027 0x16e00080070016 0x14bc00680250059)) (q (w 0x2c0dc84991392 0x30da012c001000e 0xfe4423822f09ae 0x1a2439f86e50d9e) (w 0x14bc00c80fd004a 0x1c00581b90932 0x1fc2012c05b0002 0x10cc1c8803d0f26))) (q (q (w 0x7c03180c7020e 0x12ec086839d08c6 0x2ec50d813d0ede 0x2c3c3cb8af70782) (w 0x6402d8025039a 0x14bc00680fd1392 0x6e400080070932 0x3f407640198016)) (q (w 0x9600582fa803f 0x94440877d0fbd 0xb607f80190016 0x3fc016836d0325) (w 0x7fa016c0190016 0x72c031403d8fe6 0x10c47e405b8c1e 0x10f402d894b164a))))) (q (q (q (q (w 0x453780df0866 0x19453780cd0d7a 0x1c07e801f007a 0xdb40ff401f8002) (w 0x2c07e802d003e 0x14ac3ab401f8032 0x14ac36a403d8ea6 0x10e440846f01ba)) (q (w 0xf423b814b08d5 0xdb40168433087a 0x2c012801907f2 0x10c35e801f003a) (w 0x2c00f801d004a 0x3c0eb40198032 0x449f83e103d6 0x27240268052801f))) (q (q (w 0x4bc2988859003f 0x6e4012802b10ba 0x45a015c0190016 0xac0aa80250a56) (w 0x2002015c0190016 0x1fdc012836d003e 0x6e400c802b0e1e 0x19c093400b8016)) (q (w 0x64c00080ff03fe 0xa409386188033 0x2c34384970e46 0x660c9801901c6) (w 0x2c3411b888f14f1 0x6417d401f892e 0x125c19b80168033 0xbec00c81850016)))) (q (q (q (w 0x9f41188410802f 0x5e00b82fe8033 0x961128c290045 0xfb416f8a8705e9) (w 0x28a2014c001044a 0x6dc07f402b88b6 0x5c0058497003a 0x26242f68274805b)) (q (w 0x125c00081a9052a 0x2c00480170b56 0x19ac0908a3c807b 0x38c06185351406) (w 0xfe400b8497007a 0xf60058009005a 0xfe42d588b90725 0x2d5c1d782708087))) (q (q (w 0x38c1fc86ef076e 0x8401f88b90a6a 0x16ac00584b90086 0x5c01e802d07f2) (w 0x84c2ee8660809b 0x17f43f8847d08fe 0x10c08a84c9097a 0x1bba021c3f90726)) (q (w 0x206a02dc5ab02f2 0xa431481b11492 0x1b6c36f822d0bfe 0x65c2a785a1097a) (w 0x8402d856506aa 0x125c02681830086 0xb41fc85ab0016 0x38c01e84ff09a2)))))) (q (q (q (q (q (w 0x401580170a6a 0xad409640438016 0x10c05e84ef09ea 0xf400b800b092e) (w 0x125c0048988807b 0x29c4141876a8087 0x6b42b284ef0086 0x301449289f501c6)) (q (w 0x125c01e8185015e 0x4a01ec0170016 0xb243d582111852 0x6e4000801f10ee) (w 0x69459c80e3125e 0x2c24b8017007a 0x7e01086608027 0x86164876d109a))) (q (q (w 0x158c501840d003d 0x8426d82a31876 0x4c0c18877023a 0x2ce40d2892f01c6) (w 0x41fc803d0372 0xb400b800b092e 0x122c24680d68027 0x23ac02481290082)) (q (w 0x1f4c1278225100e 0x137c56087ef039e 0x414a823908ca 0x65402183210352) (w 0x7e005801303de 0x149c1bd805f0751 0x2a1c11c82f5002a 0x257405e80ad09ee)))) (q (q (q (w 0x7c07185350e0e 0x5c24b80510002 0x7e00580090026 0x614602804301c5) (w 0x5c0058497003e 0x1c540128636803f 0x1c1c012895c8043 0x38c0af80210a62)) (q (w 0x6e459c81a5125e 0x5c0058497003e 0xa4314401f8026 0x13c2a340218276) (w 0x153a012c49700a2 0x94112863d0436 0xc8425c803f0042 0x7c04880170b56))) (q (q (w 0x4015802d07f2 0x96009815f0016 0xf615781fb0275 0xa431e821b0819) (w 0xac01e815f0042 0x4c00f80910002 0x32010c00b005a 0x940c180210022)) (q (w 0x275a006c00b092e 0xb41fc80170b56 0xac40848b8e8023 0x440c186db00de) (w 0xb400687030aca 0x4c015801f0122 0x3600584970002 0x1cbc1738a8710d9))))) (q (q (q (q (w 0x2f4056802b09ee 0x14400085350e0e 0x53c00b800b092e 0x4c00f809101ba) (w 0x15940524011805a 0x2bc49289f5035a 0x125c00880e3001a 0x24400b85ab0016)) (q (w 0xb41fc8013003e 0x60c5108876801b 0x2ce40d2892f01c6 0x2c24b800d0372) (w 0x4c00f8091002e 0x16ac4eb8042801b 0x22c430802d07f2 0x1a1429a80e30d06))) (q (q (w 0x2c24b800d1012 0x27840654011802e 0x4433d80190d06 0x203433f88090002) (w 0x38c341808b0d22 0x125c00686850a6a 0x46a008c0170016 0x2b041ba8bb70082)) (q (w 0x73c5cf84df041e 0x11940d482951576 0x4e0a786830002 0x118c107801b0201) (w 0x286c06389370356 0x1ddc017818315ee 0x4c04885a10cfa 0x1a440718011029e)))) (q (q (q (w 0x2034342808b0a6a 0x3440486830cfe 0x2c24b8017005a 0x624622400b8002) (w 0x1fc400e400d8002 0x277c08a8039107e 0xf4c008c00b0002 0x2c006800b0002)) (q (w 0xad443486e08027 0xac4ef82bb0cd6 0x38c01c801d0afa 0x4c003800b0b9a) (w 0x2c1f289ff0002 0x1fe200bc0010026 0x88c1748b2900ae 0x2a00cc001000e))) (q (q (w 0x44000800707a6 0x15f4009806a8023 0x5c0058039003a 0x1972008c011092e) (w 0x1a244ef867d0f2a 0x440058039003a 0x25434440138002 0x5e00080110016)) (q (w 0x197403c8b9d0d21 0xe400e868913be 0xa9c00080070022 0x4e00b800b0026) (w 0x42b181c110c1 0x5e00980110016 0x2c01c84130cf5 0x19f200bc0170022)))))))) (q (q (q (q (q (q (w 0x4c0c4801713fe 0x2e000800b0022 0x4600580710001 0x415180c91719) (w 0x4400340138016 0x16437240178002 0x1be41b587028037 0xf1200fc0ff136e)) (q (w 0x6c00f83350a7a 0xdf40e78c2b0422 0x33425f81370102 0xd7c19f87730bb6) (w 0x1c00582950472 0x126400b87830002 0x5200bc00b0172 0x272460d88af019e))) (q (q (w 0x2c0bd81e50a5e 0x26140058322802b 0x1f1461f401f81fe 0x5c00d801f0df2) (w 0x454782ce8037 0x86372801f8016 0x71a012c0130035 0x80c1e2833511de)) (q (w 0x149c44585450422 0x42c25f8c5106f2 0x3242198455144e 0x3fc0008007059e) (w 0x94010800b0476 0x5e24c80170036 0x40038053001d 0x27c0a78499001f)))) (q (q (q (w 0x1fdc08c812f0016 0x4c00dc0170002 0xf6c11282ec8043 0xb3c06484550216) (w 0x9600580010172 0x1fdc097801b0042 0x12640008007002e 0x5c02380fe802f)) (q (w 0x1fdc08c800e8037 0x400d814f013e 0x5c341800b0932 0x1a2200dc013001f) (w 0x7e0078017003e 0x7c3fb801b0049 0x1c00b8683001e 0x99a007c4990002))) (q (q (w 0x274400a8b29154a 0x2c11d80010446 0x3c24c8001000e 0x20c428a8266802f) (w 0x88c4e880190a36 0xe400080070016 0xbb200bc00f002e 0x1fac072826707aa)) (q (w 0x5c1528223050a 0x126400780390476 0x3e00080070016 0x19dc3ab82d302c1) (w 0x3cc00e843d0d22 0x25c0194017907e 0x117c0828107031e 0x85c081888b0792))))) (q (q (q (q (w 0xa3404280b10156 0x54188807b0022 0x2c24c800f0476 0x127a00cc001000e) (w 0x27c0088015002e 0x126441f823b014e 0x5600080070016 0x158c236830105e1)) (q (w 0xda41c0805502ba 0x13ac29f84ef078a 0xd0c0418a330356 0x3dc437826f021a) (w 0x11416d832102f6 0x743c382e500f6 0x126400a800f0022 0x4c00080070016))) (q (q (w 0x11454c82ce802b 0x5e00580010482 0xec0918a6f0291 0x1e3c53c815d016e) (w 0x4172807b097e 0x400384990016 0x7e00a801b801e 0xb9403d82db03c5)) (q (w 0x5400f80218016 0x560008007001e 0x4c00c817f0e89 0xbf400886cf0df2) (w 0x5400080070932 0x8943fb81de8027 0x9bc3e28a330422 0x1c3c37c82db002e)))) (q (q (q (w 0x3c00584990022 0x4c00a8001000e 0x3a00ac01b0027 0x5400080070042) (w 0xf4c00340138026 0x1e009800f0002 0x3e11280770045 0xe0c49289e113e9)) (q (w 0x125c00880b501e6 0x4e0058007004e 0x5cc2ea84cd0ead 0x134407f84970aee) (w 0xf3c0058007004e 0x2c0138c0504c2 0x4c0718007092e 0x38c24b8c050922))) (q (q (w 0x2c00380270026 0x543c383ce802b 0x125c00980e3180a 0x2c003802701fe) (w 0x560b880b48027 0x2c009845b0565 0x7fa009c0070002 0x151a002c013000a)) (q (w 0xa540638b75186a 0x144002892f10ee 0x4018817d092e 0x6600580070026) (w 0x24bc43b89e109b5 0x2c00c80b5000a 0x160098007092e 0x2c00283b10001)))))) (q (q (q (q (w 0xe41d14005800e 0x140ff80070002 0x30140138b388027 0x125c005800d01c6) (w 0x14009800d800e 0x6ec1908176800b 0x26003800b0012 0x1400480150039)) (q (w 0xb8c00580070062 0x4e00280070002 0x16441f9856302a5 0xa0c25b8433085a) (w 0xdc11d89f5150e 0x16ac02880270792 0x374000817d02ae 0x140188009016a))) (q (q (w 0x125c00980bf001a 0x38a00cc00b000e 0xc400c8b390042 0x125c0058013001a) (w 0x6fa009c005000e 0x2c12a8005054e 0x1c00984970d0e 0x1c000800505c6)) (q (w 0x12c0058014800b 0x1d5a009c007000a 0x2c2bb85d50006 0x38c03a80050096) (w 0x9c13084d103fe 0x4c008800b000e 0xc0b982988007 0x39a001c007092e)))) (w 0x66c14e84b70342 0x4c001845b0262 0x1c028800b0002 0x1c005029e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,1040437079522000927),(2,32),(3,224),(4,12550856861),(5,115),(6,1581167),(7,1058452577342316689),(8,15503646895),(10,8301899624360962801751),(11,16711639197),(16,126456387985565),(19,129208120254578),(24,123707944304754),(28,1581239),(34,12550643859),(37,704545),(40,1843409),(72,12214255649),(73,9150598483733847621743),(81,283147166870674634071845506761082805559410),(90,1013415481489375286),(112,14094377074),(113,1425454),(123,102814874550386),(125,4462667441652123926058495919726737),(144,7600900817820719300686),(161,70730683491798886151364641),(171,8301899627109741879360),(177,128656686301295),(210,128658297176175),(255,966766),(285,1597554),(298,113257348980766),(300,124255217016946),(374,8486524705383231389871),(378,8302025737250526142609),(387,134155587002482),(409,16644882542),(472,136904298406002),(484,128658364301513),(491,9150512907648506642489),(584,16643899422),(1109,1103448437078949944),(1114,1117022465396703432),(1144,1013429226861772953),(1170,1053955575388168256),(1173,8634116660276856479889),(1175,1035941176878686272),(1198,927847086018904097),(1277,7158129430352400441490),(1338,62870636662092568835793031),(1347,1013431425616593053),(1405,14832787602),(1428,1053944579198673062),(1436,126457662529583),(1462,7969822190145430036616),(1538,128656685785135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088077 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x23c402885271169 0x1c22c800b0476 0xc19940138002 0x6600583b08007) (w 0xe0018001000e 0x6940af800f0c6d 0x14c40718011125e 0x125c00180050a6a)) (q (w 0x4600580070476 0x2c013892b02c5 0x38a00dc007092e 0x6c59c81a5001e) (w 0x1411d801112ba 0x1c24b800b0006 0x81c12c89fa801f 0x2ca407d80a109c2))) (q (q (w 0xbd411280610a8e 0x2a1c0a18011896e 0x401383c9124a 0xc4002814f00a2) (w 0x14b400384970016 0xc1a00dc53501c6 0x151c17684ef1156 0x18dc00ec4b7044a)) (q (w 0x6940af82830026 0x14c4071801b125e 0x140a780510a6a 0x3c11d80b50b56) (w 0xc24b800b0126 0x44071401b800e 0x9c1e48c05150e 0x140a780510002)))) (q (q (q (w 0x4600384970016 0x69407180130039 0xf5c4ae80111672 0x53c02880930036) (w 0xc2d58031000a 0x3c11d8007092e 0x2c00083b10016 0x2400a4003800e)) (q (w 0x1c00580310006 0x382004c0050096 0xd40228b6d15f6 0x400984b7150e) (w 0x8ec002814f00a2 0x28a007c00b000e 0x9c0a1822505b6 0x140a780510002))) (q (q (w 0x38c29680070016 0x2c11d80210a6a 0x482008c53501c6 0x38c07b822514ea) (w 0x53c0288001180a 0x1c24b800b000a 0x4c013800e8027 0x257400b80070016)) (q (w 0xc00481570022 0x1c0188005092e 0x95424840038016 0x1c00184970016) (w 0x600380010032 0x2442c2800d03fd 0x1402580010072 0x0))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h45 h62 h64 h79 h90 h95 h107 h109 h119 h120 h123 h125 h126 h128 h143
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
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
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2088077 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1156,(R (R Z2112 u107 107) u109 109),Z3794⟩,⟨Z342,Z1400,(R u62 Z2341 62),(R Z3967 u79 79)⟩,⟨Z612,Z1644,Z2701,Z4076⟩,⟨Z818,(R Z1903 u109 109),(R u63 Z3035 63),Z818⟩⟩,⟨⟨(R u65 Z118 65),Z1216,(R u98 Z2163 98),(R Z3897 u79 79)⟩,⟨Z403,(R u90 Z1433 90),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4005⟩,⟨Z652,(R u98 (R u65 Z1695 65) 98),(R (R Z2752 u119 119) u125 125),Z4100⟩,⟨Z934,(R u98 Z1944 98),(R u62 Z3197 62),Z934⟩⟩,⟨⟨(R u65 Z221 65),(R u90 Z1271 90),Z2231,(R Z3919 u79 79)⟩,⟨(R (R Z484 u2 2) u26 26),(R (R Z1499 u95 95) u125 125),Z2525,Z4032⟩,⟨Z718,Z1782,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4136⟩,⟨Z1025,(R u111 Z1999 111),Z3488,Z1025⟩⟩,⟨⟨Z288,Z1341,(R Z2271 u107 107),Z3944⟩,⟨Z546,(R u63 Z1557 63),Z2624,Z4053⟩,⟨Z786,(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z786⟩,⟨(R u18 Z1083 18),(R u120 Z2047 120),Z3635,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3817⟩,⟨(R Z352 u79 79),Z1404,(R u62 Z2345 62),(R Z3972 u79 79)⟩,⟨Z616,(R (R Z1654 u95 95) u128 128),(R (R Z2721 u61 61) u181 181),(R Z4081 u107 107)⟩,⟨Z822,(R u34 Z1912 34),Z3075,Z822⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1229 u84 84) u86 86),(R (R Z2191 u47 47) u171 171),Z3902⟩,⟨(R u1 Z426 1),Z1452,(R u111 Z2465 111),Z4017⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1731 98),(R (R (R Z2804 u86 86) u114 114) u126 126),Z4108⟩,⟨Z961,Z1955,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z961⟩⟩,⟨⟨(R u65 Z231 65),Z1280,Z2236,Z3925⟩,⟨Z498,(R u62 Z1504 62),(R u34 (R u18 Z2551 18) 34),Z4037⟩,⟨Z722,Z1799,Z2912,Z4143⟩,⟨Z1046,Z2013,Z3495,Z1046⟩⟩,⟨⟨Z302,(R Z1364 u155 155),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3948⟩,⟨(R (R Z563 u79 79) u107 107),(R u63 Z1566 63),(R (R Z2642 u119 119) u123 123),Z4059⟩,⟨Z790,Z1852,Z2994,Z790⟩,⟨(R u18 Z1093 18),(R u120 Z2054 120),Z3642,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1182,(R u34 Z2137 34),Z3847⟩,⟨Z382,(R Z1418 u26 26),(R (R Z2378 u109 109) u126 126),(R Z3979 u79 79)⟩,⟨(R u45 Z622 45),Z1659,(R (R Z2726 u61 61) u181 181),Z4089⟩,⟨(R Z828 u79 79),(R u34 Z1923 34),(R (R Z3094 u64 64) u188 188),(R Z828 u79 79)⟩⟩,⟨⟨Z161,Z1254,(R (R Z2196 u47 47) u171 171),Z3906⟩,⟨(R u65 Z446 65),(R (R Z1473 u61 61) u157 157),Z2474,Z4021⟩,⟨(R Z697 u142 142),(R u98 Z1739 98),(R u63 Z2823 63),(R Z4115 u107 107)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z1979 u47 47) u167 167),(R (R (R u63 (R (R Z3247 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1323 82) 90),Z2261,Z3931⟩,⟨Z519,(R u62 Z1515 62),Z2594,Z4042⟩,⟨Z778,(R u34 Z1810 34),(R (R Z2934 u61 61) u185 185),Z4155⟩,⟨Z1069,Z2029,Z3546,Z1069⟩⟩,⟨⟨Z310,Z1375,Z2329,Z3955⟩,⟨(R Z588 u140 140),(R u63 Z1572 63),(R Z2670 u56 56),Z4065⟩,⟨Z794,(R u45 Z1866 45),(R (R Z3012 u114 114) u126 126),Z794⟩,⟨Z1133,Z2059,Z3690,Z1133⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1190,(R u98 Z2152 98),Z3866⟩,⟨Z398,Z1426,(R u111 (R (R (R Z2430 u79 79) u107 107) u109 109) 111),Z3987⟩,⟨(R u45 Z631 45),(R u34 (R u1 Z1669 1) 34),Z2745,Z4094⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 Z1264 90),Z2227,Z3913⟩,⟨(R u65 Z452 65),(R Z1494 u95 95),Z2488,Z4026⟩,⟨Z704,Z1763,(R u120 Z2897 120),(R Z4121 u107 107)⟩,⟨(R u18 Z981 18),(R u111 Z1986 111),Z3327,(R u18 Z981 18)⟩⟩,⟨⟨Z262,(R u90 (R u82 Z1331 82) 90),Z2267,Z3937⟩,⟨Z529,Z1529,Z2613,Z4048⟩,⟨Z782,(R u98 Z1828 98),Z2947,Z4165⟩,⟨(R Z1075 u81 81),(R u120 Z2043 120),Z3582,(R Z1075 u81 81)⟩⟩,⟨⟨Z330,(R (R Z1392 u95 95) u123 123),(R u45 Z2333 45),(R Z3963 u79 79)⟩,⟨Z598,(R (R Z1629 u64 64) u160 160),Z2681,Z4070⟩,⟨Z814,Z1881,(R u63 Z3025 63),Z814⟩,⟨(R Z1151 u151 151),(R u45 Z2076 45),Z3756,(R Z1151 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1158,(R (R Z2116 u107 107) u109 109),Z3800⟩,⟨Z345,Z1401,Z2342,(R Z3968 u79 79)⟩,⟨Z613,Z1646,Z2703,Z4077⟩,⟨Z819,Z1905,(R u63 Z3036 63),Z819⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1217 120),Z2166,Z3898⟩,⟨Z404,(R u90 Z1436 90),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4007⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1719 34),Z2753,(R Z4103 u107 107)⟩,⟨Z935,(R u98 Z1948 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z935⟩⟩,⟨⟨(R u65 Z225 65),Z1273,Z2232,Z3922⟩,⟨Z486,Z1500,(R (R Z2537 u81 81) u114 114),Z4034⟩,⟨Z719,Z1791,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4138⟩,⟨Z1032,(R u111 Z2002 111),Z3489,Z1032⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1350,(R Z2272 u107 107),Z3945⟩,⟨(R Z559 u79 79),(R u63 Z1560 63),Z2630,(R Z4054 u107 107)⟩,⟨Z787,(R u98 Z1839 98),Z2965,Z787⟩,⟨(R u18 Z1087 18),(R u120 Z2051 120),Z3637,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3818⟩,⟨Z353,Z1411,Z2368,(R Z3975 u79 79)⟩,⟨Z617,(R (R Z1655 u95 95) u128 128),(R (R Z2722 u61 61) u181 181),(R Z4082 u107 107)⟩,⟨Z823,(R u34 Z1916 34),Z3087,Z823⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R (R Z2192 u47 47) u171 171),Z3903⟩,⟨(R u65 Z437 65),(R (R Z1469 u61 61) u157 157),(R u111 Z2466 111),Z4018⟩,⟨Z671,(R u98 Z1732 98),(R u63 Z2817 63),Z4109⟩,⟨Z962,Z1958,(R u63 Z3241 63),Z962⟩⟩,⟨⟨(R u65 Z232 65),(R u90 (R u82 Z1316 82) 90),Z2240,Z3927⟩,⟨(R u90 Z504 90),(R u62 Z1509 62),(R u34 (R u18 Z2557 18) 34),Z4038⟩,⟨Z723,(R u34 Z1800 34),Z2922,Z4147⟩,⟨Z1063,Z2016,Z3496,Z1063⟩⟩,⟨⟨Z305,(R Z1366 u155 155),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3949⟩,⟨(R (R Z564 u79 79) u107 107),(R u63 Z1568 63),(R (R Z2645 u119 119) u123 123),Z4060⟩,⟨Z791,(R u45 Z1854 45),(R u90 Z2995 90),Z791⟩,⟨(R u18 Z1094 18),Z2055,Z3644,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1184,(R u98 Z2145 98),Z3848⟩,⟨Z388,(R u90 Z1421 90),(R (R Z2379 u109 109) u126 126),Z3981⟩,⟨(R u45 Z625 45),(R u34 (R u1 Z1663 1) 34),Z2732,Z4091⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1924 34),(R (R Z3096 u64 64) u188 188),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z172,(R Z1259 u26 26),Z2223,(R Z3907 u107 107)⟩,⟨(R u65 Z447 65),Z1478,Z2476,Z4022⟩,⟨Z698,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z2824 63),(R Z4116 u107 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z1982 u47 47) u167 167),Z3317,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 (R u82 Z1325 82) 90),Z2262,Z3932⟩,⟨Z522,(R u62 Z1516 62),Z2600,Z4044⟩,⟨Z779,(R u34 Z1814 34),(R (R Z2935 u61 61) u185 185),Z4156⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2034 u56 56),Z3553,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z317,Z1381,(R u45 Z2330 45),Z3956⟩,⟨(R Z590 u140 140),(R u63 Z1573 63),(R Z2673 u56 56),Z4066⟩,⟨Z795,(R u45 Z1867 45),(R u63 Z3019 63),Z795⟩,⟨Z1136,Z2064,Z3691,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1196,(R u98 Z2154 98),Z3868⟩,⟨Z399,Z1427,Z2435,Z3993⟩,⟨Z632,(R u98 (R u65 Z1689 65) 98),(R (R Z2747 u119 119) u125 125),Z4097⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1938 98),(R (R Z3122 u123 123) u128 128),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩⟩,⟨⟨Z194,(R u90 Z1265 90),Z2228,Z3915⟩,⟨Z459,(R (R Z1495 u95 95) u125 125),Z2499,Z4028⟩,⟨Z706,Z1769,(R u120 Z2898 120),(R Z4122 u107 107)⟩,⟨(R u18 Z984 18),(R u111 Z1989 111),Z3328,(R u18 Z984 18)⟩⟩,⟨⟨(R Z270 u2 2),(R u90 (R u82 Z1332 82) 90),Z2268,Z3938⟩,⟨Z530,(R u90 Z1532 90),(R Z2615 u179 179),Z4050⟩,⟨Z783,(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),Z783⟩,⟨(R u18 Z1077 18),Z2044,Z3613,(R u18 Z1077 18)⟩⟩,⟨⟨Z332,(R (R Z1393 u95 95) u123 123),(R u62 (R u45 Z2335 45) 62),(R Z3964 u79 79)⟩,⟨Z606,(R (R Z1630 u64 64) u160 160),(R u120 Z2690 120),Z4071⟩,⟨Z815,Z1888,(R u63 Z3029 63),Z815⟩,⟨(R Z1153 u151 151),(R u45 Z2077 45),Z3765,(R Z1153 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1161,Z2117,Z3813⟩,⟨(R Z347 u79 79),Z1402,(R u62 Z2343 62),(R Z3969 u79 79)⟩,⟨Z614,Z1649,Z2704,Z4079⟩,⟨Z820,(R u34 Z1906 34),(R u63 Z3037 63),Z820⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1218 120),Z2173,Z3900⟩,⟨Z405,Z1439,(R u111 Z2462 111),Z4011⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 (R Z1729 u2 2) 34),(R Z2776 u56 56),Z4105⟩,⟨Z941,(R u98 Z1949 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z941⟩⟩,⟨⟨(R u65 Z226 65),Z1274,Z2233,Z3923⟩,⟨(R u90 Z495 90),Z1502,(R (R Z2538 u81 81) u114 114),Z4035⟩,⟨Z720,(R Z1794 u107 107),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4139⟩,⟨Z1037,(R Z2007 u119 119),Z3491,Z1037⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1356,(R Z2273 u107 107),Z3946⟩,⟨(R (R Z560 u79 79) u107 107),(R u63 Z1562 63),Z2636,Z4056⟩,⟨Z788,(R u98 Z1840 98),(R u62 Z2966 62),Z788⟩,⟨(R u18 Z1088 18),Z2052,Z3639,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3823⟩,⟨(R Z377 u136 136),Z1412,Z2370,(R Z3976 u79 79)⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),(R (R Z2724 u61 61) u181 181),Z4085⟩,⟨(R Z825 u79 79),(R u34 Z1917 34),(R (R Z3092 u64 64) u188 188),(R Z825 u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1247,(R (R Z2193 u47 47) u171 171),Z3904⟩,⟨(R u65 Z441 65),(R (R Z1470 u61 61) u157 157),(R u111 Z2468 111),Z4019⟩,⟨(R Z694 u142 142),(R u98 Z1735 98),(R u63 Z2820 63),Z4111⟩,⟨Z963,Z1961,(R u63 Z3243 63),Z963⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1319 82) 90),Z2241,Z3928⟩,⟨Z512,(R u62 Z1510 62),(R u34 (R u18 Z2560 18) 34),(R Z4039 u107 107)⟩,⟨Z735,(R u34 Z1801 34),Z2928,Z4149⟩,⟨Z1064,Z2020,Z3500,Z1064⟩⟩,⟨⟨Z308,(R Z1367 u155 155),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R Z3950 u107 107)⟩,⟨Z565,(R u63 Z1569 63),(R (R Z2646 u119 119) u123 123),Z4062⟩,⟨Z792,(R u45 Z1860 45),(R u90 Z3001 90),Z792⟩,⟨(R u18 Z1095 18),(R u120 Z2056 120),Z3661,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1187,(R u98 Z2148 98),Z3849⟩,⟨Z391,(R u90 Z1423 90),(R (R Z2380 u109 109) u126 126),Z3983⟩,⟨(R u45 Z628 45),(R u34 (R u1 Z1666 1) 34),Z2733,Z4092⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z185,(R Z1260 u26 26),Z2224,Z3909⟩,⟨(R u65 Z449 65),Z1479,Z2479,(R Z4023 u107 107)⟩,⟨Z700,Z1746,(R u63 Z2826 63),(R Z4118 u107 107)⟩,⟨(R u18 Z971 18),(R (R Z1983 u47 47) u167 167),Z3318,(R u18 Z971 18)⟩⟩,⟨⟨Z244,(R u90 (R u82 Z1328 82) 90),Z2265,Z3934⟩,⟨Z524,(R u62 Z1520 62),Z2604,Z4045⟩,⟨Z780,(R u98 Z1826 98),(R (R Z2938 u61 61) u185 185),Z4159⟩,⟨(R (R Z1072 u81 81) u86 86),(R u120 Z2040 120),Z3559,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z320,(R (R Z1389 u95 95) u123 123),(R u45 Z2331 45),Z3958⟩,⟨Z592,Z1606,(R u120 Z2678 120),Z4067⟩,⟨Z796,(R u45 Z1872 45),(R u63 Z3023 63),Z796⟩,⟨Z1142,(R u45 Z2065 45),Z3694,Z1142⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1199,(R u98 Z2157 98),Z3895⟩,⟨Z401,Z1430,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3995 u107 107)⟩,⟨(R u45 Z634 45),(R u98 (R u65 Z1692 65) 98),(R (R Z2748 u119 119) u125 125),Z4098⟩,⟨Z917,(R u98 Z1942 98),(R Z3123 u128 128),Z917⟩⟩,⟨⟨(R u1 Z200 1),(R u90 Z1267 90),Z2229,Z3916⟩,⟨Z460,(R (R Z1496 u95 95) u125 125),Z2511,Z4029⟩,⟨Z711,Z1778,(R u120 Z2901 120),Z4133⟩,⟨(R u18 Z985 18),(R u111 Z1993 111),Z3380,(R u18 Z985 18)⟩⟩,⟨⟨Z275,(R u90 (R u82 Z1334 82) 90),Z2269,(R Z3940 u79 79)⟩,⟨Z531,(R u90 Z1538 90),(R Z2616 u179 179),Z4051⟩,⟨Z784,(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),Z784⟩,⟨(R u18 Z1081 18),(R u120 Z2045 120),Z3632,(R u18 Z1081 18)⟩⟩,⟨⟨Z333,Z1394,(R u62 (R u45 Z2337 45) 62),(R Z3965 u79 79)⟩,⟨Z609,(R (R Z1631 u64 64) u160 160),(R (R Z2697 u84 84) u114 114),Z4073⟩,⟨Z816,Z1894,(R u63 Z3030 63),Z816⟩,⟨(R Z1154 u151 151),Z2088,Z3773,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,(R u34 Z2119 34),Z3816⟩,⟨(R Z348 u79 79),Z1403,Z2344,(R (R Z3970 u79 79) u107 107)⟩,⟨Z615,(R Z1653 u95 95),Z2710,Z4080⟩,⟨Z821,(R u34 Z1910 34),Z3071,Z821⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1228 120),Z2184,Z3901⟩,⟨Z406,Z1447,(R u111 Z2463 111),Z4013⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1730 98),(R u120 Z2782 120),Z4106⟩,⟨Z960,(R u98 Z1950 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z960⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2235,Z3924⟩,⟨(R u90 Z497 90),Z1503,(R (R Z2539 u81 81) u114 114),Z4036⟩,⟨Z721,(R Z1796 u107 107),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4141⟩,⟨Z1038,Z2011,Z3493,Z1038⟩⟩,⟨⟨Z300,(R Z1363 u155 155),(R Z2274 u107 107),Z3947⟩,⟨(R (R Z561 u79 79) u107 107),(R u63 Z1563 63),(R (R Z2641 u119 119) u123 123),Z4057⟩,⟨Z789,(R u98 Z1841 98),(R Z2989 u26 26),Z789⟩,⟨(R u18 Z1089 18),(R u120 Z2053 120),Z3641,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3824⟩,⟨(R Z378 u136 136),Z1413,(R (R Z2376 u109 109) u126 126),(R Z3978 u79 79)⟩,⟨Z621,(R (R Z1657 u95 95) u128 128),(R (R Z2725 u61 61) u181 181),Z4086⟩,⟨(R Z827 u79 79),(R u34 Z1922 34),(R (R Z3093 u64 64) u188 188),(R Z827 u79 79)⟩⟩,⟨⟨Z139,Z1248,(R (R Z2195 u47 47) u171 171),Z3905⟩,⟨(R u65 Z443 65),(R (R Z1471 u61 61) u157 157),(R u111 Z2470 111),Z4020⟩,⟨(R Z695 u142 142),(R u98 Z1736 98),(R u63 Z2821 63),Z4112⟩,⟨(R (R Z964 u81 81) u84 84),Z1970,(R u63 Z3245 63),(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1322 82) 90),Z2242,(R Z3929 u107 107)⟩,⟨Z518,Z1514,(R u34 (R u18 Z2561 18) 34),Z4041⟩,⟨Z777,(R u34 Z1802 34),(R (R Z2933 u61 61) u185 185),Z4153⟩,⟨Z1065,Z2026,Z3525,Z1065⟩⟩,⟨⟨Z309,Z1370,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3952⟩,⟨Z571,(R u63 Z1571 63),Z2647,Z4063⟩,⟨Z793,(R u45 Z1861 45),(R u90 Z3007 90),Z793⟩,⟨Z1129,(R u120 Z2057 120),Z3670,Z1129⟩⟩⟩,⟨⟨⟨Z88,Z1188,(R u98 Z2151 98),Z3854⟩,⟨Z396,(R u90 Z1424 90),(R u127 (R u111 Z2416 111) 127),Z3985⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),Z2736,Z4093⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 Z1262 90),Z2226,Z3912⟩,⟨(R u65 Z450 65),Z1490,(R Z2487 u128 128),Z4025⟩,⟨Z701,Z1751,(R Z2829 u56 56),(R Z4119 u107 107)⟩,⟨(R u18 Z972 18),(R (R Z1984 u47 47) u167 167),Z3324,(R u18 Z972 18)⟩⟩,⟨⟨Z247,(R u90 (R u82 Z1329 82) 90),Z2266,Z3935⟩,⟨Z525,(R u90 Z1527 90),Z2606,Z4047⟩,⟨Z781,(R u98 Z1827 98),Z2946,Z4160⟩,⟨(R (R Z1074 u81 81) u86 86),Z2041,Z3561,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z329,(R (R Z1390 u95 95) u123 123),(R u62 (R u45 Z2332 45) 62),Z3959⟩,⟨Z597,(R (R Z1628 u64 64) u160 160),(R u120 Z2679 120),(R Z4068 u107 107)⟩,⟨Z797,Z1875,(R u63 Z3024 63),Z797⟩,⟨(R Z1150 u151 151),(R u45 Z2070 45),Z3697,(R Z1150 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1205 u56 56),(R u98 Z2160 98),Z3896⟩,⟨Z402,(R u90 Z1432 90),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3999⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),(R (R Z2750 u119 119) u125 125),Z4099⟩,⟨Z922,(R u98 Z1943 98),(R u62 Z3196 62),Z922⟩⟩,⟨⟨(R u1 Z212 1),(R u90 Z1268 90),Z2230,Z3918⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1497 u95 95) u125 125),Z2513,Z4031⟩,⟨Z713,Z1779,(R u120 Z2904 120),Z4135⟩,⟨Z1023,(R u111 Z1995 111),Z3417,Z1023⟩⟩,⟨⟨Z282,(R u90 Z1337 90),(R Z2270 u107 107),Z3943⟩,⟨Z541,(R (R Z1550 u86 86) u126 126),(R Z2620 u179 179),Z4052⟩,⟨Z785,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z785⟩,⟨(R u18 Z1082 18),Z2046,Z3633,(R u18 Z1082 18)⟩⟩,⟨⟨Z336,Z1399,(R u62 (R u45 Z2339 45) 62),(R Z3966 u79 79)⟩,⟨Z611,Z1643,Z2700,Z4074⟩,⟨Z817,(R Z1900 u109 109),(R u63 Z3031 63),Z817⟩,⟨(R Z1155 u151 151),Z2100,Z3774,(R Z1155 u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
