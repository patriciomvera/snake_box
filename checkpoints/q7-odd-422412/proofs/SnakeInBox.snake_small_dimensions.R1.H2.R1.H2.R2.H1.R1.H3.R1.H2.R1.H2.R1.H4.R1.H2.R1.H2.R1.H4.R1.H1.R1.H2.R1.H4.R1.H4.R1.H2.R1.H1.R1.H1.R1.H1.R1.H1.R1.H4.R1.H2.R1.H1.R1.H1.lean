import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351119769646) (lf 90119) (lf 90119)) (lf 15906218155) (lf 62128917192781) (lf 64329148555315)) (node (lf 114909770817673) (lf 1089971177462849682) (lf 9003002018649834406036) (lf 3227907)) (node (lf 119307280507017) (lf 1414162721943142426) (lf 14832853195) (lf 3260741)) (node (lf 12081004712) (lf 7047159881) (lf 128108608643239) (lf 3473785))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 123709085556881) (lf 8121131123)) (node (lf 10134659219) (lf 16443220149) (lf 118211661586583) (lf 3293467)) (node (lf 10404368996933625331722) (lf 499741) (lf 53332555702301) (lf 3211609)) (node (lf 100617059360903) (lf 50033081278475) (lf 13282196226605859799080) (lf 3539327))) (node (node (node (lf 5033385995) (lf 131956025983066) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 63227757748243) (lf 66528306077753)) (node (lf 117108525670547) (lf 101167352135830) (lf 66526963769417) (lf 3309867)) (node (lf 121506572181645) (lf 1679561) (lf 6376087639) (lf 3424615)) (node (lf 11342766217) (lf 14027432139) (lf 7315480619) (lf 102264782405656))) (node (node (lf 112710479126669) (lf 32439284424723) (lf 1089988771796639890) (lf 1990875)) (node (lf 118207768879239) (lf 101717107974297) (lf 136903762026649) (lf 3359035)) (node (lf 6509830169) (lf 113812943986823) (lf 123709622460577) (lf 3457393)) (node (lf 3959775243) (lf 12322848423588720623686) (lf 62129722695729) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 119858981978166) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 62128917192721) (lf 1666395641519685682)) (node (lf 936836693155217544) (lf 3825639475) (lf 52232775721031) (lf 3416479)) (node (lf 119309428072601) (lf 12550824091) (lf 990912328639266970) (lf 3244363)) (node (lf 30239724199943) (lf 13490512009) (lf 1044962122311188646) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 126457662455886) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 132505178546321) (lf 8121131093)) (node (lf 12013723795) (lf 31339772796967) (lf 118761685827734) (lf 3244321)) (node (lf 120407060603019) (lf 103916332548252) (lf 123709890978005) (lf 3539291)) (node (lf 819750800968704134) (lf 113813212455051) (lf 136904835915977) (lf 95667175669776))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 12470512453668838203410) (lf 1693419988130267192)) (node (lf 117110136348821) (lf 1515577) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 8117414157133615939732) (lf 1630279) (lf 53332690018385) (lf 3211625)) (node (lf 15637815465) (lf 14832771277) (lf 199018181902378) (lf 123155503644696))) (node (node (lf 918828891648401546) (lf 11289668611578937106450) (lf 7852466261) (lf 7852630109)) (node (lf 819738705199775878) (lf 136901614297241) (lf 136903761928345) (lf 3522875)) (node (lf 123705863938201) (lf 118211393151111) (lf 123709555343520) (lf 3391859)) (node (lf 102815948431499) (lf 114363102478534) (lf 1657386792527921200) (lf 1425454)))) (node (node (node (node (lf 188423) (lf 136351656640566) (lf 188423) (lf 188423)) (lf 1433647) (lf 114912858316945) (lf 134706483716307)) (node (lf 7674638256168252833928) (lf 12416622771) (lf 52232641470487) (lf 3547567)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 6510321755) (lf 3244369)) (node (lf 10847144907794660253702) (lf 15638143177) (lf 66528037642343) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 119861129461846) (lf 110511187435657) (lf 110511187435657)) (lf 7583703087) (lf 8855378520966094717072) (lf 136905641320629)) (node (lf 14161436819) (lf 1396146674501730326) (lf 66526426882133) (lf 3227941)) (node (lf 981870491076804746) (lf 4094107681) (lf 121510733389981) (lf 3440993)) (node (lf 3288670247) (lf 119860459298954) (lf 132506789159081) (lf 119856431841296))) (node (node (node (lf 909820593553113227) (lf 133056342933606) (lf 909820593553113227) (lf 909820593553113227)) (lf 1080961229026328744) (lf 120410819158163) (lf 136905641107641)) (node (lf 1237015) (lf 3825655833) (lf 123709622509769) (lf 3309875)) (node (lf 1318945) (lf 47834057990151) (lf 53332287299617) (lf 3391851)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 892973) (lf 136349643374616))) (node (node (lf 5301985291) (lf 133602945179827) (lf 16443416787) (lf 208914994790492)) (node (lf 963870385950048390) (lf 1116994424628740248) (lf 52233044189267) (lf 3440961)) (node (lf 123156108116120) (lf 1035941177416278150) (lf 194621209362531) (lf 3539315)) (node (lf 102266125508746) (lf 1712209) (lf 132506789224625) (lf 1753174)))) (node (node (node (node (lf 4764917767) (lf 123157785346106) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 132506252353743) (lf 16309182643)) (node (lf 5570224147) (lf 12685090997) (lf 12617996332616565440534) (lf 3277079)) (node (lf 50031738724379) (lf 4094124085) (lf 6241869853) (lf 3408215)) (node (lf 127005338443943) (lf 1663051) (lf 66528037642313) (lf 3408255))) (node (node (node (lf 1138699) (lf 133055269191766) (lf 1138699) (lf 1138699)) (lf 3288670225) (lf 63227757764691) (lf 134706416484532)) (node (lf 86321931657363) (lf 101717107859607) (lf 66526426882121) (lf 3211559)) (node (lf 1286173) (lf 175925887434784) (lf 995415378645057692) (lf 3309923)) (node (lf 7046832169) (lf 6241755211) (lf 1080992019110232232) (lf 136349106503696))) (node (node (node (lf 112709673787531) (lf 136355683172466) (lf 112709673787531) (lf 112709673787531)) (lf 1466419) (lf 133605092909203) (lf 136905573990584)) (node (lf 10256632912558071889926) (lf 8120639541) (lf 119311441666201) (lf 3424567)) (node (lf 53328528777233) (lf 12027736546106405347334) (lf 12986944728738332016672) (lf 3285391)) (node (lf 3959791659) (lf 44535523139655) (lf 16108069068) (lf 113260167282716))) (node (node (lf 5436088337) (lf 102816619585683) (lf 14564368533) (lf 3129438)) (node (lf 119307280507029) (lf 32439015923739) (lf 12765570287405265141786) (lf 3547567)) (node (lf 160532187676712) (lf 5973286983) (lf 1612345848116297798) (lf 3375481)) (node (lf 4094042157) (lf 62127843434569) (lf 132506990543024) (lf 1966192))))) (node (node (node (node (node (lf 155659) (lf 102266795671606) (lf 155659) (lf 155659)) (lf 12685025453) (lf 53331750395921) (lf 64329148424243)) (node (lf 114910844559497) (lf 1089973376486105234) (lf 1761367) (lf 3260675)) (node (lf 119307817394325) (lf 12685107379) (lf 14698569931) (lf 3293509)) (node (lf 1368103) (lf 14027399367) (lf 128108608413863) (lf 3539321))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 11812593834) (lf 132505178579089) (lf 66528306159701)) (node (lf 10403094675) (lf 16443154581) (lf 118761685926086) (lf 3490077)) (node (lf 102814874558611) (lf 103916399665309) (lf 6510321693) (lf 3359067)) (node (lf 127005875364007) (lf 5302214667) (lf 136905372803303) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 133055537627226) (lf 5033517067) (lf 5033517067)) (lf 132503030849709) (lf 63228026183699) (lf 66528305946681)) (node (lf 99516339658901) (lf 828762948696850582) (lf 53332287234073) (lf 3359023)) (node (lf 121508719730837) (lf 1745097) (lf 6376087631) (lf 3457383)) (node (lf 15637749927) (lf 14832738507) (lf 199018853187658) (lf 113259898847256))) (node (node (lf 112711552868493) (lf 63225878470707) (lf 1089990970819895442) (lf 1990843)) (node (lf 118209782161559) (lf 136901614297269) (lf 136904298930377) (lf 3391803)) (node (lf 6509830161) (lf 127008023060679) (lf 123709823844560) (lf 3482023)) (node (lf 10994520702001000833034) (lf 114912858300615) (lf 62129722499121) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 101553310987325458780586000) (lf 1666395090623021106)) (node (lf 936845489248239752) (lf 7852171315) (lf 52232775720983) (lf 3449251)) (node (lf 6789122479188201341064) (lf 12550758555) (lf 1810525) (lf 3359055)) (node (lf 56628540203047) (lf 14564335817) (lf 127558852591782) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 131955220676686) (lf 92919001325703) (lf 92919001325703)) (lf 3288719405) (lf 132506252353681) (lf 8121131061)) (node (lf 14161207443) (lf 31339772796951) (lf 118211594469526) (lf 3326241)) (node (lf 120409073885339) (lf 103916332482716) (lf 123709890977997) (lf 3318163)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 136904835915945) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 120410953392339) (lf 1693419988130136120)) (node (lf 954848893111279762) (lf 3825655861) (lf 123709622509781) (lf 3211569)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 53332555800657) (lf 3309929)) (node (lf 12416524425) (lf 15906513101) (lf 1941613) (lf 126454038577176))) (node (node (lf 918828892453707914) (lf 11289920813158069854226) (lf 7852499029) (lf 7852630077)) (node (lf 963853893275631750) (lf 136901614280857) (lf 9150593986187843240136) (lf 3350935)) (node (lf 123705863938193) (lf 127007486173319) (lf 1013430876934635680) (lf 3424627)) (node (lf 102816082649227) (lf 13960339658) (lf 1657386792527724592) (lf 1490998)))) (node (node (node (node (lf 319495) (lf 113262180548666) (lf 319495) (lf 319495)) (lf 26941189349415) (lf 123709085573321) (lf 134706483585203)) (node (lf 1204243) (lf 12685058227) (lf 12617996333166656897094) (lf 3383707)) (node (lf 7969822190145161576584) (lf 4094124077) (lf 53332555816989) (lf 3162451)) (node (lf 10847144912192706764806) (lf 14564270217) (lf 62129454243913) (lf 3539325))) (node (node (node (lf 110512261177481) (lf 123159664394326) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688721) (lf 8855446076609772716176) (lf 134706483601589)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 53332287348809) (lf 3309861)) (node (lf 981886983818403986) (lf 4094042145) (lf 123709890928797) (lf 3490145)) (node (lf 3825541159) (lf 119860593516682) (lf 136904835670185) (lf 123154966773776))) (node (node (node (lf 1155085) (lf 136354877866086) (lf 1155085) (lf 1155085)) (lf 1080961229026328720) (lf 133604958691475) (lf 136904835801273)) (node (lf 47832447000599) (lf 8120639543) (lf 136904298930391) (lf 3326259)) (node (lf 18143888220177) (lf 56630151012359) (lf 12986944728738600517712) (lf 3441003)) (node (lf 1400875) (lf 15906480269) (lf 7584194637) (lf 1277980))) (node (node (lf 5301985287) (lf 102816485367955) (lf 14295916693) (lf 208914994790460)) (node (lf 1253401) (lf 1116994424628641944) (lf 12765570287955625001034) (lf 3473729)) (node (lf 123156108116112) (lf 1035945575462789254) (lf 1884387) (lf 3309941)) (node (lf 1417261) (lf 53331750412365) (lf 132506990739664) (lf 1785946)))) (node (node (node (node (lf 11208302727) (lf 126456320278586) (lf 11208302727) (lf 11208302727)) (lf 97318524510375) (lf 123709085573265) (lf 133605898215603)) (node (lf 3422773267) (lf 12416622741) (lf 119311441748167) (lf 3293463)) (node (lf 50031738707987) (lf 4094124061) (lf 6510321749) (lf 3424599)) (node (lf 100616656707719) (lf 50033081294923) (lf 66528037642281) (lf 3441023))) (node (node (node (lf 221195) (lf 136353804124246) (lf 221195) (lf 221195)) (lf 7583703081) (lf 63228026200147) (lf 136355885252788)) (node (lf 99516071190675) (lf 100617327796375) (lf 66526426882073) (lf 3309863)) (node (lf 85837127663781805736280084) (lf 175925887369248) (lf 6510338139) (lf 3342691)) (node (lf 7046897705) (lf 6241787981) (lf 1117020816129196200) (lf 85772107743256))) (node (node (lf 95118293049483) (lf 32439284441139) (lf 133605361344659) (lf 1121530463204868280)) (node (lf 100615582834835) (lf 8120639529) (lf 136903762043033) (lf 3473719)) (node (lf 6509830173) (lf 12027736550504451858438) (lf 12986944727638820388896) (lf 3375473)) (node (lf 32438747488267) (lf 5436465223) (lf 16108069036) (lf 117658213859356))) (node (node (lf 5436219409) (lf 133603213631667) (lf 16443482325) (lf 3162371)) (node (lf 101715631349911) (lf 1414163272303001642) (lf 121510733439179) (lf 3178821)) (node (lf 1417385) (lf 7047028807) (lf 1612345848116297766) (lf 3408249)) (node (lf 7315365933) (lf 62128917192783) (lf 132506722107568) (lf 1982578))))) (node (node (node (node (node (lf 141838208024582) (lf 113261912113206) (lf 141838208024582) (lf 141838208024582)) (lf 11879686285) (lf 62128917192777) (lf 1666395641519816786)) (node (lf 114910844690577) (lf 1089973376620322962) (lf 52232775721043) (lf 3293443)) (node (lf 101715094446217) (lf 12685107371) (lf 14698569883) (lf 3342661)) (node (lf 56628003282983) (lf 14564270279) (lf 127558852821190) (lf 3187075))) (node (node (node (lf 891803995751907463) (lf 119860592590926) (lf 891803995751907463) (lf 891803995751907463)) (lf 11812593830) (lf 132506252353737) (lf 66528306159669)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 972895731106496662) (lf 3522845)) (node (lf 120407060603027) (lf 103916399599773) (lf 6241820701) (lf 3391835)) (node (lf 127005338427527) (lf 12175256455500821782538) (lf 132506789404873) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 136354072559706) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 12470404365078758055954) (lf 66527500640313)) (node (lf 117108525703317) (lf 101167352037526) (lf 66526963769369) (lf 3408175)) (node (lf 6936696433977169445004) (lf 1745101) (lf 6376054863) (lf 3506535)) (node (lf 12416589993) (lf 15906480331) (lf 199018853187626) (lf 117657945423896))) (node (node (lf 112711552966797) (lf 63225610002451) (lf 1089990970954113170) (lf 1794235)) (node (lf 118209782145171) (lf 101717107875993) (lf 123709622395033) (lf 3473723)) (node (lf 10625756950164750401552) (lf 118210990497927) (lf 123709823844512) (lf 3539313)) (node (lf 102816082665643) (lf 114363102478534) (lf 62129454063665) (lf 133051376877596)))) (node (node (node (node (lf 9799024774) (lf 126456051843126) (lf 9799024774) (lf 9799024774)) (lf 15906218125) (lf 123709085573325) (lf 16443662563)) (node (lf 936845490254913676) (lf 4094107701) (lf 48934106488855) (lf 3482023)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 53332555817045) (lf 3457359)) (node (lf 56628003266567) (lf 15638077641) (lf 127008761233574) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 133054732320846) (lf 110511187370119) (lf 110511187370119)) (lf 3288719401) (lf 8855446076609906966728) (lf 13724918087124272185396)) (node (lf 12013756563) (lf 1396146674501828646) (lf 1777753) (lf 3178789)) (node (lf 120409073868947) (lf 103915929829532) (lf 123709890977949) (lf 3375457)) (node (lf 1035927981128999046) (lf 120410416439435) (lf 136905372803273) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 133605092925651) (lf 1693419987324829752)) (node (lf 954862087250813074) (lf 66524279136309) (lf 136903762043093) (lf 3162419)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 53332555800609) (lf 3342697)) (node (lf 15637881001) (lf 14027432077) (lf 925805) (lf 131951596797976))) (node (node (lf 918828892453732493) (lf 102816619602099) (lf 14564368595) (lf 7852499005)) (node (lf 963870386017198226) (lf 136901614182553) (lf 9150562459341049888920) (lf 3375425)) (node (lf 123705863905425) (lf 127008023044231) (lf 1859683) (lf 3473779)) (node (lf 102266259734699) (lf 13960339654) (lf 1657386792259289136) (lf 1523770)))) (node (node (node (node (lf 581639) (lf 117660227125306) (lf 581639) (lf 581639)) (lf 3288719403) (lf 132505178595529) (lf 16309313747)) (node (lf 1812127763) (lf 12148170901) (lf 12617996333166656897046) (lf 3211535)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 6241869909) (lf 3293523)) (node (lf 100617059377319) (lf 15638012041) (lf 66527500755017) (lf 3359103))) (node (node (node (lf 900812294115631238) (lf 126458199326806) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702993) (lf 1728595) (lf 136905641074869)) (node (lf 1220629) (lf 101717107957927) (lf 66526963769431) (lf 3326245)) (node (lf 981886983818403978) (lf 3825606689) (lf 123709890863261) (lf 3514795)) (node (lf 7046766631) (lf 1679437) (lf 1117024664621465800) (lf 126453501706256))) (node (node (node (lf 86321394720907) (lf 133057014022256) (lf 86321394720907) (lf 86321394720907)) (lf 1080961229026295952) (lf 133605361377491) (lf 136905574121688)) (node (lf 47832446984211) (lf 66524279136281) (lf 123709622509721) (lf 3359031)) (node (lf 2214830105) (lf 56630687883271) (lf 12986944728738600517664) (lf 3457387)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 7584194605) (lf 100066027552796))) (node (node (lf 1216014781417340934) (lf 133603213615283) (lf 14832836821) (lf 208914994659388)) (node (lf 48930482233367) (lf 1116994424494424216) (lf 12765570287955625000986) (lf 3506497)) (node (lf 123156108083344) (lf 1646665) (lf 1982691) (lf 3342709)) (node (lf 4094009387) (lf 62127843434573) (lf 132506990739632) (lf 1835104)))) (node (node (node (node (lf 13355786375) (lf 131953878499386) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 132505178595473) (lf 1099011914909499570)) (node (lf 5570256915) (lf 16443187381) (lf 119311441748119) (lf 3244315)) (node (lf 50031738707979) (lf 499765) (lf 53332555767837) (lf 3490135)) (node (lf 127005875314855) (lf 5302231115) (lf 13282160193960348811304) (lf 3473791))) (node (node (node (lf 614411) (lf 123159932829786) (lf 614411) (lf 614411)) (lf 7583703057) (lf 63228026216531) (lf 2039929)) (node (lf 117108257235091) (lf 828762948696850582) (lf 66526963769429) (lf 3162411)) (node (lf 85837127663781805736280076) (lf 175925618933792) (lf 6510338135) (lf 3359079)) (node (lf 11879653543) (lf 7315529805) (lf 1117024664621220008) (lf 1245208))) (node (node (lf 112710479093899) (lf 63225610018867) (lf 1089990970954121427) (lf 136904768684216)) (node (lf 118207768879251) (lf 8120639513) (lf 136904298930389) (lf 3522871)) (node (lf 2214797329) (lf 118211393167559) (lf 123709890961617) (lf 3408241)) (node (lf 3959808043) (lf 52232104534087) (lf 15906472108) (lf 119857237147676))) (node (node (lf 97316510998665) (lf 133602945163411) (lf 14832803989) (lf 3187075)) (node (lf 119307817394327) (lf 1414163272303001626) (lf 14832853203) (lf 3195205)) (node (lf 1482921) (lf 5973352521) (lf 1612345848116068390) (lf 3424633)) (node (lf 11879686315) (lf 53331750412305) (lf 1085497268139327664) (lf 2031736))))) (node (node (node (node (node (lf 1138823) (lf 117659958689846) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 53331750363153) (lf 1666395641519816754)) (node (lf 792721505079361672) (lf 1482805) (lf 48934106587159) (lf 3350935)) (node (lf 119307280490633) (lf 12550824107) (lf 14698504347) (lf 3162439)) (node (lf 56628540153895) (lf 15638012103) (lf 127558852821158) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 123159127523406) (lf 84122371432583) (lf 84122371432583)) (lf 11745444006) (lf 123709085524113) (lf 7852679221)) (node (lf 10403111059) (lf 1499191) (lf 118761685926038) (lf 3178785)) (node (lf 102814874558603) (lf 103916332548268) (lf 6241755165) (lf 3490139)) (node (lf 127005875298439) (lf 120410416455883) (lf 132506789404841) (lf 1179664))) (node (node (node (lf 11476770955) (lf 126458870415456) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 12470512451469814947858) (lf 1693419988130267224)) (node (lf 117110136316053) (lf 100617260679318) (lf 66526426767385) (lf 3457327)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 1843297) (lf 3539303)) (node (lf 11879653513) (lf 13758980237) (lf 199018852991018) (lf 119856968712216))) (node (node (lf 774704907479523466) (lf 63225878437907) (lf 6241820755) (lf 16242131130)) (node (lf 118209782145159) (lf 136901614297257) (lf 136904298930329) (lf 3506491)) (node (lf 88521223381137) (lf 127008023109831) (lf 123709823778976) (lf 3359091)) (node (lf 96218878664843) (lf 114363102478534) (lf 1657386792527921232) (lf 136349911810076)))) (node (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 132505178595533) (lf 16443662515)) (node (lf 936845490254913672) (lf 7852204085) (lf 52232641470535) (lf 3514795)) (node (lf 7969822190145161576596) (lf 1548349) (lf 53332555817037) (lf 3490127)) (node (lf 56628540137479) (lf 14027399305) (lf 1908841) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 136353267253326) (lf 92919001391241) (lf 92919001391241)) (lf 3288719377) (lf 8265082710607389065360) (lf 136905641320661)) (node (lf 14161240211) (lf 1396146674501828630) (lf 53332287348821) (lf 3195173)) (node (lf 120409073868939) (lf 4094107697) (lf 121510733455517) (lf 3408225)) (node (lf 1035927981531652230) (lf 113263389532298) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 13624500363) (lf 131956831289446) (lf 13624500363) (lf 13624500363)) (lf 797232803100295312) (lf 118211795902611) (lf 136905641238745)) (node (lf 954862087519248530) (lf 3825655849) (lf 119311441764505) (lf 3277107)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 53332555735073) (lf 3359083)) (node (lf 15637749897) (lf 15906611405) (lf 893005) (lf 133051108442136))) (node (node (lf 5301985297) (lf 100617462112403) (lf 14832804051) (lf 7315628093)) (node (lf 963870386017198214) (lf 833265998702641304) (lf 1794139) (lf 3408193)) (node (lf 88521156264080) (lf 963883583378350214) (lf 7718363235) (lf 3506547)) (node (lf 95669055742090) (lf 13893189830) (lf 132507057856689) (lf 1687630)))) (node (node (node (node (lf 2617434119) (lf 119859250413626) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 114912858284177) (lf 16309313715)) (node (lf 3422740499) (lf 16443154611) (lf 12617996333166656798742) (lf 3211543)) (node (lf 1269787) (lf 499771) (lf 6241869901) (lf 3359063)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 66527500754985) (lf 3383707))) (node (node (node (lf 900812294652502150) (lf 131955757547606) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703085) (lf 50033618231379) (lf 136355885498580)) (node (lf 46732801187861) (lf 101717107957911) (lf 53332287348761) (lf 3162407)) (node (lf 981886983751221386) (lf 175925887434800) (lf 1008927827197329612) (lf 3539297)) (node (lf 3825606697) (lf 5436448843) (lf 1117024664621465768) (lf 131951059927056))) (node (node (node (lf 95117487743115) (lf 136355548954736) (lf 95117487743115) (lf 95117487743115)) (lf 1080961228892078224) (lf 120410953375891) (lf 136905574121656)) (node (lf 47832446984199) (lf 3825639449) (lf 136903762043081) (lf 3408183)) (node (lf 2214830097) (lf 12027664488512367419398) (lf 12986944728738600452128) (lf 3539307)) (node (lf 3154485291) (lf 1695823) (lf 132507057627309) (lf 102265050841116))) (node (node (lf 1187857) (lf 133602810945683) (lf 16443449557) (lf 208914457788476)) (node (lf 84122774184073) (lf 1531963) (lf 12765570287955624935450) (lf 3522881)) (node (lf 434217) (lf 5436416071) (lf 1892455) (lf 3252619)) (node (lf 7315234859) (lf 53331750412361) (lf 1085497268139327664) (lf 1884262)))) (node (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 96768768688294) (lf 132506252353741) (lf 2007157)) (node (lf 5570453523) (lf 12685058197) (lf 119311441649815) (lf 3277083)) (node (lf 10404224881745549475850) (lf 499757) (lf 6510321741) (lf 3539287)) (node (lf 127004935774343) (lf 6107553867) (lf 13282196222757367775272) (lf 3506559))) (node (node (node (lf 2885902347) (lf 126458467762266) (lf 2885902347) (lf 2885902347)) (lf 91882494582086001678942224) (lf 50033618214931) (lf 66528306077785)) (node (lf 99516339626131) (lf 101167352135846) (lf 53332287332377) (lf 3244331)) (node (lf 121508719730843) (lf 178126521466952) (lf 6510338127) (lf 3408231)) (node (lf 12416524455) (lf 7315628109) (lf 7315677259) (lf 100065759117336))) (node (node (lf 95118293082253) (lf 63225878454323) (lf 981902380739747986) (lf 1121530463204868280)) (node (lf 100615582834823) (lf 94300641405253634983526424) (lf 123709622493337) (lf 3211577)) (node (lf 53328528744465) (lf 127007486189767) (lf 123709890896033) (lf 3441009)) (node (lf 3154468875) (lf 5302214727) (lf 1974385) (lf 123155772080156))) (node (node (lf 114910844559501) (lf 837769598330101906) (lf 16443416725) (lf 3195139)) (node (lf 101715094462601) (lf 1414163272302936090) (lf 121510733439131) (lf 3227973)) (node (lf 1482925) (lf 7047094345) (lf 1612345298024710182) (lf 3449251)) (node (lf 12684992683) (lf 62127843434513) (lf 1990771) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea242dc4550945 0xd1a3d4c23d0462 0xe0c1f5485d8716 0x1e5c39e485f87de) (w 0x211c2c8884c90c3 0x219626287ca90c7 0x1e5c37648678b22 0x212426287cc90d3)) (q (w 0x10441f5486b90ae 0x1bde34886f690db 0x2194423486f867a 0x1dfc3be486590a6) (w 0x1d7a439c6f110e3 0xfb243ac77d0efe 0x13641a34877871a 0x21ee3cb86c290f3))) (q (q (w 0x1cc63be877f0e61 0x19e23bec5910c8d 0x1de243ec6930f2a 0x1e5c3ca487f8f2e) (w 0x220e33c872d1103 0x21843bc48858ab2 0x221e2c8877d0af2 0x1e9a370c7970dc1)) (q (w 0x1aca444c7f90812 0xcfc0bc87030e56 0x223634687429117 0x22043bc488f8afe) (w 0x1df4448c6791103 0x22563bc86489127 0x1b52361c8690d85 0x70c2de487f90fe)))) (q (q (q (w 0x22661b483ee912f 0x226e1f683c110b9 0x1d6a44ec3c107d9 0x22863ca889f8f2e) (w 0xd1a451c6790bda 0xb02452c411082e 0xd1a453c0db04fa 0x62c10c48a98752)) (q (w 0x86443d875a9157 0x22be118833c915b 0x1e82458c79f0cf1 0xfb2459c6790d22) (w 0x38425448b58692 0x226e44d83ee916f 0x1fca45cc3ad07dd 0x17b245dc7f50a76))) (q (q (w 0xd9c3da48bd8c8a 0xd9c41f48bf8f5e 0x1e1436648c19062 0x5e413586ad0d9b) (w 0xe1c2c185ba9187 0x231e1d483e4918b 0x18ea464c317066d 0xf2c2fa463b853a)) (q (w 0xe2c25448cb8bf6 0x227c39e48cd8706 0x16442be873d8bce 0x21d42f448cf8b9a) (w 0x23462e685910c9a 0xe0c1b8840f068d 0x2356121822291a7 0x1bfa13fc29104fd))))) (q (q (q (q (w 0x68c2c348d78eee 0x236e26d865c91b3 0x1e3439748dd8b46 0x10642b448df8f16) (w 0x238e349878891c3 0x1cca472c2e50215 0x239e37a87338e6a 0x15a2474c7630e19)) (q (w 0x1cd438748eb884a 0x1a2e34586d88e1f 0x1b663c5878d0ddd 0x15043f948ed8676) (w 0x494094800c91df 0x23ce3cb872291e3 0x1a3c37348f58e5a 0x1b8e3c686e28d1f))) (q (q (w 0x205a347c68f0e4d 0x49c00648f791e2 0x23de47b88f98246 0xd1a47dc8f30f11) (w 0xd9c1f248fd8826 0x23f629588fc91ff 0x1b723cdc79b0cf1 0x133c43c48b39166)) (q (w 0x1b1e34686c690f3 0x4ce09a800b0265 0x1fc209ac40d068d 0x1b52480c7ef0a8a) (w 0x21cc32546d58f2e 0x1b5636a86ec9207 0x1c5a38dc77f0e35 0x24163bc87178f2e)))) (q (q (q (w 0x88a364c6910d91 0x68c163490783ce 0x201c25a88109213 0x1c5c39648079016) (w 0x24363c6878a9217 0x2132487c4db0cb1 0xcfa405c80b05a6 0x1a1c35a49118df6)) (q (w 0x14f43fa468782f2 0x244e473833a8d6b 0x156a48ac457094d 0x68c11248df91be) (w 0x1c2e3cb870a922f 0x1c64392c78d0e49 0xfb248cc4f50e33 0xd741f6491b86ce))) (q (q (w 0x1fec21e87f2923b 0x11f40a180ce923f 0x4cc0284143853e 0x1fc214fc3c30a56) (w 0x68c11348ef91de 0xfac1b9804f1243 0x21a43ca492387da 0xc843cac6790676)) (q (w 0x1994331891e90d3 0x17e4100821e923f 0x15f2492c4190486 0x1ad43f849278b22) (w 0x24a62b787fa8d6b 0x88a495c295019d 0x113c253492d83d6 0x16ea498c4cf125f)))))) (q (q (q (q (q (w 0x24ce2fc85f5071a 0x183e14b860f0505 0xb023cfc7350f3d 0x17ea49ac0db04f2) (w 0x1d8249bc38b0722 0x146441e49398d1a 0xd14219493b8fbe 0x1e5c3a7493d8686)) (q (w 0x19324a0c779127f 0xbfa4a1c5e710ea 0xbc24a2c31b03ba 0xcf2178c2f302fa) (w 0x8a411242f3845e 0x1dae3bf876a928f 0x1d3a4a4c047010d 0x1d9a3a7c5e9113e))) (q (q (w 0xda41f647978f2e 0x252e0e2824e913f 0xc8433a86d90671 0x1e224a6c15b0a46) (w 0x25462e1894f927e 0x1b5a4a9c7970eb5 0x1d9a4aac7690f1a 0x181c33a88e391c6)) (q (w 0xe5a4abc2630636 0x16444a14959839a 0x24343bd49438b9a 0x88a4adc6490ce2) (w 0x1bb419c495d83ca 0x25863c2867a92bf 0x258e0bc80050d5a 0x1ff24b2c1d703be)))) (q (q (q (w 0x1e343b449678c42 0x25ae3cb877892d3 0x25563038955055d 0x1b5c325848b055d) (w 0x1da434986890ef2 0x21fc325448b8ece 0x18242488485055e 0x60c2bf448b8916)) (q (w 0x1da43c6873e8923 0x19f433d80048d13 0x19f61c183728cf7 0x1d7236bc4c50ab5) (w 0x841f6475d921a 0x1da616a848a8ecf 0x98c43fc6210c11 0xfbc33e83ea92db))) (q (q (w 0x25be0fe81f08cfb 0x1f424a1c2d51285 0x20024b8c2d105a6 0x2552400c82103ba) (w 0x10541a3495584c6 0x1a4634886e892e7 0x19d2374c6210ce9 0x15fa4bac5230636)) (q (w 0x1b843c449778316 0x1b6e34686da92f3 0x1932245c6210915 0x1a34379497b8b22) (w 0x1fd429f87ee8d1b 0x1a36346876092fb 0x1b541574761867a 0x1d8c3aa46d58672))))) (q (q (q (q (w 0x88a372c6e50eab 0x88a4bfc1ff0406 0x1b6c3a14981837a 0x1d0e0ee85c68db7) (w 0x7742e386e505fd 0x1d463c687509307 0x1b9617f86e50b89 0xfb24c2c47108c1)) (q (w 0x1a4417d4987882a 0x1bec3c287129313 0x111619f84450e27 0x23f24c5c58f0af1) (w 0x15942b488fd8a52 0x263e20c8562931b 0x1ede3ff822f0f6d 0x1eda3ffc2110462))) (q (q (w 0x173433b47b78f52 0x264e11287a89323 0xfb24cac2590581 0x132c1a3499786be) (w 0x266625584a706ba 0x266e268835d0951 0x11bc2b183e30951 0x266c4cc834708da)) (q (w 0x267e2e685ea933b 0xfba3a0c77f0e81 0x14ac1a3477f86ce 0x7c01184aa9343) (w 0x269623a83469347 0x269e1e488cd094e 0xf924d4c02307cd 0x12c11149ab86ba)))) (q (q (q (w 0x26be0bf8256935b 0x17cc2fc81c90b75 0x132c26883469363 0x26d61b484aa9367) (w 0xb1a4dbc4e3068d 0x11bc1a349b984b2 0x197414e86389377 0x14a44d049bd8caa)) (q (w 0x270625d864a937f 0x94e12a817b04a5 0xd7425184fb07cd 0x14a41a3841304ab) (w 0x270e1d383e689f7 0x19524e2c04d07d5 0x16e24e3c58f0c3e 0x272632a8659039a))) (q (q (w 0x171a4a8c9510ced 0xe141f649cb8eaa 0x4d62098134939b 0x6aa4e7c41907c9) (w 0xb1c16089d1837e 0x1a4c3c4867693a7 0x144b086fa8d27 0x9844b146fb867e)) (q (w 0x11bc2b2496184b6 0x10941a349d5894e 0x15a41e4856493af 0x159c1c5856493b3) (w 0xce019834693b7 0x15524eec38506dd 0x21e445b49139226 0x19540e68658916f))))))) (q (q (q (q (q (q (w 0xf241e8808a93bf 0x278e13782c093c3 0x220633c88810c95 0x220c2aa49e58c42) (w 0x27a6392879893cf 0x14444f5c67909e6 0xe8437d49ed8a76 0x134c253439b8736)) (q (w 0x27be19083388743 0x10c2481c9030671 0xd0c2b1856502d6 0xf3c2ee49f1868a) (w 0x172417c860a93e7 0x13cc349872285f3 0x128424f84808d27 0x1c8e2e685c28903))) (q (q (w 0x7600e8389006d 0x168c2fd49f58396 0xcfc46b871093ef 0x10dc37d440b8816) (w 0x137c1a3443f887e 0x163c2fd471189ca 0xcf432688d78452 0x13744db49f985ba)) (q (w 0x275e20f89d6936f 0x17ec2f9820713e5 0x27f60f3818093f7 0x27fe0d28199001a) (w 0x13da500c3670955 0x26041134a038a22 0x28161cc83ea9303 0x281e2c984050bcd)))) (q (q (q (w 0x161a459c8b3055d 0x1562504c19d0b4e 0x6f40d54a0b87ee 0x19e43cf871c941b) (w 0x1e663cc86788f3f 0x1e62507c52313cd 0x19c43c5c78b0f1a 0x66c17282c48f1b)) (q (w 0x284e28889e69423 0x19da382c705067d 0x10641f54a158db2 0x1cf639e8578942f) (w 0x15a238ec7350e39 0x1a443d04a1982da 0xc0633c83011437 0x16443be88750bcd))) (q (q (w 0x1b7637c86dc90eb 0x129a50ec41907d9 0xf9250fc4a30042 0xba432c4a2187e2) (w 0x289618d82fc9447 0x128a513c4ad0cb9 0x128a514ca1f06e2 0x841624a2b895a)) (q (w 0xb9c32e4a2d8046 0x28c61fd85ea945f 0x158a519c4d31391 0x7c0d54a3589a6) (w 0x19e251bc2bf0582 0x16442bc48a19142 0x28ee0e282c49473 0x197251ec0ab0581))))) (q (q (q (q (w 0x28fe2d58587037e 0xcfa520c19d0b0d 0x1d7433846ff8dfe 0x8c1b74a438bce) (w 0x1632522c5850b0e 0x225c2c64a4786d6 0x168c32a48978b0a 0x292e1f88a049493)) (q (w 0x1974526c1c30b71 0xba406f82c0949f 0xfa61a483e894a3 0x242e24b890b0aa5) (w 0x19e2381c703067d 0x1d8e3b1879d8f3a 0x28a2529c40f07d5 0x1c4c19f4a5589a6))) (q (q (w 0x295e27086588e27 0x19e2393c7350e4d 0x296617e8a1b9436 0x1c32441c8830aad) (w 0x13d2386c3e10ec6 0x15a23b1c67913d2 0xf824f4c56708ea 0xd9c2514a5b869e)) (q (w 0x297e2d185f294bb 0x24c2495c0a51255 0x37c508493181ba 0x280e29d8a029423) (w 0xa7a4f8c53313e1 0x14ec509429f8a6a 0x242e29e890a9427 0x12342c6850009)))) (q (q (q (w 0x1a04002467f8cfe 0x1634180048d03 0x5e2341c6ad02f1 0x1ac40bc46ad8d5e) (w 0x5e635981788d5f 0xcfa358c6fd067d 0x1e8433c433f8e02 0x1a8e39a86a28cf3)) (q (w 0x1c1a352c6f90d49 0x1e1435b46b38f0a 0x1af63c286bc8d6f 0x1ab233fc7870cfd) (w 0x1e1c35846ad8f0e 0x1a063bb86808d63 0x1bfa357c7770d5d 0x1d6400246f98eee))) (q (q (w 0xcfe3ac833e800b 0x1a8234dc72b0d35 0x1cac38a46a18e56 0x1a1639586848dfb) (w 0x1aaa37fc72b0e05 0x1bac36946ab8dd6 0x1bae0e188c48da7 0x248a14fc3d1053d)) (q (w 0x12c437f4701800e 0xe7c52d47038972 0x1c562e685e68e0f 0x81c0bd85bb0bf5) (w 0x1cd64d8872b8bba 0x9fa3acc1191449 0xcbc3244777856e 0x24343bc85e90ce6)))))) (q (q (q (q (q (w 0x1e743cc887d1272 0x1e1e1d483ea8f0b 0x1e623d0c3150671 0xe7c4f548c58e4a) (w 0x27ae1e785f89247 0x222a512c37d1115 0xb1a52dc5950b2e 0x2ac4e94a6193a2)) (q (w 0x21f43764a638012 0x299e45085ea94cb 0xb12534c68d0bd5 0xe9c1f54a6b8306) (w 0x29be36e82ae94db 0x17cc2fd82070bb9 0x29ce18f868694e3 0x46433b88fb09ed))) (q (q (w 0x292247dc31b0a32 0x1a3419d4a758c5e 0x113452e4a77862e 0x228645085e694f3) (w 0x158c53dc3c307d5 0x285650a833a94fb 0xb1253fc0ab08bd 0x5ac2b34a81834e)) (q (w 0x2a1629a84211507 0x19ca534ca690675 0x299419e4a878eba 0xcf4439864c9513) (w 0x163c0c1858a90e7 0x2a360ec888a9517 0x27ea547c2290119 0x8a450a4a918b46)))) (q (q (q (w 0x168c2f985fb0b96 0x299e2e68a66942b 0x29d2549c36d0955 0x1e2c33a4a9589ba) (w 0x17341cf8692952f 0x13cc39387448d27 0x1d161cf834f0af2 0x17e2532ca650671)) (q (w 0x2a6611486770b96 0x1e2c54dc5cd0ce1 0x18142df8670953b 0xfb254fc90d09e6) (w 0x2a8e0038aa186e6 0x180c27a4aa58762 0x19d2301c6750eb2 0x188428c832111da))) (q (q (w 0x23b630f86048eb3 0x16723a5c6ff0e95 0x1c8a553c6ad0e92 0x18842b7877d1282) (w 0x2aa62258a289283 0x222a386c39f0e19 0x240a2eac5d50ba6 0x2aae31082dd062e)) (q (w 0x2ab632c82c913dd 0x1962557c435094d 0x2ac633a82c90c3e 0x180a559c3170f29) (w 0x17b2301c5190232 0x298a55ac33d0d1a 0x163c2f94a638162 0xd6e00a835a956f))))) (q (q (q (q (w 0x2ae62c781830b0d 0xce255dc7330aa5 0x188454d4abd82c2 0xd2421a84a29537) (w 0x2ac2314abf89e6 0x1612560c4a90946 0x2b161b18ac38b4a 0x2b1e1c383830be5)) (q (w 0x15c422386fd0e71 0xd6e1ad83e0888f 0xd461a88011092d 0xf82564c0e30951) (w 0x1122565c3bb0772 0x112624984970132 0x9a2566c3c5075d 0x38425542ab8556))) (q (q (w 0x2b461e38088959f 0x19ca549c0e71525 0x2b562df8ad3862e 0x170a56bc3490951) (w 0x1d321dcc3bf0772 0x239c2aa43bf8d0e 0xbc0e848e78672 0x16341c3858683a3)) (q (w 0x2b6e1b684a895b3 0xcf256ec365068d 0x3740064adf8dda 0x2e40594ae181c2) (w 0x2b964eb856695c7 0x2322573c39114e1 0x17f2574c23b05b6 0xd3c2494aeb8b96)))) (q (q (q (w 0x2bbe321867495db 0x175416d823b066d 0x19dc33a862b0c52 0x2bce2e985e695e3) (w 0x2bd657284cb0ac9 0x2bde1a183831581 0x2be61a183631581 0x29c2575c58f15d5)) (q (w 0xafa57dc3410b4a 0x14bc1a34afd84f6 0x187c32b4aff8a62 0x243419c86750592) (w 0x155c39b872f0dee 0x28562d18a1507e2 0x6a2580c74b0b3d 0x2c0e2c385850046))) (q (q (w 0xb1c16282910505 0x2c1e164833c960b 0xd1a584c2c90cad 0x13341a34b0b8b5a) (w 0x16a42c24b0d89ae 0x2c460738ada961f 0x2c4e28d84af0aa5 0x2c562c283851489)) (q (w 0x2c5e27484e1068d 0x292458cc47b1379 0xf2442e4b1b8b46 0x16b44de485d88ea) (w 0xc5c19c4b1d8686 0x2c8618b833a963f 0x2c8e1a1838d1379 0x1af634186bd03c5)))))))) (q (q (q (q (q (q (q (w 0x2c963cd876b0c09 0x9e41634b278ade 0x2cae17186589653 0x44a596c2a10c71) (w 0xf0c51a4b2f805e 0x29dc2f64b318782 0x16e40be863894ef 0x2cd618b89129667)) (q (w 0x2bb259bc1510111 0x2caa576c79f087a 0x28fc5814b2b8c62 0x285618b8a149673) (w 0x2a0259dc38b15f5 0xfec38a4a8181be 0x2cf602f80868e2b 0xfa259fc5ad14e1))) (q (q (w 0xc6c30143e98732 0x2d063c383468c07 0x19625a1c3670b09 0x1ab43654b458c6a) (w 0xe641f7423f847e 0x2d1e23883468d97 0x2d262d785a30355 0x2ce632e82e91671)) (q (w 0x15e25a5c23b0d0d 0xd625a6c58f116a 0x6624a84930032 0xd661a1835d1581) (w 0x15525a7c0bd0165 0x28142e147318e62 0x2d2e11b8b4a96a3 0x61e2cb81870af5)))) (q (q (q (w 0x230a2cbc2a90c91 0xd242bc4b538512 0x1bfc3b9862c96ab 0x2d5e1e189a48ee7) (w 0xf92545ca8b0c99 0x3942534b59870e 0xf142f94b5b88b2 0x103c2d188ff16bb)) (q (w 0x2d861e283ea96bf 0x2cfa4b9c40f12e5 0x2d8e1a38b3f882a 0x26aa529ca53068d) (w 0x2a413f49ab882a 0x129c32c861d0cc6 0x2d960e285fa84ff 0x13aa545ca8b0561))) (q (q (w 0x1caa5b3c341068a 0x26c41f5872b878a 0x2d765ae8a7096d3 0x29c2395c72b1361) (w 0x10541a083ed070e 0x2db620e83ec96d7 0xfba4ddc3c31375 0x163c5384b6f8a06)) (q (w 0xd241d3857916e3 0x15e25b9c3ed07d6 0x98c36a4b7586fe 0x2dde0f085c88dab) (w 0x162a5bcc1a7148d 0xfb25bdc1a706d6 0x11b42314b7d86d6 0x12a40558a5c96ff))))) (q (q (q (q (w 0x29c5004b8186ce 0xae432c4b83815e 0x16141c88896970b 0x1dbe38e876e970f) (w 0x2e262d582ed0cb9 0xcf2587c35f161d 0x1bb42ac864d0bca 0x1e6c43e873310e2)) (q (w 0x265c1a345e59162 0x2e2e21e8494932f 0x19325c6c43d0925 0x188448148919122) (w 0xd7422c84a29207 0x13cc38c8498971f 0x1a3e34782fe8e33 0x26da5c8ca6d1365))) (q (q (w 0x96415f4b9394da 0x9a43698704972b 0x2e6634882fe972f 0x17ca5cdc6dd0561) (w 0xd1a5cec347079e 0x1b6c2bc4b9f94f6 0x168c2c24ba1855e 0x2e9620689b69747)) (q (w 0x18e25d3c47b1659 0xa8432b4ba988ee 0x18ac31485d49757 0x2ebe4058648975b) (w 0x2ec600f80ab0019 0x12a25d9c3690951 0x148c4894bb589aa 0xb7440849138642)))) (q (q (q (w 0xb6c1468178976f 0x13145094bb983f6 0x2ef618d86769777 0x2efe17f81d30445) (w 0xda4254846d1135 0x166c2ea4bc1936a 0x1a344cf4bc38b32 0x2f1620e83ea8d1b)) (q (w 0x239e26282dd11cd 0x2f1e16c831d0671 0xc7419c828f0ce9 0x8ac11686829793) (w 0x14d429983469797 0xce25e7c563179b 0x5e25e8c31105ae 0x88a5e9c22b045a))) (q (q (w 0x11b422f4bd58492 0x26040d6822697af 0x2e3421e891897b3 0x268623a89a09233) (w 0x2f6e112896f044d 0xfaa13bc2770c39 0x6642c34bdd8762 0x29fe2368a7e97bf)) (q (w 0x159a5f0c3c10761 0x48c0a44be38836 0x16444394be5817e 0x28c0a748738462) (w 0x70c0d64be78296 0x2fae0cc821e97d3 0x51c0a4820900d1 0x2fbe1af834697db)))))) (q (q (q (q (q (w 0x1fa25f8c96f0449 0x1dfc35a4bf3844e 0x5643e94bf592fa 0x269e4d383ea97ef) (w 0x1ff444b89410fed 0xf8c25184ad161a 0x112c3fc897d0732 0x15d43fd86b5068e)) (q (w 0x1fda5fcc8bb0cc2 0x1ff44b38bf510ea 0xfc435a84ad161a 0x4a44a687d290eb) (w 0xb2428480a7001a 0x272432e861f08f6 0x1cf42c785910ffa 0x29741a487f71252))) (q (q (w 0x226443a84a3094e 0x19843fd85cd17f2 0x10741a387f90896 0x1ad41f88411082e) (w 0x21d63fa88bb12fa 0x14244a6c0a70019 0x2fe61f5897c97eb 0x259c44385490e79)) (q (w 0x15263fe85910ade 0x17125fcc87517f1 0x17340ee8991129e 0x19843f689290636) (w 0xf9a4a7c8bb0cca 0x25e44c84bfb86d2 0x2fca4bcc31b128a 0x17245f481d303ba)))) (q (q (q (w 0x1cfc253875101ca 0x29c45b987ed099a 0x198449486650e56 0xd9c1ae87f7068e) (w 0x115c1d3839907da 0xeb443a889f001a 0x1ad445d897d17f2 0x394073800c97fb)) (q (w 0x2f62600c6b517ff 0x62c3f4866517e2 0x30042bf87eb0306 0x13343a984a70e82) (w 0x1fec49485490e46 0x341a384570cc2 0xd9c1b4835d0fee 0xe643fa86b50692))) (q (q (w 0x25f445d83ad074e 0x2fe45fe87f90b9a 0x15241f6897c8a93 0x2b9c395454990ea) (w 0x1ad444c8bf490eb 0x255244cc8bb12fa 0x1fec49487ed12ce 0x1fac16a86610cca)) (q (w 0x12ac06888bb1802 0x21e43de8b0d0ffa 0x25f445c86b50946 0x217444c49559176) (w 0x25541d383e51172 0x25f435a84a30956 0x24344c848b99176 0x156c3fc89558e5e))))) (q (q (q (q (w 0x26425f8c3f1081e 0xf5246fc40911be 0x4f433b80530b96 0x1cdc39786a5121a) (w 0xf54102806680a7 0x6d435740678bf2 0x15fc2bc86f9016e 0x1a9443087090276)) (q (w 0x7643c98789074a 0x2544372867703c2 0x156c20380670b96 0xf5c1da8bf100a6) (w 0x56429188df0ff2 0x14e3d387d30636 0x1e2416388610921 0x259c4ab89750fd6))) (q (q (w 0x1f4c2918053161a 0x4943f687fb1252 0x19943308117015a 0x1fd445d84ef0a12) (w 0xda400683490a92 0x22e424f84ad12fa 0x22e424f89a70d6a 0x2e82029c97d0d6a)) (q (w 0x195432c858f0592 0x98c4ab861f12ce 0x1fec49486650fda 0x142c57f86610fa6) (w 0x34460088990fd6 0xd2445d8053094e 0x1ad44be88b906ba 0x1964164833880a7)))) (q (q (q (w 0x24344ba861f12ce 0xc6c3a3873f0dee 0x2de58c865480cf 0x1ccc1f886d70f79) (w 0x1fac3c889fb01c6 0x16444ab89750ff2 0x163c05b87fd12ce 0xd2424f80670af2)) (q (w 0x2bfc3e981590a16 0x22ec35a897d06ba 0x1fec2a487a70fea 0x19943f689a71252) (w 0x1ad44be88b90cc2 0x187c240413d9176 0x4ec4ba80b503c3 0x1b8446986a30f12))) (q (q (w 0x253c4a287f90dce 0x15fc0c182270fd2 0xd242bb849f00ce 0x1fec4be86b506d2) (w 0x19943f6831b0cc2 0x15243d381591176 0x25d2033c7f50a46 0x1cbc586890d12ce)) (q (w 0x129c256855b17e2 0xc6c0ac852300ce 0x1fec49487d307e2 0x4a44e2804b0fda) (w 0x14243328661022e 0x25f435a8053027a 0x15243d387f51176 0x7844ba40539172))))))) (q (q (q (q (q (q (w 0x1cfc253890d0142 0x1fe43958b73161a 0x148c18d89510b9a 0xd1c1f183990aee) (w 0x181a033c35d074e 0x5d45f640b584c6 0x24a403387d30182 0x198428385010fda)) (q (w 0xd1c00689310cca 0xd7402983a7075a 0x25f435a88b906d2 0x14e2a487f51176) (w 0x19e4de8b331391 0x181409dc9530bcd 0x4f63fe89670b22 0x19c0acc49b1135))) (q (q (w 0x4f4225857712fa 0x15243d384090b9a 0x1fec49487f90fea 0x10d435a88bb08aa) (w 0x2c8c1f241e180a6 0x4f40f0835d09ae 0x25f43fc84090b9a 0x10d42a487a70fea)) (q (w 0x1ad422a89290ff6 0x4f602988bb0a06 0x294a0f0c41507c9 0x25f4281813d1356) (w 0x1ad445d80530896 0x4f6344860480a7 0x2e1a1d2c2970501 0x15d45868347158a)))) (q (q (q (w 0x14c3fb8367074e 0x1ad4225845512fa 0x1dfc3fb44099176 0x12a220ac97d00a6) (w 0x2e6a248c4a31762 0x191c3f5878305aa 0x259c3de80d11802 0x2c3443c8a010ffa)) (q (w 0x60c24884ad0812 0x15d42c2858d0b1e 0x14c3fb83670ff6 0x22ec1d683a70d6a) (w 0x105445d866112fa 0x1b6c2bf40538d6a 0x17c411144098562 0x15261148b20882b))) (q (q (w 0x156e3be896b0c09 0x17a42bd82130b89 0x1a2649c888d0eaa 0x12a2351c35d07dd) (w 0x2a400646a596fe 0x1ad65f083ec8d5f 0x12ac253838506e1 0x2c8236dc4570daf)) (q (w 0x1422346c23d0d1a 0x6845ed43af875e 0x1b9e0d182c48dcb 0xfac1b3804f17b1) (w 0x70c0d4470987da 0x12a2397c5850b1a 0x1cde1b489b508da 0x8bc424841d0f65))))) (q (q (q (q (w 0xd9c2c6473f8462 0x22e61c4810c9133 0x5f40df82830581 0x12aa45dcb050356) (w 0x6144b146a58d4a 0x15bc3024185831a 0x234e1ae8066831b 0x163c30f8a870bd1)) (q (w 0x10ca46fc65d0cb2 0x25a430444338792 0x25463648218929f 0x5624a9c2630559) (w 0x1b0c10c415988da 0xe441c384a88d87 0x25ae2568ad692af 0x2c824bac6210c91))) (q (q (w 0xfc42f5497d845e 0x122e131848a934f 0x86417d81831729 0x261a529c6c90d22) (w 0x168c2c3498786c2 0x96c18c82fa950f 0x15a4299813495af 0x15945d285669633)) (q (w 0x60c4dc4b3380a6 0x2dce1e183b09373 0xdca5cac98b0ca9 0x17343394b9b870e) (w 0x2f861c283729743 0x1e9a5f8c56f0c0d 0x24025fac7ef00de 0x17b25fcc05309a6)))) (q (q (q (w 0x2fd43f44bfd87fe 0x26264c486789803 0x1a143604c03862e 0x198c14046c183c6) (w 0x11bc2314c05861a 0x177227fc4ff180f 0x17d42fd8c098796 0x3036182821e9817)) (q (w 0x92398c7310c95 0x2b641b74c0f86d6 0x30461a4858c86df 0x432609c46f08bd) (w 0x12a422f402d805a 0x7140df8224982b 0x23ee1cf88fa982f 0x1eee3f384c50f75))) (q (q (w 0x306642284c50f8d 0x17ea4abc9570b75 0x1cec2b84c1b93ae 0xe7c1f04c1d8d0e) (w 0x308622c86d6983f 0x1f72611c1a1058d 0x20b2612c5110a46 0x198c3524c278c42)) (q (w 0x15944ec85388d4b 0xc340548c049853 0x30b62b7880c9857 0x21c04783cd00d5) (w 0x30c61858226985f 0x89a0cbc1970449 0x65c0c04c33834a 0x1a61e88068832f)))))) (q (q (q (q (q (w 0xf461a083430a71 0x276a49dcc251275 0x161c3fb49db87a2 0x30de1f587ee986b) (w 0x30e62538a1f01d1 0x3261dc1a50449 0x88c0f281eb032e 0x198c2ba8586832f)) (q (w 0x10842138346987b 0x310600f8224987f 0x91c621c2430301 0x19641c88a4c988b) (w 0xd0c5274c478cae 0x293e623863908ee 0x6dc14683bb1449 0x19cc33885e703f2))) (q (q (w 0xd142174a258bd2 0x312610d82be885f 0x17a2625c3fb0aad 0x313e1188c4d8b22) (w 0x3146125824d0301 0xaaa629c0310219 0x2bea04bc289012e 0x1a0a144c34313ae)) (q (w 0x168c2fa42ab8d66 0x2bee4eb85628beb 0x13da62ac39f0fe5 0x10a41a34c57873e) (w 0x159423d8c2898b3 0x316e2e6873c9853 0xdc209ec13d0af1 0x31762318ac10012)))) (q (q (q (w 0x16f2450c5cd1141 0x317e32981cd0722 0x1b440c9817704d5 0x4c04d86850d76) (w 0x1b8410c82fb05fe 0x77419b86ed10f6 0x1b8401d82fe82ef 0x77419b81770dda)) (q (w 0x1b460ee85c482ef 0x161a630c5110fe5 0x13409b4c638b56 0x319e20d83ea98cb) (w 0xca6194817f0655 0xcae0b082d11511 0x223e2b7888f0f39 0x16f238cc43d0e31))) (q (q (w 0x82c4994c69871a 0x31b627e84a298d7 0x31be25a84bb0f91 0x31bc3e884b71099) (w 0x20cc26287c498df 0x31ce26287bc98e3 0xa5c30980b10505 0xe3420a85b88c27)) (q (w 0xd0c1a28430882b 0x31bc638883a98eb 0x31de14b82be98e3 0x142263cc8e30ce5) (w 0x28a263dc52b0756 0xa0a63ec4a3070e 0x31fe16282bf0152 0xfaa640c1d30439))))) (q (q (q (q (w 0x12d43f84c83826a 0x321e07187f0990b 0x32261a0871111d5 0x322e20c842b17e9) (w 0x10f45c5876f0c15 0x32360e182248edf 0x10541f64c8f8392 0xec442f44159736)) (q (w 0x16bc6054c918682 0x128c1c3865c9927 0xd2e1a58b00992b 0x1fd2580c3890069) (w 0x1aa64bc7a702c6 0x26cc2b44c998092 0x327606181149937 0x13fa53fc49d14fd))) (q (q (w 0xc8c5f244ff815e 0x2e2e2a08b8a97cb 0x1c1a611c0e71845 0x14f458947078a86) (w 0x2bde1c58af68a7b 0x2bb2589c4d71929 0x1c3844aed8a86 0x244e0ad89128e13)) (q (w 0xd2a649c17b1925 0x15141a8434b869e 0x1d162a2874486a3 0x3b6076800901dd) (w 0xd62077c5411719 0x19943524b8d89ae 0x312e29f8c4a8d4b 0x239a491c5431245)))) (q (q (q (w 0x150448c48e782c2 0x1c662a087189233 0x2c1220ac9810829 0x15bc2bd4c958342) (w 0x89c027896e993f 0x2fa24b7c3eb044a 0x1f62650c0230b06 0x7c23d2c7a507fa)) (q (w 0x1fca651c04f0402 0x2e6c1f24ca58cc2 0x329e1a085dc9737 0x32a611281950301) (w 0xb02655c58f1815 0xdc42544cad8526 0x68c0ca8932995f 0x329e65385ba9963))) (q (q (w 0x19f2659cc9106e5 0x2b642de4cb5809e 0x32943fd45bd8b0e 0x32de02f808c994b) (w 0x195a1dfc3bf0b3d 0x24ec48c459f8b46 0x195c14b82c09233 0x32ee13885749973)) (q (w 0x2166428859110b1 0x20ca1b7c36f0b19 0x32f6425883d1716 0x172265fc6211071) (w 0x18cc30e4cc1873e 0x330e30f861c8c67 0x4c2662c1e511a9 0x14044c74131814e))))))))) (q (q (q (q (q (q (q (q (w 0x332607182c0998f 0x2a82643cc870f79 0x68c2de4ccb894e 0x333e1368180999b) (w 0x2152668c4710c71 0x7d435e4cd38c42 0x32e06582a483eb 0x2d6266ac47b00cd)) (q (w 0xfaa5acc5b9071a 0x16443244cd78ac2 0x336e22a8a1e99b3 0x26424aac9551895) (w 0x1a5c06c4c4b8642 0x1d744cf46978cfe 0xc8c136830c8ebb 0x337e2e687f899bb))) (q (q (w 0x9ec57e801f0581 0x66c66782c099c3 0x2d2c3824ce3803e 0x339e0d0822499cb) (w 0x129c25583851349 0xe341c5865c99d3 0x134c27380ea871b 0x9ec136863899d7)) (q (w 0x33760938cdc99db 0x9e418680a70581 0x33c607187bc99df 0x1d12679c9690c0d) (w 0x6541124745887a 0x329e6538c0a99eb 0xafa67bc0e50581 0x13c1f54cf98346)))) (q (q (q (w 0x1e2e3c586e899f7 0x2e2a67ec4190bf5 0x1fba3cfc7f30f3e 0x2ea432e4cff869e) (w 0xaba681c6571a03 0x31e43034d0584c6 0x14a4295899698f3 0x341e13782be932f)) (q (w 0x2c0a3a2c56f0e89 0x1d2c2d04b038b46 0x34262b7883e8e97 0x342e413839f1079) (w 0x892686c423068d 0x4643e94d0f835a 0x344e2a187ee9a23 0x17ea4a8c9510cf1))) (q (q (w 0xe2c42d4d15883a 0x1d846274d178706 0x11dc31d47618462 0x346e118833a9a33) (w 0x34760d9828f02f1 0x1c17582e301d1 0x11dc31b4d1f8016 0x514030853688ef)) (q (w 0x1c7465e4d218292 0x18b43698774997b 0x1b42135c28b04d6 0x71c12846d38b9a) (w 0x2a22691c08d0112 0xffc5334a8985a6 0x1a3e34784f69a4b 0x83610682070119))))) (q (q (q (q (w 0x1bfa693c50b0295 0xb7455e4d298a36 0x29ce18e8a72957b 0x1dd2200c40115e5) (w 0x147c52d4af39696 0x147c28d87049a57 0xa3c579862c9a5b 0x34be539867295e7)) (q (w 0x34a2505c4c11415 0x37c1624d298a3e 0x34ce2ff8c7e9a63 0x3076310862b1839) (w 0x1c12523c1a5148d 0x4c0c94d358b32 0x5c0c841938432 0x161c64785bc9a6f))) (q (q (w 0x34ee091800c9a73 0x34f62f486410ce5 0x64a69fc0550289 0x11126a0c6830d6e) (w 0x1712222c4f108ce 0x2bbc4f344f18eaa 0x1a1c696887d0f12 0x1cb45e383391416)) (q (w 0x2bbe43e86ed10fa 0xfaa5d8c3ad1761 0x8a45594d43875a 0x351e27386589a8b) (w 0x302a631c19918c5 0x17e26a4c5f50402 0x2e6433c4d4b8856 0x353620d85689733)))) (q (q (q (w 0x15a42b28533187d 0x354654287111a9f 0x13da6a9c23d17f9 0x275a2e0c6770b82) (w 0x6641124d55952a 0x286e50d8bbe9aaf 0x15a25dfc40d14d9 0x10343884d59987e)) (q (w 0x357633088ee9ab7 0x1a0a6afc1350ac5 0x16b460d46b78d6e 0x2b9426e85649ac3) (w 0x359623c814e9ac7 0x15942b384df187d 0x35a61318a589acf 0x10ce42f843307d5))) (q (q (w 0x2aca32fc5b30cbd 0xdec2d04d6b8462 0xd1a1bdc57b0afe 0x17e449b85a1879e) (w 0x353454289b6926f 0x35be26085529adb 0x23aa4c4c1dd1311 0x26dc2b448eb936e)) (q (w 0x35c62998535026a 0x159c2b48535136d 0x35d623a89369ae7 0x2f4a6bbc4ad0ac5) (w 0x1c842644d799a52 0x8b410c44c98d62 0x2c2a358c8c3030a 0x1c862fc85fb0bae)))))) (q (q (q (q (q (w 0x1c8462cc42318b1 0x35f60ee82fa9af7 0xbfc17d809b16a5 0x311c14b8a4e96a7) (w 0x36062b7860a9aff 0x29026c1c0db0019 0xc40884a41839a 0x361e0c1857c9b0b)) (q (w 0x16962d284290bf5 0x228a6c4c2310f29 0x13a432e48a38b22 0x17226c5c2e90b52) (w 0x36362b787990ea2 0x363e343874d06f5 0x36461498299057d 0x364e20c8b6b16d1))) (q (q (w 0xde62bc83790c8d 0x15a2541c52d1505 0x24de2b389e9126e 0x286a4e3c9c70ce5) (w 0xe7c3a14a1b8452 0x36560ca8c7e8e87 0x359a6cbc9b70ac9 0x275c6b94d6782da)) (q (w 0x30fc6b94d998a66 0x1f5616987d49b37 0x302a6cec43d10fd 0x9044ae4d9f83ca) (w 0x368611287e892bb 0xb3c11cc2390679 0x3696023814c9b47 0x17d26d3c5110ce9)))) (q (q (q (w 0xd26d4c20b0406 0x40c1524395872a 0x36b623d8cec9b57 0xbce43e86ed05e5) (w 0x14446d7c3fd1049 0x2a5a6d8c5550ab2 0x9342fd4a978a22 0x1efa6d9c41d0b5e)) (q (w 0x1ef23dfc971176e 0x91467a40d381a6 0x2ede175865892e3 0x36d60c5834f111d) (w 0x1eaa6dbc3fb1109 0x8bc6dcc7b905a6 0x29926ddc33b0672 0x13c5664a6585a6))) (q (q (w 0x28c61188a30959b 0x24aa6dec5110f61 0xc843f14dbf88fe 0x148428e87049b83) (w 0x1fac53287fc8a3b 0x299616d8a728a43 0x19726e1c3210f15 0x1b7c16f4dc58592)) (q (w 0x209408c87d885bf 0x371e0ce8c7e8dbf 0x19726e4c3770891 0x92c65b4dcb8b46) (w 0x37360308088996f 0x9c06f81a7181d 0x373e1f88090981f 0x4526e8ca731a59))))) (q (q (q (q (w 0x107465b4dd39b7e 0x375e03081469bab 0x37661ea8be718c9 0x14be29780c5028d) (w 0x2cba6edc0c30215 0x9c46644b2f85ca 0x30c0874ddd85c2 0x1dce1bf87729bbf)) (q (w 0x17b26f0c2311511 0x1540444de39786 0x379e67686589bcb 0x47a6eccdd90295) (w 0x360a08fc6810d3a 0xfdc6b7468181be 0xbac31886588d3b 0xb4c25a864c9adf))) (q (q (w 0x2ede31a8bb69b07 0x6024c5c98b0cb9 0x1f9a6f4c3250646 0x31408747d58faa) (w 0x10f43054deb89c2 0x8240a34ded84c6 0x1640434209864e 0x167a6f7c101162e)) (q (w 0x1bc0b24df18c62 0x154c1f9843e82cb 0x304221fc69d1246 0x10e437d469d8306) (w 0x124c04c86969823 0x77c21f4697892e 0xe7c28883510b92 0x1c6c43e872d096a)))) (q (q (q (w 0x77e3cc87510f36 0x327a0fec1fd0301 0x12d444043518316 0x20c03e83d4887f) (w 0x37ce0ee881c80fb 0x26425fbcbf70f4d 0x5843de4df58f12 0x1f0c262882e9bef)) (q (w 0x37ee26288209bf3 0xff43dc84c50f45 0x37e62aa85571bf2 0x37f62a3893b13cd) (w 0x1f9a6fdcdfb0f81 0x148c3f14dff8a46 0x38062888df88fc7 0x1ef25ddcbbb0ff9))) (q (q (w 0x31fa0afc7a702be 0x32fc33a4e039b22 0x30646d84e059076 0x30666fc8e011b7a) (w 0x16326fcc3c300a1 0x12a2700c2b90942 0xf2429b4e07970e 0x382e02b808a9c13)) (q (w 0x1422706c3ed17e9 0x11b44b94e0f8252 0x28041b383ed0952 0x384e4f288549c23) (w 0x23fa703c3671c0d 0x31a452e8af91762 0xd9c5a18b87112e 0x5f46e348978b7a))))))) (q (q (q (q (q (q (w 0x371e70988569763 0xd9c52e84711581 0x38561b384a89c27 0x226a70bc5911121) (w 0xa5c1414e1986ce 0x38761e283e69c37 0x277270fc5a71815 0x278a4eec021093e)) (q (w 0x378c2f549e381b6 0x332430c84a69bc7 0x11cc4954e2181c6 0x38c66484a7021e) (w 0x31fe5278c7e9257 0x2e82711c0230355 0x2e8642788510c42 0x38960ce81c90b0d))) (q (q (w 0x1e92713c3ad0019 0x38a64f388850a46 0x38ae3e084b71029 0x176c2ec83cb0419) (w 0x38b631088928bb3 0xda717c04d0cf9 0x38c6043808d071e 0x32e260fc543183d)) (q (w 0x14fc5054cb985c6 0x282e14c8cac8a7f 0x3542656c3431ac1 0x15146da4d5182ce) (w 0x150e2a18c568a8b 0x1dba1c5c38b1645 0x92c6bd45418a82 0x14ee29d8a968edf)))) (q (q (q (w 0x10ba07ec0fd1bdd 0x8040c0442f8686 0x1c944b48a9e952f 0x10e412f8a5a953f) (w 0x2c9430385cf0ba2 0x1d54310856f0da2 0x2c8e3cd876b0f3a 0xc3262bccff0fed)) (q (w 0x13b267fc11704b2 0x14226b0c56913d2 0x36d62b28d7b88da 0x15a26f7c50b1acd) (w 0x14a42958c3f0e22 0x137c5724e339ace 0x27346b044df8aca 0x4644bc49cd8ad2))) (q (q (w 0x38d613c800c92f3 0x20622adc56f0ab5 0x216240ac815096a 0x2e8271bc89113ca) (w 0x329c4994ba18636 0x2fde5fb87f4994f 0x371a71cc50b0dd1 0x283c3eb4dc79c6e)) (q (w 0x31ac6534e379032 0x302c6468ca698d7 0x8760ca821c991b 0x38ee310856f18f1) (w 0x2e8640d8ba10fc1 0x36523ddc7bb0fbd 0x70c44b4d9582fa 0x70e5a188991c0e))))) (q (q (q (q (w 0x1f4c3f9851912f1 0x26cc4ea48978fda 0x2aba210c421187e 0x54c3d34979895a) (w 0x21220a9c7bd0fa6 0x20de42b8837096a 0x296a40ac8151041 0x26e42bf49d58c4a)) (q (w 0x12a421a83490c16 0x34443f949b9894e 0x381e13c8cf6955f 0x33da71ec1e50301) (w 0x16444ba4e3f84fa 0x219443587790f9e 0x39066e3887d098a 0x21ca48ac0e51229))) (q (q (w 0x1540b84e4385ba 0x6aa722c08f0116 0x8c410c4e478382 0x1f2c71687ce9c93) (w 0x1f02725c2dd0f9a 0x198440b416182c2 0x1f3418b8abc9c9b 0x392c7204e4f903a)) (q (w 0x3944e94e4b8a8e 0x17345124e5184f2 0x191432184bd10d6 0x3904725875b0f12) (w 0x198c512c54710fa 0x1f1c16e8e169c83 0x393c3308511107e 0x37dc43e89e70dda)))) (q (q (q (w 0x2d2a512ce41144a 0x1c142a68ab3178e 0x1bb43c4840115e2 0x1e7418b887d1272) (w 0x13046fd886b10ce 0x151c7208a25097a 0x24d44e88b2890cf 0x38b43fd486b81b6)) (q (w 0x1e5249ac7f90fee 0x34b46948a7317a6 0x2ec08849d193ce 0x21446728c4c944b) (w 0x18fc31085cd0802 0x1e12428c4c1097a 0x20d42c887858b9a 0x1e1642c87849653))) (q (q (w 0xcf45a58d2d1535 0x182412c8cc90592 0x38c25384350f0a 0x12b45e388511652) (w 0x1d6c37684c1096a 0x1e644b4887d0f12 0x2a7431588508f0b 0x1e142a6887d0eb6)) (q (w 0x129c21a8b268f0b 0x334c42a883701c6 0x24d42568785109e 0x198c3c2c8670a8e) (w 0xce418b881e90a3 0x2c1242cc6430c42 0x2eb249ac2c70162 0x224c62685ed080a)))))) (q (q (q (q (q (w 0xb6c43e875b0b22 0x284c7264b279c2e 0x8dc5e3888a9653 0x147c28d84050476) (w 0x279c4428ab30dda 0x2c9a594cb2910fa 0x2ca43fb8e17066a 0x232593c8510f0a)) (q (w 0x1fe2594c16700aa 0x2d2c5834b27964e 0x10040c18705058a 0x10065e38591124e) (w 0x20fc18b85111321 0x15444504c4d9036 0x1d0462685910802 0x1e6c376875b0f12))) (q (q (w 0xd2426084bd10fa 0x1fc407184ad0952 0x38c2538455096a 0x2c9c25684b50fe2) (w 0x100643388510f0a 0x18fc33b85bf0af1 0x1e6c29d87890e82 0xc5c28889ed10fa)) (q (w 0x1004427881d1082 0x12a421a84550692 0x12d43f880e3094e 0x21443c28b27095a) (w 0x1e7c3f8440190ce 0x1b0c19d45bf8ff6 0x2e40b3810a8c7f 0x12d425387f08d87)))) (q (q (q (w 0x391c0454785895a 0x59c0a2479f941a 0x56e0ad87d290a3 0xa4c14a81511a7e) (w 0x12d42df48678506 0x283669d815a8b7f 0x38c2200c4010ff9 0x25e427a417182e2)) (q (w 0x25e6458872713ce 0x1872593c0ad13a5 0x22d40774c4d9a32 0x334e23f814c916b) (w 0x118c1a1846d195d 0x131467889b8995f 0x279c3a0876b095a 0x1fdc3fd89290f36))) (q (q (w 0x110c1de8b969373 0xc7454f878d0c0e 0x1dac3cc8e05197e 0x20e443e87890f36) (w 0x1b6207806c972f 0x32fe3ee893b1b85 0x130441a856f172d 0x279c44184b5097a)) (q (w 0x32672c5471276 0x2e5c4414d199ca2 0x20d441c85110ade 0x284c25a84bd0982) (w 0x34ee21e8d80972f 0x191c16d859513a1 0x21c431089e5178e 0x34fe43e86ed0f36))))) (q (q (q (q (w 0x8e2657ccaf0dad 0x12d4509423985b6 0x370e49187ee9b03 0x1e1421a89ed140a) (w 0x131444183f119e2 0x36043f88a130a22 0x33d61238cf49c0b 0x28826c0cd810fe1)) (q (w 0x91c10e4a218732 0x1e2c2608d78843b 0xc5c69f8ab3178e 0x3722716c87d0dda) (w 0x8b45e989d10dfa 0x279c559851b178e 0x21f437684b5110a 0x17fc40b88b10e3a))) (q (q (w 0x222c1bb857c8dfb 0x2ca43d8488b94b6 0x8940c1888b046a 0x32594c22907e2) (w 0xb6c3e38b29114e 0x2f1c19c8abd0592 0x1d0449d851f0a36 0x279c4428ab30dda)) (q (w 0xc5c2a3887d0f36 0x1fc425a86fd0fd2 0x222a37ec817107e 0x8ac1168b530426) (w 0x2acc5e3851b0672 0x1d0443e86ed062e 0xeec33c86910f36 0x17fc15389e7110a)))) (q (q (q (w 0x34a433a488b907e 0x2f1c19c8bd30c86 0x1e2437683171566 0x222c453c4c110fa) (w 0x1fca445c8170fd2 0x34fc41c4b299c0a 0x309a41ac495106a 0x2bac3394aef95de)) (q (w 0x19945944aeb8c8e 0x2af43368880984f 0x21f437689e705ba 0x381671687ce9b93) (w 0x38c6e487c10f96 0x2c845e38d789b93 0x63440f4e2d9036 0x216433a83171036))) (q (q (w 0x229e453881e9c83 0x3904453818d1c59 0x1e2437684c110b2 0x229e3cd876b10fa) (w 0x22ec0688dc91069 0x1fa4284843514c6 0x279c28588b10e3a 0xb6c1ba89d0906b)) (q (w 0x2d742c788910e56 0x22141f88835178e 0x2ca443e86ed0802 0x219241acc270fd2) (w 0x22ec0718dfb1c0a 0x12d426287f1122a 0x151c3f48835095a 0x34ba41acc271652)))))))) (q (q (q (q (q (q (q (w 0xdfc2f98d2d0b96 0x279432382db0b1e 0x1de41f887890c42 0xf94577486590fa) (w 0x2bac0f982250dd6 0x8a416d8c8d0bf6 0x207c18b8ab30672 0x279c3c486ed10ca)) (q (w 0x21f43bc888507e2 0x171c0ec868690cb 0x18841ba881f1a5a 0x191c39582db0cd2) (w 0xe645ae858f1122 0x1d441f88bc710ca 0x279c44286ed0ef2 0x25ca432c87d0f32))) (q (q (w 0x274633e83eb0896 0x20d251ec0b11479 0x21962008c2710ca 0x88c1148ab30fd9) (w 0x38c6fd4aef809e 0x19d421a83170f0a 0x216425a87f11c82 0x20a456a835a9a5f)) (q (w 0x2444359856f1036 0x1c3c43e8789164a 0x172c499435b9162 0xc5c55986730452) (w 0x10d44e8835b103e 0x142c2a5851f0a12 0x12f442c8aef1a5e 0x1e243768cf50982)))) (q (q (q (w 0x343cd876b10fa 0x12d43f884ad122a 0x2ca4613883510ca 0x298c45d435b8802) (w 0x20d64b983ec8a97 0xd6e594866106b5 0xce2d88033072d 0x129a1cbc97307c9)) (q (w 0x12d426287f1190e 0x30944f385b1895a 0x48c6fe4859824e 0x339441c4865801a) (w 0x219425a88f91062 0xbdc1ad82a71a32 0x30944dc84649267 0x24cc005812710b2))) (q (q (w 0x34fc421485986b6 0x152a41fca13107e 0x13142d887f119e2 0x21643f4883f096a) (w 0x26e433e8e288b63 0x12c0938bd5184a 0x10042d8835b009a 0x210c47b8cbe907f)) (q (w 0x210e17b8547172e 0x20fe1ad883f10c9 0x1f6e25a88690fb5 0x1f1c3e787590f75) (w 0x8a43ed84a701c6 0x151c02581270446 0x131425685b106b6 0x253425345b1907e))))) (q (q (q (q (w 0xd6c15385b11086 0x26e22d8c83f095a 0x11940068127184a 0x199c1ad85b1015e) (w 0x4b4097800c8b63 0xc5c0ee8b988eb3 0x27123ddc5471c6e 0x2f544428e2907e2)) (q (w 0x12c09487bb0fd2 0x286c3ca47cf822e 0x1fa42a38e37062e 0x1f3c00681250f76) (w 0x24aa3ddc759022e 0x88c0b98229160e 0x31cc45387e917aa 0x321c3768785086a))) (q (q (w 0x1fc426284ad10fa 0x4a40258547096a 0x12d43f88915001a 0x16c43ac87bb095a) (w 0x1ec22d8c35b0802 0x198c2d847599b5e 0x16c46c086fc8f63 0x284c44546fd8f62)) (q (w 0x25e23ddc5b10f62 0x45c67887cf8a22 0x16c444586fd06b6 0x1eee3dd84c50f62) (w 0xfc46de89c51b61 0x21f444289e70e5a 0x1f3c55988168fb7 0x8a43ed84c519e2)))) (q (q (q (w 0x340258bd50446 0x1eec37e835b022e 0x33da3d8c7b10802 0x2bc5ad87bb989a) (w 0xd6c37e87b1015a 0x16c433085730b62 0x24a40ef87ee86b7 0x1fba0efc7f30fee)) (q (w 0x77c3f845b18a86 0x2240188aa283bf 0x56c02a81df083a 0x5442a38df7192e) (w 0xd6c200800d0fd2 0x1fec57687ee83bf 0x2c9237ec7f30fee 0xe1445c47b192ce))) (q (q (w 0x1bf420e83ed06e6 0x1fc406d80b9096a 0x77c6fb8c9702b6 0xd6c0a884010a8e) (w 0x259c18b853a83bf 0x1f3e3f987fb0fda 0x1f6e2a38c51192d 0x337417088670585)) (q (w 0x33ec046879f0fb6 0x346578055083a 0x56c2a38c9702a2 0x1f3a3cfcdf701c6) (w 0x10040ef879f1ca2 0x49c50641df86b6 0x28c086479f82b6 0x341b983850712)))))) (q (q (q (q (q (w 0x34420e8e2f07da 0x1fc42df84b50dfa 0x151c64b8df702a2 0x32bc20e89c48b7f) (w 0x38c2a38c97001a 0x16fc0718b271bee 0xd6c20081df1bee 0x16fe5b687ee83bf)) (q (w 0x296c46182db1121 0x26242e88b990136 0x18a41de831703ba 0xc5c29d86770c56) (w 0x1e243968c610aa6 0x1fb43f984b510fa 0x1fdc2ff82a70fe2 0x10d45e286d68dfb))) (q (q (w 0x144450184f50732 0x26242e886b0907f 0x46c315831703ba 0xc5c41f853b0cee) (w 0x21f43c485ff18c2 0x1e6439286790d92 0x38c3f687f30072 0x1004153800d0dfa)) (q (w 0x1fdc2a38c971bee 0x13e2358c35b0237 0xf940028399023a 0x3643f78699083a) (w 0xd541a787f30fda 0x12d424984950692 0x2cc21a84590fe2 0x24c13e80db0172)))) (q (q (q (w 0x1e6438d87250d62 0x1fdc07986630f36 0x1fa46fb8c9702b6 0xd6c2008547054e) (w 0x1e7c08d411d83be 0x391c085411b86b6 0x29c0518a610586 0x37dc3f4811b015a)) (q (w 0xd6c0a881df023a 0x46e1d683e48147 0x38c4e9411d883a 0xd3c08e87ee83bf) (w 0x4434b411d8692 0xe425a811d092e 0x4740ef87f0823b 0x1994433879b0e36))) (q (q (w 0x325c20082a7001a 0x1fdc6fb80f30a8e 0x37da08ec35b0146 0x2c8c32341df90d6) (w 0x1fa443e877912ce 0x14221aac4b50fda 0x21e428586d7074e 0x1fc43c58457122a)) (q (w 0x1fec3f68355062e 0x37dc08e80db03be 0x19841ad80a30fee 0x28c0ad88f10146) (w 0x15bc66040a386b6 0xc42dd8c0a823b 0x33d45ea894903ce 0x325c1248df702a2))))) (q (q (q (q (w 0x24a43d841df8a8e 0x9e405984350ff6 0x3405c80db0fee 0x1f3c1aac15b1bee) (w 0x10041ad80a303be 0xf242dd85f68d2f 0x82c0a385370682 0xb84690832700be)) (q (w 0xb1c1608453032a 0x1a5c331827d0166 0x77c00680db0172 0x37dc64b815b0492) (w 0x28c1ad81510a8e 0x26b400641df8802 0x280c1db8a5a8bef 0x1c9431586290aa6))) (q (q (w 0x1e6444088910e5a 0x6040f9851110fa 0x65416482e10fe6 0x2bc3c282c70582) (w 0x9242fb80ad014e 0x45c6fb8c970fee 0x28c1ad854703be 0xc468641df8802)) (q (w 0x1544a4852f011a 0xd521dbc24917aa 0x325c0ad83b70cc6 0x28c0ef8df70a8e) (w 0xd56200835b02a2 0x1e2c33981f71a55 0xc5c60182d90872 0x259c21f86470c12)))) (q (q (q (w 0x1dac43e87890ef2 0x107436b443f8f36 0x10fc18b87f115d6 0x924059825912ce) (w 0x1e243bc80b901b6 0x343f687fb10fa 0x325c0ad8151076e 0x10040518df70a8e)) (q (w 0xd6c0ef87f706aa 0xd241a785be86ab 0x10d422b87f10926 0x343cd871b06aa) (w 0x56c3fb8151076e 0x28c6fb8547192e 0xd561ad81df0802 0xd5425689151909))) (q (q (w 0x325c0ad83b7001a 0x10040a88df70a8e 0xd561ad80a303be 0xd5422d827d0165) (w 0xedc00680db0172 0x37dc05181510802 0x77c0ad8547192e 0x77c0ad88f106b6)) (q (w 0x110460840a386b6 0xd5605187fc83bf 0x2f6a1adc41d1a85 0x2c4221fc0070cca) (w 0x10fa2dfc05309a6 0x271c344443f8342 0xcec37786f3121a 0x24a411883210b9a))))))) (q (q (q (q (q (q (w 0x17de3fb87d30ff2 0xec2304c98d00a5 0x1a261f783ed081a 0x1d3a34bc3a7136d) (w 0x1a32358c6d30b9a 0x158c369c7a707e2 0x14b40b587ed0ff2 0x18240a887e90bee)) (q (w 0x17de0298901136e 0x26dc2fb8cc7142d 0x14c480843f177e 0x19842ba8b790cc2) (w 0x19a2fbc6651202 0xd941a3852b15f6 0x129c66d84a90896 0x17dc07384d30b7e))) (q (q (w 0x17de47785bf80a6 0xda4304cd130fe5 0x17dc07384d30952 0x95a2dfc0530b7e) (w 0x261c39545f7838a 0x1bce0298a170832 0x1fe411885910d61 0x24043fb856f0de6)) (q (w 0x2de43fd85bf0ffa 0x24043f686610aea 0x4f2358c43f0fd2 0x1ac209ec4850912) (w 0x26cc02944858cca 0x122420689c28913 0x39c1b484a900a6 0x112c56e4489890a)))) (q (q (q (w 0x14c4d98a1f0952 0x1fe472187bc8d63 0x159c2108bf48de7 0x135425686f302a2) (w 0x30fc5fa46f380a6 0x39c02986f30ac6 0x1fdc1a285bf0ffa 0x1ac42958c950fd2)) (q (w 0x39c00480530912 0x38f2244c661090a 0x1bce1128227038a 0x296a244c6650911) (w 0x19343f6862903aa 0x21ec43882190c96 0xb7419e86ed0de2 0x8a42eb8181050e))) (q (q (w 0x66c4ab88cb1362 0x1ff40048b050306 0x107c1da83410fee 0x19845728151095a) (w 0x2bec26a87bd0b7e 0x39c358852b068a 0x12243f4848500a6 0x1f4c190890283ab)) (q (w 0x19940ea44898ff6 0x15d42c641d5887e 0x2a4c1b68455087f 0x75624281d5034e) (w 0x39c5e0445591de 0x7543048455090b 0x1cdc23189b483ab 0x317c16144558012))))) (q (q (q (q (w 0x16fe44c861b0b16 0x186e2c882dd1569 0x4d4358c4a107d9 0x26ca37ec053089a) (w 0x1fa2395c49f118e 0x187415d8227112e 0x2f3c14f853908f6 0x1cac251856306ba)) (q (w 0x1bf4331805319f6 0x18240ea80e5001a 0x18ce13886328e57 0x27f23a7c62f1465) (w 0x1ea41128223032a 0x1e160a8861b0452 0xaec30d82291325 0x14cc23d81530c3a))) (q (q (w 0x1d3c3fe87850aca 0x103409a89b30c66 0x1cac1f8841b0826 0x1fe43de85730dfa) (w 0x38c3fb8609001a 0x23bc0ea805301ca 0x11344cc461b8cc2 0x18ea319c40d026a)) (q (w 0x38fc30e84d30996 0x14c13e845916b6 0x1bf62268b408c77 0x3437e87871331) (w 0x75431985730c76 0x23bc029861b1336 0x186e33086090cc2 0x1fec31dc9410ff1)))) (q (q (q (w 0x17343b046fd8fee 0x123c3cb818c8e57 0x4f43be88870ef2 0x16443fd892912ce) (w 0x754006413d8ffa 0xd2421a8a2a891f 0x28e40c686470ec3 0x1e3c430879710e2)) (q (w 0x1e162c8856f0f12 0x10d40c6479f9536 0x1ec655480668f53 0x134c3fe86210ab5) (w 0x1e7a2adc053095a 0x238c0c6479f8c42 0x13441ac47cf8ce2 0x210e3d484a2907f))) (q (q (w 0x1fdc3fc813d0fe1 0x2e44029413d8c36 0xfa61f4888690b3 0x14c265813510b1) (w 0x88c3f44859827a 0x1a444a287e890cb 0x1d94113881f0fca 0x1cf42f381830ade)) (q (w 0x1f962c885cd119e 0x8ce114823310c9 0x12c3fc86650fc9 0x142408b848f0252) (w 0x112c251834907c6 0xfc409e89150c36 0x4d442c80530ac6 0x123e42c80530ac6)))))) (q (q (q (q (q (w 0x14c27dc52b09f5 0x208434687b88fcb 0xfc420d815110ae 0x1f942b18565091e) (w 0x4f442c866500a6 0x2e84119875c891f 0x112c28481290096 0xfc420d81350f6a)) (q (w 0x213c33280530ac6 0x214c00684fb075a 0x14c42c8915091e 0x8ce09e861b03aa) (w 0x204c478831b0fb1 0x10d41ee83990a12 0x12b42ad88871282 0x210a1eec6210ade))) (q (q (w 0x1cf43ad83490f2e 0xf742b183f10bce 0x17343c2850b0ce6 0x16442b786210f3e) (w 0x1fdc3fc87fb0ffa 0x754029813d0466 0x1e9a09ec6650c36 0x106c3f682338d1a)) (q (w 0x26dc0a8856307e2 0x14c3fc8bbf1666 0x26f21eec13d0cca 0x14c09a89b71736) (w 0x134c46984a2891f 0x14a427e8501091e 0x75402983dd0a56 0x31f21eec13d0c36)))) (q (q (q (w 0x26f42b1848f89fa 0x2fe43d883430716 0x14c09e83dd1202 0x394006413d8c36) (w 0x75446384ab07bb 0x221a27dc60911de 0x1ea427d83490ade 0x188432387790f2e)) (q (w 0x12b426589b3026a 0x1fec30488ef00a6 0x63227dc7f70b22 0x164421a85cd0276) (w 0x13ec2b183f10fee 0x1fec31080530ff2 0x199a09dc61b027a 0x316a2adc13d0c36))) (q (q (w 0x4ec25183490ade 0x14c27d856307e2 0x164430d87fb11de 0x4ee09e87f70ff2) (w 0x1e7a27dc9bb07d5 0x1fe43fb813b0a16 0x4f430d88ef0ff6 0x16c09380508277)) (q (w 0x28bc0c0816f03d2 0x15bc2e6873d0b1e 0xd241f1800d0ab6 0xfc420d80e501c6) (w 0x28d459984a70946 0x19c23d84710c6a 0x4ec3fe84d31466 0x18243fc87fb107e))))) (q (q (q (q (w 0x14c09e88ef0fee 0x10c209dc61b03aa 0x21d466b413d8716 0x14c20c8a6d136e) (w 0x2b9c4d0455b91de 0x106453688e10ace 0xd1a30dc8ef00a6 0x156c4c7852916d6)) (q (w 0x14c20c8a6d0c36 0x1cd22adc13b11de 0xd7430dc9b1079e 0x2cc41f5473587da) (w 0x134c2688b688ebb 0x156c09d80530832 0x14044d583468f0b 0x1e144c7852b0a52))) (q (q (w 0x1ea62ad813b00a6 0x340c0824b1c15 0x38c4fa82e302de 0x11ec253865901ca) (w 0x23841f6853908de 0x27ec2d68bcf0b5e 0x14c20c81d5131e 0x156c20c87350eba)) (q (w 0x4ec3c2898f0f52 0x13ec253453980a6 0x1d7629c89008ab7 0x14236dc0e50db5) (w 0x22ec5828c8d0436 0x1e161d58c7b093a 0x1e1409482dd0911 0x26cc25687fd0276)))) (q (q (q (w 0x5440ea86db001a 0x198402984d50f7a 0x19943ae85390c12 0x26cc4d885d707a6) (w 0x28d42b1856709a2 0x1d7430480530276 0x31f44fd44898a72 0x122429589b309fa)) (q (w 0x14e4029813b0c12 0xe1c1b844898eba 0x275c4d98aa88f0b 0x10943ae85390c12) (w 0x14c09d8489083e 0x122655587bc8277 0xe9c38887ed0ff6 0x12b4477890100a6))) (q (q (w 0x24041f587fd02a2 0x158c47786650cc2 0x158a29cc0530ace 0x23bc029875d9726) (w 0x14c4cb85391202 0x14e609d890111de 0x1ea629c891b0275 0x1fec48183170fd9)) (q (w 0x1ff416e86610cca 0x1ef42b38151095a 0x14e4029856309aa 0x1f9611885e88f63) (w 0x207e1a3836318d9 0x1ec429585291366 0x1ec629c813b00a6 0xd8c2d4885b016d)))))))))) (q (q (q (q (q (w 0x28d42958529068e 0x4ec02987b109a6 0x14e63d486090a72 0x68c3d4cc8b0fd1) (w 0x1ec629c80530276 0x161c2f882250f51 0x14c09d85750f62 0x106430486610a72)) (q (w 0x1fe23d4c53900a6 0x19943f687a90da6 0x1b4e304853902a2 0x1fa411881dd0c7d) (w 0x1fe409d81830346 0x182433287ed0f52 0x1fa41188a768c7f 0x18fc2c382250b1e))) (q (q (w 0xfc409d8085062e 0x19943f687a90ff2 0x1b4c304853902a2 0x317c373463f8aea) (w 0x127c5fa87e911b2 0x134c2658b87187e 0x14c2ba863f0aca 0x24043d485390276)) (q (w 0x207a31fc6090cc2 0x18fc2ae852b0a52 0x4ec02989010c12 0x112c09a463f8a72) (w 0x15d40e184d314ba 0x4ec3d4853900a6 0x380432c46d38c7e 0x12a42ba8a5d0386)))) (q (q (q (w 0xd9c36989b31c26 0x18fc206813b0f52 0x267a369c0530a72 0x7743f647b1915a) (w 0x60c3d8c7ff0f62 0x3ac4908b050fd2 0x4ec0ea800b0096 0x14c31f841b07e2)) (q (w 0x207e3d487f90a72 0x60c0d187b10fd1 0x3405380ad058e 0x11b41f18509103e) (w 0x7545d28711170e 0x103420d813b07e2 0x4d43d487f911de 0x1ec631f80530a72))) (q (q (w 0x1d9437b8b210fd9 0x106c1f887ff133e 0x1fe429c80530c7e 0x142240fc1510f52) (w 0xf8c4908bdb0096 0x207c3f481a30b1a 0x23bc09d863f0a72 0x351c66648438aea)) (q (w 0x24d464780eb01f6 0x207c3f481a311b2 0x1594421845108e2 0x199409a85750f62) (w 0x75402986d311de 0x4ec31f87a90a72 0x297447e8c0683ab 0x14c2ae813b1702))))) (q (q (w 0x23f447746d38a72 0x18fc29c80530da6 0x26cc53c41d583aa 0x18fc206813b026a) (w 0x35740ea80530a72 0x29045d8413b83aa 0x14e609d87ea83ab 0x12b426a81510911)) (w 0x28d42b185670ffa 0x12263f6890100a6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(12,6937391252185562137352696987500616),(14,109412682498185),(22,65289410570967669760229511),(25,4888595568657767060404891605606545),(41,1835103),(51,75264561576132710451806408),(52,995390085313699978),(54,72845492303143909704466573),(62,71334740848004539675189385),(75,1378133375638200343),(81,74961887142613322434355294),(90,13651113095330338922551),(91,1121529363693281496),(101,4949432886693967323635782427803794),(105,83568722632727),(118,117659959230615),(119,12618090910408166268998),(126,75263638950656313262219403),(141,986402681496584331),(142,13355960679953819361322),(143,2139948428184489377798),(152,981870491076845706),(153,119859250954395),(154,123709286916303),(157,1499231),(158,75264561576121164908560528),(161,121508719665298),(169,85772108693537),(172,119311441748175),(173,10469777441),(175,83572548182049),(176,837753100084658209),(178,87046201142925664113098776),(184,554650336534722060719389507718),(187,282281158779341907734066233391),(188,222104838832168),(194,31131758528153741401669642),(195,13208413748962376736809),(198,1666395641519857746),(201,747804643539490373091471999016),(203,842272098177376402),(225,74962330121229603585056975),(232,70124486732194071539032209),(234,8929264587446643253417),(239,34759827421229969580310534),(240,1085481323207401670),(250,18438258805648117498970122),(254,98967926169768),(260,544750745893543643508466991252),(262,1067467472507240593),(270,1085468127255675049),(281,648580474117513248),(284,1441218403963764753),(287,33851841631294956146851856),(297,131953275027600),(298,66801232180508277658476745),(309,36272091640008663909163026),(315,9003105606938620502163),(319,616567893005251421379734683830),(324,132506655137993),(335,8302030241399372595339),(341,179773641162792),(367,118479157797546218477649944),(376,136351858475160),(377,423369154452783121),(380,916185041101049062167285293083),(384,423370803921633306),(404,12685099164),(405,436900844592824345),(415,220457719136328),(421,297137346941367964621597106216),(424,13208386727914703872047),(426,9150620989088540139614),(428,8929206035155875651785),(429,1085487920612253835),(439,8523413693231168536710),(444,931039112868096016611281748041),(445,891425031574052344718489354278),(453,136905439715529),(454,136903225057464),(458,1049431081818857606),(459,1085484072322023622),(461,27506161805062804009533446),(464,1121520016703504534),(466,1103514961828012178),(471,66499000698578074529382538),(475,4888602985113667842125120987603083),(476,199018182058061),(479,36271648864101102147436584),(488,121510666248348),(494,968374535333167238),(500,4219253741310097792545858974842955),(512,9150666050926625431646),(516,31133455732197912253612054),(517,29017319088589939268976656),(522,70428415458710187276583046),(528,8302003221998886633617),(535,1008923428546789520),(537,8855446083207043825808),(543,133056410730662),(546,28715419697600355663151122),(547,34458149440711615975153682),(548,6937420966373282454330931436748870),(554,8929206034605582499975),(571,136355885498585),(576,73752592532275843088703636),(578,118211393020039),(580,8117504254416876626015),(581,36574249222369283047620663),(583,70428415490241984489775310),(584,972895730300936330),(612,36271058496239748084465688),(623,1085491220019675289),(632,233653469462570),(637,995411530085949640),(639,133055739748507),(654,1837521980522823709),(656,1116992769454735392),(663,66196547657538609962229900),(668,778294),(669,63778184716348),(670,1585320400987529296),(671,12987052816778052313120),(672,34760233285634986286137366),(673,1558296054712623130),(674,4243215055548873891887),(676,175933739196448),(677,599232500034115663481835536518),(685,66801121495536387415933078),(715,113643491678315715204898855),(719,1121530463808970936),(720,130306960687304),(722,1085494517279621265),(728,1558358726942613530),(734,9150666051479267508390),(735,330794342172799683370721218246018749218966),(736,940939005408687941401866231834),(746,4169455099202062680104),(748,131957301444753),(754,36574175444404037701009440),(762,1121528814205984944),(763,1080965627274166416),(769,940939013525358918276846411805),(772,14631419999),(775,134702658117778),(777,134704335896755),(781,9150670554528803848392),(793,8966131047950527881366),(797,8854982154164328136778),(815,9187577545777181294761),(828,3539038),(829,213856219643910),(830,1035945575932575878),(831,216055242899462),(832,100615582834826),(833,213308745809960),(834,222652312666118),(835,224853617901608),(836,1013429776818946186),(837,3449143),(838,508950742317662225),(839,232760536037143348928926007322),(840,3547451),(841,34155622806380330581876796),(843,9187491979034602627275),(845,3318039),(846,127008760193063),(848,3318043),(849,118211393175753),(850,968382784086392978),(853,3350817),(854,216057524879400),(855,98416425255046),(856,968389932321726615),(857,3187015),(858,981898531844964490),(859,162181455118376),(862,17531343052985563827470346),(864,17531121683048928624328710),(865,55616380669045303061651592),(867,3481903),(868,3547439),(869,13893156939),(870,3186995),(872,1630362445313171503),(874,34758831188952601950683158),(875,8486470663288824971398),(876,3121473),(877,69521315270132644193656966),(878,3547447),(879,8043708243427744768027),(880,3383611),(881,3416379),(882,837770147750035591),(883,1040432681274695830),(884,1711434386572542012),(885,136355079839911),(889,842274847224881318),(891,3547457),(892,218258695880776),(893,3099395317538511470598),(894,8929305122037949988938),(895,222656742391880),(896,64685206127272410331078795),(897,1824024375511933004),(898,224306009833544),(899,12322888962033217830991),(900,7933036814229268979851),(901,3383631),(902,423388398121246790),(903,3514703),(904,123709622419609),(905,186372858675272),(906,1657386792259428431),(907,3383639),(908,34760011924705551143452694),(909,3449175),(910,3514711),(912,9187564032779745624237),(913,199019188731978),(914,3416411),(915,3514715),(917,4464621029224211669024),(919,8523413684433464967302),(920,299616551934922590019721297952),(921,3514721),(922,74962293182699961595855055),(923,968391031765778567),(926,34156139369264188121284678),(927,8265082711149895884847),(928,3449191),(929,13355929148158552530991),(930,34760454700609265621196879),(933,36271907132035531643879464),(935,616567590663134072626495529160),(936,3416427),(938,3481963),(940,8043708236831950323793),(942,9187491979584492667087),(944,118203473354823),(945,423388948615282714),(947,114363102060679),(948,299616552599009877521898815513),(949,3449203),(951,1121528812594897041),(953,297140974715045566830726447156),(955,837771247530205330),(958,13872496542763753201752),(959,127008023109834),(962,1049465170840576134),(963,114363102503051),(965,544998783139414076),(966,63778922938460),(970,51681073430560),(971,3383667),(972,3407966),(973,3440734),(974,3473502),(975,7932644950479521767516),(976,1441184320109936669),(978,7600761199081552486428),(987,131953073455153),(989,5030639288877022623496438497558675),(991,136351656902713),(999,4280162598438304448594),(1002,1116992773615460380),(1005,1085466478121852961),(1009,1080949679992873053),(1010,1657386792527921199),(1023,131951059410991),(1024,1116994973847191595),(1027,9150593984536427307062),(1029,1117015865104793657),(1034,9150593984536695742522),(1050,132505379922118),(1051,9150666047630171045977),(1055,8929237561452778873033),(1064,56825306493165181198278796),(1070,14832836817),(1071,13893189833),(1072,3383655),(1073,9150621011627119288416),(1074,11812552750),(1076,51680267993117),(1078,113813212446865),(1079,238048025903136),(1080,3449209),(1081,36574175471422334782791712),(1083,128106997817542),(1084,119311441690777),(1086,3383390),(1087,1666398390298755122),(1088,544999332895195192),(1089,436900847076114464),(1090,436900846807679008),(1092,131951059804241),(1094,3481959),(1095,517970588305244198),(1096,544992735825428536),(1097,4464634545523806421080),(1098,1855549574715605048),(1100,1040455773166624934),(1101,119311240388806),(1102,113813212455110),(1103,118211460325511),(1104,62129387061328),(1105,4464621029226762076208),(1106,116562259992721),(1108,954876934080757899),(1109,11142297321521979711530),(1111,1441214006924009504),(1112,3506270),(1113,423369154989801494),(1114,103370832354893808502767703),(1115,968386083359498375),(1118,111225640025567413313937456),(1119,7637848342013284106256),(1120,8043712770668483002454),(1121,34456378341592113233592338),(1122,2842718),(1124,175925820325936),(1125,132506722082992),(1126,118211527385238),(1128,4464621029226359226416),(1130,132502896615594),(1131,132505110650929),(1132,1044962122311065775),(1133,1121523864993988761),(1134,9187564043225575915673),(1135,75263602093174969743147056),(1136,1085491219751624864),(1138,55314591967526261657600136),(1139,4464548966684787441689),(1140,3481935),(1141,9187564039926302974112),(1142,1666466560019808338),(1143,14631485535),(1144,120407060603014),(1145,3383643),(1146,2892123),(1147,707150362641645626),(1148,102814874558598),(1149,3984920108319317123101),(1150,1013431426891784399),(1151,1040449725382910154),(1152,14362984543),(1154,3088727),(1155,96768768712843),(1156,1040432131183337622),(1157,29319845722928921377816598),(1158,3416445),(1159,1121530462063755417),(1160,213310893555784),(1161,436900846807416861),(1163,127005875372207),(1164,4543799540227452726747481758023706),(1165,127008023118031),(1166,118211460325577),(1167,12550070355),(1168,127005875364010),(1169,50583642456143),(1170,8892344067255361183910),(1171,13208413754460270542886),(1172,16241188963),(1174,102816149790859),(1175,972895731307430035),(1176,118211795427475),(1178,8929174493463661822102),(1179,1085491219214500000),(1180,3481969),(1181,123159933321309),(1182,1080987070167130256),(1183,3383659),(1185,36574175471422336393469977),(1187,11745411121),(1188,6494024117452704669832),(1189,833263249520951440),(1191,1878064824006098994),(1192,423364756406353958),(1193,11437499272096421175334),(1194,4169401060405050572832),(1196,65289669010057027776749704),(1197,4464634542775094444088),(1198,102816082665617),(1199,226503422312480),(1200,17833685210871661313736710),(1201,1918659564040838266886),(1202,1918673076490464280582),(1203,16643956851),(1204,3416435),(1205,118207567044679),(1206,13651135613327402033207),(1207,936862534430220454),(1208,100617059377297),(1209,132505379938511),(1210,1693419988063158328),(1211,13208332681418425950255),(1213,13872496541113814548536),(1214,1441184319505956881),(1215,12685009069),(1216,11745444009),(1217,3984830019282997207066),(1218,1103514963975757970),(1219,132505044328583),(1220,423371354281492527),(1221,108208048306936699987705926),(1223,1085491220020134095),(1224,208914793332796),(1226,101167351906355),(1228,8302003222551797006486),(1229,1013428127551529110),(1230,8302003220902328230038),(1231,202317723467824),(1233,118211594215559),(1234,121510599164104),(1235,1657439569421631536),(1236,936862535503896711),(1237,1085485721589465289),(1238,96768768565387),(1239,1080963428250878096),(1240,9150670557827942711496),(1241,123709622509772),(1243,136904298930380),(1246,1121529363693240532),(1247,123709890977992),(1248,13872496542762007986201),(1250,114363102093451),(1252,9187577558973267247304),(1253,233653469265962),(1254,74961702814824861489430680),(1255,1085491219147604166),(1257,8486326530506415587462),(1258,299616854830509825973505589292),(1259,132506252378321),(1260,123709555318944),(1261,1013429776415981724),(1262,119310837670039),(1263,136905573990569),(1264,995408229403074696),(1265,828762948898070675),(1266,544998783139381304),(1267,436900847076180000),(1268,123709354016928),(1269,1085489020191482032),(1270,53332421525578),(1271,175925618802717),(1272,8855450584058294812829),(1273,15906611372),(1275,1121528813870252208),(1276,931027632500442595834974175257),(1277,132506722214096),(1279,8523206506205483950226),(1280,1040449725517127830),(1282,13960339531),(1283,13577312604388663763017),(1284,1085494518957400233),(1285,103916131229846),(1287,436900846807285789),(1288,100616656593031),(1289,53332421574688),(1290,616566985867583821208428699680),(1291,132506252337354),(1292,1013428677374058641),(1294,132506252337350),(1295,118761685926023),(1296,113812741693515),(1297,1121530462130856089),(1298,65288783476244755810246792),(1299,136904768421977),(1300,8486475169637500305608),(1302,109413756493959),(1303,1121523865061089449),(1304,13577312604388260962351),(1305,75264635363109005894017224),(1306,1121520017039089872),(1307,8486331036855090659496),(1308,13208413754460270772294),(1309,824256049930616982),(1310,116010826260627),(1311,1121523315976634537),(1313,4280153591239116816464),(1314,8560329705974331457736),(1315,1040455772629491847),(1316,1121530463808970968),(1317,13892198475),(1318,1080992019110232231),(1319,75264561576132708304060583),(1320,1121496924475826311),(1321,1072111691360620170398830813226),(1322,75264118786712700272099528),(1323,1121530461929537689),(1324,423371354281492506),(1326,1040450275608510671),(1327,1121528814205984976),(1330,224858248552505),(1331,62128715857968),(1332,4169450593402606714912),(1333,101167351906343),(1334,120410483581133),(1335,1950089428668399638),(1336,132506722107596),(1337,27448025128),(1338,9187573055923462799573),(1341,121509995208909),(1342,1013428677374501069),(1343,119861331779735),(1344,1040432681274515591),(1345,1013430326641533073),(1346,123708816728209),(1347,1121528813870399654),(1348,544987235649716256),(1349,7626953603620156553556564944281622),(1350,25390246441298028774383656),(1351,936836693155217457),(1352,1121528813870358736),(1354,9187573055923462873301),(1355,130304208887976),(1356,14020610977884839313457),(1357,1711434386572714076),(1358,63779258482780),(1359,126034796857415832447967314),(1360,8486466158589753491590),(1362,569518312424587249826945130696),(1363,33853797224871843798024232),(1364,69521315274641193637101768),(1366,11807037737636242653213),(1367,119857236893723),(1368,14020647011079904788537),(1369,51681006321696),(1371,132506990542953),(1372,127008760471591),(1373,15827743316089871466576),(1374,1441218407722090521),(1375,856719797112265680849350508615),(1376,8929206035155875692742),(1377,1085494518957547718),(1378,1085494518957662409),(1379,132506990485703),(1380,972895730301067417),(1381,12322848430735546228806),(1382,130305953980587),(1383,968389381894381703),(1384,7674768884197953249416),(1385,208914994790459),(1387,1414162722278776874),(1388,127008761258150),(1389,1040450275608019079),(1391,226503153811488),(1392,118207768879242),(1393,63475173277808086433841299),(1394,1085491220020101280),(1396,1441218408795824169),(1398,4243215057748501389391),(1400,114859759324594629203525692),(1401,36272091640024608841080881),(1402,1085491220020125856),(1403,1089990971021205705),(1404,8929264583050610270409),(1405,1085491220020134100),(1406,1094477526137757862),(1407,121510733349021),(1408,896308694488260742),(1409,75264524642109965081100456),(1410,8929061901822569136274),(1412,136905574121529),(1413,1121528814004502732),(1414,136903762043084),(1415,1121523315976560841),(1417,1121514518809747640),(1418,8560329705974532849870),(1419,136903761952921),(1420,8302030247448095752349),(1421,9187568552323835470040),(1422,1121529364297220297),(1423,175925820325920),(1424,175925820260384),(1426,522480785271013458),(1429,1121529912375042229),(1430,134706416484541),(1431,65288746528717261354746001),(1434,29319919527920163071852576),(1435,936828446482432033),(1436,75264192600716640590872729),(1437,132506655072457),(1438,6494033124652764766344),(1439,1121528812259606729),(1441,1044962122311327951),(1442,1121515068766748853),(1443,134704336044232),(1444,9187564044322335940742),(1445,224857711607857),(1446,13208918209852317950050),(1447,64383048328715367900954771),(1448,1630417428209827938),(1449,6368958884011645846577117779017768),(1450,1612398074985767010),(1451,121510599155912),(1452,8855486620551492485288),(1453,1094493471136735379),(1454,132506722107595),(1455,9187564043225576104141),(1456,130306088231117),(1457,1121528812595175628),(1458,1085495067505270953),(1459,1117015867454570701),(1460,9150670554527931424968),(1461,16174932169),(1462,132505044304017),(1463,120410684907718),(1464,132505111461993),(1465,121510666264714),(1466,13208332681419164295238),(1467,1630356946144419851),(1468,1040455772629557383),(1469,1044962121035997319),(1470,127007553347719),(1471,1089990971155439762),(1472,1040450275608486035),(1473,1040449725315375251),(1474,9187577545775973195927),(1475,9150666051479267909830),(1476,1121523315305160857),(1477,12618090910408166268950),(1478,9187568539678377894089),(1479,8966090515553747280019),(1481,9187491979034602635471),(1482,108208048433055081740124230),(1484,423371354281426970),(1486,8892375600151817486536),(1487,995412079841763528),(1489,1121528813870399686),(1490,1121520016837714127),(1491,134706416558269),(1492,134706416525492),(1493,1121523863249158325),(1494,4464639049123836264488),(1495,931005871208383140415272714336),(1496,8929264565456276480169),(1497,972895730904776839),(1498,1013428126947156118),(1499,1121515068766724249),(1500,1819520777226526777),(1501,1116946040008998937),(1502,1711427238203187229),(1503,123709756661965),(1505,4464621032526035189812),(1507,175929981050912),(1508,1711543786435682336),(1509,213308745850927),(1510,123709890822301),(1511,1013428677374443677),(1512,1441184319908610073),(1513,222104838873135),(1514,132502896590993),(1515,981904030141407378),(1516,1035927981598785670),(1517,102266326794378),(1518,981899081869262986),(1519,1044962122311000233),(1520,1035947225669755014),(1521,1013430876330262673),(1522,8117409665079062012051),(1523,8117414157133615882380),(1524,1049465169229701254),(1525,1040428282691272873),(1526,544755278406032920444406988938),(1527,1040448076048335047),(1528,1666395641519857714),(1529,11409866798),(1530,13825605679),(1531,123155772473377),(1533,968388282987135111),(1534,13577312602188029493265),(1535,118209782145162),(1536,13825851536),(1537,51681006338090),(1538,56826413423925238221193362),(1540,15906513068),(1541,132506721845420),(1542,851283145722814630),(1543,8523328107792261324935),(1545,995415378779332754),(1546,65894427117316265315844242),(1547,12416573609),(1548,7140022264638931450027755482890272),(1549,1085495068646342832),(1550,4464639043075850993704),(1551,1504252308690165830),(1552,73450730012249808406995078),(1553,968374537145409671),(1556,9039918025895102906524),(1557,56826413423925238221193367),(1558,1035927977571672118),(1559,53199082463666751790989448),(1560,102816082608283),(1561,127005338452103),(1562,127558516785254),(1563,13960298574),(1564,7969961829223346929810),(1565,127005405601927),(1566,127558852501670),(1567,123709286916241),(1568,96768768532615),(1569,1085466478122492072),(1570,132503232192687),(1571,9187577558973266985127),(1572,6789226075725338370219),(1573,208914793332765),(1575,13577348635934797389871),(1576,132503232192657),(1577,65289410570967669760229521),(1578,14630379595),(1579,126457662332999),(1580,132505379938449),(1582,4908912642396202648349303235002568),(1584,14630527069),(1585,1121523315976298665),(1586,981896331680506002),(1587,123708951314577),(1588,1117024664621293736),(1589,9150670554526656102568),(1590,995415928669397190),(1591,1117015863091470423),(1592,1117015867252736089),(1594,1080981022584717456),(1595,1103483076057931942),(1596,4280162598437968642098),(1598,8597218685024632193230),(1599,616567288431679147526644490420),(1600,96768768655403),(1601,123709286899914),(1602,117655865139289),(1604,1085491218744606873),(1605,132506252353583),(1606,9150670554525783679148),(1607,15637799081),(1608,119860660609162),(1609,136905372336297),(1610,73146875099735434166681735),(1611,15033565217),(1612,918845935957803149),(1613,1013428127618662560),(1614,65288783476248604570755208),(1615,1612351895497400358),(1616,128106460790951),(1617,130305752514731),(1618,933978),(1619,9150670554525783654568),(1620,824257699667894444),(1621,132502963716201),(1622,1121528813467541680),(1623,599232500292500697545736077446),(1624,74962293209700666021634215),(1625,69521278372141447976665222),(1626,8486466158037581258886),(1627,8892267487368991449233),(1628,1121523862846480534),(1629,124806852157619),(1630,1062225701984066208323351543830),(1633,1094498968359288949),(1634,132503701938349),(1636,968375087236792473),(1637,569517707814103489922412494982),(1638,74962256293718160435437736),(1639,842273747646120104),(1640,134706416476340),(1641,74054823978158554413744268),(1642,616568195199875894981376540872),(1643,1013429227063165089),(1644,13872496542763753201720),(1647,1966189),(1648,1094477526137757831),(1649,6899911046515666509959),(1651,100617126535303),(1652,995413729243398294),(1653,9187491977930661314694),(1654,1103498469489172659),(1655,6936818046012461760659),(1656,118209782145048),(1657,1878064824006230066),(1658,132503433502889),(1659,968375087236792467),(1660,1040432681274720431),(1661,114363102224523),(1662,1085495068646301872),(1663,846779545691775003),(1664,9187582063672540201140),(1665,1121529363692978356),(1666,11437499272096421175318),(1667,828762948898177171),(1668,1035947768780972122),(1669,1008926177123631179),(1671,8486322025807343845510),(1672,85768014356507),(1674,1085495067438088337),(1675,1094495120404390089),(1677,1441214007192444960),(1678,1819518574713471015),(1679,1121498024188764299),(1680,4543799557155107736773363735101585),(1681,72543223806133317556904076),(1682,508958440241365009),(1683,6936696433977169379421),(1684,222657614946376),(1686,224306882388040),(1688,828762947891437703),(1689,6863017558368784269427),(1690,15053088161831360036940),(1691,10847144907794660253719),(1692,9150666051479267565734),(1693,13651108585133172252722),(1694,940945655496914586780666634288),(1696,6125540256393235927987932551790632),(1698,97313087774752),(1699,1121530462734844057),(1700,9187564043776405405867),(1701,1085497267669303441),(1702,1013428677307007121),(1703,1013428674152865937),(1704,123705595469969),(1705,1657386792259280913),(1706,9187573055923462873297),(1707,127005405601961),(1708,1013428677642551441),(1709,1013429227197423769),(1711,1013430876934668495),(1712,74961702814824861019668632),(1713,1121528813467697312),(1714,66498926925102680015872140),(1715,123709823328401),(1716,4243174508307478405146),(1717,508958438899179552),(1718,9187491972433707245713),(1719,1121529912375025817),(1720,9187491980133442781341),(1721,1121520016233332893),(1722,1085489020795486384),(1723,123709823778905),(1724,3579087224650907131951),(1725,8117553800061904306330),(1726,1414163272303001647),(1727,75264561576132708304052391),(1729,13872496536165609562167),(1730,65289410679054060817121425),(1731,1612380482799722566),(1732,508958438966288416),(1733,1121523314298642585),(1734,517970588305276970),(1735,7261399777570449922909246547361830),(1736,103916131229862),(1737,1117025214175912143),(1738,8929061902373466005673),(1739,1121520017038999712),(1740,9187564039927443488925),(1741,9187491975182486315153),(1742,13651135613328006242354),(1743,8892375581457703624875),(1744,11812519982),(1745,1441182120080048145),(1746,66497856824778177679360139),(1747,1711431636585504828),(1748,1121528813870096557),(1749,604180330333784201347477020825),(1750,1103503417291497651),(1753,1121528812259319953),(1754,68010194907120753219731610),(1755,4169401061505166336032),(1756,1116992772810154000),(1757,96723215973965194959642656),(1759,134702188167317),(1760,131951865233469),(1761,113255872421970),(1762,136904768684089),(1763,614091408353108351236677763128),(1765,1121528813870317752),(1766,7674768860558251925640),(1767,6493974569610130817105),(1768,436900295977967656),(1769,606655908033303576105819775112),(1770,8892262983769364078737),(1771,66498483964537087903039633),(1772,39216688545572550453213186462837874828),(1773,55617266144289887205113992),(1774,1094492919233421465),(1775,65288783476248604570755222),(1776,4464621024276342235168),(1777,111225640025564664534827056),(1778,7674566196924947456136),(1779,75263602219316446341030067),(1780,103916399558813),(1781,75263491412736369298186390),(1782,111829881506892948957519927),(1783,123705326968925),(1784,9187573055923462537397),(1785,1080966172666880043),(1786,226506979377212),(1787,10201341985),(1788,8154384211972057038987),(1791,1116978477548707933),(1793,8929075414271926919334),(1795,968376736571383955),(1796,1008927827197329617),(1797,7674638263315078406280),(1798,114362498023471),(1799,8117553796212875042955),(1800,1085494518219399318),(1801,74055635715979087561023695),(1802,1040450275608486038),(1803,4464621029226762141752),(1804,1040450825364340943),(1805,1103514962096447634),(1806,1067467474789310662),(1807,1085494515601866921),(1808,8966090515552203628697),(1809,1035937327380496551),(1810,1040455771018895529),(1811,986402131471908998),(1813,7896044216647773003834),(1815,8486466158036507517062),(1816,53198934889711963091337350),(1817,1013430323420274833),(1818,842273747645841542),(1820,1711489362556772412),(1821,4464630039175399702578),(1823,1094492919300546707),(1825,36574175471422334178689049),(1826,67707520536671003989860488),(1828,1360149213027319846),(1832,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebe00580a7075d 0x1b5416988dd0ff9 0xebc07480fb062e 0x112c50f84a701a2) (w 0x4ec0a8856115f6 0x14c20f85391202 0x2bd44eb89b31552 0x24040298425083e)) (q (w 0xebc1e08508884b 0x4ec2538c39014e 0x2ae42f343af9202 0x1db436e8939055a) (w 0x18fe16a887f0ee2 0x30fc6b3844b075d 0x5442b0868d0f4e 0x1fe41f8890100a6))) (q (q (w 0x19943f68489084a 0x166422243af8ff6 0x341454d85e70132 0x1e0436e890d1272) (w 0x18fc32587830ef6 0x1ef41da862105aa 0x134c26a89b30ffa 0x14c1d78565095a)) (q (w 0x14e413189010906 0x10943fc85cd07e2 0x19943f685750912 0x109c51943af8ff6) (w 0x31e43d387fd0c3e 0x54418b868d1c76 0x14e4131890100a6 0x1fe42e683f10fda)))) (q (q (q (w 0x1ef2222c7f70ade 0x134c26a87fd1286 0x1fdc2228565095a 0xfc421287f9075e) (w 0x14c33287ed0912 0xebe29c87fb1202 0x10962c781830b11 0x26ca222c2d30a71)) (q (w 0xfac1d74489874e 0x122602983af0912 0x4ec3f582d30915 0x122c5c987fc8917) (w 0x12243f887ed0ff6 0x122633283af00a6 0x14c265813500a5 0x1ef413187688ac3))) (q (q (w 0x1fac3fd89670ffa 0x1fc43f68ba50e22 0x14c244840d0ac2 0x122633283af0276) (w 0x5443f682330ff1 0x15944c783f10836 0x14c33284890ac6 0x122c3fd4233875e)) (q (w 0x7d21d7c7f10fda 0x19cc2e180430316 0x1714131825d0afe 0x2fc41a485cb030e) (w 0x1fdc1f689b10ade 0x24fc3cb890d1c32 0x192c3bc877b10c2 0x132c26887bd05aa))))) (q (q (q (q (w 0x14c4c784ad09aa 0x188429c860911de 0x122611987fb0ffa 0x188430483e90df9) (w 0x1fec3fb856f0ff2 0x14c24481c31aee 0x8cc3fe860911de 0x165c5f843e98aea)) (q (w 0x21843cb88710af6 0x15bc2f3875b0ebe 0x70c2e687f70b22 0xfa41f884190ff2) (w 0x182447780530aea 0x1fec3fe86210a72 0x3ec07443e98466 0x22642548659003e))) (q (q (w 0x4ec1b38e131702 0x23bc02984d30c12 0x62c37987e8803f 0x102433385390306) (w 0x1cf42c7865d0592 0x266425180d10692 0x27242b784710c6a 0x15d42e6801f0fee)) (q (w 0xfc41c585390ff6 0x134c09a87f9081a 0x263c304805311de 0xfa42698a350aca) (w 0x8cc30488ef00a6 0x34e06987f0803f 0x1822119c661003d 0x8cc47784cb1c32)))) (q (q (q (w 0x13443048b6900a6 0x8cc02988ef146a 0x1b744388a8a87d3 0x28043ab875301a2) (w 0xe642b686150e46 0x12b447f8367170e 0x60c0c58da08813 0x12261f28349124e)) (q (w 0x171c0e981dd10c9 0x218449f84890732 0x25ec46887790452 0x1fe42e684090fee) (w 0x182433187ed07d2 0x1ef416a84ad003e 0x14c51a87fd09aa 0x158c119853911de))) (q (q (w 0x96466143e980a6 0x21c422282af0c92 0x179c3b2875f0dba 0x1d3c2e687fd0b22) (w 0x34452e87f70ae6 0x18cc3fc89b3089a 0x1064209840d026a 0x182402983e907e2)) (q (w 0x7c11988ef0a72 0x17343e787f6803f 0x1fe421a861f0b52 0x2c7458986590cba) (w 0x7c28584450ffa 0x1922119c2c90ff6 0x1b7443882b1084a 0x2a6c06887930f1e)))))) (q (q (q (q (q (w 0xa241b187f90952 0x14e400f850b00a6 0x31f453843e98c42 0x14c00f852b1366) (w 0x1de45b886488813 0x102421a818d0f2e 0x14ac285879f0ff2 0x1fdc00f80530c42)) (q (w 0x26cc294834707d2 0x636029801f0a56 0x1ff44de85a9091d 0x8cc2ba87fb031a) (w 0x14ac4d98529068e 0x26ca0c6c01f00a6 0x9541a342338a56 0x14c119801e84ab))) (q (q (w 0x14a429582548467 0x14c00f818d0466 0x1574636418d8cc2 0x14a429583470706) (w 0x6360c68053003e 0x8ce0c68665075d 0x2c742d9850116b1 0x1ff44db89bd0b52)) (q (w 0x14a429583470466 0x6340298901003e 0x246c39a418d8cc2 0x23bc00f80530832) (w 0x1fda119c18d0c12 0x8cc3fc81c30f3e 0x1fec3fe850b0aea 0x63400f88ef0c12)))) (q (q (q (w 0x1fb418b899084ab 0x25ec3bd8663121a 0x1ef447f82d50fee 0x142c25684d516ae) (w 0x9543fe85390c12 0x7c11987f911de 0x1fa216ac18d00a6 0xebe22281510e56)) (q (w 0x116466586af0c39 0x4ec1d78709001a 0x11144ad861f0ae6 0x95448d87f70b22) (w 0x1fe42e688ef0c12 0x142c0c687fd0466 0x182416a889f003e 0xb542b4818d11de))) (q (q (w 0x1824477891d00a6 0x11145374233831a 0x18742f382590eca 0x17343fb85730b22) (w 0x113423d80d114ba 0x106409a86330ff2 0x14c11983f10aba 0x1ff429c8609003e)) (q (w 0x8ce0c688ef04aa 0xb2432c847b173d 0x23bc11984d30c12 0x956029801f031a) (w 0x1b7415880d10ab5 0x7c0c5857b0e8e 0x8cc26985390c12 0xb560c688ef00a6))))) (q (q (q (q (w 0x5bc06e82eb1449 0x17e40c08249006a 0x249438489f3001a 0x2f3c00f85690276) (w 0x8cc2698609113e 0x1fa40c688ef00a6 0x15bc2d7825505aa 0x2fa42c787f70ff6)) (q (w 0x227c48d801f016e 0x1824119805309a6 0x95609d818d11de 0x95416accd51391) (w 0x14c269891b003e 0x63447786090466 0x113423d827e84ab 0x8cc269801f0276))) (q (q (w 0x2e7c0c688ef00a6 0x182448d857304aa 0x9560c6801f11de 0x3a213fc16907a1) (w 0x2e3c4cd827f113e 0x4ec2b4825506b2 0x8cc2698609003e 0x4ee0c688ef00a6)) (q (w 0x11bc23d8a5d1391 0x4ec20c8413026a 0x23bc304823309a6 0x7e029801f031a) (w 0x1292029c3ff0d19 0x814035413b86ca 0x2c52035c089011e 0x6f4649418d8b46)))) (q (q (q (w 0x2c0c2d185870467 0x18d4177865c84ab 0x9fe5248a3f0b46 0xd66237847b0c39) (w 0xfba1d7c1eb17b1 0xe0c25143d18762 0x37046f98b9887d3 0x88c3f48231103a)) (q (w 0x21f21ffc01f0452 0x23142a14409803e 0xbfc370895e884b 0x122600f8ab2888b) (w 0x2f6c3f4448b8fda 0x129618b8520891f 0x173447d44cb803e 0x1fcc3f787d30ff2))) (q (q (w 0x1bac1634521803e 0x14e625384a90c32 0x1fcc3f78d110849 0x198c3f6850b003e) (w 0x1fcc38687ee8ab7 0x16b42524561803e 0x5442af89fb179a 0x15a2252c01f0ab6)) (q (w 0x156c29984a513ae 0x1fe402987a6894b 0x16260b580538fde 0x129625281510ab6) (w 0x10d42cbcdc30fe5 0x2f341c186098946 0x156c28584a50ad2 0x1822252c6630fda))))))) (q (q (q (q (q (q (w 0x157c4fd8bcd070e 0x14cc4eb85690a16 0x18240a885888c13 0x5743de45898ab6) (w 0x1e9c07180530c2b 0x14cc5e68c3f119a 0x182425285890ad2 0x14e33187ed0ab6)) (q (w 0x3822252c31711cd 0x2a64464442f885e 0x162618b86ed0f12 0x1c2c4798abf183d) (w 0x14e2304c01f073e 0x14e60718e2105d2 0x14dc1e78d450bf1 0x132c5488c7d08de))) (q (q (w 0x7c64b842f13f6 0x1ff425287bc8c33 0x14e4252c01f0fea 0x1c841218c008c67) (w 0x2cac63e818108de 0x18643198a910b5e 0x14c21789fb0a16 0x57e0af87f4885f)) (q (w 0x31f421a89230fe5 0xbac0c046199522 0x128c1a485608c67 0xfc41e4853708de) (w 0x21f416985888ac3 0x162600f87eb0ffa 0x1fbc28589fb0c32 0x1dba2b0c0530ac2)))) (q (q (q (w 0x2cac63e818108de 0x142c2528a910b5e 0x10bc02989fb0a72 0x292425245398ac2) (w 0x11ec2538a2901c6 0xf24214853708de 0x14c28585610a72 0x18246fa442f885e)) (q (w 0x14e61fd87f8894b 0xc5c3fc83fb0949 0x142c3fa87ef0fe6 0x198c3f68053085e) (w 0x23cc48685c080a7 0x111458f86ed0dde 0x1f0c5e682dd0dbe 0x13542688317105e))) (q (q (w 0x142c413882509a6 0x1bdc2a4442f803e 0x1fcc68885430e52 0x15742688d75179a) (w 0x14c21787f50a16 0x2ef436c8b1e888b 0x2f342e682dd0fba 0x129642088450f8e)) (q (w 0x1a3c0e983ff0911 0x7c1cf8d11062e 0x142c252850b179a 0x198c26984d509a2) (w 0x10bc22287f500a6 0x5543ec43ff80a6 0x13542688bcd0f86 0x3444347442f904e))))) (q (q (q (q (w 0xc5c3f9801f073e 0x54c12487e903ba 0x13542688d75179a 0x10bc3fa850b0aba) (w 0x13445e6852082a7 0x14c1ff81530fea 0xffe55d879082a7 0x1622217c01f1669)) (q (w 0x37dc26d87db1bba 0x35d42568229085e 0x151c29b83c90a16 0x10be0a9805308ea) (w 0x2642222c01f13cd 0xc5c3fc83fb07fe 0x142c21787ef003e 0x1fb40a98053095a))) (q (q (w 0x18c452440538cc6 0xffe114848882a7 0x92448b442f8bf2 0x14861e489ea894b) (w 0x109600f8425104d 0x1a4a2a4c5af145d 0x2a43bb4561803e 0x18261748cc88b13)) (q (w 0x212230cc01f1105 0x7c6b5463f8b9a 0x1a4e2e687428d1f 0x22da369c4271431) (w 0x56c3fa46d586ca 0x169612485a482b7 0x1b7e05c80dd0219 0xcda29cc5390fdd)))) (q (q (q (w 0x1efc19e46eb8462 0x1bce00f87948ddf 0x1f4a37ec3210fcd 0x387a384c7bd02aa) (w 0x13542b4470b82f6 0xdb40d2858c8e1b 0x1ca60f5800c8e23 0x1cae23784751451)) (q (w 0x1cd6427818b101d 0x1e6a39ec47b1391 0x7c5444743803e 0x1f4c0ab87a68e8f) (w 0x1d4e00f876282af 0x55a3abca7f0581 0x1d7e0a885690856 0x14c514872b18b9))) (q (q (w 0x1cc600f87308ec7 0xf761638c2307b9 0x1562249c01f0925 0x7c2aa4559803e) (w 0x13de00f84f68aab 0x13ca27ac01f09e9 0x7c2ab44f3803e 0x154e00f85528aaf)) (q (w 0x126224bc01f092d 0x7c24a4499803e 0x13e600f84f8892b 0x21a21f0c01f07c1) (w 0x7c4f24769803e 0x1dde00f88b28edb 0x19e23bdc01f1101 0x7c3cc4679803e)))))) (q (q (q (q (q (w 0x1e0e00f88b08f03 0xc023c7c01f0f39 0x7c2244301803e 0x180e00f86028893) (w 0x28523c8c01f1595 0x7c00c4795803e 0x1e5e00f88848033 0x244a3ccc01f1805)) (q (w 0x7c450479b803e 0x1e7e00f888e8f3b 0xcaa3d4c01f1649 0x7c449432b803e) (w 0x1e3600f878c8f63 0x29623c5c01f0f15 0x7c69247c3803e 0x170600f85c08f9f))) (q (q (w 0x299a3edc01f1311 0x7c6c6481f803e 0x210e00f8950904f 0x378242cc01f1731) (w 0x7c6c4485b803e 0x219e00f8d6890c3 0x385a434c01f1b8d 0x7c54e486b803e)) (q (w 0x21ee00f8c1890eb 0x283a43ec01f1121 0x7c54f4881803e 0x28e00f80a29107) (w 0x1002179c01f05e5 0x7c6db4401803e 0x179600f85e4910b 0xd52443c01f1145)))) (q (q (q (w 0x168c680401f803e 0xaec11343558b3e 0xfac1e28aa49117 0x1d8a447c4190bf2) (w 0x1c7424b4891937e 0x34e06987ea9127 0x187244bc4191725 0x28b41f647578eae)) (q (w 0x228e5ae83ea9143 0x1c5b948a78b46 0x158a456caa107d6 0x24a42a048b1937e) (w 0x22ce0c1837a8a83 0x83a110c2210fd1 0xa74668420f83ca 0x51a45cca491b96))) (q (q (w 0x130c38248bb80aa 0xa7417744bf897e 0x168c1198c3c8987 0x231648b87e88467) (w 0xcec68d88c78452 0xb8c63b8658919f 0x69c1b5843e91a3 0x9be1378cf6887f)) (q (w 0x2eca469c0e5125d 0x16b45a348dd81ce 0x155a471c65d0cb2 0x83a473c3f30a1e) (w 0x95a107c32500be 0x127c32e48ef80fe 0x23ee0e28d9491e7 0x24061718c770b3d))))) (q (q (q (q (w 0x240e003800b01d5 0x244e233809d0df5 0x74210cc1b30431 0x7460ce85a705ca) (w 0x245652f820713ed 0x35021dfc1bb077d 0x11dc15242198432 0x247642e811488ef)) (q (w 0x434492c85d0121 0x24be03f814e9257 0x19dc499c4090f11 0x1bdc3c48af0927f) (w 0x250618b86790812 0x2224a1c4090dd9 0x2424a2c14f020e 0x25360308147020e))) (q (q (w 0x1bca4a8c393006d 0x77418049578452 0x256e1908d1a8603 0x222a35ac6b507dd) (w 0x1b4028488b83d6 0x68c2c6406d87d6 0x25e601186b492bf 0x1d4a4bdc6211381)) (q (w 0x10f427c4753887a 0x26364468b549313 0x6024c9c1d310c9 0x196414c89df03fe) (w 0x7bc0038cb483ff 0x26661768632932f 0x150a4d0ccfb00a1 0x92c5fa49b58e4e)))) (q (q (q (w 0x26ee62e845c9373 0x2b7a4e0c5a31489 0x10f427a49c38812 0x274621e8498938f) (w 0x1f7a4f2c2c91385 0xce24f3c8190f42 0x1c1e849eb9286 0x27d65a4802307a3)) (q (w 0x27f62f684090eb5 0x280e52283830b09 0x1e3c4e189391179 0x283638e8498917b) (w 0x270a507c9330ce5 0x253c3c04a158462 0x286620e85f8929f 0x264250dc22f0de5))) (q (q (w 0x9c0474a259266 0x272e4e5878e9457 0x137a517c027166d 0x239226fcc89179a) (w 0x1552015c02b01be 0x108c04848e58a22 0x12b42224a3f80c2 0x33e23e80ce9483)) (q (w 0x197252cc2991755 0x1e3a261c6550986 0x17345074a5b8eaa 0xfb41d38bee94c3) (w 0xa021d3c8a507d6 0x13943694a638162 0x299e1fd85588da7 0x29be11285ef0b0d)))))))) (q (q (q (q (q (q (q (w 0x137a53bc1b9154d 0x102444a44df82d2 0x29e63878782912b 0x1d0a53fc2d313d5) (w 0xe7c4e54a898e82 0x2a2e28886189397 0x13e2549cd9f0445 0x1fec21e8a9d873e)) (q (w 0x1c1254fc7ef0fe6 0x1c1a550c4af0966 0x1de44fc470794f2 0xfd438249f98dda) (w 0x148c30c43f587f2 0x224e44987828a47 0xc5c49f4aa3869e 0x2a9e310878c954b))) (q (q (w 0xfac1f6838516ad 0x28d42698890870b 0x1d04256898a9553 0xd3c2b787431546) (w 0x172652d85c89317 0x208252dc0ef0fe5 0xe142b34aab85a6 0x13945ab8be29567)) (q (w 0x1e6255acc671a9a 0x11ac3164ab983a6 0x1e2418b8aa50ce6 0x2acc470462d8812) (w 0xf061e08ad09567 0x10b255dc16718a5 0xe4c4d2442d93e2 0x5121c9c10b021e)))) (q (q (q (w 0x21449749a58246 0xa60148088925f 0x2afe2698d4701d5 0x16e41a183911bcd) (w 0x2b2e136827b1a06 0x9b410e8c43043d 0x2b561fd881e95a3 0x1fda56ec307044d)) (q (w 0x262e3fd87f11316 0x2b7e3fc8bfd0f4d 0x20b44148d3b1045 0x37dc3fa4823904a) (w 0x20b62b78846904b 0x1b6619d86d91b4d 0x1c563f787150ff1 0x208a573c231133d))) (q (q (w 0x262c3a1876b0d6a 0x290a411c5750b1a 0x1fe43e9851919be 0x5ac6cb4a438fe6) (w 0x17a2575cbcd150a 0x3262577c7f919be 0x19944114af1878e 0x39c15d80d104b2)) (q (w 0x9ec71a82b70042 0x189c22181849047 0x1fcc303860b0af6 0x22343fd86651252) (w 0x1fa43c0878f12d2 0x6040f981e915a2 0xd542c785af0fee 0xaec13682591a06))))) (q (q (q (q (w 0x9ec15b88230072 0x2c3458b80ea95a3 0x36b46698cec95eb 0x2c1e192805b1607) (w 0x1f96424863f0fc9 0x118a445c88b1045 0x222c3f44b1188e2 0x2bd409e856a9627)) (q (w 0x2f340a5805d00aa 0x374a58ac007024e 0x2c543848d4709ce 0x2c8e0a885b3039e) (w 0x139c592cdad0ac9 0x16a458a87091a8e 0x9ec6818b231596 0x2b44411826d04f2))) (q (q (w 0x379a58ac2b702a2 0x1540a280c501f2 0x20940ad8c97024e 0x208c0a88b151647) (w 0x290432c4b15856e 0x142c6d68a418fea 0x332593c2b7162a 0x52c32c810308f2)) (q (w 0x9b413c8b03029a 0x33402a8bf4819b 0x208c5938b13024e 0x128c4c54b03856e) (w 0x29046688ba90fde 0xdc458186651276 0x1c06885ab0b66 0xadc6818b151046)))) (q (q (q (w 0x290a4c5c27b04da 0x199430f87f50a72 0x16342c789dd0cb2 0x3322c6c5751a06) (w 0x2b2c2c6812700b6 0x9ec593898b0302 0x2b4441182bb04da 0x2ea455f405b856e)) (q (w 0x8c466f88de819b 0x2c4c3fc87d30642 0x1c02d80cd15a2 0x9ec13c826d1046) (w 0x196467689f1056e 0x9b413c827b019a 0x2b444118007056e 0x2c4432c405b80b6))) (q (q (w 0x21843fc458d96fe 0x262e55f865891bf 0x1fd202dc30300b5 0x8c436c49f198c2) (w 0xc843fc87f50fe6 0x49c45d46d98fa6 0x29060a8815b192e 0x290e0a88087192d)) (q (w 0x85c2b785ed10a9 0x230210bc57d0af2 0x1d043f282170a22 0xd2420487430eb6) (w 0x262c6758b24842f 0x208c00382b704f2 0x54415b88231646 0x15d444c43038606)))))) (q (q (q (q (q (w 0x24a467987809183 0xb5255fc7fb0fee 0x39124f0c9e115ea 0x1c0668af50822) (w 0x2c0e2b18e44819b 0x106c10b85570fc9 0x3342518b0307e2 0x340c2c7848301c6)) (q (w 0x10243ad87830e66 0x187c55f40cd8b1a 0x33407580fd0cb2 0x2bba066c00713c2) (w 0x1d6c33280cd0ffe 0x7242d981cf0812 0x208c13c82591596 0xadc681858f0606))) (q (q (w 0x16c13d87e904da 0x2bba066cad11116 0x3f63ff84090eb6 0x187c5838d670db1) (w 0x2bd41a3865908f6 0x3f402b80510752 0x60407583070612 0x16ac2d488c10cca)) (q (w 0x1c15d8279019a 0xc0c02d8ad11046 0xadc13d8d030b1e 0x15e44587e904da) (w 0x366a02dc2291385 0x8c42f640cd82d6 0x1bdc45787f881fb 0x167c27082ee842f)))) (q (q (q (w 0x5fc3b7862f14ea 0x355448a427b82f6 0xbbe1bf83be856f 0x2caa181c2e31be1) (w 0xb8c13886310eae 0x16a632787568613 0x16ce17484e70cb9 0x197236cc9a90589)) (q (w 0x24847174757936e 0x22741f747e58096 0x222e08b81469047 0xec244ec823068d) (w 0x29345ac88af8682 0x278620c8ab29353 0xb12526ce2307d9 0x394255405780ae))) (q (q (w 0x355a559c36708b2 0x12d42aa4acb848e 0x15e02b82be95a3 0xaf2581c5af0bf5) (w 0xb9606f819b05ca 0x2c1e0cd82e700ad 0x39424f1c2e113c5 0x2436d4b138012)) (q (w 0x74612681d08db7 0x2ad236ac3410da9 0xd0c3a74ab582da 0x1cae1a1872a8e9f) (w 0xca058c0b1094d 0x59c4a640338686 0x10b61a1842c929b 0xeda2dfc5bf1401))))) (q (q (q (q (w 0x194c2d443b782ce 0x28e31e80a28b53 0x2c21aac17f06a9 0x1c3f240a98152) (w 0xce21480328163 0x16fa214c3450859 0x4a41db442d86ce 0x16fe31e8868876f)) (q (w 0xd1a3f2c3490931 0x9ec604486986c2 0xec213dc5f513ee 0x12d43984b15878a) (w 0x2c8e16987ea8e63 0x227a53bc22b14ed 0x18442514b25914a 0x1fdc62b89268c23))) (q (q (w 0x2c9e3f887fd0ff2 0x2ca63f98d9d0ff9 0x13e427981171a4d 0x24ce49986749657) (w 0x2bd60058af511c5 0x155c25b85110f8d 0x58440c4b318ab2 0x2cce16889ea82c3)) (q (w 0x1ef43f98bbb0fe9 0x4cc022814e966b 0x8240a44045826e 0x6a40de870a8267) (w 0x2f7c0e48bea8353 0x1c2e0de8a3a8413 0x56a51dc9f10c31 0x22f259bc1510296)))) (q (q (q (w 0x218c5d74b41847a 0x1ff2431c849109a 0x2aac4014b479646 0x1fdc66c87fc9557) (w 0x2d66688885896ab 0x1e9a5b4c2d3163d 0x1b0a5b8c7f9047a 0x21e436f46c381ba)) (q (w 0x2e0651d87f496e7 0x243a5c7c0dd0165 0xc843eb4b9185d6 0x1140a447d7862e) (w 0x2e4e1a78492808b 0x7253dc3c914f5 0x76046808b02ce 0x2e5e23a885d1739))) (q (q (w 0x2c0a39ec4750e79 0x163c6c34b03848e 0x15641fb8d2c9733 0xb743fe45558aaa) (w 0xb246648b9b8f7a 0x20d61ae8834973b 0x6001800101b1 0xe12082450301)) (q (w 0x2d2c5cfcd3510f9 0x264419b851f0a9a 0x18ac314890d0dda 0x1fe453087810812) (w 0xbb40e687fd1816 0x21aa314c17b0592 0x1fdc3fc87fd168e 0xf340cc8a93162e))))))) (q (q (q (q (q (q (w 0x21c1128c8f095a 0x2e408a8971011e 0x18a40ad802f032e 0xc0a887f5061e) (w 0x6fc48e81488c53 0x65c11281230172 0x2476001802f011e 0x18a60a8815b0c52)) (q (w 0xbc0bd891d185d 0x247600181970016 0x5ec48e8d510659 0x1db20bdc1510c52) (w 0x15a43fe84ad05ba 0x522066cc3f019a 0x1fec06685330182 0x54438481230cc6))) (q (q (w 0x108404746298f7a 0x1a2c15880d101a6 0x7043f582d10e86 0xc8c0018183032a) (w 0xc60687bd1bd2 0x54441287090646 0x35cc2138aea923b 0x2e8643587fc9527)) (q (w 0x159416e84ad0b7d 0x27a429987fd0856 0x1fec41280cd1526 0x14ce3de81510cc6) (w 0x24b400686291049 0x14ce48e85331876 0x18a6412891d0c51 0x15418682950289)))) (q (q (q (w 0x1fda5d4c12703d6 0x3d43888a931742 0x15d4168877701a6 0x96413682750fd6) (w 0x209412487f90f7a 0x14cc0018ba9001a 0x3d63148151123a 0x319c4f484ad0851)) (q (w 0xec406682dd0ef6 0x2a143fd89670ffa 0xc3409586631526 0x24a42c78c34819b) (w 0x1d4449c85c50bd2 0x198c2ba87810f1e 0x3340e9821b19be 0x1fe44128ba901ea))) (q (q (w 0x14cc11482490006 0x1c2448e87bd02a2 0x352c2e5893e819b 0xc8428c8a250ff2) (w 0x56c3e986650fe6 0x3340be817a81eb 0x1b4c4df856682f7 0x14ce28c8a2484eb)) (q (w 0x1fe42998e330fe5 0x56c07a82490642 0x3d60a880cd0fa6 0x207c4c8854f0fe9) (w 0x2d1c19a833109ce 0x327408580d1055e 0x1d0c013890d0d16 0xa443f5800d0f02))))) (q (q (q (q (w 0x54412c826d04e6 0x2e44d245338186 0x6040cb805f0c53 0x1fe20cbcde90006) (w 0x165c4b38a1910ea 0x1fc4152891f05d6 0x34844f9893108f6 0x1fec0918be504e6)) (q (w 0x19946a889f10cc6 0x52248ec0c302fe 0x88c086830b10ba 0x340138a2b1882) (w 0x24765d480c3123a 0xa9449fc61f10e9 0x14cc55387fd05d6 0x247412487f919be))) (q (q (w 0x27c40cb80c31752 0x198c3328d510ff6 0x3d46f48151019a 0x10ac21440cd82f6) (w 0x326c4d9841b187e 0x194c4c740f5950a 0x60c1f282bf0786 0x22342bc857b0692)) (q (w 0x5ee2c7856f0f1e 0x22b40cbc60902dd 0x158c5e789d918a2 0x1fec33085a90612) (w 0x5ee2b987f702f6 0x2f3c3e9875f0ed1 0x5ee114817b136e 0x273c214c98d0f1d)))) (q (q (q (w 0x1e0a299c5630786 0x1d7e5c585a98e3a 0x139c26980d30fe2 0x19943f98533095a) (w 0x1fdc131856f0fda 0x193c30e45338fd6 0xfac24a8b5d086a 0x139c26980d30fe2)) (q (w 0xbfa327c573095a 0x344417fc31b0b82 0x158c5e7850b0fa6 0x96416882ae923b) (w 0x134c32787bd01a6 0x1c74345891d09ce 0x1fcc3c486e30e4a 0x1e043c187430fda))) (q (q (w 0x1fec33186610812 0x15043f9464f8fd6 0x134c44b80d30fe2 0x17fc3fb84ad09ce) (w 0x14cc1e28ab68a83 0x193c53e854107d6 0x2dac32743c58682 0x24a421483ec8a67)) (q (w 0x17fc05b858f0fee 0xf144db85630a66 0x34ec12c817a878b 0x335c3f8888f16ba) (w 0x25a45e68bcf146a 0x1fcc1e287f70f02 0xc8454c87688853 0x243421487d30a32)))))) (q (q (q (q (q (w 0x10a63f981510f02 0x22b2299c8971161 0x1506470856709a6 0x35f2214c5330852) (w 0x1fa412c86ed0dc2 0x8a4622817b0676 0x15040a885f90be6 0xc5c29985730612)) (q (w 0x10a43fd86630fda 0x162432c417b878a 0x11bc1ac847b19d2 0x28d426985d70e42) (w 0xffc649888f0302 0x198c18487ed02f6 0x15040a884290ff6 0x5ee1e285730a66))) (q (q (w 0x5ea1acc341167d 0x122a0bdc359114e 0x6340a885750cc6 0x27cc2b18a350ace) (w 0x27dc52f89150452 0x29ac2be435982f6 0x8a42fd858f0ca6 0x124c48f87ed0912)) (q (w 0x223438e80d101a6 0x315c3c787831546 0x12b427387f102a2 0x1fbc2b18a350ace) (w 0x34442a143c58fee 0x198c3c187ed0e4e 0x163c3f987450ff6 0x2e5c29a852b0fe2)))) (q (q (q (w 0x1fbc4db84e309a6 0x1fb2214c50b0fee 0x24a43f98663123a 0x163c2d68579137e) (w 0x1e243f88c570fee 0x1c9433c86910812 0x10a43c7888d0f02 0x2aa40bd8359078a)) (q (w 0xd641e289fb0b5a 0x14c333417b82f6 0x38fc328861c86b3 0x15cc3dd8b5b04fa) (w 0x2d6c13e84591566 0x10a65b886f2878b 0x122e2d18b971635 0xfb2271c3210f15))) (q (q (w 0x1c942e045419942 0x10243c08b590f12 0x198c3f6831b1a22 0x1f4c4df87f30a16) (w 0x1e246254543979a 0x1f4c28585898812 0x1fea2e0c7f9179a 0x122c3fe850b0f16)) (q (w 0x1f4c19085c10a86 0x172c4d845c1979a 0x1f4c28584e28c9f 0x138e3fd87fd179a) (w 0xc84285861f1265 0x351a328cbcd0fa6 0x2bb461b46e185d2 0x134c42e8b570fe2))))) (q (q (q (q (w 0x1fdc4df87f3095a 0x1d1627187fb0b82 0x34ea3ddca250ff1 0x28cc3f8875319fe) (w 0x21d42e2861f03a6 0x1eec1878cdf1252 0x1d444b486030fda 0x1e0439387890d22)) (q (w 0x1fe43c184090cf2 0x1f4c4df87f30a16 0x17043fb87fb179a 0x238444847bb89c6) (w 0x10f42cb487589a6 0x142c43a88e10fe2 0x17043fd89bf0fe6 0x1eee3dd874509c6))) (q (q (w 0x54433c86f71559 0x138c32887450f76 0x5ea271cbcd0fa6 0x1c1c3f746518abe) (w 0x1fc40bd83f10832 0x26fc3f9865110ea 0x156a0bdc5c10fee 0x156e2718bcd137e)) (q (w 0x10644f485a11361 0x156e0bd85c10ab6 0x157c2e0817b0c35 0x150c271417b8ab6) (w 0xd3c2b78a388a87 0x44c14d810c8ab7 0x16862738dca8abf 0x21622e0c4bb13f1)))) (q (q (q (w 0x315c4e8461b83ba 0x162a328c7f30ff6 0x1d160ce8afd039a 0x94e102808904a5) (w 0x1eee3fe84bb0f79 0x14a43ac2e91501 0x2461048918cc2 0x1e9428987589163)) (q (w 0x2c723acc4450f2e 0x6cc2bd47a58bfe 0x159c64b41b38376 0xf2c4fb491d82a2) (w 0x2b9464b49298bea 0x133c253493382a2 0xaa4464498d889a 0x10243ed88430dda))) (q (q (w 0x206a154c31703ba 0x12d43cb49a58ade 0x27460ee88aa939f 0x1ffa4f4c6d3137d) (w 0xb1a4fdc41b0832 0x73c1ca4a2b999e 0xe561748d30839f 0xbd2535c16d1a99)) (q (w 0xb1401381cb04da 0x1e5a53ec025058e 0x1f8241bc849106e 0x8436c47e18642) (w 0x198c21f46d987ce 0x16ec1c888e0887f 0x35c42b243918b6e 0x325c0ab83910ca6))))))))) (q (q (q (q (q (q (q (q (w 0x21da1c8c1cd02a2 0x23862dc887786c2 0x10642d688ad131d 0x734332865311c2) (w 0x22bc50b4653887e 0x1c32985b70b76 0x16de0e6843f0cca 0xd041b083b103c1)) (q (w 0x175c1d841e1800e 0x175e00383eb0bf2 0x1ccc39f8b310f5d 0xfc43c189c305e6) (w 0x194c67387e88ca7 0xb8c0c0805b0bae 0x19940f085bb05d2 0x10fc1c881cd0592))) (q (q (w 0x10fc0e688e10b6e 0x2c1c4d4805680b7 0x21dc2da41e1800e 0x208c4fa41e183c2) (w 0xe4602b81a10046 0x223c508815f1669 0xe4464885bb0392 0x16c003843f03c2)) (q (w 0x2ca43fd405b8cca 0x57e3f8878112d2 0x15920e4c96716a9 0x7866b98d71174a) (w 0x55c0e4839182a2 0x1de43fd8c970ff2 0x198c3ff84091386 0x17da2dac2c9087e)))) (q (q (q (w 0x684113822503ca 0x1ad22dac5b50fd2 0x16d43328007145a 0x1fdc69d87f28b6b) (w 0x1e0c3cb8cbc8b6f 0x1c01086b48b77 0x1e5c3fa45f78cca 0x16d420c8c9707e2)) (q (w 0xb244ca894e8f5f 0x2134179843d0c86 0x190e3d9883d1096 0x1ebc32184b50ff9) (w 0x16d420c8c970bee 0x190e3f886650cc6 0x340c16482e90ca5 0x106464b86431972))) (q (q (w 0x16d402d86650cc6 0x198c0af46438bee 0x2c1c0de82bd04b2 0x17cc103894b049e) (w 0x1fa42fb86430bf6 0x16e2da805b0cca 0x1ad40108add058d 0x1994003805b0342)) (q (w 0xb1c0e68cce80b7 0x21cc424415f858a 0x390c3e441cd909a 0x1e5c41b8847109a) (w 0x107420d882518e2 0x93e3f4805b07e2 0x21343e482dd0399 0x7e423589d4839b))))) (q (q (q (q (w 0x2af44e1864b10aa 0x1bdc16e864d1c86 0xeec20487790cf2 0x7e63fe8797088a) (w 0x179420286ff1771 0x1f342868861189e 0xeec0fc87c70fa2 0x1d6c0e68797088a)) (q (w 0x31c441286650812 0x1f2c16e85e4839b 0x734429884f108e 0x102a0e6c82518e2) (w 0x1df41a683bd0c46 0x3bc1188887189e 0x313c1de840a83f3 0x12e42588231110e))) (q (q (w 0x1fe2163c7c50f9a 0xd3625d82dd10d6 0x1f1c3e682c703f1 0x1fec3fb87fd069a) (w 0x1de40e685470fe2 0x1e0c204871d0eb6 0xf5c3f4805b00ee 0x27e20e6c6650cc6)) (q (w 0x1ef44128c710812 0x261c58a89b083f3 0xb1e3328007142e 0x73416381f90ff9) (w 0x3bc3fd41cd849e 0x1e0c38e87f5096a 0x10741f683490ffa 0x7e633287f300b6)))) (q (q (q (w 0x172c127c511154d 0x20e441888331362 0x19944c387fd03f2 0x7e602d841d0cc6) (w 0x285c26f83c100d5 0x1c20e81f902da 0x1ae02d81cd004e 0x945b3847910d1)) (q (w 0x9440de802b165e 0x2ad406f808f04a6 0x28b441141bd804e 0xb2436c80070762) (w 0x19e437b8229067a 0x1ac0de81510cca 0xfaa0fcc1cd00b6 0x18c5ee425195e2))) (q (q (w 0x59c0fc808b04a2 0x1ac3328007037a 0x18e0e6805b004e 0x1ff411888870fed) (w 0x18c1f881bd8ff2 0x16ea031c7e900d6 0x31a44128c710e8a 0x19941f8841d0836)) (q (w 0x29f40688c0f16f6 0x16c031836b034e 0xafa031c06316fa 0x20944e182c9199e) (w 0x25c4112822912ba 0x1ae02d80630342 0x25c420d87671455 0x1ac0e6c95d0342)))))) (q (q (q (q (q (w 0xaf2035c06300b6 0x37c0fe8ccf05c2 0x25c4112895d00d6 0x16c03181a1044e) (w 0x59c6df865880c7 0x226a035c1130222 0x16c013806b09c2 0xba451680df0582)) (q (w 0x22941f6406b80c6 0x107462885d683f3 0x28dc671826d1afe 0x16c3328ce100ae) (w 0x1c22128c063160e 0x94e0a888251ada 0x92e20e824b0bad 0x92c10bc2170cf1))) (q (q (w 0x94416482e30302 0x94c3f48b070cca 0x92e02d806300d6 0x92a128c6630ae9) (w 0x20944f2424b887e 0x8940e680570452 0x18c035824b0342 0x1fc0a2405b80b6)) (q (w 0x16c5ed4063810a 0xd1a035c0070342 0x4441c6865908fe 0x37c5268823162e) (w 0x66c0d3806b05d2 0x6e1ca801b0046 0x1fe16482170fd1 0x7363cb83f11141)))) (q (q (q (w 0x16c00d88191c56 0x73425b87bc842f 0x1fc3fa801b0fe2 0x168c5bd407f80d6) (w 0x92e58f87ec839b 0x16c33c86f70592 0x92e02d824a84a7 0x85e12582c9042d)) (q (w 0x92e5bc86610ae9 0x2ffc56d842d08a9 0x85a15ec1a7000e 0x17b43b286f71642) (w 0x1fa45bd858f0462 0xaf400d882500d6 0x7343fc81cd0496 0x7341f88b7c839b))) (q (q (w 0x92c003836b0d12 0x351c3078a50839b 0x325210bc00905d2 0x1c372424b8012) (w 0x8a4656888e857b 0x1bdc18b8b2111be 0xaf43f481cd0cf2 0x78438442c78fda)) (q (w 0x78610b82c702a2 0x78410bc4d311b9 0x8a467387b683c3 0x54413a8708858f) (w 0x2a0c20d87d70676 0x1a5c36c42758836 0x24742b189c30592 0x78433c86f704ea))))) (q (q (q (q (w 0x31fa1a6c21700b6 0x18bc31a89c30592 0xd1c2b289c902a2 0x23f42068413136e) (w 0x1f5c0ab833a86d7 0x9d41b5834d0a5a 0x7340f086790dee 0x1b6213ac21700b6)) (q (w 0x5444f582c90a02 0x78429687d70ad2 0x14ac4db821700b6 0x1d7410b805b03c2) (w 0xd3610b805b03c2 0x9d41a6841b058d 0x2efc2948b6284eb 0x9d4163c897131e))) (q (q (w 0x78610b805b03c2 0x16bc52687670589 0x1ac0e683eb16ba 0x78400d882504a6) (w 0x2c3446e41cd890a 0x286a10bc1cd081e 0x12dc3d18253862e 0x122213ac7f11c56)) (q (w 0x9d41a6c8190e7e 0x1e5c1a64275883a 0x6c3f4882504ea 0xfc410b805b00d6) (w 0x2224035c1e1039a 0x1fc46e84ad0f2e 0x1fa0e6c06b03c2 0x2c92035c06b03c2)))) (q (q (q (w 0x73403580e70e6e 0x2372035c1e10fea 0x1ac412801b09b6 0xf045fd401b83c2) (w 0x9c1b488b7114a 0x1ae06f873702a2 0x24ba03fc2e11bb5 0x2294062810d08ea)) (q (w 0x2cf402f82030112 0x3141b084ea839b 0x66c0158b2f004a 0x56c03f81cd0302) (w 0x54464b802700d6 0xae41280df0036 0x12a2035c007075d 0x90c10f419b9c46))) (q (q (w 0x15a20e6c1a103ca 0x13540ab81510842 0x55a0f0c15b0e12 0x85e384815b156a) (w 0x27141d480591341 0x18642f18aa480b3 0x5f44d7421f8912 0x8c445e879684eb)) (q (w 0xd863eb89ea869b 0xda619b85e10ce5 0x15921b5c0df0495 0x1fe21cac5671ab6) (w 0x1a343fc43af8f3a 0xe0c3088ac4877b 0x29d45248a71068e 0xf062d18929161a))))))) (q (q (q (q (q (q (w 0xd9c5a185f107d9 0x102e2698568880b 0x197213bc45904ed 0x28a2206c5af16ca) (w 0xd9c44e43e987d2 0x10b647a84f28843 0x180421fc7750c59 0x2b5c2e287991696)) (q (w 0x1a443c787550b9a 0x115618b8a610cf2 0x17a221fcb4b087d 0x1e6422a86010ee6) (w 0x1d5449c8ad70b8a 0x11ac33c86910f1e 0x2a941dd831714c2 0xdfc54644558b9a))) (q (q (w 0x17a416783bb08aa 0x1e3c49c88c9103e 0x298423586790dee 0xdfe2e68aa5062e) (w 0x248a07ac16b01e9 0x15a221bc515086e 0x23ac4df4455870a 0xa0a23ccd630a56)) (q (w 0x6ac054829700ae 0x14ae6e58a370cb2 0x6ec1c086450e95 0x131626285e48b6b) (w 0xa922ddc21b1815 0xa4448445d785d6 0xfbc02786b48bc3 0x19f40278c908bc7)))) (q (q (q (w 0xa3c4f545f386e6 0x34b45a58a7314c2 0x168c6a445f78702 0x18465398a7e8c1f) (w 0x188e0d081a30145 0x1504112462d844a 0xc5c46745418bf6 0x27dc67e8a028bf7)) (q (w 0x9c462246438b46 0x1de2322ccf9122e 0x188432386538812 0x1b662b68b868d13) (w 0x1e2a330c6610ff5 0x188453046e58636 0x198e33187fa8dff 0xfa239bc3431069))) (q (q (w 0x263c2b18afb089a 0x1d1653c8c1e8e7f 0x2c7a3a5cd17137d 0x142c3aec3171562) (w 0x1d2e3a580528ecf 0x345209ec3c90279 0x130c63747738492 0x153c27b4775895a)) (q (w 0x143c48843e187c2 0x84c17d450d8a1a 0x1e62287c26312a6 0x12ec422454f84c6) (w 0x125c24c843d0f8e 0x199e2ff86668977 0xbea309c613094d 0x19a43d4477d92c2))))) (q (q (q (q (w 0x1e3c3aa85c31246 0x2dd43a24669873e 0x1b0435f83530df2 0x1d041cf85c903c6) (w 0x22c43fd41e38e86 0x5140348be486a7 0x5fc0918323017e 0x270a034c15102ae)) (q (w 0x11da35fcb4716e2 0x54471944778212 0x6023d1c70902ae 0x16220a9c91502a6) (w 0x1c243e987f91bde 0x21f22c4c15b02ae 0xfe61fc85ed066a 0xfe23d7c5431acd))) (q (q (w 0xfe6204875b0b32 0xb6416d85d51a79 0x1c145a585d5866e 0x1f1664487ae8f6f) (w 0x1c243e5c15702a2 0x1f360ad85898b12 0x33e448b82710005 0x20ce46487ec8fa3)) (q (w 0x1e9c3f6815d0779 0x18543d3415d8f7a 0x10f431087a88c2b 0x145c2e9878c906b) (w 0xeb457f8e0e8f1b 0xa0e2ff8282906f 0x1fea138c2710ff5 0x18743fd46318c62)))) (q (q (q (w 0x18de2ff86368c3b 0x15d231cc5ff0c71 0x185c3fd45758bfe 0x183630687fa8c2f) (w 0x118a140c5ff0501 0x11343fd44638bfe 0x114e22987fa889b 0x118222ec5ff08b9)) (q (w 0x17fc23244618bfe 0x116e22d87fa88cb 0xa1222cc4590ff5 0x18bc3fd42858bfe) (w 0x9f613e87fa8c5f 0x26f241cc5ff1309 0x17fc56048498bfe 0x215653a87fa9097))) (q (q (w 0x2c6a434ca950ff5 0x17fc57c48738bfe 0xe2e2ff838a90ef 0x2e32447c5ff15ed) (w 0x17fc582489d8bfe 0x19e2ff80669143 0x2da456c5ff1659 0x17fc5d340b78bfe)) (q (w 0x13fe2ff84fe915f 0x35fa458c5ff149d 0x37743fd48b78bfe 0x16fe2ff85be919f) (w 0x70a470c5ff18fd 0x17fc70141c38bfe 0x23d62ff8bb091d7 0x20fa47ec5ff1b29)))))) (q (q (q (q (q (w 0x1d3c3fd483f8bfe 0x152e2ff854a8e9f 0x32ba488c5ff1269 0x17fc0ea49178bfe) (w 0x14e02987fa83ab 0x22e216ac5ff05a9 0x17fc1aa48b98bfe 0x23ee2ff88fa86ab)) (q (w 0xe9248ec5ff1375 0x17fc66843a58bfe 0x24d62ff8a9e925f 0x1fea181c3030ff5) (w 0x17fc681427b84f6 0x16362ff858c9297 0x2dfa15bc2b70ff5 0x17fc55f49858bfe))) (q (q (w 0x23062ff88c0932b 0x1fea4d0c5ff1621 0x22443fd43098612 0x138e2ff84e29123) (w 0x19421e2c3c50ff5 0x17fc24546518bfe 0x9de13b87fa8917 0xdaa125c5ff0495)) (q (w 0x35543fd436b8bfe 0x14ae2ff852a9353 0x386a4c6c98d0ff5 0x17fc53149af8bfe) (w 0xf061e087fa9377 0x1fea322c6450ff5 0x1d2c3fd473f8e7e 0x4f62ff813c8e97)))) (q (q (q (w 0x1fea23bc5ff08ed 0x35bc3fd415382a6 0x1f463e887fa8bff 0x36123fdc9e91acd) (w 0x136c30944e989d2 0xba4487860901c6 0x14644da87828c13 0x26d665586488c27)) (q (w 0xbfa4dec4ad0cb5 0x155a08cc1190a32 0x98c3bb42ff87e2 0x27960258da493ab) (w 0x13c2402c9cb1009 0x20a4278c78f0ade 0x272c68485c49053 0x21124f4c78f0eaa))) (q (q (w 0x27a24fac83d096a 0x19ca508c1d30b96 0x26943cc83170c02 0x1e3c3c487550b8a) (w 0x172c50886650812 0x172c0e9882903a6 0x284648e8a288c03 0x1774284834508c1)) (q (w 0x12c005820113e6 0x28ae3108ad29437 0x28b620487890b96 0x2a5c2f788d11999) (w 0x75411288a1093e 0x15d40d188d912be 0x127e10081ed0016 0x183a468c0bf0299))))) (q (q (q (q (w 0x204251bca870436 0x283a2a7c8210a9e 0x161a507caab062e 0x283c44a45bb8b76) (w 0x16ec2c7854f0c42 0x176c50d849f146e 0x2b340e985cb0cce 0x8040f686010aea)) (q (w 0x153e064814c893f 0x225640989cb102d 0x158a00ec01d17e9 0x1bf433b4a0f89aa) (w 0x24ec2048789154e 0x283c17880ca8dfb 0x199400e86370dfa 0x169c2f78a970fd2))) (q (q (w 0x6a4397858706de 0x18042ba85cb04aa 0xc14023800b000e 0xd144f981eb060e) (w 0x127c2ed85dd0796 0x60c421401d8402 0x8a42f78c3d0197 0x74c0b787e90116)) (q (w 0x254457281eb008e 0x28244f983cb0ac6 0x176c3008575003a 0x127c2ee8345000e) (w 0x40c23b42f18402 0x2b9417882e10b42 0x27cc18383050ac6 0x2a5c2ee83cb068a)))) (q (q (q (w 0x18042ba801d1412 0x40e100849f0bb6 0xbc633285cb0df9 0xb8c29589dd1971) (w 0x28242d18ba31382 0x168408182f08b43 0xd0400e8a09152e 0x7ac10085db0bba)) (q (w 0x15d43008007093e 0x22c2c18e0c8207 0x60c42182291816 0xa6c01b82bf0fd2) (w 0x2a5c081814d0186 0xd041e5801d1412 0x7ac4f985dd0bb6 0x11c24f8305060e))) (q (q (w 0x8040e980070096 0x342a00ec6010aea 0x22c43d816f15ca 0x199401b808b1266) (w 0xc2c18288d11876 0x158c23b8ae48117 0x171c04580bb0dfa 0x1e0c3c787330eaa)) (q (w 0xd0433281d30b96 0xc1c51b83450796 0x17bc61d800d11a2 0x7bc2dd85a7152e) (w 0xf4c2ed86010aea 0xc2c18289f30bba 0x76100801d03e2 0x1f62045c9cb1089)))))))) (q (q (q (q (q (q (q (w 0xce2081c5191396 0x19dc3c986f70f9a 0xa6c4f287d70206 0x305c54b829913e6) (w 0x198c10081f103da 0x40e2e581d3003a 0x1f7418d8aaf10b1 0xa6c4f28103102e)) (q (w 0x74c60b8a970532 0x8040f889f303da 0x40e00e86630cc2 0x2a5c65382711891) (w 0x198c0f68cf50c8a 0x32320f7c2010bb6 0x205c46482f18452 0x34425487f08637))) (q (q (w 0x19341588703095a 0x163c0c18ca10e72 0x15dc2dd8a6f0ae2 0x1d542e2856d0636) (w 0x1e3c37687790dba 0x172c40484090cf2 0xed42ed81ed03a6 0x198c33082010bba)) (q (w 0xc6e00e810303de 0x9640688c150c39 0x12b440282ad0562 0x192432686dd0c3e) (w 0x160400586610cf2 0x17bc11281831942 0x7b40e985cb0b1e 0xd1433181f10bb6)))) (q (q (q (w 0x40c0f782010bba 0x40e3bc831b003a 0x8a418dc8c91129 0x172c37681031816) (w 0x176c331866103a6 0x40e204801d0402 0x19e437b82f10635 0x7b40e985cb0206)) (q (w 0x198c33082010bb6 0xb4c4024103803a 0xb240f781d30b96 0x2022178c01d0206) (w 0xb240f782f105a6 0x40e00e86610206 0x172c081808b105d 0x22e00e866103a6))) (q (q (w 0xc0c081c5730611 0xb244a1831a83df 0x18c4307859f0452 0xf2c0f68b03152e) (w 0x8042ed808b0bba 0x74c00e86630cc2 0x2c2418d42f18b96 0x89437b82290bde)) (q (w 0x172c17881ad0cf2 0x18c40f8800703a6 0x7b45818a9703de 0x22c2ee83cb0cc6) (w 0x7433082010bb6 0x17742078b60803b 0x206a00ec01d0402 0x742ed408b8f3e))))) (q (q (q (q (w 0x4dc0a5401d8402 0xbbc2f441ed97ce 0x98c18042018bd6 0xbc627380d285df) (w 0xc9a180c943066d 0x5ac6a7431b8406 0xf4e18b89ea8797 0x14a23bcb190ac9)) (q (w 0x13542b2449f8a5a 0x328470e85dc8b03 0x89420e8d151432 0x169e4478a108b43) (w 0x253a2f7cac71585 0x27444294601887a 0x254c3f646fd9042 0x1ce61168d8e8e5f))) (q (q (w 0x155a3c9c80b13cd 0x213419e86f50e66 0xabc69b82ac8fb3 0x2016199850e855f) (w 0x62405c40f14d9 0x323c0c04019887a 0x214e236845c9043 0xd1a42cc46f08b9)) (q (w 0x602275c4eb1252 0x90c6e58a49053a 0xb4c19c487b848e 0x24ce5068782912b) (w 0x6364e0818d0f49 0x13c24a8c519138d 0xaf405149c18b9a 0x39e073824a938f)))) (q (q (q (w 0x34340801b0f75 0x1fe45b8881e8497 0x27761f683f10832 0x2796331866508c9) (w 0x1c6c24c834913b9 0x34421a87f10e86 0x1c6c24a84ad14d6 0x34421a87f10e86)) (q (w 0x1634317845e93bb 0x27ce1f383ad0cb2 0x11c432d858f075d 0x27cc1f8841d114a) (w 0x125424c84ad0692 0x1fc421a87430e36 0xd1457a893c93e7 0x28344b983bc941b))) (q (q (w 0xfb464b87a707e2 0x1d0c38d84990692 0x28c3fe82e913e6 0x1fc421a80d10fea) (w 0x1a044f287ed01be 0x12521dec9dd0156 0x240c12589dd8b52 0x2ac21a80d1077a)) (q (w 0x12d44ee43bd8fe2 0x28324eec7f10ffa 0x1a0406f82e90fa2 0x12d44f8890a93e7) (w 0x178c1a489f30ffa 0x344380892107e2 0xd0c3fa86810fe2 0xef4055846508be)))))) (q (q (q (q (q (w 0x17a452987649217 0x163c2e683170462 0xba442a865b0ff2 0x242c3f481dd13ba) (w 0x2f5c22f846508e2 0x1fb41de843501a2 0x11963fa80ab13ca 0x163c24a89050c99)) (q (w 0x6c5bd87fd1736 0x34448180eb0496 0xef43f880ab086a 0x27ec4fe87f881d7) (w 0x1fa41f683f10832 0xfbc38d87e48497 0x248402785e98e86 0xd40a881148c9b))) (q (q (w 0x1ff40ce82b91682 0x162c23987f90f4e 0x4d420c841b0b66 0xfb42c783f10826) (w 0x126425683490496 0x37c3a1871b092a 0xef407586810c9a 0x92e06884350fe2)) (q (w 0x92c23283ad0bd1 0x1a043f8843501a2 0x1e243ae40eb81d6 0x15a40a884090dda) (w 0x2502125ca350a16 0x21ac26385630a16 0x5ec57d43bd8ff2 0x2e6c1de44138e6e)))) (q (q (q (w 0x198c3f6824b0ffa 0x246c3fb8cf101c6 0x3ac24e8413026a 0x92c08d884a8497) (w 0x237400684a1026a 0x46e05580eb093a 0x270c164898b1735 0x158c20d861516e2)) (q (w 0x46c238846f131e 0x3ac24e88dd01c6 0x2e14460411b8156 0x2e6c262424b9392) (w 0x33c43fc824b0ffa 0x11c407188250fea 0x127408d8343089a 0x10b42ab424b81d6))) (q (q (w 0xfc40a387d30a26 0xfb41cc8049009a 0x128421a817507de 0x2ac24e88dd001a) (w 0x38c08d88250fea 0x112c3f9846f08e6 0x3ac2508b6d01d6 0x22a41cb424b8496)) (q (w 0x22240ae43978e6e 0xeb4231866303f2 0xe5c071811b0fea 0x127446e800d0496) (w 0xfbc07584a10156 0x15a2075c0eb0942 0x46e0a88c97026a 0x3f20aec5691049))))) (q (q (q (q (w 0x1340a340fd8b1e 0x59c45d41f98092 0x3c40108b6e8497 0x36ea1cbc0eb0156) (w 0xef63f484090dda 0x3ac078802107a1 0x2ac1cb845f068a 0xe5c25083ee872f)) (q (w 0x128435a43d18a06 0x89a209c39707a2 0x1b2c279442d8bc6 0x1fd4250843518c2) (w 0xf443c187270fe6 0x7e40ad43d1872e 0x3dc6f241f982a2 0x106420d86be88cb))) (q (q (w 0x4d4237856502a2 0xf4407584a107da 0xe5a250c397093a 0x3ec2b244c58d62) (w 0x112c226846f0b1a 0x127425084c5026a 0x1c07483d1072e 0x2ae05580eb0826)) (q (w 0x3ae22f84610cc1 0x18721cbc0ab0945 0x118c02943d18ae6 0x1746fc814a8827) (w 0x117e2d788da80bb 0x12761a285310825 0x83a250c0c30289 0x11ac579420f8482)))) (q (q (q (w 0x298451289eb0de6 0x131e5b8833a898b 0x55a289c0cd192d 0x338c02b45af819a) (w 0x2f822d9c17f05c6 0x2ac70a449b8936 0x2d7c58685e994ba 0x2bfc09281488c3b)) (q (w 0x196e56389b08c9b 0x17a41b388231619 0x1b2e256875c8d63 0x1cde2f4885d11fd) (w 0x1d7637b89470679 0x16ce2d98b070301 0x95a3b2cc590bf1 0xd741a947e58406))) (q (q (w 0x1852411c4590956 0x22ee38488a981ea 0x113c5a748c1904a 0x24165b88ade91ff) (w 0x20720aac1550f41 0x1e86407885716d2 0x19ee03980710cf5 0xcf21bcc59506f1)) (q (w 0x1bdc3a2807900f6 0x1e4437d40798cf2 0xe6c27984f90076 0x1ee21e84b90962) (w 0x279a1cdc4b70ab1 0x341c69944b785ba 0x17a426d81c289e7 0x1b7c0e5810e8b2b))))))) (q (q (q (q (q (w 0x72e05c84d502d2 0xcec19c81b716a5 0x16720dbc6f70d22 0x184428459d8e9a) (w 0x1d3619a88048df7 0x11dc1ca84e51799 0x3045f6416982d2 0xe562098c128183)) (q (w 0x6ba209cd991ac5 0x2c03441a98352 0x17a44c28a0080d3 0xe261c48088835f) (w 0x236411285f107d5 0x325c12944e58346 0x1fa41ad83ad142e 0x19842ba83ad09ca))) (q (q (w 0x12cc69442538fda 0xcec30c879717a6 0x22fc3d983f1192e 0x97c1f78a1707d6) (w 0xc5c20487db0dda 0x1fa42bb835b04a6 0xeb4330857509ca 0x19f2129c6650fda)) (q (w 0x13961d680070906 0x156442684b70f91 0x12de2568b0d099e 0x8a416489ad0a55) (w 0x142437983390a92 0x28c30c850b1bfe 0x1fd433c86f7000e 0x19e439986f7096e)))) (q (q (q (w 0x2fdc3eb844b0f06 0x25cc207844b106e 0x198450b83eb07e2 0x13943f889ab06b6) (w 0x94e33283ad04a6 0x237a25bc9571359 0x1f5c25b87e904a6 0x1f5c46f44b7842e)) (q (w 0x14ae47d825689cb 0x152665c82e311e5 0x1f5c10b82530851 0x1f5c10b88de8f67) (w 0x19f23e4c2530fd2 0x1fd2402c3ad000e 0x142439e88578802 0xd1c1d688050896))) (q (q (w 0x68c4ab82248e7b 0x21b4633885f0e7a 0x12dc10b87b30f92 0x12de12983ad0fae) (w 0x112c6af806710ad 0x24440d188050936 0x217c41b8aff0156 0x19841d6800707de)) (q (w 0x20da39ec4b704a6 0x152a351c3ad0d46 0x198400386a30156 0x31a42c2454b900a) (w 0xf961af8b0f07ca 0x5a430a88bd1001 0x1fa43ff893d1086 0x92c63746a387e2))))) (q (q (w 0x124c32a86a30796 0xfbc1f583490b06 0x2444239846d0306 0x10d405584611072) (w 0x1c741f2883715fe 0x15d40ea87f90f06 0x19841d6800b0fe2 0x12dc39e854b0252)) (w 0x1cf42a5877f04a6 0x94e33283ad096e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,98967926202513),(2,220453289410566),(12,6937391256114866212516770131591240),(13,136903090692231),(14,1941675),(15,1117019163707097185),(20,7674750846158937096327),(21,1008920128266493985),(22,65289410570967669760229511),(25,72845750544066088493457553),(34,544759510679549847462585991314),(41,995415378846400626),(43,1121499123901980838),(44,936862535705043083),(45,963884132261617799),(46,61964384996721368115658891),(49,63173310847859545213141137),(51,75264487744112722489966707),(52,842272645986779169),(53,1035930730847658123),(54,4888573282713417055802934101672075),(60,409871001498091537),(61,471006293541859169428238257925715126272006),(62,71334740848004539675189385),(63,55315034689386229911437448),(69,8486340006663701348390),(75,1378133375638200343),(81,1035928528602734689),(84,118761685672083),(85,14161666199),(88,7896138809287613046923),(90,13651113095330338922551),(91,1121523865396904051),(96,4462657536921223530864991035064458),(101,91812442529834),(102,102816082436129),(103,995394484165582994),(105,117659959230487),(115,7932937721842857205875),(117,117661972979858),(118,117659959230615),(119,12618090910408166268998),(122,123709487816849),(126,1657452763560935471),(129,9187514496480701751410),(140,14021083914119762370589),(141,972894081637285921),(142,13355960679953819361322),(143,2139948428184489377798),(152,981870491076845706),(153,66497783078335928956305556),(154,123709286916303),(157,7969961829224621981831),(158,75264487703576477149823091),(161,121508719665298),(169,75264524642104469267742834),(170,1441184320109912089),(171,10470162465),(172,119311441748175),(173,15033663521),(174,972891879459979297),(175,8597025012095827361942),(176,1008908581313396769),(178,87046201142925664113098776),(180,123708950945945),(184,554650336534722060719389507718),(187,282281158779341907734066233391),(188,222104838832168),(189,132506252452040),(194,31131758528153741401669642),(195,13208413748962376736809),(198,75264524642109967228846195),(201,747804643539490373091471999016),(203,75263565195218960382132368),(205,69521204589650608743833750),(212,1085467577432727686),(215,69823509831548701609443443),(217,1612345298024603689),(219,1072090530620873365907048841248),(222,1117024664418910255),(225,74962256293718162583183475),(228,13873068562588726337592),(229,68010010214469245141696659),(230,8892172917275381571719),(231,128102769434758),(232,8892371075658583056529),(234,8523413677836462268531),(239,34759827421229969580310534),(240,118207970197537),(241,140212620060282283904344466085960017395722),(246,544759510679549847462585925770),(247,9187564036076602826866),(250,18438258805648117498970122),(252,8265132248550264102945),(254,98967926169768),(255,1121530462130905259),(256,7464223873909382567510261274902572),(260,1040455770481967273),(262,1067467472507240593),(263,8707705472140105195665),(267,13892812833),(268,6125540257300004097690147737665578),(270,1085468127255675049),(271,508960090381312032),(272,96768433111086),(281,1121528813870080169),(284,1441218403963764753),(287,33851841631294956146851856),(293,66496713050082214595928203),(295,544998784078979163),(296,1859771),(297,120410416275595),(298,9187564043226314096814),(309,36272091640008663909163026),(311,968375087236817043),(312,100617462112370),(314,131953543487632),(315,9003029039695694815346),(317,75264524642085775422398578),(318,100617327632498),(319,616566985868164852638689968280),(320,819754100241612915),(321,837768498751094899),(322,837769598262722675),(324,132506655137993),(335,8302030241399372595339),(340,32439284400175),(341,179773641162792),(343,767611684168065468537604784168),(347,9187564043226246914162),(350,102266863739015),(355,1121528813467689167),(362,75264487744115471537471603),(367,118479157797546218477649944),(370,824256599686324359),(375,517946396431999002),(376,9187491977934889467927),(377,30789479956497),(380,916185041101049062167285293083),(383,1585381974309830688),(384,4026990640),(385,9187564043223428407410),(388,9187496482082192269426),(397,103916332548273),(404,12685099164),(405,53330005327897),(415,220457719136328),(421,297137346941367964621597106216),(422,4464621025927287398432),(424,13208386727914703872047),(425,8486470661086043594866),(426,9187564043223495450739),(428,995415378846400698),(429,1085487920612253835),(432,102265050824736),(436,114859759302076631938990136),(437,6863013050369298194547),(439,8523413693231168536710),(444,113652235457531251960594505),(445,891425031574052344718489354278),(447,4427727516887469686832),(450,121510599196879),(452,7674750867600420511884),(453,136903225057395),(454,136903225057464),(456,1121520016166199329),(457,66800678634040638034854036),(458,8154442781860782784658),(459,972895730905170071),(461,12986944724889504055321),(464,1121520016703504534),(466,1103481976277581939),(467,1040451924674601105),(471,16106979408),(475,72845861093901949281116299),(476,199018182058061),(478,9150404811359294816288),(479,36271648864101102483046444),(480,9187564043225575850098),(482,968387731620257906),(488,1099004767009914994),(489,3959881760),(494,7932924208295196278922),(496,7018540696129529389610611375349786),(500,8486475169637500330190),(506,1837530776011939919),(508,4464621020979418177569),(511,11878752288),(512,1117024664419754081),(514,8892371099301170503857),(516,413),(517,1121520016703488160),(518,1121528812863619241),(521,1121528813467205789),(522,70428415458710187276583046),(528,1040449725651345608),(530,8265069139327850340378),(532,131951059501088),(534,981898531509231782),(535,1085497266527494176),(537,8855446083207043825808),(539,50033618231375),(543,36271980955053816499568689),(546,53332488683552),(547,34458149440711615975153682),(548,846853145309220565352855535686),(550,118211795902578),(553,117112149532786),(554,1013431426153570464),(556,118211661160562),(557,120410684416114),(558,981902380739747955),(559,9187564034427402395801),(561,981901281160478835),(562,515031419168469552435939123339),(571,1013428677307007133),(572,1121528813467689120),(576,73752592532275843088703636),(578,118211393020039),(580,3959816224),(581,9187564043225978699891),(583,102265722585134),(584,972895730300936330),(585,1540279456911474758),(586,1540279456911474710),(587,1540279456911376406),(588,1540278906820018198),(589,1035947225468428422),(590,66801084584032741841150098),(591,8302030246898272804978),(592,56826191963904516446953612),(594,1085494516071653521),(605,846825948315481241548315213846),(607,1837521980254421017),(609,9187523502580377649304),(610,540494635031035936),(611,1441283831818059808),(612,36271058496239748084465688),(613,136351656140832),(623,132506251927705),(625,123709890822259),(626,1080966175619670048),(628,75263048690874751508447377),(629,596756922666754781139208569008),(632,63229167198250),(633,6863017558367844589683),(634,1558296054712647706),(635,1558296054712582170),(636,1558295504352788506),(637,995411530085949640),(639,121510196109427),(646,1747449987975569480),(647,6369444173129812637842476311650351),(649,123157853102113),(654,1837521980522823709),(656,132505983885488),(657,53331682918429),(661,594267440659900176538755268723),(663,66196547657538609962229900),(665,75264524615084520771281096),(668,131955220553809),(669,63778184716348),(670,1585320400987529296),(671,12987052816778052313120),(672,8892267506062165672111),(673,15101305032),(674,4243215055548873891887),(676,9187523502031762809013),(679,66498779238556251163148428),(681,1585320401323098192),(682,15054128484548048707616),(683,1585320401323032608),(684,1585320401054597152),(685,108203325485551235315195983),(687,7969808679346279465096),(688,4169378541857359388732),(698,1859699),(704,1013430876867133593),(708,15100772385),(710,9187460449436949430387),(714,72544072590571531473723507),(715,119860592607314),(718,15053047625036465766440),(719,1121530463808970936),(720,72845418403579824480551057),(722,1085494517279613073),(723,569518312498405754068289568883),(724,343),(727,102816082526241),(728,1558358726942613530),(729,1121499123834781831),(730,4132543599405718667321),(731,13651626562313849069618),(733,72846340961487379489980587),(734,9150666051479267508390),(735,8855473049823051710520),(736,124528251687765581783891993),(740,6577274922),(746,7708226869975078991171395145662512),(747,75264635128894884081246356),(748,131957301444753),(752,8523229028602338467990),(753,119860660584619),(754,4464621025927824343072),(756,127008090284239),(759,1085497268072366281),(761,69521278372141447976935558),(762,1121528814205984944),(763,279806186760348060139592679456),(765,11806956639300933345312),(767,1121515066619011186),(768,522480784801194034),(769,114860719424482289627127837),(772,1121514517198987417),(774,16443531378),(775,1121528813869990059),(776,1842038771739328544),(777,50033080901658),(778,10201727009),(779,15235178610),(780,53332488618016),(781,32989308641306),(782,1121528813870309583),(785,824254950284402785),(788,56826413324833400894414988),(790,824255500577087585),(791,136905641074802),(792,136905640812658),(793,1121498023584923801),(795,136355885252723),(796,134704402956403),(797,8854982154164328136778),(799,131956428611680),(801,75264524642109967967109296),(802,8892371076209278574706),(806,66196068168295132548989075),(807,9150670554527931367533),(808,103371644061222677013782550),(809,377),(813,9150670557827942711495),(815,9187577545777181294761),(816,1794162),(817,1532018),(819,14631256179),(820,517967839324946511),(828,432),(829,213860313587730),(830,1035945575932575878),(831,216055242899462),(832,100615582834826),(833,213308745809960),(834,222652312666118),(835,224853617901608),(836,66528171851864),(837,3449143),(838,508950742317662225),(839,62126366777376),(840,3547451),(841,13355951666156689383471),(843,9187491979034602627275),(845,3318039),(846,127008760193063),(848,3318043),(850,968382784086392978),(853,3350817),(854,216057524879400),(855,98416425255046),(856,136904701567183),(857,3187015),(858,119860660584586),(859,162181455118376),(862,17531343052985563827470346),(863,1117024661198209056),(864,17531121683048928624328710),(865,64986551913254707258335368),(867,3481903),(868,3547439),(869,114859759901043836433424416),(870,3186995),(872,1630362445313171503),(873,123708548259985),(874,118210990121095),(875,8486470663288824971398),(876,9150666051478663774307),(877,8486488680436113793171),(878,3547447),(879,65289927079803932852248712),(880,1121530462734835865),(881,3416379),(882,544998783004925981),(883,1040432681274695830),(884,1711434386572542012),(885,1441214007192518703),(887,11807033199947459985440),(889,4026925088),(891,3547457),(892,218258695880776),(893,61964384938171274156474513),(894,747790745615525802459376517167),(895,66528171925564),(896,64685206127272410331078795),(897,1824024375511933004),(898,224306009833544),(899,463920795237351503),(900,10470228001),(901,100617193595030),(902,1013428127618302105),(903,3514703),(904,1040455773166362759),(905,186372858675272),(906,1657456618092953697),(907,3383639),(908,34760011924705551143452694),(909,3449175),(910,3514711),(912,9187564032779745624237),(913,199019188731978),(914,3416411),(915,3514715),(916,842269349062525062),(917,1035949424760234190),(919,11437819058456290058278),(920,36574286124867380379582496),(921,3514721),(922,8855473083357954695207),(923,1040453024387555530),(924,59485386977857125768472550465236992038),(927,72846267147486191104483442),(928,3449191),(929,420),(930,50033148420166),(931,66524144861216),(933,8302030246898474532978),(934,777520040665255825968759955489),(935,75264487744117670493724786),(936,3416427),(937,517964540790104090),(938,3481963),(939,1121523865665241272),(940,65894057930196371574030368),(942,1950154857059385376),(943,517963990832963606),(944,118203473354823),(945,69521389070625237620080840),(946,1085497266796888209),(947,114859759901114763456241696),(948,3221487645),(949,3449203),(950,66528171720760),(951,1121528812594897041),(953,1085495067438080145),(954,70125962498741015371522135),(955,30790016974870),(957,66528238829624),(958,6368825186185023938097789209231366),(959,127008023109834),(960,416),(961,428),(962,1049465170840576134),(963,114363102503051),(965,66528171753532),(966,63779258458189),(967,424),(968,1504253408134668358),(969,792356586808438597562869219360),(970,75264524642039040540368928),(971,53332220182560),(972,3959832618),(973,53332219920413),(974,7584153680),(975,63228831383590),(976,96723216235197071279128608),(977,123709756244001),(978,1121528812863561843),(980,63779392733266),(983,123708481151121),(984,544999334170386520),(987,63145794518835847095676071233095958580),(989,136349643120727),(991,136351656902713),(993,32989308665882),(994,1085491215993086097),(997,1085491215724650529),(998,1277985),(999,62127708962833),(1000,8523224525002308198514),(1002,1116992773615460380),(1003,12483526717),(1004,614085963759079988423983235104),(1005,32989308665903),(1008,126454307012669),(1009,1080949679992873053),(1010,1080967826297389200),(1021,123709756219537),(1023,131951059410991),(1026,1035948325181448331),(1027,9150593984536427307062),(1029,132505849684173),(1034,9150593984536695742522),(1039,7583957040),(1040,128105185665196),(1041,8486470658337264525426),(1042,15033630753),(1043,63228831416362),(1044,8486430078658799058986),(1046,1035951067315855456),(1049,175934343151664),(1050,544998783407841367),(1051,8080619774019407945867),(1052,1103499570611110003),(1055,8302016736099458162803),(1057,26391433527334),(1060,1121523865061326963),(1061,8043753311868605218931),(1064,56825306493165181198278796),(1065,981904030141407347),(1066,9187564043225643262066),(1067,1117024664420090039),(1068,995415378779332723),(1069,544997681010171936),(1070,14832836817),(1071,13893189833),(1072,62126433886240),(1073,931005871798895180185370263648),(1074,11812552750),(1075,517946946456313882),(1076,9187564043226247241842),(1077,544997684231733304),(1078,113813212446865),(1079,238048025903136),(1080,3449209),(1081,9187564043225978830963),(1082,1121523313090437255),(1083,8523377665534265466995),(1084,119311441690777),(1085,9187564043225642967215),(1086,66527433523256),(1087,1666398390298755122),(1088,53332219789341),(1089,15385107038258634383442),(1090,508960090113040416),(1091,544997684231667760),(1092,131951059804241),(1093,8117288054694178029595),(1094,3481959),(1095,981902930294153331),(1096,121510464962674),(1097,48384350666774),(1098,1441218405239021600),(1099,9187564039927309738191),(1100,1040455773166624934),(1101,119311240388806),(1102,9187460451637516640371),(1103,118211460325511),(1104,6863013045421294633075),(1105,132506722107599),(1106,116562259992721),(1107,1121528813870252239),(1108,1013428124195684385),(1109,11142297321521979711530),(1110,134704403030131),(1111,134705007009907),(1112,75264487744095128156168307),(1113,891425033308082321392344514600),(1114,103370832354893808502767703),(1115,75264487744095128089059443),(1116,9187564043225643245683),(1117,123709487775777),(1120,14429650977),(1121,34456378341592113233592338),(1122,127005875372078),(1123,127005874331694),(1124,175925820325936),(1125,132506722082992),(1126,118211527385238),(1127,968374537346556018),(1128,66497856869814173953056908),(1129,972895731307700371),(1130,132502896615594),(1131,132505110650929),(1132,1044962122311065775),(1133,1121523864993988761),(1134,972895730905047175),(1136,616566683599636299254683041907),(1137,9187564034978970435768),(1138,1585320401255989280),(1139,12986944727088460570656),(1140,3481935),(1141,6973707030560253460595),(1142,1666466560019808338),(1143,8855378505021028368525),(1144,120407060603014),(1146,8523233532751855820915),(1147,707150362641645626),(1148,102814874558598),(1150,6863017558368448749683),(1151,64987621918987124745617555),(1152,9187564043223428407462),(1153,117657945956491),(1154,1657456613932204111),(1155,96768768712843),(1156,1040432131183337622),(1158,3416445),(1159,1121530462063755417),(1160,7785363769252576936051),(1161,28110587807869520008265734),(1162,1121528813870252205),(1163,569518312461471699435135221875),(1164,4543799540227452726747481758023706),(1165,127008023118031),(1166,569518312498392242719450267763),(1167,12550070355),(1168,127005875364010),(1169,50583642456143),(1170,66801158213357756927279240),(1171,13208413754460270542886),(1172,1121528813870227632),(1173,4482848325663525781442146834940040),(1174,102816149790859),(1175,134704335847539),(1176,118211795427475),(1177,47834259308566),(1178,12766128796983192379418),(1179,1085491219214500000),(1180,3481969),(1181,123159933321309),(1182,1080987070167130256),(1183,16442597468),(1184,544997683493404731),(1185,321),(1186,4462667441651496664702395689869452),(1188,6494024117452704669832),(1189,1121523862913581171),(1190,4462667441652123926058495919726737),(1191,63779392602162),(1192,12765664862997775097882),(1193,11437499272096421175334),(1194,4169401060405050572832),(1196,65289669010057027776749704),(1197,1441214006319906845),(1198,102816082665617),(1199,1040455772025577647),(1200,17833685210871661313736710),(1201,1918659564040838266886),(1202,1918673076490464280582),(1203,16643956851),(1204,3416435),(1205,118207567044679),(1206,13651135613327402033207),(1207,936862534430220454),(1208,100617059377297),(1209,132505379938511),(1210,1693419988063158328),(1211,13208332681418425950255),(1212,981898529428553863),(1213,13872496542212252172313),(1214,1441184319505956881),(1215,12685009069),(1216,11745444009),(1217,3984830019282997207066),(1218,981904029939548275),(1219,132505044328583),(1220,12765664862997775466522),(1222,968391028141899890),(1223,1085491220020134095),(1224,208914793332796),(1225,11811536939),(1226,126451622764594),(1227,8486466158037782855851),(1228,136901614207129),(1229,1013428127551529110),(1230,8302003220902328230038),(1231,202317723467824),(1232,1103501769634365555),(1233,118211594215559),(1234,1035930176594927674),(1235,1657439569421631536),(1236,9187564043226247209074),(1238,96768768565387),(1239,1103484175300837491),(1240,9150670557827942711496),(1241,123709622509772),(1242,113647919167146770964578360),(1243,136904298930380),(1244,1085480771773636655),(1245,950359589014364275),(1246,1121530463204606041),(1247,123709890977992),(1248,63229502742570),(1249,3758489632),(1250,114363102093451),(1251,8486340044054143639649),(1252,9187577558973267247304),(1253,59379735453738),(1254,74961702814824861489430680),(1255,544988887064903712),(1256,11142297323721472737327),(1257,8486326530506415587462),(1258,517946396499173398),(1259,132506252378321),(1260,123709555318944),(1261,1013429776415981724),(1263,136905573990569),(1264,132506252337312),(1265,100617461899411),(1268,8486484121854327513130),(1269,4026990624),(1270,53332421525578),(1271,175925618802717),(1272,15034171485),(1274,9150593986729276547159),(1275,1121528813870252208),(1276,124528251687765581851000857),(1278,62129386946608),(1279,8523206506205483950226),(1281,8560329705974331482318),(1282,13960339531),(1283,13577312604388663763017),(1284,1085494518957400233),(1285,103916131229846),(1288,569518312498405754068088193139),(1289,53332421574688),(1290,62126165450784),(1291,132506252337354),(1292,1085497266461343889),(1294,132506252337350),(1295,118761685926023),(1296,113812741693515),(1297,1121530462130856089),(1298,7584055356),(1299,136904768421977),(1300,8486475169637500305608),(1301,1711434386572673083),(1302,130300249006139),(1303,7674534665130150518817),(1304,13577312604388260962351),(1305,75264635363109005894017224),(1306,1121520017039089872),(1307,9187564043226314039467),(1308,13208413754460270772294),(1309,1008926169808633888),(1310,116010826260627),(1311,72845344589573134576918664),(1312,8265132239754171080737),(1313,1008903082950590497),(1314,8560329705974331457736),(1315,1040455772629491847),(1316,1121530463808970968),(1317,13892198475),(1322,75264118786712700272099528),(1323,1121530461929537689),(1324,136904768463029),(1325,12618554794363924963398),(1327,1121528814205984976),(1328,7785553980),(1330,224858248552505),(1331,12987016787981637378080),(1332,4169450593402606714912),(1337,27448025128),(1339,33853797224871843798065199),(1341,14832754893),(1347,1121528813870399654),(1348,359),(1349,53332421509152),(1351,936836693155217457),(1352,1121528813870358736),(1353,1121520013012082833),(1357,1711434386572714076),(1358,1558295504352829466),(1360,1837521980254511180),(1361,463919145969901590),(1362,7248511035),(1363,66528171884636),(1364,75264118786712700137881800),(1365,1116994974383554617),(1367,119857236893723),(1370,123708950913169),(1372,11476099122),(1373,65289410557456870878118033),(1380,972895730301067417),(1381,132506654728361),(1383,968389381894381703),(1384,12987052816778924843040),(1386,62128917176368),(1387,1414162722278776874),(1388,127008761258150),(1392,118207768879242),(1393,63475173277808086433841299),(1395,202317723467823),(1396,1441218408795824169),(1397,1121520015696437393),(1398,4243215057748501389391),(1399,202326246490160),(1405,1085491220020134100),(1407,121510733349021),(1408,896308694488260742),(1409,1121528812326477993),(1413,1121528814004502732),(1414,136903762043084),(1415,1121523315976560841),(1417,8486470650642897944723),(1419,136903761952921),(1423,175925820325920),(1424,175925820260384),(1425,12214804537),(1427,108208011521560239842902054),(1428,13651707627107141738546),(1429,856711332602670283501880361034),(1431,65288746528717261354746001),(1433,32989040082969),(1435,8265132240304329556001),(1436,75264192600716640590872729),(1437,132506655072457),(1438,6494033124652764766344),(1441,1044962122311327951),(1442,1121515068766748853),(1443,16644489273),(1444,9187564044322335940742),(1445,224857711607857),(1446,13208918209852317950050),(1448,1630417428209827938),(1450,13873068562588793446456),(1451,121510599155912),(1457,1121528812595175628),(1459,1117015867454570701),(1461,16174932169),(1464,16107307057),(1465,64987289796530653948436616),(1467,1630356946144419851),(1470,127007553347719),(1472,123159932698656),(1473,1040449725315375251),(1476,1121523315305160857),(1477,12618090910408166268950),(1479,64987511238522682488291475),(1480,1121530462063730841),(1481,12618036865563303231567),(1482,108208048433055081740124230),(1483,1085495068377948360),(1484,1612416770911297606),(1485,16644243513),(1486,1117010917370249273),(1487,123314898221713155573776440),(1489,1121528813870399686),(1494,4464639049123836264488),(1498,1013428126947156118),(1499,1121515068766724249),(1502,1711427238203187229),(1503,123709756661965),(1505,4464621032526035189812),(1507,175929981050912),(1508,1711543786435682336),(1509,213308745850927),(1510,123709890822301),(1511,1013428677374443677),(1512,1441184319908610073),(1513,222104838873135),(1514,132502896590993),(1516,1035927981598785670),(1517,102266326794378),(1521,1013430876330262673),(1522,8117409665079062012051),(1529,11409866798),(1530,13825605679),(1538,56826413423925238221193362),(1541,132506721845420),(1547,12416573609),(1549,1085495068646342832),(1550,4464639043075850993704),(1553,968374537145409671),(1556,9039918025895102906524),(1557,56826413423925238221193367),(1558,1035927977571672118),(1560,102816082608283),(1561,127005338452103),(1566,127558852501670),(1567,123709286916241),(1570,132503232192687),(1571,9187577558973266985127),(1576,132503232192657),(1578,14630379595),(1579,126457662332999),(1580,132505379938449),(1584,14630527069),(1585,1121523315976298665),(1586,981896331680506002),(1587,123708951314577),(1589,9150670554526656102568),(1594,1080981022584717456),(1598,8597218685024632193230),(1600,96768768655403),(1601,123709286899914),(1602,117655865139289),(1605,132506252353583),(1607,15637799081),(1611,15033565217),(1614,65288783476248604570755208),(1615,1612351895497400358),(1616,128106460790951),(1617,130305752514731),(1618,933978),(1619,9150670554525783654568),(1620,824257699667894444),(1622,1121528813467541680),(1624,74962293209700666021634215),(1625,69521278372141447976665222),(1627,8892267487368991449233),(1629,124806852157619),(1634,132503701938349),(1636,968375087236792473),(1638,74962256293718160435437736),(1639,842273747646120104),(1647,1966189),(1655,6936818046012461760659),(1656,118209782145048),(1658,132503433502889),(1660,1040432681274720431),(1661,114363102224523),(1662,1085495068646301872),(1671,8486322025807343845510),(1678,1819518574713471015),(1679,1121498024188764299),(1680,4543799557155107736773363735101585),(1681,72543223806133317556904076),(1684,222657614946376),(1686,224306882388040),(1689,6863017558368784269427),(1692,9150666051479267565734),(1693,13651108585133172252722),(1694,940945655496914586780666634288),(1696,6125540256393235927987932551790632),(1699,1121530462734844057),(1702,1013428677307007121),(1704,123705595469969),(1705,1657386792259280913),(1708,1013428677642551441),(1711,1013430876934668495),(1712,74961702814824861019668632),(1713,1121528813467697312),(1714,66498926925102680015872140),(1715,123709823328401),(1721,1121520016233332893),(1724,3579087224650907131951),(1725,8117553800061904306330),(1726,1414163272303001647),(1729,13872496536165609562167),(1733,1121523314298642585),(1735,7261399777570449922909246547361830),(1736,103916131229862),(1737,1117025214175912143),(1744,11812519982),(1745,1441182120080048145),(1747,1711431636585504828),(1748,1121528813870096557),(1749,604180330333784201347477020825),(1753,1121528812259319953),(1754,68010194907120753219731610),(1756,1116992772810154000),(1762,136904768684089),(1765,1121528813870317752),(1766,7674768860558251925640),(1767,6493974569610130817105),(1768,436900295977967656),(1770,8892262983769364078737),(1771,66498483964537087903039633),(1772,39216688545572550453213186462837874828),(1775,65288783476248604570755222),(1777,111225640025564664534827056),(1778,7674566196924947456136),(1780,103916399558813),(1781,75263491412736369298186390),(1782,111829881506892948957519927),(1783,123705326968925),(1791,1116978477548707933),(1795,968376736571383955),(1797,7674638263315078406280),(1800,1085494518219399318),(1810,1040455771018895529),(1811,986402131471908998),(1816,53198934889711963091337350),(1818,842273747645841542),(1820,1711489362556772412),(1828,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfc003804b17b1 0x1f621e5c253075a 0x2dc15282c90f16 0x142c42e847b08fa) (w 0x20dc28487d70652 0x17c464b844b0302 0x217c1ad8973048e 0x2c14283eb07e2)) (q (w 0x2f640f3806b0cc2 0xeb43bf82530796 0x1bca142c229000e 0xf9610b83298fae) (w 0x8a41d6885f15fe 0x1e82230c25300d6 0x2294033811b133e 0x1184284844b0936))) (q (q (w 0x19e420486f70eb6 0x217c1f78007050a 0x1ac33083eb07e2 0xeb41e582530efe) (w 0x112c284411b8452 0xfac42f89bf026a 0x18643c94285875a 0x1424043850b02a2)) (q (w 0x217c225893d106e 0x70402383eb07e2 0x6b40be81bf1162 0x328460586790dee) (w 0x2f640f383ef044a 0x1984142811b000e 0xeb43bf806b0796 0x8f46dc41c184a6)))) (q (q (q (w 0x19e437b86f30672 0x1bdc04587a1062e 0x7044528c970cf2 0x6fc0be8c0b1162) (w 0x8940c181ad1942 0x2f640f382850236 0xd2400383cb0cc2 0x1dfc03583eb07de)) (q (w 0x1eaa045c253075a 0x46e40788030d1a 0x8a4097812907c9 0x36d409a41ad935a) (w 0x6b41f5885f137e 0x3ac28441bf875a 0xfac005893d0866 0x6b404580eb875a))) (q (q (w 0x8946508c0a8383 0x98c43f87fc847b 0x1dc42498807102a 0x1efa142c7f10e3e) (w 0xa1443782c90222 0x10d4055846d1172 0x16ec03688370192 0x60411e82290be2)) (q (w 0x199412983ef0692 0xfac4b986610aea 0x22c33e8acb006a 0x285c64b800710be) (w 0x1b61d681ad06b6 0x1b60368243120d 0x8160f3820500a1 0x814028898111dd))))) (q (q (q (q (w 0xa1642e8d7a847b 0xa6c0a287090651 0xa140ff86590abe 0x214041863501e2) (w 0x16ac4108257114a 0x11c10d85871a72 0x2c1148205047a 0x1994003867d07d6)) (q (w 0x19842ba82530116 0x7fe03681ad075a 0x544718852f02b5 0x34c3ba8892847b) (w 0x1fc457f80c90496 0x444040810e8193 0xb240788171018e 0x8f406487d713d6))) (q (q (w 0x217c63388a5050a 0x328433283eb0692 0x27fc0cc83ef04a6 0x22c33e800b044a) (w 0x7fc1118047000e 0x1afa023c3ad035a 0xa140a888390caa 0x26fc09a81bf0a12)) (q (w 0x89465080470382 0x6b4330806d03fe 0xfbc42f83eb0116 0x11e12983ad0016) (w 0x24cc069816909c9 0x15941f781510692 0x112c23686650fe2 0x94c2948509086a)))) (q (q (q (w 0x11c1d68a170fd2 0x2064ad87d280db 0x1b61d6806d1905 0x22e036848301d5) (w 0x5643a380670df9 0x24f433285090236 0x217c1f5843307e2 0x1dfc33086790d92)) (q (w 0x94c1d6808b0fe2 0x1fa43ff806d192e 0x18643fa408b808e 0xfc40368c970a16) (w 0x1ee2064c3ad07d6 0x10243bc82f312ea 0x5240ba81110592 0x73c1de830f0fae))) (q (q (w 0x20142c388b90b1e 0x142405584730896 0xa140d485750192 0xfac4b986650cc2) (w 0xeb40038c970116 0x1b402387e904a6 0x1f7c5de88188117 0x56c30c40ab8c7e)) (q (w 0xfc420487890156 0x20dc28589bf07d6 0xd6c1d686650a12 0x32627e80ab8116) (w 0x1264069824b02b5 0x2294239844b0fe2 0x3241f783eb0692 0x94c1d687830e3a)))))) (q (q (q (q (q (w 0x32605584350116 0x1f8c6ff80fd1671 0x15d43f48619139e 0x92c3fa84090eb6) (w 0x1fc4402849901a6 0xa14239844b0e3a 0xd241f888a50f06 0x94c1d683ef07d6)) (q (w 0x10d4023808b06b6 0x2ac06484fd0156 0x19841d6885f00da 0x1fd429187d280db) (w 0x1fb417786608117 0x11c3f482530fd6 0x11e036812f022e 0x249a036c2590165))) (q (q (w 0x2402055c86b12d6 0x2a2464f40c98346 0x3f622a856681d7 0x2e6c43e88d71191) (w 0x102437687fd0f76 0xc7c16d86828237 0x1bb45e386f31386 0x19443f841718812)) (q (w 0x6b61d18b768353 0x6fe17d803f05f9 0x1d4a0e0c8530165 0x60c3cf41ff8a9a) (w 0x94e0718b9a847b 0x1322142c8db0f79 0xe041df42ef8702 0xcf4533828d05f7)))) (q (q (q (w 0xbf6376872d0676 0xca64948b0d1491 0xd562d183551815 0xd6e4948b0d1b95) (w 0xa761ad829d0651 0xbf21adc5e10dcd 0x7ee2f685eb03f6 0x325a17ec30f10cd)) (q (w 0x9c2af42418482 0x223c24f43a381c2 0x154c3fa43ad979a 0xefe131894e877b) (w 0xb21e5c1830565 0xd1a016c4d901c2 0x34a40bc436386c6 0x23c1e6808687cb))) (q (q (w 0x6041b289588867 0xd96030805f068e 0x5445178569192d 0x15ac0148bcc88ab) (w 0x54422a88250c2a 0x5760a8815c8053 0x15ac5e681410059 0x4340628364805b)) (q (w 0x325c01383a30226 0xa40ae80e1005a 0x15a40ad402982a2 0x3732014c1510052) (w 0x21e40ad8c97004e 0x2304014815109aa 0x13545e685648053 0x54430a8c9702ae))))) (q (q (q (q (w 0x1c22016c029071e 0x9c0a0c82501ea 0x7243fc402d805a 0x89c0e281fc82bb) (w 0xe5409d41c9844a 0x4d42b2852d179a 0x4340148009018a 0x54445d84d501c2)) (q (w 0x33c2b2413b805a 0x13542af810d0276 0x240a888bb01c2 0x198c0f640cf805a) (w 0x1c59b850508c6 0x80c1e68a1f0012 0xe8c08981c50302 0x31436a83470866))) (q (q (w 0x209401680e1021a 0x54464b802902b6 0x287c1a3849d019e 0x31445280090daa) (w 0xb40a880e1021a 0x33c64b815b104a 0x6f43f4410d8052 0x42c0618181048a)) (q (w 0x325c0ad882502a2 0xa640e281808217 0xdb421982030216 0x38401683f102a2) (w 0x133c62c887909b6 0x33c64b8825021a 0x2b3c412410b8052 0xcd44fe413b819e)))) (q (q (q (w 0xfc40dec59110d6 0x1fe426d87fd095a 0x209408684cf18b2 0x89e01480cf192e) (w 0x51c061831b0865 0x56c0168151026e 0x21740038c97079a 0x43443c80090052)) (q (w 0x1ea209bc0cf104a 0x4dc33086210db2 0x4ec21a82270fee 0x316426d87fd0216) (w 0x325c412810d099e 0x92085c0cf0052 0x6f43fb836d033e 0x1ff4256802d07e2))) (q (q (w 0x325c62c87f909b6 0x384014810d099e 0xc8c1928181104a 0x96067815b0216) (w 0xe7c3c187271655 0x1fdc1b684ab086a 0xfc433287f3037a 0x136c3fe84ad01c2)) (q (w 0x22943f78c590ff2 0x5440128c97099e 0x56c0148879079a 0xb60678825021a) (w 0x10d43f583bf1555 0xdb42c5813b034e 0x6f432387f70b1e 0x10243bc876d0c42))))))) (q (q (q (q (q (q (w 0x9401681ed0cc2 0x1ff462c83cd0ff2 0x217426d84cf10f2 0x56c64b810d095a) (w 0xa41f880cf104a 0x1bfa012c151000e 0x154094814b061e 0xa664b815b02a2)) (q (w 0xb622b81250a11 0x163c0828dcf0f39 0x1ff426d8849121e 0x82c3b287f90052) (w 0x30c456831b064e 0x4a4125852f0296 0x1984016800d00aa 0x56c412802502a2))) (q (q (w 0x2ae4028402d992e 0x98c64b815b00aa 0x146012800d0fda 0x1fac07188cd0111) (w 0xc402a815100a2 0x224464b882515fe 0x34094802d008e 0x2aea028c15b004a)) (q (w 0x37405c8aff10f2 0x2094016853100a2 0xc6a016cc9702b6 0x154125814b0186) (w 0x33e40f87f880a3 0x21c1f88c590452 0x14bc1a380310112 0x20940a880550756)))) (q (q (q (w 0x2dca070cc9702b6 0x4162988aff0062 0x4140a482930265 0x3405c8457171e) (w 0x2094012815101c2 0xb44788c9702b6 0x1602016c02502b6 0x22a4016852d02a2)) (q (w 0xb601687a3005a 0xda070c4ad0bd1 0x416044808d038e 0x26cc23b83ad0ac9) (w 0x43618b878a8217 0x1fa209bc1510ad1 0x2abc433413b97aa 0x6f607a87cc833f))) (q (q (w 0x71e433833113a9 0x4f41ba89410ff9 0x1594218850b00a6 0xb40a887ed13b2) (w 0x55c26f87f909aa 0x1d1209ec1bd0c2a 0x1fbc01687f307e2 0x27c42b041bd8692)) (q (w 0xc5c3fc84350fe6 0x133c64b8c590956 0x8a4521420b904a 0x114169830f0602) (w 0x38c06e80f90fd6 0xb40a8820b0202 0x6f43f787ed02b6 0xf3442e84db0ffa))))) (q (q (q (q (w 0x3e609e882510f2 0x71a105c44d0945 0x128c068846f1116 0x31410581510952) (w 0x2b243f58c59038f 0x325c0ad8055104a 0x1bac1148220844f 0x51c187804b0602)) (q (w 0xa4e20486ed008a 0x6d4189818912c1 0xc4fe83370fd2 0x3dc04380390452) (w 0x5443fc82930186 0x56c02a87ed104a 0x1ddc20486ed192e 0x1ff416982b10306))) (q (q (w 0x19e436e87eb01a2 0x347c64e429387e2 0x2a72193c0030106 0x21c07b8147022e) (w 0x1fbc4128151064e 0x21e64b815b00aa 0xef42e9846905dd 0x28c429d823113fa)) (q (w 0x1fa43fa87f913e2 0xa4c31e8317010e 0x1e0c396875b0e4e 0x1fcc1f884830812) (w 0x209456480f30fde 0x1fb4012800d044e 0x128c1ca84350952 0xb40de813d01f2)))) (q (q (q (w 0x940068055038e 0x1fac3f68c9702b6 0x20940de80f91592 0x3742544087827a) (w 0x20940de80f9010e 0x13044a04087827a 0x2d1c2c8887d0a9a 0x1fdc3fc87fd0802)) (q (w 0x14ec30f89c881f3 0x17a43f980f9062e 0x4f631783d081f3 0x105c43c80f90fe9) (w 0x325c3f68411083a 0x3e6043802d104a 0x106c30a816902ad 0xe5a043c08701f2))) (q (q (w 0x325a07cc99b06ba 0x6f60a886150e1a 0x2f5209bc087026d 0x25ba0e3c9b11946) (w 0x1fe44938183010e 0xfac1f68349038e 0x21c0de87430e82 0x274a0e3c7f70ffa)) (q (w 0x116425340a98152 0xb240c58953044f 0x2e4054810f0fd6 0x1fa4012815101ba) (w 0xa4e05187f48153 0x23411489d10fd6 0x1fa4054800d00aa 0x19e436486dd038e)))))) (q (q (q (q (q (w 0x21c0de802502a2 0x1fdc3fe87ed02b6 0x2dcc00640a9826e 0x71e1a080311bca) (w 0x54409b815b0152 0x2a604381bd004a 0x13543fe80250525 0x2a3c4e842ef8152)) (q (w 0x19e436482ef0fd6 0x1fdc3f681510fd2 0x1364267834700c2 0x13540ad8087037a) (w 0x18ec13b42ef8152 0x9040f681810542 0x15cc1cc802f0492 0x21b4044808d070a))) (q (q (w 0x54402c800d05de 0x1fdc256802d004a 0x133c1a380610ffa 0x56c04381bd09b2) (w 0x6f40a080a909aa 0x18408240a9810e 0x1c32082c4d11366 0x506460808702a2)) (q (w 0x21c0128151038d 0x1faa0decc9702b6 0x28a4564843512da 0x230401281bd06e2) (w 0x1ff4054878112d2 0x1fe20a0c1410fda 0x12b426c87b11362 0x188451585cb0282)))) (q (q (q (w 0x1ff43f688c1010e 0x5063fb84090f12 0xc020dec0dd06a5 0x28c4a68b470452) (w 0x13e43fa830f022e 0x54443c839f1656 0x1ff43c18727004a 0xdc20e3cc9700aa)) (q (w 0x10d40e384a90712 0x14c04381510dae 0x1543f7802d0fe6 0x2a446081bd001a) (w 0x325c0a087cd004a 0x1fcc21a8a9c838f 0x28a20f6c7830e4e 0x22401881ed0202))) (q (q (w 0x71c2328147022e 0x325c3f7800d00aa 0x1f34043802502a2 0x5040de802d00a6) (w 0x15aa080c0a91182 0x504029810109aa 0xb40a880a91182 0x24fc3fc40a9810e)) (q (w 0xc40c08dd51392 0x20940a88de5005e 0x4062858c9702b6 0x40400680dd044d) (w 0x136c01280530bfe 0x5060a8840b104a 0x24c4087876f0c65 0x6f626d80dd0172))))) (q (q (q (q (w 0x1645b186351721 0x36cc0de800d0202 0x56c012889d05aa 0x102c41284db192e) (w 0x1faa080c14102a2 0x34407182c913aa 0x2dcc3c289170cba 0x1cac1a080311096)) (q (w 0x940a081010ec6 0x209426d8c9702b6 0x236a080c1510816 0x2754164858d18fa) (w 0x245c06880e30fd6 0x24720a0c4db004a 0x2e449886d71576 0x56c012814101ba))) (q (q (w 0x50641284db192e 0x129c1a380af1bad 0x6f606e80b91262 0x12a44d083491729) (w 0xa8418d41c7894e 0x3fc07b890f008a 0x15bc3a18741038e 0x3402a8de5011a)) (q (w 0x940a0889d037a 0x136c3fb8c9702b6 0x102c3f68101104a 0xb404380a902a2) (w 0x31403e834681ff 0x6040a78c65040e 0xbc018831b00a2 0x3402a8de5011a)))) (q (q (q (w 0x325c0ad882502a2 0x37441181bc80fb 0x71e18d808c8283 0x1f20f6c055008a) (w 0x40407f85ff0282 0x325c0ad802d004a 0x102c41284db0fda 0x1f60548151010e)) (q (w 0x2bc0a28299038d 0x21c0a884a7021e 0x1ff2054c0b901ba 0x14c05484db021a) (w 0x1fb403083c30e6e 0x1f4498802d068e 0x136455d40a98a16 0x170c233844681ff))) (q (q (w 0x1c9c3a884f709f2 0xf542e587830f02 0x2c2bb83b3073e 0x1fbc3f981170126) (w 0x1c9c1f087f48203 0xf541cc87830e1e 0x1fbc1a48101145a 0x1fb43f987fd0956)) (q (w 0x136c08b80af1706 0x1840de814709aa 0x120c07f83470152 0x374043802d02a2) (w 0x2a605c807d1262 0x72c5da8b010dbd 0x5440548c9709aa 0x3740f080dd004a)))))))) (q (q (q (q (q (q (q (w 0xc5c2858a248153 0x1e2c3fe848b0ff2 0x21dc28587ed062e 0x1f401685e900a6) (w 0x379407b84a681ff 0x7b207bc0c508c6 0x31408780450532 0x54407184a708c6)) (q (w 0x325c0ad8087005a 0x940548137001a 0x45c17e410181fe 0x54407b8147008a) (w 0x1543f68087005a 0x56c01280a9001a 0x1fac07f8137192e 0x120410540f78202))) (q (q (w 0x50612487e88203 0x172c2ec81bd9306 0x43c080834707aa 0x6041cf82a10532) (w 0x23401780310406 0x11408b830f0112 0x21c0a8814703f2 0x1fbc01687f30fda)) (q (w 0x3402a807d0bd2 0x325c0ad80250152 0x11607b80ff026e 0xbc04881c50225) (w 0x21c0a881c68123 0x94054800d00aa 0x56c02280c3192e 0x81c6ec40f7826e)))) (q (q (q (w 0xbc0188181068e 0x31407b8089011a 0x15407f80450186 0x4dc0ad8c97001a) (w 0x21c016802502a2 0x5444a240318152 0x432022cc9702b6 0x14c26d87fd0a16)) (q (w 0x21c0228b570e6e 0xb43f684d900fa 0x94054800d00aa 0xc426a8c9702b6) (w 0x38e4028894c808b 0x56c0a88781121a 0x6f42ed4051992e 0x45c1ea839f0b96))) (q (q (w 0x1fcc029824b03f2 0x1fbc64b815b00aa 0x1540fc83d481ef 0x14207fcc9702b6) (w 0x3dc51680ff027e 0x22404681070406 0x154022830f0842 0x1fb400683470ffa)) (q (w 0x136426d815b192e 0x2a401884d5099e 0x21c016802502a2 0x41409b402d80fa) (w 0xb441287090c2a 0xb60128151010e 0xc8c0a240318cc6 0x17429b40458186))))) (q (q (q (q (w 0x52c0a280c50cca 0x18a4006812703d2 0x940a8805f064a 0x325c0ad8825005a) (w 0x2cbc385892480a3 0x1140a58c0501c6 0x1760178151005a 0x1fe203ec24d147d)) (q (w 0x21e43fe807d0dfe 0xbc018815109b6 0x325c41280510302 0x1ff2043c15b061e) (w 0x1fe401886ff13be 0x604412802f00fa 0x5440ad8c9700a2 0x2a60718b2e80fb))) (q (q (w 0xc41a2863900f9 0x18e40628a4080fb 0x3de0ad8825115e 0x54408a81c51485) (w 0x3fe64b8825005e 0xd1c1c184650121 0x21c03e80ff018a 0x1440c0805d061e)) (q (w 0x49c0228c970016 0x544016882502b6 0x21dc28888628123 0x1884014878b0fe6) (w 0xa63fc80310c7a 0xa43fe82ed0cbd 0x24401984090ef2 0x3fc0628143068e)))) (q (q (q (w 0x21c054807d01ee 0xc464b805d061e 0x49c02281810016 0x544016882502b6) (w 0xfc4067402980a2 0x25240448229049a 0x1140c0802f0052 0x20940168151024e)) (q (w 0xa60288c9702b6 0xbc36181c51255 0x2e402281470302 0xa4006812301ba) (w 0x2094016802502a2 0xa60288c9702b6 0xd1c0c0827311fd 0x37405c8abb005e))) (q (q (w 0x3443c8b730246 0x144014805500c2 0x544412815b192e 0x1922012c02d004a) (w 0x35340ab402986d2 0x544460816909aa 0x1b4c271402f804a 0x15a42b2874b02ae)) (q (w 0x940a888c109aa 0x1994085402f805e 0x13542b489d9005e 0x9401681511182) (w 0x125c1bb8558804b 0xb628f8d2d1542 0x4e00980150f3d 0xbe01f80410b91)))))) (q (q (q (q (q (w 0xc63ee879b1079 0x1fa2019c2430fd1 0x7343f4404183ca 0x17618b8b3280a3) (w 0x27aa03ec3130431 0xb74222877b0cda 0x64359850c810f 0x1e5c38e80ef06ee)) (q (w 0x1fca00cc783088a 0x1fc43fb87ef15da 0xfc411489f68113 0xfdc38984488123) (w 0x1c6c47487910a36 0x1d0c3c784450f2e 0x215423a8d648153 0x31602f876f1b52))) (q (q (w 0x1fa2067c8d50fd1 0xd6c0e440dd9606 0x377a07bc1a30dce 0x75466640ff85d6) (w 0x4162d187728203 0x1ff45a385e50ff1 0x42e4f8821e820f 0x19a2086cbcb02e1)) (q (w 0x1fc42b787f3087a 0x44e18b84c4821f 0x4de4f883171449 0x203a09fc4cb0fd9) (w 0xdfa0a1c8030226 0x494571414b887e 0x5c622d827d01b6 0x6da0dec6b7055d)))) (q (q (q (w 0x77433c81b78456 0x21920e2c3170912 0x16b45e641cb8452 0x55616e8154839b) (w 0x1c120eac2c906c1 0x3d43f841e1897a 0x7a61648b1e83cb 0x2482070c0e10fe1)) (q (w 0x12220f6c3670bc6 0x16820dbc679036e 0x7e620e8249196e 0x12b425a85e90fe1) (w 0x17ea103c5e50407 0x1fa2105c6790dee 0x3644250421981ee 0xc02580551206))) (q (q (w 0x8945ed892101ee 0x147c2ab404b8346 0x12fc2aa40f787e6 0x89607b82d70d0e) (w 0x1ba2080c1010fd1 0x1fa2113c50b062e 0x13c5ed424392be 0x12f42aa424b9242)) (q (w 0x93607b853f0e0a 0xd1c3ed845100d9 0x51c1af830f00c2 0x1e2411383ed0292) (w 0x12c06d87e90812 0x2e43f6802502a2 0x2df40068125104a 0x56c0238c97083a))))) (q (q (q (q (w 0x49625287e880db 0x1ff20a3c1710019 0x2f8c30a417185a6 0x20a2113c15102d2) (w 0x273c3f8427793d2 0xa8664087e88533 0x28a157c4ad13f1 0xb2405542d5890a)) (q (w 0x245c4888a3d0306 0x612055c0e70dae 0x10b43f440e784ce 0xaae1558356830b) (w 0xb5e3f482490c59 0x7660ec85d10b89 0xde2176c9c70fd1 0x84c27842ef8ade))) (q (q (w 0x28642c785cb01d6 0x88a17ec22919fa 0x23740514223803a 0xaf615e87e88637) (w 0xc6e18d84ad1425 0x179a193c2491431 0x12e41fc43378776 0xa21a0c0250fe2)) (q (w 0x54a014c2d90c56 0xbac32b4153881a 0x8ec19e43538c62 0xd6e545881686af) (w 0x9ba1abc2cf06ad 0x1dbc0c0426f85c6 0x17e21afcb0306bb 0x24bc2534361803a)))) (q (q (q (w 0xca64948329161a 0x2c7c11482c906a9 0xd9620486ed1642 0xda622584cd1451) (w 0x23f21b6c4d70f49 0x31f432a437585ce 0xe0e2ba818c86ef 0x10243ad81fb0de5)) (q (w 0x1ab425f82de83f7 0x272421a88ec85bf 0x92413d43859452 0x12a422583628493) (w 0xf1c0a64363894e 0xe3e3178a568713 0x1f6a1cac41d0a81 0x1a5212fc25f0632))) (q (q (w 0x4600880750cfe 0x38203ac03b012a 0x1e0c399844515a2 0x38629c8a3a812b) (w 0x2d2054ca130151 0x1fb43fb856f12ce 0x46608c8ca4816b 0x358c23c89db0a85)) (q (w 0x6543f443198826 0x6860d087e8832b 0x1fa20d2c1a50fd1 0x7ac3f44247848e) (w 0x68e0d187e883d7 0x1fa20ccc1990fd1 0x86c3f44245848a 0x79e0f387e88437))))))) (q (q (q (q (q (q (w 0x6aa1cbc92d0fd1 0x1c043f441ab8422 0xe8e4bf87e8873f 0x1fa21d5c9810fd1) (w 0x30c43f443ad97b2 0xef662287e88767 0x1fa21dfcc170fd1 0x32c43f443cd9846)) (q (w 0xf561088b4887a3 0x1fa21f0c9210fd1 0x10543f443f9991e 0x103646c87e88803) (w 0x1fa2208c2111a45 0x25743f4441592e2 0x108666687e8882f 0x1fa2216c2111625))) (q (q (w 0x33d43f4421d843a 0xede1db87e88863 0x1fa212ac21104a9 0x1c443f4443398c6) (w 0x111e2d287e8887f 0x265a1eec3dd0fd1 0x343c3f444498422 0x113648487e88897)) (q (w 0x1fa2228cacb0fd1 0x2c43f444559866 0x116665487e88163 0x1fa2230ccf90fd1) (w 0xc3f440cd819a 0x82610487e88007 0x66a1b5c36b0fd1 0x1ac3f4419b8422)))) (q (q (q (w 0x84632287e880d7 0x1fa2231c7d10fd1 0x1ca43f444658c46 0x11a643d87e888cf) (w 0x1fa2236ca470fd1 0x241c3f4446f998a 0x11d651b87e888e7 0x1fa2107c20f0fd1)) (q (w 0x16bc3f444798a26 0x12063ae87e888fb 0x1fa2249c52b0fd1 0x8143f440c98192) (w 0x41608287e8840b 0x1fa20e4c1c90fd1 0x88c3f442418482 0xe561ca87e88447))) (q (q (w 0x1fa21afc35f0fd1 0x2ac3f4437586ea 0x92e12587e88157 0x1fa2124c2490fd1) (w 0x7e43f441ed83da 0xc9e19387e883f3 0x1fc2025c04b0fd1 0x12d43b64499804a)) (q (w 0x12761148da08937 0x4fa22dc45b15c5 0xcdc3db413f854e 0x25045aa8029175a) (w 0x243437687790476 0xc0425884b91272 0x21ac3c787810812 0xcde18b87f70b22))))) (q (q (q (q (w 0x1f3421584df0c29 0x5441808229126e 0x106c07e4301862e 0x127e0c18da08837) (w 0x2a4a250c68f0ff1 0x3843fa416b82d6 0x14443658a128947 0x129620487890dda)) (q (w 0x2c5c1c78b0b0cb9 0xe560a083948953 0x5be0b781cd0985 0x2c343d28369068d) (w 0xda625287f2839b 0x35c09080050d3d 0x1ddc3e181bf01aa 0x1ef2255c6790d22))) (q (q (w 0x12d408344b789be 0x62083c7fd0fea 0x6c40de4019896a 0x270c4a983130622) (w 0x98c33c86dd13d6 0x1ab418981be8363 0x1cbc0c886b90cfe 0x35c06a859b0c4a)) (q (w 0x21f43bd86e30dba 0x98c3c086790eee 0x25a4243887e81ab 0x12643c0877701aa) (w 0x1fb413182a71646 0x10ac2238d6081ab 0x64601281510c2a 0x1b74348850f1191)))) (q (q (q (w 0x6f633c83170dee 0x1f1c0c08b17176d 0x12b423489f6837f 0x205c1ad8a1307e2) (w 0x111e288879486b7 0x2c5c6e58b890c65 0xe461c88216890f 0x189c0ec8a0707c9)) (q (w 0x15bc4ca8cdf043e 0x1bb41ab87f70fea 0x1e043a884090eb6 0xf963f687f904c6) (w 0x12aa25fca4b0e45 0x1fe418b837f066a 0x181c6f686210c4e 0x98c3a1876b0ade))) (q (q (w 0x1fb40ad81390932 0xbea1f2c3e50fee 0xc740fa42fb846e 0xb2c11b86bc83eb) (w 0x10c0fa89eb0de6 0x20741ab89c10e46 0x1024376881b134a 0x213a021c7810ea2)) (q (w 0x1743de41f58ade 0x13162b787f686af 0x1fec263c317098d 0xf9420486ed06ae) (w 0x227451943578086 0x181c69d861f0fe2 0x15bc30389670fe6 0x98c3a1876b0fee)))))) (q (q (q (q (q (w 0x132e02183e506ae 0x1fc21bbc4d306ed 0x1d0c3b582630b6e 0x187c1bb8966899b) (w 0x13343058607086a 0xf943a1876b098a 0x10c1ab84cb04c6 0xd5e1c880b48087)) (q (w 0xdde3a1876b0169 0xe740c785931225 0x1e7c2bc88671322 0x315c0d683170e46) (w 0x1e242b7860b0fde 0x1e043a887410812 0x1d0c3b582630932 0xf941ab87f70ff2))) (q (q (w 0x10c3f687430ed6 0xfc41f388128087 0x2b9c1a4839907be 0x269440e89770e46) (w 0x1d04204875b1036 0x10c3c087510e86 0x98c0ee8798831f 0x10e021818f06af)) (q (w 0x63e2bb81710361 0x3563fc80d50ff9 0x122438a82fb14cd 0x15dc3fa87f90fde) (w 0x10243ad872d0086 0x295a17dc2cb05a6 0x318433983a70c3e 0x1fe418b85cd043e)))) (q (q (q (w 0xbec26387f50f7a 0xb2420487890dda 0x63c2bb81b105a2 0x67a0c7c0430fda) (w 0x1ef418b8d510ff6 0x6c4168818f098e 0x1bb402185770fda 0x8a44c9418f8812)) (q (w 0x1ff20cfc4890f32 0x1fb418b87f90dfe 0x12ac27781368363 0x2984313837f066a) (w 0xc5c0ad81390932 0x6c431e87f904c6 0x3520d8c18f0fda 0x10e0c780430aee))) (q (q (w 0x139c26e8c3f0c29 0x264428585650ace 0x6c402187f9062e 0x1e240c781510fda) (w 0x12843f640438812 0x8020c7c04301ab 0x1fb20d8c5cd063e 0x1fb43a680430552)) (q (w 0x19e436e8691031e 0x1d6c10040438086 0x218420482cb063e 0x63e42d8231142a) (w 0x10243768171163d 0x1fb4330813682e3 0x1fe210fc7f90086 0x18f408942fb8226))))) (q (q (q (q (w 0x62415841138ff2 0x1fb4089813e8313 0x1c0c5cf41138086 0x5e42358c1d0772) (w 0x15dc11b8a611696 0x2ba418b80291322 0x1ff43fc83371066 0x1d443f682a7168e)) (q (w 0x1de43768781121a 0xa608984990812 0x96c2b282f10eed 0x29840a5850b051e) (w 0x1fe418b85cd0cee 0x1e0448680290c7a 0x87c3f68043054e 0xa6089802502a2))) (q (q (w 0x22aa021c0d70311 0x270a089c1d70456 0x17e2048c7970122 0x13c42e5866f05fe) (w 0x270c114886503a6 0x102439686ed0672 0x1fb4131819e8297 0x270c18e873882f3)) (q (w 0x1d0420486ed0672 0xb3c6c741898e86 0x44c0c482cb033f 0x177c4d2881b0316) (w 0x1d0433c86c90052 0x18f40bc83570e86 0x1a84090421f86ee 0x12ac3cf88671a3a)))) (q (q (q (w 0x11040d6834f062e 0x764303860b0fde 0x15bc69d813903f2 0xa9c3fb815b192e) (w 0x87c24c81510052 0x1e043a887430ed6 0x1fb41ab87ed04c6 0xa418c80b4843f)) (q (w 0x5443a1876b043e 0xd5c3f640b582f2 0xcc39040b5816a 0x87e1b0886482f3) (w 0x1fd411bc4a51949 0x96e3f680b502e2 0x12a41c7852115f5 0x1ef411482c909ce))) (q (q (w 0x5c402e8489163e 0x102437680b504b6 0x177202ec0290fda 0x17e4106808d00c2) (w 0x19843f9870707e2 0x1fdc0fc81410fde 0x12640a887cd192e 0x17405a8029054e)) (q (w 0xac433d8010811b 0xcd41308bcb0076 0x1e6456b818b0c36 0x1fdc03b83170552) (w 0x19e434886dd192e 0x1743f6808d03ba 0xa9c5a383008023 0x4402e87ed0052))))))))) (q (q (q (q (q (q (q (q (w 0x1740a887cd0826 0x24da008c0290022 0x302a01dc42b0282 0x192c315823f03e6) (w 0x360c25a858f0372 0x10243bc85df02c6 0x55a02ec2290932 0xec0c8807789be)) (q (w 0x1ff4419805d0fea 0x1bb400882a7168e 0x4fc0a880290812 0x236539859c80bb) (w 0x15c401780430ef9 0x8b430d86870e76 0xaa418b8ad70456 0xb4c3f681dd037a))) (q (q (w 0x1a4436e80110aee 0x4fc02e84990cf2 0x92464b402f8ffa 0x14241f18a028087) (w 0x23dc4fb892906c6 0x8a406888b910e6 0x270c15884ad0fae 0x168c2c2809113d6)) (q (w 0x2a1c0c186790dba 0xbc00880290aea 0x101c6e8405d89de 0x1e5c22286f30f5a) (w 0xd5425682290282 0x17416482cf1b96 0x2a1c0d2881906b6 0x4401780290aea)))) (q (q (q (w 0xbc008802906ca 0x6340828c9680bb 0x442ba805d004a 0x374202ec029005e) (w 0x172c33884b31b46 0x17d430f87f10f5a 0x8a452483c104f6 0x2444f589c3095a)) (q (w 0xbc0088029054e 0x24620487890dda 0x18c446d83bd09d5 0x167c3e08b3b0c5e) (w 0x24416482d11b96 0x4401785a31032 0xf4c05ac05d0052 0xd1c1ff8928820b))) (q (q (w 0x372c2cf8b3b0c5e 0x2d4082813f8592 0x1740088029005e 0x44153805d0086) (w 0x167a021c02f0052 0x206404882c90c1a 0xa402182550aea 0x17601782a70022)) (q (w 0x15d402e813f07a5 0x44014804304aa 0x9ea02ec02f054e 0x58c1a987ad18a2) (w 0x15d42d1881902c2 0x44014804304aa 0x17602e802f054e 0x172c2fa82290551))))) (q (q (q (q (w 0x1e043a8805d0da2 0xa9c02182550ada 0x10e01780110052 0xa7413f80fb0651) (w 0x190c1aa8c1b09a6 0x12243e0405d8b46 0x2464e184e705a2 0x358c02e822908d2)) (q (w 0xa9c2ba848b04aa 0x440218289005e 0x2440a940b58052 0x21a460589d70452) (w 0xbc2d180b5056e 0x24602180290022 0x358c548848b1351 0x10c144809102a2))) (q (q (w 0x460148011005e 0x358c269846900b9 0xa242ba848b031a 0x1fb408587f48053) (w 0xbb43fa402f8ff2 0x10e00887eb0ffa 0x442ba81010fd5 0x11c247405d8086)) (q (w 0x24600887eb0346 0x81c44482c908c5 0x2440f687f1139e 0x1fac3fc87fd0fea) (w 0x176008804300ba 0x2622048c0110fd5 0x1dac3c1872705f2 0x10f43c087510e86)))) (q (q (q (w 0xfac11489a6816b 0x1c8c0e9839910ca 0x206c4d285cd1382 0x1d44204875b103a) (w 0x5fc47040fb8f02 0x8a4164886503e2 0x10243768489163e 0x24407d8667008e)) (q (w 0x18f40a140fb80ba 0x41623984588203 0xbe07d8661005d 0x20c04284e10229) (w 0x124c45282e9018e 0x79c67d890303fa 0x8641f0848f1b42 0x68c2ba889906ea))) (q (q (w 0x20e02e802f0122 0x216008805d0202 0x9c40c086170865 0x79c48182e908c2) (w 0x7b410c83e1091e 0xbc04281a30cc2 0x1faa017c05d0106 0x60202ec01110ae)) (q (w 0x389c43289e30482 0x2d441387f303a6 0x1fdc2b7867d0732 0x12640158025104a) (w 0x21942f986b48107 0xc240c0824108e6 0x325c20a80830cc2 0x1fb4012805d0ae6)))))) (q (q (q (q (q (w 0x4401787eb0056 0x325c025815a810b 0x443f5802502a2 0xbe0178085016b) (w 0x8a42008dc51385 0x234c0334085936e 0x612063c4d3113a 0x60c1a4848f008e)) (q (w 0x15bc3a08c9f0af2 0x1fdc3fc87430b22 0x115c1d040fb8ffa 0xae4059410181ca) (w 0x27243ab847f056a 0x158c6af838b0b72 0x1a5c28385030a02 0x34080867d177e))) (q (q (w 0xaf43338047091e 0x24407d802f06ea 0x2e6c6f7842881f7 0x1fe41e98317144a) (w 0xa7a080c02f0fda 0x357c09a834719f6 0xf143a780f9001a 0x24407d82bd09a6)) (q (w 0x1ad207cc02f0202 0xea4042410b9966 0x19f40858105009e 0x198418482bd01f2) (w 0x3ec0808573005e 0x2dc4577404f8122 0x106c042c7f90b22 0x1ff43fb84090eb6)))) (q (q (q (w 0xbc02781510722 0xefc30b8460809f 0x319c24982571c4a 0x123c6d0824b03ce) (w 0xbc04881a317e6 0x2d141a3402f809e 0xd1a027c36d161a 0x3e61b68b0d11a6)) (q (w 0x18e40e780bd0221 0x288c4f180db1296 0x196a05ec2e9162e 0xfb41cc85c30b96) (w 0x1d4407dc419142e 0x10c3fb856f0f02 0x3040454101805e 0xfc420e80bd02ea))) (q (q (w 0xdcc280850707da 0x2dac5b180f90cfa 0x4043338047001a 0x202c04882bd005e) (w 0x199c163802f0cce 0x10a045c02f0202 0x412021c02f1b26 0xbc21881810066)) (q (w 0x42c1e2800c8067 0x306229813c817b 0x25cc0bc80dd0301 0x19840f7827d0182) (w 0x7bc01980bc8183 0x22c021801b0cc2 0xe7a045c091005e 0x2b642478da10be2))))) (q (q (q (q (w 0x15d42068899017b 0x24404581a3005e 0x4162ba8a868203 0x125c3fa83491439) (w 0x34434087bb11ca 0x1fcc006827d089a 0x86417089028223 0x1c5c39981110066)) (q (w 0x1fb458f86ed0dea 0x1fc415e82110592 0xbc080866103da 0x722088c08b0122) (w 0x40410881110192 0xbc048808b0346 0x32601582928117 0x1032080c17b0acd))) (q (q (w 0x10c0d18575017a 0x22c3f58025005e 0xe4404140bd8022 0x1fac05e83750fda) (w 0x412041c0110116 0xbc05e80830346 0x402041c0110fd6 0x2d405ec4190512)) (q (w 0xbc045804302a2 0x2d4060800c8087 0x19840f780330722 0x1fac04180430036) (w 0xbe008802f0116 0x1fdc118859115dd 0x10243ad87f90ffa 0x7943d34033805e)))) (q (q (q (w 0x2e6c3de82f30b82 0x10e20487fd09be 0x1ef41178ab50f4d 0x1f4c18a81550676) (w 0x1ff401784190086 0x10e20486ed0fda 0xfac1cc864f0b8d 0x261c3f889cf07e2)) (q (w 0x28c3c0875105aa 0x1ff401980430fea 0xbc0ee80110fd6 0x278406440838fda) (w 0x1fac0a880330ffa 0x1f2019c0110106 0x218450a86c90622 0x15dc3fc82310cf2))) (q (q (w 0x4090407d83ba 0x1a1c34d86a1005a 0x8ac1168bd30136 0x23944408bc70c36) (w 0xc5c24480870f32 0x1bb41f8891b0fe2 0x2543cb871d0e66 0x1fb40ee87830812)) (q (w 0xcc1018011005e 0x10c3fa40018ffa 0xcc017807d0002 0x1fca000c7ed0022) (w 0x1904530402d916a 0x8c45778833062e 0x1bb43f687fd0ff2 0x10e01784090eb6))))))) (q (q (q (q (q (q (w 0x1c7424c806d0059 0x107400887eb0f06 0x80c0218001192e 0xb63fe80330fea) (w 0x11c006868108b5 0xb6c116883280db 0x2a9414585d11186 0x1b43f98c610a76)) (q (w 0x96408b809b005a 0x1fd418b87990c36 0x1ff4412815b0056 0x102437687ed03ba) (w 0x443f58001005e 0x40a88043017a 0xa340d840018066 0x1fb4250802e8057))) (q (q (w 0x7744e087f8805b 0x51a019c02f0fda 0x1fda021c825008e 0x163c57740338066) (w 0x1d6c0c180330b0e 0x8c42ba84091086 0x1fb401781dd0ff2 0x10c09b87f88067)) (q (w 0x244019801b02b6 0xe443f6802d0002 0x19f2016c001005a 0xce00d840f01f2) (w 0xe64413897d0f69 0x6c20e800d0066 0x103c3c3403383ba 0x11c019842e80db)))) (q (q (q (w 0x172c1b484090dda 0x4016809109e2 0xbc0ee87f70fea 0x1fb400082370fda) (w 0x111c3f940338fea 0xcc1b280478cc2 0xb400087ed0fea 0x225c3d285328067)) (q (w 0x1d9c51a407d8832 0x1f4c6568aea8107 0x1c9430182290f4e 0x1e043488b2112fa) (w 0x19e43f986ed0f12 0x6da043c07d0812 0x21c0e2408b862e 0xb43f6802f0022))) (q (q (w 0x209a019c0010066 0x7bc1ae4087940a 0x7740438043071e 0xba40ad801b0fee) (w 0x325c6d9841d104a 0x18452c814e8087 0x2e5c24381810546 0x24546c58dcb0b3e)) (q (w 0x10746d980430b46 0x56c64b87ed05d2 0xb40178091104a 0xe4401981510002) (w 0xeba000c0010066 0x8ec1fd88850bee 0xc5c4aa8a690ff2 0x1fbc1fd87ed19be))))) (q (q (q (q (w 0xb600087f90fea 0x2282017c2e30391 0x3ac3f881830db6 0x1ff42c887ef0ab6) (w 0x1e3c44687f90fee 0x2ca2019c0010122 0x5c1a7807b04ce 0x6a43f88b270112)) (q (w 0x1c9401987f30156 0x2234474878112d2 0x2443c1871d0f1e 0x1fb43fb87ef0ffa) (w 0x57200bc7f90002 0x156c3f88cf105ba 0x1de43fc87ef0ffa 0x1e3c44687f70812))) (q (q (w 0x5e00b80010122 0x20a019c0010fdd 0x134c2b78385084e 0x10243c486790dee) (w 0x1fb426387430ed6 0xb400086790dee 0xb12021c7f7002e 0x7a432e406183aa)) (q (w 0x1840688aa3095a 0x1e7c2bc81830b1e 0x5ac2b78033069e 0x19e437b878f111a) (w 0x1bdc26340338122 0x1fc43f680330cf2 0x1fdc01680170086 0x1ef2019c661002f)))) (q (q (q (w 0x3d46b387d302aa 0x1bdc3f6800100a6 0x1eec43540438cf2 0x1eba029c7fd1736) (w 0x14e02980618da6 0x354c3d380430fe2 0x1fe43c785911272 0x401687fd0fde)) (q (w 0x1fb2016c033002e 0x5c016863d05f6 0x5ac5fa40178fee 0x2e6c03087a6805b) (w 0x5a019ca1500de 0x45fa401781aa 0x1fe410587ec8087 0x5e00b80110fd6))) (q (q (w 0x5c3fb80530931 0x1d6c482405380ba 0x43f7840900a6 0x14e3fe87f70b22) (w 0x1fac0a8804b0f99 0x12e00b80250022 0x20cc66f83171a79 0x2434376804b0462)) (q (w 0x1e3c3c084091272 0x12e02987ed0ffa 0x12c5b887cf0f4d 0x12e3fc80010fde) (w 0x3444d789bd1545 0xb1415f84f30b1e 0x1e7c2b781830af2 0x1fbc1a7882505d2)))))) (q (q (q (q (q (w 0x12643fb878f111a 0x5c3f5804b0002 0x68416240538022 0xc150405d81be) (w 0xafc12c82710f32 0xc5c530861f188e 0x1fac41282e90fda 0x12c02980170022)) (q (w 0x96418b8d7c8007 0x1b8c41282e9057e 0x77472440538f02 0x60c02940618fda) (w 0x1e3c363800300c2 0x4400b87eb0fda 0x11ec6ac40038096 0x1c2427386e11ace))) (q (q (w 0x54400180539526 0x4400b87eb0096 0xe344ec83468007 0x35cc27382e918ea) (w 0x464b81570c2a 0x5c3f5804b02a2 0x32ec0c040618022 0x1741b78241048a)) (q (w 0x40d188c508c2 0x1843fc8003004a 0x5c3f5882505d2 0x1fca03dc04b0022) (w 0x1540a2843d0252 0x3406182590c16 0x34cc15f84f30ada 0x544000836f11d6)))) (q (q (q (w 0x1264174815b004a 0x443f5882510ea 0x53c42e84108107 0x5fc50580c301fe) (w 0xba40a882c10506 0x12c00880170fd6 0x12cc0ef408780aa 0x6ec1a589331126)) (q (w 0x28c429e89fd0ba6 0x23243fa80730a72 0x3404380d10462 0x1cb4376815b0c7a) (w 0x209443a84090eb6 0x39240ed80110fd6 0x1d0c3b580830306 0x1e3c36380610006))) (q (q (w 0x12c3fc87ef0932 0x5c3f6807b0002 0x4cc1e481c68107 0x2b41a3805f10a2) (w 0x37ac16084e90302 0x20c06d80b913c6 0xc47a815b02a2 0x209417480610ff2)) (q (w 0x12c00880170fd6 0xb0c03f828280bf 0x240d380df004e 0x20e00887eb02a2) (w 0x9415f861706dd 0x17c43a82e90002 0x209403087f90006 0x5c02580110fd6))))) (q (q (q (q (w 0x1d443498ca48007 0xc0c18e490d8a 0x43f787ed03ba 0x14c3fc805f00f6) (w 0x1fac025815100c2 0x602001c011002e 0xc62882e5167a 0x37c03f80090506)) (q (w 0x5e00887eb004e 0x2f1c18b8d790dd1 0x5c051404b8912 0x137c3fa80110fd6) (w 0x1fc200bc7fd0006 0xfc462c89cf131a 0x314400b808f0006 0x28c01380df00fe))) (q (q (w 0x1ff400184df0fea 0x1faa00bc0110fd6 0x9e0018011024a 0x1bb43c4853f0095) (w 0x9c3c184090e66 0x43f787ed0ffa 0xc00b84df0fea 0x1fb4008808a804f)) (q (w 0x1fb4013812503ba 0xc00887eb002e 0x2e6c1e987ec802f 0x2e6c1e94017802e) (w 0x5e3f6801702ce 0x1741b588cf0391 0x119405189cf0fe2 0x1ff400887eb0fea)))) (q (q (q (w 0xc26f87f507fa 0x5c3d380010fde 0x368411183d0804f 0x9c5cd89c30452) (w 0x10c00887eb0006 0x38c10c4027802e 0xff414c80110fd6 0x1fbc3fe84df0fea)) (q (w 0xc00b87a70002 0x127419e4043804e 0x250c00887eb0346 0x2fd401380431736) (w 0x1f1200bc001002e 0xb5c3fa802782da 0x149417787048087 0x1fdc4b386e50a4e))) (q (q (w 0x1d0c438878f111a 0x10c3d382350d0e 0xc00887eb1736 0x27ac16d82d90de6) (w 0x4643fe87ed062a 0x1e043718725121a 0x231c379404b8fda 0x1f4c02587ed062a)) (q (w 0x12e00887eb002e 0x186422283f303c1 0x9c3fa853f0a3a 0x8bc11587a70d0e) (w 0x1bcc39982d905b6 0x1ff4001878313d6 0x43f787ed062a 0x1f4c18a89eb1736)))))))) (q (q (q (q (q (w 0x5e02587ed002e 0xc0218077192d 0x5c00887eb0ffa 0x209401d86148087) (w 0x10c025c1510006 0x1c40024043802e 0x2e4c04c80d90d32 0x443c18aa30e3a)) (q (w 0x28c25a800f0932 0x443f587fd0fea 0x5c24c80010fde 0x1607987f70086) (w 0x14007c4df0f95 0x46a002c0170006 0x14e41286150856 0x12643f68003000a))) (q (q (w 0x126c3fe4005802e 0x774065836e80bf 0x20c01280010aea 0x1fb402f82c9066a) (w 0x325c3fa815b0932 0x8ac11688c280bf 0x186c0bb828b0136 0x6d442140618fb6)) (q (w 0xc4c18883331a82 0x1b243bd887d00c2 0x1a12030c1dd0cf2 0x1c403986bb0136) (w 0xb6c0c987db0c36 0x77403083350662 0x443fa84b500be 0x15dc24c87ed0ffa)))) (q (q (q (w 0x43f786790d92 0x10c00b8003001e 0x5c24c8053000a 0xb12002c0030fda) (w 0xba426d845f0336 0x5e5cc8da0801f 0x2c7c0ec81b30449 0x102439686ed0ade)) (q (w 0x1d4411b878f111a 0x43f787ed0f02 0x1fac30487bd0fee 0x238a021c0050022) (w 0x2aa452a82c9083e 0x1fb4001836d163e 0x1bb402187f509a6 0x14e00280010812))) (q (q (w 0x433083590e7d 0x1fd402984d30006 0x3a021c0050086 0x1e7a007c7bd19e2) (w 0x1fb42448229093e 0x39a029c7ed046e 0x1f6c3cf805f835a 0x8ac2b7825f00c3)) (q (w 0x1d443f683170912 0x1462b80530f02 0x1fc43fb80010fde 0x16d42be40718086) (w 0x2c7c07b8213095e 0x1c4244808b0152 0xc2ef801100a6 0x315c3fb87ef0fda))))) (q (q (q (w 0x102439686ed0fe2 0x14021878f111a 0x232c3ab40538002 0x2c7c11482c9002e) (w 0x315c3fb87ed0912 0x223420486ed0fe2 0x1fd400080430f1e 0x5e002800300a6)) (q (w 0x1ef45e8856f00c1 0x25f411587a7004e 0x1fb400183170912 0x1fc462b87f70fde) (w 0x1e043a884090dda 0x14c3fa80010086 0x1fb400b81c5002e 0xd9400140178022))) (q (q (w 0x10e3f68005002e 0x68c1de860f0441 0x11c3fa40538606 0x1e9c62889f70856) (w 0x10c181805300de 0x5c3f587ed0fde 0x1400180010022 0x60c34082c4802f)) (q (w 0x325c087879f076e 0x12c174831902b6 0x1fac01281510006 0x1fdc3f780050022) (w 0x400b849918ae 0x87 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695930),(1,1966266),(2,2031802),(7,75264524637600318205845528),(8,1523767),(9,7718363143),(11,1523744),(12,299616249887948637348582506528),(13,136903090692231),(14,1941675),(15,1117019163707097185),(18,1761313),(19,132506251894929),(20,616566985868160343539423535150),(21,111225603132086411445346352),(22,1121520016099090479),(23,1121498024323104814),(24,8265123215508593377328),(25,9150598432603804917792),(29,1085491215993020462),(32,102815948431406),(33,126456320385070),(34,56523960509000859153277068),(39,75264524570040276549542003),(40,8892172917275247042606),(43,1121499123901980838),(44,936862535705043083),(45,963884132261617799),(46,828762947018874926),(47,492747977043289152562923299392984262737959),(49,63173310847859545213141137),(51,75264487744112722489966707),(52,842272645986779169),(53,1035930730847363118),(54,132505044361355),(58,42882765611024),(59,1085491215523250209),(60,409871001498091537),(62,9187564039927309656179),(64,1441237650249211936),(66,1657456613932343399),(68,8486484176286730051672),(70,4132543606551738818600),(75,1378133375638200343),(81,1035928528602734689),(88,7896138809286270738478),(91,1121523865396904051),(98,616566985867926131068355354738),(99,41377089716630811137409795305193496691),(102,102814068359201),(103,132502762373166),(105,117659959230487),(110,1121528812326428718),(112,8855446081557708415008),(118,117659959230615),(119,12618090910408166268998),(123,1585320400450592800),(124,75264524570040276482154611),(125,109416937345678469383184482),(126,123709018464416),(129,9187514496480701751410),(131,9150666047628023357472),(133,8486484176286797348998),(134,1747463179363278880),(135,981902374229303375),(137,1360143716006092845),(142,13355960679953819361322),(143,2139948428184489377798),(146,1085494516071407662),(152,981870491076845706),(154,123709286916303),(157,132502560841774),(160,132503030603822),(165,72842023846842452664500256),(172,119311441748175),(173,15033663521),(174,13873068568094002012216),(175,8597025012095827361942),(178,87046201142925664113098776),(180,123708950945945),(181,136904298438801),(183,41377109986659805396471185349784305808),(188,9187564032779745599534),(195,13208413748962376736809),(196,2434166482140456045197816488050720),(198,75264524642109967228846195),(199,4169450605496899067936),(202,100616656707630),(203,75263565195218960382132368),(204,127004935774254),(207,59485386977857125768495071762244272166),(208,100616522227758),(209,127005875298350),(210,127004801294382),(213,1035920284480225327),(215,69823509831548701609443443),(217,1612345298024603689),(223,616560033880520178483312934936),(224,4422102624257213091369524367876211),(225,74962256293718162583183475),(228,101716906524718),(229,11408908334),(230,616566985831239838743653875827),(232,8892371075658583056529),(236,199018181779501),(241,140212620060282283904344466085960017395722),(245,102815813951534),(250,1080990362124550243),(253,297139765346468063436345835552),(255,34760196392147388622708762),(256,7464223873909382567510261274902572),(258,7453281838030795137070),(260,1040455770146414638),(263,8707705471039519727662),(267,13892812833),(269,97318256042030),(270,1085468126920122414),(271,132505111232558),(272,96768433111086),(273,15906242606),(275,1013430876330237985),(281,1121528813870080169),(284,1441218403963764753),(286,91816939282502),(289,1040455772025577518),(291,132503030800430),(294,15054128497742792220704),(295,544998784078979163),(296,1859771),(297,1117010917370028089),(298,9187564043226314096687),(303,63225878454319),(309,36272091640008663909163026),(311,1121514516997644435),(314,131953543487632),(315,8486484171882576576554),(320,819754100241612915),(322,1121523864993988632),(324,132506655137993),(341,212949263467218823329530314758),(343,124528251728345809467736089),(367,67793061914370416743557066646935142440),(377,30789479956497),(382,596755108650511747083009400879),(385,9187564043223428407410),(396,136905372737696),(397,569517405471855484546264555552),(403,1085497266461089838),(404,616566985868115293249096302707),(405,53330005327897),(415,220457719136328),(416,544997682620997665),(422,4464621025927287398432),(424,13208386727914703872047),(431,75264524556531676421955630),(438,1121528812796452979),(439,8523413693231168536710),(444,113652235457531251960594505),(445,891425031574052344718489354278),(449,9187564043225508986995),(452,66498484158208914511577236),(455,1121513417552896114),(456,136904298848289),(457,66800678634040638034854036),(458,1085481321864765486),(459,102816149495854),(461,12986944724889504055321),(463,64685206127272410330783790),(464,1121520016703504534),(465,12684992558),(466,1103481976277581939),(469,11409891374),(470,1035927981262946350),(473,102815478538286),(478,132503232192558),(485,1396207697397170198),(486,968374537145081902),(490,9187564044321865908271),(494,7932924208294592069678),(496,127005875322926),(500,8486475169637500330190),(506,1837530776011939919),(508,15637749806),(512,70428415458710186940743726),(514,8892371099301170503857),(516,413),(517,1121520016703488160),(521,1121528813467205789),(523,102815948218414),(528,74962256293718160435380270),(530,8265069139327850340378),(534,8486470650642897723439),(537,1121523315976249390),(539,50033618231375),(543,1040455773166034990),(546,53332488683552),(548,8486466158037648629807),(549,8486322025806873804846),(552,132506654679086),(554,127005002620974),(558,981902380739747955),(560,1040432681274720302),(563,842267148361449518),(564,9187564043225642967086),(566,1040455772629164078),(567,132503701921838),(570,9187564043226314006574),(571,1013428677307007133),(572,123157852045345),(574,102814806556705),(576,1950149901875003424),(578,118211393020039),(579,9187564043224837619865),(581,9187564043225978699891),(584,972895730300936330),(586,1540279456911474710),(588,704545),(593,1080987070502649888),(596,9187564028380088311922),(603,132506251927576),(605,846825948315481241548315213846),(607,1630416872145698897),(609,9187523502580377649304),(612,36271058496239748084465688),(623,132506251927705),(625,123709890822259),(632,63229167198250),(634,1558296054712647706),(637,995411530085949640),(639,121510196109427),(668,131955220553809),(669,63778184716348),(671,12987052816778052313120),(674,4243215055548873891887),(676,9187523502031762809013),(679,66498779238556251163148428),(683,1585320401323032608),(685,108203325485551235315195983),(687,7969808679346279465096),(698,1859699),(708,15100772385),(710,9187460449436949430387),(714,72544072590571531473723507),(715,119860592607314),(719,1121530463808970936),(723,569518312498405754068289568883),(724,343),(728,1558358726942613530),(729,1121499123834781831),(731,13651626562313849069618),(734,9150666051479267508390),(735,8855473049823051710520),(736,124528251687765581783891993),(740,6577274922),(746,7708226869975078991171395145662512),(747,75264635128894884081246356),(753,119860660584619),(756,127008090284239),(759,1085497268072366281),(768,522480784801194034),(776,1842038771739328544),(777,50033080901658),(778,10201727009),(781,32989308641306),(782,1121528813870309583),(795,136355885252723),(806,66196068168295132548989075),(809,377),(816,1794162),(817,1532018),(828,432),(830,1035945575932575878),(835,224853617901608),(836,66528171851864),(837,3449143),(846,127008760193063),(850,968382784086392978),(853,3350817),(854,216057524879400),(855,98416425255046),(856,136904701567183),(858,119860660584586),(862,17531343052985563827470346),(864,17531121683048928624328710),(867,3481903),(868,3547439),(870,3186995),(875,8486470663288824971398),(878,3547447),(885,1441214007192518703),(887,11807033199947459985440),(889,4026925088),(891,3547457),(892,218258695880776),(893,61964384938171274156474513),(895,66528171925564),(898,224306009833544),(900,10470228001),(907,3383639),(908,34760011924705551143452694),(910,3514711),(913,199019188731978),(915,3514715),(920,36574286124867380379582496),(921,3514721),(922,8855473083357954695207),(928,3449191),(929,420),(931,66524144861216),(936,3416427),(937,517964540790104090),(938,3481963),(940,65894057930196371574030368),(943,517963990832963606),(944,118203473354823),(948,3221487645),(949,3449203),(950,66528171720760),(960,416),(961,428),(965,66528171753532),(966,63779258458189),(967,424),(975,63228831383590),(978,1121528812863561843),(980,63779392733266),(989,136349643120727),(991,136351656902713),(998,1277985),(1002,1116992773615460380),(1005,32989308665903),(1008,126454307012669),(1010,1080967826297389200),(1039,7583957040),(1042,15033630753),(1043,63228831416362),(1046,1035951067315855456),(1050,544998783407841367),(1055,8302016736099458162803),(1061,8043753311868605218931),(1068,995415378779332723),(1072,62126433886240),(1074,11812552750),(1080,3449209),(1089,15385107038258634383442),(1091,544997684231667760),(1094,3481959),(1095,981902930294153331),(1098,1441218405239021600),(1101,119311240388806),(1102,9187460451637516640371),(1103,118211460325511),(1105,132506722107599),(1107,1121528813870252239),(1113,891425033308082321392344514600),(1115,75264487744095128089059443),(1122,127005875372078),(1128,66497856869814173953056908),(1139,12986944727088460570656),(1148,102814874558598),(1151,64987621918987124745617555),(1162,1121528813870252205),(1163,569518312461471699435135221875),(1164,4543799540227452726747481758023706),(1167,12550070355),(1169,50583642456143),(1171,13208413754460270542886),(1178,12766128796983192379418),(1181,123159933321309),(1189,1121523862913581171),(1191,63779392602162),(1192,12765664862997775097882),(1201,1918659564040838266886),(1202,1918673076490464280582),(1203,16643956851),(1209,132505379938511),(1210,1693419988063158328),(1211,13208332681418425950255),(1212,981898529428553863),(1213,13872496542212252172313),(1218,981904029939548275),(1223,1085491220020134095),(1226,126451622764594),(1228,136901614207129),(1230,8302003220902328230038),(1232,1103501769634365555),(1233,118211594215559),(1242,113647919167146770964578360),(1244,1085480771773636655),(1245,950359589014364275),(1248,63229502742570),(1249,3758489632),(1250,114363102093451),(1253,59379735453738),(1254,74961702814824861489430680),(1259,132506252378321),(1263,136905573990569),(1264,132506252337312),(1269,4026990624),(1270,53332421525578),(1271,175925618802717),(1272,15034171485),(1274,9150593986729276547159),(1284,1085494518957400233),(1288,569518312498405754068088193139),(1289,53332421574688),(1290,62126165450784),(1294,132506252337350),(1296,113812741693515),(1299,136904768421977),(1304,13577312604388260962351),(1305,75264635363109005894017224),(1306,1121520017039089872),(1308,13208413754460270772294),(1314,8560329705974331457736),(1316,1121530463808970968),(1322,75264118786712700272099528),(1324,136904768463029),(1325,12618554794363924963398),(1327,1121528814205984976),(1330,224858248552505),(1337,27448025128),(1339,33853797224871843798065199),(1341,14832754893),(1347,1121528813870399654),(1349,53332421509152),(1357,1711434386572714076),(1363,66528171884636),(1364,75264118786712700137881800),(1386,62128917176368),(1388,127008761258150),(1392,118207768879242),(1395,202317723467823),(1399,202326246490160),(1405,1085491220020134100),(1414,136903762043084),(1415,1121523315976560841),(1425,12214804537),(1441,1044962122311327951),(1443,16644489273),(1446,13208918209852317950050),(1448,1630417428209827938),(1451,121510599155912),(1459,1117015867454570701),(1461,16174932169),(1464,16107307057),(1470,127007553347719),(1472,123159932698656),(1473,1040449725315375251),(1477,12618090910408166268950),(1479,64987511238522682488291475),(1485,16644243513),(1486,1117010917370249273),(1489,1121528813870399686),(1505,4464621032526035189812),(1507,175929981050912),(1508,1711543786435682336),(1511,1013428677374443677),(1522,8117409665079062012051),(1529,11409866798),(1530,13825605679),(1538,56826413423925238221193362),(1541,132506721845420),(1556,9039918025895102906524),(1557,56826413423925238221193367),(1558,1035927977571672118),(1566,127558852501670),(1571,9187577558973266985127),(1576,132503232192657),(1578,14630379595),(1579,126457662332999),(1584,14630527069),(1589,9150670554526656102568),(1602,117655865139289),(1605,132506252353583),(1611,15033565217),(1619,9150670554525783654568),(1636,968375087236792473),(1639,842273747646120104),(1647,1966189),(1655,6936818046012461760659),(1680,4543799557155107736773363735101585),(1699,1121530462734844057),(1711,1013430876934668495),(1724,3579087224650907131951),(1735,7261399777570449922909246547361830),(1737,1117025214175912143),(1744,11812519982),(1747,1711431636585504828),(1749,604180330333784201347477020825),(1753,1121528812259319953),(1777,111225640025564664534827056),(1780,103916399558813),(1795,968376736571383955),(1797,7674638263315078406280),(1800,1085494518219399318),(1810,1040455771018895529),(1818,842273747645841542),(1828,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x97c0ec805f0fb5 0x1fb418b856f0f3e 0x1d4462b87f70fde 0x5c24c80010f02) (w 0x41c140438086 0x10c0028017004a 0xc6464b40438006 0xd7a023c1510006)) (q (w 0x602025c6610206 0x14e18180c503a2 0x1fcc6d3843704d5 0x186c3ed809b0cc2) (w 0x1fd420483170f12 0xe3c21180530096 0x20943f682e90952 0x10c3e684130fde))) (q (q (w 0x54424c87eb008e 0x44002863d002e 0x722000c0030002 0xbdc00040038572) (w 0x463328000800b 0x200bc26d0001 0xc8c000404384e6 0x12e0978000808f)) (q (w 0x2029c12d0001 0x49c000405f8256 0x1c6185800080c3 0x2039c1230001) (w 0x14134407b861a 0x20e331800080ff 0x2043c3050001 0x7ac00040418082)))) (q (q (q (w 0x23e18380008117 0x2048c2790001 0xe5c0004095864a 0x26e48f80008133) (w 0x1b02054cbe50001 0xecc00040ab800a 0x2d63528000815b 0x205ccc2b0001)) (q (w 0x1404b40bd980a 0x30661e8000812f 0x1af2061cccf0001 0x33bc00040c5800a) (w 0x32e20b80008193 0x206ac005023d 0x10b400040d991f2 0x39e703800081bf))) (q (q (w 0x2075c2330001 0x15c00040f59bd2 0x336066800080af 0x207fc15f0001) (w 0x16c000406b80d6 0x146028800080b7 0x2002c00503c5 0x119c000406980d2)) (q (w 0x40e23780008203 0x2082c20f0001 0x11f4000411188f2 0x46671a8000822b) (w 0x208dc5b30001 0x114000411f84a2 0x1161d581808003 0x15a090c48500b5))))) (q (q (q (q (w 0x2192091c2e7032a 0x26144d14127877a 0x246d080230922 0x8e4bc8bf28013) (w 0x213c420811d1055 0x4ae3a387ea8253 0x337c2b783f116a1 0x1e3c3aa87f71702)) (q (w 0x4407080830022 0x329a096c7f50222 0x8a4097cc0b07f2 0x1ff408187470267) (w 0x8e43434137825a 0x12f438286f7178e 0x100c33c85d10982 0x1eac1278a131516))) (q (q (w 0xe5409b88111012 0x4de0418011025a 0x4f621e843b0991 0xe641d889ed076a) (w 0x87c114832b07d6 0x284c54583f106fa 0x443f9863d00d6 0xb7a09fc12d026e)) (q (w 0x8a4379831f14e6 0x6cc5e483f1043e 0x284c2888a8b0806 0x202461687ab0296) (w 0x1e24446813f101a 0x19e4204878f0dee 0x4dc31e8011072a 0x325c3fa8083025a)))) (q (q (q (w 0x184209bc12d072a 0x1fbc2b7824d030e 0x1cb43f587f70ffa 0x4dc3c7888d0812) (w 0x4f209fc7f50106 0x111407b83f705a2 0x1fbc5c0814b0b2e 0x1fac3fb87f318c2)) (q (w 0x20c204872d0c7a 0x4b4008813f0fea 0x7a07bc111026e 0x484085401f8242) (w 0x145c2e78aa6825b 0x110c03f86cf067e 0x1ea430383790876 0x1bdc1538621178e))) (q (q (w 0x223420487790cf2 0x211c3a1876b0f1e 0x126209bc82d107a 0x21344168137106a) (w 0x3dc008801f107a 0x1fbc2ad87fc803f 0x1fe407084990fee 0x30a070c78f111a)) (q (w 0x1c1e68009048e 0x3214044400780a2 0x3843fe80a3000e 0x1fd400f80f70022) (w 0x100452c40078106 0x30c04580b100f6 0x48c06581810216 0x12fc2ab401f8036)))))) (q (q (q (q (q (w 0x1d543fb856f18c2 0x1fe4204878f0e5a 0x9400f8c9680a3 0x504111832681c3) (w 0xd142078178826f 0xb8c036804e827b 0x13e09180cf0302 0x2d34451406d8202)) (q (w 0x6c036800c827f 0x3e409e818080db 0x1b6091806d04de 0x14207cc56f027d) (w 0x40c0df406d80da 0xfc420789730736 0x1cb441880f90246 0x4f63c7888d0812))) (q (q (w 0x4f454583f101f1 0x1b43c7888d00a2 0x3dc00380e10fee 0x402003c7f50022) (w 0x12028c0410236 0x7dc04e803f0876 0x239c2e185b11246 0x15bc62a8c61023a)) (q (w 0x1cb43fb87f30fde 0x1d543c187270812 0x1fd400380110f1e 0x572002c0830222) (w 0x27043fb40079646 0x4d427d8d5e80db 0x1fe204ec44f02b2 0x12ea036c1d300da)))) (q (q (q (w 0x1b2070c7f101a6 0x18da07bc0051b26 0xc3c02182a511fe 0x60457080bb0592) (w 0x91c377833d0de6 0x1bb404580410452 0x22c004411b8812 0x9dc2e681288013)) (q (w 0x4a63c7875503a6 0x1fdc3f7811d0fe5 0x137c3b487d4823b 0x102437686ef067a) (w 0x10407b81290266 0xeb207bc0050022 0x4aa011c06b0046 0x3dc3fe88650452))) (q (q (w 0x4a609587fc81ef 0x1fbc3f98cdf1395 0x3de07b80828257 0x10243bc80070ff9) (w 0x2c8c4f787d2800f 0x15744e641338ffa 0x544113847702d2 0x1dc30a4135804a)) (q (w 0x1c01dc1510076 0x21203bc00501ee 0x2163fb87fd019a 0x1fba03bc0770105) (w 0x8a07bc7f7021e 0x28ca087c01100da 0x223c1f485a708e2 0xe1c425413d89a6))))) (q (q (q (q (w 0x2aa451a8343016e 0x2de07b84d3027a 0x4403b8005021e 0x2ec04e8b8e821f) (w 0x8c0c08101011e 0x4c41d04023800a 0x5bc5e7802309fe 0x227451a840b113e)) (q (w 0x1ac081801109a6 0x1420c80dd072a 0xec2011c10f00ee 0x10644c783eb14f6) (w 0x34c3af87f28177 0x4405d84ad09ce 0x43c002807700d6 0x112a011c0230fe2))) (q (q (w 0x277c2f888650012 0x295450884710caa 0x3dc26987a51552 0x1403b8011021e) (w 0x32004c0830046 0xafa011c0530096 0x60404c81950232 0x27ac37982c90452)) (q (w 0x4841878047012a 0x27405f80b280d7 0x39441f819505ea 0x5a404183dd01ce) (w 0x484080808b000a 0x22c047810b0012 0x1de00481210022 0x8a419e82dd0f79)))) (q (q (q (w 0x1ff403d81190132 0x14035816900ee 0x2433c86f70242 0x1b6036808280d7) (w 0xb2416e8cc90f79 0x1de03d830f13d6 0x11410283a91339 0x4645f980990576)) (q (w 0x4840028077002e 0x1bca04ec7fd0012 0x37618780bb8396 0x31441340e580f6) (w 0xe6414687e105b6 0x19f4379833d03e6 0xe404c8229008a 0x27407280170232))) (q (q (w 0x1bdc035806d0ffa 0x2404181210cf2 0x404063810a8073 0x20c09080050116) (w 0xc1d0406b8012 0x19c4d0865d0c6a 0x31c44e8a330b72 0xe091808309a6)) (q (w 0xe40088005025a 0x1f9404c40678012 0x1ac091807b00ce 0x440028003003e) (w 0x22da00fc0090072 0x1ac00f8bf3056a 0x4400480830072 0xe609a8216803f))))))) (q (q (q (q (q (q (w 0x7e002801f0722 0x42a033cd930009 0x22c080818104de 0x2409181210082) (w 0x2f3c08c819680d7 0x134c44e804f0816 0x1ac09b84190242 0x24041800500fa)) (q (w 0x1403e812c809f 0xe7a035c0090106 0x19c027806b16d6 0x24002801f0832) (w 0xafc1648480803f 0x174071891680cf 0x17616482dd0f7a 0x8840d082bb122d))) (q (q (w 0x24402e89c30452 0x20c3fe802500ee 0x44036808301ee 0x2da02ec009003e) (w 0x174041806d8022 0x329a00fc01f000a 0x17602081950436 0x4ba033c0670cf1)) (q (w 0x1740338017077a 0x1400f803b0082 0x8a4635405d8012 0x49a033c30f0de6) (w 0x19c03d8017802e 0x7c01d805d043a 0x275a02ec009000a 0x2842fc82a50c6a)))) (q (q (q (w 0xb8c02b82c10436 0x60400e808f010e 0x48c002804100a2 0xec07240518012) (w 0x7c02e8051000a 0x7c02e8051002e 0x7e03880178012 0xfbc1a489270fc1)) (q (w 0x1fe4006804d00c2 0x60c3fe80090242 0x12b4253810a809b 0x2bc06482c90b7e) (w 0x2b4026800b014e 0x223400b80bb061e 0x2409080110f1e 0x42a026c01f0ffa))) (q (q (w 0x13401280518162 0x4400480170242 0x38c5cd89c2809b 0x2443289170452) (w 0x2bc36b401f803e 0x7e00b801f014e 0x5c05681a101ee 0x2140048011009a)) (q (w 0x2652026c4090eb6 0x134041405d92ce 0xd2450e801e809b 0x15bc41a879f0fe2) (w 0x6843fb87f30ffa 0x5c05680110306 0x24026803b0106 0xc028401f800a))))) (q (q (q (q (w 0x5c00281210022 0x7c0368009003e 0x1aa001c083000a 0x1420c804f138a) (w 0x136001801f002e 0x2bc2c682b90169 0x3dc1b68a5506e2 0x4404180ad0342)) (q (w 0x5c00f8003009a 0x1fc2001c009000a 0x4442ba81c3020e 0x1a7415840058006) (w 0x5a406987bf01c2 0x1bdc36e81330fd6 0x70c3c186790e3a 0x1400885750006))) (q (q (w 0x20c002c0050072 0x5e008812a8013 0x26004801f83a6 0x82405d80f50229) (w 0x2403d811f061e 0x2d1c15640398006 0xc2de81830fd6 0x1b742ba803904b2)) (q (w 0x6645f940398cf2 0x20c00480030072 0xe61b385e28013 0x1366d085830bc5) (w 0xc2027c0411816 0x157c069405193ea 0x24ec028871901a2 0x1463f88b6702e6)))) (q (q (q (w 0x2bec27681091b55 0x18dc468805101fa 0xec41e383450786 0xd242f883eb0732) (w 0x8a410d85e30182 0x17bc01c8035009e 0x22c008801d010e 0x1042288181072a)) (q (w 0x242ba846d0202 0x11b408080430006 0x2400184510302 0x26d201ac5750082) (w 0x104204811b0ef2 0x15d4001843f0202 0x1ff400482d30c42 0x194c4ba40518fd6))) (q (q (w 0x163c3fe87eb05a6 0x742f78051148a 0xd42ba80090006 0xd601d8110803b) (w 0x39400ec009003a 0x2643578e1080a3 0x19e001843f080a 0x253c3b6876100f1)) (q (w 0x1fcc4b387ef0f4e 0x96409d8b470ffa 0x14400e801100ce 0x180200ec0090aea) (w 0x743f887f312ce 0xd402882590022 0x1d4a004c0830012 0x2200ec7f30a32)))))) (q (q (q (q (q (w 0x1154006403580e2 0xc029804b00a3 0x14e01a80090097 0x146039806100a1) (w 0x184c21f80d90fa5 0x1fcc3f789350fe2 0x14c00287830e4e 0x2408b80030aea)) (q (w 0x18601a8864800b 0x1fd44b38b470e61 0x228a033c7f11276 0x10645f983ed0b06) (w 0x18420280d900ce 0x2422a87fd0096 0x15d40018035000a 0x20bc30987e6800b))) (q (q (w 0x1443f58747108a 0x1402980610452 0xd400481170006 0x254401187f2800b) (w 0x126408b80d90fa6 0xc22a87830e4e 0x1600280350012 0x20a004c03b192d)) (q (w 0x38944624005800a 0xc002811f0842 0x12ec4ba883a8047 0x1bb4378871710e2) (w 0x240278229067a 0x36c16481250022 0x11841ee80d106de 0x3fc1a48021001a)))) (q (q (q (w 0x161c12180c30b1e 0x10404585751412 0xc00280230346 0x20c001800507c2) (w 0x12b42d48a5a800b 0x130a004c7f10cba 0x266414d80ed0382 0x13435a83490012)) (q (w 0x10cc0c080430116 0x1400880390082 0x1172004c5750006 0x10c15280b30c6a) (w 0x404004801e8043 0xd1c37d82748013 0x8415280ed0c6a 0xec2010c0bf0086))) (q (q (w 0x2cc1f588590712 0x266413a80ed00c6 0x4402180bf0042 0x1da43e94021810e) (w 0x40404580210047 0x8a402084330302 0x1ac42ba821b15b2 0x7c0018009000a)) (q (w 0xc23680168013 0x175a00bc57503a6 0x11c3268d210c6a 0x56c4128c97017e) (w 0xc0028391161e 0x1a200fc1510086 0x5c0808009019a 0x142ba84330302))))) (q (q (q (q (w 0x1fc2004c0410006 0x1c40044017803a 0x6bc2ca80e88013 0x2f41d18180803b) (w 0xc004811f0412 0x1245ab854e8043 0x19642c183ef1136 0x1ec1d282910cae)) (q (w 0x47c587820901ea 0x264114802317e6 0xc0028021001a 0x1ac400240218012) (w 0x289c52d40238006 0x1e0c4e1871d0592 0x2fcc35a83490b06 0x8c3f888650452))) (q (q (w 0x440048003000a 0x2f2005c0210016 0x4140ba402181ea 0x1940a2814d079e) (w 0x129c26d8b0d09a6 0x352011c095000a 0x24d4159803f01ae 0x1c9c36e87eb0256)) (q (w 0xdbc0c187830cf2 0x26ec05280230fe2 0x25403d80b904b2 0x82401080930302) (w 0x2400181390aea 0xcb2010c00b0022 0x2c25140238746 0x26ec1d040358022)))) (q (q (q (w 0xd4011807b0172 0xd60108009000a 0x24010802300f5 0x24d401f80aa8043) (w 0xacc04980d70256 0x7cc01082590502 0x1fc41b781830302 0x19e401a87270dba)) (q (w 0x15d410487eb0f06 0x2c00880090006 0xdbc06983ca8043 0x196425184d31a8e) (w 0x1ec12c82970522 0x1fac33c86dd01ba 0x440058021023e 0x2e0048003000a))) (q (q (w 0x2e0c00e402181b2 0x7400b87d2803b 0xc2ba80110042 0x16c200bc00b022e) (w 0x1c9c3f987d30a32 0x5c08b80d90f06 0x112005c00b0022 0xe4464b40178196)) (q (w 0x80200bc005002e 0x33466f8b710596 0x1ec12c82ad0ff2 0x1b740c187eb01ea) (w 0x7cc204875b0cf2 0x5c1b78181022a 0x18f42bb85750412 0x2422a800b004a)))))))) (q (q (q (q (q (q (w 0x24d200ec003000a 0x4400b87830e4e 0x2c24c801d022e 0x5e001800908aa) (w 0x209464b80550001 0x7c1c88217001a 0xe4a000c00502a2 0x52406981110a6a)) (q (w 0xa5414882b301e2 0x11c03d82590086 0xdbc0c187eb02a2 0xc2ba80250002) (w 0x5c33c86dd022a 0xc00484550016 0x139c6148d468003 0x3640ad870905d6))) (q (q (w 0x54400b80010022 0x1400484550016 0x602000c0830006 0x15d423a80eb019e) (w 0x167a004c0030106 0xc2005c2970522 0x229c20c87f11232 0x1d6421240178c3a)) (q (w 0xa40188c971276 0x1ec08b80d9002e 0x11a40a084ad0016 0x5fc52c8c0b0452) (w 0x11d41a481a50012 0x15d40088ba30182 0x1400080830b46 0xbc02b40018006)))) (q (q (q (w 0xc00280010346 0xe641f387ee8003 0x1c8c1a483f107b2 0x62c2b7879f15ce) (w 0x1d443ad87f70fd6 0xab2001c7810812 0x622002c25d0596 0x140fa8113033e)) (q (w 0x1d0c363888d0d16 0x203c42787350f1e 0x1c31e80010006 0xd245108c568007) (w 0x62c3cf8ae70e46 0x1d443ad87f70ade 0x126400087810812 0xe00187f90fd6))) (q (q (w 0x192432583810119 0xb4c3768779112a 0x97416682ac800b 0x174401e8962800f) (w 0x2627885c90026 0x994004801512c9 0x61c4bb8607000e 0x259c3fe856f0316)) (q (w 0x1a2c3c7888d0fee 0x1e00087430ed6 0x445c040098fd6 0x223407c83f11916) (w 0x2e3fb80010f1e 0x108c64581cd1701 0x1fc42e185cb0bfa 0x315c62883df07b6))))) (q (q (q (q (w 0x163c0058bf50fde 0x1fdc2b7835112ee 0x43c7888d0eaa 0x263f580030012) (w 0x2c8c158848d0ed9 0x62c3cf87430d16 0xfb420e8c96802b 0x1e7c3f7834913c2)) (q (w 0x1fac3fb818b0a8a 0x400481510932 0xb4414240098006 0x315c3f889c30592) (w 0xd443cf858f0016 0x1fdc0c5878f111a 0x2e00180070002 0x15bc116822b1b1d))) (q (q (w 0xa1c003863d0016 0x223400185df0012 0x43fb818b0f1e 0x296403d40038fd6) (w 0x112412c858f0ffa 0x3dc2db8351002a 0x22343b580110fee 0x5fc000878f0e86)) (q (w 0x1fac24c80250012 0x188400240078006 0x1ff42048129045a 0x1fe466f818e800b) (w 0x12004c0030aee 0x2002c5df04aa 0x42ba80050012 0xe3f580030aee)))) (q (q (q (w 0x16173819d00ad 0x2854430875b0055 0xd340fd40098812 0x8c43f787f50a72) (w 0x2e2bb80010ff2 0x26118863d0011 0xcc2bb80010ff2 0x43fc87ef0016)) (q (w 0x2b540b587f48017 0x5600082310102 0x1ff451c83db110d 0x1d0403787a7002a) (w 0x15bc33c87430dee 0x1fe4118800b0fee 0xca2005c0010fde 0x6044a582b91372))) (q (q (w 0x145d1818d0a92 0xc2ba85a3150e 0x22ca002c0010016 0x6cc35680570e92) (w 0x270c18f831d0592 0x1d0c3a0863d0de6 0xcbc6bc878a802b 0x1ccc29f8a770c92)) (q (w 0x2f1c20487790f06 0x5e31086790dee 0x5c3798a651385 0x5e3c18733049a) (w 0x9c2b182af0f79 0xa242718bf51916 0x1ff420480170fea 0x2c2ef8577000a)))))) (q (q (q (q (q (w 0x27aa002c0010fde 0x15c27882c90cd6 0x1d241bd81830426 0x1d0431e86270d5a) (w 0x54116822b0e86 0x854008811c802f 0x15bc3c08751002a 0x4001800b0bbe)) (q (w 0x432005c0050fee 0x1ea404f807f0d9a 0x1bdc3108bc700ba 0x2c3fe86790ade) (w 0xa9c00080050fee 0x311c02b40058006 0x6ac0be894a8017 0x1a2200ec05707aa))) (q (q (w 0x1c1200fc5e9095a 0x29cc3c685990a2a 0xb6c4b38aef1536 0x443f980090ffa) (w 0x2854430875b0f12 0x43fc82310812 0x163c00f40098aee 0x1430e8b430ffa)) (q (w 0x220a00fc0090aea 0x29244c7861f13e2 0x1fcc1a480ef095a 0x445d1809b0916) (w 0x1fc40048575161e 0x7c3c1871d0f02 0x170425b4021800a 0x1fd428c84190fa6)))) (q (q (q (w 0x1fcc21e80191106 0x843fe89670022 0x7c3f884090f02 0x141eb85770012) (w 0x75c00982aa8013 0x15ec2bf8e490b26 0x15c12982c48027 0xb2424180130306)) (q (w 0x2c4b340138366 0x1fcc21e86050c3e 0xa3400987f10022 0x1fe450a88610592) (w 0x19e4364856f07ae 0x1fdc3a1876b0e82 0xc00280010012 0x60420e8e0a8017))) (q (q (w 0xb9c17187a7006e 0x34114822f01e6 0x541b6800f003a 0x37c2ef87f70036) (w 0x270c17e87a6801f 0xc6c5ce87f505e6 0x4402e87f304b2 0x1fdc2b7800f0ffa)) (q (w 0x28c07d87f4801f 0x10f430280170ffa 0x1fc402d80110fe6 0x1d4400585df001e) (w 0x15bc3a187810ed6 0xc00280090fee 0xba402b40038002 0xf3c054800c800b))))) (q (q (q (q (w 0x2454243818100b2 0x10745be8db314be 0x1d6c66f8a308013 0x1fd43f780010812) (w 0x8c440f400b8ff2 0x7fc044400d8002 0x9408b805f0fe6 0x8f4002400f8932)) (q (w 0x13d403a8b8a800b 0x10f400689f10aa2 0x1fd40b180110fe6 0x12643c187270e3a) (w 0x1fe400583d70006 0x1fcc4b3853a8017 0x12d43b683310022 0x941c1800d8ffa))) (q (q (w 0x2400640138932 0x1fd424c81510026 0xc412815b192e 0x4404440098016) (w 0x1c00287fd096a 0x1fd40128c57001e 0x243fb882502b6 0x3e2002c0030932)) (q (w 0x243fb87430e82 0x325c0058005083a 0xb42c440058006 0x1e0018001000a) (w 0xc8433a85250ba9 0x1bdc11887d312ce 0x10243c4875b0cf2 0x25ea004c7fd0002)))) (q (q (q (w 0x2e3fe87bd1736 0x1be41fa85d30bd5 0x1252006c6ab0d52 0x10e43b6894f012e) (w 0x1a9c366800d0962 0x10243ad87830e3a 0x259c00580f302ca 0x1ff41a080090272)) (q (w 0x142a387ef000e 0x1fe420487790462 0x1e00184990002 0x1c146f183bb154d) (w 0x12c42cd8bc30d0e 0x192418e831f0972 0x2611886eb0eda 0x1ff400483310dfd))) (q (w 0x14003839112ce 0x1de43ad86790dee 0x126400087f90812 0x1eec3b640018006) (w 0x104c26f87fd1736 0x54400280010b12 0x4180030932 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h15 h31 h32 h55 h59 h61 h62 h79 h95 h96 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4032,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1109 82),Z2025,Z2921⟩,⟨Z397,(R Z1285 u81 81),Z2166,Z3321⟩,⟨Z600,(R (R Z1473 u31 31) u61 61),(R u125 Z2310 125),Z3637⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1813 34),Z2624,Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1178 u71 71) u119 119),Z2052,(R u62 Z2966 62)⟩,⟨(R u65 Z434 65),(R u82 Z1332 82),Z2211,Z3447⟩,⟨(R Z640 u15 15),(R u62 (R u32 Z1516 32) 62),Z2344,Z3726⟩,⟨Z960,Z1867,(R Z2673 u50 50),Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4129,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,Z2080,Z3086⟩,⟨Z492,(R (R Z1390 u95 95) u123 123),Z2240,Z3524⟩,⟨Z715,(R u98 Z1735 98),(R u63 Z2394 63),Z3787⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R u53 Z2710 53),Z3924⟩⟩,⟨⟨Z288,Z1247,(R Z2114 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z547,Z1423,Z2265,Z3589⟩,⟨(R u32 Z796 32),Z1779,Z2479,Z3829⟩,⟨(R u53 Z1043 53),(R Z1979 u55 55),Z2872,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),Z2031,(R (R Z2935 u59 59) u61 61)⟩,⟨(R Z401 u71 71),(R u18 Z1290 18),Z2175,Z3331⟩,⟨Z610,(R u125 Z1492 125),(R Z2324 u111 111),Z3665⟩,⟨Z934,(R u98 Z1829 98),(R Z2644 u123 123),Z3873⟩⟩,⟨⟨⟨Z174,Z4108,Z174,Z174⟩,Z1182,Z2056,(R u62 Z2977 62)⟩,⟨(R u65 Z446 65),Z1343,(R (R Z2221 u111 111) u123 123),Z3471⟩,⟨Z653,(R (R Z1549 u96 96) u126 126),Z2356,Z3741⟩,⟨(R Z964 u81 81),Z1882,Z2681,Z3900⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,(R Z2089 u33 33),(R (R Z3093 u59 59) u64 64)⟩,⟨Z504,Z1394,Z2247,Z3543⟩,⟨Z720,Z1746,Z2440,Z3794⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3931⟩⟩,⟨⟨(R Z296 u66 66),(R Z1256 u17 17),(R u34 Z2131 34),(R u62 Z3194 62)⟩,⟨(R Z559 u79 79),Z1430,Z2269,Z3596⟩,⟨Z816,Z1790,(R (R Z2486 u111 111) u128 128),Z3835⟩,⟨Z1057,(R (R Z2007 u71 71) u119 119),(R (R Z2881 u55 55) u64 64),(R (R Z3963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4048,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,Z2041,Z2946⟩,⟨Z405,(R u82 Z1316 82),Z2183,Z3339⟩,⟨Z615,(R u32 Z1501 32),(R u62 Z2332 62),Z3691⟩,⟨(R Z940 u17 17),(R u98 Z1839 98),Z2652,Z3878⟩⟩,⟨⟨⟨Z185,Z4114,Z185,Z185⟩,(R u32 Z1191 32),Z2060,Z2995⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),Z2226,Z3491⟩,⟨(R Z666 u79 79),(R u32 Z1618 32),Z2364,Z3760⟩,⟨(R u18 Z971 18),(R (R Z1903 u97 97) u117 117),Z2692,Z3908⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4155,(R Z244 u71 71),(R Z244 u71 71)⟩,(R Z1230 u96 96),Z2097,Z3113⟩,⟨Z512,(R u32 Z1400 32),Z2254,Z3560⟩,⟨Z777,Z1764,Z2453,Z3803⟩,⟨Z1021,(R u98 Z1949 98),(R u62 (R u53 Z2762 53) 62),Z3938⟩⟩,⟨⟨(R u7 Z316 7),Z1265,(R u98 Z2151 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R Z564 u79 79),(R Z1443 u96 96),Z2277,Z3616⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1795 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3841⟩,⟨(R (R Z1074 u81 81) u117 117),Z2011,Z2904,(R (R Z3970 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),Z2045,(R u125 Z2957 125)⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),(R Z2196 u59 59),Z3427⟩,⟨Z628,(R u62 Z1507 62),(R u62 Z2339 62),Z3718⟩,⟨Z950,Z1852,Z2664,Z3882⟩⟩,⟨⟨⟨Z194,Z4121,Z194,Z194⟩,(R u32 Z1199 32),Z2067,(R (R Z3016 u114 114) u126 126)⟩,⟨Z486,Z1375,Z2231,Z3500⟩,⟨Z671,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2380 u126 126),Z3773⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R Z2696 u114 114),Z3916⟩⟩,⟨⟨⟨Z277,Z4165,Z277,Z277⟩,Z1235,Z2106,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z533 u15 15),(R u32 Z1407 32),Z2258,Z3575⟩,⟨Z792,(R Z1769 u33 33),(R Z2460 u64 64),Z3823⟩,⟨(R u53 Z1032 53),Z1959,(R (R (R Z2800 u114 114) u117 117) u126 126),Z3949⟩⟩,⟨⟨(R u7 Z362 7),Z1273,(R u98 Z2158 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z595,Z1464,(R Z2302 u61 61),Z3620⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨(R u18 Z1087 18),Z2017,(R (R Z2909 u119 119) u128 128),(R (R Z3977 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4034,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1113 82),Z2026,Z2922⟩,⟨Z398,(R Z1286 u81 81),Z2170,Z3323⟩,⟨Z604,(R u125 Z1480 125),(R u125 Z2319 125),Z3639⟩,⟨Z917,(R u98 Z1826 98),Z2630,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2053,Z2968⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨Z650,Z1532,(R u62 Z2345 62),Z3733⟩,⟨Z961,(R u53 Z1868 53),Z2678,Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4130,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1212,Z2083,Z3087⟩,⟨Z497,(R Z1391 u123 123),Z2241,Z3536⟩,⟨Z716,(R u98 Z1736 98),(R u63 Z2396 63),Z3789⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3928⟩⟩,⟨⟨Z289,Z1248,(R Z2115 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z548,Z1424,Z2266,Z3591⟩,⟨(R u32 Z797 32),Z1780,(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨(R Z1044 u17 17),Z1985,Z2875,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),Z2033,(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z402 u71 71),(R u18 Z1297 18),Z2177,Z3333⟩,⟨Z612,(R u125 Z1493 125),Z2329,Z3680⟩,⟨Z935,(R u98 Z1836 98),(R (R Z2645 u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨Z175,Z4110,Z175,Z175⟩,(R u32 Z1184 32),Z2057,(R u62 Z2978 62)⟩,⟨(R u65 Z447 65),Z1344,(R (R Z2222 u111 111) u123 123),Z3475⟩,⟨Z654,(R (R Z1550 u96 96) u126 126),Z2357,Z3756⟩,⟨(R Z966 u81 81),Z1887,Z2682,Z3901⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,Z2091,(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z507 u66 66),(R u32 Z1395 32),Z2250,Z3546⟩,⟨Z721,Z1751,Z2446,Z3799⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),Z2753,Z3934⟩⟩,⟨⟨(R Z298 u66 66),(R Z1259 u17 17),(R u34 Z2134 34),(R u62 Z3195 62)⟩,⟨(R Z560 u79 79),Z1436,Z2270,Z3613⟩,⟨Z818,Z1791,(R Z2487 u128 128),Z3837⟩,⟨Z1063,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2883 u55 55) u64 64),(R (R Z3964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4053,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1130,Z2042,Z2948⟩,⟨Z406,(R u82 Z1319 82),(R Z2191 u59 59),Z3341⟩,⟨Z616,(R u32 Z1502 32),Z2333,Z3697⟩,⟨(R Z941 u17 17),(R u98 Z1840 98),Z2653,Z3879⟩⟩,⟨⟨⟨Z186,Z4115,Z186,Z186⟩,Z1192,Z2063,Z3001⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),Z2228,Z3495⟩,⟨(R Z667 u79 79),(R u32 Z1620 32),Z2368,Z3762⟩,⟨(R u18 Z972 18),(R (R Z1904 u97 97) u117 117),Z2693,Z3909⟩⟩,⟨⟨⟨Z247,Z4156,Z247,Z247⟩,(R Z1232 u96 96),Z2100,Z3117⟩,⟨Z522,(R u32 Z1401 32),Z2255,Z3561⟩,⟨Z788,Z1765,(R Z2456 u64 64),Z3805⟩,⟨Z1023,(R u98 Z1950 98),(R u62 Z2767 62),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u7 Z319 7),Z1267,(R u98 Z2152 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z565,(R Z1445 u96 96),(R Z2297 u61 61),Z3617⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1796 u97 97),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3848⟩,⟨Z1076,Z2013,(R (R Z2906 u119 119) u128 128),(R (R Z3971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1156,Z2046,Z2958⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),Z2198,Z3428⟩,⟨Z637,(R u62 Z1510 62),(R u62 Z2341 62),Z3719⟩,⟨Z951,Z1854,Z2665,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4122,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u32 Z1200 32),Z2070,(R (R Z3017 u114 114) u126 126)⟩,⟨Z488,Z1381,Z2233,Z3505⟩,⟨Z694,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2385 63),Z3774⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R Z2697 u114 114),Z3918⟩⟩,⟨⟨Z281,Z1236,Z2109,(R Z3121 u123 123)⟩,⟨Z541,(R u32 Z1412 32),Z2259,Z3577⟩,⟨(R u32 Z793 32),(R Z1770 u33 33),(R Z2461 u64 64),Z3826⟩,⟨Z1037,(R u7 Z1965 7),(R (R (R Z2801 u114 114) u117 117) u126 126),Z3950⟩⟩,⟨⟨(R u7 Z363 7),Z1274,(R u98 Z2160 98),Z3317⟩,⟨Z597,(R (R Z1469 u31 31) u61 61),Z2307,Z3632⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2616 u55 55) u59 59),Z3859⟩,⟨(R u18 Z1094 18),Z2019,(R (R Z2910 u119 119) u128 128),(R (R Z3978 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4038,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1114 82),Z2028,(R (R Z2933 u59 59) u61 61)⟩,⟨Z399,(R Z1287 u81 81),Z2171,Z3325⟩,⟨Z605,(R u125 Z1482 125),(R u125 Z2321 125),Z3641⟩,⟨Z924,(R u98 Z1827 98),(R (R Z2641 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4104,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2054,Z2969⟩,⟨(R u65 Z440 65),Z1337,(R Z2218 u111 111),Z3458⟩,⟨Z651,Z1534,(R u62 Z2348 62),Z3735⟩,⟨Z962,(R Z1874 u33 33),Z2679,Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4131,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,(R Z2086 u33 33),Z3091⟩,⟨Z498,(R (R Z1392 u95 95) u123 123),Z2242,Z3538⟩,⟨Z718,(R u98 Z1739 98),(R u63 Z2399 63),Z3791⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3929⟩⟩,⟨⟨Z293,Z1251,(R Z2116 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z554,Z1428,Z2267,Z3594⟩,⟨(R Z799 u15 15),Z1781,(R (R Z2484 u111 111) u128 128),Z3832⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),Z2878,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4044,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1121 82),Z2039,(R u125 Z2943 125)⟩,⟨(R Z403 u71 71),(R u18 Z1299 18),Z2179,Z3335⟩,⟨Z613,(R Z1494 u95 95),Z2330,Z3684⟩,⟨Z936,(R u98 Z1837 98),(R (R Z2646 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨Z176,Z4111,Z176,Z176⟩,(R u32 Z1187 32),Z2058,(R Z2989 u50 50)⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),Z2223,Z3488⟩,⟨Z663,(R (R Z1552 u96 96) u126 126),Z2359,Z3758⟩,⟨(R Z967 u81 81),Z1893,Z2690,Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2093,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z509 u66 66),Z1398,Z2252,Z3553⟩,⟨Z722,Z1754,Z2448,Z3800⟩,⟨(R u82 Z1011 82),(R u98 Z1944 98),(R u62 (R u53 Z2755 53) 62),Z3936⟩⟩,⟨⟨(R Z299 u66 66),Z1262,(R u98 Z2145 98),(R u62 Z3196 62)⟩,⟨(R Z561 u79 79),Z1440,Z2273,Z3614⟩,⟨Z821,Z1792,Z2488,Z3839⟩,⟨(R (R Z1071 u81 81) u117 117),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2884 u55 55) u64 64),(R (R Z3965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1132 7),Z2043,(R u125 Z2955 125)⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),(R Z2193 u59 59),Z3384⟩,⟨Z617,(R u32 Z1503 32),(R u62 Z2335 62),Z3704⟩,⟨Z948,(R u98 Z1841 98),Z2655,Z3880⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4118,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1196 32),Z2064,Z3007⟩,⟨Z459,Z1369,Z2229,Z3496⟩,⟨(R Z668 u79 79),(R u32 Z1623 32),Z2370,Z3763⟩,⟨(R u18 Z974 18),Z1905,(R Z2694 u114 114),Z3912⟩⟩,⟨⟨⟨Z275,Z4162,Z275,Z275⟩,(R Z1233 u96 96),Z2102,(R (R Z3118 u123 123) u128 128)⟩,⟨Z528,Z1404,Z2256,Z3572⟩,⟨(R u32 Z789 32),Z1766,(R Z2458 u64 64),Z3806⟩,⟨Z1025,Z1955,(R u62 Z2768 62),Z3944⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1268,(R u98 Z2154 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z572,(R Z1446 u96 96),(R Z2299 u61 61),Z3618⟩,⟨(R (R Z828 u79 79) u96 96),Z1799,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3849⟩,⟨(R u18 Z1081 18),Z2014,(R (R Z2907 u119 119) u128 128),(R (R Z3972 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1176 u71 71) u95 95),Z2047,(R Z2962 u123 123)⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2200,Z3445⟩,⟨Z638,(R u62 (R u32 Z1513 32) 62),Z2342,Z3722⟩,⟨Z952,(R u53 Z1855 53),(R Z2670 u50 50),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4124,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 Z1202 32),Z2076,Z3071⟩,⟨Z489,(R Z1388 u95 95),Z2235,Z3517⟩,⟨Z695,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2388 63),Z3784⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R Z2699 u114 114),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨Z282,Z1239,(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨Z542,(R u32 Z1413 32),Z2261,Z3579⟩,⟨(R u32 Z794 32),Z1777,Z2472,Z3827⟩,⟨(R u53 Z1038 53),Z1969,(R (R (R Z2804 u114 114) u117 117) u126 126),Z3951⟩⟩,⟨⟨Z391,Z1277,(R u98 Z2161 98),Z3318⟩,⟨Z598,(R (R Z1470 u31 31) u61 61),(R u125 Z2308 125),Z3633⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨(R u82 Z1103 82),Z2020,(R Z2911 u128 128),(R (R Z3979 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4039,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),Z2029,(R (R Z2934 u59 59) u61 61)⟩,⟨(R Z400 u71 71),Z1288,Z2174,Z3328⟩,⟨Z606,(R u125 Z1491 125),(R u125 Z2322 125),Z3642⟩,⟨Z926,(R u98 Z1828 98),(R (R Z2642 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2055,(R u62 Z2972 62)⟩,⟨(R u65 Z443 65),Z1341,(R (R Z2219 u111 111) u123 123),Z3469⟩,⟨Z652,(R (R Z1548 u96 96) u126 126),(R u62 Z2349 62),Z3739⟩,⟨Z963,Z1880,Z2680,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4135,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,(R Z2088 u33 33),(R (R Z3092 u59 59) u64 64)⟩,⟨Z501,(R (R Z1393 u95 95) u123 123),Z2243,Z3540⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2435,Z3792⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3930⟩⟩,⟨⟨(R Z294 u66 66),Z1254,(R u34 Z2122 34),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨Z558,Z1429,Z2268,Z3595⟩,⟨Z814,Z1789,(R (R Z2485 u111 111) u128 128),Z3833⟩,⟨Z1052,(R (R Z2006 u71 71) u111 111),(R (R Z2880 u55 55) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z1126,Z2040,(R u125 Z2945 125)⟩,⟨(R Z404 u71 71),(R u18 Z1303 18),Z2181,Z3337⟩,⟨Z614,Z1500,Z2331,Z3686⟩,⟨Z937,(R u98 Z1838 98),Z2647,Z3876⟩⟩,⟨⟨⟨Z184,Z4112,Z184,Z184⟩,(R u32 Z1190 32),Z2059,Z2994⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),Z2224,Z3489⟩,⟨Z664,(R u32 Z1617 32),Z2362,Z3759⟩,⟨(R Z969 u81 81),(R (R Z1901 u97 97) u117 117),Z2691,Z3907⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1229 u96 96),Z2094,Z3111⟩,⟨(R Z510 u66 66),(R u32 Z1399 32),Z2253,Z3559⟩,⟨Z723,Z1763,Z2450,Z3801⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R u62 (R u53 Z2761 53) 62),Z3937⟩⟩,⟨⟨(R u7 Z310 7),Z1264,(R u98 Z2148 98),(R u62 Z3197 62)⟩,⟨(R Z563 u79 79),(R Z1441 u96 96),Z2276,Z3615⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1794 u97 97),(R u53 Z2499 53),Z3840⟩,⟨(R (R Z1072 u81 81) u117 117),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2898,(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u7 Z1135 7),Z2044,(R u125 Z2956 125)⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),(R Z2195 u59 59),Z3424⟩,⟨Z618,(R u62 (R u32 Z1504 32) 62),(R u62 Z2337 62),Z3716⟩,⟨Z949,Z1850,Z2656,Z3881⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4120,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1197 32),Z2065,(R (R Z3012 u114 114) u126 126)⟩,⟨Z478,Z1370,Z2230,Z3498⟩,⟨(R Z670 u79 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2376 u126 126),Z3764⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R Z2695 u114 114),Z3914⟩⟩,⟨⟨⟨Z276,Z4163,Z276,Z276⟩,(R Z1234 u96 96),Z2103,(R (R Z3119 u123 123) u128 128)⟩,⟨Z532,(R u32 Z1406 32),Z2257,Z3574⟩,⟨(R u32 Z791 32),(R Z1768 u33 33),(R Z2459 u64 64),Z3809⟩,⟨(R u53 Z1027 53),Z1958,Z2795,Z3945⟩⟩,⟨⟨Z353,Z1271,(R u98 Z2157 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z593,Z1447,(R Z2300 u61 61),Z3619⟩,⟨(R u18 Z891 18),(R u34 Z1800 34),Z2594,Z3854⟩,⟨(R u18 Z1083 18),Z2016,(R Z2908 u119 119),(R (R Z3975 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1177 u95 95) u119 119),Z2051,Z2965⟩,⟨(R u1 Z426 1),(R u82 Z1331 82),Z2205,Z3446⟩,⟨(R Z639 u15 15),(R u62 (R u32 Z1515 32) 62),(R u62 Z2343 62),Z3724⟩,⟨Z953,(R u53 Z1866 53),(R Z2671 u50 50),Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4127,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1205,Z2077,Z3085⟩,⟨Z491,(R (R Z1389 u95 95) u123 123),Z2236,Z3521⟩,⟨Z707,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2390 63),Z3786⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R u53 Z2706 53),Z3923⟩⟩,⟨⟨Z287,Z1242,(R Z2112 u97 97),(R Z3123 u128 128)⟩,⟨Z546,Z1418,Z2262,Z3582⟩,⟨Z795,Z1778,Z2476,Z3828⟩,⟨(R u53 Z1039 53),(R u7 Z1971 7),Z2859,Z3952⟩⟩,⟨⟨Z395,(R Z1282 u81 81),(R u98 Z2163 98),Z3319⟩,⟨Z599,(R (R Z1471 u31 31) u61 61),Z2309,Z3635⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨(R u82 Z1107 82),Z2021,Z2912,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
