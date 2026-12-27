import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2444573 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101167352135846) (lf 66528037642313) (lf 1245208)) (node (lf 117108257235091) (lf 7047094345) (lf 1085498367919587504) (lf 133057014022256)) (node (lf 1826967) (lf 133605092925651) (lf 25636634686) (lf 1826967)) (node (lf 11879637135) (lf 122610379350227) (lf 3375457) (lf 11879637135))) (node (node (lf 13355901063) (lf 1531963) (lf 1630362445917470794) (lf 136349911810076)) (node (lf 12282159251) (lf 58829979607051) (lf 134156727894194) (lf 12282159251)) (node (lf 1368103) (lf 14832804051) (lf 3482023) (lf 1368103)) (node (lf 16174686377) (lf 8389369941) (lf 3391851) (lf 16174686377))) (node (node (lf 11476885643) (lf 68723570860061) (lf 62129722712109) (lf 133053390143546)) (node (lf 1269787) (lf 14832738445) (lf 139104933028021) (lf 1269787)) (node (lf 11879653543) (lf 122610110882003) (lf 3522871) (lf 11879653543)) (node (lf 133603213598867) (lf 193522637176920) (lf 3375481) (lf 133603213598867))) (node (node (lf 7674638247921714299016) (lf 1679561) (lf 1135039063399170220) (lf 136353804124246)) (node (lf 14698111115) (lf 7583965261) (lf 136905573990584) (lf 14698111115)) (node (lf 12550758539) (lf 119311441764505) (lf 3490127) (lf 12550758539)) (node (lf 12685058197) (lf 1612345848116068390) (lf 3539327) (lf 12685058197)))) (node (node (node (lf 9799024774) (lf 1515577) (lf 132506789404873) (lf 128653061865496)) (node (lf 47830433718279) (lf 13490512009) (lf 1085497268139327664) (lf 138555109113976)) (node (lf 14966513807) (lf 120410953375891) (lf 8658067569) (lf 14966513807)) (node (lf 16040419495) (lf 122610245066907) (lf 3490145) (lf 16040419495))) (node (node (lf 900812294115631238) (lf 11584825526706189451290) (lf 131407546245347) (lf 117659958689846)) (node (lf 14429642887) (lf 128656552321162) (lf 2007157) (lf 14429642887)) (node (lf 11342766215) (lf 16443449557) (lf 3326231) (lf 11342766215)) (node (lf 1080961228892078224) (lf 139103053717661) (lf 3375473) (lf 1080961228892078224))) (node (node (lf 918828892453707914) (lf 139100906021045) (lf 139104396091627) (lf 1785946)) (node (lf 50031738707979) (lf 183623811153990) (lf 1135043461982617780) (lf 50031738707979)) (node (lf 12416589993) (lf 999917878962176150) (lf 3473723) (lf 12416589993)) (node (lf 1482805) (lf 1859683) (lf 3506553) (lf 1482805))) (node (node (lf 5570224147) (lf 1630279) (lf 16040943847) (lf 131956025983066)) (node (lf 8043618171440365453450) (lf 132505178546321) (lf 14020102025498824900700) (lf 8043618171440365453450)) (node (lf 1053944578930204810) (lf 136903762026649) (lf 3408215) (lf 1053944578930204810)) (node (lf 34638441930803) (lf 131407277777095) (lf 102264245534736) (lf 34638441930803)))) (node (node (node (lf 4764852231) (lf 101717107875993) (lf 136905372803273) (lf 100066027552796)) (node (lf 10256632912558071889926) (lf 15638143177) (lf 1666395641519816754) (lf 10256632912558071889926)) (node (lf 1253521) (lf 981902380739747986) (lf 1056881) (lf 1253521)) (node (lf 130853696258214) (lf 990912328639266970) (lf 3342691) (lf 130853696258214))) (node (node (lf 1812062219) (lf 103916399583387) (lf 1071986469458690250) (lf 136351656640566)) (node (lf 1253401) (lf 6241787981) (lf 13724936101522781667380) (lf 1253401)) (node (lf 12282290311) (lf 1761367) (lf 3326247) (lf 12282290311)) (node (lf 102816619602099) (lf 1135028616763637916) (lf 3482023) (lf 102816619602099))) (node (node (lf 1140973575) (lf 139100905971869) (lf 139104127639725) (lf 1982578)) (node (lf 12550643867) (lf 1712209) (lf 13872528070710125068344) (lf 12550643867)) (node (lf 8560118009301034123400) (lf 5973401685) (lf 3547567) (lf 8560118009301034123400)) (node (lf 7852204085) (lf 194621209395299) (lf 3416479) (lf 7852204085))) (node (node (lf 10403111059) (lf 5839052807) (lf 13577380161132188991568) (lf 128658296356966)) (node (lf 14832345243) (lf 1728595) (lf 139104664395965) (lf 14832345243)) (node (lf 15906218155) (lf 1794139) (lf 3539287) (lf 15906218155)) (node (lf 11437233557518980268054) (lf 1044962122311188646) (lf 128652524994576) (lf 11437233557518980268054)))) (node (node (node (lf 10134610055) (lf 136901614182553) (lf 1117020816129196200) (lf 119857237147676)) (node (lf 12282175639) (lf 7181279307) (lf 134706483716275) (lf 12282175639)) (node (lf 1417385) (lf 6241820755) (lf 3293443) (lf 1417385)) (node (lf 1450033) (lf 6241869901) (lf 3457383) (lf 1450033))) (node (node (lf 11476770955) (lf 103366643826842) (lf 1071985919098699946) (lf 119859250413626)) (node (lf 12416393353) (lf 15906480331) (lf 136905641320629) (lf 12416393353)) (node (lf 1035927981128999046) (lf 1540279456911474758) (lf 3359031) (lf 1035927981128999046)) (node (lf 133603213615283) (lf 1827031) (lf 3424627) (lf 133603213615283))) (node (node (lf 1171595) (lf 1135011022429847708) (lf 132507057627309) (lf 126458199326806)) (node (lf 120409073885339) (lf 5436416017) (lf 136905641107641) (lf 120409073885339)) (node (lf 11611234443) (lf 66526426882073) (lf 3359055) (lf 11611234443)) (node (lf 16443154611) (lf 16242262243) (lf 3408255) (lf 16443154611))) (node (node (lf 14161240211) (lf 127008023044231) (lf 132507057856721) (lf 138553901154406)) (node (lf 1269911) (lf 63228026216531) (lf 139104597278908) (lf 1269911)) (node (lf 15906349229) (lf 12765561280206010400794) (lf 3473755) (lf 15906349229)) (node (lf 101717107957911) (lf 66528037642343) (lf 138548129792016) (lf 101717107957911))))) (node (node (node (node (lf 1138823) (lf 101167352135830) (lf 66528037642281) (lf 117657945423896)) (node (lf 954862087519248530) (lf 14027399367) (lf 8892402629997261095088) (lf 136355548954736)) (node (lf 1826959) (lf 133605361361107) (lf 1958111) (lf 1826959)) (node (lf 16040468647) (lf 121510733439179) (lf 3408225) (lf 16040468647))) (node (node (lf 13356032135) (lf 11584834534455804051498) (lf 1630362445917470762) (lf 138548935098396)) (node (lf 14429642899) (lf 129207314784459) (lf 134156727763122) (lf 14429642899)) (node (lf 56628540137479) (lf 16443416787) (lf 3514795) (lf 56628540137479)) (node (lf 16174686353) (lf 8389369885) (lf 3441003) (lf 16174686353))) (node (node (lf 13624369291) (lf 68723570810909) (lf 59930564993069) (lf 136351925076026)) (node (lf 50029725442067) (lf 15906480269) (lf 1135043461982863540) (lf 50029725442067)) (node (lf 12416524455) (lf 119311441748119) (lf 3359035) (lf 12416524455)) (node (lf 837769598330101906) (lf 193522637176912) (lf 3408249) (lf 837769598330101906))) (node (node (lf 1204243) (lf 1745097) (lf 16175194347) (lf 138552827412566)) (node (lf 14698373275) (lf 7583965257) (lf 1121530463204868280) (lf 14698373275)) (node (lf 15772115115) (lf 136903762043081) (lf 3162451) (lf 15772115115)) (node (lf 16443220149) (lf 1612345298024710182) (lf 83572547584016) (lf 16443220149)))) (node (node (node (lf 1105927) (lf 66524279136281) (lf 132506789404841) (lf 131951596797976)) (node (lf 47832447000599) (lf 14564335817) (lf 1990771) (lf 47832447000599)) (node (lf 122056126677134) (lf 133605092909203) (lf 1056893) (lf 122056126677134)) (node (lf 16040419471) (lf 999920078253867210) (lf 3514795) (lf 16040419471))) (node (node (lf 900812294652502150) (lf 11584834533905444192282) (lf 131407546245323) (lf 119858981978166)) (node (lf 14429905047) (lf 128657491845258) (lf 68727597867123) (lf 14429905047)) (node (lf 15503532199) (lf 16443482325) (lf 3244315) (lf 15503532199)) (node (lf 1466419) (lf 139103053652125) (lf 3408241) (lf 1466419))) (node (node (lf 918828892453732493) (lf 103916399599773) (lf 132507057873101) (lf 1884262)) (node (lf 10404224881745549475850) (lf 183623811153934) (lf 2039929) (lf 10404224881745549475850)) (node (lf 15637815465) (lf 999917878962077846) (lf 3506491) (lf 15637815465)) (node (lf 3825639475) (lf 63229100089443) (lf 3187075) (lf 3825639475))) (node (node (lf 3422773267) (lf 5839069255) (lf 1958123) (lf 133055537627226)) (node (lf 1286173) (lf 131955422757064) (lf 14020102025498824900668) (lf 1286173)) (node (lf 4094042157) (lf 136903761928345) (lf 3424599) (lf 4094042157)) (node (lf 31339772796951) (lf 1071984270166999238) (lf 1179664) (lf 31339772796951)))) (node (node (node (lf 2617434119) (lf 136901614297257) (lf 136905372803241) (lf 102265050841116)) (node (lf 10268893331) (lf 15638012041) (lf 1666395641519685682) (lf 10268893331)) (node (lf 10537345169) (lf 1089988771796639890) (lf 3162371) (lf 10537345169)) (node (lf 130853696258190) (lf 999919527894007962) (lf 3359079) (lf 130853696258190))) (node (node (lf 5033287691) (lf 102816351084699) (lf 1071986469458690218) (lf 138550679928886)) (node (lf 12416393367) (lf 7315628109) (lf 13724936103172250435636) (lf 12416393367)) (node (lf 15503646887) (lf 48934106587207) (lf 3244331) (lf 15503646887)) (node (lf 100617462112403) (lf 1135028616360984732) (lf 3506545) (lf 100617462112403))) (node (node (lf 9731956875) (lf 139100905906333) (lf 130307900154029) (lf 2031736)) (node (lf 14698127515) (lf 663629) (lf 13872528070709319761976) (lf 14698127515)) (node (lf 1400875) (lf 5973401673) (lf 3178821) (lf 1400875)) (node (lf 12416622771) (lf 133606435250403) (lf 3441021) (lf 12416622771))) (node (node (lf 12013723795) (lf 6912794631) (lf 13577380161132188991536) (lf 131956831289446)) (node (lf 12684861581) (lf 50033618231379) (lf 139104127525053) (lf 12684861581)) (node (lf 12685025453) (lf 51133398278219) (lf 3359067) (lf 12685025453)) (node (lf 11437260579666835849238) (lf 1071984270166769830) (lf 131951059927056) (lf 11437260579666835849238)))) (node (node (node (lf 11208351879) (lf 833265998702641304) (lf 1117024664621220008) (lf 126454307012636)) (node (lf 14429659287) (lf 7181393995) (lf 134706483585203) (lf 14429659287)) (node (lf 1482921) (lf 7852433491) (lf 3326211) (lf 1482921)) (node (lf 11879686289) (lf 8389369947) (lf 3506535) (lf 11879686289))) (node (node (lf 10403045515) (lf 103366643761306) (lf 1941613) (lf 126456320278586)) (node (lf 14564139161) (lf 14832771277) (lf 139104664576213) (lf 14564139161)) (node (lf 1384489) (lf 1540279456911474710) (lf 3408183) (lf 1384489)) (node (lf 102816619585683) (lf 6241853521) (lf 3506547) (lf 102816619585683))) (node (node (lf 1171591) (lf 1135011022027194524) (lf 139104127393965) (lf 128657222615126)) (node (lf 12550627475) (lf 925777) (lf 136904835801273) (lf 12550627475)) (node (lf 15772000427) (lf 8120901717) (lf 3408207) (lf 15772000427)) (node (lf 12685090997) (lf 1892455) (lf 3441023) (lf 12685090997))) (node (node (lf 14161436819) (lf 117661167575174) (lf 132507057856689) (lf 131957099724906)) (node (lf 1269903) (lf 50033618214931) (lf 139104060407996) (lf 1269903)) (node (lf 11879669927) (lf 1558296054712647706) (lf 3490139) (lf 11879669927)) (node (lf 101717107859607) (lf 62129454243913) (lf 85772107743256) (lf 101717107859607))))) (node (node (node (node (lf 1204359) (lf 101167352037526) (lf 13282196226605859799080) (lf 119856968712216)) (node (lf 1237015) (lf 14564270279) (lf 1085498367919390896) (lf 138554572243056)) (node (lf 14966546583) (lf 133604958691475) (lf 1949918) (lf 14966546583)) (node (lf 16040468623) (lf 121510733439131) (lf 3440993) (lf 16040468623))) (node (node (lf 7305658333200028598407) (lf 11584834534455804051482) (lf 1630362445917274154) (lf 102266795671606)) (node (lf 118209782145171) (lf 129207314768011) (lf 1099011914909499570) (lf 118209782145171)) (node (lf 1324087979945549830) (lf 14295916693) (lf 3547567) (lf 1324087979945549830)) (node (lf 132503030833297) (lf 139103053766869) (lf 3457387) (lf 132503030833297))) (node (node (lf 13624500363) (lf 68723570745373) (lf 68727060930637) (lf 138550948364346)) (node (lf 50031738724379) (lf 8707854109071898132620) (lf 1117027414004367540) (lf 50031738724379)) (node (lf 11342766217) (lf 122610110881943) (lf 3391803) (lf 11342766217)) (node (lf 1089971177462849682) (lf 193522637144144) (lf 3424633) (lf 1089971177462849682))) (node (node (lf 1812127763) (lf 1745101) (lf 16175194343) (lf 126458467762266)) (node (lf 120409073868947) (lf 7583965201) (lf 136904768684216) (lf 120409073868947)) (node (lf 15771984011) (lf 119311441666201) (lf 3342675) (lf 15771984011)) (node (lf 9002857885867424759956) (lf 128108608643271) (lf 85771570872336) (lf 9002857885867424759956)))) (node (node (node (lf 1543626759) (lf 101717107974297) (lf 136904835915977) (lf 136349643374616)) (node (lf 47832446984211) (lf 15638077641) (lf 64329148555347) (lf 47832446984211)) (node (lf 1286297) (lf 133605361344659) (lf 8658034801) (lf 1286297)) (node (lf 16040386703) (lf 999920078253867162) (lf 3162467) (lf 16040386703))) (node (node (lf 900812294652559497) (lf 103916399648939) (lf 131407546245291) (lf 126456051843126)) (node (lf 118209782145159) (lf 6241755211) (lf 66528306159701) (lf 118209782145159)) (node (lf 100616656707719) (lf 14832803989) (lf 3178789) (lf 100616656707719)) (node (lf 63225878470707) (lf 995415378645057692) (lf 3441009) (lf 63225878470707))) (node (node (lf 1171471) (lf 139100906021037) (lf 132507057873069) (lf 1917034)) (node (lf 10537361555) (lf 183623811121166) (lf 13872528070710125199448) (lf 10537361555)) (node (lf 12416524425) (lf 999917328870719638) (lf 3522875) (lf 12416524425)) (node (lf 7852171315) (lf 194620672491619) (lf 3375485) (lf 7852171315))) (node (node (lf 5570256915) (lf 6912811079) (lf 1958119) (lf 136354072559706)) (node (lf 10537361549) (lf 114912656949392) (lf 14020102025498824769596) (lf 10537361549)) (node (lf 11879686315) (lf 977398781112287384) (lf 3473751) (lf 11879686315)) (node (lf 11437260579666835947558) (lf 1071984270166999206) (lf 119856431841296) (lf 11437260579666835947558)))) (node (node (node (lf 11208302727) (lf 136901614297241) (lf 136904835670185) (lf 1277980)) (node (lf 100615582834835) (lf 1663051) (lf 1666395090623021106) (lf 100615582834835)) (node (lf 10470228112) (lf 1089990970819895442) (lf 3187075) (lf 10470228112)) (node (lf 130853696225422) (lf 1810525) (lf 3408231) (lf 130853696225422))) (node (node (lf 2885902347) (lf 846779546229620890) (lf 1071986469458493610) (lf 1523770)) (node (lf 14563877015) (lf 14027432139) (lf 139104933028083) (lf 14563877015)) (node (lf 15503515783) (lf 48934106488855) (lf 3162419) (lf 15503515783)) (node (lf 133602945179827) (lf 14967070935) (lf 3359091) (lf 133602945179827))) (node (node (lf 9731956871) (lf 851282596235411612) (lf 139104396091597) (lf 2064508)) (node (lf 102814874558611) (lf 5436448785) (lf 136905641238745) (lf 102814874558611)) (node (lf 1342104577746755594) (lf 8120901719) (lf 3293509) (lf 1342104577746755594)) (node (lf 12685058227) (lf 15705358563) (lf 3359103) (lf 12685058227))) (node (node (lf 14161207443) (lf 127008023060679) (lf 13577380161132188794928) (lf 133056342933606)) (node (lf 14832345229) (lf 63227757764691) (lf 139104597410012) (lf 14832345229)) (node (lf 11879686285) (lf 50033349713947) (lf 3391835) (lf 11879686285)) (node (lf 11437260579116744491030) (lf 1071983720075411622) (lf 133050571571216) (lf 11437260579116744491030)))) (node (node (node (lf 13355835527) (lf 1116994424628740264) (lf 1925227) (lf 128653330300956)) (node (lf 100615582834823) (lf 6107521035) (lf 133605898215603) (lf 100615582834823)) (node (lf 1482925) (lf 7852499029) (lf 3350935) (lf 1482925)) (node (lf 16174686381) (lf 6241869853) (lf 3309929) (lf 16174686381))) (node (node (lf 11476787339) (lf 102816283967642) (lf 68727060930667) (lf 128655343566906)) (node (lf 119309428007049) (lf 15906513101) (lf 139104664576181) (lf 119309428007049)) (node (lf 7046766631) (lf 1540279456911376406) (lf 3424567) (lf 7046766631)) (node (lf 133603213631667) (lf 1585337443753328720) (lf 3309941) (lf 133603213631667))) (node (node (lf 1187857) (lf 4228341815) (lf 1080994218401956012) (lf 131955757547606)) (node (lf 14698111123) (lf 663569) (lf 136905574121688) (lf 14698111123)) (node (lf 102815948431499) (lf 8120901657) (lf 3440975) (lf 102815948431499)) (node (lf 12416622741) (lf 1612345848116297798) (lf 3473791) (lf 12416622741))) (node (node (lf 7748434236364146507923) (lf 126457260597382) (lf 132506789224625) (lf 136355146301546)) (node (lf 1826971) (lf 63228026183699) (lf 1139544861982818492) (lf 1826971)) (node (lf 11879669903) (lf 1558296054712582170) (lf 3539291) (lf 11879669903)) (node (lf 100617327796375) (lf 62129454243881) (lf 100065759117336) (lf 100617327796375))))) (node (node (node (node (lf 1204363) (lf 100617260679318) (lf 136905372803303) (lf 126454038577176)) (node (lf 47830433718291) (lf 15638012103) (lf 1085498367650955440) (lf 136355683172466)) (node (lf 14966546575) (lf 133605361377491) (lf 8658067577) (lf 14966546575)) (node (lf 11476983951) (lf 122610245066955) (lf 3473761) (lf 11476983951))) (node (node (lf 92918464454791) (lf 11584834534455803985946) (lf 1630361895557480490) (lf 1490998)) (node (lf 12282159239) (lf 119860459298954) (lf 133605831098546) (lf 12282159239)) (node (lf 12282306727) (lf 14832836821) (lf 3383707) (lf 12282306727)) (node (lf 132503030800529) (lf 139103053766861) (lf 3506539) (lf 132503030800529))) (node (node (lf 7453250302387237781643) (lf 103916399665309) (lf 68727060930605) (lf 1753174)) (node (lf 50031738707987) (lf 5033746447) (lf 1135041812513849524) (lf 50031738707987)) (node (lf 15637749927) (lf 999917878962176198) (lf 3440955) (lf 15637749927)) (node (lf 1089973376486105234) (lf 1585337443753328720) (lf 3449251) (lf 1089973376486105234))) (node (node (lf 3422740499) (lf 14228750536) (lf 1974511) (lf 128657491050586)) (node (lf 120409073868939) (lf 132505178579089) (lf 2072701) (lf 120409073868939)) (node (lf 129205167022219) (lf 136903762043033) (lf 3359063) (lf 129205167022219)) (node (lf 1499191) (lf 128108608643239) (lf 100065222246416) (lf 1499191)))) (node (node (node (lf 2617368583) (lf 136901614297269) (lf 136904835915945) (lf 138548666662936)) (node (lf 47832446984199) (lf 14027399305) (lf 1666395641519816786) (lf 47832446984199)) (node (lf 1286289) (lf 1089990970954121427) (lf 1056889) (lf 1286289)) (node (lf 96768433111182) (lf 999920078253801626) (lf 3309923) (lf 96768433111182))) (node (node (lf 1138699) (lf 103916399648923) (lf 130307900334251) (lf 128655075131446)) (node (lf 7896026202252887867526) (lf 7315497035) (lf 68727597867093) (lf 7896026202252887867526)) (node (lf 127005875314855) (lf 16443416725) (lf 3326245) (lf 127005875314855)) (node (lf 11289668611578937106450) (lf 1135028616763703452) (lf 3457393) (lf 11289668611578937106450))) (node (node (lf 1140973579) (lf 139100906021021) (lf 139104127639757) (lf 1966192)) (node (lf 10537361547) (lf 183623408467982) (lf 13872528070710125199416) (lf 10537361547)) (node (lf 15637881001) (lf 1777753) (lf 3350935) (lf 15637881001)) (node (lf 4094107701) (lf 194621209362531) (lf 3391869) (lf 4094107701))) (node (node (lf 12013707411) (lf 6912925767) (lf 1974385) (lf 138553095848026)) (node (lf 12684861595) (lf 131955422724240) (lf 14020102025498287898684) (lf 12684861595)) (node (lf 12684992683) (lf 1117012018828214424) (lf 3490135) (lf 12684992683)) (node (lf 11437260579666835947542) (lf 8781695141208057757862) (lf 126453501706256) (lf 11437260579666835947542)))) (node (node (node (lf 13355786375) (lf 136901614280857) (lf 1080992019110232232) (lf 117658213859356)) (node (lf 10268893319) (lf 6107537483) (lf 134706483716307) (lf 10268893319)) (node (lf 160532187676712) (lf 1089990970954113170) (lf 3227907) (lf 160532187676712)) (node (lf 130853293572238) (lf 6241869909) (lf 3424615) (lf 130853293572238))) (node (node (lf 10403029131) (lf 103366643826858) (lf 1062978719843958954) (lf 117660227125306)) (node (lf 12416393365) (lf 14832738507) (lf 136905641320661) (lf 12416393365)) (node (lf 127005875298439) (lf 47834326425623) (lf 3309875) (lf 127005875298439)) (node (lf 102816485367955) (lf 1827035) (lf 3391859) (lf 102816485367955))) (node (node (lf 1187983) (lf 1135011022429913244) (lf 139104396091565) (lf 119861129461846)) (node (lf 102814874558603) (lf 663625) (lf 136905641238713) (lf 102814874558603)) (node (lf 12550774955) (lf 5973401625) (lf 3342661) (lf 12550774955)) (node (lf 12148170901) (lf 16242229475) (lf 3383707) (lf 12148170901))) (node (node (lf 12013756563) (lf 118210990497927) (lf 13577380161131920359472) (lf 136354877866086)) (node (lf 14832607389) (lf 63227623530515) (lf 139104597409980) (lf 14832607389)) (node (lf 15906250925) (lf 1558296054712647754) (lf 3440987) (lf 15906250925)) (node (lf 101717107957927) (lf 1908841) (lf 136349106503696) (lf 101717107957927)))) (node (node (node (lf 11208417415) (lf 1116994424494424216) (lf 59930564976683) (lf 131951865233436)) (node (lf 118209782161559) (lf 7181262859) (lf 134156727894226) (lf 118209782161559)) (node (lf 12081004712) (lf 14564368595) (lf 3449251) (lf 12081004712)) (node (lf 11879653521) (lf 68725718605853) (lf 3359083) (lf 11879653521))) (node (node (lf 13624270987) (lf 1548349) (lf 62129722712141) (lf 131953878499386)) (node (lf 7969822186296669536392) (lf 15906611405) (lf 139104933028053) (lf 7969822186296669536392)) (node (lf 3825606697) (lf 1540278906820018198) (lf 3506487) (lf 3825606697)) (node (lf 133602945163411) (lf 193520221225040) (lf 3252619) (lf 133602945163411))) (node (node (lf 11879456909) (lf 178126521466952) (lf 1135037413930401964) (lf 133055269191766)) (node (lf 12550627467) (lf 7583965201) (lf 136905574121656) (lf 12550627467)) (node (lf 129205167038635) (lf 136903762043093) (lf 3457359) (lf 129205167038635)) (node (lf 16443187381) (lf 1612345848116297766) (lf 3506559) (lf 16443187381))) (node (node (lf 99516071190675) (lf 5973352521) (lf 1085498367919587536) (lf 138554169589866)) (node (lf 1237135) (lf 12470512453668838203410) (lf 1056831) (lf 1237135)) (node (lf 16040468651) (lf 1558295504352788506) (lf 3318163) (lf 16040468651)) (node (lf 828762948696850582) (lf 66527500755017) (lf 102264782405656) (lf 828762948696850582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb22345c307068d 0xa2c133468d85b6 0x1a462eb85928d1f 0x1a4e341835d0c15) (w 0x16b234ac5c70b89 0x11dc34bc5c50b8e 0x1a6e1e983ea8d33 0x16121b2c36504cd)) (q (w 0x1a7e2e2869d8b8e 0x1a8e26886a1878a 0x1402352c3f90999 0x1602353c5270baa) (w 0x175c2ea46a98bae 0x1ab628085810d57 0x175c2a146af878a 0x19cc17285ee8a87))) (q (q (w 0x166629085988d63 0x50c10146b387c6 0x1aac2e046b5840e 0x16a235bc5010d57) (w 0x1aee2ea86b98bae 0x1342162c2c504cd 0x148c2e446bd8d3e 0x1b060b181968d7f)) (q (w 0x81234cc6990d49 0x1402361c09d0262 0x14942f046c58bbe 0xb941e246c78a02) (w 0x1b2e1aa86ae8d93 0x180c1ce810d0c2d 0xf0c1aa835d0cae 0x70400446cd878a)))) (q (q (q (w 0x14d62e585348d9f 0x1322368c0ab0215 0x5401546d383be 0x11c435c8592802b) (w 0x141c21e83f907c2 0x1b5e01f84348dab 0x13da36cc1d30385 0x11fa36dc16f02e2)) (q (w 0x4cc1f646dd8892 0x1b8625a84a28dbf 0x1b8e32a824f0c69 0x1b962e785d10b05) (w 0x157a373c58b0b11 0x162c2b046e98b62 0x14f628f853c8ac3 0x16042b9c5d70ae5))) (q (q (w 0x1bb62e885448dd7 0x155a377c5730b99 0x1bc6297825f0a3a 0x15022edc5db0a01) (w 0xd841b246c78d8e 0xd96099819086c3 0x1bce06e80e10011 0x134229cc5d70a71)) (q (w 0x148c29f46bf8d7e 0x1bd62e3856a8a7f 0x170437bc5d70acd 0x1afe35f856e8df3) (w 0x81a37dc6f50ab9 0xe9c13346fd8266 0x18a41aa86308dff 0x1c0637b85808c63))))) (q (q (q (q (w 0x47a381c5d10b9d 0x52c26f4705828e 0x2407086488e0f 0x1c26178807906f6) (w 0x148e29185890785 0x14ba385c55304bd 0xcf228ec1170a3a 0x12d4270452f8ace)) (q (w 0x139425c87048e1b 0x38c085470589c2 0x1c4618483488e1f 0x37c389c0db0011) (w 0x1c5e0b181908e2b 0x42a38cc0b30215 0x1c7606f871b80b2 0xf1a38fc1630869))) (q (q (w 0x12d425043c78dca 0x1c8e1e984328e43 0x1604392c5d70ab1 0x15d2394c2cd0e4f) (w 0x1cae2b485758ba2 0x101c342472d86f6 0x12d426e472f8cf2 0x1cce28786528e63)) (q (w 0xcf41f085990ad9 0x1cde2e3855c8e6b 0x1ce6099846d07e5 0x199239dc133032d) (w 0x194239ec67505f2 0xf8239fc64905f2 0x75c041474187f2 0x1d0e0b081928107)))) (q (q (q (w 0x1214240828d0831 0x177e2c585de8e8b 0x2543a3c1bb0405 0xa2c14884868e93) (w 0x148629085ae8e97 0x1d360b781790869 0x134a3a7c5d70b3d 0x171c2dc46978d2e)) (q (w 0x16d62eb85b48b73 0x8723a8c1db04b5 0x14ea3a9c119023a 0x134a29dc5b70ba2) (w 0x147c2e947558b82 0x2228fc5c509da 0x174e05485c58146 0x1d5e0e981db0471))) (q (q (w 0x13a42e1c7030b85 0x172c2894759899e 0x1d7625684d08eb7 0xf8a3afc5d10b6d) (w 0x17442ca47618242 0x6ac0ff45b78b6e 0x145428980008ec7 0x145605080088a27)) (q (w 0x167c2124765814e 0x5b40b445278a4e 0x1d9e071838c8b3f 0x42a292c5250a99) (w 0x150c2e6454d810a 0x10402184388ed3 0xf401f84388ed7 0x1dbe22484328edb)))))) (q (q (q (q (q (w 0x13d235cc6b90ab1 0xb9423b47718952 0x1a5e34b84768ee7 0x1bfa3bac44909e9) (w 0xca426243a5874a 0x1dde1c2823a8dff 0x16923bcc0e50719 0x78c27a477b8b62)) (q (w 0x5cc0c9477d89f6 0x5040c9477f82de 0x1e0e0d682248f03 0x13ea2d0c5d10b41) (w 0x102423f47858876 0x1e2619584fa8f0f 0x158e2a985cb0ac5 0x19523c5c43d09dd))) (q (q (w 0x82c329478d887a 0x1e4618383928f1f 0x165a3c9c43d08e9 0x90430a45c78b8e) (w 0x7c011834c8f2b 0x1e6619382668f2f 0xe323cdc3cb0d65 0x374085479d856e)) (q (w 0x1e8608e81a88f3f 0x11fc242814b0831 0x1e960b982548f47 0x82410582050c4d) (w 0x1ea608c821e8f4f 0x99a3d5c4350c99 0x8e431a47ad8642 0x1ec621e864e8f5f)))) (q (q (q (w 0x1ece32583cb0c99 0x13723dac4e10ca5 0x86a3dbc3f70952 0x53c20b47b983a6) (w 0x65a3ddc4dd09c2 0x1dec21247bd82ca 0x43ad85528f7f 0x11ac1ea455384be)) (q (w 0x78c264475b88da 0x6f410344f189e2 0x1f0e1fb84de8f83 0x45a3e2c1bd0479) (w 0xca427a46f18de2 0x1f2625a84f48f8f 0x9ea3e5c50b0ca9 0x9941d847cd850a))) (q (q (w 0x162c2d943af875e 0x1f3e195849e8763 0x13723e8c303071a 0x13823e9c41506c6) (w 0x1c8a3eac4dd029e 0x2b4004472388d2 0x1e763ce83928faf 0x80a3ecc1bd094d)) (q (w 0x1aac26847db8366 0x1f7625586ab8a02 0x1762356c6ad0781 0x14041bb87df8aea) (w 0x1f8e285839b0fc3 0x1f9614b829d0aa5 0x1f9e146828307e5 0x1fa60ec849b0989))))) (q (q (q (q (w 0xee431582f90c51 0x10f42104629876e 0x5c144802a8fd7 0x101c2434017829a) (w 0xcf438083c48057 0xbec17985528fdb 0x1fc61fe81248fdf 0x15e23f9c3f7090d)) (q (w 0x109c1bb85a50b62 0x78c11b45a58536 0x1a8426947f583b2 0xdf23fbc3f906ba) (w 0x1e040cb47f98736 0xdec37583c08f03 0x123c2c585ba8ff7 0x113c21847fd8af6))) (q (q (w 0xec61d885888fff 0xf0a400c1bd0941 0x1b1c0f7480385b6 0xf1439382c88d8f) (w 0x14fe29f856e900b 0x16c42eec5dd0a01 0x201e167855f8abe 0x15ae2b5869d0781)) (q (w 0xf0234ec2db08e1 0xf441ee480986ba 0x177c2b7480b8b1e 0x9bc19e85df8a02) (w 0x203e2ec8500901b 0x14ba408c3a30d59 0x844102452f8bae 0xe6c3564813825a)))) (q (q (q (w 0x173c2e885d8902b 0x155c12f45d98a02 0x17442c183c08aaf 0x1aa41de45cf8b9e) (w 0x162c2b748178baa 0x8ac29285e08adf 0x9f41a3422b8a02 0x206e2e684e89033)) (q (w 0x1b1a2a0c5510a81 0xd222a8c08b0416 0x138240ec3470042 0x1ae4238481f842a) (w 0x2062410c2db0d1a 0x84c2724819903a 0x1ade35b86a49047 0x1eea412c6eb0785))) (q (q (w 0x161c1e148278646 0xce22d7c5af0b62 0x1aec28045b184de 0x20a623185048d77) (w 0xcea415c1490409 0x80a416c5850dea 0x4bc1f6482f80ea 0x12e40da84a09063)) (q (w 0x20d623485049067 0x9ea41bc217023d 0x20e61f583ed0046 0x15162a285d1101d) (w 0xf0a2e8c40709b9 0x14042ea85d70b02 0xfec2bf880a8bab 0x3400087ef0a32))))))) (q (q (q (q (q (q (w 0xce419e829d05f6 0x15642b3868d059a 0x16042c585d70b36 0xb6c13783bd0b12) (w 0x15660a3841687f7 0x6d4251456789ca 0x1c041de45898972 0x155412f45d7867a)) (q (w 0x1a7e34f84cc8aab 0xf741f1813d0809 0x101640b8500827b 0x1c9e16587270785) (w 0xbce17d82f30fc9 0x97a405c3b70a09 0x1ca41e2425f8ac6 0x15ee2c5857a8ac7))) (q (q (w 0xa9a2c5c0e70725 0x1ca62198431008a 0x165a2a2c5450449 0x1aa42c945978e6e) (w 0x14043ef837a8b27 0x1cde13782c88d53 0x11fa3efc26f0d19 0x9a41664817880e)) (q (w 0x560a280149077 0x1e42041c06f0105 0xcac2784791876a 0x1a9628686a489e3) (w 0x204a3dec0590f79 0x14443644813813a 0x20f61db810a8d93 0x1fda410c5111041)))) (q (q (q (w 0x146400047f78a1e 0x146e28d80008a33 0x45a000c5170001 0x178428041178a5a) (w 0x145e2e5858c8a03 0x1462000c5bf0001 0x15fc2aa45198afe 0x14a62a785288a5b)) (q (w 0x146a298c54f0a61 0xc8c3f4451b8a9e 0x155623587bc8a9f 0x20522bfc50f0d99) (w 0x304384458d8a16 0x172e14d87368b7f 0x121a2f0c5750ab5 0x117c0bb81190832))) (q (q (w 0x7e436c46cd8f46 0x1cde3b484ea8e13 0x127c188807b0941 0x1ef614d837e8ed3) (w 0x1f823f4c575101d 0xafc24247e18536 0x9fe13f86f0902b 0xcea35dc6bb08e9)) (q (w 0xb3a41fc4d10df2 0x11543d148418df6 0x1f3e19087ce8f47 0x210e2508323094d) (w 0x1412422c72b06fd 0x5dc22f484788ca 0x1172424c47f090e 0x8e2425c4f902f2))))) (q (q (q (q (w 0x1bbc1be484d81a2 0xe7c06284ef109f 0x12dc2e848518482 0x215603a831090a7) (w 0x6ac42bc2f10945 0x216e060837e90b3 0x21760df80a10405 0x1aea428c29b10a1)) (q (w 0x16e42ae46bb887a 0x9cc166485f891e 0x17841bb427380a2 0x16ec2bd837a90c3) (w 0x20fe045883e90c7 0x1182432c44d0909 0x22c19d486782e2 0x21ae00d800890d3))) (q (q (w 0x1342105c20b107d 0x9ac3f2451f8a3e 0x15b2436c271107f 0xf2c19c84210ef6) (w 0x21be17c829b04de 0x1bc2438c23f09d9 0x13d2222c447088a 0x1bc625f84479096)) (q (w 0x20e2425c4bf09e9 0x78c27d4873880e 0x1ff63fe837690eb 0xf1243bc2b70861) (w 0xee428248798dce 0x101616d840490f7 0x21f61dc809b0691 0x21fe1d483ab04cd)))) (q (q (q (w 0x1f1a440c29b1009 0x69408f47c7864e 0x13a2442c1a71107 0x10f427448878e06) (w 0x9a417883469113 0xc52445c68d06ee 0x22361a5834700ea 0x9d4232840907d5)) (q (w 0x224613a83ea911f 0x1202449c09b0695 0x1a6a44ac485051a 0x34167469b88d2) (w 0x10c244bc271067a 0x744258489987a6 0xc0424f489b89a6 0x226c266489d8976))) (q (q (w 0x227e25e84a09137 0x228615882ad0591 0xb24019800d0a35 0x1a417f400d859a) (w 0x211a019c339067a 0x342b2451b876e 0xce419e806905fe 0xce12f803280d3)) (q (w 0x1aba0f5c1eb035d 0xa8c218425f85b6 0xed428242ff8896 0x228e16d83c48acb) (w 0x108236ec4630db9 0xd1a156c2b3055a 0x173c27642b384ea 0x222625588888b9f)))))) (q (q (q (q (q (w 0x22961fa828707d9 0x1a92416c82d0781 0x1a5403483390636 0x16042c287250dee) (w 0x229e13782db077a 0xf4c44c82b70e51 0x9e613c834a9133 0x8ec454c1d50389)) (q (w 0xa4436e48ab847a 0x35c11d48ad8516 0xe3c03c8312915f 0x10c40af84609163) (w 0xaa41c748b38872 0x22de0de8200916b 0x20d245cc24d023d 0xafc43348bb876e))) (q (q (w 0x9e2433c4310872 0x1ae423a42798152 0x1b9637284ee917b 0x22fe1d182410786) (w 0x71a460c45509e9 0x230e103820503a6 0x1382462c0a7026e 0x232610488c7869e)) (q (w 0x42c1a5804d1075 0x232e20882669077 0xd7e1b1835f04cd 0x20e2448c40d1121) (w 0x99a466c3eb050a 0x1a3a1b4c36b06d2 0xe2a1b5c3270576 0x76c08f468f9162)))) (q (q (q (w 0x1d8e10487629163 0x233e260820f09bd 0x13e23ffc2a30ffd 0x712468c4c10492) (w 0x234e11b823b00ee 0x123a46ac46907ad 0xf2c46bc5db0b72 0x236e0dd820691b3)) (q (w 0x1edc23848dd814a 0x1c0c2c3852109d2 0x83c27047b78b06 0x114412984fa91bf) (w 0x238e109811e91c3 0xf0a411c40f1045 0x1bac1be47b78f6e 0xb4424348e58782))) (q (q (w 0x23a604687e491cf 0x177c475c2f90b61 0x23b616884848bbf 0x8da46fc4b911bd) (w 0x13e2477c1bd02be 0x15cc44548f182f2 0xae41c5488b8e4a 0xe9c3e4438b857e)) (q (w 0xed41c5835e91e7 0x21e42d948f5860e 0x23de0de823890f3 0x128a47cc3411051) (w 0x23ca47dc4b90372 0xeb2479c35f11ea 0x12d43e484f7049e 0x23f622b84f691eb))))) (q (q (q (q (w 0x22461e984691121 0x99a47fc14b082d 0x69424249018896 0xd5c4344903889a) (w 0x1bc6378826690d3 0x212e1d2884b04cd 0x13b2482c3b108e9 0xbc41a649078956)) (q (w 0x242e13183ac9213 0x1e62486c26907b9 0x2941a4490f856e 0x12dc24f49118616) (w 0x21c248ac3011227 0xc2c1a448718952 0x1ae0358512922f 0x112445687c704cd))) (q (q (w 0x24660e0823c915b 0xcf23d6c2b70f59 0x21c4251491b84d2 0x14b42de48718472) (w 0x21e643c8470923b 0x1aa48fc3550789 0xc7c18a406b8062 0x1a7e34f83c49243)) (q (w 0x1b241d8c3b108ed 0xbe419d492385ca 0xd861b08892924b 0x8e2449c2f90671) (w 0xbe410549278d9e 0x1304270420b8956 0x24ae26084f89253 0x24b627a836b09b9)))) (q (q (q (w 0x218614d88610b95 0x24be13382bf08fd 0x13da498c5190b79 0xb9445f493382ee) (w 0xe8c37283c0917f 0x24d619484c68dcb 0x241617289050d91 0x71a49bc1e309bd)) (q (w 0x24e610082050142 0xf122e7c3a30b9d 0x1a621d8c3f90762 0x7a40d7469987f2) (w 0xf34247849105ee 0x147408b85910a6a 0x9042018401088a 0x133435282450486))) (q (q (w 0x13b444484e909a2 0x16042da84ff0956 0x161434a85830e06 0x6be062837a822f) (w 0x7a600f80750011 0x8f2121c1610475 0x904277424582c6 0xf3614d837c85ef)) (q (w 0x8f2200c2dd0785 0x1bac1bc440382ce 0x75411e43798786 0xe743fd44458476) (w 0xca418f849e899b 0x222602a81948a6b 0x8ea49dc1a30325 0xf4c29a493d82c6)))))))) (q (q (q (q (q (q (q (w 0xf9c23e8194927f 0x250e0ce81929283 0x251606e80930215 0x13e24a3c31f0621) (w 0xbe4396494983aa 0x167c0cb472d9126 0x68c0ca459f832a 0x253609583ec9297)) (q (w 0x1e741c981630551 0x21524a7c075047a 0xa6c2134855863e 0x254e16e880492a3) (w 0x1bae1e086eb06ed 0x2106137884111d5 0x211617c884511d5 0x1cae1bf872b0671))) (q (q (w 0x10e421982b9054d 0x226e48e889a92ab 0x1bdc39285cb00d1 0x24760e0823880d3) (w 0x99a4abc1470271 0x12e425049598522 0x4ac0c8495b8372 0x8ec03b823692bb)) (q (w 0x25860b9848492bf 0xe341d382a90725 0x2f40a6802c92c7 0xb941e3878a805b) (w 0xf8c2db848e817b 0x16de0ec81c4878f 0x7a61a381e90695 0x1d124b2c3270719)))) (q (q (q (w 0xbb24b3c119033a 0x25941334969856a 0x28c3cf49658f3a 0x25ae0ea825a8f3f) (w 0x7f411e496d82e6 0x25c6490834a92df 0x70a4b9c0730011 0x25d6253849f03b2)) (q (w 0xd244bbc28504f9 0xc1c2534979869a 0x127c0ec84a692f7 0x70c253497d860e) (w 0x22aa4bec30712fa 0x3d4025497f82c2 0x3d609982048097 0xeb24c0c29107e5))) (q (q (w 0x260e27c84f7057e 0x124a4c2c4a1045e 0x6b40f649878ebe 0xa44143834a83db) (w 0x109c2d085949313 0x744bb459587c6 0x11824c5c34d0692 0x741fa498d82f2)) (q (w 0x9d44b2498f8036 0x42a4b2c34d0692 0xe3a4c8c0dd00ea 0x162e2c583130642) (w 0x264e0018007015d 0x81410080a712e5 0x170e2e184ea932b 0x147e255835d0a3d))))) (q (q (q (q (w 0x257a3f9c2d10fe5 0x116c27d499782a6 0x24063a589009333 0x12424cdc43d09d5) (w 0x12d4400499d8796 0x267e208847e9003 0x256636c895909bd 0x75421b822d0385)) (q (w 0x113c27a84f7056e 0xe0c11684369343 0x1dda1c1c4f509ee 0x140c1c7477789e6) (w 0xe1c28249a38872 0x8bc4d1442b8856 0x13e2117c77709f2 0x10b411685050702))) (q (q (w 0x1b641c1842b045e 0xd7c148876909be 0x127c03d89a104ce 0x8be29a84b50942) (w 0x47c228824d09ed 0x13843ea86d903a6 0x128424f807b045e 0xae421c422f896a)) (q (w 0xedc3b442b98866 0x9bc16643838682 0x46c0b181c2885b 0x127c03d8291082e) (w 0xb6c43c41c38942 0x163432447778a22 0x99c23582b890f3 0x70e0e185350522)))) (q (q (q (w 0x47c229815f086d 0x984151836d0432 0x11ac28249a183a6 0x22ca4d2c3871347) (w 0xc1c4d089a508d6 0x137c36c8535045e 0x128424f807b0386 0x22ce28888a28387)) (q (w 0x70c3b483411345 0x20d20e1c535093e 0x70c29a849f0706 0xe0e0a484de8387) (w 0x47c13384150e96 0x256421c895b02be 0xd043b482ff070e 0x14d40e1882908c6))) (q (q (w 0x70e250849f00f6 0xd06231844d0865 0x256611d8043054d 0xc0c21981790872) (w 0x47c0af82b904ce 0x138436c87d503a6 0x127c0e184a100f6 0x127c21587688607)) (q (w 0x10ac18389588857 0x10cc0bc830304c6 0x1b640af82b90872 0x1f5427081d3023e) (w 0x128424f807b0386 0xc0e04d821a8387 0x1a72215c2db0595 0x38c11d469d8a22)))))) (q (q (q (q (q (w 0x70e23581c292b3 0xae4219898d0475 0x10ec45e868c931b 0x144421c8433052a) (w 0x20941be48bd85b6 0x8e2412c4ff073a 0x1f640de82f110b6 0x2686071823c90b7)) (q (w 0x64c0c7846d0271 0x17862f082ca934b 0x21aa4d3c3550ff5 0x21ae0c981910076) (w 0x8ea4d4c29b1049 0x257c43549ab81be 0x26be0ab89ad8476 0x26c61c283210629))) (q (q (w 0x13fc14d884f0f15 0x13fc2e184ce8f17 0x213e0ab811e8b87 0x26ce233819d10d5) (w 0x26d6098809d040d 0x170e21e83f90b85 0x259a4dbc7450c9e 0x210c36949b988ce)) (q (w 0x16c00446d38942 0x1f0408682569377 0x119c0c849bd8132 0x12ac2e1864f137f) (w 0x192c27389bd0ca2 0x5cc0b78653047e 0x12ac4db49bd823e 0x5cc329823f0c96)))) (q (q (q (w 0x193a4dbc11f02f2 0x26dc2e189c188ce 0x7dc36986510956 0x139c1048211137a) (w 0x8fc20e83d50c96 0x117a4dbc65303b6 0x26f62408487057a 0x43412d49c388ce)) (q (w 0x76c27389b70ea6 0x19241cd878a936f 0x42c32780c101c6 0x25c3bf850308ce) (w 0x1eda4e2c23f00b6 0xb7c21e80bb0746 0x15c4df85eb0c9e 0x18544e289a50272))) (q (q (w 0x5bc0b986350496 0x864313811f04ba 0x13fc0ed89b7042a 0x17ac16f88248f6f) (w 0x192430a829b0222 0x193c06080e301a2 0x97431a84670476 0x257c00449b78c4e)) (q (w 0x26dc0cb805900b6 0x189c12e8635109e 0x9b42578552938b 0x9cc2678299053e) (w 0x1c9434a842b059a 0xfe434e85a90b5a 0xa6616e84ff087a 0x18c14c89c30c9d))))) (q (q (q (q (w 0x16c02b80090bd6 0x6440ca8161009a 0x18d420e84e70412 0x52408c862704ba) (w 0xa6610c8653029e 0xa7e04980db0215 0x2084215c29b0c91 0x94085826901c6)) (q (w 0xfe414f8009012e 0x193c0b0818b087a 0xa642818467136e 0x192c10c814d0ca6) (w 0x189c12e86350f6e 0x12ac1cf8758829b 0x10f41fc86490c2a 0x193c07180d10ca2))) (q (q (w 0x13fc23382390da6 0xf5432584e70412 0xa6632987b7083a 0x20922a9c1110351) (w 0x18542d6c29b05ba 0x30407180d10c92 0x4742a981a30bd6 0x74c10b8299032a)) (q (w 0x18d43db814d138a 0x74c11c862704ba 0x18d43db814d138a 0x26ea14cc62704ba) (w 0xa6614c869d80b2 0x74c14c80db0471 0x97431a814d138a 0x1d120a6c7b70c4e)))) (q (q (q (w 0x6744df846702e2 0x170426783f90c9e 0x12ac1e584910b6a 0x13fc0d581bf0ca2) (w 0x83408f864b0412 0x53410a86530422 0xa660a68099040e 0x81a3acc077040d)) (q (w 0x5644dd48218132 0x6744df8467032a 0x65c0b681949377 0x270e34e810b0a06) (w 0xedc2f582dd0afd 0x271608581110772 0xee44e3c3550c8d 0x270e04c89c29393))) (q (q (w 0x1854249839f10c5 0x38c06886510c92 0x206a431c0c10f82 0xdec3278573087a) (w 0xc1c32489bb0736 0x21f417888631186 0x13fc1a783550c8e 0x1e5240dc0c10132)) (q (w 0x26ec32785c3021a 0x1f044ce86508b87 0x17042da85c30c6a 0x26427f881b09a2) (w 0x22fc2f545c39386 0x10f408681110c2a 0x1f0431a89bb0c9e 0x13fc2e184ab0ca2))))))) (q (q (q (q (q (q (w 0x2ec43e45c38132 0x20840d585c29037 0x84408f86530532 0x8240a6820d042a) (w 0x7dc369414d8c96 0x12ac32884cb09ce 0x170e2d685ea8533 0xa6410e81d30da5)) (q (w 0xf5427384ab0ca2 0x132c0a68143083a 0x17ac2d686488533 0x30407188218c2a) (w 0x42c431c10d0222 0x211245fc09700b6 0x3044e1c6510536 0x8e436986470c92))) (q (q (w 0x22fc1dc83b71392 0x87412e81d30c6a 0x192c27386270272 0x50c3db841d07aa) (w 0x23aa45fc4cb029a 0x192426886510df2 0xedc4e486d30c8e 0x132c10484ff0772)) (q (w 0x9bc17c83c68df3 0x1ff61cd87fc878f 0x1e5c4bbc97710f9 0x191c3fe82f1069a) (w 0x48432583cb078e 0x25dc1a643c78536 0x17ac06285ac8ffb 0x25de08681110c2a)))) (q (q (q (w 0x132c1e386d30ca1 0x22fc0fb86f90132 0x10741ea8299029a 0x221e3c4e70c96) (w 0x42c07089cb8262 0x173a4a2c099128a 0x1f41208309138e 0x43405b86350c2a)) (q (w 0x61c34e80dd046a 0x1be41e38649128a 0xa6445f809903ee 0xf5432584e709fe) (w 0xa660a687b7083a 0x38c068819b1041 0x26dc11d886b0182 0x9740028635109e))) (q (q (w 0x85c3138139023e 0x50c14c8653042a 0x1c9a0a6c7b7029a 0x15c2f5829985ba) (w 0x1c5411d877f009a 0x4d412e8635109e 0x85410b8627023e 0x1eba1e3c14309fe)) (q (w 0x87412e81d303b6 0x50c09985cf8c4e 0x10ec1e784208df3 0x193c385847f0a2e) (w 0xb4416d82d705a6 0xef41fb84af0956 0x1a542c084d309a2 0x15e42bb85730ef6))))) (q (q (q (q (w 0x272437c80c10ff2 0xe6c14d83c70ca6 0x13fc28183b70c92 0x145e0a683db0412) (w 0x50c0e981f70439 0x97438a86348f5f 0x1ede0998627026a 0x192411e807b0725)) (q (w 0x1c9416582950536 0x1a7416e83c30b02 0x42c1d1804d030e 0x2cc31a86150bd6) (w 0x189c12e810d0222 0x5343db851709fe 0xb7414d87268a2f 0x85437c472789fe))) (q (q (w 0x145e0a687b70a2e 0x38c070846d0b3d 0x107406085ad0c92 0x58436788708ff3) (w 0x9a40cb8651004a 0xddc16482f105f2 0x19244bb829b0c6a 0x140c1dc83b70c8e)) (q (w 0x15cc39287f90216 0xf0c2c187030b02 0xe8c08885eb05ba 0x1fe627f810d0c2a) (w 0x8f411c81570ea1 0x1d461c9869d00f6 0xfd410381bf07b1 0x974313846d0d3a)))) (q (q (q (w 0x21c43a8863490e3 0xb2c3248269052a 0x40c07d8727059a 0x160439287f9009a) (w 0x17ac1d182dd0786 0x44405980b90c2a 0x107427384ff021a 0x9ea05cc517029a)) (q (w 0x272435e414d914a 0x145e27f810b138a 0x1a5441d89c709a1 0xf0c2c085850e4a) (w 0x82427f80bb05ba 0xb7429185c88d7b 0xe8c35e89c909a2 0x15c2f5820909fe))) (q (q (w 0x148c08686148a47 0xb2c43682cc8a47 0xef42c087250b93 0x191c32482dd0736) (w 0x13fc1dc83b71392 0x1be41e983f48d7b 0x191c134826f0c96 0x1604392883b059a)) (q (w 0x18541d182dd0786 0x194435e810d0176 0x13fc29184ab095e 0x13405c864d08d6) (w 0x15c2f5869d00c6 0x9bc32345238996 0x4e23a8c64b0d7b 0x64414a83a3078e)))))) (q (q (q (q (q (w 0x92c0b9874d0c2a 0x9740ad863512be 0x85c10c8627023e 0x1a742918653042a) (w 0x2e4326846b00b6 0x1dfc11d8634878f 0x189c08f825d02b6 0x11ac10a82170432)) (q (w 0x1fe61e983ec8a47 0xbec3f246f98df2 0x9bc1ff82c90672 0xfdc37c864b04e6) (w 0x12ac25784d30ca2 0x148c32985171392 0x161439286f70d2a 0xb741cf83c30b02))) (q (q (w 0x191c32486150bd6 0xee41db810d0222 0x82427f83c70216 0xf1e05c864d08d6) (w 0x47c12e820d0c4d 0x56c0a483ff8c6a 0x11ac0cb819502c6 0x19241d1837c895f)) (q (w 0x33406e857b0c2a 0x10c1ef80090b36 0x10d41fc83c9052a 0x6740bb864f0866) (w 0x11ac1068131023e 0x48406080b90c9a 0xf1c3db864b0286 0x8dc31a451782f6)))) (q (q (q (w 0x189c10e825d03b6 0x194c0a1817b0a2e 0x56c1ff45178f5e 0xee435e43ff82c6) (w 0xcdc17283788d7b 0xf8c35e87970c8e 0x15e42a0859903e2 0x12741cf837d0afa)) (q (w 0xa5432486150356 0x34411b83c907ae 0x17ac219843501c6 0x66c0bb86350c9e) (w 0x47c12e877f033a 0x85410b86270272 0x30410484ff0a2e 0xf1c3db864b0242))) (q (q (w 0x12bc0a183ff0326 0x3ec05c864d08d6 0x148c2e741f1878e 0x18d40a18715066f) (w 0x189c34e825d095e 0x7c404c80970126 0xcda05cc0b90c9a 0x26404b81390f6e)) (q (w 0xcda0f8c4af0286 0x71219bc4af0286 0x5dc11b84f7096a 0xde610b811f049a) (w 0x8741e3c1db046d 0xcdc06d83790f5e 0x1954313825d0c6a 0x50c1ff81930172))))) (q (q (q (q (w 0x128a19bc46b095e 0x10c254800900f2 0x1b9c2e089c5099e 0xf5c1ef859b0d22) (w 0x10cc21a83f90792 0x192c0ce81770c9e 0x7dc099811f0ca6 0xcdc10682150262)) (q (w 0x50c1ff819303e2 0x82427f84af0242 0xadc3b841f188d6 0xedc4e482a709a2) (w 0xb2c2ae86950a0a 0xcde14a84ff05be 0x193c0ce836512cd 0xffc2288435066e))) (q (q (w 0x854108811f0ca6 0x2e432a8209041a 0x17ac02c804d08d6 0x64219bc1f100ae) (w 0x47c1bcc1490286 0x257c0ed824d07ff 0x189c12e863502c6 0x11ac0f8869d066e)) (q (w 0x216a0f8c0b90caa 0xa6c2e083d50ae6 0x8e432484d10f6e 0x14140de83b71392) (w 0x12a419584c50f82 0x82427f84fb09ee 0x194c04c81f10c9a 0x2e432a824d042a)))) (q (q (q (w 0xcde1068211023e 0x1cac325826907e9 0x191c17c886f0536 0xf6428283b91392) (w 0x6f40fb86490ca2 0x8ec11b80c101c6 0x93419b843b02e2 0x7c432680b90caa)) (q (w 0x84408f82150ca6 0x1a441ef4337841a 0x145e2538650895f 0x25dc324452385e2) (w 0xcdc31a8505076e 0x269a19bc1f10c9a 0x15e22a0c4ff05f2 0x134393457d8d66))) (q (q (w 0x8e406085ac8df3 0x7c432681d303b6 0xcdc313825d0c6a 0x43430a81110bd6) (w 0x6540a4884e8ee3 0x93446947af832e 0x50c08f884f10b7 0x1be43b8886d8f5e)) (q (w 0x44430a85eb073a 0x18d40f8864d021a 0x195419b862704ba 0xe7437c47718172) (w 0x17ac11c86e30c2a 0x16402b87150d9e 0x189c12e863500b6 0x12d449981928df3))))))))) (q (q (q (q (q (q (q (q (w 0x47c10e884f049a 0xc4245fc7af0286 0x4442e149678642 0x173c06080d10c2a) (w 0x1be445f811b042e 0x7c432686490ee2 0xcdc313825d0c6a 0x22fa2e1c0b90caa)) (q (w 0x173e0e981c10d3a 0x24c18680b700f9 0x8e40ed88bf0d3a 0x38c05c86550b9e) (w 0x189c12e86350b86 0xfbc32545cf866e 0x1c94166826904de 0x191c1aa83c50b02))) (q (q (w 0x8b403e82dd0612 0x17ac0c88653016e 0x8640a781430126 0x13434e80570292) (w 0x76c126886d023e 0x38c05c865509fe 0x189c12e86350b86 0x7c42e783d9066e)) (q (w 0xe4c3ce82a8816f 0x74c0e2807b0553 0x2dc11d823902c2 0x170c1db80e30b9e) (w 0xcdc313825d0c6a 0x62c14f40b783e2 0x1e2426243378a06 0x47c36d81710b87)))) (q (q (q (w 0xcdc0e282150422 0x2e432a823b0472 0x15ec3de4337816e 0x191c17c84930b76) (w 0x12a42a786ff10fa 0x191a2ddc1ab0ca2 0xe54193887d0a82 0x13dc4d8845b075a)) (q (w 0x194c08f85bb09f2 0x19540e282150422 0x19440f8864d0172 0x117222dc6490182) (w 0x13dc15f854188ce 0x15022ddc6db09f2 0x99419584fb02e2 0x86442745418b76))) (q (q (w 0x8dc2dd8541098a 0x38c06d80d108b6 0x7c405c8655066e 0x16ec11b4337816e) (w 0x195419b81d303be 0xcde05b81f10172 0x1c54118805b031d 0xbe41ce886088b7)) (q (w 0xb7c4b186470c92 0x24c03d85eb0ffa 0x71402d805900ae 0x7c4326823d031e) (w 0x1b8c30a86510a06 0x193c236864b0442 0x84422d80b708ce 0x93408f81490286))))) (q (q (q (q (w 0xcdc0ed80b90caa 0x42c04b8008898b 0xa7e0c58161053e 0x5240a1845b098a) (w 0xcdc0ed824d023e 0x2dc28180b90caa 0xa7e281829e866f 0xa7c48c869d0e31)) (q (w 0x218c19b80b70a06 0x13d214fc1f10c9a 0x153c1c2833791e2 0x133c1aa86a0870b) (w 0x127c43e84a90c8e 0x25144618207070a 0x17ac32482df01ba 0x44405d897701f6))) (q (q (w 0x2e432a820909fe 0x26428181f10c9a 0x834108811f0eb6 0x192c233864f07f2) (w 0x85432980b708da 0xa7c31a825d0c4e 0x81c03d89628177 0x16434e818d0c92)) (q (w 0x26405d810b12ee 0xa7c31a825d0c4e 0x7c432680b70a06 0x167a05bc0b90caa) (w 0x1c9a05cc19702b6 0x115c4dc40bb873a 0x56c228843283e3 0xb742b1429f88d6)))) (q (q (q (w 0x55c3bf823a870b 0xf1e0e983c688b7 0x13160a48143031d 0x1002261c5c30985) (w 0x150627f85730b02 0x158e1cd839d0c45 0x3a22d7c5af08ed 0x71c086881b060e)) (q (w 0x16ee1068005136a 0x1dc103813304f9 0x1e41a68349050a 0x170e1dc80ab0012) (w 0x12822e7c4ff1145 0x13fc26646238eb6 0x1854178834f0d43 0x83c08f46f98c92))) (q (q (w 0xd740cd86530dff 0xa0c08a86a100c2 0x1be41a5801704fa 0x2dc30086150c92) (w 0x38401b80cf0182 0xbc40a185c30076 0xee4055813312f2 0xde13282ec802f)) (q (w 0x1be6336835d0c09 0x45238cc13312f1 0x13140c7811f0336 0x5c10381d30ee3) (w 0x170c01d8041019e 0x141200bc0ab016e 0x262c03d8207031a 0xe1627f83848077)))))) (q (q (q (q (q (w 0xd341a785c384d2 0x238408f47898692 0x19541e5820f0c9a 0xd741cd83e30ca6) (w 0x194430086490c96 0xf0c08a8395016e 0x157439285c70b02 0x13fc16e83851076)) (q (w 0x2444368804d016e 0x4841a582690612 0xd2403d82070286 0x4cc2f580ab0772) (w 0x15c1a4807b040e 0x2ac36880590012 0x11b428247fd8772 0x218e02b85ea9037))) (q (q (w 0x21b600b83b90da2 0x81c03d85c30699 0x13401d834f0266 0x21b41dc86d10156) (w 0x1b4402c80090ffa 0x81a00bc3b9002e 0x2dc10f813103a6 0x65423581688077)) (q (w 0x5240a1805b031e 0xea3fec0030232 0x21b600b87fd0156 0xd2c01283630059) (w 0x5c417782c4804b 0x1d6c48a81690556 0x63c0ca846708d6 0x245415582c4805b)))) (q (q (q (w 0x5dc05c846b0eb6 0x9dc01681a905de 0x9407880d301da 0x16c0858003022a) (w 0x136424f40258772 0x43c012402d8692 0x1d6c016830701d2 0x42c08f89bb0172)) (q (w 0x83c098805b1186 0xc00287fd10da 0xee405b80ab002e 0x9612e8626802f) (w 0x11b44bc402d8c6a 0x3c61ce861281db 0x120212ec18b0a09 0x50c09c42ab8892))) (q (q (w 0xb160c9819100b6 0xb2a177c29b0591 0xc2c4bc486d8536 0x22fe00b802c9147) (w 0x86c0e981db0469 0x3e40048161098a 0x22fc05b80a90156 0x8c4b842358d3a)) (q (w 0xb6c4d448f18f2e 0x192430a864d0c9e 0x58c282891588ce 0x34407180c1078e) (w 0x1a741dc82350216 0x58c48a4945917e 0x5240a184c5032a 0x30405b89450436))))) (q (q (q (q (w 0x8d408580d101c6 0x245645f869d0772 0x81c0e982330ee1 0x34448a80090262) (w 0x1a7411a810b01be 0x8d645f83b9016e 0x36c05188630215 0x1dc645f83b9046a)) (q (w 0x2a4431c05b0215 0xaa24a2c3b9122b 0x38c4a280090612 0x258e0b181610772) (w 0x81a4b8c39b0e4d 0x2dc08a49778262 0xf8a02ec77100ba 0x16524c5c5810d22))) (q (q (w 0x171408549a78796 0x25c432a45c58772 0x9742e249718c92 0xee402e80d1128a) (w 0x255202ec8bf02c2 0xee43c445c588d6 0x36c0858771009a 0x8d405183b9117e)) (q (w 0x1e2603d823c8ee3 0x17411a80db0ee2 0x1d5c08f405d917e 0x1dc623483f2846b) (w 0x19ba45fc15d0475 0x25162b186190746 0x17d62fc84ab0be9 0x26a6231846507a9)))) (q (q (q (w 0x82e1ac84ff0415 0x1fb24dbc4b509ed 0x15ac49249c584de 0x20b627f882c8ad7) (w 0x11724e6c17f078d 0x92411b49cf857e 0x17160b185c493a3 0x128a360c46b0d81)) (q (w 0x12a442b49d383be 0x2756251865090af 0x273e27b89cf09f1 0x275e4c781350329) (w 0x67c0948055031d 0xa3423c82ea93b3 0x7c0ca42eb857a 0x25cc28184798032))) (q (q (w 0xeb24edc2050402 0xcac43f82bb074a 0xd060ad83408657 0x6fc0d9811f07ae) (w 0x1384148855893bb 0x98c2b3455989be 0x131e2ac84c70652 0x4fc0e782b104fd)) (q (w 0x13ac274847102d6 0xda09fc50908e6 0x5dc0c8403784c6 0x5a20b5c50302e2) (w 0xde40e7c195007a 0x9fe0a481430232 0xb22238c3f908e5 0x7aa2b3c3390df6))))))) (q (q (q (q (q (q (w 0x1dd20e5c1cb00ce 0x1e1a0f5c44910ea 0xcac27d478788ca 0x1194240432b89ee) (w 0x112427b4875880e 0x2786174826693bf 0x9f206cc0d90719 0x223618a888d000a)) (q (w 0x1a6a4f1c25109f1 0xfb234dc291050a 0xed44b249e5881e 0x95c08e825892cb) (w 0x21fc12984fc84af 0xf2c35985dc84b3 0x1ace233850489fb 0x279e1aa83570c19))) (q (q (w 0x71a4f4c35d0c05 0x27ae0ec849b00f6 0xe7c120878b0c99 0x192432a846b0c9e) (w 0x12d428280c11366 0x71c085815901c2 0x764110869d0012 0x26ce13783e08f17)) (q (w 0x217c2e549ed8d22 0x191a42fc3cb05f2 0x9f24f7c60106ae 0xd7432949f184c6) (w 0xd2410189eb09c2 0x27bc05580170772 0x94110834f0c02 0x279c4f48660802f)))) (q (q (q (w 0x27a607e850493cf 0x8024f9c29b0cfd 0x11b439d49f583b2 0xd1c14388188e77) (w 0x27e601e819093ef 0x27241aa83610c8d 0xa4c14484e50ca6 0x49c098802904c2)) (q (w 0x27ee04c834f040a 0x13844e3c9c70ca5 0x20c192832f10fa 0x44408689fb017e) (w 0xb404c8203069e 0x5e00b8221016e 0x2402041c9f90329 0x13944de84df0652))) (q (q (w 0x52c0a38194864b 0x240638a86d0865f 0x1d0a3a3c0a10e8d 0x6dc11c49f980b2) (w 0x37c12149fb81b6 0xcf4137873c8487 0x27fe095811e93fb 0xa6c4d34a0187aa)) (q (w 0x58c32686bd0ca2 0x4ac0c9864b02a6 0x1b3c0db811f0282 0x192400485030242) (w 0xeec1bb49a7876e 0x15bc2bd85cb0672 0x1f22501c29b0ac2 0x218432a8653072a))))) (q (q (q (q (w 0x193c16d843d07f2 0x10941f0843b0902 0xbc450185a70b36 0x16541e58651094e) (w 0x48432589570d7a 0xa6c1dc86470a06 0x194a2cac3b70c92 0x15cc27085cd120e)) (q (w 0xbc41878377063e 0x128403e89450ca2 0x78c0f082470caa 0xa6c2ca89ff0492) (w 0xedc32483b909fe 0x5ec0a98239047e 0x1d1c11e81630c9a 0x251417885a483c3))) (q (q (w 0x9240f182470946 0x7841e483d91402 0x8f40a981630c9a 0x2432489a70472) (w 0x140c07e845b076e 0x7540a0811e83c3 0x58412189f9047a 0x140c07e845b03c2)) (q (w 0xf2c2be837e83c3 0x50c11a42438536 0x42c28181e108b6 0x5844b941e18e2a) (w 0xdb211ac2390476 0x15f6130824784ca 0x26c22cac34310a9 0xed4345485580f2)))) (q (q (q (w 0xbfe23182fe8d17 0x205a38fc46b0e3d 0xee4368481788ca 0x1e4e28487928da3) (w 0x26423cfc3b90f3d 0x11b44ae4907876e 0xaae23182aa92bb 0x3b24bbc0ad12ed)) (q (w 0x144440140ed8a06 0x231600288c49007 0xd824a0c9a91281 0x143435b43618772) (w 0x1ade28387dc8a1b 0x2412202c5110809 0x144405e47dd8a22 0x1a7e287869e817b))) (q (q (w 0x25fa41dc3b91075 0xee44804905800e 0x226623488989203 0x16ea283c5070a3d) (w 0x14441fd451f8006 0x11760b8845c87f7 0x132642184c90941 0x1afa2ddc1311185)) (q (w 0x1a8235fc8930956 0x1342a6497f85f2 0x153627f83850fda 0xf7a4c8c3950719) (w 0x13fc37249a78796 0x26c616e85f88dcb 0x1b922f2c2dd0bc9 0x5c40b449ff8482)))))) (q (q (q (q (q (w 0x27fe00b89fe9403 0x28060c880831401 0xa4c00ac1110029 0x64c0b4803900c2) (w 0x115c16e85eb00ae 0xb4424284871402 0x52501c22108ce 0xe422f806104c2)) (q (w 0x15c0c9817102d2 0xb742f540159402 0xb4424280150073 0x56501822108ce) (w 0xa4c030810f0091 0xcbc09981650832 0x17ac02b81950326 0x1214226844b05ba))) (q (q (w 0x5423382d1004a 0x18605087da8093 0x64c09881650011 0x47a20cc69d032a) (w 0x1844ca812710ca 0x239a432c00708ce 0x113437f48e788ce 0x124209848510ca)) (q (w 0x119c00a841911ce 0x192200ac02505a2 0x192c1db86bd0d7e 0x195421783ed0a0a) (w 0x84c15584810ca6 0x191c08f8651029e 0x82402e81d3037e 0x6444ca820702b6)))) (q (q (q (w 0x1c233801709fe 0xf42024c0250142 0x3447583e30b22 0x160439286f70d22) (w 0x3627f83bd0bae 0x1dd415584d70e89 0xe541cd86550892 0xedc35e8649001a)) (q (w 0x10742338015002e 0x4cc32581270242 0x141402e8647004a 0xad4153400d88ce) (w 0x344ee82028b23 0x18c0248133024e 0x2102006c0250142 0xaa432480498536))) (q (q (w 0x175e326810b009a 0xf7c2cd85610b95 0x1924325864d07ee 0x48432683cb0902) (w 0x1afe3258467032a 0x87c24084d70941 0x1bfe42e81bf016e 0x1afc1db86f30215)) (q (w 0x4740b886ff0ca2 0x4cc093816907aa 0x119c00a81950326 0x28400380050442) (w 0x120235fc00d004a 0xf7409083f71402 0x193423383cb07c6 0xb342ae85c7001a))))) (q (q (q (q (w 0x1afc1378015009a 0x6fc25346ff8442 0xce417886ff0ca2 0x9bc166855d0dea) (w 0x9400b864b07aa 0x1afc026800d002a 0x6fc1ec88a48dff 0x4cc438820704f6)) (q (w 0x119c19886bf0dfe 0x3401280a1000a 0x265403d8718801b 0x191c02e83b90406) (w 0x1400380a1001a 0x2204324400d804a 0x5c27f810b076e 0x1bfe40586488d7f))) (q (q (w 0xcf42b686e90b96 0x5c13786bf010a 0x192c20c864d002a 0x10436886470266) (w 0x64c0ca81310012 0x3434e802508ce 0x5612382ec801b 0x80c004807b12f1)) (q (w 0x9bc33c424780ba 0xabe15783fa8e33 0x47a1fdc1330ab1 0xfec00484b902b2) (w 0x6540c981270262 0x1afa3bac85d0d3a 0x42c2f586bd05ca 0x27fc30a80cd021e)))) (q (q (q (w 0x21063258655087a 0x22432c079094d 0x56c0ac864d1082 0x83c08f864f0326) (w 0x4c409984b50426 0x94006877503f6 0x21c62c086c89083 0x9bc16f82cd0e4a)) (q (w 0x210402680570bd6 0x193c00b81330c96 0x343ba805d0c8e 0x6fc1034841804a) (w 0x277634e88e78142 0xf2425249ff832a 0x171c19c83e305e2 0xb7c166855d0dea))) (q (q (w 0x13402b85eb04de 0xf542504a03802e 0x2104501819302b6 0x84c323811f03ee) (w 0x193c3ba805d041e 0x4cc3258121001a 0x223bac02513fe 0x6d40df811f02b2)) (q (w 0x1bd447586fe9083 0x191c13782cd0aba 0x80c099805d0c96 0x2840268017040e) (w 0x17ac16f80250d3a 0x25c432646ff80ae 0x84c08f815b0db6 0x17ac02681911272)))))))) (q (q (q (q (q (q (q (w 0x194437f81b300ae 0x1a74006864f0eea 0x14141db80250442 0x23ac0fb83fa91d7) (w 0x1dd432886ff004a 0x224a475c00d0c9e 0x191c32482cd0df6 0x5c1dc83b70d7a)) (q (w 0x217e42f864c8df7 0x4cc32586fb0a09 0x15c2f582df009a 0x25c63278651004a) (w 0xfb432586fb0bad 0x191c08f815b07b2 0x24e402e821309ae 0x16402680170322))) (q (q (w 0x15c2f582df0142 0x1ec03b80250366 0x193c3ba86510dfe 0x23ac110869d001a) (w 0x1536137854c8dff 0x1dd400689710dfd 0x13fc04287ec8dff 0x47a475c647002e)) (q (w 0x1934107897182b6 0x1dc17c82430406 0x10437980090c92 0x49c090810b0182) (w 0x4cc325826f0262 0x1e6c3264a03804a 0x28419e84190ada 0x5c1378a03010a)))) (q (q (q (w 0x4840c987750ca2 0x1bfc0ca81330c96 0x1041234419804a 0x106432380ab0da2) (w 0x65409881330326 0x47a20cc0250dfe 0xe6c0ad8655119e 0xf841de864d07ee)) (q (w 0x159c2cc85810536 0xb6c17c856d0dee 0x1af432386491126 0x192c20c83b9076e) (w 0x64c0908133024e 0x193c32886ff032a 0x34012801709fe 0xb742f944198eea))) (q (q (w 0x13fc1e285cf0dff 0x192425a89c28eeb 0x30407786f304ae 0x140c0c681310216) (w 0x11ac326846d0c96 0x1dc2eb865081df 0x1a7402c81bf04af 0x27ac08f816f031e)) (q (w 0x3bc10282070426 0x11b4325846b0a06 0x4c407640ef83c6 0x174101820513d6) (w 0x9400b80ef0c8e 0x812077c4190442 0xbe412145d787f6 0x30437986510c92))))) (q (q (q (q (w 0x4c40fb810b0942 0x140c0128121031a 0x9bc235864d0eb6 0x11b4325805d0c8e) (w 0x6fc03d82568487 0x63c12bc69d00b2 0x47c0b78243040e 0x17410782130c8e)) (q (w 0x3400b80ef0bae 0x192c2358503004a 0x1922077c41908da 0x90414d861501a6) (w 0x14943bd8229084a 0xbc419c85710ada 0x71c32a849f087a 0x30403b81530db6))) (q (q (w 0x6ac12b810b031e 0x191c08f820704de 0x17410782130486 0x140c01280170bae) (w 0x192c3ad800d0c9e 0x884235864d08da 0x1cdc11442438832 0xb6c440422989fe)) (q (w 0x90430a80d30c92 0x26dc32a843d0452 0x1dc0a98171038e 0x95c085818f0182) (w 0x6ac323811f04de 0x81c02e820f0426 0x9400b84ff040a 0x192c006864f0a06)))) (q (q (q (w 0x884235864d08da 0x90c25480ef0832 0x1e2c067861481df 0x76408f80770012) (w 0x8a60128131024e 0x9bc42285230e55 0x8a4101805d0c8e 0x30437986490536)) (q (w 0x3bc0c681310216 0x140c01280170486 0x1934236864b0eb6 0xf02077c41908d6) (w 0x13fc324838f072a 0x1f7c14a829b002e 0x1bdc374858101f2 0x191c137833d0ada))) (q (q (w 0x193407780850156 0x193c236846b0c96 0x9400b84190a06 0xf2c45340ef801a) (w 0xce42b6859907ba 0xe4c1c782f1072a 0xfe4281801709fe 0xa54236864b04de)) (q (w 0x11ac326829b0c92 0x26543fe803a8453 0x3740048131014e 0x1924114824381c2) (w 0x193432980250536 0x92114c22108d6 0x1f7a121c2210486 0x12a435285c10e4a)))))) (q (q (q (q (q (w 0x1cac32882f1093e 0x3041218649108a 0x9bc3ad8653002e 0x1066114846d0c96) (w 0xcf42b686e90fbd 0x192c1378017010a 0x95c103442588da 0x1064212810b031a)) (q (w 0x140c01280170452 0x8a6236864b08d6 0xbc432486a10c29 0x3b40608243019e) (w 0x634098810b048e 0x191c02e80ab040a 0x5c281846d0452 0x104004418d804a))) (q (q (w 0x4c4121c86b0453 0x174101820500ee 0x64c098822884af 0x8a603b869d032a) (w 0xfe426989ed0b81 0x4843db82090c96 0x5c27f82070406 0x95c32382290ca6)) (q (w 0x3bc006864f031a 0x1044354229804a 0x29c050824284af 0x193c0c680250452) (w 0x1cd2114c0ef001a 0x4cc32583f904de 0x191c34e81950242 0x5c04280ab0142)))) (q (q (q (w 0x193c0c68653004a 0xf82121c0ef001a 0xfe413783c50b26 0x484099864b05b6) (w 0x13fc36881950c8e 0x6343298025002e 0x8a4077800d0c9e 0xf842cb82cc8833)) (q (w 0x4cc32583f904de 0x1ce2291c0250242 0x87c325814f0b86 0x194405b81d30df6) (w 0x148c4ff89db040e 0x9400b83b90c8e 0x134077818d0ca6 0x15c2f582df00b2))) (q (q (w 0x3432782430832 0x191a291c81b01df 0x5c32582470a9a 0x3bc29182df004a) (w 0x15c02d80590bd6 0x193c11482430832 0x229420d400d801a 0x9a439c40ef87da)) (q (w 0x13fc4e2422987ee 0x18408f424385b6 0x19e41fc868880c3 0x148e1ce85ec8833) (w 0x91a2a6c2db0dfd 0x1bcc36845718772 0x91c18f8059062a 0xee405589790696))))) (q (q (q (q (w 0xf5a123c1330262 0x101c26f4593893a 0x170e0d981fe8b2f 0x239237dc9cb1329) (w 0x29c01d46ff873a 0xbe4395403b804a 0x137c0ec82028e57 0x12e41fd82008e6f)) (q (w 0xae4230478b836a 0xfe434344618866 0x95427c46878cea 0x5c27f86988f37) (w 0x1a6616d800d0332 0x66400b84ff0d2d 0x13a234bc2db001a 0x1c0c19c831b0632))) (q (q (w 0x16a42d586f700d2 0x193432a8793087a 0x11ac24589b704de 0x4c405380b91186) (w 0x5c11084ff0012 0x5cc16d8199004a 0x1a634e800d02ee 0x7ec14a8425032d)) (q (w 0x191c012810b008e 0x1b9c364431980ba 0x66c2f580170b66 0x524012820f023e) (w 0x12a442f45ab801a 0xedc27b84330c92 0x26dc32883d70a0a 0x5cc02e864705b6)))) (q (q (q (w 0x1a7439d864b02ee 0x524107811f02da 0x20122d9c025001a 0x193421a829504de) (w 0x13fc2d986550f26 0x5dc16d8199002e 0x5b434e873b0c96 0x524012820f023e)) (q (w 0x16ac02e8647001a 0x19344db878c8b67 0x16cc0c1846b1186 0x47c0bb81730442) (w 0x11d40a48025041e 0x340cc82db0b56 0x3e418c45ab89fe 0x16ac0fd81970a06))) (q (q (w 0x1a7439d864b00d2 0x5d40b6805d0c8e 0x524012820f023e 0x1d640854069801a) (w 0x28428181850306 0x5360a683f48307 0x9400681830a09 0x88405c810300d2)) (q (w 0x1c0a4820f023e 0x9400680690306 0xa5414d87aa830b 0xedc35e8649100a) (w 0x141416d801709fe 0x60c0c281330c96 0x47c0b6817700d2 0x940a48653041e))))))) (q (q (q (q (q (w 0x12d42eb4069801a 0xcf43c980850caa 0xbe437a85a90ca2 0x172c2b3855d0e4a) (w 0x664012801704de 0xa6c16d846f001a 0x25e44f583fa8307 0x2ac10182050262)) (q (w 0x11bc01282210772 0x224c1578474830b 0x1c9437b85210fbe 0x13fc1de85810b0e) (w 0xb6c0068199002e 0x1c1c08f42af84de 0x265218cc78b096a 0xf5a1dec17b02ca))) (q (q (w 0x195447088bd0632 0xe541ce839b0c2a 0x9bc2378199055e 0x60c32683bd08d6) (w 0x341ed81850c8e 0x1ce20c1c649004a 0x168c0a586f51236 0xf241ec84271082)) (q (w 0x3400b829b029a 0x191c012813308da 0x155439d81530c9a 0x21405380ab00b2) (w 0x4cc07a8201132a 0x9432481830c96 0x42a0c2c80b0307 0x240c086f30142)))) (q (q (q (w 0x1bea157c3b7132a 0x12a157c2af000a 0xe3c0ba805f0582 0x5fc2128295008e) (w 0x191c1db810b001a 0x16401280e10da2 0x194c0c182af030a 0x12e034800d004a)) (q (w 0x13fc07a83b10c95 0x340cc8025002e 0x192a02fc04b05b6 0x74c1fc82070266) (w 0x2dc0a4821f0d2e 0x34012805f0412 0x1fb202fc04b0996 0xfe4325873904d2))) (q (q (w 0x13fc104869707ee 0x12c04282db002e 0x9402f80ab0c8e 0x21041ec80ee80d3) (w 0xcf437b887082eb 0x52c2f5873904d2 0x3400b8175033e 0x2ac323808508de)) (q (w 0x6340cb80690402 0x155434e804b0996 0x17c05080a70012 0x14bc2d44069804a) (w 0x192c1fc847704de 0x66400b84ff00d2 0x12c04282db001a 0x9402f80ab0c8e))))) (q (q (q (w 0xf24252865080d3 0xcec1ef82f1091a 0x11dc2d486f70d22 0x192c34c83f90952) (w 0x1a4090813303fa 0x66400b84ff0c8e 0x21402582db001a 0x12e012805f0156)) (q (w 0x17e32f84ab0cc5 0x83c103803b0a29 0x47c012899503a6 0x12c32781a1033a) (w 0x9ec39c403b801a 0x1a6099847d0fce 0x1dec211843b0f0d 0x9a413d833d0ada))) (w 0x191c025864f002e 0xbac0250da2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,11811676219),(10,8006850813222590808208),(11,5973205051),(18,12214329403),(21,9187564047074940551344),(22,12483739711),(25,6936866361981906311838118422577222),(27,14295900304),(28,1179729),(29,91268726644795),(36,34760565381073157921366030),(37,7583817787),(46,14429921343),(47,9298249001915302977622),(48,828762948294213779),(52,596759038545180010222590500998),(53,1751928294405693446),(65,130853696225419),(91,12416393279),(92,8781487943735334518922),(93,3948013093976497332238),(94,37783101309053563637825553),(108,8191345281055680061597),(118,1076478522535624838),(119,74962256325246109491724454),(120,837755298839748666),(122,127005942538390),(139,7160000111673110308158931550593053),(158,891425031574052344718489616454),(159,63145794036037720617211347521329856569),(166,8781690634858845749382),(181,130307094585510),(186,2576019218427235431493195803941464810870620182),(215,12765561280206010277917),(225,9187577560622870315190),(229,1378133375638200343),(231,71939720181063231223455910),(240,6899834467178045816895),(244,8191327264457341853834),(245,1139543212648267957),(246,93695994050526330485137446),(248,1139547061341700269),(261,309521584070549423609587621913),(276,127005874790471),(277,4722645738485490991130),(279,9335174031210683580598),(282,846779544618852486),(289,4169428079804328435734),(290,129205167079578),(291,73147945078450102918594623),(299,1071953478740492427),(300,9335151509361906786461),(302,14899568783),(303,70376328200254),(313,1504258905759424519),(316,1040453574210543751),(319,1071985366658392233),(332,576511334804496398),(335,139103993348269),(340,8634076146023963771018),(341,1139543212648366256),(342,1630361895557636173),(345,8523395679932775022793),(348,1071985919098724522),(354,8781686108717082607786),(373,15906709713),(375,1504261105521393734),(377,3357699280217485934598),(379,114852675792881974466011165),(383,1085496717980950733),(385,7932933217693809836183),(402,5111783787106347415652767995658412),(405,1139540462124204220),(407,130857521455246),(411,139104597278893),(416,132506923581613),(431,136903762043084),(432,118211191816345),(434,1071983717189550250),(436,136903761952921),(437,14832836817),(444,130854300237993),(449,1121530463204548777),(450,396355254343573518),(453,1067475172176052429),(466,139103053766856),(471,138553297944732),(483,102816753819818),(486,1558304301117038618),(511,1071958428220752042),(512,193522637176849),(513,1058448728715903115),(514,62128581705790),(524,9298276032309361516649),(533,14630608971),(534,1504258906229702670),(546,102816485294234),(547,9335151511563212128460),(557,1071959527262470286),(558,1080994218401956011),(560,76171182144862937689718954),(568,111225898316026438285582384),(572,130853696102535),(599,1860043827621675046),(609,9150688575525389566132),(610,101716235460750),(611,623997044361407791257462669479),(612,9298276039463032750258),(614,4722776358819750715418),(632,136355885326525),(638,38689869460746876463071270),(640,28992077886),(643,37783396492987538130534425),(646,4464634545523806371902),(649,213856219643910),(650,100615448510598),(651,124258908258418),(652,222652312666118),(653,16175128795),(654,224853617901608),(655,64986625826348284874268807),(656,3481969),(657,981863889845329936),(658,3547451),(659,1860046026913169450),(660,3350807),(662,222656742391880),(663,1860035030454681622),(664,3350823),(666,133605831155925),(668,3383607),(669,3039543),(670,3449143),(671,2810167),(672,190771441950737),(673,3383611),(674,4722645739035850850330),(678,16107307089),(679,136355885244595),(680,38690090731581227435180057),(681,1080961228892078233),(682,15771943051),(683,224306009833544),(684,9187577558973266985127),(687,22482518078),(688,3514703),(689,138548934844507),(690,15973703895),(691,3247018815225808371782),(693,38689869393186286190911510),(695,3514711),(696,69521167552034077095804991),(697,3383643),(698,3416411),(701,3514715),(702,119311374590104),(703,1585386929964130384),(708,1121529911972389045),(709,4908892835657731691631724427624587),(710,68725584363582),(712,119860794843274),(713,126459072635059),(714,119861331779735),(715,1121530463808970936),(716,3481959),(719,8781704123664273883274),(720,3416427),(722,3948044635120968810538),(726,3948013093976497405969),(727,4722875446808317394992),(728,1540287703315832914),(730,3383667),(731,1103514961828012178),(732,3449203),(733,8929061901821495361671),(735,1558361479949893724),(737,6789226077373867409555),(738,1058470171877269642),(739,3449191),(740,100948663637102303664816142),(741,12322906983029065572432),(743,193521630511167),(744,1121530463808970968),(745,14429642890),(746,70374918848574),(747,9187577558970179969174),(748,25569525822),(749,28186771518),(750,28455206974),(751,38689869442725882091987006),(752,190770636734478),(754,85771571306524),(762,9298248963432396005392),(785,134156728000690),(788,1004402780179947574),(792,1117010367546597430),(835,9150675058121249792105),(837,1094495120471548102),(838,183626025746502),(839,73148203431966121018425546),(840,3383655),(841,1117024659184681049),(842,3449209),(845,1094503917571219657),(846,1196175),(847,544999333566283856),(848,3357703783266551832602),(849,4722911482202137690168),(850,13872496542763753201752),(851,27717009470),(852,4722780864068645797914),(853,4722911482202137542712),(854,70374918914110),(855,70374650413118),(856,1080990364070625361),(857,1974494),(858,100617260703894),(859,4612231017210124419128),(860,3023183),(861,38690238422652148112670768),(862,14966120519),(863,381330872057489919341786292283),(864,129205166981262),(865,101167351931015),(866,28723642430),(867,4722645736836559159318),(868,193521630511121),(869,576527278596030526),(870,5111781311226268831380321414512840),(871,1094477525801844870),(872,118209782169742),(873,9298276039463032791218),(874,309521583996834513706021339174),(875,8781713157801831948427),(876,837771247731761298),(877,139104596893867),(878,1139543212648366288),(879,1071984270166999223),(880,1139547611231568050),(881,103914385932346),(882,4612172455569883889693),(883,3514721),(884,3481935),(885,4722780864069048614986),(886,3416379),(887,3121499),(888,76473745650166570851860680),(889,14698111110),(890,3449175),(891,3383639),(892,1117012564556595289),(893,101167351873674),(894,127005875388566),(895,4722776358819213844506),(896,2892119),(897,3416445),(898,9187573042176412975271),(900,837771247530205330),(901,213310893555784),(902,1139547611231617208),(903,999919526350078094),(904,8191340775807120490643),(905,102814740201606),(906,12550627462),(907,1071985916481241254),(908,1135033558256771143),(909,122056126677131),(910,122058341269643),(911,129758144315579),(912,1139547611231699122),(913,1094504467595583658),(914,3383631),(915,3948017612971569192974),(916,8781713157805590659276),(917,34759975017706604842237978),(918,34760011924706101771681818),(919,9298280537558256320614),(920,1139547611231748312),(921,2031745),(922,31435871735624143372337174),(923,9187523484988258820246),(924,127558852591799),(925,127005875323022),(926,8929260079443331440723),(927,133055537406035),(928,13208413754460270542886),(929,1071959527463698571),(930,74962293218737005958398120),(931,102816686727315),(932,842274297670213779),(933,1085498366644265136),(934,1071985917487980717),(935,3383659),(936,15436791879),(937,136351858475181),(938,15200693644016407478328),(939,102816753819802),(941,1958115),(942,113643749955256794804297784),(943,3416435),(944,1612380482732572742),(945,824250001340702771),(946,12282159242),(947,999920078253867195),(948,9003105606939157643476),(949,1071985919098314891),(950,1071985919098216587),(951,9335137999664885547178),(952,1058473471284658342),(953,13577380161131920097297),(954,1585399019894145087),(955,62129655578712),(956,8191345281055680061587),(957,3481963),(958,139104060407989),(959,130854568697998),(960,130853293596814),(961,94904919870141509616984090),(962,139102986403949),(964,950362337122140307),(967,136343267500057),(968,1094495120404332698),(970,85770296074299),(971,999917328870465671),(972,121510599164104),(973,76473561092627450245251228),(974,999919527894032538),(975,120410952851598),(976,1080963428250878096),(977,626472622171621152804904214728),(978,851282596235452572),(979,747680009636225049),(980,1116994424494465176),(982,121510196502728),(983,8781492453932971376782),(984,131949784834155),(985,128658296430691),(986,134154915610744),(987,127004801458239),(988,833265998635532440),(989,9187577558973267247304),(990,1558304301049856026),(991,1914089222441615402),(992,1094477526070509718),(993,136905573728361),(994,1094477526070542490),(995,139104060383445),(996,1139547611231781084),(997,2064513),(998,119311374540934),(999,133605831188693),(1000,8966135555399117086874),(1001,1121530462063894697),(1002,136905573990569),(1003,968374535333232778),(1004,1094498968359362743),(1005,828762948898046099),(1006,508966137426739217),(1007,1504264404861640778),(1008,4722848418613416312894),(1009,562999986703908926),(1010,3357685765020355543046),(1012,23287824446),(1013,13356005721448725102666),(1014,4722762847470978908182),(1015,27506272503542194532073478),(1016,88860217178770492046499846),(1017,1085498363892015185),(1018,134702725243050),(1019,4464621029225822355481),(1020,8966189605742343676070),(1021,4722780864069048614938),(1023,9335124487216131956941),(1024,9335174031210079281335),(1025,23623245916),(1027,576501438931779598),(1028,1585337445699518489),(1029,1949915),(1030,4722830402015614976022),(1031,27918336062),(1032,576529477686247453),(1033,100616656593031),(1034,8892402621749313249456),(1035,1121528814205984976),(1036,8486502191785355919560),(1037,1892574),(1038,999917878962176135),(1039,1121530462130856089),(1040,8043483056851252666394),(1041,1121523315305275561),(1042,3357667750071486357530),(1043,75264487744112722557165768),(1044,16175161566),(1045,824256049930616982),(1046,3394597274164025352214),(1047,950360688727310483),(1048,8781695141208057634985),(1049,1121529913046130869),(1050,15772475614),(1051,1121498023584923801),(1052,8781695141208057888968),(1053,12323397936965328486480),(1054,120406859235470),(1055,27506272508045244336586758),(1056,8965941876972418564230),(1057,133605831123122),(1059,16175128798),(1060,76171219038350535755956428),(1061,9335174027361318961352),(1062,103366643826845),(1063,102816418193576),(1064,38690238400134150713991197),(1065,9187573055923462799573),(1066,133055739748507),(1067,133602609111123),(1068,134156726722611),(1069,76473487157030168680571050),(1070,133603012305043),(1072,32342566118351713927315536),(1073,122056126677127),(1074,1094498966211616915),(1075,76171182144862937690120394),(1076,1540278906819895321),(1077,1071953479747199122),(1078,1504261105521393678),(1079,34760602292582301121052759),(1081,75264524673637914204881096),(1082,1121528814205984944),(1083,8781713157805590683853),(1084,119855156756542),(1085,1949911),(1086,118761685926041),(1087,139103053611165),(1089,1085466478122434705),(1090,132503232192657),(1091,15385161086953331720284),(1092,1071953479478681735),(1093,1022605575802674494876865486922),(1094,4908912643605202259445476209877192),(1095,1085494518957662409),(1096,9187573052624927908041),(1097,12618090910408166268998),(1098,1085498367919333552),(1099,12619077197077225750535),(1100,8966180598543021744346),(1101,62476312257366017395436919340032163912),(1102,1139544311555875029),(1103,1139544311555596466),(1104,183624683593798),(1105,73450730043779953600913542),(1106,1071983720075436198),(1108,1089975025887764626),(1109,8929066404872709161106),(1110,1139543212648243404),(1111,846779545692643467),(1112,103916265373864),(1113,23623245912),(1114,70730351792736861997449354),(1115,1094477526137757862),(1116,1139514622124392616),(1117,15772475611),(1119,846779545893945483),(1120,1139544862318362829),(1121,8929061901822569136274),(1122,1089998115900416135),(1123,136905573728345),(1124,136905572950073),(1125,1121528814004502732),(1126,8781695141208057913558),(1127,1139547610493149365),(1128,1139547609687875765),(1129,8929070911221921120426),(1130,133056947904739),(1131,4722888963654916128830),(1132,38689906390266022139150398),(1133,842273746773524627),(1134,968376736504135827),(1135,1121529912375042229),(1137,1121498024323219628),(1139,133602945056915),(1140,225331384385906642157557702662),(1141,7895886551076584284219),(1142,1085498367919128657),(1143,8966176069101918019757),(1144,599230082440861446846909923463),(1145,9335174031209609765079),(1146,626472924476854018960980017339),(1147,1094478076094898330),(1148,1085496717376938195),(1149,1121529911972421813),(1150,1139544862318100653),(1151,1080992019110232241),(1152,968376736503939206),(1153,8892402629445894381713),(1154,1089973926375932043),(1155,120410684416142),(1156,999917328065019987),(1157,995415378108162204),(1158,1612398074985767010),(1159,121510599155912),(1160,8966117537701804040339),(1161,1121529913046376658),(1162,122060220350599),(1163,8966117537701803770003),(1164,1094477525197996179),(1166,1094478076094660755),(1167,1585337445699477584),(1168,1089990971155439762),(1169,4722875446808048697361),(1170,12618090910408166268950),(1171,8965964399367460831366),(1172,1139547609419415733),(1173,1139547609687883957),(1174,9335174031760506552529),(1175,72846562326917117336223944),(1176,205060126621702),(1177,1139544858761240749),(1178,1135041812513890484),(1179,1121523863249158325),(1180,8929061902373466046630),(1181,1085498363489689742),(1182,129205234262170),(1183,1094503917571219669),(1184,8892380109250009637006),(1185,1085498363691221134),(1186,138553096110173),(1187,981904030141407378),(1188,1139544860908757171),(1189,1085498363221254286),(1190,1071984270166999209),(1191,549711573031216751976100552842),(1192,1630361895557619754),(1193,576509135781675025),(1194,8781708649257623699594),(1195,1049465169229701254),(1196,120409141239978),(1197,1121529913046163637),(1198,127005405561001),(1199,103366643761299),(1200,8892402629995650326701),(1201,120410953179307),(1202,8523382168583801094294),(1203,995415378779332754),(1204,114912589840528),(1205,1135011021960085660),(1206,1135011021960126620),(1207,6899906535768877908119),(1208,129204697260200),(1209,98416425255046),(1210,8966135548799832473746),(1211,118209782366343),(1212,8486502191235264069766),(1213,1094498968963571890),(1214,73450582456316567458594962),(1215,34759975017706604103704602),(1216,8781690629910171271334),(1217,9335151499467107565724),(1218,5132053817913626334644123978662043),(1219,1878064824006098994),(1220,1049460773398061206),(1221,1589827299887857702),(1222,623994324130717185555184304282),(1223,1071983720074961031),(1224,999919527893614685),(1225,963870386017198219),(1226,101167352037514),(1227,103366643572779),(1228,1139531665762648237),(1229,114852675792886373922201660),(1230,13651113095330943262770),(1231,9187564047075276095689),(1232,120409074057386),(1233,1925342),(1234,6715407569834457809030),(1235,13208386729564038815782),(1236,16175194339),(1237,103366643761291),(1238,1071960077957988522),(1239,1071960077957988525),(1240,138548129792081),(1241,1612345848116207654),(1242,100617260572807),(1243,1139547611231781052),(1244,1117025214578606253),(1245,132502762340498),(1246,76171219038350535755694252),(1247,132502963699878),(1248,1958000),(1251,16644751449),(1252,14966267993),(1253,100616522317962),(1254,1076463127695368369),(1255,9335151511563211866284),(1256,1139513522210095274),(1257,1094490170588569778),(1258,134154512908402),(1259,1071983720075231367),(1260,93469830946951),(1261,8228076619823022653578),(1262,133602945056911),(1263,1139544862318485692),(1264,1085484072456257681),(1265,1139544860908757149),(1266,9187550532427431878822),(1267,136353804386393),(1268,1949851),(1271,14362542169),(1272,126458133012614),(1273,1135035757280059467),(1274,1103483076057931942),(1275,8597218688323234226386),(1276,130854434504843),(1277,103366643851411),(1278,846824135369770900105581977622),(1280,8781717660852777517222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444573,get4 s2444573 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444573 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1704324874f12a1 0x1ce41fb84d31016 0x193400b84ff02ea 0x5341e481530aaa) (w 0x21410786530412 0x47c0e9820700d2 0x10436881a1033a 0xec0018059032e)) (q (w 0x34025864f0266 0xf640da8201004a 0x65c02086d1029a 0xec00180590aaa) (w 0x193c0ce81a1023e 0x12c00680250266 0x11fc161884880d3 0x5d416885ca82eb))) (q (q (w 0x202c32484390c9a 0x16641f183c9113e 0xcf41fb856d0dd2 0x5ec0428735008e) (w 0x2410082030242 0x47c00b885d036a 0x9bc00681a1033a 0x1a4325804b0c9e)) (q (w 0x5d601286d10c8e 0x59400487650b85 0x67408f843902f6 0x193c012800d0342) (w 0x1a40ba83d70096 0xb4447586be8307 0x54c211843b08fe 0xf7409083f7032e)))) (q (q (q (w 0x15b42cc877b07c6 0x12c3278017067a 0x94368864704de 0x616034864b0796) (w 0x2140c6c2dd0d7d 0x19440c1864d030a 0x340d185eb02ea 0x192c025864f04de)) (q (w 0x94368864700d2 0x68c0c685ea82eb 0x60e006804b0c9e 0x9942e582d10d99) (w 0x202c188864904c6 0x194437484a5113e 0x28419e81850ada 0x19341ea8183010a))) (q (q (w 0x1a4325826f002e 0x77c0e986d10c8e 0x47c0128175041e 0x12c32781a1033a) (w 0x7ec2aa4183801a 0xf244c541858eca 0x5ec16e84390afe 0x42c1db82070242)) (q (w 0x83c3298183030a 0x192c137817503a6 0x47c0d185eb00d2 0x12c32781a1033a) (w 0x943688647001a 0x42c35e895282eb 0x68c2f5801709fe 0x60e006804b0c9e))))) (q (q (q (q (w 0x15b437482dd0591 0x17ac00b826f067a 0x34025864f0346 0x21401286d10c8e) (w 0x1a432582950306 0x13fc37f417582ea 0x61602e82028307 0xe7c32681eb0ca9)) (q (w 0x1cac396829b072a 0x6840ce811f002e 0x636006804b0c9e 0x63432889d310b9) (w 0x191c324861504de 0x6cc06e8079019a 0x192c01280090ae2 0x6840ce811f00d2))) (q (q (w 0x304006804b0c9e 0xbc435041fb82ea 0x940da80170946 0x193c0d0819d023e) (w 0x80c0ef800d0096 0x67408f8025036a 0x34025864f0342 0x27c412342af8c2a)) (q (w 0x91e0128317062a 0x25e2160c26f0319 0xb0432382c38772 0x18541578651048e) (w 0x38406781970c92 0x192c0fd80070082 0x7ee0ba80c100d2 0x13b42df84a90949)))) (q (q (q (w 0x227c32a8241073e 0x15d438183e30792 0x4840fe86510b32 0x18540c6856d0ad2) (w 0x9bc19e81970c92 0x191c02080e1019e 0x7ec04280ab0eca 0x5c27f81750182)) (q (w 0x47c034864b004a 0x12c32781a1033a 0x6cc1034017801a 0x5c34e81810142) (w 0x6840ce811f004a 0x36006804b0c9e 0x3400181310075 0x3602589c1004a))) (q (q (w 0x20403e831f017d 0x960ad89be802f 0x120201dc09f0405 0x6f4369404b885e) (w 0x20622b84fa80d3 0x5d622b84c311f9 0x1a020c6c1b1023d 0xf520fdc6850956)) (q (w 0xc1c24f42479036 0xb06233893a855f 0x8f411d824b0319 0x15602a8196862f) (w 0xc6621a88d5086d 0x8da08bc1170781 0x7c101438f837a 0x80a1d8c1bd116e)))))) (q (q (q (q (q (w 0xef600f812d031a 0x20221fdc4c309ed 0x215427c442389fe 0xa143cc44258a9e) (w 0x139221bc349069a 0x65a146c28d0516 0x11ac21c446f8262 0x1b04235876c8873)) (q (w 0x11840bb843288eb 0x1236052820288fb 0x2642252c1330401 0x4bc0c644c385e2) (w 0x13b22a7c203040a 0x13922aec37b10ae 0xffa2b8c4df126a 0x83c47143ff878e))) (q (q (w 0x16ae12482388b47 0x16ce10881270409 0x137a2dfc15712bd 0x12431b45c3896a) (w 0x18f4320863b0c72 0x197e231876e8093 0x1a5e09081530321 0x1aba34cc50f0ba9)) (q (w 0x340f646bf8a1e 0x1b3600686ae83db 0xe32369c46507d9 0xed4183879d086e) (w 0xa1c148868a8dff 0xa0c145868a8e0f 0x151600685448517 0x1cca345c1b9113d)))) (q (q (q (w 0x231a395c7cb0982 0x6f425147358952 0x27e43a386fa8eb3 0x1e1e02b893a8edf) (w 0x1aea3c5c11d0f51 0x5aa3c6c50905be 0x58c4d647938266 0x66c0cf811e8f33)) (q (w 0x1eae24589388f53 0x1f9e1f582831071 0x1ff61f6832f01dd 0x64a402c0d50011) (w 0x21563b6884582ca 0x22941fa898f04f5 0x1d0e029874290af 0x279242fc00d0d4d))) (q (q (w 0x67408f48718256 0x13aa452c1a11103 0x210c18844eb8bb2 0x107c1be45d9894e) (w 0x15d42ae441f89de 0xa3c24344ef8e06 0x6c4ab428f8526 0x229e1ce81ae8abb)) (q (w 0x1e0a18dc31b0965 0x12d427c44b3801a 0x15160d685448f07 0x9fa34cc2db0d31) (w 0xaae0a784670556 0x175245ec2db0fed 0x235600688c7873a 0x11ca470c75b0a09))))) (q (q (q (q (w 0xedc1c64473887a 0x124418d849491c7 0x23961e9822e8637 0x23ae22484630909) (w 0x1dc63b883d907e1 0x10d247ec15b0869 0x232a48dc16d02ee 0x1166242848708b2)) (q (w 0x25ca173c2e713c1 0x3d4100808308f2 0x76426348cb8266 0x76c27b49358ab2) (w 0xaae0d082aa9277 0x276a49dc1df1275 0xf2c24a49538106 0x25e64f3825e92af))) (q (q (w 0x23fa4c5c0950011 0x23fe38685c30522 0x170c3c1829110fd 0xa4427049918e1a) (w 0x233e46784c1082e 0x121a418c14f1061 0x109a174c40905d2 0x802204c80f0b42)) (q (w 0xf72213c1d503b6 0x49c49c426d84da 0xc9619284809387 0x96a43cc8790ca9) (w 0x25b411d49c582e6 0x276e16e86ae93a7 0x22ba4f0c24b023d 0xd3c3fd48af82c2)))) (q (q (q (w 0x27ae17c86a893cb 0x152229c4530869 0xedc30c405582c6 0x27b620a84e48c33) (w 0x18662b183a30c31 0x27c60bc817310e9 0x9ac1a982d70fd9 0x27fe14d864c8fdb)) (q (w 0x124a160c2c10c9d 0xd542fb47358e6a 0x247a501c4010782 0x247a502c6210bca) (w 0x28141d186891362 0x103c1f9491f9406 0x28161cd85d49407 0x137c193829106d9))) (q (q (w 0x1e0408f4a0789c2 0x104c0d384869413 0x55c0cd8192834f 0x1e3e3c786009417) (w 0x1602506c2dd0bd9 0x83408f44af895e 0x80c508c211141f 0x285612680809427)) (q (w 0x1f8250bc2db0c9d 0xb6c2d74a198736 0x286e401864e8b5f 0x284a50ec3b90c8d) (w 0x94c0404a13831a 0x23ac44a89688103 0x25a62818449086a 0x23aa50fc40709c9))))))) (q (q (q (q (q (q (w 0xec400448839106 0x47c0c685aa9443 0x22fe12588be9447 0x47a45cc2491171) (w 0x104c2724a2583b2 0x94c1d58998944f 0x28a6001827c9333 0x240a477c24d11dd)) (q (w 0x50c1f649038a06 0x32a515c503029e 0x1b603680010a56 0x215a065c29b0c39) (w 0x140c4aa452b8a06 0x25561db862a90af 0x289a516c3c907c5 0x12e42704a278432))) (q (q (w 0xbe424a4a2f842e 0x5e44de4a31835a 0xe6c33349bd8902 0x12e42cb4a338cfe) (w 0x28de3718614946b 0xe4251cc1a50bd5 0xed4324439185e2 0x192251dc29b0c8e)) (q (w 0xe7430a4a3d876e 0x290622a8816947f 0x47a377c6ef09d1 0x29160a58a4382da) (w 0x12821bac3750929 0x1792523c1d503c6 0x292635789b11022 0x24a2525ca0709f1)))) (q (q (q (w 0x148c2f24929841e 0xd74344452385ba 0xd5c33145e58c1e 0xb6c3494a4d8c1e) (w 0x181a349c3c10786 0x34411d4a4f86ae 0x198402f84ec94a3 0xd5c2c6405f8cc6)) (q (w 0x14d43b444ed8c8e 0x14d420a836c8cc3 0x226a20ac5c30e1a 0x1adc3404a53863a) (w 0x9a44844a558d0a 0x17cc2fa86a49213 0x1d52352c5f70d62 0x24cc4e747558d4e))) (q (q (w 0x1c342ca849e9267 0x12d42ac4a57896a 0x3c607886388ab3 0x170417082e314a5) (w 0x1a9c35f86ad0a1a 0x2543ed42e187f2 0x1f6e2a686be85c7 0x11c2263c4c71271)) (q (w 0x17e42f885f3087a 0x19c4255899a88e3 0x17c633986790cea 0x17ce097814b07d9) (w 0x99415188670d1d 0x182c1ab865c8ceb 0x17fc1ab86368d1f 0x17ec1ab861690cf))))) (q (q (q (q (w 0x2409b89948c2f 0x294e255850c9337 0x612416c9fd1059 0x35c45f41858156) (w 0x8960068224917f 0x88a113c00d044d 0x11b436f4223801a 0x1e1e23387868dbf)) (q (w 0x1862174c46505d1 0x83c39b461989ce 0xffe3ad83fe8e6f 0x254a465c46d1195) (w 0x4740ba49538a06 0x8ae006822a82eb 0x248a351c50f0d45 0x11ac02a49238a22))) (q (q (w 0x16be28885ae80ab 0x19d235dc5090d75 0xb7416542ff85fe 0xfe01f858a8ceb) (w 0x22d2352c2e50d49 0xaa4189832104ca 0x38c478890084cb 0x47a189c0ab01f6)) (q (w 0x31426648b582e2 0x36617880d8899b 0xcf4492826f0cc9 0x1c0c416805e91e3) (w 0x1a4c2c085830dee 0x49c235871680bf 0x20b60dd80088e2f 0x134c20c84ab0d0d)))) (q (q (q (w 0xb942c286a30d2a 0x170435244d38d92 0x1a1e35386af14aa 0x1e6231bc3550c6d) (w 0x4fc267479988d6 0xa3e1478028827f 0x24024fec46b0865 0x81437d813100b2)) (q (w 0x2ac0c2805d0376 0x89442c81ae9203 0x1a7a112c5430ae6 0x12ac1fc835d05ca) (w 0x190431d85ff0bd2 0x150e08d89c285cb 0xf32159c2b304cd 0x73c0c848598af6))) (q (q (w 0x1a0c1aa865c839f 0x18de31b86428cbb 0x19b24e1c2091179 0x4843a04a55873a) (w 0x4844d34a5984d2 0x12360dd848c934f 0x64208bc3a3022d 0x11c252dc1f7109e)) (q (w 0x248a238c3f90ee6 0x1a142fc85e50832 0x1a5435286ae8833 0xb9431f45e58bb6) (w 0x20a172c6430c8a 0x29438846a5824e 0x248e16d842c8e23 0x274e06f810f13a5)))))) (q (q (q (q (q (w 0x195432881170c29 0x1f6a52ec10f0c9e 0x294c32847db93ce 0x294e325864f0caa) (w 0x106452fc39b0c91 0x8fc0c7819900be 0x279c11e823b03fa 0x16406f810b010a)) (q (w 0x17c202fc00902c2 0x664290870308e2 0x173c0c785870b06 0x42c152823f03fa) (w 0x1642c58959047a 0x279c00480e302c2 0x297202fc64f00be 0x274c0c742a593ce))) (q (q (w 0x42c0b0823d03fa 0xa9402f441980ae 0xa9620c800880bf 0x1a8c2fa84d303f5) (w 0x82408580570a9a 0x17c3a380a101b6 0xa943ed805f93ce 0x15c34342a58e2a)) (q (w 0x28406d82090216 0x17c4f382a50e8e 0x45c087861280bf 0x191431f864105ca) (w 0x294c02f89e7001a 0x6243fa405f93ce 0x188c03484c9116e 0x1a628281bd0eb6)))) (q (q (q (w 0x3431a405f80be 0x45c12f864e822f 0x24044f3805f054b 0xb961ae860080bf) (w 0xa94034805f14a6 0x784102405f85ca 0x2405b809900b2 0xa9602f80b70e92)) (q (w 0xa9402f81110bc9 0x19a406c88d685cb 0x16341e583950c3e 0x19cc33d86ad1022) (w 0x1a140fd86811346 0x4fa06cc2a505ca 0x19341fc84ab087a 0x268c32586550ca2))) (q (q (w 0x17342e085a906b6 0xbc446c413f8d4e 0x268c04f83490cf6 0x19cc0fd86810cba) (w 0xa9406c834f027e 0x1d8a034c06900be 0x12ac24984cf0242 0x195432883f90e82)) (q (w 0x45c52940d98c96 0x1ec461413f80d2 0x171c06c41fb840e 0x203c2ed85c10ebe) (w 0xd2c13482f10d4e 0x191c04f834f0692 0x4fc02f811706aa 0x268c33d40d980d2))))) (q (q (q (q (w 0x364339868109fa 0xd2c13481fb0242 0xd54323809f0692 0x17c08b813f069e) (w 0x45c12f40d980d2 0x44c2a6413f80d2 0x1a1435f88110c3e 0x1a402f8117027e)) (q (w 0x1b54088854c8227 0x268c102863d0242 0x2dc322863f0c76 0x27c1a58269001a) (w 0x192450c864c822f 0xc1c17889a30caa 0x191c08b809f0692 0x364089834f06aa))) (q (q (w 0x191a02fc05f00d2 0x9b42ab40698486 0x744256851d0d22 0x1a7c21f84410b02) (w 0xb6c3bb83c50fee 0x11d409d864d0796 0x8f412681fd031a 0x3660b083f9046a)) (q (w 0x192421c89ff0305 0x35c07380430c2a 0x3660b080d90182 0x36400480a500d1) (w 0x1e9c45e40d9810a 0x9345114113824e 0x1a4448641178476 0xbc41e58581069a)))) (q (q (q (w 0x1a8432684230c8e 0x192421c839d12fe 0x35c07380430c2a 0x58408981170182) (w 0x270c101411387f2 0x36408980090376 0xe742b540d98c02 0x8f42d5884e8227)) (q (w 0x19244bf86148277 0x4ec06080e501aa 0x36606c864a81ab 0x192c042809f00d1) (w 0xf041e584ae80d3 0x192421c839d0c9a 0x35c07380430c2a 0x5840908127022e))) (q (q (w 0x49c06a4043840a 0x6ec24681ff0c8e 0x192c03480430012 0x192c1fc80d9016e) (w 0x45c12684248087 0x6c4093884f023e 0xd2405b8203040a 0xd743238601013e)) (q (w 0x1944021834f06aa 0x1ea40c7404387ae 0x93c12481fd022a 0x37c02c8235047a) (w 0x45204fc1610e3a 0x42c12780d580ae 0x6ec05080db0472 0x80a04fc09f0012)))))))) (q (q (q (q (q (q (q (w 0x6f404f80b700d2 0x180405b803a80d3 0x1a41aa835d0c8e 0x18d402f8043037a) (w 0x288a01dc64f001a 0x8e2021c11702ba 0xd243234069905a 0x97c04fc34f06aa)) (q (w 0x35e004807100f2 0x42c368809912f1 0x229a06cc03b00b2 0x18d430a86490fd2) (w 0x191c055809f05e2 0x33c070825f06aa 0x36606c803b01be 0x191a08bc3010945))) (q (q (w 0x49c12f835511ba 0x4fe00481bb0276 0x27c1a58a5903f5 0xd5432380a51222) (w 0x171c004825f069e 0x17c09f864b0bb6 0x192202fc0d90076 0x35c02f409f947e)) (q (w 0x192201dc03b01b2 0x193a02fc64d0f7a 0x1b4201dc6530076 0xbe44ab40d780b2) (w 0x194427e864c81b3 0x1e8c133413f8c96 0x7fe0d086a483a3 0x162a136c10d1289)))) (q (q (q (w 0x25640348045000e 0xa963b0820480d3 0x2522172c07b105d 0xa2405f435b83b2) (w 0x1d4419c4289850a 0x1066359803a87f3 0x109632a83a30c29 0x206221cc07710c9)) (q (w 0x262436e443f864e 0x2542220c46303a2 0x1944324864d0796 0x11d618f826688e3) (w 0x8f2246c3370f35 0x12ec08b44ab82c2 0x12be262821e822f 0x12ee00380e70b15))) (q (q (w 0x8f2267c1530a4d 0x28c48b44d392c6 0x1f543dc84a08a3b 0x101c466452789c2) (w 0x161e12e823c8ad7 0x189a2c5c4490e51 0x641a545cf8f1e 0x142442845e5803a)) (q (w 0x19243268655087a 0x9f22f8c64f0c2a 0x2ac368834b0bca 0x17963e583c284fb) (w 0x17422fac0a912e5 0xee435946238972 0x246c15d88148c83 0xb6c2f24681856e))))) (q (q (q (q (w 0x1b1437383950c9e 0x1c222f2c641001a 0x1bbc1e6468780e6 0x1424327469f887a) (w 0x9e22f2c6410bca 0x179432a42798772 0x190616d86688bcb 0x1872350c29b0fd5)) (q (w 0x1a8e00687e1035e 0x14741a480ab12e9 0x203c2ba86a28d4b 0x15ec45346a3801a) (w 0x189a35fc2f10a96 0xd2a36ac5cf0d8e 0x9f405580e91452 0xbc4351864881d3))) (q (q (w 0xe5442383d50d4a 0x182213ec2210e66 0x1f84373867d1012 0x1be435646098d8a) (w 0x19241ca86088ddf 0xbc4304c10d0e66 0x9f442383d50d4a 0x1a4a13ec221001a)) (q (w 0x1ccc00686c50dce 0x21f417886a28d27 0x19a2349c7330d26 0x34349866d0d32) (w 0x19ea349c27d072a 0x1b143f086e71006 0xacc1788733072a 0xace00683ab0752)))) (q (q (q (w 0x21fc13a83610ddd 0x1ccc00683950566 0x179434983ab04fa 0x1a4c006860884eb) (w 0x9d41ea86a505e2 0x1cc25342758442 0xba213ec34912ea 0xee413a42b38346)) (q (w 0x1124231889484eb 0xafc44e83ac85d3 0x742304c89907a6 0x6bc401861f08c6) (w 0x203c36285750dce 0xbc419083ad0576 0x1ccc00683951032 0x986130890a83a3))) (q (q (w 0x182413081d10c91 0x11020e8c5e504ea 0xd7432786010136 0x1754168865305b6) (w 0xea439983950d5a 0x74413a800d106a 0xd2a0e8c3b90bca 0x9d6055850507d2)) (q (w 0x260c1a581db0605 0x1b64390811707ca 0x1f5426e870d04ea 0x128208bc51d096a) (w 0x45c1ea80e90db2 0x98438684b50a3a 0x3a62f281d10442 0x27dc250830b0e11)))))) (q (q (q (q (q (w 0x21fc206898907aa 0x1374386822101d2 0x3a62f281d1096a 0x86c28284291275) (w 0x95208bc0ab045e 0x1eb40ed84630e9a 0x88413089830f76 0xc843868835096a)) (q (w 0x9d6288864e8443 0xa1c4c48361022d 0x27dc11083ab10fe 0x1f5438680e9106a) (w 0x17940e884b509ba 0x1ccc35640e98772 0x3a41a7800d072a 0x74613a83c0822f))) (q (q (w 0xbc40d780cb06ed 0x15cc40d83d5093e 0xd3c35981d10b02 0x17940748117096a) (w 0x892065c3b9072a 0x32c32441af818a 0x45c1b185e510fe 0x23e425140cb81d2)) (q (w 0x104c3a6811f03aa 0x88625a86dd08c6 0x7442c081af0c29 0x8fc25a834f0442) (w 0xeb415d82b70c92 0x32c25a83271306 0x3a408b83950bca 0x3a408b836310fe)))) (q (q (q (w 0x6e442740cb8bca 0x45e457892681d3 0xf34018805100d9 0x1c942b982cb06ee) (w 0xa6c16e83c30b02 0x8ec074823880db 0x74609a888881d3 0x4de09b80ad0f81)) (q (w 0x280a110c2db0cf5 0x45a112c46d0256 0x21c208bc8af100a 0xa6c110428788da) (w 0x802110c2cf059a 0x4be0de85a3025e 0xee415dc0d11229 0xd8607b81168607))) (q (q (w 0x1eea1b1c1610011 0xd821d6c8190936 0x133c11d42bb8576 0x1a7c27480c10b9a) (w 0x18d21b0c43d0536 0xee41d780cb0576 0x32e06586348577 0xade15f82b70e3d)) (q (w 0x1a0215fc321087d 0xee44d143e588c6 0xdbc04d890887d3 0x15cc44582ef06ee) (w 0xb6c40185810e4a 0xafc327829b0772 0x19241dc881b0d66 0xfa41ca82610c9a))))) (q (q (q (q (w 0x93c1818116857f 0x45e06582bb057e 0x23fa06ac0d50215 0x165406a42bf8292) (w 0x127c4c287bb06ce 0x1acc40d83d5113a 0x45c13084b50196 0xee44d183b90576)) (q (w 0xd9e059898881ab 0x149c1b385031359 0x2644499845d07aa 0xd7c26e840d0822) (w 0x47a1b3c4b5049e 0x8bc228842f078e 0xeac4c887d306ce 0x23d4127887f096a))) (q (q (w 0x45c06a83ab0752 0xdda06ac2bb0196 0xe3a117c29b0bc2 0x47a1b3c8f70082) (w 0xd9c124824d025e 0x1d6418581370012 0x1654101412f896a 0xf5447785a30e1a)) (q (w 0x20040de8759025e 0x35408b80cb096a 0x29400440cb8576 0x11ba052c20712ee) (w 0x296c11e40198032 0x49c0c981070ede 0x1fba06ac5030322 0xb3c16a804f00a2)))) (q (q (q (w 0x13e137829b0b96 0x4e208bc04d0325 0x77c10d401b8036 0x208c3e683f0825f) (w 0xe641e14137881e 0x25bc0c742bb85a6 0x105a16ac16101ce 0x119c4a1430b9312)) (q (w 0xdbe0a4854286cf 0xea610789f50b2d 0x2582015c4650055 0x5dc01543ab88ae) (w 0x1641b343e9902e 0x100e06f840287e3 0x1e0212bc00704ad 0x13e220bc46b02c6))) (q (q (w 0x44c32344298b6e 0x28fa21fc0850156 0x4443004441821e 0x11c222ec35708a3) (w 0x194c2d081530f06 0x3441aa855b0476 0x18542b385cb049e 0xe6c1ce82dd0caa)) (q (w 0x107414d800d0c6a 0x11be1ca826f06e2 0x110623784410bd5 0x15dc37a845d0671) (w 0x9bc14d844106ee 0xe622088610072 0x90e32782430c95 0x2420181fd0aa9))))))) (q (q (q (q (q (q (w 0x194219cc0a1014e 0x1fec4bf82f10eb2 0x180408f835703be 0x80c10380b70286) (w 0x57c11981850c8e 0xe74060833909fe 0x38c32480d10c2a 0x19442778582830b)) (q (w 0x9344bf83c10caa 0x50c300811f06ae 0x81c11f80b7078e 0xe7427f82370406) (w 0x11762c08a1a8883 0xbe41bd85731052 0xce422081bd0ca2 0x34430a839d0182))) (q (q (w 0x6160c280e30c92 0x1744ca83b10625 0x37c06d81850c8e 0x4c436041858e2a) (w 0x61638a8185020e 0x194417c854106f5 0xc4e32480c10c8e 0x444300835712fd)) (q (w 0x30432883130bd6 0x189a189c6490c8e 0x1fb4326808b030a 0x1fec0c182f30536) (w 0x13fc071864906ae 0x2c060800d0c6a 0x2494324400b88a2 0xbce1aa87b4830b)))) (q (q (q (w 0xaa21d8c3cb0c95 0xe2072c0e500ea 0x11b41fa444185f2 0xf64220864b08a3) (w 0x80c098882c88df 0x171432644cf840a 0x18d41b882f90072 0x14bc2e044e9801a)) (q (w 0x1924274864a89df 0x101c239864e8a3b 0x6541f6819907ee 0x129a239c46d09fe) (w 0x68c3d8452791c2 0x180408a83570dca 0x1c4a7452f8c2a 0x18d4080807301b6))) (q (q (w 0x206c28e4541801a 0x149c003865107b2 0x3431a80db048a 0x1cc03a81010a82) (w 0x15e429084728a3b 0xf641bb864b0ca6 0x122c17c84410416 0x1692105c64d0536)) (q (w 0x65c1fa81530792 0x11ce01c864b08da 0x8b40d083610c9d 0x116c23c8197023e) (w 0xe6c00f80f909fe 0x156a290c00d0c6a 0x193c3ef843d110e 0x6e4254852108ce))))) (q (q (q (q (w 0xa6c27f84a7093e 0x18d41cd847305e2 0x192c28e869d001a 0x91c00f802108a2) (w 0x189c1cd820b0ca2 0x192432681010d3a 0x2404b8601003e 0x13bc268420b8a3a)) (q (w 0x12d432985cf06b2 0x11443a8849f0952 0x7c042833109fe 0x2401080970c02) (w 0x134610586550a3a 0x1a7423982f1048e 0x7c324864d0202 0x11ce28e80090042))) (q (q (w 0x7c239846f0ca1 0x192428e80090042 0x924214446f8c9a 0xfbc197811f0276) (w 0x1104325846d08b6 0x193434e865107b2 0xe2214c00d0c6a 0x1144268864b05e2)) (q (w 0x11bc1ca84290c9a 0x7c010820b0caa 0x147407c86490012 0x55200fc101048e) (w 0x1fbc4a884210886 0x1d3c2e58377079e 0x14cc2c787250ae6 0xf0c00085190b02)))) (q (q (q (w 0xb743f680510186 0x3414d80bb0b5a 0xbc245839d09fe 0x4342f58615120a) (w 0x192400f89930222 0x18d407c80850662 0x90a000c64d001a 0x99200fc46d08ce)) (q (w 0x40428e8331120a 0x3431a800101f2 0x17ac0d1864e805f 0xf1416e82db02ab) (w 0x7c37b84790b02 0x21427f835710d2 0xbc404b86010c4e 0x40428e80090552))) (q (q (w 0x7a105c00101f2 0x116c504424385e6 0x12d41d9424782c2 0x126c329879d071a) (w 0x7c12187d106aa 0x2d40dc82470eb6 0x264c11e80b7021a 0x4017820b02c2)) (q (w 0x147434e80850662 0x3431a80f90202 0x22a40dc811e8003 0x24f4122845b0f02) (w 0x3e4000816308d6 0x147400686350d3a 0x1e040c6823c8003 0x1c54084816108b6)))))) (q (q (q (q (q (w 0x14140068635014e 0x428e80a70012 0x147402c8008803f 0x10fa017c001014e) (w 0x13fc09b865306b2 0xf6432880990c02 0x192411e81fd0672 0x185419887c50976)) (q (w 0x1474004804701e6 0x1c5411d8503005e 0x3431a8001014e 0x11043254047803e) (w 0x12ec3248047016b 0x193428e80090662 0x140c3e286510672 0x40538715003e))) (q (q (w 0x2702023c00d0c6a 0xcf42b686e90fbe 0x214198875106ae 0x11c14a80990c02) (w 0x11b4000801f0c96 0x25b40c7401f803e 0x7c0fe83170086 0x1c54017823b047a)) (q (w 0x29c004800d0c6a 0x18d200fc51d0002 0x2400f800d02c2 0x628e8001014e) (w 0x38c1db85870215 0x7e000800d0c6a 0x3dc0bc84f312d5 0xaa40b1893d13fa)))) (q (q (q (w 0x70403d83d70ef2 0x42c02c869d003e 0x18d40718001076e 0x13fc14c401f801a) (w 0x192445d801e805f 0xf640c3814c8087 0xaa403d830d047a 0x16400f846d0086)) (q (w 0x38c085869d00b6 0x3431a8649076e 0x15fa00fc0010662 0xcc416587250b02) (w 0x10e16e801f06e2 0x1f9408680870c01 0x7c1ce83970c2a 0x14dc0e58492808f))) (q (q (w 0x1f9428c875d095a 0x21e14e84ff001a 0x21c032804706f5 0x9c437b8695124a) (w 0xe142c0858504d6 0xdc419883550afe 0x10c16e801f05f2 0x15fa021c75f0aea)) (q (w 0x160c00f83710662 0xfd2021c2dd0086 0x9ac04340478266 0x1bdc2da86951126) (w 0x1bac1e085810b0a 0x25fc1ce80c30112 0x18041aa86150226 0xbe427f8111021e))))) (q (q (q (q (w 0x7842aa4087803e 0x110427480030c9a 0x3431a864b07ae 0x226245801f0002) (w 0x532061c13503c1 0xb742b340f38662 0xfd413485051392 0x1b0432683d90536)) (q (w 0x134044846d0186 0x18d404385eb0086 0xbe42458001001a 0xcc41894043803e) (w 0x1854245801f06e2 0xe74006863501a2 0x3431a80d10c2a 0x1642744101803e))) (q (q (w 0x7c32583d70112 0x1b8c4af40898916 0x2ec11786150736 0x5342e281870c9a) (w 0xdc4198800d0c6a 0x1a74026846d003e 0x17ac16e805900b6 0x40c41a410980ae)) (q (w 0xbe4245810907b2 0x1862084c089003e 0x6a432a85af021e 0xfdc20388d10c9e) (w 0x66414383ed023e 0x1b040ca845b07b2 0x11b4084810b0186 0x3431a81010112)))) (q (q (q (w 0x10c329848b0002 0x17143488a2c8087 0x16b41e1864d0b02 0xe7400585eb05ba) (w 0x13fc06080d10c2a 0x7c1b8800d0c6a 0x9141ea41018006 0x1dfc08f81b9148e)) (q (w 0x40408580e90a06 0x78432587510252 0x419881210186 0xd82061c00d0c6a) (w 0x12a432a864f0736 0x47c24f87830342 0x17644ad82f1045a 0x13fc32583d50072))) (q (q (w 0x193400f83710662 0x18d422d81950d82 0x42c2818197001a 0x10c32880c30002) (w 0xa1c11680e88203 0xd3c3ba41098bb2 0x6840cf814909ca 0x251c2704113865e)) (q (w 0x47c47d84b90eae 0x25442d386e70226 0x54c08081090792 0x140c0ca845b032e) (w 0x7c1b883310216 0x30c360864d0002 0x3431a80430ca2 0x16b400585ea8203))))))))) (q (q (q (q (q (q (q (q (w 0x3040688615073a 0x193400f80050202 0x10c32880c30d82 0x2542084c00d0c6a) (w 0x1d3c2c785cb079e 0xc42c085190e4a 0x1c9c1e185ad00a2 0xb7427f800d00da)) (q (w 0xe6c1ce8a3680a3 0x4ec32a4113801a 0x444087819f0a5e 0x8fc08980510bd6) (w 0x246448e819502a6 0x40428180630382 0x193408487150216 0x3431a80c30d82))) (q (q (w 0x10c328801f0002 0x193408980508203 0x246448e824502a6 0x17ac03180db0382) (w 0x18d408080570d3a 0x10c328801f001a 0x40640d864a80c7 0x3431a80c30d81)) (q (w 0x1a7407d89188213 0x3431a81630212 0x1a740c389188213 0x30e00686350186) (w 0x17ac48e81130e4d 0x18d402680570d3a 0x289424f4137801a 0x17ac1e4819f094e)))) (q (q (q (w 0xbec3a7805112a2 0xf04375858105e2 0x7c14d865109fe 0x17ac3ee864e80a3) (w 0x13ec08781a10876 0x44c32a861501d2 0x664028839b073a 0x65c22d819502a6)) (q (w 0x30c09b810b0a06 0x3431a801f0002 0x424326865306aa 0x3a6021865100c6) (w 0x30406881830c29 0x3a409dc00d0c6a 0xd54084864d0536 0x194400f80630ca6))) (q (q (w 0x50c08f40438086 0x18e101816f03b6 0x6f43e087c511ee 0x60e006863501d3) (w 0x18d411e80630471 0x266c05a4063801a 0x18d40af815d0c9a 0x60c328801f001a)) (q (w 0x49c0c640b58002 0x3431a81bb016a 0x2d6000806303ee 0x63418b824d075d) (w 0x18c05a823b024e 0x7c1b8800d0c6a 0x42a031c0010086 0x3431a88db0d3a))))) (q (q (q (q (w 0x1eba05ac00100c6 0x74c05a85030d3a 0x18c46d8205040e 0x18e000800d0c6a) (w 0x2724326829b0dd5 0x16c09a810b0d82 0x18d4021839509fe 0x22400f82f9001a)) (q (w 0xf6407940b58002 0x3431a81e10d82 0x4328808908da 0x10c1ca872681e7) (w 0x21e04385eb003e 0x1c7c3a684f304b5 0x24f40db80f7054e 0x60e15b89050012))) (q (q (w 0x134043864d048a 0x7c1b880b501e6 0x11b400686350086 0x21e03186510112) (w 0x24f40c180051151 0x10c00f8371048a 0x224236800d0c6a 0x193a031c0630ca2)) (q (w 0xfb413484070d1a 0x2d6236813507ea 0x2d407981031035 0xa6c1bb85790dd2) (w 0x194c031864d07b2 0x194417c8089010e 0x18e0218395003e 0x1a74081825d1231)))) (q (q (q (w 0x21e006863500c6 0x116c0cb815300a1 0x4dc0858503032a 0x7c32983550186) (w 0x122c0008043072a 0x226006863500c6 0x2dc086870d075d 0x1441a783570c02)) (q (w 0x30c0ca819702a6 0x21c085850308b6 0xe5400f83710112 0x18c24580010086) (w 0x1932000c00d0c6a 0x603180010212 0x13a028c46b13d2 0x17ac37485cb05b2))) (q (q (w 0xf3400580390af2 0x3040218395003e 0x406886150e2a 0x3431a80510c9a) (w 0x600080fd0202 0x2e4fe844d1319 0x12ac00085d30c8d 0x25b408c89a4803f)) (q (w 0x173c3fb403992d6 0x192c04d86010ca6 0x119c32782db08da 0x10e00086470156) (w 0x13e52b88f30e19 0xd0c05e838d14bd 0x8d411f83b9069e 0x432380f90152)))))) (q (q (q (q (q (w 0xeb2028c00d0c6a 0x17ac08f805113da 0xe408780f70496 0x1934021804f0caa) (w 0x119c3ad846b0c9e 0x24140ea824708da 0x2a402e83b9046a 0x17d40b080ff01f2)) (q (w 0x191c055800d0c6a 0xbc44f240438002 0x14601187970696 0xe4c32485c513fd) (w 0x206c1eb871d052a 0x42c34e81c100f6 0x10c00086470772 0x11c2031c00d0c6a))) (q (q (w 0x19242e28113132e 0xe542ad87670b42 0xf5c031802f0596 0x17ac16e881b0c96) (w 0x1a7402b81c100f6 0x10c38e810b009a 0x18d400086470772 0xb6c160402f801a)) (q (w 0xa6c2d688250bd6 0x185411980fb0182 0xbc071864901a2 0x1e5a031c00d0c6a) (w 0x171436087b70b26 0x10c38e80630c9a 0x3ec07187150772 0x18d40008647005e)))) (q (q (q (w 0x44c11c402f801a 0x91432684ff00da 0x43c2f580eb005e 0x17aa021c00d0c6a) (w 0x193402680570176 0x19240218615048a 0x4323802f09a6 0x42a021c00d0c6a)) (q (w 0x18d41dc8043003e 0x4323802f001a 0x6543828470803f 0x68c3298a0b02a6) (w 0x108c32584670f0e 0x160430082790c9e 0x4441a782db0ef6 0x4ec41285790ae6))) (q (q (w 0x16b414d83cd0bd6 0x1c54060805d083a 0xe74000864701f6 0x38c32480d10c2a) (w 0xbe0068635003e 0xbc32680510d81 0x3ec30a8649073a 0x1c5406880e301f2)) (q (w 0x191c1dc801f0182 0x3427f86350002 0x7e10682028003 0xbe13a85970e65) (w 0x121423f84131101 0xa340a488808087 0x1304281832b112a 0x9d4281804309ee))))) (q (q (q (q (w 0x1ccc3e584f70982 0xbf415089308087 0x229c1be831b0246 0x16642bd85b907be) (w 0xf2c2a4854b0a8e 0x291c32881ad0966 0x1ccc265864d07aa 0x724325823f09ce)) (q (w 0x1f2c1288615018a 0x128c35f822680a3 0x10c421a83d702a6 0x243c32480c500a2) (w 0x138430a8395074a 0x76c12881d50efa 0xfdc209811f03c6 0x205c23f899f0756))) (q (q (w 0x9d43e587330a06 0x1382028c043047e 0x78c0ed877d06d6 0x104c0d0848080bb) (w 0x18e13a87330a06 0x79c1b3855d0321 0x140c0b9848102de 0x10c399827513e2)) (q (w 0x19440d7858080db 0x191c1ab872d077e 0x180406283b90d7a 0xdac32484e1042a) (w 0x8fc27a8395074a 0x140c0b9889505a2 0x27c4325824d0c6a 0x94c30a873304ea)))) (q (q (q (w 0x1b431387cb0086 0x10b451d82ca810f 0xf2c1ef859b0ac2 0x25a409081170c9a) (w 0x135c17386511272 0x189c04384bf096a 0x120432583f700da 0x5bc0b9824d13e2)) (q (w 0x17416882750a06 0x1b639987cb0086 0x1740368063023d 0x17602187cb0e66) (w 0x80c1a28099140d 0x18d427080510c4e 0x78c0ed81d50efa 0xeac209811f0492))) (q (q (w 0x9d4021805d08fe 0x10e3e587330a06 0x140c2098383090d 0xf2444f865080a3) (w 0x1dec37a8421124a 0x275202ec5790aee 0x1741bb82f105f2 0x19241ab808b0536)) (q (w 0xe541dc83b70c8e 0x83c30084f90c4e 0x1ccc10b81db03a6 0x9d4224864d0876) (w 0x17639587cb0086 0x14d4328886f1479 0x192c1ea864704ce 0xbc1a7835f0822))))))) (q (q (q (q (q (q (w 0x1cac02e84e109be 0x193422a843b0e66 0x1f2c02182750892 0x9a41f58750805f) (w 0x14fc19e405d8a06 0xfcc0d5826903de 0x14d418f83d50946 0x189c3a5808b04ce)) (q (w 0x5240a182130faa 0x13fc2e184b50412 0x104c22484550a06 0x1f2c22b802f023e) (w 0xd5c39982750086 0x193416882ee80c7 0x10c3e582750892 0x1944449856d0dd2))) (q (q (w 0xec2036c35700c6 0x12a40a0848f0da6 0x1d7c0368051090e 0x193428188930ad2) (w 0x115c017811f0826 0x11241ec83570e66 0xbe43e5804304ea 0xf6402e80630ca2)) (q (w 0x11241db864900c6 0x115c017811f0826 0x1ccc13a80430f96 0xda4513405d8c8e) (w 0x18041dc805c80c7 0x1154017811f00c6 0x1f2c021827508ae 0xbe41bf402f8e66)))) (q (q (q (w 0x1760ed84f88087 0x20da017c02f0a09 0xf1c46940638432 0x194425a866080db) (w 0x47c0b68958810f 0x9d4233802e8113 0x18040458626805f 0x2ee4fb84dc816b)) (q (w 0x2f625f888d061d 0xcaa061c2f9067d 0xad439440eb8892 0x6744d740f38862) (w 0x5bc27d40f988ce 0x3ee22b865f07ca 0x3fe24885b90bb5 0xfb2080c12712a5))) (q (q (w 0x140c077852b065e 0x44e2b7833e8213 0x128a08bc987101d 0x1dc2091c1e303aa) (w 0x1efc2ee413784d2 0x102c23284868277 0x6be0ed89368307 0x139200ec01d04f5)) (q (w 0x3e2097c4dd025e 0x142427541c993e2 0xb6c35d41cb887a 0x1c341b48a0683c7) (w 0x1e41c4831083fb 0x291c11c84a71086 0x5dc3cc420b8372 0x6c0c8422f82f2))))) (q (q (q (q (w 0x1ec0e2401b8326 0x71601786a680f7 0x8e608e84c1139d 0x6541f782830039) (w 0x119c205812b0306 0x4ee14d813a803b 0x155a0c1c73f00bd 0x172a121c35106a6)) (q (w 0x1c0449242518abe 0x4e212ec357078a 0x47a132c1970f02 0x263c39d427582e6) (w 0x14c0d4427988da 0x1d12029c083032e 0x8aa143c11908ae 0x6844ae4299835a))) (q (q (w 0x23ac0a586dc853b 0xa9e1278a508543 0x26aa15ac24f1099 0x93411b416782ce) (w 0x3fe1e580fe856f 0x1bd435684c30675 0x9bc06142c18bb6 0x19440c286468187)) (q (w 0xb2e053882c830b 0xb66335899d0ccd 0x1b12034c3b700d1 0x1ab2173c02f0002) (w 0x2514179c02f0002 0x15c4153811485fb 0x5cc08f814b033e 0x124c17c82d8822b)))) (q (q (q (w 0x16e439a8184854f 0xbe417385db0ade 0x194400086470c92 0x2140de81ab005e) (w 0xb520c2c0ab03f2 0xedc116803f022a 0x26406f818500d2 0x6c40dd81bd0156)) (q (w 0xfe165800303f2 0x15c2034c3230629 0x24d208ac2130826 0x25b406a41858a9e) (w 0x6c40ae88bf0476 0x61410240d581be 0x6f408f8213022a 0x35606a803f0362))) (q (q (w 0x32a08ac16313f9 0x1da20aec5030aca 0x6163e7849f0702 0x1a3a0d8c1b5003d) (w 0xb7c16641f985b6 0xb561078a348597 0x534001898f0171 0xdb216cc13308da)) (q (w 0x165c50f83290e96 0x49c0e7431388ca 0x104c1924315823e 0xc6e01f8204862f) (w 0x191c32880d90c91 0x194218fc64d0c96 0xbc326864b01fe 0x760d0801c81ff)))))) (q (q (q (q (q (w 0x121a191c11d10b5 0xd541e0432588ce 0xcae0d184868653 0xc9218dc31b0401) (w 0x29c08543258826 0xc6a053c0e300b6 0x7fa096c12d0426 0xed438841ff88ce)) (q (w 0xcfe25a849e8673 0x6121a1c4690ff1 0x834171415d82ba 0x74623681d0830b) (w 0x2532171c15907e1 0x143c20c434588da 0x39600380e48697 0x220a117c22f0229))) (q (q (w 0x1ffc17f42a18542 0x4fe000813e85ff 0x3fa123c0df048d 0xbc36a40ff8002) (w 0x2e235800a86c3 0x2f21b8c02f0d59 0x1b5c1b340bd89aa 0xdee0ad8467089a)) (q (w 0x4fa1a5c4cb0695 0x118c2c5413f805e 0xe0610788ce86fb 0x91a12fc51104bd) (w 0x41b0424780b2 0x2e0b1800a86c3 0x218a05ec4b50179 0x103c1ea4097812e)))) (q (q (q (w 0x39e07384aa8707 0x187a1a3c497068d 0xa9c39e438584be 0x128a153c1170ebe) (w 0xe6c30243898d0e 0xf141e18357149a 0x102c1a243318662 0x10d21c9c341023e)) (q (w 0xdec0ce84850b22 0x64a1d5c44d02b6 0x11fa1d6c76d08fa 0x112c0798485148a) (w 0x52c4ae40f38572 0x56c00d42b9868a 0x215a1a2c503023e 0x20aa1d6c503075a))) (q (q (w 0x27cc33741418282 0x3ce079837c875f 0x194c30088bd0c9d 0x97c34143b18c96) (w 0x1e0c0bc87c8876b 0x1c5c0a488b6877f 0x12f44f143cd824e 0xf7e09a859e879f)) (q (w 0xdae193836b125d 0x70a192c1a10649 0x2fa1f2c4b91066 0x11d425142938526) (w 0xd6e08f84bd06b6 0x402029c16500a5 0x12d43ea41018342 0xbc3f4818287df))))) (q (q (q (q (w 0x1884286861a8307 0x77c02e43f18c3e 0x141dc88a280bb 0x1ab429186ae87e7) (w 0x104e2d98a1287eb 0xaf643a82bd0055 0x1e0c38683ef1161 0x4017855e8833)) (q (w 0xbc3a88806883b 0xb7416644218002 0x10a614a87e28847 0x1062218c6cf0489) (w 0xa6c2104419877e 0xdf2210c6490c9a 0x10ee231844910ee 0x99a0fec4b503f9))) (q (q (w 0x203a21fc93f0d36 0x53c0c642a7854e 0x16ea103c205040e 0x1b243274441800a) (w 0x1d407444438bd6 0x6f43ec85d900f2 0x112e08d87a08893 0x1ff218cc44d0631)) (q (w 0x3ba228c98f026a 0x1102077c3ed029e 0xd1c447409d813a 0xee442482670506) (w 0x1cc4133889108ca 0xaf41af88530ba2 0xe242714347880e 0x11e236804686bf)))) (q (q (q (w 0x17a21c4c7c307c1 0xb321f6c1110802 0x4de0268181026e 0x28120c0c6b90ee5) (w 0x1fd426f44018a16 0x3aa1e3c163078e 0x51c0e740eb85d2 0x85410141478232)) (q (w 0xa74205804a85d3 0x1f9a14ec503003a 0xa72205c3e9080e 0x26407a429d8342) (w 0x118e000825e88ab 0xd2a232c0570329 0x23aa237c1310266 0x4d402a40eb81d6))) (q (q (w 0x8dc0b983fe80ab 0x11b40998191094a 0x1b040dd869c87ff 0x1dac00441bb8266) (w 0x9141ff80710032 0x11b40b181bb0dfa 0x4de1fb81368033 0x1bf4050869d0e75)) (q (w 0x6ec0b287648377 0x157c16541bb8dfa 0xa0c241864f07ff 0x15c134827b0bd6) (w 0x10bc0ca8739009a 0x20c40a0814f06f2 0x25cc4ca81d3043e 0xbc26588c50aaa)))))))) (q (q (q (q (q (q (q (w 0x6ec23681330002 0x11da13dc0b10032 0x17742d486e9026e 0x17ac0cc82df10be) (w 0xa0e0cd864f026f 0x56c05c8191114a 0x6cc49c8213023e 0x4cc000802f000e)) (q (w 0x640dd863508da 0x1bea003c27b0ca6 0x47410783a900a6 0x194c00381c70236) (w 0x6ec236813304f6 0x66c09b40078032 0x290c08f864f0e76 0x401781b3114a))) (q (q (w 0x641b781bb0c6a 0x14c04c88c280a7 0x6400386010266 0x74c108897080a7) (w 0x180402988cb0322 0x6ec2368133000e 0x275c0a78840800f 0x11b409988cb0322)) (q (w 0x47c0bb872280a7 0x6d4029814b1486 0x6ec099834307a6 0x47c0d9869c80a7) (w 0x67414140b98376 0x4017873b0172 0x64029836f0c6a 0x6cc3eb88c28173)))) (q (q (q (w 0xdbc05c81651486 0x14c0dd80190266 0x201c3af83748173 0x9a4324880f0456) (w 0x53c1e4873912ca 0x230c08f80771062 0x54c0ad804d03f6 0x6440ca868703a6)) (q (w 0x194400380b91196 0x18d40dd81ab00a6 0x4cc000802f0032 0x23b4166400788da) (w 0xbc07785dd0dd2 0x11c13481330002 0x1c1ec846d009a 0xce421540199196))) (q (q (w 0x11b4099814d059e 0x11c13480070c9a 0x6426d85dd0dd2 0x13436f8001005e) (w 0x1c1ec846d131e 0x263c50080091196 0xf64099817d007a 0x53200cc46d000e)) (q (w 0xc02080538da2 0x11b409980190b3e 0x11e200cc00707b2 0x63410382350be6) (w 0x640ab822d0466 0xf6436f846d0266 0x1c411a4019800e 0x5844278009084e))))) (q (q (q (q (w 0x2404a878a80e3 0xf4029407782d2 0x11b4418807100ee 0x6437e84a50042) (w 0x4cc00383d9008e 0x20c052814c807b 0x84099820f1486 0x129441880470dfa)) (q (w 0x11b400383d90032 0x1dc020803c80a7 0x84418807100a6 0x4cc00c86fd094a) (w 0x1c1ec804708da 0x6402c873a8033 0x1c1ec82790a2a 0x60416540218032))) (q (q (w 0x22940cd864f0bd6 0x3d437e81d3023e 0xae402681990042 0x9a400c873b0322) (w 0xf6436f804707ee 0x1c2368133005e 0x86114833c8033 0x4cc01ec9dd0031)) (q (w 0x401783fe808f 0x6a40a5873904d2 0x1cec0b685eb0c9e 0x11b40998047032a) (w 0x202c215840880a7 0x104368814d0792 0x1934000802f0006 0x11c39d800702a6)))) (q (q (q (w 0x1bf43b2846d0266 0x14c0d0811f036a 0x11c39d819502da 0x10600c846d0266) (w 0x1342cf87650f81 0x14e0a48a0e808f 0x15bc20482c70679 0xd640a686c50792)) (q (w 0xbc04280990c02 0xc0a9864d0002 0x4cc2368019008e 0x1c020804d0e76) (w 0x50442040718c8e 0x65439d80190dfa 0x6a203bc46d0266 0xd7a041c11f05aa))) (q (q (w 0x129424c849d0f9a 0x17cc0a58149044a 0x1dc03886530106 0x1c023800302c2) (w 0x65439d816d0032 0x11b40998041009a 0x6540558140800f 0x11e2368133009a)) (q (w 0x1c60da80ab0df9 0x5b40038047023e 0x104026873b032a 0x1e00c846d0266) (w 0x67c08f80710031 0x82020c0070336 0xd6436287550ade 0x180432980410c8e)))))) (q (q (q (q (q (w 0x2141048053041e 0x47c0da86fd094a 0x4017819b033e 0x652003c0070032) (w 0x1c2368133007a 0x66459864e800f 0x121a010c0c50c29 0x157c177403d828e)) (q (w 0x11e1e586a08083 0x1ca2029c24f0f09 0x20e2038c2eb1282 0xdda025c0710096) (w 0xe6438540718fca 0x25ec3284077872e 0x25607e87568107 0xfea052c1030329))) (q (q (w 0x1b8432840b98916 0x3d6081832e81df 0x194209bc4c90ca1 0xbc40641418942) (w 0x53e1db82a8828f 0x19420b4c0571079 0x188c08f417d87e6 0x56c1d6418187d2)) (q (w 0x6ee2f886348367 0xf620fdc50306c9 0x81e4398875089a 0x92112c02f0d89) (w 0xf4c1f24025833a 0x8ae18386508453 0x19420e3c48b038d 0x6e432841b5836a)))) (q (q (q (w 0x8b625c86508373 0x194211ac4bd0ca1 0xf4c328424f893e 0x9ee367865084f3) (w 0x1942141c48b07b1 0xbc1e242a98932 0xb1e01783c08573 0x1942165c4b50ca1)) (q (w 0xc1432842cd8602 0xb56245830e859f 0x194216fc30d0ca1 0xbc1e142eb8936) (w 0x6f60de865085df 0x1942180c4b70ca1 0x6fc32841c18382 0xc163828650837f))) (q (q (w 0xf5a183c7910ca1 0xbc363430d8916 0xcbe0178550861f 0x1fea19cc5890ca1) (w 0xbc3554343805e 0xd7e017850086b3 0x203a1b2c02f0bb5 0xbc2ee436f805e)) (q (w 0xe6601787e086eb 0x23121e0c85d0ca1 0x1da432843c38916 0xf4e46f8650878b) (w 0x19421ebc02f0bbd 0x25f432843d98a6a 0x70e0e1865087cb 0x24121f9c02f0d5d))))) (q (q (q (q (w 0x261432843fb8916 0x1026017889a87ff 0x1942213c02f09f9 0x1c84328442b923a) (w 0xabe157865088e3 0x5d2239c02f0ba9 0xe3c32841758916 0x11d64db8650871f)) (q (w 0x194223bc5c30ca1 0x122c024447992ea 0xa2e14586508093 0x194223ec6ff0ca1) (w 0x1c1c328447f8d16 0x107e017841e8903 0x1942241c70d0ca1 0x2394328448f8bb2))) (q (q (w 0x125e01788d48927 0x247a24cca210ca1 0x122c469449b805e 0x127e5238650893b) (w 0xb82250c02f0a89 0x122c26342e1805e 0x129601784cc8947 0x194220ac4150ca1)) (q (w 0xbc3aa44a78ab2 0xbde01782f68957 0x150a17fc48b05fd 0x122c09f44b58916) (w 0xee017803a827f 0x194225bc02f0dd5 0x32c32844398872 0x9f613e86508197)))) (q (q (q (w 0x194225cc02f0d51 0xbc15d42bf857e 0x12ee01789ea8577 0x1b225ec7c50ca1) (w 0xcfc328406d8916 0x12fe3988650867f 0x1942027c04f0ca1 0xbc14c420b8416)) (q (w 0x976017825c8533 0x194209dc02f0275 0xbc36641238246 0x94601782508983) (w 0xb02194c02f0651 0xbc19842c1805e 0xc7e245831e8663 0x3fa0aec15d0ca1))) (q (q (w 0x3a432840ff8916 0x130e24588aa81d3 0x2922263c48b1241 0xbc08b44c9805e) (w 0x1a62458068822f 0x1942191c48b0645 0xefc32844cd9226 0xfd601783f4877f)) (q (w 0x19420c1c48b0305 0xfbc32843cf879e 0xd6e1ad865087df 0xfb21e6c3cd0ca1) (w 0x7f432843ed805e 0x10fe21f865083fb 0xa9e245802f054d 0x272220c48b0881))))))) (q (q (q (q (w 0x1064328409d8916 0x10c621886508833 0x1ea18cc48b0631 0xd1c328407b8916) (w 0x134601789da868f 0x1942224c4490ca1 0xbc46344d391ce 0x136e01786ca89af)) (q (w 0x1942017c02f0081 0x28bc32840418302 0x6c60d886508303 0x1942103c48b040d) (w 0x40c0cb42298452 0x122e099850302b6 0xa2271c15b1449 0x1405f81450222))) (q (q (w 0xa60fb807300de 0x71c014806f0525 0xa610a892909ca 0x47a037c53d06c9) (w 0x11fc1ff82eb056e 0x2fe16681890eb6 0x2fc4a283430c91 0xd3c09480c10606)) (q (w 0x143cb84c705e2 0x8c0f4891501c6 0x17a011c0030772 0x8942bd80c105e2) (w 0xd3c1f940bf88d6 0x153405f881d0253 0x208432640bf88ce 0xc0c23580c1017e)))) (q (q (q (w 0x2fe1dc891501c6 0x25dc0e98233095d 0x173c1d84145840a 0x24542368467028a) (w 0x2a405f81110046 0xd220a2c3b900b6 0x207205ec4d5017a 0x2f4034815109b2)) (q (w 0x2f600289cf08e2 0x19041a482f10971 0x41b88473069e 0x2f20a8c467128a) (w 0x47c1a6802704ee 0x273c238823900d2 0x5fc0ab823102a2 0x119c3ad80c1000a))) (q (q (w 0x47a013c46d08d6 0x27640cd830b035e 0xc0c013818f046e 0x11b4233891501c6) (w 0x2fc0a2805b0046 0x137a013c3b90152 0xc2c512811f139a 0x8cc0c789d90336)) (w 0x11b42338915004e 0x16c05480bf0046 0x8e43d81450772 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63),(3,1892535),(5,9298217483319410794650),(6,516155),(10,8006850813222590808208),(11,527418073891008798754985894024),(12,23624286296),(13,8781686107067412463784),(14,1085494518957654185),(15,824258249557745814),(16,85768014356507),(17,14429937799),(18,132506923147430),(20,42041886221535592520729387290466631795),(21,1121528813870252208),(22,12483739711),(23,481935193276989502),(25,6936866361981906311838118422577222),(27,14295900304),(28,623978908260229530410198089862),(29,9150666050929243381894),(30,72846562335917168020291753),(31,1121499123834839191),(32,75264524642104469267742834),(33,12765664862997775466522),(35,109412398879118454434881627),(36,4746653365566915367323706623213582),(37,2687563784287006974579160858330716430006575246),(39,76473745587105728291856498),(40,9187577559522553233577),(41,1139531664554434669),(42,1058472918575620231),(46,139102986379445),(47,1558374128561045530),(48,828762948294213779),(49,136901614207129),(53,1751928294405693446),(54,6936818046562150465651),(55,2547774),(56,856682315837020055569858445318),(59,213311497658440),(61,950359589014364275),(64,1139543211641249949),(65,1017933926738837618),(67,76473745587107379774406770),(68,8080520683831147503784),(74,122608097370293),(75,122056126701703),(78,837770146273615987),(79,14631010397),(82,130856850423974),(83,999919526350348423),(90,100065759387671),(91,12416393279),(92,9335169523759611019379),(93,75264635318068610969821394),(97,12618090917005437362198),(101,121510666362994),(106,76171514118675878886400139),(107,118209782169739),(108,111829881547431942942285874),(114,8634076146022420242579),(115,120409074057355),(116,842273745968218226),(117,1139543212648005808),(118,1076478522535624838),(119,1139547609016713330),(120,981886983817895994),(121,76473450493254742402875572),(122,130857521897641),(124,132503769145517),(125,9335137998015013953709),(127,1053968764427460658),(128,1085490118092316841),(132,74962256293718163120111782),(137,1932092074401251350),(138,129758144512187),(139,522480784197009458),(145,115461405974642),(148,14563278910),(150,1121499123834757255),(151,9187523502580377649304),(155,9298276030114096889970),(157,486447589735514154),(158,891425031574052344718489616454),(159,1053968764359983142),(160,134155586650226),(163,463919145969762326),(166,8781690634858845749382),(167,1053962723422060682),(170,11879186448),(174,1099002568859426930),(179,129205234262155),(180,120406859235473),(181,130307094585510),(186,9335169526508390031475),(190,1035946121862733938),(192,1121515066619011186),(193,8634058074442594500634),(194,100617461899411),(198,842273747646120104),(211,9187564047073396727953),(215,136904768463029),(216,824258247879999602),(217,76171182131347190804332717),(218,100617462112370),(220,102816485367922),(221,9298240005717674639516),(222,102816619585650),(223,100617327632498),(224,102816350888050),(225,9187577556224219463794),(226,3383358),(228,1121528813870080173),(229,4612208498113751007292),(231,8781704123664945217702),(232,127005405356167),(240,6899834467178045816895),(241,563012083009437744),(245,1139543212648267957),(246,11437499272096421175334),(248,1139547061341700269),(252,1080981568514367569),(253,1040454121751445674),(254,76473745564587181741637746),(255,132503433453707),(259,5050916750347811115568139888599155),(261,8338932741693915963506),(272,12323506033797517328398),(273,1414163272303001642),(274,3506238),(275,1414163272302936090),(276,1121525515335147634),(277,120410953375858),(278,136905640812658),(279,129207784399021),(282,139104664068210),(284,9335174029561348718773),(289,224306345467980),(290,129205167079578),(291,130854434537611),(295,134155586912370),(296,3948067152569081397310),(299,130853696135307),(300,9335151509361906786461),(302,4243161012353412309014),(303,7584022590),(304,121510666248348),(306,8781686107067009581190),(310,138553096085597),(313,1504258905759424519),(314,103915929870504),(316,129208120270962),(317,842271545871089778),(318,559616001109942325397215953010),(319,1071985366658392233),(321,15705333875),(323,76473708761184222754242733),(324,7416487435122425118868),(325,986406529921523826),(326,136903225057464),(327,72846562074686396581355654),(332,517946396431958042),(334,8892389116448995983529),(335,139103993348269),(336,9335137998013805789329),(338,108205650081569638345097286),(339,579425459663488706752232800306),(340,134705409581170),(341,1139543209359646889),(342,1630361895557636173),(343,1099002568590942322),(345,132506654941329),(346,139100771729565),(348,23623041104),(349,23623065677),(350,1121528813870227632),(351,76473745650164368942637170),(352,67103463356118930945458198),(353,1035946125889290374),(354,8781686108717082607786),(355,23623073880),(357,139104933027954),(359,117112149532786),(362,981902380739747955),(364,8523413693229826498733),(367,120410684416114),(368,37481165033591828967522366),(369,16174653579),(370,116010826260627),(371,428),(372,1121496924475826326),(375,23623073872),(377,753752),(379,14020088505352482938909),(382,138553096110168),(383,589330491430671611160876916851),(384,136905641074802),(386,9187451427393482580082),(387,986406529451376754),(390,15436898419),(391,279253966913945622),(393,75264524642103368145567896),(394,71939720181067080051065004),(395,623997044324505270621484449961),(396,8892389100502721577075),(397,1121499123901980838),(399,111834272426527470155358258),(401,9334894774494520754291),(402,136905372598441),(404,193522167414871),(405,1085498367650955409),(407,4464503913093844582425),(408,12987642854854590390352),(411,139104597278893),(412,1121511768218574962),(415,1139547610090717298),(416,132506923581613),(418,71032878409036154950516904),(419,9187564043225575850098),(421,1035949972367917177),(428,544999332492329016),(429,626464158805286995980201558130),(431,3539006),(432,1116992773346967574),(433,102815814008966),(434,3440702),(435,132502762373262),(436,136903761952921),(437,8892402627797499715784),(439,3407934),(440,6174736446),(442,3473470),(444,130854300237993),(445,132506923147403),(446,9335137998015014060236),(448,76473745650164369345388712),(449,1121524965713928361),(450,1080949678381973532),(452,108208048433037489553850406),(453,1067475172176052429),(455,846779546565165170),(456,990912328102002771),(457,1085496718316552372),(460,481935743771099198),(466,139103053766856),(468,9187564043223428407462),(469,1085498367852363949),(470,76171182131347190804332714),(471,1135035763588563019),(472,1117024664419500088),(474,1117024657037000766),(478,6899911046515666509959),(479,1139547609687761010),(480,101167351881842),(481,1040433780785995891),(482,9003029041347177382002),(483,1121525515402305717),(486,1058448729051570290),(487,1139531664151781490),(489,1121515066753458290),(491,4243215057748501389374),(492,124259378307186),(495,71939720383730709999730823),(498,68312389450507019835555954),(500,1121528813870252205),(502,1585369333684207674),(503,1139547609419292786),(504,614090803520930393326292025372),(505,5906235454),(506,981870490338132030),(508,12618608891985278984274),(509,842273196212314227),(512,68725584298046),(513,129205167079563),(514,62128581705790),(516,7626493056676983223126425174900808),(517,75264524673637914204881069),(521,842273747176202390),(522,626472923849565622568469332082),(523,129205167005838),(524,1139547609688113266),(526,335),(527,7708172341677700124820318760296474),(528,1053968771273375758),(529,183623139598350),(530,16912711773),(531,4243233078742872473638),(532,914299449940525118),(533,846779544618819698),(534,1504258906229702670),(536,8670811972445465002098),(539,8191349782456284315798),(540,124255217016946),(541,9335137998015014084826),(543,1058472920589369458),(544,837770146072289395),(545,193530153795672),(546,102816485294234),(547,9335151511563212128460),(548,8338910223695779127410),(549,131953543487632),(552,9150666055327894225031),(553,8781708637711677890730),(554,127005942538393),(556,75264524673627467636146349),(557,1071959527262470286),(558,27650818140),(560,76171182144862937689718954),(561,925784),(562,130853696225425),(567,122058072973433),(568,1139547610090455154),(569,6174670910),(570,1139547610761625714),(571,1139547610493157490),(572,8338874179505261527154),(574,986406526230118514),(576,1049459124130619506),(577,1139547609419415666),(581,1058472920991850669),(582,9335151500564874297500),(583,8338910223695174844530),(585,9335174026812368273522),(587,50033148256285),(588,6899911046513921441906),(589,12987642871347533709399),(590,6936818044912748806259),(591,124257498996850),(592,517946946456313882),(593,5111783786803820583133962007117939),(594,409875950105747485),(595,76473745650164369412382834),(597,544992735422562360),(601,11585073225236054728730),(602,837770698042974323),(603,414381199403401290),(605,4243165518152533000218),(606,842273747041992818),(607,1139547610493419634),(608,5906235451),(609,6899902032168378056819),(610,101716235460750),(612,1134992877668728894),(614,1121520566325100658),(615,842274297670189194),(616,5906087953),(617,100616455217266),(619,50033148280861),(621,66526292607038),(625,1103511113335922856),(630,963839045841436697),(632,136355885326525),(643,37783396492987538130534425),(649,213856219643910),(651,124258908258418),(653,16175128795),(655,64986625826348284874268807),(658,3547451),(660,3350807),(661,8523413698179507732623),(662,222656742391880),(664,3350823),(668,3383607),(669,3039543),(670,3449143),(678,16107307089),(681,1080961228892078233),(683,224306009833544),(688,3514703),(689,138548934844507),(693,75264524673637914204905686),(695,3514711),(698,3416411),(701,3514715),(702,119311374590104),(710,68725584363582),(712,119860794843274),(714,119861331779735),(715,1121530463808970936),(719,8781704123664273883274),(720,3416427),(721,136901614297260),(725,1139513522210095258),(728,1540287703315832914),(729,100616656593046),(732,3449203),(735,103366643785875),(738,1058470171877269642),(739,3449191),(740,100948663637102303664816142),(743,136351656902713),(745,14429642890),(747,9187577558970179969174),(760,9298240005717674393659),(779,963856092365529116),(788,1004402780179947574),(792,1117010367546597430),(795,1117010367815032890),(800,131956025802833),(814,1117024663345430617),(815,1139543212648317098),(826,183623408033806),(838,183626025746502),(839,1080981568514555993),(843,130853695217703),(846,1196175),(856,1080990364070625361),(857,1974494),(858,100617260703894),(859,4612231017210124419128),(864,129205166981262),(865,101167351931015),(872,118209782169742),(877,139104596893867),(883,3514721),(884,3481935),(886,3416379),(888,76473745650166570851860680),(889,14698111110),(890,3449175),(891,3383639),(893,101167351873674),(894,127005875388566),(903,999919526350078094),(905,102814740201606),(908,1135033558256771143),(909,122056126677131),(910,122058341269643),(919,9298280537558256320614),(923,1121523862846480534),(925,127005875323022),(929,1071959527463723147),(930,74962293218737005958398120),(931,102816686727315),(932,842274297670213779),(936,15436791879),(937,136351858475181),(941,1958115),(943,3416435),(946,12282159242),(949,1071985919098314891),(950,1071985919098216587),(957,3481963),(958,139104060407989),(964,950362337122140307),(966,4612194984013313998865),(969,1067480120246591661),(970,85770296074299),(975,120410952851598),(978,851282596235452572),(980,12081045649),(981,6863017558368784269427),(985,128658296430691),(995,139104060383445),(1007,1504264404861640778),(1009,562999986703908926),(1010,3357685765020355543046),(1011,8781695141208057888977),(1013,13356005721448725102666),(1016,88860217178770492046499846),(1017,1085498363892015185),(1025,23623245916),(1033,100616656593031),(1037,1892574),(1039,1121530462130856089),(1043,75264487744112722557165768),(1046,842273747645841542),(1050,15772475614),(1051,1121498023584923801),(1052,8781695141208057888968),(1053,12323397936965328486480),(1055,27506272508045244336586758),(1058,1071985915742765195),(1059,16175128798),(1061,9335174027361318961352),(1063,102816418193576),(1066,1071985919098486923),(1067,8670987650769452613770),(1068,1932103070188789786),(1075,963872585039945786),(1077,1071953479747199122),(1078,1504261105521393678),(1082,1121528814205984944),(1084,138553095553086),(1087,139103053611165),(1088,132503232192680),(1090,132503232192657),(1097,12618090910408166268998),(1098,1085498367919333552),(1099,12619077197077225750535),(1104,183624683593798),(1106,16174710961),(1107,1558295504352665629),(1110,1139543212648243404),(1113,23623245912),(1114,130304208887976),(1116,139100906021032),(1120,1139544862318362829),(1124,136905572950073),(1128,1139547609687875765),(1137,120960977617050),(1140,225331384385906642157557702662),(1144,103371644061172647422779414),(1150,1071986469458493613),(1153,8892389112049942503569),(1155,120410684416142),(1159,121510599155912),(1169,1504264404861640718),(1170,12618090910408166268950),(1173,1139547609687883957),(1174,9335174031760506552529),(1181,139104060121269),(1182,129205234262170),(1186,138553096110173),(1187,981904030141407378),(1189,1085498363221254286),(1192,1630361895557619754),(1194,122607761047606),(1198,127005405561001),(1203,995415378779332754),(1216,8781690629910171271334),(1217,9335151499467107565724),(1221,824242854582894726),(1228,139101979648157),(1232,120409074057386),(1233,1925342),(1235,13208620921142909927527),(1236,16175194339),(1240,138548129792081),(1241,1612345848116207654),(1242,100617260572807),(1244,1117025214578606253),(1245,132502762340498),(1246,76171219038350535755800752),(1247,132502963699878),(1250,1135011022027235484),(1251,16644751449),(1253,100616522317962),(1255,9335151511563211866284),(1256,1139513522210095274),(1258,134154512908402),(1259,1071983720075231367),(1263,1139544862318485692),(1264,851283145991192733),(1267,136353804386393),(1271,14362542169),(1272,1121528813870096557),(1276,130854434504843),(1277,103366643851411),(1283,9187577548526832779416),(1285,1071959527262396558),(1286,119856431841361),(1288,101717107900569),(1290,1139543211641364653),(1291,1966161),(1294,1826902),(1295,1121528813870317752),(1298,134702188298408),(1301,1040455773703315625),(1304,111829881506892948957519927),(1305,1135035763588415581),(1308,132503030833168),(1310,1826906),(1312,9335174030110903369933),(1313,98967926169768),(1317,76473745668169972097417368),(1319,1035911484024758359),(1322,1117012562409136157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444573 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e21583630475 0x41cf88590449 0x2a6011800880d3 0x17e205ec0db01be) (w 0x3b205fc3af0cea 0x42c282818b0f12 0x2f405480a30772 0x160422140a38046)) (q (w 0x13941a780a9838a 0x3b6000814b06c2 0xd9429e81f50c4d 0x1314076818f0242) (w 0x43c12586b3023e 0x21402c80010072 0x6ac222871d0136 0x35c0b0823b047a))) (q (q (w 0xee401180bd0146 0x131402783608047 0x214282875b023e 0x6ac22283fb0136) (w 0xee438e8059047a 0x8ec011824d01ae 0x8e05e80a302c2 0x180432985cf0a0d)) (q (w 0x6a408785f0809f 0x47408d80230c6a 0x90420f82268147 0xbba05ec0c5073e) (w 0x7142c0839b05ba 0x17ac06bc023005a 0x195432480a30346 0x146c0f1864e8147)))) (q (q (q (w 0x8c32a802d0146 0x193a051c1990c9a 0x8c016878d0a36 0x1922076c1990c9a) (w 0x1ea42f580ed01ae 0x4ea051c6550146 0xd1c324864f087a 0x7cc0d685cf060e)) (q (w 0x4841b2853d03ea 0x64c0ca8153008a 0x21404d80a304ae 0x8c31a8655005a) (w 0x11602c864d08da 0x33c32480690c29 0x11438d80c101c2 0x11632686550772))) (q (q (w 0x11b4004869d07bd 0x26e16e847280d3 0x43c1cd80a38bd6 0x7142e680bd0c2a) (w 0xdbc37682250af6 0x108a05ec0230c6a 0x1341a685eb04d2 0x3743cf830902d2)) (q (w 0x158403480bd0c92 0x193402285d3044a 0x8c32a802d0772 0x992022c3b9106a) (w 0x11ac001805902ca 0x1be03781ec80d3 0x2f606d81b70b55 0xe02067c3550cd9))))) (q (q (q (q (w 0x6b407f40d78236 0x18fa070c62701bb 0x3c41b840ed84be 0x3fe06284ba81e3) (w 0x51608f81570645 0x54649286f506c9 0x4ac236819f08c9 0x26a40ce889482d3)) (q (w 0xdc20bfc3a508ae 0x191c329800106aa 0x11e20c7c3950313 0x1cc24484f10112) (w 0x120414582af0106 0x63c1dc822b086e 0x4740f383a502fe 0x2261d384570232))) (q (q (w 0x5fe23c84390719 0xd9437a83f90c8d 0x194c32383550002 0x26a40bf82f10456) (w 0x79c50a82870a06 0x115c04484fb02e6 0x1222044c3b7108e 0x5cc4258411125a)) (q (w 0xefc1658475074e 0x1222044c4570112 0x11cc16882dd1472 0xe541d2817f8822) (w 0x18d20c7c00108ae 0x12a4186865f01ba 0x285419b89f102de 0x22422b818f09f6)))) (q (q (q (w 0x5d2044c51b03e2 0x93405c40dd84a6 0x67443a416f823a 0x21fc22b817e831f) (w 0x5fe04083950002 0x45a0ccc2f90731 0x5fc06e41a985f2 0xca4065864681bb)) (q (w 0x13ec1ca81c50b02 0x224129845701ba 0x32e0bf86530002 0x1882051c0010145) (w 0x37623984db14aa 0x127207dc0fb06f9 0xf2c326895102a6 0x192431a864d049a))) (q (q (w 0xc3408e81e701f6 0x22400083750ef6 0x12a407040fb8c96 0x54c11f865f09ee) (w 0x192406282990942 0xc34044845703ce 0x316065861501f6 0x3ee22b818f02e9)) (q (w 0x8fc25980210c91 0x149406280cb01f6 0x86000808906be 0x18d2044c457031d) (w 0x314044816f0042 0x406e402188ae 0x103425f408985a2 0x32e1428980818b)))))) (q (q (q (q (q (w 0x4e4234869d1089 0x11f206ec0090236 0xf94041843900e6 0x20e37382e680e7) (w 0x47a07dc1a30579 0x137c19b8153881e 0x1294308416f940e 0x11ca0bac9550c52)) (q (w 0x7e41b8417f8a9a 0x26c2f6418f88e6 0x135c08686128137 0x47c010863f05b6) (w 0x8631283b70c72 0x8642a684db0c85 0x71e05b82ab02d2 0x101431e89df0c7d))) (q (q (w 0x77c31b83950732 0x2dc10b81db00ba 0xa0c01280ec83c7 0x85409982d90c6e) (w 0x71c0f18021023e 0x191c1db863905f2 0x1002010c0b70772 0x18dc35b41c785b6)) (q (w 0xa7441b41e38c86 0x71c31f83ab03c6 0x19141cd83990c7a 0x17fc17c80b70042) (w 0x8241db85030c72 0x1ada010c3b90c8e 0x71e006865306aa 0xa0a0f1c209042e)))) (q (q (q (w 0x4cc0a6811f0916 0xee428183c30422 0x5ac214843483d3 0x140c0ad82f9001a) (w 0x7b429d8a3083e7 0xf240f981210c4e 0x47c0ad83ab075a 0xee432383b70a06)) (q (w 0xbe400683990c9a 0x71c10c83b90c8e 0x191c10481e303d2 0x23c03841c78772) (w 0xd4c1a88575018e 0x10141b784bb061e 0x1c60d682f9001a 0x12b4449883f06ed))) (q (q (w 0x1bd42ba80c7011e 0xdbc25d830f022e 0x6b417c800d06ca 0x47c10b868906aa) (w 0x1c434283ab053a 0xe6433f82090a06 0x7a20f1c2f9001a 0xe6c0e341e9841a)) (q (w 0x7a60f48633038f 0xedc1dc826d03c5 0xee432381e9038e 0x8430083b70c92) (w 0xac14187e6838f 0xa0a0f1c40701d6 0x6540c8852b02b6 0x229c30841e98a06))))) (q (q (q (q (w 0x4840f689550c52 0x14f42ba810d03d2 0xee408f836506de 0x71422e41f3801a) (w 0x5dc27d8395001a 0x85c104821503e6 0x85c08f823f0432 0x1c432741f38432)) (q (w 0x13ec1ca86270c92 0xedc2a9817702e6 0x7b434b822280e3 0x14f43768627035a) (w 0x7cc038836506de 0xee432382090a06 0x1c610c8215001a 0x22040f189f1023d))) (q (q (w 0x180410b821900e2 0x71c01083b90a06 0x20e4086826080e3 0x24ec4ef847b0506) (w 0x47c0ed805d03be 0xedc1dc8503033a 0x44422541e38292 0x1e4c0b980b883db)) (q (w 0x78c0f6821d023e 0x7a408f41e38292 0x2e20f4c2110266 0x28ac4ae827f085e) (w 0x2e628181e9043a 0x7a43a9810d04a9 0x42205cc3b90172 0x7a62818191085e)))) (q (q (q (w 0x20e20f9c32105a9 0x64c130842f0836 0x140c03e8107019a 0x37404983b9076e) (w 0xee44e781e9026a 0x1932066c11d0236 0x44404dc09b0332 0x341dc8647076e)) (q (w 0x7cc06680eb072a 0x77c0e9893b03ba 0x2e410681db00ba 0x18041dc83b703c6) (w 0x360e3802100e2 0x28ac4ae81630505 0x8cc39d40218292 0x271403640718dfa))) (q (q (w 0x514036c84f0326 0x344082810700e2 0x1c604a80210a06 0x96c02b81c902fd) (w 0x140c45c894500da 0x87411d80b7076e 0x278403880950042 0x1c411d80950042)) (q (w 0x1b413a81fa80db 0x1c404a80210476 0x860108095109e 0x59c0af85910631) (w 0xfa420589f10506 0x1b61dc83b70a06 0x3600680210c01 0x1a12010c0010389))))))) (q (q (q (q (q (q (w 0xb444d8872f0656 0x47c0b4854c80e3 0xb4427283691482 0xae403888d102a6) (w 0xe6c01085811166 0x140c1ed82f3072a 0x97c2c6868480e3 0x55c03683230002)) (q (w 0x47a038c45500e2 0x15ac14183c7053a 0x140c0368a1f080e 0x1c4324406d8772) (w 0xad432a4071876e 0x11cc08b81ab013e 0x192417c84a90802 0x41dc86470a9a))) (q (q (w 0xd3c2708111076e 0x72036c06d00e2 0x16aa00ec29d0506 0x1c608e8a2501fa) (w 0xad40f2832d1305 0x25612484f9076e 0x11ec4fc89d70011 0x21419e40b78a06)) (q (w 0xfac41c82690512 0xb1c2c086f7016e 0x2de1dc86470a06 0x19b433e80010331) (w 0x191c1db80b706aa 0x75c141806d0772 0x13dc1ca8095036e 0x74124807109f2)))) (q (q (q (w 0x37c1fd40718772 0x4344a2809a812b 0x140c02d81351296 0xedc00083b90c8e) (w 0x44414780168137 0x111403e817b05aa 0x36c049807f036e 0x140c04d814d0012)) (q (w 0x7422a8095076e 0x5e03882830772 0x55c038c10306cd 0xee400e8017023e) (w 0x2409a86c0802f 0x47c222810701b6 0x7400b83ab02c6 0x2541dc83b70a06))) (q (q (w 0x1b04141401788aa 0x140c02d8451026a 0x1f608186c0803b 0x4ac08f810308b5) (w 0x2406d844500fa 0x251203ec50302c6 0x7840bf811f017a 0x40c086845b0222)) (q (w 0x4ac00480db0126 0x7403e82830212 0xedc281806d002e 0x180422a80950772) (w 0x16041f64017801a 0x18541ce81c501fe 0x191c0068455005a 0x28f41dc80b1002e))))) (q (q (q (q (w 0xb4078400d821a 0xb42528384802f 0x185c1ce818e803b 0x191c17c802d003a) (w 0x1b643380ec803b 0xb4036801d0c91 0xb61dc89ee803b 0x17ac05a82dd04b9)) (q (w 0xedc00386490c02 0x1b61dc8647001a 0x2202ac0550011 0x154141823908a2) (w 0x1ea404a824913f6 0x15603681a30a06 0xee41db810f0039 0x1b40d1800d00aa))) (q (q (w 0x1f6087806c80ab 0x1f403fc945031d 0x341db81a300aa 0x15600083b900da) (w 0x1fc12489fb0011 0x743a18a0b023e 0x15c28183b9076e 0x173c0378016803b)) (q (w 0xdac097406f93ce 0x12c22f88b500ba 0x21d41898407040e 0x140c0c980fb0056) (w 0x5d400b402b8566 0x4841db89e700de 0x1540878057032a 0xee4006806d0002)))) (q (q (q (w 0x13c32a40178a06 0x27ec2d5823f128a 0x47c07e8009036e 0xac00b87431416) (w 0x1540e8810f003a 0x3428183b70002 0x1b40b480570772 0x5e0d28312801b)) (q (w 0x1952006c0070019 0xedc387401d8f2a 0x12e05684408057 0x18d2027c1130449) (w 0x98c413401d803a 0x15603a85950622 0x1b61a783950831 0x47410783bd0635))) (q (q (w 0x1f622688fc80df 0xba203fc3d90789 0x4b408f409b944a 0x12a4464406f80de) (w 0x2c608b830f02a2 0x47a05bc1830c8d 0x58c20b845b088a 0xb3c13340b988d6)) (q (w 0x48c2708411128e 0x2f611681db035e 0x153427280010251 0x8640d0819f0296) (w 0x140c18280a4819b 0x2a2052c2190232 0x140c0008111062e 0x2941a782190232)))))) (q (q (q (q (q (w 0x3d423b40a5819a 0x29610c8503014a 0x2a620a838308ed 0x1bc4028816905d9) (w 0x140c065836d064e 0x50c16583ef0afa 0x1461dc80a50152 0xf52043c3b9010d)) (q (w 0x1461f7808700a2 0x1f1c217850306f1 0x2a61f7808700a2 0x10bc05484a70321) (w 0xafc04385030f8e 0x15f402888ad087e 0x21e1f783b9014a 0x7bc17881ab01dd))) (q (q (w 0x2a637b85390676 0x189c05485810031 0xee43238001016a 0xa4423b82090426) (w 0x144456808706da 0xee41f7834f0afa 0xee403f4019814a 0x6600c865480a3)) (q (w 0x6f424c840307a9 0x1fe1e083b90892 0x13b2043c0010b19 0x29400086010772) (w 0x190200cc6490032 0x2961b883f3073a 0xf5c33940a987e2 0x2d61db8669001a)))) (q (q (q (w 0xf54148890f08a5 0x11dc24186db03fa 0x140c16583bf02ba 0x17403c89668197) (w 0x8d40da820313aa 0x33621d81ea80f3 0x1da02ac055067d 0xdfc43680b100d6)) (q (w 0x9c419a862d0cee 0xbc12885750dd2 0xa6c1dd836f06ea 0xbe41a983550732) (w 0x12a40d4406b8002 0x18ec03181ad09c2 0x1a442b85c502b6 0xc3430386710cee))) (q (q (w 0xee432383b7001a 0xeec16440b18002 0x1ba43f280dd86ee 0xdd4046808f0aea) (w 0x2c4137804f06de 0xd5c1a98355069e 0x3403582f906a2 0x23600083b90c8e)) (q (w 0xb7413980670121 0x12a42f385290352 0xaec27081110aae 0x56c374858100c6) (w 0x215c0278375038a 0x18b4317826f00d2 0x1ac04686310bfa 0xd3c17c800d061a))))) (q (q (q (q (w 0xd441ab8353076e 0x18e00083b90c8e 0xff400988e90249 0xf441ee83e3027a) (w 0x14b4298858f0b3a 0xa5c14d826f0aae 0x15d42e386e901ba 0xdbc1b28375009e)) (q (w 0x9bc1a8835306aa 0x18c1dc86470002 0x153402685c88027 0x290c0ce819b032e) (w 0x13940ef811f068a 0xf8c1fb812109ba 0xf6c28183c907ba 0x19e1dc864704de))) (q (q (w 0x70c28b84e310ad 0x641ed806900ce 0xb4422c4067876e 0x167c026842d0442) (w 0x290c23c80050272 0x9bc281815702b2 0x145c51281d9099a 0x1ae1ed83d5049e)) (q (w 0x153401784010cfd 0x1ac00d88a50336 0x145c12781d9144a 0x6403383d5067e) (w 0x9bc1ed83b70a06 0xdd437483650b8e 0x194c00083b90c8e 0xd3c00982f105f6)))) (q (q (q (w 0xee4323835106aa 0xee44e3401380c6 0x1534088868e80cf 0x1a3416482d10082) (w 0xccc1db8019069e 0x19ea035c3b90c8e 0x10616882db0082 0x414d837308e6)) (q (w 0xedc00c834f00d6 0x1ae00083750dd2 0x116c28980c70c89 0x1340188077023e) (w 0x1064198886d0302 0xe541dd82710182 0xe643f180dd06fe 0xd4c281834f0536))) (q (q (w 0xdbc2ba83b70032 0x23600081c50b02 0xbbc1ca84191465 0x7142c0808d0082) (w 0x191c1a7806b083a 0x41db80190772 0x1162020c06300ce 0x1a341688673033a)) (q (w 0xbc419984cd005e 0x107414d811f011a 0x181c33883d50302 0xd5c281834f0082) (w 0x6400983b90c8e 0x41db806300ce 0xe4c0d9811e805f 0x6424982790452)))))))) (q (q (q (q (q (q (q (w 0x100433c4041876e 0x5dc0cd84750d62 0x47c1a283ab02e6 0xbc02086070302) (w 0x18c00980670032 0xedc281834f06ae 0x28f400083b90c8e 0xbe52786588027)) (q (w 0x2752020c5030755 0xc340df82670602 0x4c40048745112a 0x10415183870266) (w 0x1f41a08025033a 0x140c226811906f6 0x1061ab82b8804b 0xfea031c00107e5))) (q (q (w 0x19e28185c50ed6 0xd402480530275 0x186c28980310192 0x1f8c1ce80770cf2) (w 0x10c17c8399072a 0xa6c2b088970af6 0x15bc332889304d6 0x432c8671044a)) (q (w 0xc419a80dc8063 0x10c2b082f900ca 0x196414d82250af6 0xc600086710cca) (w 0xc4478810d005d 0xe642b7839d0c36 0x199432c82f9044a 0x3ca018c0010ce2)))) (q (q (q (w 0x6344e84035819a 0x4cc2694043823e 0x14e000832e8093 0xd92032c00106b1) (w 0x41b7406b8002 0x1f6000837480ef 0x109a046c00107ad 0x4239408f8002)) (q (w 0x2c600082e08123 0x21e2063c0010955 0x40a340c98002 0x37600081ca819b) (w 0x1322076c0010581 0x41fa40ef8002 0x3ce00083b481e3 0xa9a07ac0010305))) (q (q (w 0x426840fb8002 0x13e000804e81ff 0x2da081c0010801 0x405240b78002) (w 0x2a600080a8814b 0xbca000c0010169 0xee410540b5872a 0x41e011851e820b)) (q (w 0x2a084c3b904f9 0x119c1d5400b853e 0x1160f380448227 0x39a08bc3f7134d) (w 0x1b0c3a4800901aa 0xb944a340d5842a 0x39e1e98339041e 0xedc0128019023e))))) (q (q (q (q (w 0x46623585050772 0x1392091c1330751 0x10cc1a7819308f6 0x11ac0b2808d0eda) (w 0xc3433c83b70cde 0x404012811f0246 0x198c03086fb0232 0x168c1dc8101004a)) (q (w 0x4c2314025804a 0x286050817c80c3 0x8ea080c50310a9 0x1e9208cc16d02e6) (w 0x96427b81fb049a 0x48e099816b0db6 0x69a092c29f0365 0x74c4ea41298a06))) (q (q (w 0x524521412b83be 0x1282096c195032e 0x1fcc063401d803a 0x44047412f80c6) (w 0x9bc017400f801e 0x15bc3a888928023 0xee450e800d05ce 0x18b2017c649005a)) (q (w 0xba047c62b011a 0x1e410f402f876e 0x2214150831480f3 0x17dc31083cf0102) (w 0x1a241ca839d05a2 0x21c179806301fe 0x206281866d01e6 0x7fc0f883cf023d)))) (q (q (q (w 0x1bec3278395013e 0xf04003846305e6 0x554097409f8412 0x1c1d8846301fe) (w 0xbc0408503013e 0x20601680c9005a 0x1fc07486b500f1 0x6f420182790eca)) (q (w 0xf5203cc3b90892 0xee42248079000e 0xbc01680810192 0x22142434079876e) (w 0x734029862680ff 0x12c427380c880a7 0xc7429685bd00a6 0x173c06380650502))) (q (q (w 0xb417980630562 0xee403c8647005e 0x181a029c3b70ca6 0x180c016808d001a) (w 0x14c1db86050772 0xf3c1fb807e80cb 0xe5c2f185fb0812 0xb5c2e08395073a)) (q (w 0x182c16882d305ba 0x118c031802105e6 0xb428183b70c0a 0x14c27380650c1a) (w 0x21c1db860480cb 0x14c032860f005a 0x287c146801480a7 0x14c1dc83e9002e)))))) (q (q (q (q (q (w 0x5e1dc80e6802b 0x28940ea8a4b0191 0x46c47880850406 0x83c173856f023a) (w 0xb41dc8a1d00a6 0x22c4784065801a 0x15bc0328647011e 0xee4006802d05ce)) (q (w 0xa8438c4065876e 0x21c2f782d10002 0xc407f806308c6 0xb9c2b78893011a) (w 0xf2c51940798772 0x167422b8903027a 0x4a42968485023e 0x190416b82f5110a))) (q (q (w 0x16c42f688a105a2 0xbcc031846304de 0x140c03c866501fe 0x158402984cb005a) (w 0x1ac2e382e70ade 0xedc032800d143a 0xbc41ca84b680cb 0xd6a02ec12b00ba)) (q (w 0x120c503840d0afa 0xb41dc805d08ee 0x176029822d023a 0xe7414d83cf0c39) (w 0xb4179805d072a 0x17603280530452 0x6402e802d0191 0x176324806500a6)))) (q (q (q (w 0x14c1dc82cb02dd 0x21c030868480f3 0x1c10d801500f2 0x6402e811f005a) (w 0x56324805300ca 0x14c01680b5077d 0x561db801480bb 0x18c4a2810f1361)) (q (w 0x186016808705e6 0x22841d082d70065 0xbcc03186f50dd2 0xce137806b00fa) (w 0x18432b86650cde 0x5402e802d0772 0x6400b8061823e 0x1e61db806500a6))) (q (q (w 0x8b41dc88c10179 0x18c1ca8a171256 0x1fe029802d05e6 0x19e4319808b0199) (w 0x1992040c3b90c8e 0x1fc04080870066 0x1e41dc8647005a 0x640308065002a)) (q (w 0x561db806500a6 0x1ac04586f511e1 0x1fc08f4033811e 0x64043860f00ba) (w 0x54029802d0c0a 0x1df200ac3b7005e 0x20c24d402d889e 0x191c00a8111021a))))) (q (q (q (q (w 0xc3428180350772 0x26ca017c3b7001a 0x21c03586650b8e 0x1cdc40f83f7069e) (w 0x81408f81d90242 0x26401284b50406 0x191c00a8341042a 0xc3428180350772)) (q (w 0x140c01a80c8804b 0x340128013061a 0x104a012c3b7005e 0x54033802f8132) (w 0xd040128035876e 0x402012c00d061a 0x5404c85b30aa6 0x16cc08f81850012))) (q (q (w 0x49404e80150132 0x14e00a800d061a 0x4c000c4630001 0x191c012805300bb) (w 0xd2012c3b70772 0x341868025045e 0x5410884b4804b 0x7c0d580d8806b)) (q (w 0x191c1aa811f0cfa 0x7e00a80350772 0xd3c00f809b103d 0x1d7c01a8647011a) (w 0x541dc809900ee 0x9bc1e582a4803f 0x191c00f86671422 0xee404c806b0b8e)))) (q (q (q (w 0x5c4038401f802a 0x12a41c440359372 0x6ac09080fb04de 0xd410a82e90f56) (w 0xc404c801f023a 0x1ac2e380150c8e 0x3401283b70772 0x10b43f983e0806b)) (q (w 0x52029c50304de 0x45c4de402f805e 0x3e40ab89bf049a 0x196432d802f033a) (w 0xee403585c70a06 0x1584029803080c3 0xee403585c705ce 0x4842818193009a))) (q (q (w 0xbc0ab819d137e 0x3544dc405380c2 0x5407c824d02f2 0x3401a802f00a6) (w 0x234506402f804a 0xc4009811100c6 0x191c012800d002a 0xf2017c3b9005e)) (q (w 0xba01ac5030342 0xa6c3ef402f876e 0xd5432e80cf0cfa 0x1eac01484a2807b) (w 0xd3c01e821505d2 0xc41738561002a 0x47400083b90c8e 0x5404c8647003e))))))) (q (q (q (q (q (q (w 0x61dc83b70062 0xee401e8215099d 0x91c50e8463002a 0x43278413023a) (w 0x140c1db80990062 0xbc1738561002a 0x601283b9001a 0x4323802f00b9)) (q (w 0x6d410040018772 0x400a8133041a 0x85c1168596801b 0x262a00fc001002a) (w 0x542d9881303fe 0xa61aa80b0804b 0x266443f83690189 0xbe0008015077e))) (q (q (w 0x9402489bb023d 0xc60008133001a 0x4c00a811101e1 0x52018c031007b) (w 0x4340184053821a 0x29430a4031802a 0x8d40ae84f880bb 0x172030c001093e)) (q (w 0x34086805d8026 0x4b2006c031002a 0x4cc22a80490d3a 0x17400080150a06) (w 0x360298031001a 0x400a80990361 0x3ba018c053007a 0x68400980eb0222)))) (q (q (q (w 0x44c08f8255004a 0x272a024c031002a 0x26e409b816b037e 0x9408f82e303e2) (w 0x22401a40258002 0xee432381f1023e 0xbf4018800d0092 0x1241ea80250026)) (q (w 0x540868031001a 0x123425480a8804b 0xee44e382f3072a 0x96018800d004a) (w 0xee401289450311 0xc62a68062804b 0x9600a810d0049 0x1441f381ed039d))) (q (q (w 0x85c114801f09be 0x140c08e8181045a 0x7e01280150002 0x48c01ac01305e5) (w 0xefc1ca802f04c2 0x6400f811f0596 0x115200fc001004a 0x4c17e402f842a)) (q (w 0x7c0128015005e 0x2d4016401f80a6 0x184009836907aa 0x7c00a80170302) (w 0xc2016c001004a 0xb14009819d0336 0x47c36d80cb042a 0x5428182cb005a))))) (q (q (q (q (w 0x401280190772 0x4c17e801f803e 0x14c0008025002e 0x1b0c1e080088027) (w 0x260008015042a 0x47c1718945006a 0x7c00080190026 0x6ea00bc053004a)) (q (w 0x175c0ac82a9075a 0x85404c800905d2 0x64009811f002a 0x7c00b8001004a) (w 0x43400f8945006a 0xf341ea4009802a 0x4e00083b90892 0x6e41ea80fd0489))) (q (q (w 0x12f200bc001020a 0x540de89b50e26 0x3f408c40018002 0x47c0ab80010036) (w 0x62818017048e 0x3400080130079 0xedc00a810d0012 0x1412004c9a30003)) (q (w 0x4359400d8002 0x423782048027 0x4056834a802b 0x440d4015802a) (w 0x111c1c584f4802f 0x124424a84a905e2 0x6e1aa84628033 0x24200fc0010175)))) (q (q (q (w 0xbda012c46300da 0x62016c43d0746 0xbc400f40198002 0x1040398646803f) (w 0xc6000810a805f 0xea01ac00105fd 0x438e403b8002 0x12600080e4807b)) (q (w 0x29a028c00101d9 0x404b40538002 0x285c08186488003 0x1094051405d8caa) (w 0x1802030c10d0222 0x125c1ae8615021a 0x193c50b864908c6 0x6c32740638ca6))) (q (q (w 0x285c020401b8ca6 0x2441ca80188083 0x1ac2dc8a170f66 0x6631a8009035a) (w 0x1254254834f003d 0x1ecc070831f1166 0x842c080630c9e 0x79c00c806b0b72)) (q (w 0x6631a81ad0012 0x7606080d30039 0x125414a83950721 0x19343d987eb1006) (w 0x842c086550c9e 0x1dc2d0806b0b72 0x2400c81ad003a 0x6600c805d0c6a)))))) (q (q (q (q (q (w 0x193c32480470c99 0x6200ec64b0caa 0x229c30a4019802e 0x180432482f1021a) (w 0xd3c1ae80730212 0x194c01480b10c8e 0x18d40f384e70c96 0xb9c2bd83d50032)) (q (w 0x7e00b864f0012 0x7c3278a170049 0x285c017401f8032 0x1854086860100ba) (w 0x842c085cd005a 0x18d400c81e707aa 0x1954004864d0c9e 0x1043234019803e))) (q (q (w 0x185408680450c02 0x842c085cd005a 0x24326864f0c6a 0x4c00c801f0caa) (w 0x251c4b384188033 0x304379805e803f 0x2ac161883b05e2 0xb9c2bd85610096)) (q (w 0xa600c8627000e 0xf74298800f0fe1 0x1d441218923027e 0x1ecc15680290c8e) (w 0x16841a780090c9a 0x118c04885610b8e 0x192c173806b00ee 0x193c3138a17000e)))) (q (q (q (w 0x41c1d8400f8032 0x194c01d80150412 0x3c050869d0da2 0x5600c8627000e) (w 0x24402e80d30849 0x5450b800f004a 0x1c050869d0da2 0x1e00780190c4e)) (q (w 0x194c300802500c1 0x191c260835506ae 0x3c31a8a17000e 0x181a003c0130c9e) (w 0xcfa007c6050186 0x1ec0a74015803e 0x1c222823d07f6 0x7e0b180068033))) (q (q (w 0x1a012c27b000d 0x37c003402981c6 0xbe0688006805b 0x1a01dc0db000d) (w 0x55c00340418476 0x11e0b08006808b 0x1a025c1c1000d 0xfec003405d849a)) (q (w 0x1862e2800680bf 0x1a031c38f000d 0xf400340658b7e 0x19e3a38006807b) (w 0x1a035c93d000d 0x2c003406d848a 0x12602480068017 0x1a038c115000d))))) (q (q (q (q (w 0xc6c003405380a6 0xfe01f800680e7 0x1a03bc4c3000d 0x112400340798862) (w 0x206222800680ff 0x1a041c9a1000d 0x9c003408786c6 0x8e0118006804f)) (q (w 0x1a044c095000d 0x1bc003408b905a 0xae015800680df 0x1a046c0b9000d) (w 0x1ca003c05d0086 0x182021c213024e 0x182047c46b0ed6 0x17e186808f00be))) (q (q (w 0x1ca030ca331005 0x1140c3811f041e 0x1bc04340738086 0x1740324045808a) (w 0x62c006405d823e 0x4c00d400d920e 0x23200dc0230c8e 0x196034807900b6)) (q (w 0x1b402d80590115 0xdc1924069811a 0x13cc07b83b308c2 0x2c03888e3023e) (w 0xc3401a805700f6 0x234036806b0102 0x8c235801f00ca 0x53a005c0290036)))) (q (q (q (w 0x640448087001a 0xe2006c00b0052 0x20c08680b30906 0x14404380af069e) (w 0x191c01580850092 0x6601480270046 0x9416f80870105 0x3400c8059029e)) (q (w 0x3600580290036 0x191c027801100a1 0x53c01582f1010a 0x34001805b0002) (w 0xe01480230016 0xca005c05f00c9 0x134210400d86ae 0x8c001800b0062))) (q (q (w 0x24c04380768023 0x340088085001e 0x8c173856f0c8e 0x37403040118006) (w 0x50405f864f0952 0x94026805708e2 0x8fc009803d0062 0x43401c4019804e)) (q (w 0x21c247802500b2 0x145a00fc0230126 0x7c057804b00ea 0x4c013801900aa) (w 0xb9c2c085610022 0xf54011801b0042 0x3a008c0030016 0x43c2b1400d801a))))))))) (q (q (q (w 0x7e42a6864105e6 0x3400980150662 0x16c0008031010a 0x442c0856f000a) (w 0x2c1ea802105ce 0xc01186470036 0x2406080f48003 0x8c32380030002)) (q (w 0x153408881f8800b 0x544a2809105e6 0x241ea80050026 0xbc00180230036) (w 0xaa000c0010076 0xe02380730eca 0x20c01f803d0115 0x102001c0530006))) (q (q (w 0x35c02e8045000e 0x6c00080430026 0x1dec009801c800b 0x8c1ea807f00fa) (w 0x400d800300d2 0x19c37d4005800a 0x8c00480b6800f 0x5cc43540098182)) (q (w 0x1fc031811f0eb6 0x1c022820f0012 0x8c002802d0076 0x6c00080030086) (w 0x2e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h48 h55 h59 h61 h79 h80 h87 h95 h96 h112 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2444573 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1389 u95 95) u123 123),Z2664,(R (R Z3925 u32 32) u96 96)⟩,⟨Z489,(R u34 Z1811 34),(R Z2907 u128 128),Z4162⟩,⟨(R u80 (R u79 Z757 79) 80),Z2093,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u87 Z1161 87),Z2303,Z3758,(R u87 Z1161 87)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R (R Z2721 u55 55) u61 61),Z3959⟩,⟨(R u79 Z550 79),Z1872,(R (R Z2960 u123 123) u125 125),(R u79 Z550 79)⟩,⟨Z917,(R u98 Z2148 98),Z3335,Z917⟩,⟨(R u87 Z1215 87),(R u48 Z2341 48),Z3803,(R u87 Z1215 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1510,Z2757,Z4062⟩,⟨Z618,(R u98 Z1949 98),Z3004,Z618⟩,⟨(R u82 Z997 82),Z2197,Z3579,(R u82 Z997 82)⟩,⟨Z1280,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3858,Z1280⟩⟩,⟨⟨Z402,(R u98 Z1735 98),(R Z2805 u114 114),Z4122⟩,⟨(R u79 Z659 79),(R u48 Z2025 48),(R (R Z3120 u123 123) u128 128),(R u79 Z659 79)⟩,⟨(R u87 Z1063 87),Z2253,Z3686,(R u87 Z1063 87)⟩,⟨(R u82 Z1331 82),(R (R Z2619 u55 55) u59 59),Z3886,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1394,Z2679,Z3935⟩,⟨Z521,(R u98 Z1829 98),(R Z2911 u128 128),Z4167⟩,⟨(R u79 Z768 79),Z2103,(R u63 Z3266 63),(R u79 Z768 79)⟩,⟨(R u87 Z1168 87),Z2315,Z3762,(R u87 Z1168 87)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1472 u61 61),Z2727,Z4039⟩,⟨(R u79 Z556 79),(R (R Z1901 u97 97) u103 103),Z2965,(R u79 Z556 79)⟩,⟨(R u87 Z949 87),(R u98 Z2157 98),Z3430,(R u87 Z949 87)⟩,⟨(R Z1234 u96 96),Z2374,Z3826,(R Z1234 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1533,Z2781,(R (R Z4069 u32 32) u96 96)⟩,⟨Z638,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3017 u114 114),Z638⟩,⟨(R u82 Z1007 82),(R Z2219 u123 123),Z3594,(R u82 Z1007 82)⟩,⟨Z1288,Z2488,Z3863,Z1288⟩⟩,⟨⟨(R u1 Z421 1),Z1746,(R u127 Z2843 127),Z4129⟩,⟨Z669,Z2056,(R Z3198 u61 61),Z669⟩,⟨(R Z1074 u81 81),Z2265,Z3718,(R Z1074 u81 81)⟩,⟨Z1342,Z2626,Z3902,Z1342⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1428,Z2690,Z3944⟩,⟨(R Z533 u15 15),(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),(R Z533 u15 15)⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z2112 u97 97),(R u63 (R u48 Z3272 48) 63),(R u80 (R u79 Z808 79) 80)⟩,⟨(R (R u87 Z1177 87) u95 95),(R Z2327 u125 125),Z3774,(R (R u87 Z1177 87) u95 95)⟩⟩,⟨⟨(R u1 Z205 1),Z1481,(R Z2747 u125 125),Z4048⟩,⟨Z565,(R u34 Z1916 34),(R Z2990 u50 50),Z565⟩,⟨(R u87 Z960 87),Z2170,Z3506,(R u87 Z960 87)⟩,⟨Z1262,(R Z2379 u112 112),Z3830,Z1262⟩⟩,⟨⟨(R u39 Z307 39),Z1545,Z2788,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u79 Z647 79),Z2011,(R Z3094 u59 59),(R u79 Z647 79)⟩,⟨Z1021,(R u48 Z2224 48),Z3620,Z1021⟩,⟨(R u18 Z1303 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3875,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z1764 39),(R Z2880 u55 55),Z4153⟩,⟨(R u80 Z701 80),Z2064,Z3222,(R u80 Z701 80)⟩,⟨(R u82 Z1109 82),Z2276,Z3724,(R u82 Z1109 82)⟩,⟨(R Z1365 u59 59),(R Z2644 u123 123),Z3913,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1440,(R Z2697 u114 114),Z3951⟩,⟨(R u79 Z544 79),(R u39 Z1855 39),Z2947,(R u79 Z544 79)⟩,⟨(R u82 Z906 82),(R u34 Z2122 34),Z3325,(R u82 Z906 82)⟩,⟨Z1182,(R u48 Z2331 48),Z3789,Z1182⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1496 u95 95) u125 125),(R Z2752 u125 125),Z4055⟩,⟨(R u80 Z608 80),(R u98 Z1937 98),Z2995,(R u80 Z608 80)⟩,⟨(R Z967 u81 81),(R (R Z2191 u47 47) u59 59),Z3572,(R Z967 u81 81)⟩,⟨Z1268,(R u127 (R u79 Z2427 79) 127),Z3837,Z1268⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z1550 u96 96),Z2795,Z4118⟩,⟨Z654,(R u39 Z2018 39),Z3113,Z654⟩,⟨(R u87 Z1052 87),Z2233,Z3680,(R u87 Z1052 87)⟩,⟨(R u82 Z1323 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3882,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1792,Z2897,Z4157⟩,⟨(R u80 (R u79 Z751 79) 80),Z2076,(R (R Z3226 u125 125) u128 128),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1120 82),(R Z2298 u47 47),Z3738,(R u82 Z1120 82)⟩,⟨Z1370,Z2652,Z3917,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1390 u95 95) u123 123),Z2665,Z3929⟩,⟨(R Z510 u66 66),(R u98 Z1826 98),Z2908,Z4163⟩,⟨(R u80 (R u79 Z759 79) 80),Z2096,(R u127 Z3260 127),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u87 Z1162 87),Z2307,Z3759,(R u87 Z1162 87)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1469 u61 61),(R (R Z2722 u55 55) u61 61),Z3960⟩,⟨(R u79 Z551 79),Z1886,(R (R Z2961 u123 123) u125 125),(R u79 Z551 79)⟩,⟨Z937,(R u98 Z2151 98),Z3337,Z937⟩,⟨(R u87 Z1218 87),(R u48 Z2345 48),Z3805,(R u87 Z1218 87)⟩⟩,⟨⟨(R u65 Z238 65),Z1519,Z2763,Z4063⟩,⟨Z625,(R u98 Z1950 98),(R Z3013 u114 114),Z625⟩,⟨(R u82 Z998 82),Z2200,Z3589,(R u82 Z998 82)⟩,⟨(R Z1282 u81 81),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3859,(R Z1282 u81 81)⟩⟩,⟨⟨Z406,(R u98 Z1736 98),(R u127 Z2834 127),Z4123⟩,⟨(R u79 Z660 79),(R u48 Z2028 48),(R Z3121 u123 123),(R u79 Z660 79)⟩,⟨(R u87 Z1064 87),Z2257,Z3697,(R u87 Z1064 87)⟩,⟨(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3895,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z88,Z1404,Z2680,Z3936⟩,⟨Z522,(R u98 Z1836 98),Z2912,Z522⟩,⟨(R (R u79 Z776 79) u95 95),Z2106,(R u63 (R u48 Z3267 48) 63),(R (R u79 Z776 79) u95 95)⟩,⟨(R u87 Z1171 87),(R Z2323 u125 125),Z3763,(R u87 Z1171 87)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1473 u61 61),Z2729,Z4040⟩,⟨(R u79 Z557 79),(R (R Z1904 u97 97) u103 103),Z2966,(R u79 Z557 79)⟩,⟨(R u87 Z950 87),(R u98 Z2160 98),Z3445,(R u87 Z950 87)⟩,⟨Z1235,Z2375,Z3827,Z1235⟩⟩,⟨⟨(R Z299 u66 66),Z1534,Z2782,(R (R Z4073 u32 32) u96 96)⟩,⟨(R Z639 u15 15),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3071,(R Z639 u15 15)⟩,⟨(R u82 Z1009 82),(R Z2221 u123 123),Z3595,(R u82 Z1009 82)⟩,⟨(R u18 Z1290 18),Z2499,Z3866,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u39 Z1751 39),(R u127 (R u87 Z2847 87) 127),Z4130⟩,⟨Z671,(R (R Z2058 u103 103) u112 112),(R Z3199 u61 61),Z671⟩,⟨(R u18 Z1087 18),Z2269,Z3719,(R u18 Z1087 18)⟩,⟨Z1344,(R Z2641 u123 123),(R (R Z3903 u32 32) u96 96),Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1429,Z2691,Z3945⟩,⟨(R u79 Z539 79),(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),(R u79 Z539 79)⟩,⟨(R u80 Z814 80),(R Z2114 u97 97),Z3317,(R u80 Z814 80)⟩,⟨(R (R u87 Z1179 87) u95 95),(R Z2328 u125 125),Z3784,(R (R u87 Z1179 87) u95 95)⟩⟩,⟨⟨(R u1 Z207 1),Z1490,(R Z2748 u125 125),Z4049⟩,⟨(R u80 Z597 80),(R u34 Z1922 34),(R Z2991 u50 50),(R u80 Z597 80)⟩,⟨(R u87 Z961 87),Z2172,Z3521,(R u87 Z961 87)⟩,⟨Z1264,(R Z2381 u112 112),Z3831,Z1264⟩⟩,⟨⟨(R u87 Z329 87),Z1546,Z2789,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u79 Z648 79),(R u48 (R u39 Z2013 39) 48),(R Z3096 u59 59),(R u79 Z648 79)⟩,⟨Z1023,(R u48 Z2228 48),Z3632,Z1023⟩,⟨(R u82 Z1316 82),Z2525,Z3876,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u39 Z1765 39),(R Z2881 u55 55),Z4154⟩,⟨(R u80 Z711 80),Z2065,Z3223,(R u80 Z711 80)⟩,⟨(R u82 Z1113 82),Z2281,Z3733,(R u82 Z1113 82)⟩,⟨(R Z1366 u59 59),(R Z2645 u123 123),Z3914,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1441 u96 96),(R Z2699 u114 114),Z3955⟩,⟨(R u79 Z545 79),(R u39 Z1866 39),Z2948,(R u79 Z545 79)⟩,⟨(R u82 Z907 82),(R u34 Z2125 34),Z3327,(R u82 Z907 82)⟩,⟨(R u87 Z1211 87),(R u48 Z2332 48),Z3791,(R u87 Z1211 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1497 u95 95) u125 125),Z2753,Z4059⟩,⟨(R u80 Z610 80),(R u98 Z1942 98),Z2997,(R u80 Z610 80)⟩,⟨Z970,(R (R Z2193 u47 47) u59 59),Z3574,Z970⟩,⟨Z1273,(R u48 Z2446 48),Z3840,Z1273⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z1552 u96 96),Z2799,Z4119⟩,⟨(R u79 Z656 79),(R u48 (R u39 Z2019 39) 48),Z3117,(R u79 Z656 79)⟩,⟨(R u87 Z1053 87),(R u48 Z2235 48),Z3682,(R u87 Z1053 87)⟩,⟨(R u82 Z1325 82),Z2594,Z3883,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1794 u97 97) u103 103),Z2898,Z4158⟩,⟨(R u80 (R u79 Z752 79) 80),Z2077,(R (R Z3227 u125 125) u128 128),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u87 Z1156 87),(R (R Z2299 u47 47) u61 61),Z3739,(R u87 Z1156 87)⟩,⟨Z1375,Z2653,Z3918,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1392 u95 95) u123 123),(R Z2673 u50 50),Z3930⟩,⟨Z512,(R u98 Z1827 98),(R Z2909 u128 128),Z4164⟩,⟨(R u79 Z763 79),Z2100,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u79 Z763 79)⟩,⟨(R u87 Z1165 87),Z2309,Z3760,(R u87 Z1165 87)⟩⟩,⟨⟨Z139,(R Z1470 u61 61),(R (R Z2724 u55 55) u61 61),Z4034⟩,⟨Z554,Z1898,(R Z2962 u123 123),Z554⟩,⟨(R (R Z938 u17 17) u23 23),(R u98 Z2152 98),Z3339,(R (R Z938 u17 17) u23 23)⟩,⟨Z1224,Z2361,Z3806,Z1224⟩⟩,⟨⟨(R u65 Z239 65),Z1520,Z2767,Z4064⟩,⟨Z628,Z1955,(R Z3015 u114 114),Z628⟩,⟨(R u82 Z999 82),Z2203,Z3591,(R u82 Z999 82)⟩,⟨(R Z1285 u81 81),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3860,(R Z1285 u81 81)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1739 98),(R u127 Z2837 127),Z4127⟩,⟨Z663,(R u48 Z2031 48),(R (R Z3122 u123 123) u128 128),Z663⟩,⟨(R u87 Z1065 87),Z2258,Z3706,(R u87 Z1065 87)⟩,⟨Z1337,Z2623,Z3896,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1423,Z2681,Z3938⟩,⟨Z528,(R u98 Z1837 98),Z2920,Z528⟩,⟨(R u80 (R u79 Z804 79) 80),Z2109,(R u63 Z3269 63),(R u80 (R u79 Z804 79) 80)⟩,⟨(R u87 Z1174 87),(R Z2325 u125 125),Z3765,(R u87 Z1174 87)⟩⟩,⟨⟨(R Z193 u66 66),Z1478,Z2730,Z4044⟩,⟨Z558,(R u34 Z1910 34),Z2968,Z558⟩,⟨Z951,(R u98 Z2161 98),Z3488,Z951⟩,⟨Z1248,(R Z2377 u112 112),Z3828,Z1248⟩⟩,⟨⟨Z300,Z1535,Z2783,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u79 Z645 79),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3092 u59 59),(R u79 Z645 79)⟩,⟨(R u82 Z1010 82),(R Z2222 u123 123),Z3596,(R u82 Z1010 82)⟩,⟨(R u18 Z1297 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3873,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u39 Z1752 39),(R u127 (R u87 Z2850 87) 127),Z4131⟩,⟨(R u80 Z699 80),(R (R Z2059 u103 103) u112 112),(R Z3200 u61 61),(R u80 Z699 80)⟩,⟨(R u82 Z1103 82),(R Z2271 u112 112),Z3721,(R u82 Z1103 82)⟩,⟨(R Z1363 u59 59),(R Z2642 u123 123),Z3908,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1430,Z2693,(R (R Z3946 u32 32) u96 96)⟩,⟨Z541,Z1852,(R (R Z2938 u59 59) u61 61),Z541⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R Z2115 u97 97),Z3318,(R (R (R u80 Z829 80) u96 96) u112 112)⟩,⟨(R (R u87 Z1180 87) u95 95),Z2329,Z3786,(R (R u87 Z1180 87) u95 95)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1494 u95 95),(R Z2750 u125 125),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u80 Z598 80),(R u98 Z1932 98),Z2992,(R u80 Z598 80)⟩,⟨(R u87 Z962 87),Z2179,Z3553,(R u87 Z962 87)⟩,⟨Z1265,(R u127 Z2420 127),Z3833,Z1265⟩⟩,⟨⟨(R u87 Z332 87),(R Z1547 u96 96),Z2793,(R (R Z4078 u32 32) u96 96)⟩,⟨Z650,(R u39 Z2015 39),Z3111,Z650⟩,⟨(R (R Z1044 u17 17) u23 23),(R u48 Z2229 48),Z3639,(R (R Z1044 u17 17) u23 23)⟩,⟨(R u82 Z1319 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3880,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1780,(R Z2883 u55 55),Z4155⟩,⟨(R u80 Z712 80),Z2067,(R (R Z3224 u125 125) u128 128),(R u80 Z712 80)⟩,⟨(R u82 Z1114 82),Z2294,Z3735,(R u82 Z1114 82)⟩,⟨(R Z1367 u59 59),(R Z2646 u123 123),Z3915,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1442 u96 96),Z2700,Z3956⟩,⟨Z546,(R u39 Z1867 39),Z2958,Z546⟩,⟨(R u82 Z910 82),(R u34 Z2134 34),Z3328,(R u82 Z910 82)⟩,⟨(R u87 Z1212 87),(R u48 Z2333 48),Z3799,(R u87 Z1212 87)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),Z2755,Z4060⟩,⟨Z611,(R u98 Z1943 98),Z2998,Z611⟩,⟨(R u18 Z974 18),(R (R Z2195 u47 47) u59 59),Z3575,(R u18 Z974 18)⟩,⟨Z1274,(R u48 (R Z2456 u47 47) 48),Z3848,Z1274⟩⟩,⟨⟨Z353,(R u63 Z1566 63),(R Z2802 u114 114),Z4120⟩,⟨(R u79 Z657 79),(R u48 (R u39 Z2020 39) 48),(R (R Z3118 u123 123) u128 128),(R u79 Z657 79)⟩,⟨Z1057,(R u48 Z2242 48),Z3683,Z1057⟩,⟨(R u82 Z1328 82),(R (R Z2615 u55 55) u59 59),Z3884,(R u82 Z1328 82)⟩⟩,⟨⟨Z455,(R (R Z1795 u97 97) u103 103),Z2904,Z4160⟩,⟨(R u80 (R u79 Z754 79) 80),Z2083,(R Z3229 u128 128),(R u80 (R u79 Z754 79) 80)⟩,⟨(R u87 Z1158 87),(R (R Z2300 u47 47) u61 61),Z3741,(R u87 Z1158 87)⟩,⟨Z1381,Z2654,Z3923,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1393 u95 95) u123 123),Z2678,Z3934⟩,⟨Z516,(R u98 Z1828 98),(R Z2910 u128 128),Z4165⟩,⟨(R u79 Z765 79),Z2102,(R u63 Z3265 63),(R u79 Z765 79)⟩,⟨(R u87 Z1167 87),Z2313,Z3761,(R u87 Z1167 87)⟩⟩,⟨⟨Z173,(R Z1471 u61 61),(R (R Z2726 u55 55) u61 61),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u79 Z555 79),(R (R Z1900 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),(R u79 Z555 79)⟩,⟨(R u87 Z948 87),(R u98 Z2154 98),Z3341,(R u87 Z948 87)⟩,⟨Z1227,Z2363,Z3808,Z1227⟩⟩,⟨⟨Z244,Z1532,Z2768,(R (R Z4068 u32 32) u96 96)⟩,⟨Z637,(R u39 Z1971 39),(R Z3016 u114 114),Z637⟩,⟨(R u82 Z1000 82),(R Z2217 u123 123),Z3593,(R u82 Z1000 82)⟩,⟨(R Z1286 u81 81),(R u48 (R Z2461 u16 16) 48),Z3861,(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z420 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u87 Z2841 87) 127),Z4128⟩,⟨Z664,Z2053,Z3177,Z664⟩,⟨Z1069,Z2259,Z3716,Z1069⟩,⟨Z1341,Z2624,Z3901,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1424,Z2682,Z3939⟩,⟨Z532,(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61),Z532⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z2111 u97 97),(R u63 (R u48 Z3270 48) 63),(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R u87 Z1176 87) u95 95),(R Z2326 u125 125),Z3773,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨Z194,Z1479,Z2733,Z4045⟩,⟨Z562,(R u34 Z1911 34),Z2977,Z562⟩,⟨Z952,(R u98 Z2163 98),Z3496,Z952⟩,⟨(R Z1256 u17 17),(R Z2378 u112 112),Z3829,(R Z1256 u17 17)⟩⟩,⟨⟨(R u39 Z304 39),Z1536,Z2787,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u79 Z646 79),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3093 u59 59),(R u79 Z646 79)⟩,⟨(R u82 Z1011 82),Z2223,Z3613,(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3874,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z440 65),(R u39 Z1763 39),Z2859,Z4132⟩,⟨(R u80 Z700 80),(R (R Z2062 u103 103) u112 112),(R Z3201 u61 61),(R u80 Z700 80)⟩,⟨(R u82 Z1107 82),(R Z2275 u112 112),Z3722,(R u82 Z1107 82)⟩,⟨(R Z1364 u59 59),Z2643,Z3912,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1436,(R Z2696 u114 114),Z3950⟩,⟨(R u79 Z543 79),(R u39 Z1854 39),Z2946,(R u79 Z543 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2116 u97 97),Z3321,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R u87 Z1181 87) u95 95),(R u48 Z2330 48),Z3787,(R (R u87 Z1181 87) u95 95)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1495 u95 95) u125 125),(R Z2751 u125 125),Z4054⟩,⟨(R u80 Z603 80),(R u98 Z1936 98),Z2994,(R u80 Z603 80)⟩,⟨Z963,Z2185,Z3560,Z963⟩,⟨Z1267,(R u127 (R u79 Z2424 79) 127),Z3835,Z1267⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z1549 u96 96),Z2794,Z4114⟩,⟨Z652,(R u48 (R u39 Z2016 39) 48),Z3112,Z652⟩,⟨(R u87 Z1051 87),(R u48 Z2230 48),Z3641,(R u87 Z1051 87)⟩,⟨(R u82 Z1322 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3881,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1781,(R Z2884 u55 55),Z4156⟩,⟨(R u80 Z713 80),Z2074,(R (R Z3225 u125 125) u128 128),(R u80 Z713 80)⟩,⟨(R u82 Z1115 82),(R (R Z2297 u47 47) u61 61),Z3737,(R u82 Z1115 82)⟩,⟨Z1369,Z2647,Z3916,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1446 u96 96),Z2710,Z3957⟩,⟨Z548,(R u39 Z1868 39),(R (R Z2959 u123 123) u125 125),Z548⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2145 98),Z3333,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u87 Z1214 87),Z2339,Z3801,(R u87 Z1214 87)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z2756,Z4061⟩,⟨Z615,(R u98 Z1948 98),Z3003,Z615⟩,⟨(R u18 Z981 18),(R (R Z2196 u47 47) u59 59),Z3578,(R u18 Z981 18)⟩,⟨Z1277,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3854,Z1277⟩⟩,⟨⟨(R u80 Z393 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2804 u114 114),Z4121⟩,⟨(R u79 Z658 79),(R u39 Z2021 39),(R (R Z3119 u123 123) u128 128),(R u79 Z658 79)⟩,⟨Z1058,Z2252,Z3684,Z1058⟩,⟨(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z3885,(R u82 Z1329 82)⟩⟩,⟨⟨Z488,(R u34 Z1810 34),(R Z2906 u128 128),Z4161⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2089 u33 33),(R u63 Z3236 63),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u87 Z1159 87),(R (R Z2302 u47 47) u61 61),Z3756,(R u87 Z1159 87)⟩,⟨(R Z1388 u95 95),Z2655,Z3924,(R Z1388 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
