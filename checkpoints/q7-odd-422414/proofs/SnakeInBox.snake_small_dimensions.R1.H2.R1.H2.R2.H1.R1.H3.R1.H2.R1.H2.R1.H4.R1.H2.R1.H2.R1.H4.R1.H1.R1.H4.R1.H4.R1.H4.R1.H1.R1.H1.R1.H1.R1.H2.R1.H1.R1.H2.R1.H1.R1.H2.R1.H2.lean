import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2576098 : Store4 := (node (node (node (node (node (lf 90119) (lf 106114751766673) (lf 53332555817037) (lf 133050571571216)) (node (lf 122891) (lf 136901614297241) (lf 15906480301) (lf 827438)) (node (lf 119307280507029) (lf 98531217821732469624815622) (lf 3187075) (lf 138552827412566)) (node (lf 1384611) (lf 1744981) (lf 3440975) (lf 1384611))) (node (node (lf 2617368583) (lf 133603213598867) (lf 1008927826794610844) (lf 10201464856)) (node (lf 7674638247921714299016) (lf 3959840795) (lf 134156727894194) (lf 133053121708086)) (node (lf 3959644171) (lf 1663051) (lf 3359007) (lf 16643981413)) (node (lf 100066766635142) (lf 1540278906820018198) (lf 3539297) (lf 100066766635142))) (node (node (lf 92919001325703) (lf 1396146674501828630) (lf 13060808269526108487714) (lf 138548935098396)) (node (lf 86321931657363) (lf 1581121) (lf 1135043461982617780) (lf 13087801408)) (node (lf 990879889489084556) (lf 14832738445) (lf 3359023) (lf 990879889489084556)) (node (lf 15637749897) (lf 66526963769417) (lf 3375473) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 31339772715033) (lf 136904835670185) (lf 917539)) (node (lf 118207768879251) (lf 1728707) (lf 1024059) (lf 835651)) (node (lf 123705863905425) (lf 62128917192721) (lf 3408193) (lf 123705863905425)) (node (lf 15906250925) (lf 123709622395033) (lf 3342715) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 105564995944592) (lf 68725987057749) (lf 10200834072)) (node (lf 385039) (lf 106115288604825) (lf 1657386792527724592) (lf 16643981358)) (node (lf 6789122479188201341064) (lf 5436416071) (lf 3326211) (lf 917594)) (node (lf 1482925) (lf 14832804051) (lf 3359063) (lf 1482925))) (node (node (lf 9597689991) (lf 1482805) (lf 1843297) (lf 10469359644)) (node (lf 1204243) (lf 12550815914) (lf 66528306159669) (lf 12482797626)) (node (lf 102814874558603) (lf 13758980235) (lf 3490079) (lf 16643981414)) (node (lf 3825606697) (lf 118761685926086) (lf 3342691) (lf 3825606697))) (node (node (lf 1812045835) (lf 101717107957911) (lf 893029) (lf 12215148598)) (node (lf 954862087519248530) (lf 175926222979120) (lf 1693419988130267192) (lf 12885729344)) (node (lf 157231907782670) (lf 183623811153934) (lf 3522863) (lf 157231907782670)) (node (lf 102815948431499) (lf 136903762043093) (lf 3506545) (lf 102815948431499))) (node (node (lf 95118293082253) (lf 35737953443865) (lf 1941731) (lf 16643981347)) (node (lf 118209782145171) (lf 1646787) (lf 1702428836518117434) (lf 16241279043)) (node (lf 1008894837687255184) (lf 114912656949392) (lf 3522881) (lf 1008894837687255184)) (node (lf 1360113478899417102) (lf 8265118743802991411352) (lf 85771570872336) (lf 1360113478899417102)))) (node (node (node (lf 1335435) (lf 92487031319405306755432466) (lf 139103322218709) (lf 102264782405656)) (node (lf 9597698182) (lf 7084382990303170461848) (lf 7852679219) (lf 12214362166)) (node (lf 7969822190145161576584) (lf 15638012103) (lf 3514795) (lf 15033221216)) (node (lf 30239724199943) (lf 16443449557) (lf 3391835) (lf 30239724199943))) (node (node (lf 11208351879) (lf 4094107701) (lf 193520556769360) (lf 117658213859356)) (node (lf 10403094675) (lf 102816283967642) (lf 139104933028083) (lf 123157785346106)) (node (lf 1286173) (lf 7315529805) (lf 3260709) (lf 16912449648)) (node (lf 11879653543) (lf 1777753) (lf 3506535) (lf 11879653543))) (node (node (lf 2885902347) (lf 101167352037526) (lf 1612345848116297766) (lf 12886237248)) (node (lf 3691192343) (lf 12953452704) (lf 136904835801273) (lf 136352327729216)) (node (lf 157231907782670) (lf 6510223437) (lf 3359031) (lf 157231907782670)) (node (lf 4094009387) (lf 123709622509721) (lf 3342709) (lf 4094009387))) (node (node (lf 918828892453732493) (lf 106115288719541) (lf 1859755) (lf 12214255662)) (node (lf 963870385950048390) (lf 1745097) (lf 8389500989) (lf 16913031292)) (node (lf 352291) (lf 50033618231379) (lf 3293509) (lf 352291)) (node (lf 35737416622125) (lf 6241869899) (lf 102264245534736) (lf 35737416622125)))) (node (node (node (lf 873787397950750854) (lf 133603213615283) (lf 139103322218653) (lf 117657945423896)) (node (lf 97316511015053) (lf 1531963) (lf 134706483716275) (lf 123157516910646)) (node (lf 1946378251) (lf 15638143177) (lf 3522833) (lf 138553498501216)) (node (lf 88859811120682653817520134) (lf 1761367) (lf 3440993) (lf 88859811120682653817520134))) (node (node (lf 13356032135) (lf 16443154611) (lf 123709823844512) (lf 10469818396)) (node (lf 14161207443) (lf 35738221912093) (lf 139104664576181) (lf 133053390143546)) (node (lf 121506572230805) (lf 14832771277) (lf 3162411) (lf 121506572230805)) (node (lf 12416589993) (lf 66526426882121) (lf 3244397) (lf 12416589993))) (node (node (lf 10403045515) (lf 31339772813337) (lf 66528037642343) (lf 737315)) (node (lf 3691175955) (lf 680003) (lf 136904768684216) (lf 737347)) (node (lf 106113677893777) (lf 6510223377) (lf 3522871) (lf 106113677893777)) (node (lf 4094009357) (lf 136904298930389) (lf 3449251) (lf 4094009357))) (node (node (lf 3154255887) (lf 106115288719513) (lf 68727060930605) (lf 1597486)) (node (lf 48929945346057) (lf 5839069255) (lf 16980541660) (lf 14362132566)) (node (lf 1400995) (lf 133605092925651) (lf 3162443) (lf 1400995)) (node (lf 62126769446959) (lf 6107521051) (lf 9664413712) (lf 62126769446959))))) (node (node (node (node (lf 155659) (lf 106114751733905) (lf 68725987057755) (lf 136349106503696)) (node (lf 3154239499) (lf 106115288703129) (lf 139104127393965) (lf 835630)) (node (lf 101715631349911) (lf 118210990497927) (lf 3227907) (lf 15033172058)) (node (lf 1482915) (lf 6241853525) (lf 3457359) (lf 1482915))) (node (node (lf 4764852231) (lf 6863008549520194945170) (lf 1135030266232471708) (lf 133051108442136)) (node (lf 7674638256168252850316) (lf 3959775259) (lf 134156727763122) (lf 136351656640566)) (node (lf 6107389979) (lf 6107537483) (lf 3408159) (lf 16912449637)) (node (lf 1384489) (lf 119311441748167) (lf 3162467) (lf 1384489))) (node (node (lf 92919001391241) (lf 1396146674501730326) (lf 133056142262434) (lf 376867)) (node (lf 99516339658901) (lf 35738222010417) (lf 2039929) (lf 117660629778496)) (node (lf 990879889489035404) (lf 15906480269) (lf 3440943) (lf 990879889489035404)) (node (lf 8560118009301034123400) (lf 53332287234073) (lf 3441009) (lf 8560118009301034123400))) (node (node (lf 15944059559947) (lf 66524279136281) (lf 16644907208) (lf 1335408)) (node (lf 100615582834823) (lf 1859779) (lf 942171) (lf 1597542)) (node (lf 123708011454617) (lf 123709085556881) (lf 3440961) (lf 123708011454617)) (node (lf 15906218125) (lf 136904298930329) (lf 3416479) (lf 15906218125)))) (node (node (node (lf 1335431) (lf 105564995911824) (lf 68725987057741) (lf 10939990040)) (node (lf 79174434898054) (lf 136902151184553) (lf 1657386792259289136) (lf 16912449582)) (node (lf 7969714099905612644488) (lf 7047028807) (lf 3350935) (lf 16241279066)) (node (lf 98967590600866) (lf 16443416787) (lf 3424599) (lf 98967590600866))) (node (node (lf 11208302727) (lf 3825639475) (lf 1585320401323098192) (lf 100066027552796)) (node (lf 1812127763) (lf 12550815898) (lf 68727597867093) (lf 13087752250)) (node (lf 85772310036618) (lf 112163810721930) (lf 3522847) (lf 16912449638)) (node (lf 7046832169) (lf 118761685926038) (lf 3359079) (lf 7046832169))) (node (node (lf 1812062219) (lf 828762948696850582) (lf 958565) (lf 12482723875)) (node (lf 1237015) (lf 106115288670369) (lf 1693419988130136120) (lf 12885737536)) (node (lf 19193348118) (lf 183623811121166) (lf 3162419) (lf 19193348118)) (node (lf 12550774955) (lf 119311441764505) (lf 3539313) (lf 12550774955))) (node (node (lf 112710479126669) (lf 66524816023593) (lf 1941707) (lf 16644333688)) (node (lf 118209782145159) (lf 1679555) (lf 2072701) (lf 16241942642)) (node (lf 1008911880453062808) (lf 123159329734800) (lf 3547567) (lf 1008911880453062808)) (node (lf 1360113478899384334) (lf 9150562459341049888920) (lf 10939924496) (lf 1360113478899384334)))) (node (node (node (lf 1597579) (lf 102816619602099) (lf 123709890928797) (lf 105563317338136)) (node (lf 10035389090457605750796) (lf 9150449853405433594024) (lf 7718330451) (lf 13087719478)) (node (lf 7969822190145161560200) (lf 14564335817) (lf 3547567) (lf 15033303136)) (node (lf 56628540203047) (lf 16443482325) (lf 3539291) (lf 56628540203047))) (node (node (lf 13355835527) (lf 7852204085) (lf 123709890961569) (lf 10469720092)) (node (lf 12013707411) (lf 35738222026781) (lf 136905641320661) (lf 12483076154)) (node (lf 10478164998020038606868) (lf 7315628109) (lf 3326245) (lf 136355683172466)) (node (lf 12416524455) (lf 53332287348809) (lf 3539303) (lf 12416524455))) (node (node (lf 5033517067) (lf 100617260679318) (lf 1612345848116068390) (lf 1597603)) (node (lf 5838675991) (lf 106115221553312) (lf 136905574121688) (lf 138551351017536)) (node (lf 88521223381137) (lf 7583965261) (lf 3424567) (lf 88521223381137)) (node (lf 7315234859) (lf 136903762043081) (lf 3252619) (lf 7315234859))) (node (node (lf 1171471) (lf 101717107974297) (lf 129757540335786) (lf 12482723886)) (node (lf 1253401) (lf 1745101) (lf 8389369917) (lf 14362034262)) (node (lf 417827) (lf 63227757764691) (lf 3342661) (lf 417827)) (node (lf 62125695688749) (lf 6241869851) (lf 105562780467216) (lf 62125695688749)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 139103053717661) (lf 10201284632)) (node (lf 97317584773263) (lf 4094124075) (lf 134706483585203) (lf 12214640694)) (node (lf 3959660571) (lf 14564270217) (lf 3424537) (lf 835685)) (node (lf 100616656707719) (lf 1540279456911474758) (lf 3473761) (lf 100616656707719))) (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 123709823778976) (lf 10469900316)) (node (lf 12013756563) (lf 68723839311917) (lf 139104933028021) (lf 136351925076026)) (node (lf 121506572230797) (lf 15906513101) (lf 3195179) (lf 121506572230797)) (node (lf 11879653513) (lf 66526426882073) (lf 3309933) (lf 11879653513))) (node (node (lf 11476787339) (lf 35737953558569) (lf 62129454243913) (lf 1335386)) (node (lf 3691175943) (lf 811075) (lf 1121530463204868280) (lf 1597530)) (node (lf 123705863938193) (lf 7583965201) (lf 3277117) (lf 123705863938193)) (node (lf 7315365933) (lf 123709622493337) (lf 3539321) (lf 7315365933))) (node (node (lf 139279) (lf 136902151184567) (lf 13429788191944442740780) (lf 14362001454)) (node (lf 48932092846089) (lf 6912811079) (lf 16980476124) (lf 14362214486)) (node (lf 1466531) (lf 133605092909203) (lf 3244363) (lf 1466531)) (node (lf 62125695688721) (lf 12765561280206010400794) (lf 123154966773776) (lf 62125695688721))))) (node (node (node (node (lf 9518817198302440800262) (lf 105564995944616) (lf 53332555816989) (lf 138548129792016)) (node (lf 3154239495) (lf 136902151184565) (lf 1657386792527921232) (lf 917550)) (node (lf 119307817394327) (lf 109964519030918) (lf 3285391) (lf 827482)) (node (lf 1417385) (lf 7852466261) (lf 3490127) (lf 1417385))) (node (node (lf 2617434119) (lf 8929043885775664726162) (lf 1135030266232406172) (lf 136349643374616)) (node (lf 7674638256168252850312) (lf 102816351084699) (lf 133605831098546) (lf 138550679928886)) (node (lf 85232590957988797898440714) (lf 6107521035) (lf 3440927) (lf 917606)) (node (lf 3288670247) (lf 119311441748119) (lf 3228003) (lf 3288670247))) (node (node (lf 110511187435657) (lf 1396146124410372118) (lf 827491) (lf 1335342)) (node (lf 117108525703317) (lf 175926223011896) (lf 66527500640313) (lf 12885639232)) (node (lf 1812127759) (lf 5436432455) (lf 3457327) (lf 1812127759)) (node (lf 1400875) (lf 66526963769369) (lf 3457393) (lf 1400875))) (node (node (lf 24740957921293) (lf 35737953542169) (lf 16644907176) (lf 16241279011)) (node (lf 118207768879239) (lf 696397) (lf 942139) (lf 917571)) (node (lf 123708011454609) (lf 123709085524113) (lf 3473729) (lf 123708011454609)) (node (lf 1062946280693907596) (lf 136903761928345) (lf 3383707) (lf 1062946280693907596)))) (node (node (node (lf 1597575) (lf 1466419) (lf 53332555702301) (lf 10200924184)) (node (lf 9664848010) (lf 136902151184537) (lf 1990771) (lf 102266795671606)) (node (lf 7969822190145161576596) (lf 14027399367) (lf 3449251) (lf 16643981402)) (node (lf 1368103) (lf 14295916693) (lf 3473751) (lf 1368103))) (node (node (lf 13355786375) (lf 4094074931) (lf 193520556802136) (lf 102265050841116)) (node (lf 3422740499) (lf 12550750362) (lf 68727597867061) (lf 117660227125306)) (node (lf 102265051635858) (lf 1679437) (lf 3178789) (lf 16241279088)) (node (lf 3825541129) (lf 118761685827734) (lf 3424615) (lf 3825541129))) (node (node (lf 2885804043) (lf 101167352135846) (lf 57731273252903) (lf 12483584058)) (node (lf 1677910035) (lf 12953518256) (lf 1693419987324829752) (lf 12885819456)) (node (lf 19193348110) (lf 183623408467982) (lf 3277107) (lf 19193348110)) (node (lf 12550758539) (lf 123709622509769) (lf 3178869) (lf 12550758539))) (node (node (lf 918828891648401546) (lf 66524816023577) (lf 1941675) (lf 16912449571)) (node (lf 819738705199775878) (lf 1745091) (lf 8389566573) (lf 16643981379)) (node (lf 1008911880453062800) (lf 123159329702032) (lf 3178821) (lf 1008911880453062800)) (node (lf 1360112928808026126) (lf 9150593986187708924056) (lf 9664053264) (lf 1360112928808026126)))) (node (node (node (lf 1335443) (lf 133602945179827) (lf 139103322218701) (lf 10201096216)) (node (lf 10035389090457605750792) (lf 9150418326558640242840) (lf 7718330419) (lf 117659958689846)) (node (lf 1269787) (lf 15638077641) (lf 3457297) (lf 133055940280416)) (node (lf 56628003266567) (lf 14832803989) (lf 3318163) (lf 56628003266567))) (node (node (lf 11208417415) (lf 12416622771) (lf 123709890896033) (lf 123155772080156)) (node (lf 10403111059) (lf 35738221977629) (lf 136905641320629) (lf 12483084346)) (node (lf 121506840682651) (lf 14832738507) (lf 3309863) (lf 138554706460786)) (node (lf 11342766217) (lf 66526963769431) (lf 3342697) (lf 11342766217))) (node (node (lf 10403029131) (lf 1515577) (lf 1612345298024710182) (lf 14362001443)) (node (lf 47830433718279) (lf 581699) (lf 136905574121656) (lf 14362001475)) (node (lf 106113677893785) (lf 6510223433) (lf 3473719) (lf 106113677893785)) (node (lf 4094042157) (lf 119311441666201) (lf 3375481) (lf 4094042157))) (node (node (lf 1140973579) (lf 136901614297269) (lf 1941613) (lf 12885426222)) (node (lf 48929945346069) (lf 116561924391106) (lf 139104597410012) (lf 123159664394326)) (node (lf 811043) (lf 63228026216531) (lf 3162439) (lf 811043)) (node (lf 35737416622121) (lf 6107586635) (lf 13087408144) (lf 35737416622121)))) (node (node (node (lf 1543577607) (lf 133603213631667) (lf 139103053652125) (lf 123155503644696)) (node (lf 6493974569610265067656) (lf 4094124059) (lf 133605898215603) (lf 12214648886)) (node (lf 6107144219) (lf 15638012041) (lf 3244315) (lf 917605)) (node (lf 819747502366670982) (lf 1540279456911474710) (lf 3490145) (lf 819747502366670982))) (node (node (lf 1122313) (lf 1499191) (lf 123709555343520) (lf 133051376877596)) (node (lf 14161240211) (lf 68723839311901) (lf 1135043461982863540) (lf 138550948364346)) (node (lf 720662262378037388) (lf 14027432077) (lf 3244331) (lf 720662262378037388)) (node (lf 15637815465) (lf 66526963769429) (lf 3342701) (lf 15637815465))) (node (node (lf 11476885643) (lf 35737953558553) (lf 66527500755017) (lf 15033720928)) (node (lf 5838921751) (lf 1630403) (lf 1024115) (lf 15033172035)) (node (lf 123708011454621) (lf 62127843418129) (lf 3350935) (lf 123708011454621)) (node (lf 11879686315) (lf 136903762026649) (lf 3187075) (lf 11879686315))) (node (node (lf 3154255887) (lf 101717107875993) (lf 16980484301) (lf 737326)) (node (lf 10330573028832560988168) (lf 6912925767) (lf 139104597410012) (lf 133055269191766)) (node (lf 1859747) (lf 963886882651390098) (lf 3342667) (lf 1859747)) (node (lf 62126769446953) (lf 1810525) (lf 9664512016) (lf 62126769446953))))) (node (node (node (node (lf 1138823) (lf 97318323159184) (lf 68725718605853) (lf 85772107743256)) (node (lf 3154239495) (lf 136901614280857) (lf 1657386792527921200) (lf 16241279022)) (node (lf 119309428007063) (lf 1646665) (lf 3293443) (lf 835674)) (node (lf 1482921) (lf 14564368595) (lf 3539279) (lf 1482921))) (node (node (lf 4765048839) (lf 8929061900174174208146) (lf 1135028616360984732) (lf 138548666662936)) (node (lf 7674638256168252833928) (lf 102816283967642) (lf 2007157) (lf 105565599039546)) (node (lf 102814874558611) (lf 12175256454401242972170) (lf 3473695) (lf 16241279078)) (node (lf 3825541159) (lf 118211661586583) (lf 3309923) (lf 3825541159))) (node (node (lf 1138699) (lf 101717107957927) (lf 860261) (lf 12214255651)) (node (lf 954862087250813074) (lf 175926223011888) (lf 1693419988130267224) (lf 123158187999296)) (node (lf 157231907782670) (lf 183623811153990) (lf 3506479) (lf 157231907782670)) (node (lf 10994520700901422022666) (lf 123709622509781) (lf 3482023) (lf 10994520700901422022666))) (node (node (lf 86321394720907) (lf 66524816023605) (lf 15638003880) (lf 16241680498)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 745531) (lf 1597552)) (node (lf 864779649611399312) (lf 123159329734856) (lf 3506497) (lf 864779649611399312)) (node (lf 1360113478899417126) (lf 9150593986187843240136) (lf 83572547584016) (lf 1360113478899417126)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 68725987057693) (lf 100065759117336)) (node (lf 9664848006) (lf 136901614182553) (lf 7852679251) (lf 105565330604086)) (node (lf 7969822186296669536392) (lf 14564270279) (lf 3482023) (lf 16912449626)) (node (lf 56628540153895) (lf 14832836821) (lf 3539287) (lf 56628540153895))) (node (node (lf 10134610055) (lf 7852171315) (lf 193520556802128) (lf 105563585773596)) (node (lf 3422773267) (lf 102816283967642) (lf 112434676543674628493180980) (lf 12482986042)) (node (lf 102265051635850) (lf 6241755211) (lf 3227941) (lf 16643981424)) (node (lf 7046897705) (lf 118211594469526) (lf 3457383) (lf 7046897705))) (node (node (lf 5033287691) (lf 101167352135830) (lf 1612345848116297798) (lf 12885426211)) (node (lf 1677910023) (lf 12953518240) (lf 136905641107641) (lf 133053792796736)) (node (lf 19193315342) (lf 1712209) (lf 3309875) (lf 19193315342)) (node (lf 3288703019) (lf 136904298930391) (lf 3309941) (lf 3288703019))) (node (node (lf 918828892453707914) (lf 66524279021593) (lf 15906660523) (lf 16912769148)) (node (lf 963853893275631750) (lf 1679561) (lf 8389566525) (lf 16644595832)) (node (lf 319523) (lf 1728595) (lf 3227973) (lf 319523)) (node (lf 1450033) (lf 6241869907) (lf 100065222246416) (lf 1450033)))) (node (node (node (lf 1597587) (lf 102816485367955) (lf 123709890863261) (lf 13087473688)) (node (lf 79724190736521) (lf 9150449853405299277976) (lf 134706483716307) (lf 12214550582)) (node (lf 1946378259) (lf 14027399305) (lf 3490065) (lf 136354475212896)) (node (lf 88858040197222780681601030) (lf 16443416725) (lf 3375457) (lf 88858040197222780681601030))) (node (node (lf 13355901063) (lf 12148170901) (lf 123709823844560) (lf 10469810204)) (node (lf 12013723795) (lf 68723839311925) (lf 139104664576213) (lf 12483166266)) (node (lf 86322065875085) (lf 13758980237) (lf 3326247) (lf 138555109113976)) (node (lf 15637749927) (lf 53332287348761) (lf 3178861) (lf 15637749927))) (node (node (lf 13624254603) (lf 35737953558581) (lf 1908841) (lf 14362632278)) (node (lf 47832447000599) (lf 614467) (lf 136905573990584) (lf 14362894422)) (node (lf 123705863938201) (lf 7584096337) (lf 3506487) (lf 123705863938201)) (node (lf 7315267629) (lf 136903762043033) (lf 3424633) (lf 7315267629))) (node (node (lf 1140973575) (lf 106115288719529) (lf 68727060930637) (lf 548910)) (node (lf 31337759301641) (lf 1630279) (lf 16980541676) (lf 14362124374)) (node (lf 1368227) (lf 50033618214931) (lf 3211591) (lf 1368227)) (node (lf 35737416622097) (lf 6107586587) (lf 117657408552976) (lf 35737416622097)))) (node (node (node (lf 1543626759) (lf 133602945163411) (lf 1135030266232471756) (lf 10201382936)) (node (lf 7674566190327676371080) (lf 3959840811) (lf 134156727894226) (lf 12214730806)) (node (lf 3959644179) (lf 8560262142083443769480) (lf 3391773) (lf 16241279077)) (node (lf 92370185240710) (lf 1540279456911376406) (lf 3514795) (lf 92370185240710))) (node (node (lf 84122371432583) (lf 1396146674501828646) (lf 1859683) (lf 136349911810076)) (node (lf 14161436819) (lf 95509714816837451367415836) (lf 1117027414004367540) (lf 12885450816)) (node (lf 990879889489084564) (lf 15906611405) (lf 3309867) (lf 990879889489084564)) (node (lf 15637881001) (lf 53332287332377) (lf 3285391) (lf 15637881001))) (node (node (lf 13624369291) (lf 66524816023607) (lf 108807751456828358694338600) (lf 1335398)) (node (lf 100615582834835) (lf 1663171) (lf 1024091) (lf 15033983072)) (node (lf 106113677861009) (lf 62127843385361) (lf 3375425) (lf 106113677861009)) (node (lf 15906218155) (lf 136904298930377) (lf 3219847) (lf 15906218155))) (node (node (lf 3154239499) (lf 136901614297257) (lf 16980484269) (lf 15033172014)) (node (lf 101715094462613) (lf 6912794631) (lf 3162371) (lf 136353804124246)) (node (lf 10773348927599370633250) (lf 1089987672217763986) (lf 3359055) (lf 10773348927599370633250)) (node (lf 62126769446929) (lf 53332555817045) (lf 9664593936) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce62fd81fb0cfd 0x19d239dc44908f5 0x17ca39ec1fb03fe 0x1cf639e85ed03f2) (w 0xbd239fc357068d 0x1cf424547418626 0x1d1603c81e88e87 0x14823a3c5e50b55)) (q (w 0x1d2e2af87498bca 0x17642a1474d8296 0x1c5a3a7c5ad0a87 0x157a3a8c71108b2) (w 0xf1431047538bca 0x22a3aac72f0e26 0x144c2b4405b80b6 0x14923abc2c90ad3))) (q (q (w 0x159a3acc5ad0bb2 0x1d6e29482c90a22 0x158c3aec5d90bad 0x175c2ec85c28ebf) (w 0x1d8e0ff82c88ec3 0x15023b2c3d505e9 0x1d242ea47678bca 0x17642cc4769829e)) (q (w 0x10c43b6c5d70ed7 0x131a3b8c4cb0edf 0x1d242cb477388b2 0x17523bbc14f0eeb) (w 0x175c26547798bca 0x1d1c2ea477b8a1a 0x11643b9844f0efb 0x1e0628785ae8eff)))) (q (q (q (w 0x15422a0c7530a81 0x17942e047538ef2 0x14ae289852a8ef3 0x174c2dc4783829a) (w 0x1e1e23d852f0f0b 0xb9c23d87850add 0x145e2cf85168f0b 0x7a408a81c50559)) (q (w 0x1d9c2e04789829a 0x1e360fc82c88f17 0x1e3e38484050c75 0x1e462a285c70a4d) (w 0x5323c9c0e50759 0x11643a147958246 0x10c4262848a8e87 0x157c2cb85c10592))) (q (q (w 0x5ec1108018898b 0x152e2ee854a8f2f 0x13023ccc25f047d 0xc4c1d6479b8476) (w 0x1de42d5479d861a 0x1e8618683048f3f 0x53a3d1c7910299 0x8d411147a581a2)) (q (w 0x1ea60ef84f68f4f 0x1eae0aa81570d8d 0x128a3d6c3d709b1 0x1d2c0a747af8962) (w 0xa0c0c547b1858e 0x1b5c32b80188f67 0x1ede2cf859c8f6b 0x171c2c147b98ace))))) (q (q (q (q (w 0x16162cf85848f77 0x14342a947bd8a8e 0x1efe3ba842e8a1b 0x1f0635784df0d79) (w 0x196e36d865b0031 0x1f0e35781270252 0x194636086510031 0x197632e86df0031)) (q (w 0x1936355864d0031 0x14cc173850b0ae5 0x105420882f48dbf 0x13ec0f082d08f8b) (w 0x1ece14487b28f8f 0x15123b2c3cb0ec9 0x15940f585458a1e 0x4bc007812c8f93))) (q (q (w 0x4be2f28550825b 0x1f2e12185518abe 0x90c3e6c5110aad 0x17642c547cf8a52) (w 0xe7c3e9c5250fa3 0x1f5e2f285888fab 0x1de429047d98baa 0x1f6e28685248a43)) (q (w 0x1f7624585130b95 0x1f3629487cd0489 0x192634986490031 0x1bfa289c5130a91) (w 0x1f7e361869504be 0x14a23f0c7d70b2d 0x6dc0c547e38a22 0x1b1c12f87168fcb)))) (q (q (q (w 0x14442a347e78d32 0x1532288c52903d6 0x141629882110a0a 0xb9a294c6570315) (w 0x5ec154454d8ada 0x62a32bc7b302f2 0x142c299466f8cde 0x12c426b450b82fe)) (q (w 0xb340ee82a88a67 0x136425a87e48f67 0xaa23f2c17709ae 0x94a3f4c2ab00ba) (w 0xeba3f5c17702f6 0x5fa3f6c2dd05c2 0x12c425047878f0e 0x1fc63e482c68fdf))) (q (q (w 0x165c3f9c5e50afd 0x16423fbc34b0feb 0x1f6c0a345918bc6 0x1fe625884d2828f) (w 0xd2c3fdc7bb0a4d 0x1ffe3c0858c8ffb 0xb3a2a1c5430aa5 0x200613c855382c6)) (q (w 0x53a401c7fd029d 0x201e33d88058faa 0x114a404c5d90b01 0x1d6c0a7480b88b2) (w 0x191433c8018901b 0x1fb43f58018901f 0xe5409c80c88fd7 0x8dc06440b18162)))))) (q (q (q (q (q (w 0x7ac3c8814e872b 0x204e0bb819e9023 0x205606f821b049d 0x1a2240bc50f0b89) (w 0x1c0a40cc67b076a 0x101e31a8719080e 0xa5240dc7610999 0xb2240ec1850312)) (q (w 0x64c383481f83ee 0x83415448218d2e 0x8d41554823838a 0x150e2a181ec904b) (w 0x14b4413c5dd09fd 0x132a414c17f000a 0x1504163482b878a 0x13fc002454183d2))) (q (q (w 0x1d4c26644ff8a02 0x97c31245018486 0x97c33a482d84ba 0x98c415482f8ce2) (w 0x20c60c984549057 0x1552221c17d0885 0x1e2c0f548338a1e 0x20de22c84cc906b)) (q (w 0x15923bcc7790afd 0x129c27a450f8a1e 0x143e28785c49073 0x129c27c483b8592) (w 0x20fe1c884be907b 0x9022a8c5510481 0x51e13180d1028e 0x20e2420c23909f1)))) (q (q (q (w 0x20cc2d7484388ea 0x11d425384f68b5f 0x211623a84fa9067 0x13ea423c193047d) (w 0x17742bc48498726 0x1a140fb85fe8af3 0x212a426c1f91097 0x1f5c2e0484b8e7a)) (q (w 0x214613186d0909f 0xbd2429c5d90b59 0xf3417a4855871e 0xf7c17a4857878e) (w 0x216e1c482f490b3 0x82242ec3bb0995 0x1702104c20b030a 0x115c26c420b825e))) (q (q (w 0x6fc233485f84aa 0x1362430c4d309ae 0x129c2644863837a 0x15263ee854890cb) (w 0x93c3eec1b31025 0x62434c25310cf 0xb42305c6170c16 0x21ae0c38189040e)) (q (w 0x15b2436c5c30915 0x209e1738005104e 0xa520c0c1810031 0x21be16882cf0372) (w 0x1282438c31505e9 0x8741294873887e 0x10f419c843890eb 0x21e610e82b090ef))))) (q (q (q (q (w 0x93243dc277059d 0x67e0c38271033e 0x13d236fc6df02fd 0xbcc212487d8722) (w 0xd8421844238846 0x21fe2cf85c8884b 0xaaa440c8750ce1 0x1d943c94883843a)) (q (w 0x22160e682ac8f27 0x221e23083d309a5 0x222626981bf09ad 0x222e1d7830f0755) (w 0x223633880790bdd 0x1244282c50502fd 0x139c384488f845e 0xce41a080a09123))) (q (q (w 0x52c3e9839c9127 0x52c3ba842c912b 0x226610e84a4912f 0x226e12087db029d) (w 0x12fa44ec2bd0589 0xda244fc2390936 0xbc421b843902b6 0x1f8421848a185e6)) (q (w 0x48c0a548a3873e 0x229e0aa82ce914b 0x22a61bb8371104d 0x22ae1f083db05e9) (w 0x10c21ecc3d910b1 0x22b60a688598eea 0x1332457c11b0295 0x1dbe22c83c50ede)))) (q (q (q (w 0x128243fc87f0b39 0xd5c24448b1843a 0x22d61ab842e9167 0x1a2a45bc4df0cf9) (w 0x22ee25b88b989be 0x10b245ec7db0481 0x53a2c5c58b0ed6 0x52a3b5c39d0fa6)) (q (w 0xd5c24248bf90b2 0x1f563ea814a9183 0x73443c48c381ba 0x23161aa843090f3) (w 0x231e2d38441089d 0x1a2a464c21d0551 0x9f412848cb916e 0x21fc24248cd8336))) (q (q (w 0x15cc17348cf885a 0x234613686748ae7 0x1332469c0e70c19 0x1a1422c844f0efa) (w 0x11a424f48d58d06 0x12143cf844e91af 0x236622c83570f3f 0x235e33e88bb11ad)) (q (w 0xea246dc1610879 0x1d8424248dd860a 0x1a0c34284590ee6 0x15662b585588ec3) (w 0x237e1d480370755 0x1d8634283570ec1 0x53246ec8df11b9 0x11f445c47758eea))))))) (q (q (q (q (q (q (w 0x19e446b82f51173 0x23861e7886091af 0x204a471c3cf086d 0x93412788e5806a) (w 0x93c0c388e491cf 0x235c33e48e5849a 0x23a61c5886091af 0x19e445c82f5070e)) (q (w 0x213c1cd48eb91ae 0x213e1ab82fd090a 0xbd41bc867b1032 0x23ac34484591172) (w 0xdbc23a86790d0a 0x22e633f868311ae 0x19f2475c0dd0295 0x11f446548b99172))) (q (q (w 0xbd41ec88e891db 0x19e446b88b911da 0x168c2ee856c91df 0xe2421b456d85ce) (w 0x23b433c82f5070e 0x15b245cc8d71172 0xe6c19184410772 0x15fc17e83470f3e)) (q (w 0x17042e385e50b1a 0x22e41a784850b8a 0xe041bc867d0cf6 0x1a1422c88ed05ea) (w 0x19e434086430cee 0x235c1b78475091a 0xe0634188ef0d12 0x12bc2b885950b9d)))) (q (q (q (w 0x116422743b985ce 0xb9a3cfc43f0b8b 0x12c427b456f8ade 0xe0426f868b1173) (w 0xf3c46e48d78cfa 0x23be267824e91db 0x141c22d8595118d 0xddc00f80051152)) (q (w 0xd2c1cd839f064a 0x16c42bf85890e7e 0x16742cb859f0bca 0x7e1ab82fd0856) (w 0x18321bbc1b708cd 0x10aa22dc39f01a6 0xfb22bfc39f0fc2 0x16261d483af01ce))) (q (q (w 0x1302173c57105cd 0x15c624f84a50472 0x160421583f10e7d 0x16b42f285d90b2e) (w 0x21b22c0c3570b56 0x11ec2ec859d83ae 0x131c3b085b70bae 0x127c2d184a70bba)) (q (w 0x190c33b843f0882 0x1a0c22c848d0d02 0x13d223dc68506ae 0x17942cb842b07fa) (w 0x113c3bf85ab094e 0x1a141ab868308b2 0x1dcc1fe88388b3f 0x16ae2cb85d50856))))) (q (q (q (q (w 0x16de27b84990551 0x139c33981cd08e6 0x39407080190652 0x11ec2cf82f7075e) (w 0x19fc46e83b107da 0xbd419683810c8a 0x1a2c46b86890cf2 0x1f1427d45d7916e)) (q (w 0x19e41c085d70bcb 0x167a2ebc8b70d16 0xe0440c82fd08f6 0x19ec344832d0d06) (w 0x179433f447b8d16 0x1a2c33e85d708f6 0x19e417a8381116e 0x75c3c2447b91ae))) (q (q (w 0x122c1e083bd0b3f 0x19dc2e085ab090a 0x16ae34584590d02 0x18322ebc5e50d15) (w 0xec41e283ab01c2 0x19161f883488bcb 0x149c0a64761885e 0xd2c2c1c5830b8e)) (q (w 0x1fdc218477f80f6 0x1f861ee84d68f0b 0x1fde26f84f70d15 0x1a1241cc3c711b9) (w 0x234a436c6830b8a 0x22a633a882f04da 0x1fda2d6c8090b59 0xe0423d867d1176)))) (q (q (q (w 0x1fde17e873e88f7 0xe6a404c1630e85 0x22dc2eb47d98fb2 0x5322ebc3810cf2) (w 0xbdc1a548b780f6 0x231e12e82c89177 0x110a469c27b09ad 0x2cc1ca444385c6)) (q (w 0x89e0bd8226872b 0x6820cec1770339 0xb841be41a182ee 0x8960bd822486fb) (w 0xcaa1bfc2e106fd 0xb74182432b85be 0x88e0bd8222860b 0x212a3d3c17b0f4d))) (q (q (w 0x112c257484b8582 0xc0616a8300895f 0x71a193c2d7064d 0x111c22f41c782e2) (w 0x8460b9821088bf 0x6620cbc16f032d 0x5d4220419982de 0x233607188cc8883)) (q (w 0x67a3d0c2dd0f41 0x104c450419f8306 0x112e225888e9143 0x12283c5070009) (w 0x140c00245098a12 0x140e296817e800b 0x5fa296c52f02fd 0x1784274417f8a62)))))) (q (q (q (q (q (w 0x147e2f1851e89d3 0x145228dc5d90a35 0x15ac28c45158b8e 0x14be2ee85a28a33) (w 0x14e2298c5dd0ae9 0x177c29d45398bba 0x15ae2e985a48a77 0x14b2002c5d30009)) (q (w 0x174c2b7452d8ba6 0x5fe2df817e8adf 0xb9a283c5950a0d 0x157429b42e78b2a) (w 0x14262ae85088a6f 0x620bbc1770031 0x5f400c41838306 0x5e60bc801882fb))) (q (q (w 0x620bdc17b0031 0x199c00c455d8cbe 0x165633180188aeb 0x622d1c66b0031) (w 0x2c0c540198bd6 0x46008818a8017 0x62a00ac0150315 0xb6c220418b8ca6)) (q (w 0xe2c44f4441888a 0x5f6171817c888b 0x15d22aec6e30ab9 0x1b9c2ca45758dd6) (w 0x168e37785a28b2b 0x112a00cc5f50031 0x1f643b9444b82e6 0x16fe01588128b4b)))) (q (q (q (w 0x171e008800b02f5 0x174e00480b910d1 0x153a2ecc12b0555 0xe2c252454f8a0e) (w 0xaec285438b8942 0x177640b84888577 0xdf22efc0b906f9 0x56c21d45e1817e)) (q (w 0x13322f1c41706c6 0x203a2f5c2c90ebe 0x17d600880150016 0xd22329c35b0911) (w 0x1ec1ad85838b06 0x198e10688728cbf 0x2252333c1b10499 0xbfc1a5466b81a6))) (q (q (w 0x138c33e407780ee 0x1d7e2eb82ff8d0e 0xd1a3a5c74b0589 0xeb23ecc4850ef2) (w 0x34c3b548738196 0x11dc36f488f8776 0x143c245447788f2 0x2fc2e9450f8592)) (q (w 0x227e13c88a68ba7 0xc0246bc3fd09f5 0x107417a40238046 0xe3c43e48f18836) (w 0xd24011834690fb 0x23ce0f782c88047 0x23d62668233095d 0x23de25b8379093d))))) (q (q (q (q (w 0x128247ac8f5098d 0x13c19348f98972 0x52a027c34b068e 0xccc2cf48fb8196) (w 0xcce22c84850916 0x16d22cfc2f70759 0x123c3b945b58a16 0x13043cd88e491fb)) (q (w 0x10ac3b688f491cb 0x137c27183ef06e2 0x1694421884e86e3 0x110429785cd06e2) (w 0xbf422c8581089e 0x138c34283570d06 0xdc633e84df0d16 0x16641a383f10855))) (q (q (w 0xe6c2c687d10f76 0x19ec1b886888b03 0xc8c3fb43719032 0x165c3f98683003e) (w 0x1a0434283570856 0x206433d86430cee 0xdc41fe867d09c6 0x1cec17288f4803f)) (q (w 0x8cc28585bd0ba2 0x1dcc26681d70352 0x166440b875d0916 0x116421588cf0b36) (w 0x8ce3df814a8353 0xd5c32186810351 0x23d2172c6850d06 0xb9c2e185cf0eba)))) (q (q (q (w 0x6a420083ff0666 0xc8c2b6437188b2 0x116446c87d90882 0xbdc422856d86ae) (w 0xdc41d883bd0752 0xc1c341868506ae 0x190c33b868108f6 0x1696343868b0cfa)) (q (w 0x21b439d88530b39 0x1a2c1c084fa8b3b 0x19f4271868709be 0x12e410c84a08b7b) (w 0x10bc1f988fa8b9b 0x172c2e4852b0f6e 0xeb427d8475090a 0xec433e84df0d16))) (q (q (w 0x11cc02f82b08b9f 0x13d40e684970936 0xc0c2b6880f08ea 0xdc41de85cf05ee) (w 0x16f4183868308b2 0x16941bd868506ae 0x1a2432186770d02 0x1a1c2738673003e)) (q (w 0x19f426f868b09c6 0x4743a488fa8563 0xec431483ad0b56 0xbd40d4832d083a) (w 0x11ec1c083790d06 0x1a2432186810cf2 0x1a141fe86870d16 0x73409482ac86e3)))))))) (q (q (q (q (q (q (q (w 0xdec3c9880f0703 0xec41e283a90c1a 0xbc421086830352 0x1a0433c837105de) (w 0xff433e86890c86 0x6a621486870d0a 0x169c2dd84410b39 0xef4196856d05ce)) (q (w 0xb9417a84590782 0x19e423d83790d06 0x137c34486770d02 0x1a141ab84e30d0e) (w 0x203c1bd85e486e3 0xc0c21082e50702 0xbdc1b882ef05e2 0x1a2434283570352))) (q (q (w 0x137c27386730852 0x7c33e84e30d0e 0x116a00fc2b107fa 0xab20d4c3b107c2) (w 0x87412642b18396 0x954417818d05cb 0x15a43a382c908a6 0x1d0c39e85cb0b82)) (q (w 0x13da1b8c4590cea 0x170c23f875d10ca 0x9540dc848b040e 0x116e16882cf03de) (w 0x19ec16488a90f39 0xdc42e582fd0ad2 0x116c33a87430e7a 0xd3c1b2868308b2)))) (q (q (q (w 0x65a1b8c6850bae 0x14dc0fe80d701aa 0x16a4164839f08a6 0x11042b487d70e8e) (w 0x133446a85db0baa 0x1a14341845904da 0x35c0c6888081ab 0x1d1c1cf84530196)) (q (w 0x95426685d50fae 0xbf406a8675059e 0x19ec306868308b2 0x10f41d883cd07c2) (w 0x1a24273867306e2 0xbfc2eb867d091a 0x1a14465801f0cfe 0x18342e0880881ab))) (q (q (w 0x200c1a580d30fe6 0x1a2434182fd00f6 0x17b41a7868501aa 0x19fc17f85d706ca) (w 0x7c33f8437003e 0x205c4228484832f 0x116403d814f0a4e 0x1e742f680cb0d06)) (q (w 0x19ec21b834f06ca 0x19fc2eb8689032e 0x1a1446582ff003e 0x13340b288d0832f) (w 0x1f5c03d85d50bda 0x116417e81a9100e 0x35434283b101a6 0x18341e6867b0d12))))) (q (q (q (q (w 0xbfc2eb819707c2 0x65e341801f0cfe 0x205c342835b0e85 0x5842f688b70a4e) (w 0x17420d4c68302c6 0xe1425781d50a16 0xb14164818f045a 0x90c12084c9099a)) (q (w 0x1d24286875d0abe 0x9b4068814b0a4a 0x33c0408828831f 0x75415a81fd019a) (w 0xb14164814b029a 0x1cea040c5690a56 0x122c24285bb03ae 0x21b4191834505ce))) (q (q (w 0x12841b7843f07f6 0x133425383850946 0x16cc2e585db0992 0x19c410e80810b26) (w 0x19dc340826d031e 0xc1c24684eb0c86 0x4740d4860d07fa 0x1a1422c84190c52)) (q (w 0x19cc2eb868301aa 0x19fc0cb867d09ce 0x1a2446582ff003e 0x13dc12a88648103) (w 0x12140f78475059a 0x149c3ae88170916 0x17b445b835b0a4a 0x1164040867502ca)))) (q (q (q (w 0x19f408e86830d0a 0x3540cb84190c52 0x1a2400f867f1196 0x206207842e803f) (w 0x13e02785790a99 0xb3206ac3030759 0x8d4113418f84f6 0xbd20cbc25304a2)) (q (w 0xbd20d4c3d30792 0xb4a0ebc3e507ba 0xce43a041fd851a 0x11fc27d42e7871e) (w 0x25407c814e8647 0x12ec13a84d481f3 0xe1625d84f886e3 0xaa415680bb0449))) (q (q (w 0x94a1eec46d0793 0x9d426b445b8436 0x15b606b8670895f 0x11fc3af84610be9) (w 0x16761ab86848b27 0x12ba2d2c8ef0941 0x21fc21744af896a 0x16ee068814a8b57)) (q (w 0x16f625a82190945 0x6a42e7c47d09ed 0x232c00f84b10cf2 0x8742b645d185fe) (w 0x11ec25183e50c1a 0x19cc1f7857f06de 0xbf41d884e70b02 0x12c433f859d0d06)))))) (q (q (q (q (q (w 0x19ec17f88cb003e 0x121223dc67d0ba2 0x19fc45c84750b56 0xd5c25884d308ae) (w 0x232c17f847b0cfe 0x13e223dc685003e 0x232c258847b07fa 0x128223dc01f05fe)) (q (w 0x239a2b6c49f0bc2 0x11a4250457f843a 0x135c27b8593046a 0x175c1ef84b109a6) (w 0x232c23d801f05fe 0xbfe11a82a8803f 0x13da23dc1bd08cd 0x21fc244458188fe))) (q (q (w 0xbd423e84fa8b27 0x16ae3b6842c8b3b 0x5322e8c2f10841 0x3740a745e1822a) (w 0x17d60ac82ce8bcb 0x52a339c27b059d 0xeaa1fbc39d07ee 0x13fa33ac37b01d2)) (q (w 0x216a345c503015e 0x21fc2184743866a 0xed42184485890a 0x1db619d82f48ebf) (w 0xe723ecc87f0915 0xdd43b547f786ea 0x1f142ce437581a6 0x200e25d84d68ed7)))) (q (q (q (w 0x10f421d83df0f89 0x2026068889a900f 0x109225cc4b909f1 0x10c22c9c3610b26) (w 0x1264239480f8fb2 0x20be3f384c89033 0x210e01a80b902ed 0x213e2818539038d)) (q (w 0xeb242dc4df0d2d 0x9b4351486587a2 0x22063f9834a90db 0x22a63f988bb0759) (w 0x140a45dc05d02f1 0xbd2465c1f103ea 0x127a468c4170826 0x201246ac391070e))) (q (q (w 0xe1c2ef480581a6 0x236610c82a88bbf 0xb4a477c7f50691 0xb3a47ac2030512) (w 0x80416848fb8506 0x240611082aa91ff 0x17ae0fc84590bd5 0x1df6266877d08a5)) (q (w 0x240e15680bb0551 0x1c52482c11d0299 0x138426e86b1043a 0x1f9c1eb861c920f) (w 0x8e411247e784ba 0xea442183ac9213 0x11562d784549087 0x7aa2d7c5c10915))))) (q (q (q (q (w 0x1f2c16445498a92 0x127c11c82228f97 0xc3c182490b894a 0x20a2486c3af0756) (w 0x9743e5490f83a2 0x244622c870c8f97 0x1c4a3f3c7e70d31 0x6e416749138ea2)) (q (w 0x64c0f54915840e 0x6cc113824e922f 0x65e0cb8813030e 0x13e427b833f0841) (w 0x246e0fd85f09233 0xeb2463c1f9118d 0x7aa48ec3190622 0xec42cf491f80fa))) (q (q (w 0x11b422284f68b3f 0x1c42490c2ad0556 0x120c27d49238326 0x18c0328828924b) (w 0x19625888b080c7 0x173c17081a90ad9 0x173e46a84b1093e 0x222411a85810b8d)) (q (w 0xb8405f85cf09ae 0x173e25884a1093e 0x1b4a414c35b0efd 0x1c0a493c6c509be) (w 0xd5c494c71909be 0x7a43b385c10916 0x24ae1e7892703f2 0x15b2496c2fd0695)))) (q (q (q (w 0x235404484571256 0x24be1ad848a9257 0x1c22495c92b003d 0x24ac498c73109be) (w 0x13442e781c5059a 0x24ae18c8467037a 0x24a4242c3570909 0x137c36249339262)) (q (w 0x248e4918698926b 0x10c249bc35b0bf5 0x88a477c35711de 0x2fc2338187055a) (w 0x24e624f83190942 0x1f9c06881f91019 0x23bc34c861d0d8e 0x24cc23a84730642))) (q (q (w 0xec4039801f1262 0x6041c0816a8fcf 0xe941d187e70076 0x173c2b683cf07ae) (w 0x61c11188d505c2 0x5ae250849f017e 0xe721d1c2fd1009 0x23542b647e781ba)) (q (w 0xca40a1812a9277 0x11d42398335066e 0xf3c1eb80c71266 0xec42e7816b1276) (w 0xb340e0837708ae 0x128405f81871272 0x24ac2688467037a 0xb8446a831905ea))))))) (q (q (q (q (q (q (w 0x137c39540c7893e 0x216c352416b8e0e 0xcde423801e8653 0x24c4268c3570861) (w 0xcdc2ab87b71252 0x137c35243378762 0xca419b816a908f 0x135412a856d079e)) (q (w 0x128410685cf018e 0x46c31d40c791aa 0x34440643378d6e 0xab402f832a90b7) (w 0x24ae06e889a91ab 0x226c34f88c10d31 0x2240a68527102e 0x4540658255003e))) (q (q (w 0x10f409a84269267 0x8344994939886e 0x1e9c23a82ad1272 0xbbc22b85cf03ca) (w 0x218448e831505e2 0x8d42e387a70396 0xb8405f888909ae 0x31c26984a1093e)) (q (w 0x78446a84729267 0x15c19548d58396 0x235449981e308e6 0x1e9c0e5886105de) (w 0x222426b82350b8e 0x128424f82e1017e 0xd5c1a448d5818e 0xbc446a856c9267)))) (q (q (q (w 0x113a063c0c710c2 0x1f5c3a3839b0926 0x2c2ba439b85fa 0x11d446b44938022) (w 0x44005864c91ab 0x22a6454859691af 0xdfa46bc01511ad 0xe4c25f49398712)) (q (w 0xe2c3cd493b89ee 0x16ac265479b8942 0x1b2c17e86c2927b 0x11fc49d8322927f) (w 0x1fd63fa84309277 0x12fa4a0c38906f9 0x190225ec4bd1092 0x186a25fc403080a))) (q (q (w 0x18b2424c70d078a 0x50a4a1c6b1080a 0x251620b843b067a 0x1c3a4a3c37b1219) (w 0x12fe25f8633081e 0x252621c8877084d 0x1ba2c5c58b0fed 0xcf604e80a5067a)) (q (w 0x1fde17782f1084d 0xb4a203c4bf080d 0x2f4251494b8516 0xf142c949019202) (w 0xeac46f80ec8b27 0xd8c1b282f491bf 0xce43e2842086c7 0xdda19cc39311e2))))) (q (q (q (q (w 0xdde26a84d70632 0xdae1b582ef06d9 0x7e41b6c459090d 0x253e24c8442929b) (w 0xce627b833909f5 0xb324a8c4bb09ed 0x7bc3ab49538516 0x1ef63de81ea92ab)) (q (w 0x18424abc27b0499 0x183a4acc6bb0776 0x13624adc6a30776 0xeec30e495d84f6) (w 0xedc38b495f876a 0x18624afc95f0c4a 0x89a4b0c6f5078a 0x8e611c849b017e))) (q (q (w 0x24ba229c2fd08a5 0x258437f4963902e 0x1fac3da495f92be 0xea418888dc8fd7) (w 0x25863c084508623 0x94412680b7044d 0x259e1a7843692cb 0x1b24b4c3050759)) (q (w 0x50c27d80550686 0xa342a9406d827e 0x25b610b82aa92d7 0x22aa4b7c28d059d) (w 0xd5c34f4945928a 0x25ce42b843c92e3 0x44a4bac363040d 0x2240a749778186)))) (q (q (q (w 0x75c143897692f3 0x177e1d285de92f7 0x23ea49cc0bd1271 0x57c47a497d82aa) (w 0x1d0e170874291eb 0x171a4b7c15512dd 0x62449d45c7802a 0x1e4e006879292ff)) (q (w 0x23a23bc44908ed 0x171a046c08d000e 0x884480408f8316 0x207640e82cc8b8f) (w 0x13061c584c10941 0x204a480c2710599 0x1caa4c0c2270012 0xbc128498385fa))) (q (q (w 0x440c58176930b 0x26262d6834a930f 0x262e17e83570695 0x263639584590e6d) (w 0x1cca22fc5b508bd 0x168a2dac72708b2 0x263e0058011002a 0x3b22d5c5ab0999)) (q (w 0xbf44404991816a 0x1be1a1806e9103 0x92a4c9c0b50555 0x265600480b51026) (w 0x1e6a4cbc0e7049d 0x105c42b479b843a 0x266e22c892e9333 0xb921afc35f08ed)))))) (q (q (q (q (q (w 0x5f223bc57f0362 0x15fe0058011002a 0x23a4cec1c50551 0x540bb499f8426) (w 0x268e1ad86009343 0x4aa0bfc17f0ab5 0x156e48182ad00be 0x267a221c44308e5)) (q (w 0x93a4d2c2010406 0x269e10e82e5006a 0xd40cd899f049d 0x26ae11d84a09353) (w 0x215225ec4bd09ed 0xeac1d787ed061e 0x72c464897e90ab 0x26be3db84d0935b))) (q (q (w 0x13624c2c0311309 0xaa24d8c3150626 0x35c28049b38436 0x15fa280c2630776) (w 0x182a4dac27504fe 0x26de0058011002a 0x26e600a800b02f1 0x9ec13b857f0981)) (q (w 0x26f63a781ea9377 0x18ca3a7c74f08a1 0x5343ca89bf8236 0x270e27288d69383) (w 0x1bca4e2c4b109a9 0x138c31149c789ce 0x138c38149c98c36 0x48c4df49cb8e2a)))) (q (q (q (w 0x3740688618937f 0x54005865c939b 0x34c35649cf8022 0x34c34a49d18c22) (w 0x187a4e9c9cd0c1e 0x124a4eac19301a2 0x64c4084493802a 0x1446288890493af)) (q (w 0x276635181930e51 0x276e45a80890eed 0xbf41a6c0890699 0x277e06e824293bb) (w 0x20ee0fc883b1299 0x1e6422884a70cc5 0x1d7428688530992 0x27860e588c88cc7))) (q (q (w 0x7aa4f1c1f9058d 0x97416249e58112 0x384072817893cf 0xa1c13a80ec93d3) (w 0x20424f5c00f000e 0x137438a49ed8112 0x139c38149ef8e32 0x7dc03c880c93e3)) (q (w 0x213439e86cc93e7 0x21360dc82048e7b 0xb8c17082ed0ae1 0x27d610e84a28ae3) (w 0x154612e8551118d 0xfaa4fbc0b70755 0x1e40a643eb8722 0x27ee2ac879893f3))))) (q (q (q (q (w 0x71a15bc2b70575 0x10242b9404d809a 0x1340f542bb8816 0xf04462404d83ce) (w 0x23160fc867a8813 0xb224fec1270f69 0x137c37949ff8fbe 0x280e1f184d69403)) (q (w 0xd8a502c11b0c61 0x281e21e84390826 0x24ba504c5e31156 0xe2c1be4a0b83fe) (w 0xa1426b4a0d894a 0xd8c21e4a0f896a 0x284e06d84fe9423 0x17da4e3c9c70d59))) (q (q (w 0x1d240a64a15916e 0x1ab427286fc942f 0x286e1c884f89433 0x10e421d83db06c5) (w 0x287625884f887b7 0x1dba50fc2830aa5 0x14ac45b476f86ae 0x284a510c42f0b42)) (q (w 0xf042154a1381b2 0x289614282ce9447 0xf6248fc193123d 0x289e21d843d082e) (w 0x64c4a6820b0f31 0x28a60f781ea8417 0x141a515c0890cf5 0x2302516c08500fe)))) (q (q (q (w 0x28be3a384750b82 0x28c63b385c11299 0x7a2501c28d1405 0x137437e4a338f22) (w 0x28de11d84f6946b 0x11ea51cc0df0f69 0x11ee29989c50632 0x271450e831911e1)) (q (w 0xc6426b49c58a66 0xdc61b884bb08ce 0x17da51dc21511f1 0x11d42424a3d80fa) (w 0x1e560448794947f 0xf6a520c3d90871 0x137c38643db82c2 0x13743854a438e6e))) (q (q (w 0x138c39a4a4589be 0x842523ca450e1e 0x1ddc218454f8a9e 0x1f6e3ed89de8eef) (w 0x2c008817704a5 0x267c524c18b002a 0x1428e81249497 0x496044880c800b)) (q (w 0x53c28ec79103d9 0x293e26e8732949b 0x842528c0791021 0xb641d04a5389ba) (w 0x2bc2a742d985aa 0x28cc2f2454f82e6 0x37445e88ea94ab 0x5fe0bf82be917b))))))))) (q (q (q (q (q (q (q (q (w 0x20c215fc3ef1129 0x10c087489585fa 0x126c24e80c694af 0xecc1aa88a2818f) (w 0x17446442f985f2 0x12761da842c8767 0x29661ac83570bfd 0x1cda52dc11d112d)) (q (w 0xc641f44a4f949e 0x135626b84d5071e 0x183a52ec06b05e9 0x184a436c82d10da) (w 0x189a416c82d10a2 0x188a428c61b09be 0x34c4bc4a5f89ba 0x297e52f862694c3))) (q (q (w 0x26e60c580111371 0x298e25d828709ad 0x299600a80110255 0x299e27183810ae9) (w 0x29a603f8a130a99 0x1c2252dc40514b5 0x1802535c72d09c6 0x138c3624a6d80fa)) (q (w 0x1802538c6cf14df 0x97c2f74a7389c6 0xb1c16281f70c06 0xd5c2ee852694eb) (w 0x29e60fc88b294ef 0x440bbc1770499 0xd5c3664a7b8016 0x29fe0e582a894fb)))) (q (q (q (w 0x21fe53c887f1169 0x1f661ab87d91169 0xe5c1ca4a8183f2 0x18ec15e8730872f) (w 0x2a1602c812a9507 0x1ee645a87b90f19 0x23c543c9b90551 0x299404782aa9513)) (q (w 0x19162c3864494cb 0x4aa3d1c7a303d1 0x1812545c2ad1206 0x17e2546c5f909be) (w 0x19142174a7394e6 0x1c3a548c5a1151f 0x1f04549c4e709c2 0xa6e14d81e8952b))) (q (q (w 0x24b254bc4e70bf1 0x1ac23dec1930f7a 0x139c3624a9993e2 0xa8c50b4a9b8d4e) (w 0x150616385410abe 0xa6e29385450535 0x22414d829d0299 0xa6c04485408537)) (q (w 0xa7612a82508537 0x15060f582c9031a 0x285e37980dd0d2d 0x6b627f81ad0a05) (w 0xfda15fc3f3057d 0x16842cb852b0fae 0xfdc15f842c87ef 0x7260e482ac857f))))) (q (q (q (q (w 0x27a1fbc12913f9 0x2409544ff869e 0x138c37e47d7800e 0x1e3454149fd8de6) (w 0x1440024a83858a 0x28d651a8700953b 0x5da53dc08f14f5 0x6d4128417782f6)) (q (w 0x2a86273870c953f 0x1e22551c47f1171 0x265a3c4c5130a56 0x23ca552c273042a) (w 0x150c12248f38abe 0x196c27185748a87 0x288e1aa8a228aeb 0x12d614384b509ad))) (q (q (w 0x1572229c19308a5 0x232a553c013002e 0x137c380452f8a5e 0x2aa612f870c9197) (w 0x1ad2555c2550f71 0x542ca4aad85fa 0x1b7a557c0110016 0x1b7e330871d0dca)) (q (w 0x2720dac1b50b7d 0x2a7c08845bf83c2 0xaa41068244953f 0x2ace21084fa9563) (w 0x197a55ac1dd1371 0x2244e0465f823a 0x1efc4824ab78d5e 0x23c5064ab9880a)))) (q (q (q (w 0x235c270866e9577 0x62c00a8a7a8cdf 0x61c0c4820694f7 0x246e48d86b6957b) (w 0x1c04318840f13b5 0x103e06580e70df6 0x1cc254bca970be1 0xd5c55c4abf89c2)) (q (w 0x2b0e0fd892e9583 0x122a562c4e10d61 0x4543d14ac78a42 0xaa415581c51593) (w 0x17c408d85e89597 0xcde19b81fb159b 0x17e2502ca050d59 0x1c22567c5e91572))) (q (q (w 0x10ba55cc63b1572 0x1edc55b89c11286 0x7ec0f585470fc6 0x22452c8acf1572) (w 0x2ae60d882cc9287 0x1fa615587e90255 0x13e2567c10504a1 0x139c35c4ad189aa)) (q (w 0x139438546b989c6 0x1842569c6b90d5e 0x184256ac61b0f2a 0x287256bc61b09ce) (w 0x1a3226ac4b109aa 0xafa56cc69709ce 0x2aea15fc0d3076e 0x196a55dc0150afe)))))) (q (q (q (q (q (w 0x5600a80110016 0x2166530835710b1 0x2014530c2fd0e49 0x22b242cc08910b2) (w 0x1e3a56dc08906ae 0x165c216843106ae 0x1e3c2164add8e92 0x2b060448ac095bf)) (q (w 0x23fa570c1fb0911 0x1e542fc4ae382b2 0x1e543844ae58be2 0x139c00a4ae78d6e) (w 0xf1435d4ae991ae 0x212456a879515d7 0x2bb61fe832295ab 0x179a577c13509f5))) (q (q (w 0x10bc1ac8603078a 0x146407c4af1885a 0x267c54340f98a56 0x2bce1008ae8950f) (w 0x1cda57ac4590d95 0x184257bc627078a 0x13943114aeb95d6 0x27e42fb4af98c22)) (q (w 0x2bee0ac82d293f3 0x241257ec2a303d9 0x2c063208aff8112 0x2bde42484df15ed) (w 0x7aa581c07d0bf1 0x1c242fc8b0303f6 0x22452c8776960b 0x1fbe04787ee960f)))) (q (q (q (w 0x2c2607780b51105 0x2c2e10e89a7049e 0xe8a42cc3b710b1 0x26944734b0d8112) (w 0xebc01c890c961f 0x7ec5734b1184a2 0x144c29581eb15ca 0x22452c84310b42)) (q (w 0x26ee13889ba95cb 0x26ec23bc4770599 0x2b9e54a821d13c2 0x2c4e35d84e10e6d) (w 0x1dda477c08911dd 0x1bec3bbc08906ae 0x2c5e4d282cc962b 0x2c5c12687b3130d))) (q (q (w 0x144c51482cc930f 0x22452c84310b42 0x2b9e5738a469453 0x292258bc4dd0e01) (w 0x2c4d04a49811e 0x25e2008c0110316 0x32c58385f515ba 0x268623484fa8317)) (q (w 0xe941d3831f0b39 0x2684252838b05c2 0x10c401e83fd069e 0x146c2cb80fd085a) (w 0x2c544bc85250e92 0x9dc12484650196 0x21640c5825504f6 0x48c56d40fd95ce))))) (q (q (q (q (w 0xe2e37d86ad0de6 0x1cbc3868ac10c7d 0xe9e44886b6874b 0x8e42c08ab915d1) (w 0x2b9c42c838b1622 0x3f4127821504a2 0xebc18783ec842b 0x12c41bb438b8756)) (q (w 0x1bec3b786fe86ef 0x2b8c55944658df2 0xfb41778a4908fe 0x1c01c8ae51086) (w 0x10a41298869031a 0x8e42c0451b8fda 0x3cc1bc851b011e 0x2b9c13b827101fa))) (q (q (w 0x85412a827b08ca 0x21f41f6423990b2 0xebc524830f08fe 0x10a423282390756) (w 0x3f4573885901e6 0x9dc13d827104aa 0x2a4442440fd842a 0x2241ab814f0a56)) (q (w 0xec421485330eaa 0x2bb44ed42158196 0x9ec13b8755131e 0x32c214821504e2) (w 0xbdc3fe8ad4842b 0x257c1d6808906ae 0x10a429982398eaa 0x9ec11c43af8762)))) (q (q (q (w 0x8541d88429075e 0x2b9c07980fd078a 0x856420822681fb 0x8e62d0851313c9) (w 0x24041fe81ef085a 0x6342e98227042a 0x62c12782511622 0x24ec4e184928317)) (q (w 0x62c138827b04ee 0x2411342159432 0x25940db881311ce 0x6de4ae84d70976) (w 0x89e57584e50e65 0xf14113827b036d 0x216407982150762 0x5e207ec0fd15ce))) (q (q (w 0xb842e98277134e 0x11c451d88991372 0x874155805d13c2 0x2b9c07e81b79192) (w 0x89e57782ac842b 0x9444d2818d1451 0x67c4c343af849e 0x3ac0748203134a)) (q (w 0xebc0658b15160e 0x2c3a0cfc27b031e 0x32c58384658406 0x2a1a1d7c2cd075e) (w 0xebc138851b84ee 0xac20cfc19f12fe 0x267c0b48323026a 0x25740de88e7134a))))))) (q (q (q (q (q (q (w 0x174e13d818f0ce6 0x267a3fec4e31091 0xb3412782510362 0x174c3fe87329087) (w 0x10a40cf83b1078a 0x2b9c07e885901e6 0xe6c2cb40fd842a 0x189a0cfc3570862)) (q (w 0x3f410ac61109c2 0x174e0f082068737 0x1aba3feca0513f1 0xe5243ec62d023a) (w 0x265c1d5810d071a 0xcdc4f2410d81ce 0x14ac128814d031a 0x2c1c2d080cb0a26))) (q (q (w 0x224453893b8862 0x101c217498794b2 0x32c4bc87490b2e 0x119c1cb831d021e) (w 0x135c52c842911ce 0x261c1d8895d114e 0x6f40c743978736 0x261c1d8895d072e)) (q (w 0x57c33943978736 0xe5e07e8397042a 0x11641b081fb0915 0xe405f8196930f) (w 0x265c1d683ab04a2 0x229c1cd40bf81ce 0x22452c893a832f 0x6344a1493b832e)))) (q (q (q (w 0x2c4c1da840f04a2 0x65c1cb839b0852 0x2240f441979276 0x103e0af82ce872f) (w 0x25920cbc1970736 0x8521cdc8e71302 0x65e07e819704f2 0x17d40f787450bcd)) (q (w 0x227c56b4215859a 0x3f456b489f81fa 0xddc56781fc9277 0x7f613c853308f6) (w 0x65c49d889f074a 0x1fd61da87f486ef 0x2bf24c0c40f160d 0x10c42d087750a26))) (q (q (w 0x263c2078a58931f 0x26040658251031a 0x260649d82790112 0x22d429388170665) (w 0xd5c0448775029a 0x1bec36a86f70df2 0xef41e083b5140a 0xddc44f84eb1302)) (q (w 0xfc4094775832e 0x57c16981090406 0x6341bc83951286 0x39c4cb82511622) (w 0x24b2169c2790852 0x1ad435683570fea 0xb4c3ba86b70112 0xb4e1bb893b113e))))) (q (q (q (q (w 0xdde45788a50c65 0x1c9c1cac0891315 0xe5435a47758e5a 0xe563ba84e50d6e) (w 0x2240a6833703d5 0x9440c682cf02be 0x144c29589790196 0xe5450c433784f2)) (q (w 0x24ec16983370b0e 0xec40c54337913e 0xb4c13c8337017e 0x89a05fc1971276) (w 0xb3410385d303ba 0xeba0c5c2cf02d2 0x65e05f895d0762 0x65402880ab0009))) (q (q (w 0x8540a6814f09c6 0x172c289852b03d6 0x187c0cb8625130e 0x6f417286210c46) (w 0x4c403c818b0362 0x182430a81690bce 0x7bc14c80fd0852 0x2fc57382cf059a)) (q (w 0x6562ad84428317 0x11dc10385d303ba 0x2fc0c588a7059a 0x149c2ee878e832f) (w 0x22408a8233029a 0x11d423682ad14b2 0x32c082895d097a 0x229c16781ef1086)))) (q (q (q (w 0xb940de8185030e 0xb340cb818b0362 0x1e8a0c5cae7017e 0x71408a81978112) (w 0x269410ac2a90556 0x2fc16681ef0316 0x9dc4d689b68317 0x62c138827904f6)) (q (w 0x2fe05f80fd15ce 0x3f631083b70df5 0x1ba0c5c4df0cb5 0x2dc4c9406f83c6) (w 0x89e144855283c7 0x2652169c44708bd 0x54c50443378176 0xebe53386b8872b))) (q (q (w 0x642d185930b29 0xdb438640198c16 0x26e222fc7070e12 0x25fc4cf447783be) (w 0x154e25e84770552 0xc7a2c9cabd1201 0x9c416745dd85ee 0x18564c387088c13)) (q (w 0x1ae638385f90e1a 0x12b4255826f06bd 0x131c26684870916 0xd7e27286b084df) (w 0x2012255c0bf13dd 0x137431389830112 0x205c2da826e895b 0x53c29285270eba)))))) (q (q (q (q (q (w 0x1cb403c81fb01a6 0x1cd430086650c46 0x293c51a84ad0dd2 0x28d41dd8a5e84df) (w 0x5940b18a4f04de 0x26ec585426f8956 0x241c35884ab93c2 0x2fc137871909c2)) (q (w 0x1c4c39c8810895b 0x93c12680cb031a 0x57c2fd8079120e 0x2fc38c84ad04f2) (w 0x12ae10e84aa895b 0xe7c4c184e1155a 0x2240a785250fa2 0x138425589d089bb))) (q (q (w 0x189a39ac0d30c4e 0x256427087370776 0x58c39a84dd0956 0x1ab226ec26f095a) (w 0x137438084e10956 0x9be256816304de 0x257c30e83750e05 0x172a1bac7150dea)) (q (w 0x1d4423a84870f12 0x7bc55e8713097a 0x1e41ba8279059a 0xdd613780bf0bf6) (w 0x57c4af8b0d0c39 0x2fc37a871106ea 0xd7e05f871506be 0x180c2fe88fd0bfd)))) (q (q (q (w 0x7bc16643758c02 0x11dc0f482770957 0x123c26344ad838a 0x123e243872f0e5a) (w 0x122429b835d0ae5 0x1c9c392819906e6 0x123c223830b089a 0x20141ce8375004e)) (q (w 0xb6429388170eba 0x34c0a785250fa2 0x1ccc271870c804f 0x7bc0f580270776) (w 0x267c0d18277059a 0x149c2a284ad0552 0x11d411e80d3029e 0x29ca013c593097a))) (q (q (w 0x27f44e4802700f2 0x58c0b2826f12fe 0x13942f8402786be 0x23f41ce430b8c02) (w 0x256435d86b70d6a 0x16d4561435d89ca 0x1f4440b835d0e5a 0x53c29285270eba)) (q (w 0xc2c57c807901a6 0x5940b180271432 0x201430e402786be 0x1dfa185c6f512be) (w 0x17ec49b86350236 0x1ac4185815f0f56 0x1c4c0db808905fa 0x2fc16086f50e22))))) (q (q (q (q (w 0x2b32160c26f004e 0xeec335888f00f2 0x1adc1fa865e8617 0x24ba1aec62d0d5e) (w 0x1c2438381fb1222 0xd7654b835d09ce 0xc2c1d082fd0e51 0x149c3e8881706ba)) (q (w 0xc2e06989790a4a 0x188408d82fd1051 0x181c2f3861f0c22 0x7ec4b1411b8616) (w 0x1bec37c852708b2 0x46c37f85f70ffa 0x5740b28163036e 0x9e13780270582))) (q (q (w 0x2c2a08dc0bf1395 0x93c3d987e5020a 0x2b1413d821d05ca 0x2fc013811b0e32) (w 0x9bc0fe84d484df 0x46e013827b0236 0x71407787d70559 0x255c12881e90436)) (q (w 0x2044293818d0a8a 0x7bc4e480d3029e 0x2244fe827b059a 0x9c08d880102ba) (w 0x9ec58541fd95a6 0xb063dd892c84df 0x9c400826f1529 0x127a137c1fd0236)))) (q (q (q (w 0x11a41ec830b85c2 0x12c421984f508fa 0x9ec0fe826f0a66 0x5ea013c11b004e) (w 0xab415489030252 0x18f403c89048237 0x10f20fec6010e16 0x9c167426f9156)) (q (w 0xd7e4cf82a886bb 0xd7413b855315a5 0xd760138a470c12 0xdce24984e30029) (w 0xd76013867306b9 0x26ea1bac02710f5 0xe7610e88c903ba 0x24ba1fac2710cdd))) (q (q (w 0x1ad422c844d9036 0x1aec35b89590be2 0xd6c496448f8d5a 0x26341dd844c895b) (w 0x1c0439b86270c0a 0x8042478abf09c2 0x9e41ce81ef07ea 0x9c16882cf04aa)) (q (w 0x123a1cec35d06ea 0xfd60f788d70402 0x21741ad88810ba9 0x1c3438487071606) (w 0x2a5c56b84e70de6 0x11361038581094e 0xfd422682011575 0xb3c168825504f2)))))))) (q (q (q (q (q (q (q (w 0xd740db80270c12 0x1762013c375073a 0x7a125c24b01be 0x16ac358435d804e) (w 0x3dc26643758d76 0x3e43ae814f012a 0x172c2e1852b0a32 0x18042da835b125e)) (q (w 0x3ec26340f78c46 0x14643ae80950992 0xd6c49785cb0b86 0x24c40fd8a8c81f3) (w 0x1c940fd85fc81f7 0xb741768588873b 0x113622c80f887eb 0x24c03b811700c5))) (q (q (w 0x14ac28c87f30292 0x3e42e585c10952 0x18e03d835b0916 0x197203bc2f710e5) (w 0x660b483810032 0x22439980f70e59 0x3dc271845e81ef 0x2240a78527102e)) (q (w 0x17b422c806281ef 0x1a0c343860d0c52 0x1a2434086430cee 0x5740d180f70d0a) (w 0x12f423a8019040e 0x3ac07484650b26 0xb2c42180cb01ce 0x2b9c1ae897f03de)))) (q (q (q (w 0xb34480851a8033 0x66573897f0032 0x182416782770aa5 0x2b9c0db8ae70032) (w 0x239a031cad30033 0x2fc54c40f78cce 0xb84075817681f3 0x1c424f825100c2)) (q (w 0x11b4234846b0362 0x13dc103812d082a 0x186166858109f2 0x1c635d844d0d6d) (w 0x139c386844d0e11 0x139c383411780e2 0x2a5c08b812d8d6a 0x184253808915ae))) (q (q (w 0x5740b18165011a 0x7bc07b821f01f2 0x7c0138ae7059a 0x1c0a013c0630032) (w 0x13242ed852b0f2a 0x273c3a88581094e 0x18635887130e2e 0x16042bf808f0941)) (q (w 0x246c03885f0811b 0x7ec08b40718c22 0x2b5c2738a970e12 0x1c6044812d00e2) (w 0x1840b2808d094e 0x954138827904ee 0x6400f80bf004e 0x266a013cae700c6))))) (q (q (q (q (w 0x2a5c386870903f6 0x2704293881709ce 0x3e601382ce80c3 0x129c00f8af300e1) (w 0x9e430482d1011a 0x18c01380f904ee 0x142200ccae70032 0xed4389402780ea)) (q (w 0x9a031c72f0df6 0xfd2013c0cf019a 0xe2a038c2e905c2 0x87c07484a30722) (w 0x17aa03ac37b0cea 0x1654305808d84da 0x133207cc55d0ca2 0x15a43ae878d15ea))) (q (q (w 0x45e21885a10b32 0x52610e886710e9 0x5a654a8a471612 0x6de10d80e910d1) (w 0x45409484bf112d 0x7c57b80f910f2 0x87403a88690196 0x5a400c8429148e)) (q (w 0x5a64d7856681f3 0x116a07cc0f91529 0x9e606f88150fba 0x5da1aec0e70fd5) (w 0xe2e2b8817d0f36 0xe2c1d9c3b310f1 0x2a5407c8a4704f2 0x1b14202858a81f3)))) (q (q (q (w 0x1b3a1fac6c30d9e 0x1b12226ca6f10f2 0x116e094862f14b6 0x184c1e28651089a) (w 0x2164361444d8196 0x7c309844d01d2 0x117e0a48a70889b 0x67c361444d889a)) (q (w 0xe04317419f836e 0x194422d887907ea 0xfd606580e701be 0x121419084750885) (w 0x116432881cd11de 0x524367819f0d96 0x1b2c00f845907ea 0xfd613e8a56833f))) (q (q (w 0xed436180e708bd 0x67e00c844d033e 0x187c1368357022d 0x13143a4814e822f) (w 0x11360fc83570112 0x9b44e4445b8196 0x116c0a481170bd6 0x45e0cf801f0032)) (q (w 0x117e38384e30e4d 0x2241a587f30989 0x5244e4446586ae 0x7c08b83c508b6) (w 0x138c3754117833e 0xab41558179043a 0x15d2235c0df0cb6 0x11ac0a482ab0436)))))) (q (q (q (q (q (w 0xaac10d817888d7 0x22142354485855a 0x28fc221446b822e 0x117c02e805f08b2) (w 0x67c00f845b0292 0x874506405f88d6 0x5f4095865b075e 0x28c206fc0e701be)) (q (w 0x63425e81e708ea 0xcdc12581c5030e 0x7e4095821b1366 0x49c1d787c28497) (w 0x7c2f582550496 0x117c06f81490532 0x11ac02f80df0292 0x17e08b819f01f2))) (q (q (w 0x9f454f83f502d9 0x5b60738a3881bf 0x20ea125c0170909 0x37c23a8813053a) (w 0x24e4222838d09fa 0x27f443483ab06fe 0x4a422d814908be 0x7c2148019001e)) (q (w 0x1fac0db89fc81bf 0x11ac06f816d0292 0x3e402f83b1076a 0x29aa02fc117033e) (w 0x52453540df90f2 0x37e02f80de81f3 0x17c06f824b0b29 0x1d54073806281bf)))) (q (q (q (w 0x29ac0a480cb14b6 0x10a4094863b0e12 0x165405a80f8822f 0x17e02f80df022e) (w 0x64065844d1535 0x203a05ac05f003e 0x37e22c81f906ae 0x271c1d682f708c9)) (q (w 0x7e406f83b1076a 0x7c00c8a9b025a 0x196a05ac05f016a 0x42206fc64d09ce) (w 0xe9a07cc0c102a6 0x128a02fc0b500be 0xd7430540b586f2 0x60c0798296822f))) (q (q (w 0x1c408b81770302 0x121435d40718732 0x3ce377870d09ce 0x138c35d88790e65) (w 0x1aea08bc70d09ce 0x45c079416d9542 0xe9434440f380be 0x9e42d141178252)) (q (w 0x1bfc15f8625022e 0x5de02f870d01e6 0x5dc08b81b70b45 0x17c0b6805f01e6) (w 0xbc41c3896880bf 0x10042b940f386fe 0x3ce079890c822f 0xe2a0bbc3350655))))) (q (q (q (q (w 0x25542d0419f90f2 0x9e61c788dc8497 0x2d201cc0390759 0x12cc47040b5896e) (w 0x87c1bd84a4853b 0xb8416e83a8843f 0x1e340fc87c8857f 0xcde1e6876a85bb)) (q (w 0x1fda1aec3cf057d 0x40e0ab81030a66 0x1a7c39281930f31 0xe1e0ff865286ff) (w 0x1ada1c5c37f0d09 0x1a7a1c6c5f11416 0xea21d7c5ef1416 0x7340bc43f5861a))) (q (q (w 0x1116416868e8853 0x22436589d70d1d 0xcc01783ac889b 0x11960b282d088b7) (w 0x11ae4f380d10e99 0x121617782f1083d 0x10f2247c3591441 0xdec11144a986ca)) (q (w 0x13561408996897f 0x12fa26ec0d113b5 0x135c24f84a1050a 0x57451344a191a6) (w 0x238426987f7062a 0xa2c431894a897f 0x135e0ad84a88517 0x236a270c3570e11)))) (q (q (q (w 0xc0c3c944f586ca 0x242c05b84a48607 0x1f3c0a540b78756 0x1d2445b8a9689fb) (w 0xb1456b855f09ea 0x11ae14c825f08d6 0x2a5c07a84f515ad 0x22dc1bb8133099a)) (q (w 0x158c3a4851f0eba 0xa64162855f0ac2 0x1dfa07ac9bf0566 0x2a5c1d6835b05ee) (w 0x9b456b84f501ce 0x1a5c384845901ea 0xacc4df870708d6 0x1c0c3e284190c66))) (q (q (w 0xff4273870d0d8a 0x174207aca930532 0x1ee400f413385de 0x7e400f43778e12) (w 0x1c1c38484590fb2 0xff4273870d0d8a 0x3ac06a40f581ea 0xd161a2879e81ab)) (q (w 0x18cc159874b115d 0x247406584e70d8a 0x95425884d30f8a 0xe2425889190a66) (w 0x139c1bb86c48567 0xacc20c825513e2 0x134c29983fd0622 0x3d654980f50962))))))) (q (q (q (q (q (q (w 0x186044829900c1 0x1c1a159c1650951 0x1f1415984e700c2 0x18654980f5003e) (w 0x11ae35c878b1609 0x1c241ab87bf156d 0xff403084e70e06 0x1712030c299003e)) (q (w 0x1c1c04483571312 0x139c38687030e12 0xea405b82f7087e 0x18420c8299003e) (w 0x28bc27b40b79526 0x12a621f849708a2 0x88e11187a712ed 0xb3c57181b90029))) (q (q (w 0x12a411188f905a2 0x186c2358155008a 0x1c1c26e819308b2 0x1c3438187090d2e) (w 0xbd405b837b09ce 0x18420c841d0836 0x2a4c07a801f07fa 0x11607a80190532)) (q (w 0x15fa030c0d109f9 0x128405bc2850b02 0x11425885331112 0x116549829901ea) (w 0xb2207ac3cd0f89 0x20cc467422390da 0x1d7438384590ee6 0x1c241ab842b0b32)))) (q (q (q (w 0x139c38680f50e06 0x1141d88a9307fa 0x10ae101894a8837 0xf3c250c38f1231) (w 0x11420d8a930962 0x11420d83d311e2 0xd7420f40459526 0xd7617582ed0ae2)) (q (w 0x34009801701bd 0x2392022c299008a 0x20e220dc8b1043a 0xe40a444a98712) (w 0xd14245403990ea 0x214c40b847307f6 0x149429381c50b22 0x22458087a30a46))) (q (q (w 0x1cac4c681f9023a 0x24c432087370da6 0x10cc46e836f09be 0xcfc19a85d707fa) (w 0x1fdc21184a9084e 0xf440468626868b 0x1b4c39589490762 0x175c26f89310e6e)) (q (w 0xd143fb84230952 0x584136861a868b 0x282c27685f90992 0x15943ae881706da) (w 0x7e422c89e30ac6 0x1a5c086861a87f7 0xec412a825f04da 0xdb427684c70992))))) (q (q (q (q (w 0x158c2b2875d102e 0x175c0fc83fb13c6 0xaf4383870908b2 0x1c3c38686330d8a) (w 0x43621187f7068a 0x1e0c15ec5cb125d 0x24c40b28a8d01f6 0x189c131806081f7)) (q (w 0x64c07d894907a2 0x26343528089023a 0x24c432087370e56 0x2b9c25485d709be) (w 0x18608684230fee 0x1d9c1ad81fb0b5d 0x3ee3848b050bf2 0x98c06887690999))) (q (q (w 0x25241d883d10c36 0x64c04480fb02ca 0x1c2434b84590bae 0x2b9c030870d0e0e) (w 0x108c3fb810d0952 0x17f40c985ee80c3 0x1f040e685d8821b 0x126c24b8473008a)) (q (w 0x1d0c213833f10c2 0xf3c47684a906f6 0x1863fb842300c2 0x5e21a2c9f711bd) (w 0x2324441805d024e 0x95406589f280bb 0x108e2ef85a487f7 0x109e094812702f9)))) (q (q (q (w 0x2262254c0d112f1 0x198a211c21d0846 0x158c3c644ed84be 0x64c12f84fd89da) (w 0x1cac3528737131a 0x7c26f89310da6 0xc0c4f4811a8a33 0x21ac0dc82950f3a)) (q (w 0xb441c082cf087a 0x234428c815d0566 0x18420b8a951332 0x354213819e8a33) (w 0x106c4cc88d10cea 0x2a5403084130a32 0x9e61c48278833f 0x1c640fc898d0fb1))) (q (q (w 0xff426f89310da6 0x189a28cc01f033e 0x24c438c86a509ba 0x7bc3ec451b89be) (w 0x1374313815505a2 0x24c438c86a5131a 0x7c0cf83fd09be 0x232228cc0610a32)) (q (w 0x9e420d851f88e2 0xe4c4fa441b890a 0x1cf40cb43938712 0x67c20d85188a47) (w 0xfe445b419f952a 0xd3c1b18349151a 0x55c46386268a33 0x16142af8519144e)))))) (q (q (q (q (q (w 0x7ac2a387670fc6 0x1a940fc81930112 0x137c49886d30e56 0x67c0308413003e) (w 0x11cc4a782a88a33 0x25d419581e103ba 0xe041688a27097e 0x2a5428c815d0516)) (q (w 0xf3c03084170826 0x17454a428b833e 0xf3c468828b01aa 0x1a7a145c19f00c2) (w 0x2182195c7250326 0x22d220bc8dd092e 0x7140f385470f6e 0x125e0fc841708e6))) (q (q (w 0x125a25fc25d0f71 0x64c25f862707ae 0x1b4c39587190d4a 0x67c1fe84df1262) (w 0x107c00f8335067e 0x125e145848504f2 0x125c4b7851b003d 0xa2c0cf806107fa)) (q (w 0x12fe06887ca892f 0x19d4075842908e5 0x108a20bc039082e 0xcfc24284170a3e) (w 0x125c1c9841f066a 0x67e54a819f0516 0x1c2422c84d701f5 0x234433e87070326)))) (q (q (q (w 0x67c34b80611332 0x1b141fe83768517 0x97c145819f0e06 0x67c38686970d8a) (w 0x64c22c80fa8517 0xacc33e87090e0e 0x67c030899911a2 0xa244be801481f7)) (q (w 0x11ac30d8ae3081e 0x19f4384819309ba 0xa2c07d87030e0e 0x1c3434b806107fa) (w 0xfec2fc40fb833e 0xa2e1b189b10f3a 0x289c0ab88c70c35 0x7ac3b3855f0516))) (q (q (w 0x64c38481f90112 0x104c46887070cfa 0x1b1407d869700c2 0x13c43f8428b833e) (w 0x1b140fc808910fe 0xff433e81930e12 0x1c3c14587030e0e 0x2042145c19f0d2e)) (q (w 0xb44581819303de 0x57438382b30cfa 0x186c06883cf11a2 0xa2c34b80fb12de) (w 0x1c221bbc19f00c2 0xddc381867d09ba 0x3ec145896f0c36 0x67c03083fd0d2e))))) (q (q (q (q (w 0x1f0c43c865a81f7 0x2664468867501aa 0x14f4026428b8d5e 0xb942968513031a) (w 0x9a413285a108f2 0x1ee445a887f04aa 0x135430d870903f2 0x1c141fe86c50836)) (q (w 0x1c0c10e870f0cb2 0x3ec030828b0cfa 0x2b9c0cf80450d5e 0x116427e404d81f6) (w 0x1ad40c986b700c3 0x1a3435d825f003e 0x1d2447940fb8d4e 0x4742dd806f0142))) (q (q (w 0x59c45c89eb08b6 0x40c308829101da 0xc54188880706f6 0x134c12a891d063a) (w 0x3ec2588533110e 0x1f1434686af0d4e 0x13420c862d01ea 0x20d449740fb808a)) (q (w 0x1adc48d845902cf 0x1142f8807d0d76 0x221c05b419f803e 0x67c25885cf0a66) (w 0xacc00f86b50326 0x1343e280f501f6 0x1ada05bc0450d1a 0x1ac4357801f1582)))) (q (w 0x3ee05b80450c5a 0x276c45a80cb1151 0x18441ea819f86ae 0x7c35b808909ba) (w 0x2dc358868d07fa 0x13407d804511e2 0x16f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(5,98967590600839),(8,98967590600871),(10,98967590600794),(12,16644579511),(15,46),(17,100957333674372041076719688),(19,123615100178949695544107023),(28,8966090515552404955286),(34,133605495595067),(38,1135040711592960194),(39,6774572422831445352316657853841474),(45,94017909022854),(46,8965991420967171367046),(47,136351723864161),(48,4928925149332817701202931799679014),(49,1117015867252408409),(50,9335174031210079281335),(54,76472675432724834878128272),(55,130302598029450),(56,614085967264411779022424457350),(58,74962366942651357987012755),(59,118761684787223),(64,1585335794821365789),(70,36574175471422335386771481),(71,98968060395688),(88,121508115734677),(90,1139544310817661106),(91,8966113033551011594422),(95,106115153797167),(99,1121529912039489715),(106,972895730502393991),(111,102264380407942),(121,1089989317391171718),(122,9335065932723790733506),(123,101167352135857),(124,55616380669045303061651592),(126,963853890657984601),(129,5050921698178590417467968480026775),(134,819734300173066256),(139,1010189298781447905145468289090),(141,873801143456866438),(146,292764765326270486),(150,1523814),(151,3383607),(153,123160135016604),(163,4464359791306752598030),(164,1094477526070378630),(179,34155991543079228959498254),(180,176479200354392),(181,2064486),(182,16644522104),(187,14832722058),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(191,2515266397298923014271456770277404),(192,873791246241448070),(193,873797843311214726),(197,80273610948733),(199,136902151168176),(202,1090000864746487964),(203,26391433527322),(204,10847144912192706764806),(206,100066833784966),(207,65289926868101760922542094),(208,12215181446),(212,1121515618656944322),(214,16616688727486171559200521059907477510),(218,1368201),(219,968376736503980166),(227,1342104577746755594),(228,102815948292235),(235,1121515617918664857),(241,12550594707),(254,10552627567043258761263),(260,12886352016),(261,299615645646426766220475121711),(264,11289920815357093109778),(266,102816282968111),(271,1094498968694874259),(273,11807033199947460124720),(274,1089971177462849682),(275,123708011520153),(281,436899746758737942),(284,194067023912998),(293,194075681103928),(311,8301971694054997754009),(316,995413729444692162),(333,35738087718959),(334,9187573047126296010952),(344,12550774938),(345,1013428676904624273),(347,123617277192009961460531234),(349,123315045737123898500644930),(350,1945617168410738705),(351,14497276099),(352,1914086472320417806),(361,297137347494716228791800496162),(364,188022327369750),(366,4169256925423617753102),(371,121510599205058),(380,53332153016342),(383,102816753819818),(384,12027736550504451858438),(385,968386083560824967),(386,13423403142),(389,134156727894211),(392,1049457474863251650),(401,16980345005),(403,1486237360156401674),(404,16912924726),(405,100063074705447),(409,500916249596007452038377671161135122415682),(411,9335065930524633235650),(412,1139540462124204226),(414,435806883542358030672054009992),(418,7969961829223347151000),(422,183623408468015),(430,1135040711592960195),(431,842273747176341672),(433,1013426478418247825),(437,15034097808),(438,13577348635934797389872),(440,9335173998771600531624),(441,133052987965608),(442,614085966194104255948389826616),(446,117661972979858),(447,93698466179973723241988143),(448,12550643851),(450,139104932823221),(451,1657386792527601681),(453,11437801047360073637938),(454,13577641386952737955898),(457,1094496219781619895),(458,1013416579323601041),(459,166029477404714),(461,8929061902373466046632),(462,79171682705455),(465,463919145969459214),(466,1116978477548707887),(467,1523824),(471,13577623372554228473910),(473,133603213631627),(476,2515308503280075497729613917339700),(484,1089973926376145066),(492,1121520016837673154),(493,1013430875457790097),(494,1090001414502400180),(501,9150688561780017922200),(506,972895731106586825),(507,7896048723000072126550),(515,138553498763357),(516,193522167455817),(530,1585329197751664657),(531,1022419930287661190),(533,1121502421430042769),(544,23757471843),(545,133056746307754),(546,9150449851754151936057),(549,4316799350066922192914),(550,7084369414624242950166),(553,13208337187767973240879),(554,1400676115538296870),(557,118761685377159),(559,1982566),(562,123708011577489),(571,130304208887976),(573,1139547611231355057),(583,53332488175633),(585,1089970077414260850),(590,1585333595798208599),(592,9335151502766246666396),(596,157233854144537),(597,12953518129),(598,12322934004626560786446),(599,1121529912375042229),(602,1121529912375025817),(604,139104530170037),(606,1139547061408858292),(607,292764215570382873),(608,9298276039463032750258),(610,124523824041332732282282032),(616,193521630584920),(618,1121514516997619865),(622,4169401060403439853593),(624,6510297169),(628,1837536825339232314),(630,1042418959786412277015595376678),(634,1013428676904296593),(639,5903611203607747166289),(640,4464580488031405129753),(641,14315123789751604543522),(642,2312442300355490579888528234397714),(643,14942159955973048975366),(644,15089733908562725388294),(645,15089887040847405711394),(646,3449143),(647,4169432579004432842800),(648,3357523620038325805070),(649,3547439),(650,3481873),(651,3514641),(654,1292558934397468686),(655,133605898018999),(656,3023135),(657,864770296446795802),(660,963869287847886934),(661,3547423),(662,14647165183078376472610),(663,107295856132375647535620130),(664,3187015),(665,1139547611231617208),(668,3186987),(669,3219755),(672,792372905794208187097280798734),(673,16624574905800796888285198),(674,3481903),(676,34155991687194967395319822),(677,3186995),(678,14315123807345938333762),(679,282270278373146871828672757766),(680,34154552728568326877552662),(684,3547447),(685,111612980969628),(686,80273610948710),(692,3547457),(693,3252579),(694,1099011914909532372),(695,14647165200672710262850),(697,15052993570294320398402),(700,3187019),(703,124806650757288),(704,16980541613),(705,43985431379982),(706,3514703),(714,80273610948720),(718,1139531666232508610),(719,118207567044679),(726,2941263),(731,9335147005764091469994),(734,1121529911972421813),(735,71635238106271946609098888),(738,13208413754460270772294),(739,134156727574675),(742,1139544311555645621),(743,139104933011682),(745,130304007536784),(750,8560262142083443261511),(751,14564352151),(752,19194404878),(753,123708816728209),(754,157236001693710),(757,36574175471422335386845231),(762,106115221397649),(778,111225639980535815757750289),(802,1945606172422307854),(804,819735405792378934),(808,864771402066083904),(809,1657386792527462417),(811,869297544836251801),(813,80273610948698),(837,16616688715106468934918845048620662790),(879,33853022344527157685223464),(924,1008885488952279089),(925,1639378441399271468),(926,105562780344367),(927,1504264404458881094),(928,977397681399365826),(930,1360113478899417105),(931,3383655),(932,3383583),(934,21542158358),(935,1364647868610920486),(936,1117015860474355808),(937,3088695),(939,238048629948464),(940,2941215),(941,157784281120816),(942,3449209),(943,1585333595798167632),(944,12988012083499487592462),(945,1441214007528062993),(946,977399330331181209),(947,3383599),(949,1139534415011578050),(950,1067469673946742978),(951,4464621029226963206169),(952,4464634536726706651192),(953,13872496542763753201752),(955,508960090112778262),(956,3023183),(957,1896081971361808440),(958,36573843430029008950460454),(960,3481959),(961,29058351118),(962,436897547735842830),(963,307042076661049923723839471650),(966,1441214007528063023),(968,2482463),(971,8965991420966902775942),(972,11437526296992653131814),(973,76171477315281164759933111),(974,118211527385238),(976,14027382918),(977,216198623455821838),(978,157233853964302),(980,139104596893867),(982,1121523864993988761),(983,1139547611231568050),(984,292766964349321230),(985,869297544769192109),(986,963850593868234838),(987,3514721),(988,4169401060404111015983),(989,3481935),(990,31133049948863736691679246),(993,707150362641645626),(994,1139534415615557826),(995,1139531664957218976),(998,1292563332980850710),(999,1292563883072208918),(1000,3449175),(1001,2810143),(1002,396364600662245398),(1003,10470252679),(1004,508963939007823920),(1005,1292580925569687590),(1007,9150548936445525671993),(1008,1121530461929537689),(1009,3514655),(1011,1540279456911474743),(1012,102816283852946),(1014,14430003350),(1015,76473745663672969002844328),(1016,2398346971951317434382),(1017,3383631),(1020,1139547611231748312),(1021,2744607),(1023,2941271),(1025,1139547609419415733),(1026,396364600662237198),(1027,9335174021313266729120),(1028,252231819058159630),(1029,13208413754460270542886),(1030,292764765326065678),(1032,216198623187353614),(1035,3481969),(1036,9039999100583060857002),(1038,9150454355355390812312),(1039,1441187618644942865),(1040,100061598310439),(1041,12549775403),(1042,102816753819802),(1043,2028448957264014187361744988487686),(1044,62127104802833),(1045,13872496542762679066649),(1046,1116998270905163831),(1047,7626800096939443895885715120914528),(1048,13208332681418425950255),(1049,16979501165),(1051,13872496541113814548536),(1053,36574175493948579860906031),(1054,16980344949),(1055,1117027414004408500),(1056,139102986346675),(1057,7121285486749557293206),(1058,16980344941),(1059,138550679658550),(1060,1116976276981891161),(1061,9664208945),(1062,105565532856492),(1063,247605539200120032794440384522),(1064,16912678936),(1065,3449191),(1066,995413729243398294),(1067,1013429227600052418),(1069,2398328961401165651982),(1071,136903694032953),(1072,136905573990600),(1074,1013428126947156118),(1076,100617260548230),(1077,106115020095632),(1078,1116992773347090489),(1079,9150454355355659141272),(1080,1049455275437293762),(1082,1094477526070509718),(1083,123709555318944),(1086,102265050841115),(1089,133603213631642),(1091,1121530462063894697),(1092,136905573990569),(1093,118211594494102),(1094,100065222246415),(1096,917563),(1097,8154384215269987958920),(1098,13208332681419566800943),(1099,436899747295608854),(1100,1094498968359362743),(1101,252231819058135054),(1102,1441220604597829661),(1104,123709555384477),(1105,3579064714900986707990),(1107,106115221397657),(1109,1013429226861772953),(1110,436897547735482382),(1113,1657386792527863856),(1114,193521630584924),(1116,139104933011692),(1117,873792346357121158),(1118,391843957598208026),(1119,436897547735482390),(1120,1657386792527921249),(1121,396364600662482970),(1122,963832448436150321),(1124,133603213631658),(1125,138552827142230),(1126,100616656593031),(1128,1013431425616593053),(1129,1121530462130938039),(1130,16979435613),(1131,837768498281513018),(1132,133603213615274),(1134,972895731106513090),(1135,7969961829223346929810),(1137,1121520017039089872),(1140,1121515068766970056),(1141,157236001693722),(1143,508960090112999471),(1144,1139532215182966941),(1146,106114214731921),(1147,1139544311555875029),(1149,106115020095641),(1151,106114483224721),(1152,106115154485424),(1153,12550750355),(1154,157236269916174),(1156,1103514961828012178),(1158,118211594076294),(1159,16616688737389691836617105506075492358),(1161,136354475090016),(1162,869292046405599376),(1163,11142297321521979711502),(1164,1139544861177446556),(1165,837748699420827695),(1166,128107534688406),(1167,11142297321521979711505),(1168,1139547059328082074),(1169,1008906378531954727),(1170,139102986543277),(1171,16913006656),(1172,16913268832),(1173,391843957598208014),(1175,1657386792259026961),(1176,2064496),(1177,1504264404458881038),(1178,12885925952),(1179,1008885488952279121),(1182,4464634536726975152184),(1183,117660629655616),(1184,121510397894802),(1186,68010084114037180200067220),(1187,1094492917018550406),(1190,111225640025577860217970735),(1192,139104932954293),(1193,136902151110825),(1197,9150404799260976144438),(1198,1121523865061171383),(1199,1117015867252736089),(1200,1914087023150120998),(1202,8929061902373466046630),(1203,123709823844433),(1205,136904298733721),(1206,102816485163155),(1207,136902150955161),(1208,100062068351030),(1209,8302003221452083970208),(1211,65288783476248604570755208),(1212,19193520150),(1213,616555801939071663091001532552),(1214,106115020071065),(1215,139104865894573),(1218,101167351849095),(1224,819740354534367366),(1227,968375087236792473),(1230,12550815787),(1231,842273747646120104),(1233,1089950282312196177),(1234,7121285486199533084817),(1235,1094477526137757831),(1236,6899911046515666509959),(1237,1094498966681591986),(1240,136903225057464),(1242,1121521114201645228),(1244,98967590625448),(1246,1616818657659502606),(1247,10469466139),(1250,9335174031207931773085),(1251,14362820694),(1252,16241590296),(1254,117657945169943),(1257,117659959230487),(1258,684577383084515351),(1259,3800277003555106373646),(1260,1116992771199459367),(1261,508960090381213718),(1262,1504258906229653551),(1263,1396163716999208998),(1264,133603213631661),(1268,7932973744041330139274),(1270,26391433494550),(1274,1099011913835569335),(1277,15975425339125202829350),(1279,792356586439530737681744535600),(1280,14362320982),(1281,1121530462734917785),(1283,8302007717352176853137),(1285,1657386792259166225),(1286,1094498968627724434),(1287,1121529912375124149),(1288,8302007727250063229073),(1289,14351864157160289263626),(1290,1288147150836514842),(1291,117659958722583),(1293,139102986641621),(1294,139104933011676),(1295,123708011618457),(1297,1585333595798208585),(1298,136902151151776),(1299,9187491972985744785565),(1301,14362001423),(1302,14942159963120948363279),(1305,1292559484488859662),(1307,139104060121269),(1310,963849490866233359),(1312,9187491979583485919392),(1313,16913465464),(1314,1982589),(1315,2064626),(1317,6899906541266771706006),(1318,211692274780913678),(1320,216198623187353617),(1321,11289970354952994185234),(1322,3209981193196400885774),(1324,9664471121),(1326,7822320313841489158285),(1327,138554706690072),(1328,7516905543),(1329,1139547609419391129),(1330,842272097908883612),(1332,16617053857906804222962006482395258895),(1334,1089950282311655439),(1336,16241918016),(1338,96723215973965195295293487),(1339,1292595222710853680),(1340,13577312604388260847663),(1341,828762948831117480),(1342,105559626489920),(1343,12550815917),(1344,4169432588352093691951),(1345,11807051200046479900719),(1346,85772310036623),(1348,102816418201768),(1349,102815746982026),(1350,16912613392),(1351,15939572200086308519950),(1354,2064570),(1355,12483428368),(1356,15033909344),(1357,12886425664),(1358,1825580289944846965891783660290054),(1361,139104933011629),(1362,1094492919233421465),(1363,13087326310),(1364,1116942189973676087),(1365,6825804267362915459119),(1367,98967590600816),(1368,11437823592292419944470),(1370,98967926169768),(1374,12148154512),(1379,1292595222442278960),(1380,698084333675954190),(1381,842270990074765326),(1384,76473745668175471400386712),(1385,1982650),(1387,12483493912),(1388,12483739702),(1391,1585352838258368600),(1392,13577312604387119849489),(1393,106114483200145),(1395,16913014967),(1400,12987624804171660402780),(1405,869295894964707473),(1407,157236270063645),(1414,463919145969639449),(1419,138552827338838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576098,get4 s2576098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ee09984a110c1 0x2032134c7cf12f1 0x1292145c07b03fe 0xef441342e5868a) (w 0x10b40438083015a 0x7ac3cc824308ba 0x1d9c09784ed0f6e 0xb242af85630ace)) (q (w 0x17fa041c25f0326 0x15da043c725123e 0xc9418081c70a76 0xd2c0f481d30322) (w 0x1f424481eb0692 0x13b21bbc5fd06b6 0x212c04343fb88b2 0x149c310854509ea))) (q (q (w 0x224134890501a2 0x18ec392825f0326 0x18e2207c01f0e5e 0x64c1fd441395fe) (w 0x157c2b187490826 0x14421fdc25f0f1a 0xfec31f89d90112 0xf3400f840f03f2)) (q (w 0x97c0c9806087f7 0xfec38687070e12 0x186026801f0f8a 0x1cf41ad807d0a91) (w 0x9a21fdc6cd0be6 0x20b4309840f81a2 0x64c22c83fb09ea 0x1b4436687c501ea)))) (q (q (q (w 0x13400f80610d96 0xebc27a822280c3 0x149c3a488170abe 0x11640fc8089120a) (w 0x1a3c34f87c501ea 0x1a5c351862b0d3a 0x186026801f00c2 0x288c15a83bd0dbd)) (q (w 0x158c2cc82c5085a 0xb422d88928827 0x132a016c3ad060a 0x2b401683b10896) (w 0x14341bf82430196 0x7d40f884130eba 0x64c04181ef0e7a 0x18ec392871304be))) (q (q (w 0x1cbc38e86610dca 0x13b2016c32d07fa 0x1c443a885630326 0x20e12f87b90f1a) (w 0xb404183a50e2d 0xb6099804507fa 0x1a7c056c4591501 0x1a8c182c6990d3a)) (q (w 0x9e4210801f005a 0xb6030813307fa 0x110439d856b0b71 0x1d1c40b84511182) (w 0x1f642cb859b03e6 0x64c3668459116a 0x9e4210801f065a 0x134275848d07fa))))) (q (q (q (q (w 0x1b1c36886cb0266 0xb6030802d0d1e 0x834220845506fd 0x4a428382af0b4e) (w 0x165417b8047039a 0xdec1ea8303075a 0x36c06c88550c42 0x64c13480cb01a2)) (q (w 0x20c33086e50e4a 0x18624683fd04be 0x27640fc82391169 0xc12041c72f0e2e) (w 0xff400f808300c2 0x2dc4788419083a 0x184a030c04d005a 0x22426e819f07aa))) (q (q (w 0x106436383fd0d9a 0x1a3c00f804d11e2 0x103a016c02d00c2 0x1d9c1cb40618326) (w 0x23fc32b40838abe 0x21ac437419f859e 0x344131826883e7 0x11c423485b68473)) (q (w 0x226c4ea823e860b 0x21c0c98376865b 0x95416681ef03d6 0x205c2a287bb065a) (w 0x53429285270a1a 0x1a7c41485ee810f 0x1c340a3861a865b 0xeb417b832d010e)))) (q (q (q (w 0x4543eb820d01da 0xb941bd89210fd2 0x7c04483050732 0x72c2ad8472810f) (w 0x89c16882070ba6 0xc1c159808702c6 0xc1402287c501ea 0x21e02680b7005a)) (q (w 0x51e1bd849b0fd1 0x10b438189050c69 0x7a42a387e30f6e 0x195c16681ef0112) (w 0x51c46e83b107da 0xcd423981c50396 0x4cc2108919067e 0x7c182808711ee))) (q (q (w 0x13401680b707fa 0x195c0ee811a810f 0x554453830305a2 0x131c57889128237) (w 0x14943a4875d0b2e 0x32c526897913b2 0x127c42a83b1094e 0x248404481c5068a)) (q (w 0x4d40ac82ad0556 0xc1400f85cd10de 0x107420c88f10236 0x2dc01683fd010e) (w 0x6e423d402d809a 0x46e13c8918810f 0xaba0a3c57f0fdd 0x22e4076846f0fae)))))) (q (q (q (q (q (w 0xdec06388070206 0x134c1888315123a 0x12c405b83cf0f8a 0x31e026802d0b9e) (w 0x31c081c1330235 0x31e026802d0962 0x11fc23782ff0afd 0x12c44e288870b9e)) (q (w 0xb406388b911e2 0x22ea016c04d016e 0x3d444188c901aa 0x184205bc21f0f8a) (w 0xe3416484f504da 0x149c3a488170abe 0x1164044811d029a 0x1f1435a86b703f2))) (q (q (w 0x1a9c357804d01ea 0x11400f862d0d76 0x1ad405686b6818f 0xff400f80c70d62) (w 0x2b602286a70d76 0x1adc136845906e9 0x35418183b10c22 0x23c4358805f0d6a)) (q (w 0xff4056841d0832 0x1aec353802d009a 0x147c05b40ad808a 0x2de01680ad009a) (w 0xe407583b300e1 0x52201cc07507da 0x2a944cb827d0016 0x2dc099803901ce)))) (q (q (q (w 0x2b44f08393043a 0x2742914039805a 0x21d4426802b0062 0x3ac4d381c5003e) (w 0x232408a81350276 0x278401c888300ba 0xb400c802d015a 0xe60fc81248057)) (q (w 0x95448e86b70196 0x3d43e2853309a6 0x12c408186a70962 0x134015801f008a) (w 0x221c25788d680bb 0x107455188f10352 0xb4022805d0962 0x93a02ec04d0056))) (q (q (w 0x27844da85330bbe 0x12c4032821d13ea 0x6a419f88b880cb 0x12c4032805d11a6) (w 0xae026802d0056 0x1e641d887530ee5 0x19e40c982bf0dce 0x226432486c1154e)) (q (w 0x8340068013002e 0xb8424f84a7094a 0x21ba016c6ef05c6 0x229a026c3d10866) (w 0x13421083ed020e 0xbb417482bf0fda 0x127c258802d05d6 0x1aac1ae85cd1132))))) (q (q (q (q (w 0x11401582e305c2 0x267c17f824e8057 0xb8c185402d9496 0x1360c98542808b) (w 0x17637c892b0d39 0x1be2032c8090d2d 0x53a038c69513ae 0x1dc1a5407580f6)) (q (w 0xefc1e1857280ef 0x2de044834a815b 0x53a063c7fb1265 0x39e03c80d59466) (w 0x4141a1833f0285 0x6b207ac3e905ea 0x2ac02481d9003a 0x53c0498095029a))) (q (q (w 0x243a00ec23100f2 0x2ac0288025034e 0x53c0a681eb03d2 0x126118852b0a26) (w 0x2ac01280510a11 0x25e40a681eb03d2 0x9604487490ece 0xb1a049c1af05a5)) (q (w 0x1262b482c90092 0x2ae2b485130a81 0x40e14482830925 0x42a082c95d0031) (w 0x1e32058c4390162 0xfe4385410782d2 0xc8422181c50f46 0xa8c274411b88ea)))) (q (q (q (w 0x940f4814d07f2 0x172c2e085130a56 0x1994374811b0912 0x1bac19b411b8692) (w 0x6a61ab878482d3 0x13e20b4c3c702d1 0x1cb20d6c391071e 0x7ec3a241af83f2)) (q (w 0x87e3c085c483b3 0xf22113c7790691 0x35c347426d85fe 0x21b422242798c26) (w 0xb9627d88ca85a7 0xba63da83f712d9 0x27fa175c4030859 0x29403581ef03ae))) (q (q (w 0xff4380814300da 0x22fc21682eb069e 0x44c1d889450dea 0x1040c286f30dae) (w 0x165c2af83f7005e 0x454065814b0e92 0x1b64e388a70d86 0x1bfc37c81ff06d9)) (q (w 0x70a176c4610df6 0x1b0c2fb82ed0412 0x122437d42ed88ea 0x27404f81ef069e) (w 0xfdc020847505da 0x1c2176c137114e 0x2740f7867b0112 0x100c2474305826e))))))) (q (q (q (q (q (q (w 0xc142fb84fb0e02 0xd402086f305da 0x149c40b83f7005e 0x4e408a80cb0296) (w 0x100c23e870085db 0xcec04f85f7091e 0x1bd417682f505ca 0x4dc09c81010872)) (q (w 0x1bcc36b806d018a 0x271c1fb802f0082 0x137c0bf406d822a 0xb2412081d5045a) (w 0x95414486c3058a 0x1d24286855f00da 0x1bdc065814b0a4a 0x45414c81310caa))) (q (q (w 0x68c4e386950de6 0x1bec3ef876280db 0x1bd41ca83e30bee 0x1b0c36b83b105d6) (w 0x229a080c5970abe 0x286c1f342ed8512 0x42a182c30f11e2 0xe5404e8305026e)) (q (w 0x534039803b142a 0xfdc02081150dae 0xa3c0d981b9138e 0x19ec3c686fa860b) (w 0x95418287490abe 0x280438086c300da 0x29e437d430585da 0x1b5c1ca86f50cf6)))) (q (q (q (w 0x1bd421286fa860f 0x132a185c3b107c6 0xc2e18586ff0fbe 0x205c2cb83070bee) (w 0x149429387490eba 0x1b0c08a8073029a 0x13e425381110762 0x42409c84fb08ea)) (q (w 0xfdc020806d060a 0x271c1768a010e02 0x165c2ea830a860f 0x1d2450a430b8762) (w 0x44408a85f70616 0x42409c84f9094e 0xfdc020806d060a 0x271c1768a010e02))) (q (q (w 0x27c189876c8617 0x4e427d83070616 0x42408880c5026e 0x1b45008701060a) (w 0x271c1fb86d70082 0x4dc2df85288083 0x8ec149406d8186 0x1d040534293899e)) (q (w 0x4dc29481e10906 0x1dea182c6d70186 0xf9429286ff0fbe 0x42406580f50296) (w 0x129c1c88293060a 0x3d61d881150dae 0x16840f787df0ead 0x107421680a703ae))))) (q (q (q (q (w 0x13e41fe82e70276 0xfdc01f86d701ea 0x232c1d886c30dea 0xe544e380410de6) (w 0x1b408540f58dae 0x5340a580730196 0x231437d4305822a 0x1b2185c6c3060f)) (q (w 0x9540888113005e 0x1d242af830b0592 0xfc02080f5060a 0x1b636189c707ee) (w 0x32c01784ff0465 0x10bc03984fe81eb 0x159c3a487b7029a 0x44412a82c90abe))) (q (q (w 0x13ec380840301ea 0x1bcc08a81370272 0xb2207ac3f7007e 0x42c12a80cb0e9a) (w 0xfc08a80f50226 0x1edc17540f587ee 0xb2427b85670e02 0xec436182550526)) (q (w 0x1c0409d84fa826f 0x1d241a78101013e 0x32c017814b117e 0xfdc01f86f3022a) (w 0x1b5c1ca86f5138e 0xb92080c3b100da 0x4dc08081090272 0xfc02086f301ea)))) (q (q (q (w 0xe5437a89c707ee 0xc1c03686c30dae 0x25f4294406d8d86 0x106020806d15c6) (w 0xe52036c75b0299 0x54c02040f58dae 0x140c2a58a528203 0xb1411681d502fe)) (q (w 0x3c43a480a90abe 0xbc0a7889b101a 0x44c08582550196 0xa6434a86550dee) (w 0xbb436181a30262 0x1bca09bc073138e 0x13143a4814d07e6 0xd3c37d81f90f72))) (q (q (w 0x6e4053867b0dfe 0x4440338255051e 0x1b0c36b80f10302 0x4dc060807305da) (w 0x54c07a86f50086 0x29c18f8a5c8273 0x3641f98a9c814f 0x7a43a48979029a)) (q (w 0x7e426287670f72 0x1bfc053834f0df6 0x95414781b9037e 0xbc019867b0222) (w 0x4dc06281390036 0x1a5436a86550dae 0x1bd40a981310532 0xbb4361804301ea)))))) (q (q (q (q (q (w 0x1bea00dc073138e 0x1684218803386ae 0x1b5432a86f70092 0xbb436180f50dea) (w 0x7e437d40a78762 0x1b0c33d80a7026f 0x6e00d807305da 0x29e07a84d10de9)) (q (w 0x168409cc0890091 0x1b5432a86f7014e 0x19ec0f782ed0d86 0x1e3426c87de814f) (w 0x95422b813b8d86 0x1b0c0fc878d0916 0x205c2d08569003e 0xbb41a784310b36))) (q (q (w 0xbd4062813e837f 0x1ac0df82e70626 0x1b5c05380a5013a 0x10c07a86f502a6) (w 0x29e37d801b0202 0x84025822d0d15 0x15640a782410486 0x10bc11985a10a56)) (q (w 0xb140ea813f07fa 0x142408b41bf8592 0x8402580af000a 0x52c1208243085e) (w 0x1d2409787b7029e 0xd3c0df855f0ace 0x1bfc05283c1077a 0x95414781b90196)))) (q (q (q (w 0x195437b81130216 0x4c414c86950daa 0x68c07a86f502a6 0x271c17686c30086) (w 0x29c1d8801b0202 0xbd4186803a8043 0x274033806b0302 0x54c07f81b90366)) (q (w 0xee06080c50086 0x2740e1806b10e1 0x157c3a48978815f 0x2bc0de867b0276) (w 0x44406580f1006a 0x54c36b86fb0076 0xec400d804305da 0x8406080c5014e))) (q (q (w 0xbd401b831e806b 0x19c03581110302 0x29404f81b9037a 0x8406280c1006a) (w 0x1b5c00d80a70762 0x1ed200dc04302a6 0x1a409e80c10392 0x860a98041138e)) (q (w 0xb9c216824b0149 0xba201ac3fd0762 0x14a4061813d00ce 0x271c00d81530082) (w 0x7d40df40218042 0x10bc2d085690592 0x2940f78124806f 0xa0c3618037069e))))) (q (q (q (q (w 0x1b5432a86f704aa 0xff4065867b0d2a 0x8401f80690a52 0x54c020813d027e) (w 0xde07a86f50036 0x229c36187df0069 0x14a44bd803712ee 0x4fc09e834100d2)) (q (w 0x10400d86f50dae 0x8401f815301ea 0xff44ed86fa806f 0x30c29480690282) (w 0x6c37a80cb006e 0x54c07a80410cf6 0x1bec55586c2806f 0xff417382010222))) (q (q (w 0x1a40a0809f013a 0x54c36b80c30a52 0xa0c01a86c28077 0x42c03482550a52) (w 0xec09f813d0212 0x1b5c010803f006e 0x10433d801b0dea 0x842010c15301ea)) (q (w 0x5fc2a584eb162e 0x90c0ea81a50a06 0x1f7c16482c50482 0xb44114897b0d86) (w 0x1a404c80970a52 0x157c09f813d0682 0x1d2405480c10a1a 0x53c1fb80f10a4a)))) (q (q (q (w 0x1bdc36b80cb005e 0x4c414c86950caa 0x1cc4e3801b02a6 0x13bc0bf40358042) (w 0xb1426681d50356 0x16642b4875d0592 0x1b0c216893d0b42 0xa0c1d882550dfe)) (q (w 0x42c084822912f6 0xd0403480970a52 0x1b5c09f813d07fa 0x4c414c86550dee) (w 0x6c07a86f502a6 0xd601a8021138e 0x10bc2d081370091 0x195437b867b0066))) (q (q (w 0x2b8c36180730daa 0x14a4034814107fa 0x8408080350186 0x54c07a86f50036) (w 0x61c0c482048037 0x7e4041878c8043 0xd605e837c8067 0x12fa01bc0310341)) (q (w 0x464509403b83f2 0x1b5432a8071029a 0x18c415c85030d2a 0x151c30c87e30036) (w 0x1fc412e825b04ae 0x1b0c0fc82dd03d6 0x1a540c986550dee 0x12ac038401b8cf6)))))))) (q (q (q (q (q (q (q (w 0x6c167815f13a6 0x1bca00dca2b0cf6 0x7ac2a387e3120a 0x17dc0fd8a2b0326) (w 0x10634a867b0036 0xb743f8835b0039 0x10431888a70d86 0x195437b807113a6)) (q (w 0x151c3f185170daa 0x6c2fb81fb03d6 0x28ac33d86950326 0x22406a401b8df2) (w 0x1061b0842e803b 0x64c0f38823047d 0x1d9c0fc86950df2 0x9543c6855f025e))) (q (q (w 0x10e4e3867b0036 0x1f14033c3e109e9 0x57c47f406987b6 0x7ec0b340718cae) (w 0x17dc51e84590107 0x1c614680710dfe 0x64c03889d304d1 0x95433d86950df2)) (q (w 0x271c02186c30036 0x78445c826c8037 0x2354244404383ba 0x12f2020c3610082) (w 0x75c26d4071946e 0x128c2e38940812f 0x6c37d409989f2 0xd61c480348037)))) (q (q (q (w 0x1a7204ec3af0d1d 0x2ad2052c6a3106e 0x29e16882cf0372 0x2a616989d31019) (w 0x2be23f88190b01 0x306139827d155d 0x31607480eb0b29 0x3d638481230d6d)) (q (w 0x11da07fc1f903cd 0x21ac038826d0372 0xa6a080c2d1059e 0x89c244410b83f2) (w 0x6e411d84928227 0xd9a08bc2d1059e 0x285c07341199142 0x2fc48441238bf2))) (q (q (w 0x22d402485a0826f 0xaaa09dc08903f2 0xfe4499413d9592 0x165c29587f3029a) (w 0x138c39688b50b42 0x594300413f8112 0x7140e581d9022e 0x18020a0c4f70886)) (q (w 0x7a40ec81ef08ca 0xb3c4d2826c82cf 0x1bac0b283630146 0x18044d18ae08147) (w 0x4ac02a80590146 0x71415682a91206 0x2b4c0a0847502ce 0x10642a288170112))))) (q (q (q (q (w 0x213a051ca470822 0x7ac15a81d1034e 0x6bc16382c903d2 0xc8419280a314e2) (w 0x1c7c3328ad30532 0x157c29385450112 0x291c20c863d0e92 0x11c54540a389c6)) (q (w 0x69c2818539038e 0xb1c16482b503a2 0x24140f587490abe 0x1c7c3328ad30532) (w 0x138c31e81af038a 0x18f404489050f22 0x5062718a470832 0x16720b3c25d10b5))) (q (q (w 0x10dc3758a47035a 0x60652386eb0f8a 0x1ccc1d8808d0e4d 0x1cb41f089c907be) (w 0x4743d1408d8d0e 0x10640b1873d0c7a 0x22ac3858437087a 0x29b40e286eb05de)) (q (w 0x19e5238067003e 0x287c4b580190791 0x55c21d41a195a6 0x2340c041a58832) (w 0x71406b80d4811b 0x640f7826d0d42 0xf6437e82d1059e 0x22420a81690866)))) (q (q (q (w 0x5a65238ad30dd6 0x7f408e80a30b05 0x1c2c0b482b31346 0x1bac3e280890c7a) (w 0x1e8a051ca470e5a 0x6bc08ec11d0282 0x1c2c04480a314e2 0x22408e40a38c7a)) (q (w 0x106431e81af0e16 0x29c4523808d086e 0x1242c3811a811b 0x1c7c37486650112) (w 0xd3c39681af148a 0x28a046ca71011a 0x5944e4843b0832 0x291c04686eb00d2))) (q (q (w 0x172c1fc87828237 0x268c53684890226 0x11d408d860103f6 0x682089c72d0e16) (w 0x1f14051862300ce 0x1bac08984fb0832 0x1c2033ca47011a 0xb3c08b81050086)) (q (w 0xb9c21a831505a2 0x1bac27b84fb0672 0x19c5238ad3011a 0xd8c48a82d080e3) (w 0x7f2051c411086a 0x7ec244815d0a42 0x13e408b81650c02 0x1c423a847f0146)))))) (q (q (q (q (q (w 0x2343968067069e 0x19e3438a470dd6 0x1cb403383570e29 0x11d4244872c80e3) (w 0x291c2e584fb011b 0x4e4038801f035e 0x1ba4332801f035e 0x9c05640718e3e)) (q (w 0x2724300814d0296 0x101431e815502b2 0x10bc21883f30802 0x199404685c90f6e) (w 0x1c54385871f0dd2 0x13e408b84fb00ce 0x291c0388a710646 0x1cb4033871506ae))) (q (q (w 0x11d4033871514ee 0x9e523872d09f6 0xd8431e81590c01 0xf1449e8771080a) (w 0x272424989530e66 0xb3412a81030476 0x129c08b802703de 0x29c427c83230e5a)) (q (w 0x1c543858a4700e2 0x4fc385402780ce 0x7c1fe80670e2a 0x2ec5424027804e) (w 0x267c13b825080cf 0x1c606a80d10d2e 0x23605f8abd0449 0xb3c0b1815f0e06)))) (q (q (q (w 0x1c44e48657059a 0x138c36d8179005e 0x714039801f004e 0x2722081cad3039a) (w 0x16c03880a702be 0x40c00481e3042e 0x19c15882ad038a 0x1cc00f802709c6)) (q (w 0x195c453407195a6 0x34405f86968207 0x4160ae80d50e06 0x4141678235014d) (w 0xac40e281031392 0x7c01384e3055a 0x25fc016410595a6 0x2b4c136827b04ee))) (q (q (w 0x4dc27c402d948e 0xb3c0ae81350e06 0xa943e1802f005a 0xa6403881050176) (w 0x1cc00f802709c6 0x192038ca4715a6 0x195c1b989c904ee 0x95401384e315a6)) (q (w 0xc8c09a806680cb 0xb3411a80650562 0x83403881ef05a2 0x1c65238ad300e6) (w 0x138c4dc82771041 0x2b4c0e5801f004e 0x20ac0b287028177 0x20240fd84910bf2))))) (q (q (q (q (w 0xa1434b87090e1a 0x15140f680bb1202 0x53429285270eba 0x9c27182cb0f46) (w 0xaac08a81c5003e 0x72c32b89c904aa 0x1e8a05dcad30552 0x2ec168810583de)) (q (w 0x4540e28073003e 0x44e56982a90556 0x45408981050599 0x7c15482ab038a) (w 0x19a082cad300e6 0x16c04582ad0252 0x2b4c16682cf0136 0x16e08280710062))) (q (q (w 0x16c0d982470339 0xc608280710062 0x11fc27d81770885 0x3c048405b8396) (w 0x8d4112800f8012 0x71c0e9894c80e3 0x141c29a853f0332 0x1d9c0a681e900a2)) (q (w 0x172c06780cd0e92 0xb74055880d0abe 0x1c3438481f90f1a 0x196436c81a304fe) (w 0x5da045c23d04aa 0xab427d844300b2 0x22c1b981cb08fe 0x138c14c8a471392)))) (q (q (q (w 0x29c4039801f004e 0x92456982350062 0x25fc1b9409b80e2 0x1c404d828104fa) (w 0x196a038ca47046a 0x138c1568059130a 0x1c4569821b004e 0x7344c281788137)) (q (w 0x1c404d821b0db6 0x26e569802709c6 0x55c2fc84250e05 0x19c15640ab82a6) (w 0x42408783b10156 0x59c02489c90b42 0x196436c870515a6 0x138c34b807100e6))) (q (q (w 0x26c1128237004e 0x29c40fc8029005e 0x2022033c01f0062 0x16415640ab84ba) (w 0x1c2456980670cb6 0x3e007802709c6 0x3c0e680090121 0x2aa43c6406795a6)) (q (w 0x1d9c50b855f07ae 0x43c0fc81e901aa 0x8dc01780290e12 0x2724033822502f2) (w 0x3c0e281cd0156 0x834038809b0d2e 0x9c27186db15a6 0xc45388073003e))))))) (q (q (q (q (q (q (w 0x1cc09e801e801f 0x3c4ce8ad3001e 0x7c0188a7103f2 0x9c271870915a6) (w 0xa60fc8aca801f 0xb2018c41509f1 0xb6154826d0492 0x52033c849112d)) (q (w 0x192038c27704e2 0x29c04480bb041a 0x19656981cb003e 0x10f418d806f013d) (w 0x28c3e284190202 0x19c04487030176 0xa1427c811507fa 0x8d451b823b104a))) (q (q (w 0x1c434b80d100ca 0x138c36d86571392 0x291c007801f004e 0x3e56981cb039a) (w 0x71400f80d10039 0x19600782cd03de 0x1c1c3b385c10c29 0x17e4381807903d2)) (q (w 0x1944e4815f02c6 0xb340f781c5003e 0x138c34b800f059e 0x3444e44065804e) (w 0x17e409180e70f5a 0x71400f81bd0406 0x1a5c00782cd03de 0x9c27180650e1a)))) (q (q (q (w 0x1c0c26e89c880df 0xe140b2815f07fa 0x1c240378015040e 0x138c34b80650e1a) (w 0xb340e5801f004e 0x291c569800f059e 0x39c0658842802b 0x2fc38181650bf2)) (q (w 0xb3416781ef002a 0x138c0e281cb001e 0x3e569801f004e 0x110c23a86530e11) (w 0x3c01384e30ab6 0xc8c038401595a6 0x1960ae8419059e 0x54037c7830b95))) (q (q (w 0x2b4c00782ad022a 0xb3a00ac01f00f2 0x540ae806504da 0x7c0f7808d0e06) (w 0x291c00789030552 0x9c27185f915a6 0x2b4c007802c802b 0xe3c4018066805b)) (q (w 0x344420891907fa 0x272434b83c91212 0x5940af89a50e06 0xb3416780150bea) (w 0xab44818115005a 0x291c569800f0552 0xf22007c02709c6 0x8411240158042))))) (q (q (q (q (w 0xb606885508043 0x3e408481610941 0x82401689c9021e 0x138c52384f90e12) (w 0x3c538801f004e 0x1c0c50b877680cb 0xec441f81610f5a 0xb44e4810f0212)) (q (w 0x1a5c00f87090412 0x3c538802709c6 0x2ad40de81bb00ca 0x840f182170166) (w 0x9c2718697041a 0x86569800f002a 0x7bc00f821515a5 0x19610a801e805b))) (q (q (w 0x72c42680210059 0x56569800f002a 0xcc2be8053064d 0x86012834d06a6) (w 0x794221805702ed 0x960e5847f0646 0x254425d847d012d 0x941b9402d850e)) (q (w 0x1c2401d89c9005a 0x29c400f8193002a 0x138c36d8697001e 0x565698a47004e) (w 0x64c04489bd1129 0x1bcc50b8245092a 0x272400a828f0f5a 0x29c438481f90076)))) (q (q (q (w 0x1a5c00f8193001e 0x90a00ac02709c6 0x53a012c0d104ba 0x125422885b30a56) (w 0xeb2016c193048a 0x32c50b803b87ae 0x944e48089005a 0x3c538801508ae)) (q (w 0x138c34b801f0326 0xec4e44015804e 0x1a5c0658a1701a2 0x7a012c02709c6) (w 0x155c3f1802d92f2 0x5601280150077 0x7c0c9803b0485 0x1a5c0078a7104be))) (q (q (w 0x1c22012c02709c6 0xcc4534403b88b2 0xb7428783c1077a 0x1c240fc85eb1076) (w 0x1b6438288650e06 0x64c12f80cb0cb2 0x285c06889c90076 0x7c00a870d004a)) (q (w 0x138c34b800f14e2 0x2da00ac45f004e 0xb242af87f30042 0xbdc32c86d903f2) (w 0x9c2718709002a 0x8600f800f14e2 0x1c0c012c0690bf1 0x161c05b835706b6)))))) (q (q (q (q (q (w 0x1b6c52380890092 0xbdc32c86d90e0a 0x7c38481f9002a 0x29c4010825d1392) (w 0x9c2718697001e 0xbf404481a8802b 0x1c0c37987070e12 0x138c1d883e307ae)) (q (w 0x122a010c01f004e 0xd5c024803b8b96 0x1c2402bc1f90112 0x196436c87050e06) (w 0x29c400f802709c6 0x8426c8457001e 0x92033c0150502 0x7e402485cb125e))) (q (q (w 0x196436c87050db6 0x7c26c84570112 0x54140802100ce 0x9c271800f14e2) (w 0x9c2718709148e 0x1e402482bc8043 0x1a438385f908b2 0x196436c87050db6)) (q (w 0x7e452380210e1a 0x29c401384e30e12 0x15a012c01f001e 0x94381870708b2) (w 0x1c3432c86d90e0a 0x9c27187090042 0x8600f800f14e2 0x69c0e88231109d)))) (q (q (q (w 0x35440887b1101a 0x5fc098812a804b 0x7441188047055a 0x203401281c5034e) (w 0xa6406a88110f62 0x66c0458250804b 0x11c02d899e808f 0x32c14c8a470cb6)) (q (w 0x224014821b004a 0x7c0078a7103f2 0x2b4c52287050cb2 0x9c27180211392) (w 0x1c0794047802a 0x32c06986f3008e 0x224014821b004a 0x138c32c8705148a))) (q (q (w 0x27245698015004e 0x3c53881f90042 0x9c2718709003e 0x187200ac21d001f) (w 0x8638886f50746 0x2902012c73d072d 0x9e46885e302b6 0x1c4a023c4151249)) (q (w 0x7340ca405781fa 0x25e43fd834c80b7 0x296449b871280cf 0x1ce13d8a7a80e3) (w 0x22e0d8808712c9 0x3da046c35b0695 0x246480821304e2 0x5e40be82e11131))))) (q (q (q (q (w 0x26e46481e3012f 0x27e00481e30291 0x28e14b84711355 0xa2055c1890791) (w 0x5412640b38112 0x2fe0cd827f0177 0x127a04dc3b30135 0x240db40cd8962)) (q (w 0x34e1778302819f 0xa72079c2bf11b9 0xbc408c40f985e2 0x16e1c0805a81fb) (w 0xdc2080c4c300bd 0xbcc07e410584ea 0xa24141800a81fb 0x44e22c85008213))) (q (q (w 0x53a08bc3b51279 0x57421c40c7818e 0x46e464800e8233 0x22a08ec4eb1529) (w 0x22e0c3801904f6 0x62039c0730031 0x4141cd4123831e 0x6413d847b0116)) (q (w 0x16c0bb408b8246 0x23240f084fb0886 0x6c40488ab500e6 0x9ec091808b0176) (w 0xa9a00ccae70032 0x34434b405b802a 0x178415640738c36 0x24605f89b88117)))) (q (q (q (w 0x1c4c38b8751105d 0x1b3412f872e820b 0x1dbc36641238d3e 0x1b1c36586d10c26) (w 0x4de19d84fa8263 0x5ac0c988471041 0x4fe015800e827b 0x126c27c414189f6)) (q (w 0xb440dc808e82a7 0x202a0b4c7c7059e 0x3ea0bbc34b0b5a 0x12c402288f10f8a) (w 0x8d42bf40fb801e 0xe820bfc0cd0f5e 0xbf406b844f0ffe 0x2b5c21f802b138e))) (q (q (w 0x9d414385cf15b2 0x5fc1b7812d08ae 0x22240a3800f08fe 0xf643fc853302ff) (w 0x12c4022813308fe 0x22e407d82ef001e 0xa3c0a34133801e 0x1fe20c0c3e514c6)) (q (w 0x12c402289c502fe 0x3c45c813308fe 0x1e0444a801e82ff 0x35c17e839f0b1a) (w 0x15b421f89b515b2 0x5fc1d883d3138e 0x11fc096818115ae 0x11445c8133138a))))))))) (q (q (q (q (q (q (q (q (w 0x3ec178800f0962 0xd5c35b40d7952a 0x35c50e8a9481f7 0x87c2c640d7801e) (w 0x5b606b816c8267 0x10b421883550575 0x6064d3814882ff 0x9e5138365004d)) (q (w 0xd8a0c3c219001d 0x178c4b9885701fa 0x7ec04487bc81fb 0x65645c800e831f) (w 0x17720ccc3630bcd 0x2540468457007a 0x205c28a87bb1416 0x21f201ec1ff06b6))) (q (q (w 0x12c4444408d937e 0x6761dd8b0c812b 0x21ba0d0c48d001d 0x2540a341a38032) (w 0x7e42444147801e 0x6a60048946834f 0xaac1568219014d 0xde41e583aa8357)) (q (w 0x6be45e8698835b 0xd6403d82c10a4d 0x21c4a941b180ea 0x12c404c88d9011e) (w 0x7dc03c8048810f 0x6ce03c85fe811f 0x1be4394875f0e21 0x283405e8882836f)))) (q (q (q (w 0x1c205ec21d1132 0x3ca0dcc34f11c6 0x140438b40f387ea 0x3f20dfc6990c3a) (w 0xed41cf40fd82b6 0xcc43c341c985fa 0x78e140824e83ab 0xc040118001064d)) (q (w 0x153402785310af2 0x10241de840d0666 0x205c3db8431085e 0x157c2b285670fe6) (w 0x58c137400186ae 0x3ac07486508047 0x11f4428404f8032 0x3a427d885081d3))) (q (q (w 0xae015861710ae 0xac30b876b14bd 0x662015c3c7079a 0xd1406580b50516) (w 0x184c31086170756 0x4fc50e82d3086e 0x116430f40e98056 0xd8c2f381ff0a1e)) (q (w 0x185c16980e906f2 0x188421b834f0c26 0xac09f8a1d0c4a 0x232423684fa81d3) (w 0x3c09f8ad701d2 0x1ec04140e990a2 0x187c306819308b2 0x188407480190c1e))))) (q (q (q (q (w 0x1f1442840838c4a 0x185c0b282b30872 0x179a015c0e90056 0xf72015c02b0106) (w 0x6427d8a1d070a 0xae01580e9027e 0x20e03d807700e9 0x2b5c015c02b10a1)) (q (w 0x79e2e7800e8333 0x1062e085970081 0x2aa0a9c03502a5 0x2072055c0190396) (w 0x643d481dd0962 0xb44021886e83d3 0x10e0c48019059e 0x13ec50e85d31039))) (q (q (w 0x2ba0f5c1850032 0x5940f581350ab6 0x7a415682a90086 0xc5c05840af8156) (w 0x3c401187c51156 0x240c09587d70026 0x6ac3e380a70832 0x2ac0c4801902c6)) (q (w 0x1a8a011c0af008e 0x129c0d78117117a 0xff415484f7041a 0x95414681e1022a) (w 0xb440d587c7014e 0x2ac0c4801b059e 0x532023c0190046 0x29e45e852b111a)))) (q (q (q (w 0x6bc1da84cb0bb6 0x2bc1068a7e815f 0x11c0af80230036 0x24aa057c01904aa) (w 0x45c34c85fb00f2 0x77c10684fb07fa 0x2bc08a82ad0556 0x57c00f80230036)) (q (w 0x2be00c8255008e 0x6bc24e80a70b41 0xff410682ad022a 0x129c27c80990f52) (w 0x8c055801b015e 0x954023815f0032 0x14344ec89de814f 0x37403c814f0a4a))) (q (q (w 0xa3405386a30c06 0x6400f801b04aa 0x2062053c04702be 0x784057c4f70ab6) (w 0x29c3d982cd03ba 0x11e055804702aa 0x1264210833508e5 0x7ac27b8135096e)) (q (w 0x8c166820103c2 0x7a415482ad0086 0xa52011c0ab008e 0x8c0c281891546) (w 0x8e00c80ab008e 0x22e42e7846f010d 0x63a021c00f0046 0x17ec389871100e2)))))) (q (q (q (q (q (w 0x63c38940478d32 0x19fc38886990bf6 0x640f9408780e2 0x354411889a814f) (w 0x43408985fc8157 0x6cc03c85e70c06 0x64c131861e8163 0x2c440880ab13b2)) (q (w 0x143412a89de8157 0xe7429282cd0326 0x2c4055814f03de 0x20cc24340ab8032) (w 0x149c3ae8817098e 0x53c22c81fb0a4a 0x1a8c2f7869f0d3a 0x274c055895b111a))) (q (q (w 0x64021801b003e 0x7142868ab08163 0x64c0a78a4d0a4a 0x28dc23682fe81e3) (w 0x2c40b282cf10de 0x3a058c0430032 0x26611d82350132 0x27b401089db0655)) (q (w 0x19442083fd0112 0xb340f789d3003e 0x10c4af80190132 0x11640df40218162) (w 0x1c5c49187110e26 0x954044889a80cb 0x2660558203059a 0x83404c87770d3d)))) (q (q (q (w 0x8c0108a8912be 0x7c4e980b100ca 0x8600c801b0086 0x4543ea877714c1) (w 0x257c4e980210556 0x10c058801f00ca 0x22b2010c0190036 0x12dc17a831f0762)) (q (w 0xdac0448087093e 0x7c234847d00e2 0x40c05781150036 0x54c10381bb037a) (w 0x2af400c83c90552 0xb3c0b1815f059a 0x10e01080230cae 0x53429387bb016d))) (q (q (w 0x10c17b808900e2 0x57c08a8163003e 0x8c0108657059e 0x10c0e281968087) (w 0x195c16681ef003e 0x10e08a80210046 0x10c00980170255 0x10e01080230206)) (q (w 0x1060ec87670081 0x1042f780dd0039 0xab40e2801f0032 0x1a7c0d98a54803b) (w 0x71400f8019003a 0x374073401d855a 0x6400e86990bf6 0xab40e281ef003e))))) (q (q (q (q (w 0xb3c0b1815f0086 0x8c0108657059a 0xaa00ec0190036 0x662010c9d301a2) (w 0x1294007402381a2 0x1061b7843f0057 0x2732021c7af001d 0x6a400740238046)) (q (w 0x266259800e810f 0x150a055c13d05b9 0x2be0b8817302de 0x3a058c52b0bc9) (w 0x12c400740b78f2e 0x40e25b800e81cf 0x3a086c37b001d 0x88400741138936))) (q (q (w 0x4d644c800e822f 0x3a0a9c875001d 0x1e6c007416591ee 0x616260800e82e7) (w 0x3a0c7c9a7001d 0x278400741978b7a 0x6ae50e800e8353 0x3a0d7c533001d)) (q (w 0x3e400741498292 0x2d605a800e81f3 0x3a0d9c3b3001d 0x13b400741bb9546) (w 0x336066800e837b 0x3a022c045001d 0x220c00741bf941e 0x28e051800e83b3)))) (q (q (q (w 0x3a04bc097001d 0x27c007409b8136 0x77625c800e813f 0x3a04ac095001d) (w 0x6b400741818302 0x2f605e800e835b 0x10e2007c4b5001d 0x1f340a841df827e)) (q (w 0x7a60b1802283c3 0xca20f5c15b140d 0xc4c1f582e709f2 0x3f40ad8027072a) (w 0x211a0f5c69303d6 0x10ec34b81f38832 0x1a7a0f5c15b03d6 0x1a8c34782d30bd6))) (q (q (w 0x29a0fbc6710d3a 0xec40f581f702ba 0x1d243f98082814f 0x13ec23e88aa8107) (w 0x10640ae811910de 0x211c09b81a48233 0x1a4c34b84391156 0x10e209bc69703e6)) (q (w 0x4dc34b80a703e6 0x1eec256869c834b 0x274c03a807b0a4e 0x7cc21c83cf0036) (w 0x7ac2f7869f034a 0x157a03dc1370d2e 0x88c05481378106 0x55c27c80e7014e))))))) (q (q (q (q (q (q (w 0x1ec0ae868f03fe 0x17bc34f835b111a 0x4dc11140a983d6 0x1a3c0ff8157014e) (w 0x1a7c1ad807b02ba 0x272053c1eb0bde 0x157c2e082c910be 0x7fc05383cf0106)) (q (w 0xd6c03d815d0d1e 0x20e0f585ef0d3e 0x27634b80a9108d 0x234421984350079) (w 0x274c03a809d0a4e 0x1a3c34f888d0106 0x17bc03d815d02ae 0x71a01ec69303d6))) (q (q (w 0xbc4474407583a6 0x1ee05c85df06fa 0x62413a89a90175 0xb6c16a88308107) (w 0x16c42c2834c813b 0xb5c16a86e1013a 0x139c354409d8cee 0x2a609f81aa814f)) (q (w 0x934065818d13d9 0x19dc0fc8015049e 0x27434880190d7e 0x6a400840b98dca) (w 0x1a4405c827504fe 0x32c0334011813a 0xb5433b801104a6 0x274348801505ae)))) (q (q (q (w 0x1a44075809a8023 0x4cc16c4067813a 0x1bb416d82d50dc2 0x1b9406580670daa) (w 0x259c36e40678022 0x16141d8873f068e 0x171422c85b10efa 0xb5c16a813f0dc2)) (q (w 0x63400886ed05b6 0x19c127825502a6 0x1b9404e8691002a 0x2f4238811a8023) (w 0x29c04e86910022 0x20c04840118db2 0x2461b188e280cf 0x2f204ec0bf0015))) (q (q (w 0x66c05140a788e2 0x5405380eb04a6 0x72c04b8067031e 0x9cc4dc40678032) (w 0x72c0c78067119a 0x49c08d8067812e 0x26a40bc40a38252 0xbd2053c1cd0396)) (q (w 0x2e623e846f02ca 0x5e2033c0cf00cd 0x27a406983ab021a 0x293205ec2ef0eca) (w 0x188406881c50112 0xcac34f86e7017a 0x73403381cd003e 0x24c405c814080cf))))) (q (q (q (q (w 0xee2033c6e700ce 0x2e6008840107fe 0xe9a041c0830139 0xd7a04ec0c50366) (w 0x21a40cd80670352 0xe9c04e801502a6 0x2f603382a8813b 0x13e406581131219)) (q (w 0x224156811503c2 0x274195820d0d3e 0x4fc0338931003e 0x8e431040bf817a) (w 0x7c095832b02aa 0x31634f82ad02d2 0x2242ab87e30115 0x83404e801f0716))) (q (q (w 0x1b340d5872f017a 0x2740d5872f018a 0x45c0c3813f1262 0x19c05e80bf000e) (w 0x1c4c02b8ade80cf 0x224403386b680af 0x2641b1836880cf 0x280c21e88771362)) (q (w 0x22e0b183e3051a 0x10b4175822f0171 0xc243ae85970996 0x22fc45e85250e92) (w 0x48c06e88eb1186 0x276397869f0e3a 0x142205cc0110a0d 0x442b740bd8022)))) (q (q (q (w 0x3160088a2c817f 0x153a002c0110009 0x4402440cf8022 0x2b600880ac8093) (w 0x4e2075c0110275 0x440bf41178022 0x23e008808e824f 0x77a000c0110001)) (q (w 0xedc586401187a2 0x5405987308253 0x7c35e80190da6 0x63c04d824e8257) (w 0xa640954133802a 0x1c0406e81b08257 0x4dc09586a4826f 0x4ac54a4137952a))) (q (q (w 0x9143a984c68257 0x1fb415f80cb0762 0x19444fd85b28273 0x4fc3da801d08a6) (w 0x11b42ca84fb08b2 0x334377801f0326 0x1924106818b0de2 0xb840be80970056)) (q (w 0x25e06f855d02f2 0x37e17e83b71009 0x46204bc017012d 0x5ec0c2413b83ba) (w 0x222c17a414182fa 0x38404341538fda 0x3860c18140810f 0x2254122820d0081)))))) (q (q (q (q (q (w 0x5bc0f640418326 0x1f6c2f2414182e2 0x110405e85a882ab 0xd44205842e817b) (w 0x2b6056812682af 0x49e0ab82650a16 0x159c00087b70ebd 0x1124460400186ae)) (q (w 0x3fc330415d888e 0x4dc30240ff82de 0x122c0ed81d4826f 0x99c13582c306da) (w 0x3ac00f416588b2 0xfcc07a864b0d66 0x23c2e541698d5e 0x192c359801f1416))) (q (q (w 0x116435580fd0be2 0x161a047c12d02da 0x7c0fc89dd022e 0x23c4e3864b0d66) (w 0xfe407a81690d62 0x23e096808d0d5e 0x1c2407ac10b003d 0x1272047c08f09ce)) (q (w 0x59416340fd8b2e 0x1b43a485cb0abe 0x2240fc814d0092 0x192c35986b7003e) (w 0x12604786b50d76 0x1c4430f80690bf9 0x12407a83a6811f 0x53a024ca9b023a)))) (q (q (q (w 0x1fcc2d0852b00ee 0xbec05f40778b2e 0xc9c3dd857b0696 0x2fe0a780c70a4e) (w 0xeb41d4810d01d9 0x3d604c87e081db 0x7840a8829f0a39 0x2f2086c0890217)) (q (w 0x1d3c0f640bd82ea 0xe9c0b6882108b2 0x36c0a280bd025a 0x155405e896081b7) (w 0x13422c8245010a 0x4b41d3816d1042 0x47c15082a301b6 0x13627384e50242))) (q (q (w 0x2240bb859f1159 0x2a640b6882109c2 0x3744e3812d074e 0x7c02684e70196) (w 0x83c05e40db8032 0x914228808500fe 0x5b441084590216 0x1434429812d074e)) (q (w 0x13406d814b0a4a 0x139c272801f0032 0x432026c01915b2 0x2f62738ad91042) (w 0x914121822b019d 0x12e0258193010a 0x23bc45683f90d5d 0x5dc17b83ad0762))))) (q (q (q (q (w 0x3744e380fb0112 0x35c35d86b10196 0x1a3400f81930d6e 0x21602686b50032) (w 0x15640a5804b029d 0xfc405f40cf8a56 0x31c1c1832f00a6 0x2244ed8777149a)) (q (w 0x1ac4359808501f6 0x1a3400f81930d6e 0x13602686b50032 0x8c0f48011138d) (w 0x64346804d01ba 0x18440348a948047 0x64c4f682391236 0x35c35d8023003e))) (q (q (w 0x6435586b50d1a 0x7a40084023809a 0x6456c8a1700e6 0x23405e4053809a) (w 0x4fc0ee801f0232 0x14c06b804d0032 0x21627386db152a 0x2f600c84190275)) (q (w 0xeec54b806915ad 0x2f404687d51052 0x1b6c04289c705fa 0x4b41d38a9502da) (w 0x8c06b84e700a6 0x7ec48b4023809a 0x18ec2f4863900fa 0x340098096809b)))) (q (q (q (w 0x8e011804880a7 0x51a024c1bd0ac5 0x9a007c1bb001e 0x14c239402782b6) (w 0x6aa029c2e305be 0x4fc048407d9282 0x35c011408581f2 0x2360ab80ac8047)) (q (w 0x8a048c1370e55 0x61c01140978532 0x2fe0e58022815b 0x8a06bc1cd0045) (w 0xaa401140b7816e 0x3e6156802281b7 0x71a07dc2af0045 0x54011410b812e))) (q (q (w 0x43632b8022802b 0x8a08cc1350045 0x240c011411d8702 0x4860b98022823f) (w 0x8a08dc11b0045 0x65c01140bb8176 0x4d60d48022825b 0x8a002c0970009)) (q (w 0x109c01141378292 0x16e02d80228277 0x8a0a2ca650045 0x26c011414783b2) (w 0x52604b85048137 0x8a014c0290045 0x27c01140b38166 0x5460c08022813f)))))))) (q (q (q (q (q (q (w 0x8a00ec01d0045 0x63c01140218042 0x3c6078802282af 0x8a03ac09700e9) (w 0x20c011415b833e 0x28e05180228107 0x8a053c0a70045 0x25c02540238266)) (q (w 0x25e04b80ce8097 0x282048c0910e31 0xeec40240a186c6 0x4ce0e08466819f) (w 0x55204cc09910c1 0x7e41cb416984be 0x23c03a838682db 0x1c6c05c80010a7e))) (q (q (w 0x3640288005102e 0x1b42b281930322 0x97c3c682dd101a 0x7e40b3817109d6) (w 0x1041d04001803e 0x1060af815a800b 0x1460b880ff0c9d 0x3ea03ac53f0215)) (q (w 0xadc162408f88de 0x2340f881f5024e 0x3fe2af85970173 0x49e4bc87d30391) (w 0x17e00c805f0d8d 0x9e453e83b71145 0xe64363893f0c26 0x59e17e800482b7)))) (q (q (q (w 0x79c05b808f09ed 0x35c07c408f81ce 0x954568408f811e 0x157c2cb80570f1a) (w 0x45409d814b0e92 0x79c00f80e7011e 0x2a44e9801b02b6 0x1a64094860e80af)) (q (w 0x954044889b00ba 0x274c00f80e715a2 0x2a4021820d0036 0x2a402b800900fa) (w 0x20c07781368013 0x15e09a809f0152 0x4b4237803501f5 0x6ac14884f7015a))) (q (q (w 0x79c07381af012a 0x2602b8008806b 0xd4004803107b1 0x2607380570152) (w 0x1d7440b88b30209 0x7e43c685630aca 0x13ec25384750262 0x19c169801f09f2)) (q (w 0x55201ac009027e 0x41c044869f0656 0x257c169813100ca 0x2400f80350036) (w 0x1a3c03086ca806b 0x10dc3d080ec80af 0xec425480a480bb 0x158c3ae855f0e92))))) (q (q (q (q (w 0x69a030c01f0f1a 0x18421b834f108a 0x4fc3c68565102e 0xb4c01a80e900ae) (w 0xd6033801f0012 0x5a202bc0570c25 0x224397869f0656 0x274c16980570072)) (q (w 0x2400f80350036 0x4c412a8156806b 0x45402d405f80be 0x224019806d038a) (w 0x8a019c01f03f2 0x1c92019c03304aa 0x1c4c31086fb01be 0x17c01980670112))) (q (q (w 0x20f4264405f803e 0x53408a814680c3 0x15402c80a080cb 0x6d402783fb00b6) (w 0x54407b818d014e 0x1d7403082550176 0x1b2c22c80650a4a 0x27c00f86d10112)) (q (w 0x4fc0338015016a 0x13e01a800900be 0x15600f808900c9 0xd40338033009d) (w 0x22406786c2809f 0x166309893f0da2 0x188437d819d0e49 0x5404480290e5e)))) (q (q (q (w 0x13c02c8029803e 0x2600f8009006a 0x2402b80890155 0x27b201ac067003e) (w 0x211a027c01f027a 0x13c428807304ba 0x249c033801f03f2 0x23201ac009006a)) (q (w 0x29342cb81cf0a16 0x3440c98749089a 0x15c3d2826104b2 0x184c36980890d96) (w 0x193c36486c70d1e 0x1c6c05c872a809f 0x9a449181930c3e 0x165c2af8089101a))) (q (q (w 0x1a9202cc9790e92 0x1a6c34c860f0172 0x157c2cb814100b2 0x25e429387490a8a) (w 0x16600f8089101a 0x7c12e81670c3d 0x16e42987d10a1a 0x1a6430781290d39)) (q (w 0x7c4bc852500b6 0xd400d89d300b2 0xd6004801f009e 0x14f40a480030215) (w 0x73c286852d048a 0x64c2268525149a 0x98401082590952 0x184c04486cb00ae)))))) (w 0x68432786c90d1e 0x3803e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5131929987033290757668210611675150),(1,1013415481489686592),(2,7261949482789720653145746348302358),(4,139101241606296),(5,98967590600839),(7,139104932790425),(8,123709487841433),(10,1499315),(12,1581239),(13,14362787926),(14,16980295873),(15,46),(16,1013409981917487127),(17,1507511),(18,1360192650246217770),(19,1121520015293784209),(20,1117010367614222401),(21,15168323762),(22,2342934),(24,139104597319885),(25,12281847873),(26,1008912982045278360),(27,12215181455),(28,508942495779250198),(29,1945617168411000880),(30,123707273224246),(32,12953264273),(33,139104932741298),(34,1999043),(35,8264961079325340917807),(36,97020761604570819439550502),(37,767557282543071790372944527375),(38,11142536061230967545884),(40,166039141081123),(41,1933507),(42,2343095),(45,127245050716487033876307990),(46,68010194893611052507005062),(49,1117015867252408409),(51,1761392),(52,1139534413803233425),(54,292764765326098446),(55,24763383822),(56,15033565265),(58,222104301953034),(59,1589889430146646030),(61,136903560683671),(64,1585335794821365789),(66,1121520016703373457),(67,14429659283),(69,1121520015294079129),(72,1135030265762152572),(73,297137347494716231541116469282),(75,15975393834818532139030),(76,136903694917832),(77,12282159238),(78,41209962542620925998984425444177797146),(81,12282208411),(84,16980582615),(87,247723820377620494),(88,238050106335246),(89,97864118706223),(94,9335169517712699826333),(95,1417387),(96,833266547921461360),(98,1823983689890152463),(99,508960089173049358),(102,139104932872402),(105,118210990121095),(106,216198623455789070),(109,1458346),(112,9298276012519628816518),(117,34155844189827761848049698),(120,463901001343221774),(121,118761685926097),(122,136903493353625),(124,1392794),(126,1855549573440438359),(127,8356662271941034011211938299920409),(128,100614307520609),(129,16980549845),(132,869296444452053127),(134,106115288629401),(137,16443400371),(139,15975330763532558262306),(140,15168323767),(141,1499306),(142,1286283),(143,1392787),(144,1135043460707328183),(145,1116998272918880313),(146,292764765326270486),(147,4464575989931483455510),(149,16912932988),(151,3383607),(153,15638003849),(154,1499309),(156,532373156491054271951672852518),(158,138550679298087),(159,1810647),(160,166029410197518),(162,98967590600860),(163,1499290),(169,968390482211733654),(170,391843957598109710),(171,12349530247),(174,202317723639905),(178,61147003124512628422653508916955521058),(180,4464503914743111925774),(181,2064486),(182,1360149214235320362),(187,36574175471417937675730958),(202,16980582636),(204,123709487775768),(208,115),(209,1116998822540869784),(214,118211795427478),(219,12987624843758776664144),(220,1121517267923894353),(222,127243907094936548807204902),(223,136903694753973),(235,1121515617918664857),(238,16980345013),(241,1121496924475826326),(261,299615645646426766220475121711),(308,252231818856939542),(366,4169256925423617753102),(380,53332153016342),(401,16980345005),(404,16912924726),(405,100063074705447),(414,435806883542358030672054009992),(458,1013416579323601041),(509,7084198299829709168678),(515,138553498763357),(533,1121502421430042769),(544,23757471843),(590,1585333595798208599),(618,1121514516997619865),(646,3449143),(663,107295856132375647535620130),(674,3481903),(676,34155991687194967395319822),(703,124806650757288),(714,80273610948720),(754,157236001693710),(802,1945606172422307854),(924,1008885488952279089),(932,3383583),(936,1117015860474355808),(940,2941215),(944,12988012083499487592462),(947,3383599),(966,1441214007528063023),(974,118211527385238),(982,1121523864993988761),(984,292766964349321230),(989,3481935),(990,31133049948863736691679246),(1003,10470252679),(1011,1540279456911474743),(1016,2398346971951317434382),(1032,216198623187353614),(1035,3481969),(1039,1441187618644942865),(1048,13208332681418425950255),(1064,16912678936),(1067,1013429227600052418),(1102,1441220604597829661),(1110,436897547735482382),(1113,1657386792527863856),(1114,193521630584924),(1135,7969961829223346929810),(1141,157236001693722),(1143,508960090112999471),(1146,106114214731921),(1149,106115020095641),(1151,106114483224721),(1154,157236269916174),(1169,1008906378531954727),(1171,16913006656),(1172,16913268832),(1176,2064496),(1178,12885925952),(1183,117660629655616),(1207,136902150955161),(1208,100062068351030),(1212,19193520150),(1224,819740354534367366),(1260,1116992771199459367),(1261,508960090381213718),(1270,26391433494550),(1288,8302007727250063229073),(1298,136902151151776),(1313,16913465464),(1320,216198623187353617),(1328,7516905543),(1338,96723215973965195295293487),(1342,105559626489920),(1345,11807051200046479900719),(1350,16912613392),(1351,15939572200086308519950),(1379,1292595222442278960),(1405,869295894964707473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1a9401e889d0c55 0x13c1958268809f 0x25e401c87490abe 0x8601083288073) (w 0xc004801f0072 0x66430c4039806a 0x1494194825d00b6 0x24010801f12f2)) (q (w 0xe01a80030072 0x2400189350255 0x181c31b80fe8043 0xb240a380a30c6a) (w 0x5043a4855f113a 0x22402a85270a8a 0x4ac0118255003e 0xd600480030042))) (q (q (w 0x19c2ff80270051 0x9543c6881f1506 0x1543a4855f0046 0xd40048021003e) (w 0x1d440de40038006 0x1a6449187110e2e 0x3c43884009803e 0x5640448071115a)) (q (w 0xec406589910fae 0x45408988df02a6 0x68c07c80db023e 0x77423e846d0206) (w 0x7c09f84fb09f2 0xc00c801d0152 0x23bc1fc88ac8043 0x1a5c4b883c5004f)))) (q (q (q (w 0x22430786a30d32 0x19c00c801f0042 0x86001801d0152 0x215c07c87d700b9) (w 0x4fc27d847d08da 0x740548019017a 0x3c2010c0210006 0x7c010816b0112)) (q (w 0xca4010885101a2 0xe00180210032 0xbc404c400f801e 0x1c4c0fc88108043) (w 0xa636389230112 0x1c942f287591061 0x4ca01ac08914c2 0x95c2974039863a))) (q (q (w 0x13e0aa88110882 0xb60168357158d 0x1c7401a80dd009d 0x1b3404486610656) (w 0x1201ac01f0342 0x14942c785b30a1a 0x1b2c49f85e5012e 0x3740d0801f0112)) (q (w 0x97c4ec89ec800b 0x24a027c1f9024a 0x1ec406a87bd03a2 0xd5c17c802d015e) (w 0x95c0fc80dd0112 0x4bc02588ea805b 0x3740d0801f0e92 0x7e401681248097))))) (q (q (q (q (w 0x37401a80050052 0x1600d84c3003e 0x3c0eb847d0329 0x1dc54740298006) (w 0x1c3c0448357022e 0xb60fc87230cda 0x4f445a84f30fe1 0x7e4044835700ee)) (q (w 0xc1eb801f005a 0xb64948067124e 0xa401680050651 0x276c1f880c6800b) (w 0xeb41d880268053 0x5dc17b80290196 0x1b2c0c9808914fa 0xfbc24e4027803e))) (q (q (w 0x25c2c785a10fce 0x9c00d80dd076a 0x1b1c36886cb0d8a 0x1400f81a10d1e) (w 0xa6027801e804f 0xd5c08b864501d5 0x19a438b870d0112 0x2016c1f90e42)) (q (w 0x3aa000c01f0112 0x5740fc806d07e6 0x15e3c68565102e 0x15c03f80c500e9) (w 0x5b445981d30002 0x1d9c004881700a2 0x1e342af85630aca 0x7c0fc802d04be)))) (q (q (q (w 0x9c002802901b2 0x25c408b803a8003 0x116434d864703f2 0x434c869d0d46) (w 0x6002801f004e 0x3f2004c4590091 0x2740aa83f30096 0x48c392832b0036)) (q (w 0x1cbc03187090e26 0x7c0d080670d3e 0x4f4004816a804f 0x26521825f0f1a) (w 0x41948927003e 0x10a000c005004e 0xc0f184d500f6 0x29f43b04005802a))) (q (q (w 0x22401986c70d8a 0x165c29387bb003e 0x402013c0550e92 0x1cbc38980c102ae) (w 0x4d400280270006 0x38c04d40058002 0x5600a800303c6 0x9cc09081350afd)) (q (w 0x54001802304fa 0x60008005002b 0x24a4521812702d5 0x1eb2002c01b01ba) (w 0xb742a4825508ae 0x21409f80890372 0x7c49881f90006 0x2a340b08a108047)))))) (q (q (q (q (q (w 0x8c00d80dd14a2 0x4f4010893103f2 0x7c00183e3001e 0xf8c00789270652) (w 0xd2007c0010006 0x8606e801f009e 0x1a4366845907f5 0x3c3688003124e)) (q (w 0x1a3c00086cb0326 0x44c0594023803e 0x32c3ce83690062 0x10dc03380f3009e) (w 0x1a400f83d1027e 0x8400d40278006 0x8c0078001004e 0x7c00480668043))) (q (q (w 0x290c04481688013 0x84004801b027a 0x26011800f003e 0x17bc40f81650d3d) (w 0x205c2af806914ea 0x137c29387490d4a 0x1a74044862b120a 0x1a6c34b86a3007a)) (q (w 0xc00f80090c8e 0x26011800f0002 0x151401281c50235 0x1a400f80550a4e) (w 0x5400480010006 0x1bc24440018012 0x3e4166811503de 0xc8c23a846d021a)))) (q (q (q (w 0x1c4033813f09f6 0x10400f8089003a 0x118a004c0030002 0xbc0e181110632) (w 0x400c8003006e 0x3c57d833c801f 0xfc084800b0406 0xc000815f000e)) (q (w 0x165c040804c800f 0x179429387490a8a 0x2c42d0400b8112 0x289447f8144801f) (w 0x40af896f0856 0x23ec0a240158006 0x40af88f511fe 0x12040f240218006))) (q (q (w 0x30c0038201017e 0x6b417a806b0286 0x47407080e501a6 0x57c043813f0042) (w 0x400480150006 0x7c0048329000a 0x160008019002a 0x165c245842f0e71)) (q (w 0x53c2938749102e 0x115c01c810f0196 0x19c3d681bf0192 0x25bc03883d7010e) (w 0x4001828d01ea 0x11c0058328800f 0x101c003801b0122 0x400c800312de))))) (q (q (q (w 0x1c400f80890012 0x7ec22c8548800f 0x7c546816b027a 0x290c005c0010032) (w 0x1c038808900ce 0x56004801f000a 0x37400780f1036d 0x2419480150036)) (q (w 0x1c038801f0112 0x160008019000a 0x1400183950041 0x290c1ad800a800f) (w 0x2a3403c808b1262 0x58c0038011003a 0x7c0008003000a 0x2001c2e30003))) (q (q (w 0xb840004005801a 0x260098000800f 0x1b02005c0170001 0x11641058139003a) (w 0x64c253820d0dde 0x11d4022802b019a 0x46402986f10d26 0x1b6c371859509be)) (q (w 0x2400380030002 0xf80050016 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h55 h59 h61 h79 h94 h95 h109 h114 h117 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576098 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1222,Z2331,Z3915⟩,⟨(R u39 (R u15 Z315 15) 39),Z1430,(R u117 Z2789 117),(R Z4026 u87 87)⟩,⟨Z595,Z1770,Z3318,Z4123⟩,⟨(R u82 Z901 82),Z2117,Z3683,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z100 1),Z1280,(R Z2377 u109 109),(R Z3936 u120 120)⟩,⟨Z402,(R u61 Z1466 61),(R (R Z2960 u123 123) u125 125),Z4047⟩,⟨(R u15 Z632 15),Z1852,Z3460,Z4149⟩,⟨(R (R Z969 u87 87) u115 115),(R (R Z2196 u47 47) u59 59),Z3764,(R (R Z969 u87 87) u115 115)⟩⟩,⟨⟨Z175,(R (R Z1364 u31 31) u59 59),(R Z2513 u53 53),Z3960⟩,⟨Z486,Z1606,(R Z3017 u114 114),Z4066⟩,⟨(R Z721 u94 94),(R u98 Z1949 98),Z3536,(R Z721 u94 94)⟩,⟨(R u82 Z1012 82),Z2240,Z3826,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,Z1402,Z2693,(R Z4009 u120 120)⟩,⟨Z542,(R u98 (R u65 Z1694 65) 98),(R u63 (R u61 Z3128 61) 63),(R Z4091 u115 115)⟩,⟨Z821,Z2031,Z3615,Z821⟩,⟨(R u82 Z1115 82),Z2267,Z3872,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1232 u87 87) u120 120),Z2341,Z3920⟩,⟨(R u39 (R u15 Z320 15) 39),Z1437,(R (R Z2883 u55 55) u64 64),(R Z4032 u87 87)⟩,⟨Z612,(R u34 Z1800 34),Z3327,(R (R Z4129 u109 109) u120 120)⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3716,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z115 65),Z1288,Z2435,(R Z3943 u87 87)⟩,⟨Z406,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2969,Z4051⟩,⟨Z652,(R u117 Z1888 117),Z3465,(R Z4156 u115 115)⟩,⟨(R u18 Z981 18),(R (R Z2217 u111 111) u123 123),Z3774,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z199 1),Z1370,(R u34 (R u18 Z2560 18) 34),Z3984⟩,⟨(R Z510 u66 66),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4071⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3543,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1057,Z2252,Z3831,Z1057⟩⟩,⟨⟨Z287,Z1411,(R u119 (R u117 Z2727 117) 119),Z4013⟩,⟨Z554,(R u98 Z1730 98),(R u61 (R Z3149 u53 53) 61),Z4097⟩,⟨(R Z825 u79 79),(R (R Z2060 u103 103) u120 120),Z3619,(R Z825 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2271,Z3896,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1260,Z2367,Z3924⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1441,(R u61 Z2919 61),Z4036⟩,⟨Z616,(R u98 Z1828 98),Z3337,(R Z4135 u115 115)⟩,⟨Z934,(R u98 Z2157 98),Z3735,Z934⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1299 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3950⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),Z2992,Z4056⟩,⟨Z671,(R u34 Z1917 34),Z3493,(R Z4164 u120 120)⟩,⟨(R u82 Z997 82),Z2223,Z3791,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3988⟩,⟨(R u15 Z518 15),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3117,Z4077⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z2013 39),Z3572,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),Z2256,Z3849,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z299 u66 66),Z1421,(R u119 (R u117 Z2739 117) 119),(R Z4017 u87 87)⟩,⟨(R Z564 u79 79),(R u98 Z1736 98),(R u61 Z3186 61),Z4102⟩,⟨(R u18 (R u1 Z836 1) 18),Z2065,Z3639,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1184,(R u61 Z2284 61),Z3902,Z1184⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1268,Z2371,Z3929⟩,⟨Z382,Z1447,Z2947,Z4041⟩,⟨(R u15 Z620 15),(R u98 Z1839 98),Z3399,Z4140⟩,⟨Z941,Z2170,Z3760,Z941⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),(R (R Z2484 u111 111) u128 128),(R Z3955 u115 115)⟩,⟨(R u65 Z447 65),Z1514,Z2998,Z4062⟩,⟨Z704,(R u98 Z1942 98),Z3517,Z704⟩,⟨(R u82 Z1007 82),Z2231,Z3813,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1397,Z2652,(R Z3997 u109 109)⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1668 1) 34),(R (R Z3122 u123 123) u128 128),(R Z4083 u109 109)⟩,⟨Z817,(R u39 Z2020 39),Z3579,Z817⟩,⟨(R u18 Z1093 18),Z2261,Z3861,(R u18 Z1093 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1426,Z2768,(R Z4021 u87 87)⟩,⟨Z574,(R u39 Z1751 39),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4118 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2093,Z3661,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1191,(R u61 Z2296 61),(R Z3908 u109 109),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1225,Z2332,Z3916⟩,⟨(R u39 Z316 39),Z1432,Z2799,(R (R Z4028 u87 87) u115 115)⟩,⟨Z597,Z1781,Z3321,(R Z4124 u109 109)⟩,⟨(R u82 Z903 82),(R u34 Z2128 34),Z3684,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z101 1),Z1282,(R Z2378 u109 109),Z3937⟩,⟨Z403,(R u61 Z1467 61),(R (R Z2961 u123 123) u125 125),Z4048⟩,⟨(R u15 Z634 15),(R u39 Z1854 39),Z3462,Z4151⟩,⟨Z970,Z2198,Z3765,Z970⟩⟩,⟨⟨Z184,(R (R Z1366 u31 31) u59 59),(R (R Z2538 u114 114) u115 115),(R Z3981 u87 87)⟩,⟨Z497,Z1617,Z3071,Z4068⟩,⟨(R Z723 u94 94),(R u98 Z1950 98),Z3539,(R Z723 u94 94)⟩,⟨Z1021,Z2241,Z3828,Z1021⟩⟩,⟨⟨Z249,Z1404,(R (R (R Z2694 u114 114) u115 115) u120 120),(R Z4010 u120 120)⟩,⟨Z546,(R u98 (R u65 Z1695 65) 98),(R u63 (R u61 Z3136 61) 63),(R Z4092 u115 115)⟩,⟨Z822,Z2052,Z3616,Z822⟩,⟨(R u82 Z1121 82),Z2268,Z3875,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1233 u87 87) u120 120),Z2343,Z3921⟩,⟨(R (R Z347 u79 79) u87 87),Z1438,(R (R Z2884 u55 55) u64 64),(R Z4033 u87 87)⟩,⟨Z613,(R u34 Z1802 34),Z3328,(R Z4130 u109 109)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z2151 98),Z3719,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1290 18),(R (R Z2456 u47 47) u64 64),Z3944⟩,⟨(R u1 Z417 1),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2977,Z4052⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1900 u103 103) u109 109),Z3467,(R Z4157 u115 115)⟩,⟨(R u18 Z983 18),(R (R Z2219 u111 111) u123 123),Z3784,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨Z512,Z1649,(R (R Z3094 u59 59) u64 64),(R Z4073 u115 115)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3553,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u117 Z1058 117),Z2253,Z3832,(R u117 Z1058 117)⟩⟩,⟨⟨Z288,Z1412,(R u119 (R u117 Z2729 117) 119),Z4014⟩,⟨Z558,(R u98 Z1731 98),Z3177,Z4098⟩,⟨(R Z826 u79 79),(R (R Z2061 u103 103) u120 120),Z3620,(R Z826 u79 79)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2273,Z3899,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1262,Z2368,Z3925⟩,⟨(R Z377 u16 16),Z1442,(R u61 Z2929 61),Z4037⟩,⟨Z617,(R u98 Z1836 98),Z3339,(R Z4137 u120 120)⟩,⟨Z935,(R u98 Z2160 98),Z3741,Z935⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1303 18),Z2474,(R Z3951 u109 109)⟩,⟨(R u65 Z440 65),Z1503,Z2994,Z4057⟩,⟨(R Z694 u16 16),(R u34 Z1922 34),Z3496,Z4165⟩,⟨(R u82 Z998 82),Z2228,Z3792,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3992⟩,⟨(R u15 Z519 15),(R (R Z1657 u95 95) u128 128),(R (R Z3118 u123 123) u128 128),Z4078⟩,⟨Z814,(R u39 Z2014 39),Z3575,Z814⟩,⟨(R u18 Z1083 18),Z2257,Z3854,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,Z1423,(R (R u117 Z2751 117) u125 125),(R Z4018 u87 87)⟩,⟨Z565,(R u98 Z1739 98),(R u61 Z3187 61),(R Z4114 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2067,Z3641,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1186,(R u61 Z2286 61),Z3903,Z1186⟩⟩⟩,⟨⟨⟨Z88,Z1273,Z2374,(R Z3930 u109 109)⟩,⟨Z387,(R u61 Z1456 61),Z2948,Z4042⟩,⟨(R u15 Z621 15),(R u98 Z1840 98),Z3434,(R Z4141 u115 115)⟩,⟨Z951,(R (R Z2191 u47 47) u59 59),Z3761,Z951⟩⟩,⟨⟨Z139,(R u82 Z1329 82),(R (R Z2485 u111 111) u128 128),(R Z3957 u120 120)⟩,⟨(R u65 Z449 65),Z1515,Z3004,Z4063⟩,⟨Z706,(R u98 Z1943 98),Z3519,Z706⟩,⟨(R u82 Z1008 82),Z2233,Z3816,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1399,Z2653,(R Z3998 u109 109)⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1669 1) 34),(R Z3123 u128 128),(R Z4084 u109 109)⟩,⟨Z818,(R u39 Z2021 39),Z3602,Z818⟩,⟨(R u18 Z1094 18),Z2262,Z3864,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1427,(R Z2778 u53 53),(R Z4023 u87 87)⟩,⟨Z585,(R u39 Z1752 39),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4120 u120 120)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2106,Z3665,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1192,(R Z2298 u47 47),Z3909,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1230 u87 87) u120 120),Z2333,Z3917⟩,⟨(R u15 Z317 15),Z1433,(R (R Z2880 u55 55) u64 64),(R (R Z4030 u87 87) u120 120)⟩,⟨Z598,(R (R Z1795 u103 103) u115 115),Z3324,(R Z4125 u109 109)⟩,⟨(R u82 Z906 82),(R u34 Z2131 34),Z3686,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z102 1),Z1285,(R Z2379 u109 109),Z3938⟩,⟨Z404,Z1490,(R (R Z2964 u123 123) u125 125),Z4049⟩,⟨Z643,(R u39 Z1867 39),Z3463,(R (R Z4154 u115 115) u120 120)⟩,⟨(R u18 Z971 18),Z2200,Z3769,(R u18 Z971 18)⟩⟩,⟨⟨Z185,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),(R Z3982 u87 87)⟩,⟨Z498,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3091,(R Z4069 u109 109)⟩,⟨(R u15 Z735 15),(R u39 Z1959 39),Z3540,(R u15 Z735 15)⟩,⟨Z1023,Z2242,Z3829,Z1023⟩⟩,⟨⟨Z261,Z1406,(R (R (R Z2695 u114 114) u115 115) u120 120),Z4011⟩,⟨Z547,(R u34 Z1723 34),(R u63 (R u61 Z3137 61) 63),(R Z4095 u120 120)⟩,⟨Z823,Z2055,Z3617,Z823⟩,⟨(R Z1126 u94 94),Z2269,Z3881,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2344,(R Z3922 u87 87)⟩,⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z1439,Z2912,Z4034⟩,⟨Z614,(R u98 Z1826 98),Z3333,(R Z4131 u109 109)⟩,⟨Z917,(R u98 Z2152 98),Z3721,Z917⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1293 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3945⟩,⟨(R u1 Z420 1),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2978,Z4054⟩,⟨(R (R Z667 u79 79) u109 109),Z1905,Z3488,(R Z4162 u120 120)⟩,⟨(R u18 Z984 18),(R (R Z2221 u111 111) u123 123),Z3787,(R u18 Z984 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1389 u95 95) u123 123),Z2604,Z3986⟩,⟨(R u15 Z513 15),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z3096 u59 59) u64 64),(R Z4075 u120 120)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3559,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u117 Z1069 117),Z2254,Z3842,(R u117 Z1069 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1413,(R u119 (R u117 Z2730 117) 119),Z4015⟩,⟨(R Z559 u79 79),(R u98 Z1732 98),(R u61 Z3182 61),Z4099⟩,⟨(R Z827 u79 79),(R (R Z2062 u103 103) u120 120),Z3632,(R Z827 u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2275,(R Z3900 u87 87),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1265,Z2369,Z3926⟩,⟨(R Z378 u16 16),Z1444,(R u61 Z2930 61),Z4039⟩,⟨Z618,(R u98 Z1837 98),Z3395,Z4138⟩,⟨Z936,(R u98 Z2161 98),Z3756,Z936⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1316 82),Z2476,Z3952⟩,⟨(R u65 Z443 65),Z1512,Z2995,(R Z4059 u115 115)⟩,⟨Z701,(R u98 Z1936 98),Z3505,Z4166⟩,⟨(R u82 Z999 82),Z2229,Z3800,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1394,(R (R Z2620 u55 55) u59 59),Z3995⟩,⟨Z521,(R u34 (R u1 Z1663 1) 34),(R (R Z3119 u123 123) u128 128),Z4081⟩,⟨Z815,(R u39 Z2016 39),Z3577,Z815⟩,⟨(R u18 Z1087 18),Z2258,Z3858,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z302 15),Z1424,Z2753,(R Z4019 u87 87)⟩,⟨Z569,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3224 u125 125) u128 128),Z4115⟩,⟨(R u18 (R u1 Z840 1) 18),Z2076,Z3642,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1187,(R u61 Z2293 61),Z3905,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1274,Z2375,Z3931⟩,⟨Z400,(R u61 Z1457 61),Z2958,(R Z4044 u115 115)⟩,⟨(R u15 Z622 15),(R u98 Z1841 98),Z3445,(R Z4145 u120 120)⟩,⟨(R Z964 u87 87),(R (R Z2193 u47 47) u59 59),Z3762,(R Z964 u87 87)⟩⟩,⟨⟨Z141,Z1341,(R (R Z2486 u111 111) u128 128),Z3958⟩,⟨(R u65 Z450 65),Z1516,(R Z3013 u114 114),Z4064⟩,⟨(R Z718 u94 94),(R u98 Z1944 98),Z3521,(R Z718 u94 94)⟩,⟨(R u82 Z1009 82),Z2235,Z3817,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1400,Z2655,Z4000⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1689 65) 98),(R u63 (R u61 Z3125 61) 63),Z4085⟩,⟨Z819,Z2027,Z3613,Z819⟩,⟨(R u82 Z1103 82),Z2265,Z3866,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1428,(R u117 Z2787 117),(R (R Z4024 u87 87) u109 109)⟩,⟨(R Z590 u16 16),(R u39 Z1763 39),(R (R Z3228 u94 94) u125 125),Z4121⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2112 u109 109),Z3670,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1200,Z2329,(R Z3912 u115 115),Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1231 u87 87) u120 120),Z2339,Z3918⟩,⟨(R u39 Z319 39),Z1436,(R (R Z2881 u55 55) u64 64),(R Z4031 u87 87)⟩,⟨Z601,Z1799,Z3325,(R (R Z4127 u109 109) u115 115)⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3688,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z104 1),Z1286,(R Z2380 u109 109),Z3939⟩,⟨Z405,(R (R Z1494 u94 94) u95 95),Z2965,Z4050⟩,⟨Z650,(R Z1877 u53 53),Z3464,(R Z4155 u115 115)⟩,⟨(R u18 Z972 18),Z2211,Z3773,(R u18 Z972 18)⟩⟩,⟨⟨Z194,Z1369,(R u34 (R u18 Z2557 18) 34),Z3983⟩,⟨(R Z509 u66 66),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4070⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3542,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R Z1048 u53 53),Z2250,Z3830,(R Z1048 u53 53)⟩⟩,⟨⟨Z275,Z1407,(R (R (R Z2696 u114 114) u115 115) u120 120),Z4012⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3140 61) 63),(R Z4096 u120 120)⟩,⟨(R Z824 u79 79),(R (R Z2058 u103 103) u120 120),Z3618,(R Z824 u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2270,Z3895,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,Z2345,Z3923⟩,⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1440,(R u61 Z2918 61),Z4035⟩,⟨Z615,(R u98 Z1827 98),Z3335,(R Z4132 u109 109)⟩,⟨Z926,(R u98 Z2154 98),Z3724,Z926⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1297 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3946⟩,⟨(R u1 Z423 1),(R (R Z1498 u94 94) u125 125),Z2990,(R Z4055 u109 109)⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1910 34),Z3491,(R Z4163 u120 120)⟩,⟨(R u18 Z985 18),(R (R Z2222 u111 111) u123 123),Z3789,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3987⟩,⟨(R u15 Z517 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3113,Z4076⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2011,Z3560,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),Z2255,Z3848,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1414,(R u117 Z2733 117),Z4016⟩,⟨(R Z560 u79 79),(R u98 Z1735 98),(R u61 Z3184 61),Z4100⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3635,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R u61 Z2282 61),Z3901,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1267,Z2370,Z3927⟩,⟨Z380,Z1446,Z2946,(R Z4040 u109 109)⟩,⟨(R u15 Z619 15),(R u98 Z1838 98),Z3397,Z4139⟩,⟨Z938,(R u98 Z2163 98),Z3758,Z938⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1322 82),(R (R Z2482 u111 111) u128 128),Z3953⟩,⟨(R u65 Z446 65),Z1513,Z2997,(R Z4061 u120 120)⟩,⟨Z702,(R u98 Z1938 98),Z3506,Z4167⟩,⟨(R u82 Z1000 82),Z2230,Z3810,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1395,Z2647,Z3996⟩,⟨Z522,(R u34 (R u1 Z1666 1) 34),(R (R Z3120 u123 123) u128 128),Z4082⟩,⟨Z816,(R u39 Z2019 39),Z3578,Z816⟩,⟨(R u18 Z1089 18),Z2259,Z3860,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z307 39),Z1425,Z2767,(R Z4020 u87 87)⟩,⟨Z573,Z1746,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4116⟩,⟨(R u82 (R u65 Z859 65) 82),Z2077,Z3644,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1190,(R u61 Z2295 61),Z3907,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1277,(R Z2376 u109 109),(R Z3934 u115 115)⟩,⟨Z401,(R u61 Z1465 61),(R (R Z2959 u123 123) u125 125),(R Z4046 u120 120)⟩,⟨(R u15 Z630 15),Z1850,Z3452,Z4147⟩,⟨(R (R Z966 u87 87) u115 115),(R (R Z2195 u47 47) u59 59),Z3763,(R (R Z966 u87 87) u115 115)⟩⟩,⟨⟨Z172,(R (R Z1363 u31 31) u59 59),Z2488,Z3959⟩,⟨(R u65 Z452 65),Z1525,(R Z3015 u114 114),Z4065⟩,⟨(R Z720 u94 94),(R u98 Z1948 98),Z3524,(R Z720 u94 94)⟩,⟨(R u82 Z1011 82),Z2236,Z3823,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1401,Z2671,(R Z4006 u115 115)⟩,⟨Z541,(R u98 (R u65 Z1692 65) 98),(R u63 (R u61 Z3127 61) 63),Z4086⟩,⟨Z820,Z2030,Z3614,Z820⟩,⟨(R u82 Z1109 82),Z2266,Z3868,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1429,(R u117 Z2788 117),(R Z4025 u87 87)⟩,⟨Z594,(R u39 Z1765 39),Z3317,Z4122⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2115 u109 109),Z3680,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1202,Z2330,(R Z3914 u120 120),Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
