import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126458467762266) (lf 155655) (lf 155655)) (lf 3288670217) (lf 1663051) (lf 134156727894226)) (node (lf 3154255887) (lf 96218744414351) (lf 120410953375891) (lf 3522833)) (node (lf 3691175943) (lf 1098979476296319124) (lf 136903761928345) (lf 3162443)) (node (lf 10478164998020038606868) (lf 102816351084699) (lf 131407277777095) (lf 3539327))) (node (node (lf 13355786375) (lf 58827831877675) (lf 7315497035) (lf 16712114357)) (node (lf 1187857) (lf 106114751783085) (lf 14832804051) (lf 3227941)) (node (lf 963870385950048390) (lf 101167352135846) (lf 121510733373595) (lf 3473755)) (node (lf 1812127759) (lf 35738222010417) (lf 1621361843598065704) (lf 119856968712216))) (node (node (lf 900812294652502150) (lf 129205167022219) (lf 5436399631) (lf 16443613405)) (node (lf 1204243) (lf 32439284424723) (lf 122610110882003) (lf 3211569)) (node (lf 6789122479188201341064) (lf 66524816023577) (lf 121510733455517) (lf 3211625)) (node (lf 1417385) (lf 5839069255) (lf 131407546245323) (lf 102266258800686))) (node (node (lf 13624500363) (lf 11879686285) (lf 50033618231379) (lf 3227907)) (node (lf 7748434236364146507923) (lf 1089973376620331187) (lf 5973401673) (lf 3178813)) (node (lf 6107389979) (lf 136902151184537) (lf 63229100089443) (lf 3309941)) (node (lf 100616656707719) (lf 4899528713) (lf 15906726061) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 136354072559706) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 6107521035) (lf 133605831098546)) (node (lf 122891) (lf 1071953480082866342) (lf 1089988771796639890) (lf 3522841)) (node (lf 84023517546404981246148614) (lf 31339772698647) (lf 1794139) (lf 3490127)) (node (lf 86322065875085) (lf 102816283967642) (lf 131407143526567) (lf 100065222246416))) (node (node (lf 11208417415) (lf 58827831861259) (lf 7315628109) (lf 13872528070710125199416)) (node (lf 10035389090457605750792) (lf 106114751783057) (lf 16443449557) (lf 3162407)) (node (lf 88520954929301) (lf 100617260679318) (lf 999920078253867162) (lf 3318163)) (node (lf 19193315342) (lf 106115288670369) (lf 136904835670185) (lf 133051108442136))) (node (node (lf 2885804043) (lf 1417261) (lf 183623811121166) (lf 1933532)) (node (lf 5570224147) (lf 11289920815357093109778) (lf 119311441649815) (lf 3359031)) (node (lf 7969822190145161576584) (lf 136901614297269) (lf 14832803997) (lf 3457387)) (node (lf 1368103) (lf 6912794631) (lf 130307900137643) (lf 136351119769646))) (node (node (lf 95117487743115) (lf 1433647) (lf 63228026216531) (lf 3326211)) (node (lf 954848893111279762) (lf 3825639475) (lf 8120901717) (lf 3375425)) (node (lf 102814874558603) (lf 9150418326558640242840) (lf 15705358563) (lf 3424633)) (node (lf 127005875364007) (lf 5973286921) (lf 16040943791) (lf 133053390143546)))) (node (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 120410282221707) (lf 1675403390463148084)) (node (lf 3154239495) (lf 1450033) (lf 6241820755) (lf 3359007)) (node (lf 118207768879239) (lf 1396146674501828630) (lf 1558296054712647706) (lf 3342675)) (node (lf 121506840682637) (lf 35738222026781) (lf 1071984270166999206) (lf 128652524994576))) (node (node (lf 1122313) (lf 102816082665643) (lf 15906480331) (lf 136905641238713)) (node (lf 114910844559501) (lf 797232803100295312) (lf 16443416725) (lf 3309867)) (node (lf 101715631349911) (lf 35737953558569) (lf 1810525) (lf 3514795)) (node (lf 106113677893777) (lf 12953452704) (lf 136355079848104) (lf 105563585773596))) (node (node (lf 10403029131) (lf 7315234859) (lf 663625) (lf 1958111)) (node (lf 12013707411) (lf 102816485367955) (lf 122609976533143) (lf 3506487)) (node (lf 1946378251) (lf 101717107875993) (lf 14967062742) (lf 3342701)) (node (lf 56628540203047) (lf 127008023044231) (lf 1071986469458690250) (lf 119858981978166))) (node (node (lf 95118293082253) (lf 1360113478899417126) (lf 12470404365078758055954) (lf 3514795)) (node (lf 1677910035) (lf 3825639445) (lf 8120901657) (lf 3547567)) (node (lf 120409073868939) (lf 33539064487979) (lf 56631493189671) (lf 3219847)) (node (lf 1035923583082487942) (lf 13490512009) (lf 1666395641519816786) (lf 126456722931776)))) (node (node (node (node (lf 4764917767) (lf 1982578) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 128656552321162) (lf 136905641320629)) (node (lf 79174434898054) (lf 35737416622097) (lf 7852466261) (lf 3490079)) (node (lf 819738705199775878) (lf 101717107957911) (lf 122610379350219) (lf 3178841)) (node (lf 990879889489084564) (lf 35738221912093) (lf 1908841) (lf 100065759117336))) (node (node (lf 110512261111943) (lf 129205167038635) (lf 15906611405) (lf 136905574121656)) (node (lf 7674638247921714299016) (lf 32439284441139) (lf 1540279456911474758) (lf 3457327)) (node (lf 119307817394325) (lf 66524279136281) (lf 6241820701) (lf 3424615)) (node (lf 105563922071696) (lf 1745097) (lf 1630362445917470762) (lf 1277980))) (node (node (lf 11476787339) (lf 7315365933) (lf 14027423944) (lf 1056833)) (node (lf 14161207443) (lf 133603213631667) (lf 999917878962077846) (lf 3391803)) (node (lf 3959644179) (lf 136902151184565) (lf 193522637176920) (lf 3424627)) (node (lf 10847144912192706764806) (lf 1646665) (lf 1071985919098699946) (lf 133053121708086))) (node (node (lf 918828892453707914) (lf 97318524510375) (lf 133605092925651) (lf 3227913)) (node (lf 47832447000599) (lf 12148170901) (lf 136903762043081) (lf 3293509)) (node (lf 981886983818403978) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3408255)) (node (lf 3825541159) (lf 15638143177) (lf 134706483716307) (lf 136352327729216))))) (node (node (node (node (node (lf 141838208024582) (lf 128657491050586) (lf 141838208024582) (lf 141838208024582)) (lf 7046832169) (lf 6107537483) (lf 134156727894194)) (node (lf 139279) (lf 131403384971431) (lf 133605092909203) (lf 3211543)) (node (lf 5838659591) (lf 1499191) (lf 1117012018962530504) (lf 3342667)) (node (lf 10478164998020038606860) (lf 12550815914) (lf 131407277777063) (lf 83572547584016))) (node (node (lf 10134610055) (lf 32438747488267) (lf 5167996941) (lf 136905641074869)) (node (lf 44533509398543) (lf 97318524526737) (lf 16443416787) (lf 3260709)) (node (lf 1253401) (lf 101167352135830) (lf 122610245066955) (lf 3490139)) (node (lf 157231907782670) (lf 1441222253865304120) (lf 136904835915977) (lf 126454038577176))) (node (node (lf 1138699) (lf 837765199746654346) (lf 5033746447) (lf 16376496348)) (node (lf 1812111379) (lf 63225878470707) (lf 119311441748119) (lf 3162419)) (node (lf 7969714099905612644488) (lf 94300641405253634983526424) (lf 14832853197) (lf 3309929)) (node (lf 1482921) (lf 56630687899719) (lf 131407546245291) (lf 119858445107246))) (node (node (lf 7453250302387237781643) (lf 15906250925) (lf 63227757764691) (lf 3260675)) (node (lf 86321931657363) (lf 1089971177462849682) (lf 8120901719) (lf 3277117)) (node (lf 85232590957988797898440714) (lf 136901614182553) (lf 194620672491619) (lf 3342709)) (node (lf 127005875314855) (lf 5973352521) (lf 15906480301) (lf 126456320278586)))) (node (node (node (node (lf 9799024774) (lf 128658296356966) (lf 9799024774) (lf 9799024774)) (lf 15637749927) (lf 7181262859) (lf 2007157)) (node (lf 3154239499) (lf 1071953480082866318) (lf 1089990970819895442) (lf 3244315)) (node (lf 100615582834835) (lf 30239992635415) (lf 51133398278219) (lf 3539279)) (node (lf 121506572230805) (lf 102816283967642) (lf 127008828350631) (lf 102264245534736))) (node (node (lf 13355901063) (lf 10994520702001000833034) (lf 6241755149) (lf 13872528070710125068344)) (node (lf 88520417992845) (lf 106114751766673) (lf 14564368533) (lf 3211559)) (node (lf 84122774184073) (lf 1515577) (lf 999920078253801626) (lf 3375457)) (node (lf 157231907782670) (lf 106115221553312) (lf 136355080093896) (lf 136349643374616))) (node (node (lf 5033287691) (lf 3288703019) (lf 183623408467982) (lf 16376496348)) (node (lf 5570256915) (lf 102816619602099) (lf 122609976631495) (lf 3408183)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 14832738461) (lf 3539307)) (node (lf 30239724216359) (lf 12027736550504451858438) (lf 131407411962027) (lf 102266795671606))) (node (node (lf 112709673787531) (lf 26941189349415) (lf 50033618214931) (lf 3350935)) (node (lf 954862087250813074) (lf 4094074931) (lf 5973385241) (lf 3440961)) (node (lf 120407060603019) (lf 9150449853405433495704) (lf 16242229475) (lf 3449251)) (node (lf 127005338427527) (lf 14027399367) (lf 16040911023) (lf 136351925076026)))) (node (node (node (node (lf 1543626759) (lf 1917034) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 129207314768011) (lf 1675405039931916340)) (node (lf 385039) (lf 35737416622125) (lf 7852433491) (lf 3408159)) (node (lf 118209782161559) (lf 1396146674501730326) (lf 1558296054712582170) (lf 3359063)) (node (lf 121506572181645) (lf 33539064504349) (lf 1044962122311188646) (lf 1179664))) (node (node (lf 9740205152083657170950) (lf 96218878664843) (lf 13758980237) (lf 136905641107641)) (node (lf 97317584773257) (lf 864788446912544912) (lf 1761367) (lf 3359023)) (node (lf 119307817394327) (lf 35737953558553) (lf 6241869909) (lf 3539297)) (node (lf 106113677861009) (lf 106115221553312) (lf 1925227) (lf 119857237147676))) (node (node (lf 11476770955) (lf 4094042157) (lf 663569) (lf 1949918)) (node (lf 14161191059) (lf 133603213615283) (lf 999917878962176198) (lf 3522871)) (node (lf 3959660571) (lf 136901614297257) (lf 6241853521) (lf 3285391)) (node (lf 56628003266567) (lf 126458200129735) (lf 1071986469458690218) (lf 126456051843126))) (node (node (lf 112710479126669) (lf 1360113478899417102) (lf 12470512451469814947858) (lf 3547567)) (node (lf 1677910023) (lf 4094074901) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 837755303000948874) (lf 33539064487963) (lf 1612345848116297798) (lf 3416479)) (node (lf 1035927981128999046) (lf 14564335817) (lf 1666395641519816754) (lf 128655746220096)))) (node (node (node (node (lf 9597689991) (lf 2031736) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 1679437) (lf 16443662549)) (node (lf 95667176464522) (lf 35737416605713) (lf 5973385237) (lf 3522847)) (node (lf 963853893275631750) (lf 101717107859607) (lf 122610379350171) (lf 3211609)) (node (lf 990879889489084556) (lf 11658617006051033448476) (lf 66527500755017) (lf 102264782405656))) (node (node (lf 92919001391241) (lf 102816082649227) (lf 14832738445) (lf 136905573990584)) (node (lf 7674638256168252850316) (lf 63225610018867) (lf 1540279456911474710) (lf 3506479)) (node (lf 101715094446217) (lf 35737953542169) (lf 6241755165) (lf 3457383)) (node (lf 105563922038928) (lf 1745101) (lf 1630362445917274154) (lf 133051376877596))) (node (node (lf 13624270987) (lf 11879686315) (lf 14027423888) (lf 3162371)) (node (lf 12013756563) (lf 133602945163411) (lf 999917328870719638) (lf 3473723)) (node (lf 6107127827) (lf 136901614280857) (lf 193522637176912) (lf 3506547)) (node (lf 100617059377319) (lf 5436416071) (lf 1941613) (lf 136351656640566))) (node (node (lf 1171471) (lf 97318524510351) (lf 133605361361107) (lf 3244301)) (node (lf 3691175955) (lf 16443154611) (lf 119311441666201) (lf 3342661)) (node (lf 981886983751221386) (lf 1414163272303001626) (lf 131407277777123) (lf 3441023)) (node (lf 2751782921) (lf 14564270217) (lf 134706483716275) (lf 126458199326806))))) (node (node (node (node (node (lf 1138823) (lf 1785946) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 7181279307) (lf 134156727763122)) (node (lf 3154255887) (lf 131403384971407) (lf 133605361344659) (lf 3424537)) (node (lf 5838921751) (lf 31339772796967) (lf 977398781112287384) (lf 3359055)) (node (lf 88521223397525) (lf 12550815898) (lf 128108608413863) (lf 85771570872336))) (node (node (lf 11208351879) (lf 58827831894059) (lf 6241787981) (lf 1117027414004367540)) (node (lf 10035389073414974177288) (lf 106114751783081) (lf 14295916693) (lf 3309861)) (node (lf 10330573028832560988180) (lf 828762948696850582) (lf 122610245001371) (lf 3539291)) (node (lf 19193348118) (lf 1441222253865304112) (lf 136904835915945) (lf 128653061865496))) (node (node (lf 5033271307) (lf 1053937981860438154) (lf 183623811153990) (lf 1999084)) (node (lf 1812127763) (lf 63225610002451) (lf 122610110881991) (lf 3277107)) (node (lf 7969822190145161576596) (lf 106115288719541) (lf 121510733389981) (lf 3342697)) (node (lf 1482925) (lf 6912925767) (lf 130307900334283) (lf 128654538260526))) (node (node (lf 9887797121271134789642) (lf 15906218125) (lf 63228026200147) (lf 3285391)) (node (lf 99516339658901) (lf 1089973376486105234) (lf 5973401625) (lf 3309885)) (node (lf 102814874558611) (lf 7084382990303170461848) (lf 194621209395299) (lf 3252619)) (node (lf 127004935774343) (lf 7047094345) (lf 130307833036972) (lf 128655343566906)))) (node (node (node (node (lf 1105927) (lf 1884262) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 12175328519691929477130) (lf 66528306159701)) (node (lf 3154239495) (lf 1071953480082833550) (lf 1744981) (lf 3391773)) (node (lf 118207768879251) (lf 11437233557518980268054) (lf 51133398212635) (lf 3162451)) (node (lf 121506572230797) (lf 35738222026805) (lf 131407143297191) (lf 105562780467216))) (node (node (lf 13356032135) (lf 10994736874783114616842) (lf 14027432139) (lf 13872528070709319761976)) (node (lf 88520417992841) (lf 106114751733905) (lf 16443482325) (lf 3309863)) (node (lf 101715094462613) (lf 35737953558581) (lf 990912328639266970) (lf 3440993)) (node (lf 88521223381137) (lf 12953518256) (lf 136355080093864) (lf 100066027552796))) (node (node (lf 2885902347) (lf 4094009387) (lf 1712209) (lf 16376496348)) (node (lf 10134659219) (lf 100617462112403) (lf 122609976631447) (lf 3424567)) (node (lf 1269787) (lf 106115288719513) (lf 995415378645057692) (lf 3178861)) (node (lf 56628540153895) (lf 127008023060679) (lf 131407411765419) (lf 105565330604086))) (node (node (lf 95118293049483) (lf 26941189349391) (lf 63227757748243) (lf 3449251)) (node (lf 954862087519248530) (lf 7852171315) (lf 8120901705) (lf 3506497)) (node (lf 120409073885339) (lf 9150449853405299277976) (lf 16242262243) (lf 3539321)) (node (lf 127005875298439) (lf 14564270279) (lf 131407344877742) (lf 117660629778496)))) (node (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 128657491853515) (lf 16712114419)) (node (lf 96216999387275) (lf 35737416622121) (lf 5704933397) (lf 3440927)) (node (lf 118209782145171) (lf 1396146124410372118) (lf 1558295504352788506) (lf 3424599)) (node (lf 720662262378037388) (lf 33539064438813) (lf 1071984270166769830) (lf 136349106503696))) (node (node (lf 84122371432583) (lf 129204361732267) (lf 14832771277) (lf 136904835801273)) (node (lf 6493974569610265067656) (lf 864788446912512144) (lf 48934106587159) (lf 3408175)) (node (lf 101715094462601) (lf 66524816023607) (lf 6241869901) (lf 3309923)) (node (lf 88521156264080) (lf 178126521466952) (lf 58830516477995) (lf 126454307012636))) (node (node (lf 13624254603) (lf 3288702989) (lf 5436448785) (lf 1056889)) (node (lf 10403111059) (lf 133602810945683) (lf 999917878962176150) (lf 3178809)) (node (lf 6107144219) (lf 136901614297241) (lf 1585337443753328720) (lf 3482023)) (node (lf 56628540137479) (lf 117661167575174) (lf 1071986469458493610) (lf 128655075131446))) (node (node (lf 918820095555379338) (lf 1360113478899384334) (lf 12470512453668838203410) (lf 3383707)) (node (lf 3691192343) (lf 7852236853) (lf 136903762043093) (lf 3195205)) (node (lf 981870491076804746) (lf 33539064422427) (lf 1612345848116297766) (lf 3359103)) (node (lf 1384489) (lf 15638077641) (lf 1666395641519685682) (lf 1572928)))) (node (node (node (node (lf 10134560903) (lf 136355683172466) (lf 10134560903) (lf 10134560903)) (lf 32438747504683) (lf 5436448843) (lf 16443662517)) (node (lf 95667176464518) (lf 11215841098488869093392) (lf 7852499029) (lf 3178789)) (node (lf 963870386017198226) (lf 100617327796375) (lf 121510733439179) (lf 3359067)) (node (lf 990878240020267148) (lf 11658630518499183001628) (lf 66527500754985) (lf 105563317338136))) (node (node (lf 110511187435657) (lf 129205167055019) (lf 15906480269) (lf 1121530463204868280)) (node (lf 7674638256168252850312) (lf 63225878454323) (lf 1540279456911376406) (lf 3522863)) (node (lf 119309428007061) (lf 66524816023605) (lf 12839352759550854397980) (lf 3539303)) (node (lf 434221) (lf 14228750536) (lf 1630361895557480490) (lf 136349911810076))) (node (node (lf 11476885643) (lf 11611234445) (lf 14027391120) (lf 3187075)) (node (lf 14161240211) (lf 133603213598867) (lf 1777753) (lf 3506491)) (node (lf 3959644171) (lf 106115288604825) (lf 193522637144144) (lf 3178869)) (node (lf 96218610196615) (lf 5973286983) (lf 200118431744044) (lf 105565599039546))) (node (node (lf 1140973579) (lf 131403519221931) (lf 120410819158163) (lf 3457297)) (node (lf 5838659603) (lf 16443187381) (lf 136903762043033) (lf 3211591)) (node (lf 1286173) (lf 1414163272302936090) (lf 128108608643271) (lf 3473791)) (node (lf 7046766631) (lf 15638012041) (lf 134706483585203) (lf 1753174))))) (node (node (node (node (node (lf 1204359) (lf 133055537627226) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 7181393995) (lf 1099011914909499570)) (node (lf 3154239499) (lf 792729753094504590) (lf 981902380739747986) (lf 3490073)) (node (lf 47832446984199) (lf 31339772796951) (lf 1117012018828214424) (lf 3457359)) (node (lf 121506840682651) (lf 12550750362) (lf 131407143526599) (lf 95667175669776))) (node (node (lf 13355835527) (lf 58827026554891) (lf 5436448781) (lf 2039929)) (node (lf 10035389090457605750796) (lf 97318524493969) (lf 14832836821) (lf 3326245)) (node (lf 10330573028832560988168) (lf 101167352037526) (lf 999920078253867210) (lf 3244381)) (node (lf 19193348110) (lf 1441222253865271344) (lf 128108608430249) (lf 1245208))) (node (node (lf 1812062219) (lf 1053944578930204810) (lf 183623811153934) (lf 1999068)) (node (lf 3422740499) (lf 11289920813158069854226) (lf 122610110881943) (lf 3309875)) (node (lf 7969822186296669536392) (lf 101717107974297) (lf 14832853149) (lf 3391851)) (node (lf 12081004712) (lf 5839052807) (lf 130307900334251) (lf 1425454))) (node (node (lf 86321394720907) (lf 1062946280693907596) (lf 63227623530515) (lf 3293443)) (node (lf 117108525703317) (lf 1482805) (lf 66526426882073) (lf 3350935)) (node (lf 120407060603027) (lf 9150449853405433594008) (lf 133606435250403) (lf 3375481)) (node (lf 100617059360903) (lf 7047159881) (lf 16040943847) (lf 1523770)))) (node (node (node (node (lf 1006706695) (lf 133056342933606) (lf 1006706695) (lf 1006706695)) (lf 11879653513) (lf 129207314784459) (lf 66528306159669)) (node (lf 122887) (lf 1071952929991475342) (lf 5973385299) (lf 3522845)) (node (lf 100615582834823) (lf 1396146674501828646) (lf 1558296054712647754) (lf 3277139)) (node (lf 121506840682645) (lf 35738222026797) (lf 1071984270166999238) (lf 119856431841296))) (node (node (lf 7305658333200028598407) (lf 10994736881380184383498) (lf 14832738507) (lf 136905641238745)) (node (lf 97317584773261) (lf 864788446912544936) (lf 14832803989) (lf 3244331)) (node (lf 119307280507029) (lf 66524279136309) (lf 999919527894007962) (lf 3490145)) (node (lf 106113677893785) (lf 12953518240) (lf 128108541313192) (lf 102265050841116))) (node (node (lf 5033385995) (lf 3020251149) (lf 663629) (lf 3129472)) (node (lf 10403094675) (lf 133602945179827) (lf 118211661586583) (lf 3473719)) (node (lf 1946378259) (lf 136902151184567) (lf 14967070935) (lf 3244397)) (node (lf 30239724199943) (lf 118210990497927) (lf 129207851638955) (lf 117659958689846))) (node (node (lf 112710479093899) (lf 26941189316623) (lf 63228026183699) (lf 3482023)) (node (lf 1237015) (lf 4094107701) (lf 5973286937) (lf 3522881)) (node (lf 120409073868947) (lf 1531963) (lf 1892455) (lf 3187075)) (node (lf 819750800968704134) (lf 15638012103) (lf 1990771) (lf 119859653066816)))) (node (node (node (node (lf 2617434119) (lf 136355146301546) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 119860459298954) (lf 136905641320661)) (node (lf 96216999387271) (lf 26941189333009) (lf 6241853525) (lf 3473695)) (node (lf 118209782145159) (lf 101717107957927) (lf 122610379350227) (lf 3490135)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 1071983720075411622) (lf 85772107743256))) (node (node (lf 92919001325703) (lf 102815948431499) (lf 15906513101) (lf 136905574121688)) (node (lf 7674566190327676371080) (lf 1466419) (lf 48934106488855) (lf 3440943)) (node (lf 101715631349909) (lf 66524279136297) (lf 6241869853) (lf 3342691)) (node (lf 105563922071704) (lf 1679561) (lf 1630362445917470794) (lf 128653330300956))) (node (node (lf 10403045515) (lf 7315267629) (lf 5436416017) (lf 8658034753)) (node (lf 12013723795) (lf 102816619585683) (lf 972895731106496662) (lf 3211577)) (node (lf 50031738724379) (lf 106115288703129) (lf 193520221225040) (lf 3391859)) (node (lf 10847144907794660253702) (lf 126457260597382) (lf 1062978719843958954) (lf 1490998))) (node (node (lf 918828891648401546) (lf 1360112928808026126) (lf 120410953392339) (lf 3211529)) (node (lf 5838675991) (lf 12416622771) (lf 119311441764505) (lf 3227973)) (node (lf 981886983818403986) (lf 32439015923739) (lf 1612345848116068390) (lf 3383707)) (node (lf 3288670247) (lf 14027399305) (lf 1666395090623021106) (lf 133053792796736)))) (node (node (node (lf 11208302727) (lf 58827026571307) (lf 6241755211) (lf 16712114389)) (node (lf 95667109314694) (lf 11215908654132547092496) (lf 14564368595) (lf 3195173)) (node (lf 963870386017198214) (lf 828762948696850582) (lf 121510733439131) (lf 3391835)) (node (lf 990879889489035404) (lf 1581121) (lf 1621353597059530792) (lf 117657945423896))) (node (node (lf 900812294115631238) (lf 129204361715851) (lf 5436432399) (lf 136904768684216)) (node (lf 7674638256168252833928) (lf 63225475784723) (lf 1540278906820018198) (lf 3178801)) (node (lf 119309428072601) (lf 66524816023593) (lf 14832853205) (lf 3178857)) (node (lf 160532187676712) (lf 1630279) (lf 131407546245347) (lf 100067235512366))) (node (node (lf 13624369291) (lf 15906218155) (lf 1728595) (lf 3195139)) (node (lf 14161436819) (lf 837769598330101906) (lf 5973401685) (lf 3522875)) (node (lf 6107127819) (lf 136902151184553) (lf 1859683) (lf 3277173)) (node (lf 127005338443943) (lf 7047028807) (lf 15906726093) (lf 117660227125306))) (node (node (lf 1140973575) (lf 131403519221927) (lf 133605361377491) (lf 3490065)) (node (lf 47832446984211) (lf 16443154581) (lf 136903762026649) (lf 3342663)) (node (lf 51131384569877) (lf 1414162721943142426) (lf 128108608643239) (lf 3506559)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 133605898215603) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a4240fc47f09a5 0x208e37488218eee 0x1ce435bc76b0d6d 0x209e3bb86e8904b) (w 0x20a640d84f10f4d 0xe12415c1610349 0x19cc377482d81aa 0xe9c33886ec8ddf)) (q (w 0x5341c2482f8d32 0x20ce3b587689063 0x159c2c748358dd6 0x20e627d83bc906f) (w 0x1cb241dc7770d65 0x1da63b4883d8ed6 0x1caa41fc62b0aba 0x210e0d488419042))) (q (q (w 0x211633a87750c9d 0x1cac423c7770ee9 0x212e2ae88498c9e 0x6fc37c87290d49) (w 0x1cea427c3b5109b 0x214e2bc88518cde 0x1d9a42ac2070645 0x215e3278847908e)) (q (w 0xc8a42cc8270d65 0x82c2d8485b8656 0x217e23f852690bb 0x69c430c6730d35) (w 0x1e04432c16110c7 0x1cc433f48678c9e 0x21a611e828e8cff 0xe1a435c1d104e1)))) (q (q (q (w 0x69c139814d0436 0x19d434886b310db 0x43c0f383268ceb 0x1ace0a683868d23) (w 0x1ee2437c2d90705 0x193a438c8050a6e 0x19cc3c048738efe 0x1a6e34d88758c9e)) (q (w 0x21de35c87550d2d 0x136243cc3910f71 0x5840d3487b8222 0x20340f187d690fb) (w 0x2206112827290ff 0x1b0a441c2dd0015 0x6fc163869d0ede 0x221619a830e8d87))) (q (q (w 0x221e1f583f309b1 0x222601683cd03e1 0x222e145805b0ba9 0x2236329858d09b1) (w 0x69a447c877034d 0x3d40d448919062 0x225617b82de9127 0x18fa44bc25f0c89)) (q (w 0x1854302489989fa 0xe9441181a89137 0x227e1ab81c6913b 0x1bb4397c7310e5d) (w 0x1c1e3aa87069143 0x1cc438448a38efa 0x1b32452c6bb0e13 0x21042ad466d8cda))))) (q (q (q (q (w 0x1c763bb871c914f 0x1dcc36c48a98e56 0x193a455c6930db3 0x21d4369477b8ef6) (w 0x192413183b090eb 0x227e1ae889e915b 0xa2241cc4f71071 0x19bc35c48af83d2)) (q (w 0x5e400481769163 0x5e63bb86c882ef 0xc4c364c6710da1 0x1dac38a48b38d32) (w 0x12f445bc695116b 0x1c4e3bb87129173 0xc5245dc66d0d29 0x482364c6990d92))) (q (q (w 0x1d543be48bd81aa 0x9d435cc64f0d72 0x1af633986bc917f 0xca2460c2a10761) (w 0x150c1de48c383d2 0x1f3c27187da918b 0x1c4e389872a918f 0x18ea338c6710d31)) (q (w 0x84431c48c989fa 0x1b5c3b8869e9197 0xd5419146d7837e 0x68e45c81a2919b) (w 0x1a8c16486650d89 0x199637983b48593 0x19ae0df866b0d4d 0xbc61da82f11099)))) (q (q (q (w 0x2c353c057051d 0xe1c1c180db062e 0x185431d46c58462 0xeb412d8382909b) (w 0xe1402e8382919f 0x234e41d872a91a3 0x175246ac23d0511 0x185430148d7847a)) (q (w 0x236e2b385d291b3 0x1cac382c7770e09 0x23762ad84490eef 0x18da46fc7730e3d) (w 0x1c1c34b48e18c2a 0x1fe2472c44911c7 0x1f6a473c6590caa 0x1adc36648e98caa))) (q (q (w 0x1b3647281a88d6f 0xa3a475c8b90351 0x209c3ba48ed83d2 0x6a23bac64f074a) (w 0x1b5c1a14827905e 0x8ec35383868daf 0x62c07646a78ca2 0x3b20c5c0cf095e)) (q (w 0x15140cb482f85f2 0x23c632a881091df 0x6a2479c23b0515 0x1ed247ac27510ee) (w 0x1dfa47bc7e302a6 0x1a6634c877f8e62 0x206a47cc69b0351 0xb2c1c148fb8caa)))))) (q (q (q (q (q (w 0x42c16b832291fb 0xdac0e1836691ff 0x7040e2836886cf 0x240614c83a686d7) (w 0x6d23acc76b0eb1 0x10bc20c490382da 0x2002482c5290a5e 0xe0a483c7d103a2)) (q (w 0xe12484c21b056e 0x1adc13b490b85ee 0x24363b7865a8d6f 0x243e0df80030d3a) (w 0x18aa113c21f044e 0x13c431549118c1a 0x24563b987569227 0x3b248bc22504ed))) (q (q (w 0xfec01f49198956 0x9cc42c83a49237 0x197432d800290b3 0x197612d82468cb7) (w 0x1eaa48ec7730d69 0x1f2248fc333066a 0x1b7a3e4c7eb044a 0xce448946738ce6)) (q (w 0x244e0e885788dbf 0x1762337c66f0d9d 0x1762490c05d00be 0x1532491c05900b6) (w 0x182c3234925895a 0x231629f88c4924f 0x120429749298a4e 0x12a4312492b82de)))) (q (q (q (w 0x24be17d8646925b 0xe1a3abc91d0ead 0x14c4493491d8a3e 0x24ce3aa87489263) (w 0x16ea337c66f0e75 0x1dcc3a3473b844a 0x122249ac6cb0e8f 0xa9c14649378946)) (q (w 0x24ee33983789273 0x192249ec1d1061d 0x1dbc386493f895a 0x182c315470d8de6) (w 0x1c063b787009283 0x1e4a4a1c61f0c8d 0x251e3e389458532 0x14ba4a4c3390ff1))) (q (q (w 0x1dac39c494b88fe 0xa401684da8e73 0x253e25383bc929b 0x254625483fb0779) (w 0xdb24a9c2b70651 0x139c31549558382 0xad40e082b292af 0x1fc42b087f28567)) (q (w 0x25662cc863e856b 0x16ba4adc2f706c9 0x257631b863b042a 0xa3a4afc2110c7d) (w 0x81c0f84961847e 0x259619489638646 0xed4001890d0de5 0x17ac2f485688de7))))) (q (q (q (q (w 0xae4160890e921b 0x25a6036819492cf 0xec41d7820d06d1 0x25b62af860292d7) (w 0x18e24b7c2d90651 0xb641c549718b32 0xd140f8832092e7 0x12a432149758386)) (q (w 0x25e61f683d492ef 0x13524bdc2d90709 0x103c295497d88fe 0x20e443d497f8a86) (w 0x16a427c863690f7 0x18dc10a863a9303 0x136c1f684d49307 0x1efc0408788930b))) (q (q (w 0xb2616481be8f7f 0x261e21a843b0171 0x156246dc5e711b5 0x262e0d289899082) (w 0x2636293814d0a62 0x263e297842f0a51 0x18224c8c0f70349 0xb34191499385b2)) (q (w 0x265e3b98692932b 0x211e32788470c55 0x1de24ccc8490ab1 0x193c287899b91be) (w 0x100c20486f2933b 0x149c02f84188807 0x22ec0d444098a52 0x17f4312499f8622)))) (q (q (q (w 0xddc2fb49a185f6 0xfc402049a38b7a 0x15724d2c2130042 0xeba4d3c4bd0e26) (w 0x265c38f49a9835e 0x11ac23086f28e3f 0x101c0aa851288c3 0x1d243aa8720932f)) (q (w 0x1d2617d83828e43 0x69c4d5c8410ab9 0x26be0418453135b 0x22e24d8c1530349) (w 0x26ce4c880f709ca 0x2fc05d801b0081 0x144445485588037 0x193c34c81a69153))) (q (q (w 0x17424dac0930d33 0xb6430149b78bbe 0x26ee43a83109373 0x23e24dec69b0349) (w 0x22ec18849bf8106 0x1c5441e85589383 0x12ec45b81a88e2b 0x22de26e884a907b)) (q (w 0x6924d5c9ab0349 0x157245cc1051172 0x1dfc38b49c388a2 0xf143bfc4bd0c9e) (w 0x271e34d882a938b 0x191a3bcc7790c9d 0x171c1c149c9894e 0x27361a883269397))))))) (q (q (q (q (q (q (w 0x14c432349cf83c2 0xed24e9c99913a3 0x1cc438b46fb8df6 0x2756082877e8e2f) (w 0x1e024ebc2411105 0x193c1bf89d98ce6 0x1b4e37886d293b7 0x277607c83391375)) (q (w 0x277e269802b09a9 0x27864ef83d709a5 0x7c24f1c841034d 0x279619083230052) (w 0x6924f3c5df0779 0x1ca43b049e9820a 0x27ae1da86110df2 0xc824f6c20d064d))) (q (q (w 0x36419149ef8696 0x1644103863e93e3 0x78c2c849f38b4a 0x27de250864693eb) (w 0x165a37bc6f70769 0xc9a42ec58f10ba 0x185430049f9869e 0x27f630a864293f7)) (q (w 0x26624ffc16106fd 0x82c2d74a0189ba 0x28160b085129407 0xed2503c6150c89) (w 0x7f42d046f98df2 0x156a0fec5730af2 0x20c3bbc4470eee 0x1c3638683b49413)))) (q (q (q (w 0x193a391c7310e45 0x41418849d993b2 0x174403084169417 0x27641bd4a0d8ba6) (w 0x283e298899893b3 0x14c4508c8490ab5 0x285638484489427 0x266e327899b0a21)) (q (w 0x69a451c8a30c9d 0xa41904a178106 0x23940d34a198646 0xd3c31d48e58106) (w 0x20be068882e9437 0x15724a5c54f1295 0x195436f4a1d8cb2 0x273e08789ce8dbf))) (q (q (w 0xa333c6670005 0x197c00146698cd2 0x198633080028cbf 0x6fa001c6630005) (w 0x1a7c0df46638d3a 0x1a7e35081be8d3b 0x6fa350c6a3037d 0x1bd41da41bf8d4a)) (q (w 0x1a8e3c0864e876b 0x1a32327c77d0c9d 0x1dac342468d8ee6 0x19f63aa867c8d0b) (w 0x1a02343c7310d0d 0x1bc434446818de2 0x1a3e378868e8d13 0x197a352c76f0d51))))) (q (q (q (q (w 0x1dc434e465f8ee2 0xed63b883b48d3b 0x198233cc7650cf1 0x1d9434f46618eca) (w 0x1aa63b286f68d3f 0x1a82001c7530005 0x1ca433346a18ea6 0x1bc639486f88ccf)) (q (w 0x2682334c6e70cd1 0xc6444a46e78946 0x1bde01383d68deb 0x213a37cc3910745) (w 0x912394c59b0b3a 0x3644b2473180ba 0x1740ba4753800e 0x1d9606e83848eab))) (q (q (w 0x27a23b5c8450dd1 0x128c304476f82aa 0x238c0d347718c06 0x19a23bec44b0ee7) (w 0x1e060d4810301fa 0x121a4d0c8df0ef1 0x37c2434a1f81b2 0x288e3b583a69443)) (q (w 0xdb2512c6690e21 0x289e4b7832303c6 0x25b23b9c773088d 0xadc42d496d856e) (w 0x28a619583ac90b7 0x28ae08a81170015 0x14a2516c2050641 0x136a517c14d08be)))) (q (q (q (w 0xf4426d4a318906 0x28d623784029467 0xec23b5c76b0745 0x1362058c19b0162) (w 0x940054a3781de 0x28ee30585f09473 0x167a3a1c6f10e85 0x68a3a0c69d0e82)) (q (w 0x27a20d1c3c50106 0x117c26a4a3d829a 0x1d4e06f8752947f 0xf2a520c02709b5) (w 0x186c32346fd8dfa 0x1c3638684729487 0xf2a4cec4071339 0x152c1de43cb802a))) (q (q (w 0x19ac3a84a458a92 0x27360f189cc948f 0x134a4bbc4a712ed 0x3642454a4988be) (w 0xe12525c4d909a6 0xf342c74a4d85f6 0x111c1e58444949f 0x20de2f388368797)) (q (w 0xf1c25e80130895 0x29462b385d0878f 0x294e30d84790c01 0x180a52ac927108d) (w 0x29661678a578c3a 0x296e212841f0889 0x14f252ec4310831 0x2da29ec6a90e4e)))))) (q (q (q (q (q (w 0x45c51947278866 0x297e1e684d29467 0x19a2530c0430cb5 0x179c3294a638112) (w 0x299e44f89a894cb 0x29a62cb83ef0b21 0x29ae32385fd0709 0x2832536c16d0709)) (q (w 0x29462b38a51085e 0x1362537c5fb0c89 0xf3c1de4a7187a2 0x29d615b831094e7) (w 0x29de30e82d30c05 0x90453cc169070d 0x14ac06e848894f7 0x29fe1e284b894fb))) (q (q (w 0x1cc23b2c0df0ec9 0xe1a540c38504b6 0xf345254a838472 0x117c2fa4a858772) (w 0x2a26200852a950f 0xc82545c4190a55 0x15041de4a8d85b2 0x1abc11645418a8a)) (q (w 0xf3c26c469f8d3e 0x2a461a783ac951f 0x16442c7802d03dd 0xc9c17b82e49527) (w 0x13e426c4a958652 0x3f425f4a97879a 0x13d41de4a9988da 0x168c5274a9b89f2)))) (q (q (q (w 0x2a7608b8a70949f 0x2a7e28084ff0779 0x149a550c3610765 0x17843244a7d94fa) (w 0x2a961b0863e9547 0x18fc26c8585064d 0x59c2944aa78226 0x2aae2f186489553)) (q (w 0xa4103831b03dd 0x18e2556c4d90b26 0x18fa557c6210692 0x26da556c3cd155a) (w 0x188432349b7881e 0x2ace2ef86489563 0xb8a55ac54f0ca5 0xe0c55bc38701b6))) (q (q (w 0x2aee2f3856a9573 0x135a55ec2d70651 0x18ec19384a30b0a 0x2afe1aa81130c7e) (w 0xef2560c45f09ad 0xd4c31f4ac39566 0x28d2563c5a5158b 0x13142c74a3588ca)) (q (w 0x2b2e3ac877a9593 0x27f2566c4850c11 0x17b43294acf918a 0x2b4e07a81a495a3) (w 0x2b5621c84310a4d 0x2a6c56a854313f9 0x181256bc47f0a9e 0x2d256cc61905a6))))) (q (q (q (q (w 0x28843014adb80e2 0x8442d74a218c02 0xa7434e86c095bb 0xee430f895c853b) (w 0x17dc17686128d83 0x17843224adf8be2 0x2b8e4a183bc95c3 0x2b960d381510f01)) (q (w 0x192a573c5410a55 0x1da42ac4ae98dce 0x2bae1dc854c8ed3 0x2bb62ce81cd0ae9) (w 0x6a2577c14d034d 0x6c41d74af1820a 0x2bd61a783ae95e7 0x227a57bc42f129d))) (q (q (w 0x2be61d783b10556 0x2bee241811509a9 0x140e1db83bb0a05 0x18b257ec1051055) (w 0xf942b9485790ae 0x2aa62428aa895ff 0x662580c49f0915 0x2172581c0e3035a)) (q (w 0x18fa582c58f07f2 0x2c262d28b0786c6 0x191a585c3bb0bc9 0x11a425d4b0d8c2a) (w 0x2c4623484b8961f 0x20f2589c8830709 0x18ea41ec0f708d2 0x18843224b158c42)))) (q (q (q (w 0x2c6607a899e962f 0xdf258dc61d0c8d 0xd7c31f4b1d8ce6 0x2c861318644963f) (w 0x1da591c2910759 0x55c2884b258866 0x2ca62b3885c964f 0x36601480d90015)) (q (w 0xbc2595c23b070d 0x7fc12a84270936 0x1f6a0c1c1830302 0x1ccc2ad42558682) (w 0x109e1df88dc85e3 0x213a24dc4f10fb5 0x57433448dd89d2 0xa543314b2d82b2))) (q (q (w 0x57c3334b2f8526 0xcec1d14b3182b6 0xa540df433b871a 0x114c3c44b338526) (w 0x2cde0b68386966b 0x2ce6254849f0c01 0xe1a59dc0970519 0x1c4c50e4b3d847a)) (q (w 0xa3432e828e8e27 0x23ae07b88ea8cbb 0x287a59fc1df0b21 0xb4c1c14a1f893e) (w 0x174c21884169683 0xeca5a2c5d91687 0xeba5a3c2ad06ba 0xaac1d84b4986ae)))))))) (q (q (q (q (q (q (q (w 0x2d3616e83849697 0x67a5a7c65910e5 0x6a5a8c19b019e 0x6e05f821707fa) (w 0xa225a9c2630c91 0x36c1c14b5583be 0x1cac2ac4b57870e 0x2d6e0aa81a696b3)) (q (w 0x165a5aec8c50a51 0x72413a4b5f8392 0x18f6305863c96c3 0xb8a5b0c6bd16c1) (w 0x10dc3244b6385f6 0x134c06c84d896cb 0x2da6253852896cf 0xef2337c66f0af1))) (q (q (w 0x1af41394b6596ca 0x2da65b483bc96d7 0x136c26a83ed16b9 0x2dbe06b800a96db) (w 0x182430082fb05bd 0x2dce1f683d696e3 0x12045bac4db09aa 0x2de623f860896ef)) (q (w 0x11fc30082fb0c11 0x2df6126890e96f7 0x11fc5bd82df0c11 0x2da64c78b6896ff) (w 0x14ba5c0c1e9064d 0x82c0f74b83899e 0xf345c2c58f0b2e 0x2e261e683bc970f)))) (q (q (q (w 0x19145c5c4390a99 0xb0c2fa4b8d8c8e 0x2e4635e8270971f 0x19125c9c2c3061d) (w 0xfbc26c4b9585f6 0x24bc1724b9787f2 0x13540138b729733 0x9c2cb4b7389b6)) (q (w 0xf345b44b9b804a 0x13525b4c4db09aa 0xac2cb4b9d8a0e 0x191413185e4973f) (w 0x12842444ba1875a 0x2e962b685969747 0x11ee1de847b16b9 0x7c24a9c1c912a5))) (q (q (w 0x15842f94ba78b0a 0x26e630a89b89753 0x191a5d5c5df0c89 0x145c323491d923a) (w 0x24742e18653175b 0x288431c88950c8a 0x2eac1de8a9b07f2 0x1854301860101be)) (q (w 0x2b840e3491d9672 0x18ec4c182f71443 0x247630a8603123a 0x2eae2e984310bb1) (w 0x23e25d7c3c50891 0x54c3dc4bb18126 0x4144cf4bb38fce 0x20341e2844a976b))))) (q (q (q (q (w 0x24ee49d86a2976f 0x1ac24b0c5e912c1 0x71a5dcc22b0cce 0x7ca5ddc2a50542) (w 0x2ef614582870bd6 0x28e25dfc6510811 0x28e6145828900ae 0x8c45e0c38716ae)) (q (w 0x147c250848a9787 0x19142568624978b 0xca25e4c649178f 0x18aa5e5c1e7021e) (w 0x29a41ea47698ed2 0x2f3e2b38596979b 0x18125e8c61505c5 0x81c1444bd381ba))) (q (q (w 0x2f1c5514bd5841a 0xefc2cb4bc78bc2 0x2f66250848697af 0x179249fc93f0c49) (w 0x191c3228bdb8872 0x2f7e12f85e497bb 0x2f8614782350cb9 0x8d45f1c5e10ba5)) (q (w 0x8c41c34be58bd2 0x164c2f3856c97cf 0x17a43294be98b2a 0x2fb617b838297d7) (w 0x1e5a5f7c90d0c05 0x1e825f8c7bd09e2 0x194a5f9c80909e2 0xbdc1944bf58bd6)))) (q (q (q (w 0x2fe629b87ae97ef 0x11125fdc5eb16e9 0x101c2234bfd880e 0x30062418b7497ff) (w 0x2d12601c1e70651 0x179c2ca4c058bd2 0x30261718384980f 0xedc1dd848b1739)) (q (w 0x302e11b8386973b 0x2c3a604c90b1811 0x15843e947158e2a 0x303e12d8386981b) (w 0x24660a489190281 0x191c322823d17b5 0x304617e8bed17b7 0x21a2602c23d1809))) (q (q (w 0x8f42ec48698bd2 0x305611e8bd49827 0x2d3260bc35f0765 0xbf45ee4bd397a6) (w 0x304660883ae9833 0x46260dc51f17b1 0x2cea60ec4d513be 0xfd422c4c1f83ba)) (q (w 0xa41464437886e 0x308e3288c218046 0x3096193832116de 0x18e431d83f91405) (w 0x104c0b5852a984f 0xfa400880329853 0x116c1db845c87d3 0x117632c8a2288b7)))))) (q (q (q (q (q (w 0xbec3a4805d0709 0x97c13182888e93 0x1641234c2b8ca2 0x7045ea8c2d851a) (w 0x50a617c20d040e 0x1c242234c31807a 0x17c0b94c3390e6 0x30d632c899882e7)) (q (w 0xeb261bc44d1421 0x1d1c2dc4c3986be 0x144a61dc2250ef2 0x1c1eb4c3d880e) (w 0x16c261fc48b1496 0x18d631a821507f2 0x20da620c2250b71 0x164241bc3f907da))) (q (q (w 0x153c5b44c438b4a 0x2296452827496d3 0x2e40d8805300f1 0x31161db83f1017a) (w 0xc82623ca450c99 0x214c3274c49869e 0x139c3cc48538ac2 0xd3c31f4c4b8fb6)) (q (w 0x138c27287aa989b 0x3146278879e989f 0x314e152834b0765 0x17f462ac0df05c9) (w 0x117c3044c5785f6 0x313c62887fe98b3 0x314617d8320989f 0x2782476c5eb11d9)))) (q (q (q (w 0xeb262dc4d307de 0x1641444c5d8542 0xc8406b82e480b3 0x17943264c5f864e) (w 0xdc088814898c3 0x222e11f888a98c7 0x1da02cc0590519 0x19240288c65887a)) (q (w 0xa32633c199033e 0x18fa634c2110416 0xe12635c4d307de 0x18fc6274c6d85a2) (w 0x77c0e34c6f89ba 0x8ec5b74c718ad2 0xeba639c385070e 0x188c1de4c7586c2))) (q (q (w 0xaac15681c68c47 0x31e6072814a98ef 0x31ee37d80870cd1 0x31e654f835b18f1) (w 0x2f1250fc4c3143d 0x1545924bc581ba 0x207e2a7881e964b 0x2d2246bc5e911ad)) (q (w 0x6cc5a34b49835e 0xfa60fd83e8968f 0x2d5263ec1af18e9 0x45c6014b558bd6) (w 0x2fee3288bfa9807 0x222a63fc1c5178d 0x19641d1488b8bd2 0x31ae27c8c6a9903))))) (q (q (q (q (w 0x2efa608c1c51821 0x13d455f4bbf8bd2 0x26c002809c957f 0x474003811e8137) (w 0x47616e8bd2813b 0x2c208fc5431565 0x179c52840b18362 0x2ca62f38b2894a3)) (q (w 0xeb25e9c3910ee9 0x8c520436b86d6 0x1f064da87c09483 0xec2641c1e71529) (w 0x14c42944c858552 0x32262b08574990f 0xeb2645c72f0ab1 0x114c3c24c8d868a))) (q (q (w 0x16412f8246991f 0xf142bb4c918512 0xb9400381f09927 0x325e1eb84d8992b) (w 0x18e264cc023064d 0x18546134c9b8c2a 0x309e0f48c26993b 0x29a42d84c9f864e)) (q (w 0x17ec3214ca18b22 0x329616683209947 0xc8a653c0e5033d 0x71a654c63905f6) (w 0x2f342cb4cab854a 0x32b62038514979b 0x1352657c4070b79 0x3540ba4cb18946)))) (q (q (q (w 0x32d60c381b49967 0x141265bc43d00f1 0x1cc41c24cb9898e 0x32ee0e288fd0e63) (w 0x16f265ec1130645 0x97c1c147218e42 0xa1c18b8382997f 0x71a661c0571983)) (q (w 0x9e41d64cc58596 0x1b8a664c8fd198f 0xa941d646e38d42 0x5d2666c35f1997) (w 0x333e5ab838700be 0x334611e85e91781 0x277a669c47f0c01 0x53c3344cd588fe))) (q (q (w 0x3cc3344cd782a2 0x336e0b6852a99b3 0x175a66ec717097d 0x331255dc5d51576) (w 0xc8a66fc2ab055a 0x338616c8a8d0052 0xa40f08cc50645 0x30660e28c1899c7)) (q (w 0x33963738bc50c8d 0x135426d83ed129d 0x8e44378c7e99cf 0xbf45ef864499d3) (w 0x8542d88369076e 0x33b628f848699d7 0x2f745e48b0b0c49 0x24341e885949617))))))) (q (q (q (q (q (q (w 0x14846674cef8ad2 0x187c253863a99e3 0x32660128c9899e7 0xfd61fa83f30c7d) (w 0xe0a67ac1e7051d 0x17a42ec4cf785ae 0x33ee1318bc899f3 0x4541914cfd9616)) (q (w 0x34060f4832099ff 0x3312643c45f190d 0x340e191832703c6 0x2f32682c2cb1615) (w 0x8141d64d0783c6 0x4cc263811a9a13 0x8441028c4d064e 0xe1454883af198a))) (q (q (w 0x34360b78a389a17 0x71a687c2c30621 0x912688c34906a6 0x344e12f85eb0b86) (w 0x112a68ac54f07a9 0x252a68bc8730e12 0x18ea68cc05d00c2 0x2b2c2fa4d1b86ca)) (q (w 0xd440ed83269597 0x347e04188669a3b 0x1eca690c23116ad 0x69c43e8d2382a6) (w 0x17cc3ab82709a4b 0x348e0b08d228eaf 0xc3a693c6310c8d 0x15840e88c41126a)))) (q (q (q (w 0x124c3a149358586 0xf7c10185a10842 0x15e42de85f70be6 0x89449a82710aea) (w 0x24cc42888b10ac2 0xc3c36589150d9e 0x1e7a367c1d10586 0x28423a1c10501ea)) (q (w 0x1954425479f8caa 0x34a60aa87ae926b 0x34ae3cd80f70fbd 0x1d0c3cc80f70f9d) (w 0x74407a87a28e87 0x34b65ff87d48f9f 0x34be139887710f9 0x2e4a698c8d304e5))) (q (q (w 0x10042dd4d3383a2 0x2e4435145bb8bb6 0x1f6c0e888109723 0x153c23f8b6c9a6b) (w 0xfac1f9881e9a6f 0x34ee049844a9a73 0x4141894d3d878a 0x35060a98ad29a7f)) (q (w 0x25b26a1c205051d 0x18a444285750c16 0x25b6419866d0e72 0x21ba5f1c23917c5) (w 0xccc1d14d458472 0xb0616083149a8f 0x352608681110015 0x2a58fc5a5163d))))) (q (q (q (q (w 0xc8c0148749105a 0x1d2617d82fd0642 0x6a26a5c09311e9 0x24c0d34d4d8126) (w 0x2e3e2348b8e9a9f 0x111c1e284071015 0x25143fa4d518892 0x1f540e8880a928b)) (q (w 0xaba6a9c2751102 0xcd451142af841a 0xe0c18b82889aab 0x356616c86049aaf) (w 0x30aa4aac1c512a9 0x7741464d5b83d2 0x58404081a69abb 0x35861a08c809abf))) (q (q (w 0x16414680971105 0x359620985d89ac7 0xc9a4e1c4ed1385 0x317a6b3c1ed021e) (w 0x5c0eb4d698bde 0x16446348ca09ad7 0x35be209800a9adb 0xa2a6b8ca690779)) (q (w 0x35d64918d73847e 0x23ca4f1c14d13c5 0x24cc2dc48f3812a 0x35e65cd8bcc9aef) (w 0x310a6bdc15d0cb5 0x2c743514c4383be 0x276418389bc963b 0x35fe10281f29afb)))) (q (q (q (w 0xec26c0c07b0519 0x30b45aa4d83835e 0x361e5a48bba9b0b 0x22ac0d54d899b06) (w 0x18641ac863a9157 0x3636080865a9b17 0x2f4a6c7c2610329 0x1c7c4cb4bd38cb2)) (q (w 0x1ba44108ad29b23 0x365662788469b27 0x2c9a6cbc3731375 0x19643ba4d998a6e) (w 0x184e24986129b37 0x662543c60b150d 0xa445114d9d81c6 0x368616189d89b3f))) (q (q (w 0x2346d1c1010351 0x19c40ac815d0cb6 0x1dd45a78d7d165e 0xcb43b54d7d8ed6) (w 0xf7c2d04d7d9afa 0x6a22d0c5750af2 0x68418a4da58612 0x5646bd4da784ee)) (q (w 0x22ae455837e9af7 0x36326d4cd7b0cc5 0x72c4b34d8d81f6 0x73e10e8223039e) (w 0xeba2aac4ed0aa9 0x89449d4dab86b2 0x36b632c876a9277 0x184e2f986130bed)))))) (q (q (q (q (q (w 0x17726d7c5671239 0x36c62de85b90842 0x281a6d9cb2304e9 0x36d62af8c410bb6) (w 0x199a6dbc8c50c8d 0x9c26dcc08d010e 0x37c16f4dbb843a 0x19a43a885dc9b7b)) (q (w 0x159c30d8d709b7f 0x21dc1394d718bce 0x370e2b38bcc9b83 0x13ca6e2c4071409) (w 0x17521dac3b50e36 0x2dba38dc25b04c6 0x2e0419080591842 0xbf43224dc783d2))) (q (q (w 0x309602c8c249b93 0x367a6e5c5610bed 0x2a6cfc6590656 0xfe456e4dcd8216) (w 0x291256ec84d1936 0x213464d8b0d07f2 0x284e50986489b9f 0x18842d783f90c75)) (q (w 0x18845ee4dd1955e 0x8544fa4dd3838a 0x375601e814693eb 0x35c26ebc1c90aed) (w 0x12643084d718bbe 0x177224cc6290c5a 0x3940cc4611948e 0x168c280863e948f)))) (q (q (q (w 0x1d1c2de4dd986aa 0x37762b08ddb8ef2 0x35ea6efc0931101 0x9dc0d388f9002e) (w 0x22c443986710126 0x24c43e4de18c9e 0x2b3616d8acc9bc7 0x317a39dc4070e75)) (q (w 0x188462f4de583b6 0x9d40e48c5e9bcf 0x187c2e08a7c9bd3 0x37b6330867a9bd7) (w 0x51a6f7c3350f59 0x31940ce4df1803e 0x210e421855c98cb 0x29e26f9c1e71849))) (q (q (w 0x9740ce4a798476 0x198434581629beb 0x19860498af082c7 0x86c0d4887704ed) (w 0xc8c1c581c901de 0x97c1c3468b8642 0xf14429881690ef 0x9bc14687c69bef)) (q (w 0x9be148807b0392 0x1f1c11e80830f21 0x13745ac4df98126 0x2dae5b586a296b3) (w 0x270608289c113d1 0xe6a6facdf5070d 0xcb4331439b8dc6 0x22404781628dc7))))) (q (q (q (q (w 0x37ee2d4863e82c7 0xf042708451134d 0x269e5d887c68783 0x1aca6fec4530f25) (w 0x37e657889e91bf2 0x1122607cc0f0759 0x212c47c8709096e 0x5544c54dff90e6)) (q (w 0x3806271881a9317 0x16942ca4e038ab2 0x381e0c383849c0b 0x18e425383f90a09) (w 0xa8c1454e098c76 0x2ed2706c2311c17 0x9543cc4e0f8126 0x25243ce4255923e))) (q (q (w 0x3dc6a64949923e 0xa9c0ed828c9c23 0x76c4f6828c9c27 0x2ac458682e29c2b) (w 0x18ea70bc165030e 0x1da70cc62106b6 0x38c122819d0bbe 0x1924171825f0012)) (q (w 0x35c0a34077961a 0x213430f82e3105e 0x386401d83631306 0x387630a8b8c9c37) (w 0x71a70fc4910a79 0x262270dce191c36 0xef23b7c76f0a6e 0xd8c0a349898b52)))) (q (q (q (w 0x12d42884e218076 0x260c0e34e238e46 0x23440054e258c2a 0x74445f4e279432) (w 0x38a61028a92917f 0x10740438d8d0cc9 0x14442898b5b091e 0x266446f83e310c2)) (q (w 0x26f43bc8a110d46 0x31ea715c1550a6e 0x11bc247841d011a 0x2184288851316b6) (w 0x1a8c4cc88df07c6 0x55429b87791422 0x42432f868298f7 0x1a0e4e781c68213))) (q (q (w 0x38b61a88347038d 0x26644398e231379 0x1d263a486449c47 0x262a717ce2d0645) (w 0x1dc1c2498b8a6e 0x151c0b68ab100ef 0x2c32718c1b9166e 0x38ce4268501118a)) (q (w 0x97c323851b070d 0x386c09f8e329c6b 0x38ce0d686151c6a 0x2ada71bc1051761) (w 0x2d5a55bc1c504be 0xb8c71cc009048a 0x38ee55b8bdd0c42 0x38ea71eca9f1c35))))))))) (q (q (q (q (q (q (q (q (w 0x177c71e4e339c66 0x15440d68e330bc2 0x30dc05c4e338966 0x231412d825d007a) (w 0x30de32483870a62 0x2314296840f1c71 0x30dc70d8501153e 0x240b780df013e)) (q (w 0x2c5c50382e3000e 0x154471881ad1c66 0x1cc41c14c378966 0x38ce71b87d68e63) (w 0x2e271cccbf0e61 0x22f401184370422 0xd8c01d8e210c7e 0x71c30f80ed153e))) (q (q (w 0x5bc65b8ab10c8e 0x15441c288d10a36 0x38e42ef8cbf0966 0x12cc2a88e31035a) (w 0x146c1c24437986e 0x30dc21b88bd8c92 0x1f3221bc4b30aa2 0x37f44254c379c6e)) (q (w 0x38e66fe8a10996f 0x1542698cd310ab5 0x19643fa4e3b8966 0x91221bc4371c7b) (w 0x21dc29680610b92 0x191c1c286490dce 0x1b9e59b854702da 0x1f5a330c6610fb5)))) (q (q (q (w 0x19842718847066a 0x1daa71fc6a310c2 0x249c71f4e41866a 0xcd47074e3f8a36) (w 0x38fc1c282b70fae 0x24c44cc4e0f9036 0x19c45a74931908e 0x1bea721c1a71c7f)) (q (w 0x2184227853915ca 0x3916351884b1332 0x1f1c61b8e0f0f8d 0x10de21b88e71c76) (w 0x172603085c914b9 0x2c3432489370a5a 0x2cdc2a3816d0c8e 0x5340498e4294bb))) (q (q (w 0x2a707c877186f 0x146c0b88ab10d06 0x14b2341c35511fe 0x17945ee8543126e) (w 0x273c005824100c2 0xe1416c82cb038e 0xd5447f8683070e 0x1a0e3e384b31c1e)) (q (w 0x3314087823716dd 0x18fc01e85a9028e 0x3b41aa8a9f077a 0x146c2a184ad070e) (w 0x29743248645117a 0x2c5c259835511fe 0x6e43fa86838d06 0x10dc1aa88ff14ba))))) (q (q (q (q (w 0x2f22707c4b30aa2 0xe140e382d910ee 0x39261a883471c8f 0x2c01a8c990171) (w 0x21bc31283b908b2 0x97c13285e304c6 0x192432388ff038a 0xc9c671800a9c97)) (q (w 0x338c07789bc99c7 0x53428d81711c96 0x9040054ce391fe 0x21dc4e78e4b9616) (w 0xb641658bc91c8e 0x23fc6718387070a 0x1a2e049868a99c7 0x37de40e8df71021))) (q (q (w 0x1b9c0dc88e719c5 0x10de21b8e3b1c1e 0x24c2671c0ef1761 0x239c40d8e3b89c6) (w 0x383c21b8e4d8656 0x383e0e08e46886f 0xb8c727c5fb0bb1 0x19441c18b57199e)) (q (w 0x394e258882e9ca3 0x1f1c6fe89451a61 0x1ee40aa88049a63 0x24046d282749cab) (w 0xa6437786bd10c2 0x395e1eb84d69b4b 0x1ccc1c3886115dd 0x37f4698855b0436)))) (q (q (q (w 0xe5c22788dc9a63 0x38c671885509cb3 0xbc62298da505e1 0x34c272dc24d0735) (w 0xed2698c7c70126 0x157420f849707ba 0x1c2c39984470892 0xe1a1dac4531b4a)) (q (w 0x262444c407780ee 0x1cc40e385df06c6 0x187c03b8e17197e 0x34c429886470c92) (w 0x38c427e8e190372 0xa646aa881a80ef 0xcf472d49898f26 0x24041d28273067e))) (q (q (w 0x1f5a70bc6ef0d7a 0x143461949899312 0x114c3518861034e 0x34c44c487ef0f1a) (w 0x1f1c0dc80930dce 0x1ba203bce3d00ee 0x394432246758cea 0x38824c4c5e10472)) (q (w 0x5d40e3810d019e 0x153c70d88d1070a 0x3642619c4fd1c32 0x204c04981a70a6e) (w 0x34c63dc8e55100a 0x14dc6c8cd9116b5 0x30cc4c48d309c37 0x30ce27e8e190a9e)))))) (q (q (q (q (q (w 0x1ee44028c7b1031 0x6b461987fc9c63 0x19d633a83a69867 0x394629d85390df5) (w 0x270c2ad8e590ab1 0x1cac14982950746 0xcd441086750dd2 0x201440d81a70a6e)) (q (w 0x24c3dc87d71caa 0x1fba72cc7c70a9e 0x39643e687b11c56 0x1ff43e3854f11ce) (w 0x1f1c03b81ad1866 0x37c40f84077886e 0x82c27e8abf01ce 0xd5444c8113064e))) (q (q (w 0x37c6298855a9867 0x23fc0dc8a5d0aa1 0x16142d74e2b86aa 0x122c444c4d71112) (w 0xb64193820b1866 0x13f408988990372 0x23fc715854f197a 0x1ff2619c07706aa)) (q (w 0x122c26b4437886e 0x7c455f85858b0a 0x82c7298147006a 0x226416c863b064e) (w 0x153c65e84fd0226 0x23fc61981ad086e 0xc9a03bc07706aa 0xa6470b4abf96c2)))) (q (q (q (w 0xefc50a4b618d46 0x86c00b8276942b 0x3140af83870cd2 0x113c0d386fb029a) (w 0x1af443084e909da 0x1a8c4cc879f11f2 0x2012619c8050126 0x6468b4e178a9e)) (q (w 0x57c28686fb0cd2 0x1cbc0d389c3018a 0x1a8c43988f910c2 0x30cc70b85350a66) (w 0x1f1c40d854f0126 0x38ae6628e2e9867 0x10dc03b88e71865 0x10de0b08e2280ef))) (q (q (w 0x24c71b8b351bfd 0x1f1c3fe8c338cb2 0x7444528bae9c47 0x24c0a98e42914b) (w 0x1f1c3f38e370f5a 0x1ff47118659035a 0x2afa711c7f500ee 0x2afe47c86a301de)) (q (w 0x1e0472284df0df5 0x544228844f0ce2 0x24c3e08dff10e6 0xadc4ec41518f8e) (w 0x39160498abe8f83 0x388c3e38355128e 0x24c5d98e429cb3 0x1f1c72c81ad1c87))))) (q (q (q (q (w 0x78c62f4e5980ee 0x211c1958abe9cb7 0x39761128b1c957f 0x397e3ca84531bfd) (w 0x182c72f84e3157d 0x2afe2a380930c8e 0x2cba72fc3a11261 0x398e0d38e619af6)) (q (w 0x1dac0818861067a 0x397c732cbb10d46 0x2afc14c879509c6 0x15443fe81b90126) (w 0x1f1c7118e590fce 0xdd45b54abf80ee 0x24c5b5ce3f034e 0x38ec3de4e678eea))) (q (q (w 0xdea71dc3910742 0x1ba41d186d705d2 0x69c34988210db2 0x24c73287bd02a6) (w 0x399c14982951c76 0x48c3f38abf035a 0xc0c03b87fd0f8e 0x6fa174ce591c46)) (q (w 0x1bc419e833f071e 0x1fd432c82e88daf 0xed61da82f085d3 0x2afe31386590246) (w 0x9d426b8a150d75 0xc8c31d81c918ae 0x1f2c0898355064e 0xa6425984fd157e)))) (q (q (q (w 0x2d843f54a1588a6 0x5f4049878b142a 0xed250ac6590372 0x48c3eb86270cb2) (w 0x1e3c71f8de2876b 0x153c25983b5157f 0x82c44443b58126 0x226431d832718ae)) (q (w 0xed40898355197a 0x14f21dac7c709fa 0x287420f888989d2 0x1c2c39984471386) (w 0x20243e882f11b4a 0x19ea178c4530cb2 0x10ac03283e90cf2 0x2a405382750ab6))) (q (q (w 0x87433e88b10e56 0x26bc34b88210446 0xbc40b08de31a5e 0x2afc32c829908a6) (w 0xc9a178c0930a9e 0x9d448081c90656 0x1a5c41088b10dd2 0x2874215888887d3)) (q (w 0x19e605389c30ab6 0x1a5c410867d0e56 0x19e233dc4530cb2 0x114c32c867f0e5e) (w 0x22261ba82728cf3 0x19e437686bb074a 0x1964404867b034e 0xfa46f146798532))))))) (q (q (q (q (q (q (w 0x2afc32c82990cf2 0x28541da82f10226 0x1f1c049854f0246 0xba40dc817d00ee) (w 0x24c71f8d248533 0x153c03b87c70fce 0x1fd414c81ad05d2 0xa6665f81c680ef)) (q (w 0xba614c8ab7038d 0x3872178ca4d0c75 0x144a1dac84d09fe 0x1de450888df083a) (w 0x367452e43e98a6a 0x66a27fc16d0a8e 0x1c0ba467980e2 0x12ac417467b800a))) (q (q (w 0xe12480c1490282 0x9740ca4a15998a 0x13fc3734a4d870e 0x2a27fc55100ee) (w 0x6a4062810314c2 0x1aec36a8671034e 0x216413982ef0686 0xc0c04986590cea)) (q (w 0x1f1c32c8e328687 0xbec0e346758ffa 0xc9c00f89008dab 0x2a373c10f1432) (w 0x302c005485982e2 0x7d44a383429203 0x23fc31387c70246 0x23fc480434386aa)))) (q (q (q (w 0xe1c10d83429203 0x1f1c3458901198a 0x23fc2a8885906aa 0x13fc33a83550dce) (w 0x19d42a8868300ee 0x5c4373800a8687 0x1a0e03b8e4d02de 0x1b9c47f8e4b070d)) (q (w 0x1a2c1658e0f05b2 0xd0c3418e490f8e 0x19d427f855100ee 0x1c0bd43438ffa) (w 0x188c31d44ff800a 0x188e63c8a9f007a 0x30c233ac1610f95 0x2d442a58a45153e))) (q (q (w 0x191a341c07101c6 0xd6c31086230a96 0xef42d481c68c47 0x18fc31d861f0d17) (w 0x1f1a480ca9f0dcf 0x1cc0cd4a5d986e 0x19e4311890114c3 0x71a480c5510a8e)) (q (w 0x297433c890106c6 0x15442a38c330c46 0x24063fe87c700ee 0x52252ec0e50281) (w 0x37641fe89e5063a 0x18fc31d861f077a 0x2aaa55fc355153e 0x2afc62f4b618a96))))) (q (q (q (q (w 0x7140e08b611b9e 0x38643734abf86aa 0x317a373c355153e 0x30c631f884d0416) (w 0x71a619c0e518cd 0x82c64d4c319862 0x4bc191832705ca 0x273c005806f032e)) (q (w 0x152c1aa8c31038e 0xc9c10481409863 0x30c4071810b038e 0x71c00f8a5c9863) (w 0x297608789cf064e 0x30de0b581670015 0x30ca618c3551861 0x297461b8c310c46))) (q (q (w 0x151c1aa8abf0dce 0xd0c03b89010aa2 0x188e1a187c71c86 0x2ec2373c26d1639) (w 0x196473349018cb2 0x19645b54a5d8f8e 0x138c32c8e5e957f 0x24c32c8e6496d7)) (q (w 0x1f9c40d8a5d16d6 0x1f1c1a187fd0c46 0x19c435e886c8687 0x24c32c8b4f0d46) (w 0x385c1a146238f8e 0x225c3418bd094bb 0x395470c8b09038e 0x422341c945101a)))) (q (q (q (w 0x9dc00b868303a2 0x48c1c383850436 0x3bc27e854f0966 0x69c0af815b029a) (w 0x1a8c47c86710d7a 0x1f1c0498659169e 0x1dc1a1862314ba 0xc3c48482768d07)) (q (w 0x12c42c281f09213 0x514105801f05b2 0x23fc44c863b0292 0x44c1aa83270646) (w 0x153c03b84fd0d06 0x422258c81b0686 0xbd41cd4585802e 0x1cfa341c6590c52))) (q (q (w 0x744341859f1b1a 0x57c1c3821b04ee 0x2d6c0d389c3029a 0x19c439786bd0ece) (w 0x24045a786a3108a 0xe84049836f0cb2 0x29743118293052a 0x188e3eb84b10f8e)) (q (w 0x1612341c6591c81 0x69c13a815f02b6 0x227437488211076 0x1ae413b4585874a) (w 0xe1c00b821b0d73 0x69c0d4814d1662 0x196419e8b331c7e 0x24c2c2876b0126)))))) (q (q (q (q (q (w 0x188c34181230cb2 0xd0c25984b114ba 0xd4472345858f8e 0xb2c13b81c9064e) (w 0x5341c383850436 0x1a8c33886bd034e 0x189c0498659169e 0x12c42c287c70226)) (q (w 0xb6471744b18686 0x19c40808e628b0b 0x19645a78bb1157e 0x1f843e3838d0126) (w 0x19643e38d7d0a9e 0x153c3e8854f0fc2 0x7c5d384d68c47 0xc9c0a48c570416))) (q (q (w 0xd5444c8cbd0c76 0x202427e86230226 0x378c3f346238a9e 0x188c341cb4f0ce2) (w 0x1f1c03b83430962 0xd1c1678cbc80ef 0x69c1ba8de08c47 0x2d3c55f8671165e)) (q (w 0xdd61c680930cb2 0x112c224841d0819 0x35ec0ae82250032 0x2cbc0d387011bc2) (w 0x1dd419e86710e12 0x19643b58bb1169e 0x153c3f083750126 0xd0c25880770d06)))) (q (q (q (w 0x1adc18a40778f8e 0x178420b85d48687 0x153c3288b610472 0x854103859086eb) (w 0x19446bc44b18ca2 0x1ade71a8bdc8d07 0x2da380c6511689 0x2e545e4443b8876)) (q (w 0x16166a28584913b 0x14422aac4510aa9 0x3552480c513146a 0x186431d46598cb2) (w 0x124333461986b6 0x29766f787bc946b 0x32ba55fc5470c91 0x11444254b31844a))) (q (q (w 0x37c44a4b3389c2 0x180a5a2c6010c06 0xe0a5b0c6011b7a 0x19445f14a6f94de) (w 0x173c2e28a6e96d7 0x1de03b87f48b9f 0x2eaa5cac45f0a59 0x7245eb4ba793ae)) (q (w 0x118e23186f297a3 0x102c202845103a6 0x2ebc54c88530972 0x1c1c1e284e31a7a) (w 0x74e3bd88b50c9e 0x1922205c5fb0c71 0x8944ff4bd78a32 0x30c629b87b093ff))))) (q (q (q (q (w 0x269a619c4e31269 0x14dc4cb4c3781de 0x8943908a049a5f 0x35562a686488e43) (w 0x71c1db82631352 0x38641d682110b5e 0x154444c84fd0d82 0x96c0e34d798a12)) (q (w 0x369669a8df69afb 0x24c6a98c7b0f5d 0x31ee5a483ad0522 0x71a6f0c2c313fd) (w 0x74448b4def98f6 0x1f6440788150126 0x22fc3f147e98fd2 0x37f40498d2d1aa6))) (q (q (w 0x37ba407c291055a 0x31ec1d6880f19f6 0x1c1c35186bd0fd2 0x2bbc1c3480f8c9e) (w 0xa44049886c98f7 0x1af4407886d875a 0x1dc6bc86a310c2 0x37f46ff480f8f8e)) (q (w 0xebc6bcc1b30126 0x37be3e380770ffa 0x86c2988ab11571 0x24c6fe82731422) (w 0xeb41d782910366 0x32226fbc6a30d7a 0x20042cc8dff83a2 0x153c44c88030fa2)))) (q (q (q (w 0x1af46fb8def0fd2 0x1dc3bd86a30e72 0x2cd26f7c80f0f8e 0x138c4258b3595e2) (w 0x24c35188611b4a 0x153c69287e09b4b 0x6cc0498da50ffa 0x1a8c43083af035e)) (q (w 0x1a8c35e886110da 0x203c3e380771bde 0x21b62a787fc901f 0x24c6fe8d31114a) (w 0x31f41d782910366 0x23ec3eb880d075a 0x203e40787c700ee 0x1f943ea8d331015))) (q (q (w 0x101c11385bc9a67 0xaec3f580190b3a 0x2e4c1898575058a 0x19b40e88853061e) (w 0x1de43a3877b0e72 0x2cc43e540198ac2 0x1de43a385610032 0x1f8c6f087d28033)) (q (w 0x19b43f48d330032 0x1af43bc86d90ef6 0x41443640198d46 0x2e4c18987e110db) (w 0x74c3fe4b3183a2 0x1f443ed80930a9e 0x21b468741d39662 0x74c3f187d31002)))))))) (q (q (q (q (q (q (q (w 0x1af400c87e91a66 0x663bd86a30cda 0x1faa0e9c2e91791 0x195440b881d0d9e) (w 0x74c00c88e911e2 0xcac1b0835d06ae 0x663e38077101e 0x1a8c4308de30fc9)) (q (w 0x153c71b87fc83a7 0x1f540e9880305d3 0xd7467d81c683a7 0x6bc4d483b106c2) (w 0x37843d747e99692 0x1f1c03b87e91a5e 0x74c3bc88df0db2 0x34bc3d6480f8f8e))) (q (q (w 0x1de446f880f0fd2 0x203e03b87c703a6 0x71c3f085471159 0xd7414880931102) (w 0x2d240d783af0762 0xeb41488dde903b 0x153c0a887fc90db 0x32820a8c7af0fc2)) (q (w 0xd841ae8b930392 0x20740a8886d0656 0x74c00c856d0ca2 0x1dec336880f00ee) (w 0x21b63e386a30d7a 0x1eb4474c153034d 0x21b43e58093103a 0x1af4407807703a6)))) (q (q (q (w 0x74e3e386a310c2 0xebc1b0835719f9 0xd846fb480f8762 0x9cc44f8b22903b) (w 0xe1410d889d156e 0x218440e8aef070e 0x1dc04986a30d7a 0x2ae20e9c1d30f8e)) (q (w 0xebc1ae83571afa 0x1eea40ec1af0762 0x237c03b87e91a5e 0x201a3ddc779102a) (w 0x74c3ec87bb05d2 0x2d7c13b41d38f8e 0x1f1c3f48d3085d3 0x22aa3ddc50900ee))) (q (q (w 0x1ff408289a91766 0x153c04982250586 0xd843eb88050fce 0x1eec40987c711f6) (w 0x1eee40c807703a6 0x4143668bd111e9 0x37f4148854f0ffa 0xd841d687d71a62)) (q (w 0x6cc47d80930ca2 0x20740e987c7101e 0x1dc2b680190f76 0x2d840e185ae8033) (w 0x213430a8c9b0a02 0x138c42341d386c2 0x1f946af87908b5f 0x111c70d8c8e8f23))))) (q (q (q (q (w 0x1eee3c88093080e 0x1f943db809311d1 0x1f840498d248fb3 0x138c59a89348fd3) (w 0x1fa42a787fd0cc2 0x198604986a310c2 0xa443f380931aa5 0x1a8c35e81af0762)) (q (w 0x34bc3dc48078f8e 0x2d12407c77911be 0xecc271832b1282 0x354c13b82911a6a) (w 0x1f1c0a882250126 0x1af442287670ad2 0x153c3fe8d790d46 0x201c3ec880f0fd2))) (q (q (w 0x15a40e986a310c2 0x23ec03b87c70032 0x6403b856903a6 0x218438387ba82a3) (w 0x74e351864f0cc2 0x198629b88a716b5 0x74c1b088b71099 0x74e0d781b31bfa)) (q (w 0xaac3ddc5311c71 0xd741ab81c7115a 0x640e983af0762 0x23ea0e9c0770f8e) (w 0x22c417447d998ea 0x69c4728697077e 0x1f243ca845302a6 0x195432887eb0f7a)))) (q (q (q (w 0x2f72174c7c70126 0x18545b08807838a 0x1842174c81305d2 0xe4c1ca8405052e) (w 0xdf462085bd04e6 0x1a5c36c87471162 0x1e540a981a70d26 0x24c3f587bd0f92)) (q (w 0x150c58642978f8e 0xd844268a9f1a62 0x6cc174855f052e 0x195440987d9035e) (w 0x1f1c03b815103a6 0x30f440041518032 0x1f420e9c30f03a2 0x237c40981d3187a))) (q (q (w 0x74e3bd87790cda 0x7bc1fe80290285 0x2a4c65086350b62 0x62c15b85fb03a6) (w 0xe0c322814d0a36 0x96c13183870a62 0xd741ab889f115a 0xebc1d8832b06c2)) (q (w 0x51a0c5c7c70ca2 0x83c42584dd19c6 0x1cc45ee82b11ca6 0xeb46fe87c7035e) (w 0x640a8818b0366 0x98c50941d380ee 0x62c0d98dfd03a6 0x54403b83ad0032)))))) (q (q (q (q (q (w 0x281c35b83b483a7 0x21c450842978c2a 0x16bc3fd42e99bfa 0x191c69a81d10c16) (w 0x1af429888c71212 0x1a8c508884b0cda 0xa6445e43b58ef6 0xba42a783b487fb)) (q (w 0x135a174cdfd0126 0x112454983bf0bf2 0x1cac1db87050b62 0x14c430d855b0a9a) (w 0xed632886490c8a 0x191c26b8531084d 0x7bc65085fb0bfe 0xed414c88770cf6))) (q (q (w 0x19121dac5510ca2 0x234c13b44059c6a 0x99c298821b0ab6 0x18a440d44278c92) (w 0x21dc0a688630eda 0xedc0028075084e 0x16642d881c903de 0x182c2fd8a931942)) (q (w 0xba41da83fd080a 0xea409f8131113e 0xcac1b0835d06ae 0x6cc0498dfd03a6) (w 0x1f1c328818b035e 0x62e03b81510032 0xa5a0e9c1b30761 0x62c47d836118fa)))) (q (q (q (w 0x6600c807702a2 0x204a0a8cb5b0fd1 0xac20c5c7e7044a 0x220214bc1c3038a) (w 0xa443f38bb3111e 0x26a40498813075a 0x1dc00c834d0f8e 0x5c46058d0a85d3)) (q (w 0x23fc713810f16de 0xb6467e43b5869a 0xeb447f8e27076a 0xed60898551069a) (w 0x1aec607867115dd 0x7241028275198a 0x24c1da8323064e 0xebc14881b3052e))) (q (q (w 0x641a687c7075a 0x1da00cc2e900ee 0xebc03b42e9875a 0x1f5c45f880c876b) (w 0x1c2422483bf180e 0x5443d743fd90e6 0xe4c34e41519a4a 0xcc0e7867706f6)) (q (w 0x93c00881fb07c2 0x29c054827504e6 0x1a5c36c867d1162 0x2ecc47281a70d26) (w 0x1f9c3eb87b90f26 0x6bc09182e90522 0x6cc6fe87c70126 0x1da008c077076a))))) (q (q (q (q (w 0x23ec71c40a983a6 0x71c2f086490a62 0xd841ab835d0032 0x2a605480770022) (w 0x73e322842f1249 0xea447d87bb1159 0xd5c0548c770562 0x1dc008836106ba)) (q (w 0x1c6c2928cce8023 0x6cc1588a830472 0x19444d483af075a 0x2a600880770032) (w 0x5b455c85cf0e01 0x227c54182390e36 0xd5c3288a7b1b06 0x1dc00c80110152))) (q (q (w 0x7ee1ab898883a7 0x2a0c0fd851b1545 0x6405481d3113e 0xff2054c01100ee) (w 0x226447d80931bfa 0x74e1d682910aa2 0x146c2928e4f0c8d 0x19441c38ab90706)) (q (w 0x1f5c6fc87fc83f7 0x86c13986bb0ce2 0x1f1c04985b303f6 0x70c2a783ad0522) (w 0xeb4108820503a6 0x44054835d168e 0x4603b80190f8e 0x2a61918a191b99)))) (q (q (q (w 0x98c38d81cf0c91 0x26a400c86510562 0xd341d683af0366 0x1c6a0e7c0770022) (w 0xac40e9c26317ae 0xebc1d681b3039e 0x441a680190ca2 0x3424193401980ee)) (q (w 0x1ff20e7c34d0226 0x1cac2ae81fb9c02 0x37f404981a91042 0x4cc55288fb0f8e) (w 0x844102832701de 0x2d1c0e783af075a 0x1dc008834d0032 0x663c888028023))) (q (q (w 0x1de0e2861d17b9 0x73e1c288d102e9 0x27ca127ce090c8d 0x317a174c6511592) (w 0xed60f185a51936 0xc8a1f0c0f70f55 0x337c1c288d11966 0xff61d683af036a)) (q (w 0x1e9c07b8bb31379 0xc8c4168e26880b 0x16c61d68cdf084f 0x6d42d884050ff9) (w 0x10161348011075e 0xf822d8c3c51019 0x4404988f91262 0x44627832b04d2))))))) (q (q (q (q (q (q (w 0x1ff4202834f04d2 0x33a42a78d3087c3 0xd2c1a283e1038e 0x1cac4388558880b) (w 0x24c0a885cf9042 0x10140a8c8290a9e 0x10161f082690022 0x9a400883fd02a1)) (q (w 0x54620283e10a9e 0x191c32284f51715 0xab40e386211436 0xebc1d681b50556) (w 0xf840a8834f0a9e 0x1ff20a8c2690022 0x206c323860b0b5e 0x37f21f0c5510a8e))) (q (q (w 0x33141fec8ad0362 0x157429886490532 0x69c410872b0ab2 0x20a4723814d0126) (w 0xd3c1a282690022 0x14c41fe42998696 0x2d2a1fec5590aba 0x378c40244058362)) (q (w 0x1ccc43085af8fce 0x153c0e383fd0c6b 0x13c43f543e187c2 0xa6441483e087fb) (w 0xcac1a2834f0696 0x5460a882690022 0x391214cc1870c91 0x5441f0c3ad0522)))) (q (q (q (w 0xd2458a41518fea 0xff61fe879a8cfb 0x1ade627854f17e5 0xeaa38dc8290ab1) (w 0x210a3c8c1b10556 0x14123e4c0931bfa 0x326c4268b390b52 0x18547048b0c8fb3)) (q (w 0x205607b8bb0901f 0xaac1318abf0369 0x20f240ec3af075a 0x337c4f2483d8102) (w 0x136c0168b749087 0x210438d4863864e 0x149c0a68531034a 0x21de2c4860890db))) (q (q (w 0x15ec205489d9892 0x31342c0881e8817 0xc9c2c684da8b03 0xc7426485929157) (w 0x102c66985810c5e 0xc82205c47f113a 0x21b4297458190ee 0x20845ac881e90db)) (q (w 0x14c463581a507ae 0x252c293886d029a 0x3bc08b81151ade 0x21de23f8a6510c6) (w 0x22761d682610339 0x6d245bc2ab0759 0x18d42ae489d913a 0xea46c746359bfa))))) (q (q (q (q (w 0x23965cb859291a7 0x2fc2478cc570c71 0x672484c3fd1362 0x5843c5492580da) (w 0x6a40d280810f1e 0x263c208898c9263 0x22de45b81c69283 0x2a5419480df16d1)) (q (w 0x252e54a832901b6 0x32ea4c4c1c31cb5 0x337c548498d8596 0x284e66f83ac93e7) (w 0x286650988cf038d 0x157439986bd1b65 0x312255bc0931bfa 0x102c50f49f393e6))) (q (q (w 0x15ec40783270c02 0x185464d884d0b06 0x14a402f8b6e8817 0x3bc23f858110da) (w 0x15642988871022e 0x2bcc6a688210e56 0x102c07787fd0f92 0x16061cf81510ca6)) (q (w 0x315c28383b71741 0x1ff426c88ab14a6 0xc8c193858d0b12 0x2994329840b0b02) (w 0x2e2205c39f02a2 0x16c23d89511a72 0x1814155806900be 0x71c436894109a6)))) (q (q (q (w 0x2de423f85871456 0x353223dc0ef0ca6 0x1f240e384050b9e 0x1ff43e4847b01de) (w 0xe7c0a880ef0632 0x102c1a5834f068a 0x161c529850688f7 0x160626a84db07da)) (q (w 0x24c2ae89e31249 0x34c2407cdfd036a 0x203e456880f080a 0x1c144028bff0031) (w 0x1cac6fe809310c2 0x15342ac84050e66 0xedc0e3880f0a62 0x7b4005888d0a0e))) (q (q (w 0x11fc1a58a650652 0x120c1a2847901d6 0x544329834f0b02 0xf344724019873e) (w 0x191c3228439077a 0x6418b85ff18ae 0x11ec3fe858108f2 0x2054091840b069e)) (q (w 0x661cf81510ca6 0x21c432988770bd9 0x3534410872b0ab2 0x9a43fe87c915e6) (w 0x102e077839f02a2 0x180223dcb2117b9 0x160630a884d143e 0x2b0a407c5bf0c91)))))) (q (q (q (q (q (w 0x1dc426184cf07fe 0x14c4226880f0c12 0x49c2ac855d0062 0x1a5441086850e56) (w 0x9a42f687fd1a9a 0xd2c18c85ad01de 0x48c205832b069e 0xe7c0a88653102a)) (q (w 0x34240e340318032 0x1ff44318c5715c2 0x194c40a82690bda 0xc9c00c839f02a2) (w 0x102e0188323059e 0x135426d83ed0a0d 0xfb44628aa28b5b 0x11fc26a84db038e))) (q (q (w 0x17842028d548ee3 0x2d9c28383b7038e 0x2594002802d0c6a 0x194c2f687710652) (w 0x1016134839f02a2 0x10140e38c5715c1 0xd14018812308f2 0x194c13485ed0696)) (q (w 0xd3c3fe839f02a2 0x101640a80190816 0xfb42f089770a0d 0x101426a84db038e) (w 0x48c13485ed0ffa 0xe7c0a88653102a 0xd3c1a280310032 0x20a200cc40b0696)))) (q (q (q (w 0x20a2018c4dd109a 0x640188405869e 0x160c6f340198246 0x173a018cc4d0c76) (w 0x102e3e48d4d15e6 0x194c455858311e1 0x20541cf81510ffa 0x173e67183270646)) (q (w 0x7142f284a10c99 0x315c1728b9d0916 0x714630463581be 0x36c44e83ae8c9b) (w 0x193417281c7116e 0xeec25484ab094e 0x262453284d50b5a 0x11ec646464d8646))) (q (q (w 0x193406f8c5705ca 0x6409183230b9e 0x54453287fd19c6 0x194a2e7c815073e) (w 0x274a326c39f02a2 0x252a3b8c4770c4a 0x5443b884db0b1a 0x24b44e94771873e)) (q (w 0x299431a8329111a 0x16b449689c88c6b 0x19343b8863509aa 0x1ff42e78345069e) (w 0x54400c88150246 0x194a2e7cce3073e 0x48c41484dd0062 0x5442e78123080a))))) (q (q (q (q (w 0x2e2018c019073e 0x35bc295805700a2 0x279410482050016 0x14c42268b990642) (w 0x208439585590aba 0x4543e4840b1a9a 0x54413480ef022e 0x283c5cc4405873e)) (q (w 0x101419188630ea6 0x2b44134839f02a2 0x10161cf815104d2 0xd2c0e38bc715a1) (w 0x1ff42028345069e 0x1016134839f02a2 0x7c44f2800705c9 0x18ec3108c5f0416))) (q (q (w 0x1374414834f189a 0x20540918269080a 0x1f8200cc0310032 0x32c4312403197f2) (w 0x21846a74405925a 0x192429885590e66 0xe7c0a886531a26 0xb641c2805d029a)) (q (w 0x3384005440b90de 0x264c0e387530696 0x17b46a285cb14b2 0x21bc16c838500ba) (w 0x2bec54e800a8b9f 0x102c50384dd189e 0x48c13485cf1a26 0x1741cf81510ca6)))) (q (q (q (w 0x6443782d9070a 0x1f241568a188817 0x544532898d01de 0x122a31ac269073e) (w 0xc8c455881d05ae 0x187c3fe86351a06 0x29941a78a9108f6 0x18d61cf81510ca6)) (q (w 0x1ff42028ce70c8d 0xe0c1c3831919ca 0x2f241d685e304be 0x263431a8cfd1616) (w 0x9a41cf815114ca 0x98c14c8386880b 0x27cc66281b504b6 0x2c7c62685831892))) (q (q (w 0x135231aca9115ea 0xe0c1c3831919ca 0x2f2462783ad04be 0x137431a8cfd1616) (w 0x2994329898d080a 0x10161cf815104d2 0xc9c66f81c9156d 0x25d450c46358646)) (q (w 0x1f2408b82ad19be 0x2a4431a80ef0ffa 0x210a326c269069e 0x18d407787c9055a) (w 0x71a31ac269075a 0x1dc61a287538696 0x194c2f68c7f0c6a 0x19341cf815104d2)))))))))) (q (q (q (q (q (w 0x61c5414635880a 0x337c66281b51546 0x2bd4626821113ca 0x3312326c34f1522) (w 0xeb41918327040a 0x31fc67187710f93 0x137432985ed0c9a 0x54413484050c6a)) (q (w 0x6440a8123073e 0x13244bc40198816 0x98c15844058056 0x1ebc0aa87e08817) (w 0x18d608589948993 0x19364f28c9518bd 0x1eca3b8c4fd154d 0x9ca407c9b11056))) (q (q (w 0x20760498815911e 0x641f0834d0f4d 0x1e9c27287fc8033 0x1ecc39d87b687c3) (w 0x2ec1fb80408e77 0x153c66a4041816a 0x210e0b48c0a87ef 0x37ca436c6511c29)) (q (w 0x169417448778ca2 0x22361a48ca885d3 0x371a447c0d71059 0x1944612489d8bd6) (w 0x155632a85549157 0x31121bac84306e9 0xd4c1da48b787d6 0x20fe32a883e876b)))) (q (q (q (w 0x270a472ccf1070d 0x70c1da48f18caa 0x24961a28cc8876b 0x71a4a0c453088d) (w 0xeec545494b91fa 0x254648284890942 0x32324bac25f038d 0x96c1224977852e)) (q (w 0x26561a283ae92f3 0x1f224e1cbc519cd 0x315443149c98ea6 0x97c58548638646) (w 0x5ca4e9cbc9070e 0x1824294852705b6 0x27ce07b89b093c7 0x2a507c707175d))) (q (q (w 0x28661c38b5702d2 0x26544378d7d0761 0x76c2f488d49517 0x2a7616b800a91ab) (w 0x5b400580970369 0x3484660838702e2 0x17ac6504aa78462 0x8f44a54ab783d2)) (q (w 0x1f7e27187de9297 0x2b0e3d389f30f71 0x1f9a2e9c5e90ba5 0x28da561c7fd1586) (w 0x8d41454ac9877e 0x2c860e18de495a3 0x2622591c14d142d 0x297c1de4b318696))))) (q (q (w 0x28fe26e8a3e94bf 0x1b0c355800103b1 0x94c17581f70d3a 0x22044ff837d04ee) (w 0x1a5c36c88b1044a 0x2c82000c1610d26 0x643e3469d8696 0x33f413e88fc8d87)) (w 0x23f60a689bc84fb 0xea4492831f01de 0xa846628cfd070a 0x492c6c3054a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599327758),(1,220453289410566),(8,14966702233),(12,106115154051119),(13,70427603630808318149271692),(24,981886983817895994),(32,435805674616520401644369838214),(44,1071953480082833547),(59,16309371061),(77,11678122127),(78,117659959230615),(84,828762948696744074),(88,8117508750867732578449),(108,116009685147786),(132,25993897478173524536410118),(142,134156727574675),(143,15772377293),(168,1004403330808021039),(177,3320675157441081655311),(185,914332989407846546),(187,119859250954395),(188,3383607),(193,47189460052425859839010432891090083866),(197,128655343083563),(209,3800425643781877055505),(223,222104838832168),(231,981887535050621074),(233,8781708647608423424173),(253,16644751449),(254,108816532174561988473061446),(275,32340684347767820887670790),(295,1121530461996646552),(298,1116992773347090489),(311,130845172359183),(318,614091408316232913777625276591),(331,99517682008208),(332,129753177890971),(334,1918682085339255078928),(343,864792845160399020),(345,105564995960976),(346,8634112159971199967296),(352,11437247068317056942099),(356,34456525915544702910005266),(372,9187519004481060266153),(376,9187451429043555442842),(413,11806492703664504217625),(417,16624574905800796888285198),(435,1116998273120780440),(437,9150454355355390812312),(442,8670974135570443640989),(461,2250764014361208225820),(474,1121523313292009641),(480,70374583246870),(483,12619077197077225750535),(485,100957333674372041076719688),(496,14362542169),(500,70374851715098),(506,136903225057464),(507,1094495120471548039),(510,1116994972370542650),(513,3357685765020355543046),(514,14564253847),(516,8634076146574324023500),(517,1067450430144184464),(531,102816686727346),(539,576511335945920571),(541,66800826302568819349110920),(557,1712272),(558,4362534960),(560,27506272503542194532073478),(561,284752506234715910802440798214),(573,16376479921),(588,931043344366741608341088698420),(589,1116992769119141913),(600,1040455773703315625),(612,981886983817609243),(639,119859250946183),(641,136354006221005),(670,3431499767861029175324),(672,121510733349021),(682,193522167414857),(704,9187573047676252913815),(706,8966176068551893524630),(720,108816532174561988472799270),(726,74961592138866218084008086),(727,157244794028079),(728,15435751495),(733,1630433370859986986),(740,15906463915),(743,73451062121189985247223982),(745,1062978719843737770),(776,490934144315260968),(777,112443752355270242096021554),(780,1121529912375025817),(785,1094492919233421465),(794,828762948898070675),(798,1121523865061097589),(806,599232499111769452597506064552),(807,3473536),(812,66524816007216),(813,213856219643910),(814,71939720181062681064751242),(815,216055242899462),(816,576510785451433998),(817,213308745809960),(818,213310893555784),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,3449143),(823,1400676115538296870),(824,3514655),(825,3547451),(826,837769592356388891),(828,8117346603139205382289),(829,119857237680263),(830,136903694672053),(831,3514641),(832,3547409),(833,8523413698179507732623),(834,3449113),(835,3514649),(836,3547417),(837,9187528003982458257580),(838,3416349),(839,3547421),(840,828762948495417479),(844,8590147598),(845,2351232),(846,8929093428670369226921),(847,32038452888361113923944458),(848,220455571390504),(849,3539072),(850,3186983),(851,1004405532986228875),(852,218258695880776),(857,12550750235),(859,1117015313335664729),(860,576486593645559822),(862,3547439),(864,136904634466517),(865,106115154428032),(866,71937986182620551390273670),(868,1292563332980850710),(870,43985162911758),(871,297140369993872321539377389615),(873,3547447),(874,134702188298408),(875,299606879753503327853501440057),(876,3416379),(879,1693419988129865753),(881,14314966166514163875880),(883,38687840102696297940860943),(887,3547457),(888,222656742391880),(889,3099395317538511470598),(890,837771247530205330),(891,126457260597391),(892,11806492703664504242205),(893,224306009833544),(894,14462706768234112671750),(896,8670987650769452613770),(898,3383631),(899,3481935),(900,3514703),(902,34457559077345613054541842),(905,188572150399041),(906,38689869393186286190911510),(907,3514711),(909,1585403418477854812),(910,3383643),(911,2842911),(912,32342381650910975959195695),(913,3514715),(915,62871706699349633019265160),(916,36573880323514957748928556),(919,3514721),(920,1053945129088696492),(924,3449191),(925,896339318646545811890508259356),(928,3874275662226906251304),(929,117659959230487),(931,3416427),(932,129754922934453),(937,869296445190471852),(938,981878737481195666),(939,287236849347309189185243791398),(940,3449203),(946,14161502355),(948,4722911482202406191160),(949,70373106745400),(951,4722776358820086472733),(952,75264155666690047064072345),(953,43985431379982),(954,70373106745392),(955,576511335207616526),(956,3408000),(957,3440768),(958,40686628061198),(959,576509136654090262),(960,1842129483595890698),(968,869295894763380881),(975,8120926288),(989,14832238720),(991,819750799357165583),(992,806214706070511642),(996,7121285486749557293206),(999,8486186851289478258711),(1004,75264598406561664846864536),(1007,963872582959571002),(1012,10552519497145681395759),(1027,16376479925),(1031,1288149350664855574),(1034,216198623455821838),(1038,26391433527322),(1039,1094495120471548102),(1040,3383583),(1041,2629919),(1042,2941231),(1043,4722659247634971279374),(1044,16644243545),(1045,157236270161942),(1046,102816283811987),(1047,116560246309013),(1048,12550815771),(1049,3449209),(1050,3088705),(1051,1094503917571219657),(1052,119311441690777),(1053,3383599),(1054,34759975017706603029930001),(1055,544999332492476472),(1056,2892063),(1057,102815948316811),(1058,3383424),(1059,576527280542253112),(1060,2891904),(1061,8590655568),(1062,136905506881720),(1063,3099395317540793450536),(1064,3481959),(1065,4722884455657577693222),(1066,824256599686439062),(1067,576527279736946744),(1068,986391133134405766),(1069,100615380738099),(1070,9150657044280013029574),(1071,8966117539901095993546),(1072,3547423),(1073,4908912643605091443856000754811030),(1074,238050374803470),(1075,70374851567630),(1076,1058448728514674830),(1077,11142297321521979711530),(1078,8228072111824878878862),(1079,133603213631658),(1080,14631010397),(1081,3506304),(1082,2547840),(1083,8228076619823022727303),(1084,85766269542459),(1085,8191322754810400415879),(1086,157236270161934),(1087,92919940562998),(1088,11142315338119512449038),(1089,1094477525801844870),(1090,11437526296992653131814),(1091,999917328803635350),(1092,91276150149420264703877134),(1093,1062978716488294539),(1094,1121523862846480534),(1095,12550594707),(1096,157242713587726),(1097,157233853964302),(1098,837771247731761298),(1099,16375980203),(1100,1121523864993988761),(1101,136905506832562),(1102,1040432681274704047),(1103,106115288629401),(1104,2892097),(1105,2744448),(1106,31133049948863736691679246),(1107,157788509274192),(1108,4722780864069048614938),(1109,8228076619823022727334),(1110,120959232483488),(1111,8781690611216795689130),(1112,3481903),(1113,1292563883072208918),(1114,3449175),(1115,497712046973484638866670493838),(1116,396364600662482970),(1117,2547999),(1118,1062972122304307378),(1119,4722830383871055749134),(1120,106114617548960),(1121,1040432131183337622),(1122,14832853192),(1123,1117010367546597430),(1124,1121530462063755417),(1125,1121530459983323305),(1126,1121496924475826326),(1127,869297544769192109),(1128,12550815883),(1129,58337496888945382551404692),(1130,8670811988390934077609),(1131,1062978718233223343),(1132,136905506963634),(1133,1094504467595583658),(1134,36573289906100810423828520),(1135,3416411),(1136,136905507012824),(1137,2744607),(1138,995407130629849244),(1139,16644571265),(1140,157234122432526),(1141,396364600662237198),(1142,1040432130981970062),(1143,66196252509633430609363084),(1144,23623311433),(1145,8781492448984833335435),(1146,216198623187353614),(1147,1035930179346415643),(1148,8590114830),(1149,2031745),(1150,10402922518),(1151,842274297670213779),(1152,104576326562183575138156550),(1153,8080516165936191045776),(1154,8634076146023963771018),(1155,8486484158686758821927),(1156,86447346525261848728248342),(1157,102816753819802),(1158,16040878255),(1159,1918659564040838266886),(1160,113643749955256794804297784),(1161,13208332681418425950255),(1162,3416435),(1163,11142315338119445266446),(1164,455616342022563348727372857480),(1165,977373487780929670),(1166,1121529913650462902),(1167,1116976274834137143),(1168,1071985919098314891),(1169,1071985919098216587),(1170,5030636815413910122133975614103680),(1171,1802357),(1172,999919527894008008),(1173,8191340775256492564627),(1174,1117027414004408500),(1175,14765433011),(1176,10552519497144875737110),(1177,3481963),(1178,8120893520),(1179,1103514963975757970),(1180,8781438401940410212494),(1181,4722848401019082522671),(1182,11437445227251558137903),(1183,1117027414004564148),(1184,183623408033806),(1185,16711909589),(1186,105562780344367),(1187,95667175825457),(1188,1116998270905163831),(1189,8670811988390866944168),(1190,999917328870465671),(1191,121510599164104),(1192,599233709365912283561411625098),(1193,100615380688935),(1194,1116998273120706712),(1195,113643749955257344492765209),(1196,136903694680169),(1197,7084382990303103352984),(1198,1121530463070650568),(1199,1121515066820534441),(1200,1058442130840731787),(1201,69519986937908557633470598),(1202,8486326530506415587462),(1203,17833685210871661313736710),(1204,6383294111765882896523),(1205,9150454355355659141272),(1206,69955552220664109067963232467118645286),(1207,1094477526070509718),(1208,136905573728361),(1209,1094477526070542490),(1210,130304208887976),(1211,869295345544577168),(1212,1053939631262097546),(1213,133603213631642),(1214,8966117539351138853014),(1215,1058467972921270426),(1216,1121530462063894697),(1217,136905573990569),(1218,999917328870744214),(1219,8154384215269987958920),(1220,8929264565456276480169),(1221,576510785988304918),(1222,1053945129424298158),(1223,999919527894032538),(1224,157236001456153),(1225,1094498968359362743),(1226,106115154485408),(1227,1558304301117038621),(1228,8590688344),(1229,576511335945879578),(1230,576519582350270546),(1231,252231819058135054),(1232,2842752),(1233,7505387856700126030729720984199195),(1234,109413823348873),(1235,11677990934),(1236,106115221397657),(1237,576509136183967766),(1238,576509136183967758),(1239,70374649970705),(1240,157234122432534),(1241,47833453641753),(1242,8590319642),(1243,1071985919098839245),(1244,1121529913046163639),(1245,576491542320398358),(1246,8590147606),(1247,8590114833),(1248,391843957598208026),(1249,73148203436467520950984854),(1250,576517383058546710),(1251,70374851567638),(1252,7121285486199600152726),(1253,1067482319538315442),(1254,1040432130579177622),(1255,100616656593031),(1256,1998941),(1257,9150675060325172543642),(1258,576509136654090295),(1259,8966176068551625236614),(1260,576493741612089370),(1261,576493191252230170),(1262,4722911466257004249113),(1263,999917878962176135),(1264,8486502191785355919560),(1265,4929185149688613447311567464358044),(1266,8486331036855090659496),(1267,130307900211400),(1268,157236001693722),(1269,4317051569790144544820),(1270,824256049930616982),(1271,869295345343209638),(1272,950360688727310483),(1273,1288077326143430681),(1274,8781690634856899731625),(1275,16376307923),(1276,1121502422369616022),(1277,136905506963666),(1278,136905507045596),(1279,11585037213481465954351),(1280,14563672156),(1281,128108541313191),(1282,1558296054712582203),(1283,16712098028),(1284,576511335207616529),(1285,1396163716999209010),(1286,8781713157805590659276),(1287,1914086472320417806),(1288,8590688336),(1289,7121285486749557350545),(1290,842273747176325274),(1291,19193348113),(1292,102815746990214),(1293,1121530462130938039),(1294,193519952724033),(1295,119861331779735),(1296,134156190646440),(1297,70373106712624),(1298,186368428949510),(1299,41210997066852412905024768521708699798),(1300,12953452601),(1301,118209782145162),(1302,828762948696940713),(1303,999920078252826651),(1304,8966117537150907105427),(1305,8523395679382683443335),(1306,1823981489793130502),(1307,999917878962077719),(1308,8781442908838840983698),(1309,1666466560019808338),(1310,157240565358647),(1311,999917324843294803),(1312,999917328870269063),(1313,16309256405),(1314,14832697501),(1315,8117382631936224346265),(1316,999917878962077779),(1317,73148203422957272563351750),(1318,6899861494274374975636),(1319,9187550532427432255689),(1320,8966180598543021744346),(1321,133605831139541),(1322,990862294886580280),(1323,133605830860978),(1324,133605830877365),(1325,183624683593798),(1326,9150404801458388541468),(1327,69823657410009293121011916),(1328,8117490718327281238161),(1329,224851335962630),(1330,15772475614),(1331,106114416091289),(1332,1071983720075436198),(1333,1094495669891588250),(1334,120409074057373),(1335,1094504467058352298),(1336,8523395679932774531207),(1337,968390481809039495),(1338,1396214294534086678),(1339,133605830910133),(1340,102816082534539),(1341,129205166907531),(1342,73148203431966121018425546),(1343,1540287703315832914),(1344,8633918497494803005611),(1345,129205167038618),(1346,73148535482366097423524041),(1347,1666466566462398514),(1348,999920078253408331),(1349,8965986917367544086688),(1350,1094477526137757862),(1351,8191327264457543041159),(1352,136902151168176),(1353,71939646596776408078729384),(1354,8929061901822569136274),(1355,9187519002281500024982),(1356,1540294300318351379),(1357,136903762043084),(1358,842273747645841542),(1359,136903761952921),(1360,1121502421899804825),(1361,15772385453),(1362,1121523865061171353),(1363,4442310748693980013304590625939608),(1364,8966117539901095518355),(1365,14765629613),(1366,5050894465311299362994449282572462),(1367,136904768413877),(1368,16711909557),(1369,15772385485),(1370,15973703895),(1371,9150625516330956480680),(1372,1089973926376145066),(1373,1090000867967975594),(1374,842273746773524627),(1375,15839486109),(1376,972895730300797011),(1377,1288147153655660696),(1378,1121523865061089449),(1379,1121523315305275561),(1380,999917878961037335),(1381,576524531696025650),(1382,1094498968963309715),(1383,1121529913717514440),(1384,8781708621766947348622),(1385,157233853972505),(1386,1067475172176052429),(1387,1121529912576647383),(1388,1121529911972421813),(1389,53199119357155448965939336),(1390,1121529913314574513),(1391,112443752355270242096283730),(1392,16376488109),(1393,136903963279560),(1394,1842129483596013582),(1395,8191340768109532520602),(1396,1117022464725639347),(1397,995415378108162204),(1398,13208413748962376736809),(1399,19194404878),(1400,157236001693710),(1401,106115221397649),(1402,136902151168160),(1403,121510599155912),(1404,106113610752145),(1405,8966117537701804040339),(1406,1288079527045980215),(1407,13208332681419164295238),(1408,1089990971155439762),(1409,8117274542246364078225),(1410,9150657044280013168838),(1411,1121523865060974745),(1412,1121523315305160857),(1413,1117025764199792812),(1414,16712098012),(1415,12618090910408166268950),(1416,12618090910408166268998),(1417,1094477524124123270),(1418,136903694680245),(1419,16712040629),(1420,252231819058159630),(1421,16309256373),(1422,576493741612023834),(1423,1121523315305357481),(1424,8929061902373466005673),(1425,19194404881),(1426,111611974123661),(1427,12765561280206010277917),(1428,9150679564477508681926),(1429,102816082509963),(1430,224854087524358),(1431,1747432393037717551),(1432,8929264569304701395113),(1433,8590647369),(1435,120409073991837),(1436,133605831155925),(1437,8781442908838572466311),(1438,129205167055002),(1439,8781695141208057569449),(1440,133603213615274),(1441,71939757254718455561928842),(1442,9003105606937009922230),(1443,106114214731921),(1444,106115020071065),(1446,133603213394067),(1447,3506241),(1448,990879889489027212),(1449,14765400237),(1450,1040428282691272873),(1451,12550750355),(1453,157236269916174),(1454,999919527893991578),(1456,9003105606937009897652),(1457,1103514961828012178),(1458,120960507846856),(1459,8191327264457341853834),(1460,8523382168583801094294),(1461,1058470172212813997),(1462,8191340775257029165206),(1463,98416425255046),(1464,8966135548799832473746),(1465,8486502191235264069775),(1466,8486502191235264069766),(1467,69521425968616430548181126),(1468,1094498968963571890),(1469,1094498968963571893),(1470,18438037404183536125165574),(1471,73450582456316567458594962),(1472,1040432681274695830),(1473,67103463630901187894788247),(1474,71939609680754869359984774),(1475,589329282504820461436558229638),(1476,1040449725651321031),(1478,134155050057884),(1479,111829918476942290041921591),(1480,576487143736950822),(1481,11437499272096421175334),(1482,990912328102002771),(1483,1049460773398061206),(1485,1071983720074961031),(1487,8781690634855624401031),(1489,1089992620221554834),(1490,8929296117045101379750),(1491,601710798849949524908637053062),(1492,13651113095330943262770),(1493,1071985919098724522),(1494,134155385659603),(1496,8590319638),(1497,12483526683),(1498,391843957598208014),(1499,1504328725218017294),(1500,17531121683048928624328710),(1501,106114953126063),(1502,55012618834602977764950150),(1503,8818534579561804955823),(1504,1071959527463968938),(1505,1071959527463968941),(1506,133055739748507),(1508,136355684122804),(1509,824256600088977543),(1510,8781690634858845749382),(1511,8966189605742276296870),(1513,35738087718941),(1514,1071958427885191337),(1515,129757339148491),(1516,995415378779332754),(1517,1098981125161058475),(1518,16376479916),(1519,130307833036971),(1520,71937949244090909535092874),(1521,1071985919098577069),(1522,129207784300717),(1523,102816082665626),(1524,1089998668676251814),(1525,15772401839),(1526,102816753819818),(1527,1099011915781652655),(1530,15503966383),(1531,833266548525547670),(1533,8818512056613516525702),(1534,1504261105521393734),(1535,1504261105521393678),(1536,73450730043779953600913542),(1537,968374537145409671),(1538,8670987648018593210506),(1539,1058473471284658342),(1540,8929066406522781909138),(1542,8486321992267675230262),(1543,869297544769151130),(1544,869297544567840928),(1545,8781708649256550097071),(1546,8781708627814932406441),(1547,1121502421899878560),(1548,15704989877),(1549,995413179554291858),(1550,67103352950441142543122578),(1551,8781442908838773792903),(1552,1071953480082710663),(1553,1004399485672153223),(1555,9187577528183787217063),(1556,8670969634721742692491),(1557,1067475718978773158),(1558,589330187723269991831885406374),(1559,8781704123665549222057),(1560,864776896603971648),(1561,8120885328),(1562,6174736449),(1563,11678179456),(1564,136902151110825),(1565,4722852930459850465327),(1566,1558304301117038618),(1567,4908912643605202259445476209877192),(1569,9187550532427431927977),(1571,134156257919133),(1572,1121502422369714342),(1573,9150404799260976144438),(1575,136353804386393),(1576,1103483076057931942),(1577,869295345141883040),(1579,134704335896755),(1580,133605830836307),(1581,8597218688323234226386),(1582,106115221545133),(1583,8929061902373466046630),(1585,65289927187896921448718471),(1586,586850075887736166076705276042),(1587,8117342099539577962640),(1588,1071984816164249742),(1589,9187478466036227449016),(1590,102816485163155),(1591,1044952773643403353),(1592,8634098642579275219111),(1593,842269347921715334),(1594,136902150979737),(1595,106114953126033),(1596,75263159357832243644145800),(1597,157242713522190),(1598,136902150955161),(1599,136355684114605),(1600,175926223011896),(1601,73146875099735434166681735),(1602,106114617442449),(1603,999919524135018579),(1604,13208386729564038815782),(1605,235853834846296),(1606,106115154485424),(1608,71939831077705953421156518),(1609,1612345848116207654),(1611,69521425955105635021537414),(1612,101167351849095),(1613,136905507012792),(1614,1121529913314574503),(1615,9187577528183787217046),(1616,9150657044280012767398),(1617,1094504467058622643),(1618,828762948898177171),(1619,8117382631936224338060),(1621,869293696008708268),(1622,1558304301049856026),(1623,1630361895557619754),(1625,981870491076845706),(1626,995384038738034832),(1627,9664725080),(1628,8228225254555254980759),(1630,968375087236792473),(1631,130304678707373),(1632,56524108186546687029100686),(1633,463045494264190460142392926347),(1634,842273747646120104),(1635,869295894897713319),(1637,106115221545129),(1638,136902151102633),(1639,981896331747737756),(1640,129205167063215),(1643,224852074258438),(1644,1841985993033531402),(1645,8191345281055143190685),(1646,1932092074401251350),(1647,7121285486199533084817),(1648,1094477526137757831),(1650,1117025762656280731),(1651,8191349782456284315798),(1653,74962034941773935120048280),(1654,8154424767462272884882),(1655,70730720759141332610760839),(1657,136904030462136),(1658,8781474434036232470663),(1659,102816619511955),(1660,1058470170803429546),(1662,1117025764199792817),(1663,968375087236792467),(1664,1040432681274720431),(1666,74962330094183813679046828),(1667,71939609680763665520074886),(1670,71939166783244619765596315),(1671,11437499272096421175318),(1672,136901614297260),(1673,1076490618572988554),(1674,1004423126850265222),(1675,70373710807054),(1676,1094495120404078731),(1677,616567892008974100318041473176),(1678,824254950418882710),(1679,70374851567633),(1680,102816082665619),(1681,119857236893723),(1682,1288149350664855566),(1683,136904835825849),(1684,837755298705260571),(1685,963872585039691799),(1686,100953939833753197487767566),(1687,190222692999197),(1691,1094495120403939478),(1692,1094495120404390089),(1693,183623408468015),(1694,1504258906229653551),(1695,1396163716999208998),(1696,1288061932712206361),(1697,8781447412438468468878),(1698,1094503914618151085),(1699,11806492703664571342873),(1700,118207768879242),(1701,26391433494550),(1702,19193520150),(1704,100953940049925980071526414),(1707,71937986182620551457398954),(1708,1099011913835569335),(1709,8744797145060078903469),(1710,8781442908838773768327),(1711,1288079525166833681),(1712,1441218405574606873),(1713,601710797078850408706309669009),(1714,8781708649257690808459),(1715,1040432681274515591),(1716,6863017558368784269427),(1717,10847144907794660253719),(1718,74962182506741865060286606),(1719,1058466322579603590),(1720,9039999101135031689382),(1721,8781708621766947094667),(1722,8781708649254805168267),(1723,1914089222441812010),(1725,213858971246598),(1726,98967926169768),(1727,1035927981732978822),(1728,1071953480082833423),(1729,106114684526745),(1730,4827792911429812183138106617438374),(1731,869292046606901401),(1732,106114617417881),(1733,1121529912375124149),(1734,213858702778378),(1735,6530926612800183943316),(1736,481935743770664974),(1737,176475307458585),(1738,74961296707188076745490488),(1739,38687876996188294187540502),(1740,1558295504352665629),(1741,4362567728),(1742,8117288054694580789395),(1743,12416589889),(1744,4722884429816101527578),(1745,157233853874183),(1747,767614100285683728870908674075),(1748,2176950012070290743302),(1749,136902151151776),(1750,4362567736),(1751,1121529913650503862),(1752,13430860047556110811178),(1754,109416974248172158869528623),(1755,16376357064),(1756,222654258888719),(1757,11142099159290017587238),(1758,950361788171845811),(1759,4021732505830826262534),(1760,1292559484488859662),(1761,73451025250240728497700998),(1762,1558304301117038651),(1764,15839207605),(1765,13651108587333000773682),(1766,824242854582894726),(1767,136905506619549),(1768,9187514477789004079272),(1769,16712024245),(1770,65289410679054060817121425),(1771,1612380482799722566),(1772,1121523314298642585),(1773,576519582752784426),(1774,4722884455657577725994),(1777,157236270161967),(1780,6125886919503658430242193880244238),(1781,41377191158393622280046047883471577302),(1782,147885521977350),(1784,193528878596176),(1786,8117409660680814149780),(1789,1121515067961442473),(1790,1179729),(1791,108203104088588605979025455),(1792,16643727447),(1793,1585403416866947159),(1794,9187550532425552830630),(1795,995398333932773533),(1796,9187577548526832779416),(1797,8781438404139701903502),(1798,8781492448434943303822),(1800,157236001628185),(1801,8781474434036165386382),(1803,14967038042),(1804,136903694655641),(1805,58829979230222),(1806,1121529912509497500),(1807,3431499767311273361436),(1808,75263602025642968384438417),(1810,1121529912375017644),(1812,589329584920792334981152489639),(1813,6899906536868456636566),(1814,101717107900569),(1816,1089990967061119023),(1822,1572993),(1832,224306613780509),(1833,134702188167317),(1834,14631010331),(1835,69521204589670402100478086),(1838,4722848401019082498074),(1840,19647221518752543628550150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c143ff8d511011 0x1574305872b107e 0x6d40c38dfd0c8e 0x313c0058097154e) (w 0x15c03d8d210656 0x71c4e989751982 0x32341a6834b1792 0x1c163618925075a)) (q (w 0x31fc4a582a511a9 0xc646728b7291ab 0x274c4ba83831982 0xeb4646834b1792) (w 0x9f646a865304fa 0x1c141d8899519f9 0x9f636188d504fa 0xa0c11889ef038d))) (q (q (w 0xb64437856914ae 0x1b0c13e8beb0ca6 0x1c1651689e484fb 0xa2246ac2b713fd) (w 0x313c65b4925985a 0x274e15483ac9297 0x19a24a5c6c31296 0x40c07e8e5100fa)) (q (w 0x54c4d88e03034e 0x1fac3de879509c2 0x138c3fe47ff8ffe 0x6cc0d78cb70ffe) (w 0x21cc39786711296 0x115442747ff84fa 0x1674488860f1096 0x203440c87930b36)))) (q (q (q (w 0x1dec4198d9510ae 0x2b0c0d8881b189e 0x21cc33881c70492 0xcac1a2834d0696) (w 0x2b0a3ffc27d0ffe 0x37f433881b10366 0x1faa427c84b10e6 0x332c0e347df8fbe)) (q (w 0xd344f2cc5d1297 0x15a452c884f189e 0x1b0c13e87ff17d6 0x230462981c68fff) (w 0x1ffc4ca86c3109f 0x244430787288fff 0x31741958857108e 0xaa465b49ef8492))) (q (q (w 0x10944f781c7191a 0x21144cc884b0ece 0x1a7440d880d1032 0x332a4f7c6c304fa) (w 0x11fc4f14a2d8696 0x14c46fe81b110e2 0x9f44f789991096 0x1b0c3ff8beb0ad2)) (q (w 0x9f44ca884e84fb 0x3bc4df427d8d86 0x17dc4a98578909f 0x135426c845f077e) (w 0x71c52c881892a7 0xefc0e481db10a6 0xd3426c8c5d064e 0x203440988290226))))) (q (q (q (q (w 0x2fac13e84dd0ad2 0x378a13ec6c30ffe 0x1ffe04980018002 0xebc67e834b1515) (w 0x1b0a4dfc9950762 0x33fa13ec27d17ea 0x19c46af49e385ae 0x46c06a8c7293df)) (q (w 0x296611881c694af 0x35ca545c56112a5 0x12a42d64aa7812a 0x2bec16d81150c0a) (w 0x258c4b74ac38906 0x12f43fe496385b2 0x2a5259ac0ef0226 0x21ba5a5c32901be))) (q (q (w 0x8dc50a4b598476 0x8dc6824a15870e 0x258c1c383850482 0x2dce16b838496bf) (w 0x2d7a5c5ca9d0709 0x7ea5afcb8b186e 0x3bc4c588290226 0x1ee44028e3112c6)) (q (w 0x2e663e3816902e2 0x5bc0b289631c61 0x2d7c5cc800b01aa 0x6b40a04b5f8f8e) (w 0x13543fe4b9981c6 0x1f1a5cec4dd09c6 0x2e8643986710b5e 0x24c13b85710895)))) (q (q (q (w 0x104c409818b0b7a 0x1b9c5e945718802 0x1b9e3dc81a70722 0x15c429585471766) (w 0x1c2435e87471742 0x21cc35187790ce2 0x1f9c13e87f50f8e 0x1b9a2b8c80d16be)) (q (w 0x21cc3388ba102d6 0x5343f387f50f8e 0x15c65af827d0ae2 0x36644cc845f1739) (w 0x16ba373c7b910e2 0x2e8643985af8ce2 0x10042408d3d0ff9 0x2664298852b0a52))) (q (q (w 0x2e725d7c8730e12 0x20a40fd8dcd0902 0x2e860058ba1175e 0x15c45d0814d1369) (w 0x15c64068b5f0f8e 0x242607781131211 0x1e943d485611345 0x1004209845f08fe)) (q (w 0x151c4de852b0a52 0x3bc089890907fa 0x24543a388730ce2 0x8fc6b244138ef2) (w 0x1812484c5e90f53 0x45455e4b5f88f2 0x2ebe1a088469743 0x14a25e3cc310fdd)))))) (q (q (q (q (q (w 0x246c0a04bd18a8e 0x7ec4cc491b828a 0x12745d787a697e3 0x1094220853d166a) (w 0x1c5c3fa8999126a 0x211439588f110e6 0x13c420981fa966b 0x6a44158805166a)) (q (w 0x19c413e80ef1362 0x1b9a209c7e710e6 0x20143f388730e46 0x19a459986fa8dcf) (w 0x1ca2599c01301fa 0x358419d8857071e 0x2cd642286e90682 0x115c3ba86d7074d))) (q (q (w 0x28e42286e90146 0x2ec07282a7038d 0x19c0d681970cf2 0x2cd43d380a30f26) (w 0x24d42988533089a 0x15ca33cc07b1332 0xe3411687290b6a 0xefc4ec837f071e)) (q (w 0x19a426c8515018e 0x1bc437d845f0d62 0x13a427681fb173a 0x1b9c33c822d89ba) (w 0x58443e83e90026 0x10c1348805138e 0x19cc43987230ce2 0x1f9c3bd87390d46)))) (q (q (q (w 0x16d613e87f51656 0x199400980c70cb5 0x26c429c81a713b2 0x19c43dc8bb30722) (w 0x2da29cc7e710e6 0xd043d381ad007a 0x123424e83bd108e 0x23c429c817d0a7a)) (q (w 0x16c02a84111bfa 0x14c422684250a56 0x1cac0218999126a 0x204a02dc509108a) (w 0x20644a985611212 0x13740fd8d370ad6 0x2cac20985b500b6 0x1de43bd89150e72))) (q (q (w 0x16e406827d0fea 0x28c3d38b030f25 0x21c443e8533166a 0x14c44398671100a) (w 0x104e4cc8935084a 0x117c2408a7f0ff9 0x266429884130a52 0x100a209c8730e2e)) (q (w 0x58443e85150026 0x117c2408805138e 0x20a40fd8dcd173a 0x1c8c20984e909da) (w 0x9f43fa88730ce2 0x2e2c3f3800b0182 0x16e406857100b6 0x1ce407784dd1515))))) (q (q (q (q (w 0x26f44cc8813122a 0x2fc467c87790ef6 0x2d64438856b1032 0x20342b8816902e2) (w 0x16c02e805f029a 0xa8c65381c68827 0x6b405b80bb0076 0x2cd405187a70f26)) (q (w 0x24d42988533089a 0x21f4009822d1332 0x1c8c339873901de 0x1dec4de83e90ce2) (w 0x1fd413488730d46 0x5dc3f3804304fa 0x15c028814d100a 0x31c125890e8147))) (q (q (w 0x276458e833d067e 0x1ee41c88bd31b5a 0x69c00980a302d6 0x1f9c43989bd0ce2) (w 0x1fd42b880430826 0x16c0a6880d04fa 0x137426a81fa8147 0x5bc4388998845b)) (q (w 0x224599441382ca 0x20141f489bd0ffa 0x2dd44398671034e 0x53440289990a66) (w 0x2c06a80dd045a 0x28d2246c05b0146 0x69c29cc1bf0026 0x19c419e833f0496)))) (q (q (q (w 0x26f45e98dad163a 0x59c3dc839110e6 0x8b420987e7091a 0x2c06080d501ba) (w 0x53413e87f50146 0x23c201405b80b6 0x16e02d881a8147 0x325a116c5e9154d)) (q (w 0xcfe24583b9093e 0x1fc43fb88530fe5 0xcfe19f8b748807 0x27c2209cb2b1715) (w 0x54c29e448d81be 0xfb41f88146893f 0x15c61958dac87e3 0x18222dac05d10dd))) (q (q (w 0x32ba33cc0db01ba 0x11b423146d78ac2 0x11b615b8c5888c7 0xdea373c1151a6d) (w 0x1bb436e83a310b6 0xa3c1068a588dbb 0xb426c4729851a 0x216e0b6819c8fef)) (q (w 0x2d7a4a9c23b0715 0x120c30449f18c36 0xc9a545c2db146b 0x10442934aa792aa) (w 0xeec2188a7c9607 0x2cd608a8b769667 0x28c25acc3ef07ad 0x28c62b6800b1456))))))) (q (q (q (q (q (q (w 0x2622204cb030811 0x744442498993ea 0x1e24fac7d7101a 0x256c3014b0384c2) (w 0x181a4adc63b1306 0x3aa303c4a1095a 0x25243e64b5f81a6 0x105621784149293)) (q (w 0x2dde013802309b1 0x271c47c80830f1d 0x14460b08510973b 0x1e7a5d7c82b0e3e) (w 0x37144024bd39bfa 0x2fce6c98d4697e3 0x1ae238fc71f1879 0xb6c00546b983a2))) (q (q (w 0x229c50b4bf9812e 0x120c16f4c0b88a6 0x30b606b86f4984b 0x1802618c3551979) (w 0x180a61bc6370afa 0x1c942af867311aa 0x5842038c3d0e42 0x180c1ac8c248e43)) (q (w 0x235650d863b0c02 0x257e1af895f182d 0x204a50dcc3709a5 0x2c9c3db4bf197e2) (w 0x305e3bc88df133a 0x1ee243dc3cf10f5 0x1de446f8c3d02ae 0x2dc406b860882af)))) (q (q (q (w 0x44c2b48c4189aa 0x144422f84d514be 0x21cc46f872f0e36 0x152c298836f0ef2) (w 0x26842884c458a92 0x156c21f8d249343 0x237c338872f0a26 0x31360b0877910e6)) (q (w 0xca42fd8d5b0c89 0x34740f48ab7038e 0x314e00886230226 0x153262ac8b30349) (w 0x29442b3843914a6 0x2bae1db8aea94a3 0x2a3a62cc33d0cc5 0x14c46264a8f822e))) (q (q (w 0x3bc560851098c3 0x2b0643989c70e46 0x1c8c43e843f1409 0x239c4398a110ce2) (w 0x2e32639c8050a62 0x286e50d8c7f8942 0x2e32647cc730c2a 0x323c64ac56914a6)) (q (w 0x1bd2647cc730c2a 0x15a462d86030906 0x323c52285a3172e 0x185431b884d06de) (w 0x128470e46f598e6 0x20140778bae991f 0x117c6478a45172e 0x14c437a8a6518b6))))) (q (q (q (q (w 0x1bd663986150c6e 0x323e2668c2d1135 0x31fc61bcc3709ad 0xdbc4268c8f0c2a) (w 0x204a63fc615192a 0xa243e388050e42 0xbdc0e3889708f6 0x15a43018b45062e)) (q (w 0x14c463f8a450b46 0x18dc426898306de 0x1bd43288c730c2a 0x2bac528895c8deb) (w 0x2b0440247218c2a 0x1c8452283ef1c7a 0x31cc30a86370dea 0x195434d46f58a62))) (q (q (w 0x1c861b788090fd2 0x2fba3f4c531189a 0x2fd432989e1184a 0x23ec13e87e90f8e) (w 0x1fa637a880706de 0x15a45f78c250c01 0x15a2560cbf50ca6 0xedc3008a5f94be)) (q (w 0x2bac3f44b458772 0x1fa447d8c448fd3 0x309461d8802984b 0xb7c3e386030abe) (w 0x201c47d827d1582 0x176c5228b450906 0xdbc37a87e90c8a 0x19c44d887b685bf)))) (q (q (q (w 0x1c8447d887302ae 0x27840778bf50f8e 0x23ec60b415789aa 0x14c40ab845f100a) (w 0x180e52f8c4082af 0x26820abcaeb02ad 0x1c8622f880511f6 0x186c1b785310c06)) (q (w 0x55e16f81570a96 0x55c16fc8fb04f9 0xa45c241578dea 0x159c1e68a6909b2) (w 0x24c0d546038bce 0x2014439867102c2 0x23ec3e384d501de 0x14420abc15717d6))) (q (q (w 0x1c840ab47e98e46 0x23ec63041578a62 0x23ec38d4721900a 0x23ec29888499092) (w 0x212252fcd891343 0x297c0088ac191f6 0x55c37a87210a62 0x1c860d88c8482af)) (q (w 0x12842698c8f09ad 0x10e42d1857d077a 0x71c5708a070ad2 0x18dc4c188d506b2) (w 0x1bd40ab8615109a 0x21e43fa415786de 0x21e612a83a68deb 0x137429888fb1331)))))) (q (q (q (q (q (w 0x129c5c648d582ae 0x29140ab88d50c2a 0x55e0ab88d509f2 0x1fde4b787f712c5) (w 0x24c3f886b90f99 0x28262298a0891ab 0x2cea52fca791625 0x5940054b3b83d6)) (q (w 0x69a60bc169168b 0x45c4b7471f8e3e 0x1745a24c2583da 0x381261dc86f12f6) (w 0x165a620c5eb03be 0x31162f583d103d6 0x2d1653c8b4514bd 0x204a621c5eb1885))) (q (q (w 0x71a626c44b080e 0x3d46a648439086 0x2a630c7d70f4e 0x61c1d84c738476) (w 0x323e449879a98ff 0x235a64ac2911781 0x25b264bc439085e 0x129c4f0496d866a)) (q (w 0x1f3c1874ca78942 0x1f3e3bd866d1376 0x1f3c3cc849b1869 0x252449e449b84aa) (w 0x19b424d87f10f9a 0x12b46ac449b8ef6 0x7443eb47cf8942 0x260c68d493d901a)))) (q (q (q (w 0x2b6625084ad15b2 0x180a0abc1570fcd 0x22cc6a64603906e 0x1b4c0778a749167) (w 0x117c3518ce70c12 0x262a61ac531133a 0x3ec3344ca981ea 0x32c637d8089011e)) (q (w 0x1ee265bc0591105 0x204c3bc88df132e 0x14c440288e7132f 0x31c27486f29977) (w 0x166c2ac80910116 0x1cbc13a88850626 0x1bb441d817912da 0x7441d386e90dd6))) (q (q (w 0x3d4459459b866a 0x15541cb88dc92db 0x1bac39683a30ab2 0x845bb89868aab) (w 0x3bc50084d907ae 0xa4c2aa866d0626 0x166c1488945052a 0x1ee4406833503a2)) (q (w 0x239c20d85311036 0x15343e387d715d6 0x32ec5288ca717d6 0x32541d3455595d6) (w 0x21a437b84d68b37 0x221418881c901de 0xcd42cd86e902f2 0x129c15b881b047a))))) (q (q (q (q (w 0x325c2a684a113e2 0x1e9a0bcc65115d6 0x20143dc88291952 0x1f5c47381790022) (w 0x32ec52881570aaa 0x280452441798fea 0x14c44028813133a 0x5e452283cd11ce)) (q (w 0x201461a88128aab 0x152c40d8569066a 0x15562aa817911ce 0x13a461e815b0e19) (w 0x1e7c4cc88df089e 0x1f6c3ea899d0ef2 0x14c425985550fa2 0x29141ec88e70bde))) (q (q (w 0x19bc4fa43d982f2 0xe2439a82b70aca 0x10c12081690cce 0x21ec26c800b077e) (w 0x339c3d3848309f6 0x3bc07a810101f6 0xcd440681d11166 0x206c3eb85b30bde)) (q (w 0xf645f587c70c06 0x5e40ab8a450a96 0x30ac53743898fea 0x169c03b81c70462) (w 0x2d140f58c4519de 0x1ccc4308c6087b3 0x15563e380110e36 0x204a1ecc8e707b2)))) (q (q (q (w 0x44426b845f133a 0x20141e7884909f6 0x5e45228b4511ce 0x25b22b2c53102ae) (w 0x202c3d285a783a2 0x2674236849a8c07 0x169c3d0446d91ce 0x15a4301846d1002)) (q (w 0x1f4423687d48937 0x1f1c00882550936 0x14c41ec85690aca 0x5e40ab8389148a) (w 0x21e464586ec87b3 0x116c1ff84dd09f6 0x71c1538211041e 0xe0c1e7829105a6))) (q (q (w 0x239c11e8b451782 0x14c41ec83750aaa 0xe24522865111ce 0x5e63fa817902ae) (w 0x14c447d89971009 0x172c2df8a6e8713 0x120c2fe81ce87b3 0x9cc64586ba88db)) (q (w 0x227c1d682910126 0x11b44f084dd0a0e 0x10bc2eb821b0472 0x23ec2a68b8d0872) (w 0x1f1c1ec8a5315d6 0x14c41c48a5117d6 0xe260bc81570ca6 0xec444f825b1431)))))))) (q (q (q (q (q (q (q (w 0x26840d789a910f6 0x5e41c4854b148a 0x2f0c44f438982ae 0x4403b8bbb075a) (w 0x19440ab81791342 0xb4c5dd40778712 0x194411e83831782 0x120c4478e5687b3)) (q (w 0xe140e785070cf6 0x116405c449b93e2 0x1442ea80570872 0x2bac1c38ccf02ea) (w 0x17ec2e386448aab 0x10bc21c85d08acb 0x15522d3ca530a9a 0x288463b83ad0426))) (q (q (w 0x25ac2fd8565036a 0x2bac24d82d305ba 0xf6400886510b4e 0xe240ab817914a2) (w 0xb4c65543d980ee 0x126e11e83831782 0x155653b85c71b91 0xe0c70383af12d6)) (q (w 0xffc105802e8b4f 0x190430084c1099a 0x116c04d8565141a 0xe40c381b1070e) (w 0x220c0e3896b079e 0x29142a585a705a6 0xf641ba849b14f6 0x5e41c4865100ee)))) (q (q (q (w 0xdd424d801102ae 0xe24328807707b2 0x282201cc17902ae 0x83456e4077880e) (w 0x2e342538ad882f3 0xe430a815706eb 0x18546538b8c8713 0x13f450d8aeb0072)) (q (w 0xe2601c86150712 0x2f021bac61506e9 0x71c1188a0704c6 0x13f470c80111306) (w 0x55c1c4865106ea 0x4621bac0390c2a 0x25742508c370cf6 0xe1c5ab8aeb171a))) (q (q (w 0x260c1ac836112ea 0x191421c8a9b109a 0xe430a815706ea 0x2c0b4819486eb) (w 0x2e5c43d812d0262 0x19445e080108713 0x23644ad82dd0712 0x11ec5ef856904ca)) (q (w 0x18dc2d18dcf17ba 0x71a1c4c6151536 0x24742f085c717da 0x152c6e789810712) (w 0xe1a1c4ca450c2a 0x28844ba847b18fe 0x373c4c0838906b2 0x18541ba8a07148a))))) (q (q (q (q (w 0x1f1a01cc1570072 0x1d54437437597ea 0x25ea1c4ca8b12f6 0x126e00583d98b6a) (w 0xe40ab84a7984a 0x17b4601849a8acb 0x55c32982d90aca 0x161c5ba45658072)) (q (w 0x120c0858a8b1462 0x159400380091586 0x289a2b2c0390ca6 0x4540ba458785b2) (w 0x1d241ec8b130b0e 0x153421c8c2518a6 0x15a41c445878f9e 0xe40ab85650b0e))) (q (q (w 0x2554008887a8713 0x300c67083bd048a 0x152c61d886f07b2 0x55c16c87cf0712) (w 0x45c24d43898072 0x126e56185070fee 0x188c65e8351038d 0x29442a68c970936)) (q (w 0x35143e782d915d6 0x126e01c81570712 0x2d404989451029 0x25bc157801f004a) (w 0x45c670821b0f8e 0x21bc0a68187031a 0x126c5f5897b1876 0xe41c481571a8a)))) (q (q (q (w 0x25bc0f08962831b 0x1d2412081c71456 0x10e42178c970baa 0x35143e78a510a9a) (w 0xdb2157c6510072 0x25bc2c281e10aaa 0x30ec437811719c2 0xe240ab818d055e)) (q (w 0x141c26b418d8072 0x2af41a685690b16 0x11b44f181151516 0xb645c68aeb039e) (w 0x381c4df41e18f9e 0x55c16c818d03c2 0x29942e741e18072 0xb641c1823d0ca6))) (q (q (w 0x265408b89c886db 0xdb41578e071876 0x55c16c81e11a8a 0x129a0c6c039031a) (w 0x78630a8d590906 0x34444268a1f0645 0x35640f085691a8a 0x55c30a89b905b2)) (q (w 0x30fa01cc039031a 0x55e01c89e1194e 0xca460181150015 0x2c011828e831b) (w 0x33d20f0c2d7063a 0x1ca43e342af8046 0xe2614587c686db 0x260a236c1d10685)))))) (q (q (q (q (q (w 0xf1425f449b8c2e 0x1fec5da87d2894f 0x15965da87988aab 0x1f843f28d910f5d) (w 0x9601281f28b0b 0x7ce1af8359038d 0x161e0d2882b1a51 0x169e1d683591571)) (q (w 0x30e42d3835914b1 0x20c0d445b5875a 0x173e56484488b97 0x180e27584ef0df5) (w 0x185e1a48c510c75 0x188e05c8071036d 0x156a337c0930891 0x6d2375c44f0a6a))) (q (q (w 0x153c59a46ed997a 0x1c366e081a88def 0x7e45be471b8102 0x9cc062804d002e) (w 0x1af40d481a704ea 0x2f2177c2ef10c2 0xbbc1d246238c46 0x692177c6ef074e)) (q (w 0x30e07881250186 0x18fc1f78a03064d 0x4427e835509b2 0x1cb634d81aa87df) (w 0x12ac17c813901d5 0xe14029819d0336 0x4e60b48009070e 0x194a255c22513b5)))) (q (q (q (w 0x19440e947358022 0x1d264728aba83a7 0xe2a3aac0951c19 0x25423cfc2d701aa) (w 0x28523e7c2d70702 0x2b5c42647f780ae 0xd1c19145818b02 0x20560b785508ff7)) (q (w 0xdb2424c0111971 0xdb6328807b0126 0x22ce16181531381 0x145246ec7171621) (w 0x10bc20b48e788d2 0x261e13a87c692b7 0x265e3fe84691009 0xd6e1b1835b038d))) (q (q (w 0x1f9a4d0cbed1571 0x8846df49b98586 0xb0c3ab49bf8452 0x19643ca475783a2) (w 0x964128837c9393 0x95612a894884b3 0xc522bdc57b0ad1 0x316c31b49498586)) (q (w 0x111c4718a1693eb 0x10040a6877c9403 0x12fa3bec52716ba 0x161c3f04a0388d2) (w 0x203e34d8587901e 0x32843418c690b21 0x8d47054a098ca2 0x19445dd828c9433))))) (q (q (q (q (w 0x1e5c07b85ca9437 0x6ac22184be943f 0xd405e41ab8a2a 0x38f44394443812e) (w 0x26a2510c671097f 0x8c0a14a2786ba 0xd405f80bd0312 0xc601885848313)) (q (w 0x2f022c2c57d0c6d 0x141231bc2310542 0x941444a318022 0x24c38640258516) (w 0x14fe29f89429493 0x26824a1c0df05c5 0x294612d8263140e 0x296611e85e90b35))) (q (q (w 0x235e2ef840f11ad 0x1542537c1b31909 0x71a545cbeb02e2 0x2f7417d8b0b199a) (w 0x80c3a04ac38462 0xc1618285a08e83 0x191c302811d1835 0x168630e811d870a)) (q (w 0x33b243ac875061d 0x2b261c286090cf2 0x128428f80dd090d 0x123c02586f2890f) (w 0xfa45938a050192 0x19c40d380130e46 0xf8c0a989bd10e6 0x243a56cca111332)))) (q (q (q (w 0xdf402480130442 0x21cc33889bd034e 0x1bea593c7790db2 0x280259ac4df09c2) (w 0x8346be4a018106 0x2ed61d883af16fb 0x3c12982f3121d 0xe9c06181250402)) (q (w 0x1992007c1a9024e 0x38f2061c45508ae 0x159c3804127875e 0x149c0b9852885e7) (w 0x115614b83ac82e7 0x115e32885eb00b5 0x204c6fe84071401 0x2fec5e04a018f26))) (q (q (w 0x117c234847b0ffa 0x1d642f985f70c16 0x38f4409877b0ac2 0x17c62e8cf9100a) (w 0x331440c856b02e2 0x21bc00582b7062e 0x20340ed8b570706 0xc5e0f3841303d2)) (q (w 0x76c18b82311c55 0x1ff4273884697f7 0x1fd440d89e30682 0x2c30582fd1c7a) (w 0x1e9c5ee8c8d1ba6 0x8c413c81c70476 0x76c18b8bfb047a 0x331c67b431783ce))))))) (q (q (q (q (q (q (w 0x306e18b832697f7 0x101c3fe872311cd 0x5c4402833f10e6 0x17a42098813029a) (w 0x144b788190bd6 0x104e18b86a70012 0x104c1478bd50fed 0x104e18b823b1836)) (q (w 0x38f45dd8cc3070d 0xc5c19482cb0826 0x1d4a209cc1b0476 0xb7c32888ab0c6e) (w 0x27e418b82cb1776 0x1acc50b42df862e 0xa441d386e91042 0x1e4c1958e3d0512))) (q (q (w 0xb2c18b8729012e 0x104c16b800b1836 0x1842359c2df0fea 0x16f42f982f50842) (w 0xa6c2b083a30b72 0x20343ac86ef1266 0x1dec351864f1446 0x15b46628b9b03ea)) (q (w 0x86c11e82311026 0x1ca404b87930d66 0x2c16582b71032 0x1fd471e841305ae) (w 0x25bc60d832b05be 0x17a4682429b862e 0x1ace18b896f0536 0xa1c3a9c07b034d)))) (q (q (q (w 0x8c41c38cfd029a 0x17a443986710d66 0xb2c18b896f0536 0x1e4a14dc2df1c7a) (w 0xa1c04b83871646 0x21cc3388a230522 0xcac16f87f51c7a 0xa6c1a981c70462)) (q (w 0xb5c00582cb1836 0x2c2a14dc3170826 0xa6c19442df9832 0x3c1d1429b862e) (w 0x1a1c33886e9001f 0x21cc42289bd008e 0xc5e3fa8e3d11f2 0x1ff4143823b0319))) (q (q (w 0xc5c47c84e700f6 0xc6418d832b01de 0xd2c71e820d0536 0x38b40e387a71036) (w 0x1a1e11d8bec8827 0x6343fe84e7062d 0x206c20983450d0e 0xc6418d832b01de)) (q (w 0x344471687a70536 0xc6c11883828637 0x26f218dc29b0632 0x15c0f044139c7a) (w 0x104a0f0c31d051e 0x53402b82871776 0x33f41434413870e 0x17a42098b6f0046))))) (q (q (q (q (w 0xe1c165831d03c2 0xa6c077838310de 0x3642b4899283c3 0x8ec11e8a8d03d2) (w 0x6340858a568d0f 0xa040118b6f0016 0xc5a0c6c29b0476 0x139c140c7f50682)) (q (w 0x45c18bc7a70ffa 0xb2c5b78bbb021e 0x206c077828d0642 0x63414d831b0476) (w 0x278c18b418d83c2 0x79c005810b17f6 0x8ec40d80ef031a 0x6360f0829b0636))) (q (q (w 0x6341418d050641 0x78411e82310d0e 0x15ca0c6c31b0536 0x271439c84dd12b2) (w 0x7861e285610ef6 0xb6454680d90c11 0x243440681e11032 0xc6c14d80ef0bd6)) (q (w 0x1e7c00540d9831a 0xc6c14d8ce10d0e 0x7a45cf8bcc8507 0xa6c07781e1101a) (w 0x15b4259818d0636 0x204c06c82831032 0x36614d8a2b0ffa 0x8f43cf82af0015)))) (q (q (q (w 0x3620f0c29b0bd2 0xc8206cc1e11c7a 0xa6c5b7800b17f6 0x333466241e18636) (w 0x31740f080290642 0x3640c6831b0536 0x63671e877881b3 0xa6c077823b0825)) (q (w 0xc6c19082cb01b2 0x36411d838283c3 0x3660f0829b063a 0x7863f583350fb9) (w 0xa0e40281610fcd 0x6d214dc2c313b5 0x21840d443178a8e 0xa841188d568637))) (q (q (w 0x6fa209c65118ba 0x259c333837b071a 0x69c07d81010112 0x1a8c3398861137a) (w 0x69a273c39f1c7a 0xcb4198838f1b52 0x288c3ba88610202 0xe7c71e86a311f2)) (q (w 0xdec1c686628ae7 0x1b8a343c1a11b1a 0x1a1c4de89bb1af6 0x38f4351867312ce) (w 0x2240478687873e 0xe9c2b9838f0662 0x38f442286e9074a 0x94c5934573873e)))))) (q (q (q (q (q (w 0x3ec2b984e7037a 0x38f43518861034a 0xdc41d141bd873e 0x38f40fb81ff061e) (w 0x10b439344e7873e 0x5bc3b289048d67 0x2a4417146e38012 0x1c9e1c3838512f2)) (q (w 0x336a3cfc0f5138d 0x3d441347f78a8e 0x81443448278666 0x256611e85e90516) (w 0x5040a283fb129d 0x27e62f48c1293c7 0x14c452bce3d1331 0x14141db8bdf0c92))) (q (q (w 0x18fc31c84dd0952 0x286c1578d7d0422 0xc74165886910ee 0x2a7408b810f1932) (w 0x662157c3190ca2 0x2dc581854702da 0x2bc2a3885a90ef 0x2be1568877036e)) (q (w 0x2cdc40c89970be9 0x1c34349821b122a 0x6d43e380930352 0xa4430582b315ea) (w 0xacc05785508567 0xfd41db8c990432 0x6da057c3f90c72 0xe1c32480b7030e)))) (q (q (q (w 0x188c6be826304c2 0x6d2159c2cb1426 0xeb41d7840b0532 0x38f44d34299981e) (w 0xace0e382b30532 0x3bc16c82b7015e 0x7408b8c99063a 0x3ac18c83f5055e)) (q (w 0xb5c54e810f0772 0x16a415940af8596 0x326407780af0c7e 0xc641fa82af003a) (w 0x761658a9d021e 0x240a057ce3d1761 0xeb43938af519be 0xace16582d705b2))) (q (q (w 0xc6408780ef015e 0x2a7408b8551055e 0x71a1fac2af0f8e 0xeb463786238422) (w 0x1a5445a84bd17c6 0xf145d88d4d1c7a 0xc6408780ef0596 0x1ff416c81170ad6)) (q (w 0x19441fa8117101a 0xabe54e82af0f8e 0x2a0c4628a4502e9 0x16942b681c71546) (w 0x74157859717d2 0xb2c16b82d90ca2 0x7654e802b063a 0x190a157c2690bd9))))) (q (q (q (q (w 0x14a429589370b82 0xe1c2e6852e87eb 0xfd61fa8cf30912 0x382432085211575) (w 0x19246f586468913 0xfd61fa83810912 0x23145718b330c91 0xabc2b685930b46)) (q (w 0xb5c16c865307ea 0x45c0878319063a 0x122654e801d0056 0x22d44cc8c870975) (w 0xfd415945c18ef6 0xace32982d705b2 0x21a45dd87cf050d 0xc7415982cb05b2))) (q (q (w 0x45c08783191932 0x2542159c01d153a 0x3bc16b82d911fa 0x21a471e801d022e) (w 0xc7424482b30f8e 0x7618c8a9d1932 0x2ba159c6691669 0x3643e343f581de)) (q (w 0x1e4a1fac3f50913 0x20143fe83e1107a 0xeb466f88190f4e 0x45c16c801d0f8e) (w 0x2a741fa89e5021e 0x280a00ec2cb0632 0x2a7c08d43f5878a 0x128c24545cd9536)))) (q (q (q (w 0x67400880ea8947 0x16a42f68a450ca6 0x4e22d4c63f158e 0x187c2d485cd0a96) (w 0xe1c0e0805317ba 0x1453d8169142a 0x17b41208aba80a7 0x10e45c6862f17d2)) (q (w 0x4e61dd8543085e 0x18bc2ef8be90bd9 0x194c09c86470c92 0x10141db83bb1092) (w 0x2ba09cc0050b9a 0x71c2a5c211075a 0x122407782cb0bc6 0x2ba2d4c3190c7e))) (q (q (w 0x16a42f282631522 0xb2c029813901de 0xc7400e848904d2 0x16a618c82d905ae) (w 0x16a455185df0d15 0x18ec30f863f0c92 0x9a416580530272 0xb5c18e801d0912)) (q (w 0x1d222d4c31905b2 0x1c7c402468b8482 0x5340b880931026 0x19043458531070e) (w 0x16a418e81390c76 0xc64244826900a6 0xb6400e82d70596 0xe042a58a148b53))))))))) (q (q (q (q (q (q (q (q (w 0x14c09c863f0b52 0x3bc16582d705b2 0x9a418c801d063a 0x13442cb401d8912) (w 0x442a7811a80a7 0x2c04251863a8237 0x35344718d3a8273 0x1403480408633)) (q (w 0x1a671e81508083 0xd3c0a8c8fb0d85 0x337c14c454b8826 0x440e0854b075a) (w 0x740a842998826 0x71c516834b0f92 0x2a0a8c2990596 0xd3c2134299911e))) (q (q (w 0x544213454b82a2 0xd1420981c682a3 0x23ec00c44138696 0x104c3e3854b084f) (w 0xaa45e9415182a2 0x104e3248531191a 0xe22a5cc5d038d 0x1da22d4c651156a)) (q (w 0xcac305871f8caa 0xd342d48c4f0a96 0x14c4209893f0a96 0x104e51686450c92) (w 0xa940ed834b1155 0x37f445381a88697 0x20122a5c96100f6 0x7ec3fe83170e2a)))) (q (q (q (w 0x152c0058a2b021e 0x323415486551032 0x265419380ef194a 0x14c417d8807059e) (w 0x43e1a28321125e 0x334180864118c9 0x18d419181b501aa 0x1bb2066c00b059a)) (q (w 0x24842a88055033a 0xbfc2b587a919f2 0xbfe32886470c3a 0xc040c781290369) (w 0x4a619182ff0c82 0x4a609487bb125d 0x201c17d884f0645 0x9e406687930252))) (q (q (w 0xaa408781e703d2 0x71c4ca8345191a 0x3362098a2d0caa 0x1a8c1fe88650d6d) (w 0x127a087c655126a 0x21f40d383e5093a 0x215c4cc84250c56 0x43c41988611052)) (q (w 0x1f9c32a877b0d46 0xcac1a6828b00f6 0x33462e82a104be 0x206c0a886510826) (w 0x3341a78c5c819b 0xbec64f80cc821f 0x93a094c3450646 0x19f431084c70266))))) (q (q (q (q (w 0x26540948345019a 0x43c1a581c6819b 0x5e462f40cd819a 0xeb41da810f840a) (w 0x4a61a78151038e 0x9d440289ef0d75 0x317c04085470392 0x281c3248793036a)) (q (w 0x2a4414882630556 0x6409380110fce 0xd3c0a880cd0f8e 0x1f0419140818252) (w 0x204213412981de 0x378a040c0cd0f8e 0x334361418f8d36 0x33cc2a7854c849f))) (q (q (w 0x191c57985df1c12 0x18846e989770c8a 0xd14066801111f6 0x17ac70640818102) (w 0x24c04187c70f12 0x242c0e3427980f6 0x61c47242ff840e 0xc5e1c18387125e)) (q (w 0xd2e0e381db1249 0x2a421a6c61508f5 0x4a44de43b58556 0x26540d884548253) (w 0x299438243fd868a 0xb2c1a28151131a 0x7419342cb991a 0xd161a78c49003b)))) (q (q (q (w 0xae016802b12dd 0x19e4486858912c5 0x1c447832912f6 0x71455c441385b2) (w 0x2fe0db80be884f 0xc8224fc4e30ab1 0x11dc5ae401d803a 0x150c4e1454b8772)) (q (w 0xef454d8a8e8b13 0x2e401a81b68c83 0x46c29540bb8176 0xa661ec82988237) (w 0x38f21eccd010021 0x153c42f40818102 0x18d61a386348d6f 0x2cea376c0070ded))) (q (q (w 0x17ac59f46f78bd6 0x1c5632a805a8e0b 0x102393c3b710f5 0x6b40c440418382) (w 0x181e3038ac88313 0x1a2a2c4c51b0b11 0x8f4561468b94f6 0x195e32b8a548e93)) (q (w 0x1da61cf8e3d0749 0xc9c2c984051589 0x1ea62d281e306a6 0x152a38ac6270e29) (w 0x38f4201454b8a9e 0xd261a48dd08807 0xfba3ddce3d11a9 0x24c3e343ef8226)))))) (q (q (q (q (q (w 0x1f26271871e8f83 0x254a3e7c07b1271 0x26c017483d82e2 0x129e08284a69093) (w 0x2ed2427c2911b01 0x9f242dcb49035e 0x1f1a127c8fb049e 0x9f603d809315a2)) (q (w 0x70c127834f021d 0x169464d8b30821f 0x43c42fc24f069e 0xecc4ca81c7021f) (w 0x2196548824e8767 0x98c3e38a071bd1 0x93c1a781c518ba 0x160419348698522))) (q (q (w 0x15a43ec869c90ef 0x21ee127834f10be 0xece127834f0765 0x31dc453c0850f25) (w 0x3641d687c70596 0x21ea46ac24f069e 0x15a434e81db10ee 0xaa4646889d038e)) (q (w 0x6cc04987c717d6 0x23540418793076a 0x21de127834f0102 0x4cc1fc85810a09) (w 0x213464d8b39064e 0x217c34e81db0ad2 0xd3c62e8beb038e 0x16043ec469d849e)))) (q (q (q (w 0x2b3c01c8e088b03 0x17b42c085bf13fa 0x213464d865307f2 0xd3c1938c5f0c2a) (w 0x2a422c0c85f049e 0x1f6612781c7021e 0x21a435d867111d1 0x93c1a787d9075a)) (q (w 0x20123ecc7e710ee 0x29946db88131c36 0x2abc58a834907f2 0x2043ec81c30c42) (w 0x1f6643b824f069e 0xb2c0e38aef181d 0x81413a86bb0ce2 0xeb40e487c70522))) (q (q (w 0x21dc3ec801d01b2 0x261a3ecc24f069e 0x49a42fc2910542 0x1f66127834f0fb2) (w 0x49e127834f024d 0xd3c3108c2712ed 0x37b40324869849e 0x29c2238423008a)) (q (w 0x3cc078867f0e12 0x217c3e386bb1a96 0x8140e3824918ba 0x20c43483ad0522) (w 0x6c43d3879308a6 0x72409387b9035e 0x1163ec824f069e 0x317c1d6840b140d))))) (q (q (q (q (w 0x7140e08c5d076a 0x1961278345069e 0x71c42681330b01 0xecc1a7832718be) (w 0x49e127834500ca 0x1f6409383fd0f71 0x2e92093c0450102 0xd2416784050bd6)) (q (w 0xc9c62481c3162a 0x1a74099c24f069e 0x1941d9812717d6 0x93c02283450102) (w 0x71c62e864c808b 0xd3c56e810f0692 0x4cc0e34065849e 0x31740f480cd17d6))) (q (q (w 0x194087824f069e 0x19602286c310ca 0x1f0a00cc0450031 0x643c387c500ee) (w 0x14c41da804502e2 0x71c131864914ca 0x9fc1658d7d070e 0x7410281510ca6)) (q (w 0x1941278865069e 0x35f45ab81ed0016 0x544329827f0596 0x93c1a7801d040a) (w 0x256a00cc06510ca 0x17b455d868b0a42 0x21bc13186490032 0xb2c6be81c7070e)))) (q (q (q (w 0x544102865304fe 0xd3c4328065003a 0xd043d24019849e 0x894195884d102e) (w 0x1b741be83a3098e 0x11600c80690102 0xe4432485db0e75 0x1b643a386e9008a)) (q (w 0x349434988210ce2 0x1f1c03480311a46 0xc600c85a90a9e 0x116602892312b1) (w 0x1f42032cbe5038d 0xe1a03bc7a101ea 0x33632887011242 0x51a087c0f51375))) (q (q (w 0x84013802d0e52 0x2f02093c11109ae 0x8ec32886a71afe 0x5dc028819e8267) (w 0x6cc01f405182f6 0x23020a8c147028a 0x84465b4177835e 0x2e9a127c1df0e0a)) (q (w 0x1145c3427f8ca2 0x2f8c13f81c7077a 0xb64529854f0ca2 0xf3458284d684ff) (w 0x194432383bd0bfa 0xce442342cb8b52 0xc621a2c4f10fae 0x202440b80f5080e))))))) (q (q (q (q (q (q (w 0x1ef21a7c3450fb6 0xd144048537168a 0x182c3d3834f0f8e 0x21741df84cb0c02) (w 0x194447d82cb076e 0xb7416c81190a9e 0x9fe5608a5304fe 0xd16300862f09ad)) (q (w 0xd1426085fd0c75 0x163c5c2863706ca 0x46417481c70ca2 0x27ea174c2dd05b2) (w 0x9fe13f82e90996 0x194432482631785 0x9fc0e380110b52 0x194413f8011049e))) (q (q (w 0x1c141088b54849f 0xadc3648d4c84ff 0x19442cb81c901ea 0xd1603880b885d3) (w 0x114c69787890f5a 0xbcc69687d5089a 0x9d413b82910436 0x1a5c46f88b10e0e)) (q (w 0x37d21b2c7d10d26 0x2d6c0d387ad029a 0xba43e8827906ca 0x72416c85a90a9e) (w 0x31ea13cc6510b2e 0x2bbc0ce42e984ba 0x2d6c3cb42e985d2 0xd143c142e985d2)))) (q (q (q (w 0x111c4a08797089a 0xbcc3d284071a5e 0x9d413b82910436 0x1a5c46f88b10e0e) (w 0x1e8404982e90d26 0x2e6c00285a904f2 0x7c16e8a5301d6 0x165c0e481e5038e)) (q (w 0x443e3865107a2 0x7e2a7824f188a 0x71c0f2ccbf0c91 0x163c2cb820b049f) (w 0x194400f86090996 0x584656401f8b52 0x1de446f8813100a 0x153c22f88fb0fce))) (q (q (w 0x82c0e388d91546 0x1824265858f0b2e 0x9d600f85a90ca2 0x7c2d48c570c8d) (w 0xc74165427984ea 0x70432885e31942 0xba62d486150c92 0x12c40f18053064d)) (q (w 0x294c32882e9038e 0x14e13c860104ea 0x9fc3e3834f0f4d 0x1922174c8fb048e) (w 0x85c0a382e91ae2 0x164430a860b038e 0xef45558597077e 0x2aac0e3421794d2))))) (q (q (q (q (w 0xef42628217042a 0x194453485910b2e 0x2452985a90a9e 0x14c5b880d701a2) (w 0x9e43008275003e 0xefc17982e8842f 0x77c2c780110486 0x90e32881c10416)) (q (w 0x90c0e38aab0595 0x16a42a78615042e 0x24300860b14a6 0x9e40298b7101ae) (w 0x1e9a00fc275003e 0x1f5c40287e70f3e 0x85e11a802480a7 0x3b2121c651038e))) (q (q (w 0x69a076ce53146a 0x182213acd250992 0x27b213cc48305ba 0x15c0bd42cb840a) (w 0x1974119828e85d3 0xc74266860885e7 0xbce32882f2863b 0xd1600380090131)) (q (w 0xd3e07580d11469 0x1e9c3eb80f51379 0xdf60c28a5e86cb 0x34721d9c5a90c8d) (w 0x12fa1dac0110226 0xb2c1a587c70b5e 0xb2e0e080190ca2 0x203a057c019015d)))) (q (q (q (w 0xd2c15381bb18ce 0xb2c07780af0f8e 0x2042a785a90ca2 0xed41a781c10032) (w 0x24c01841bb94a6 0x7c41a784ff033a 0x194414580110f8e 0x9944ba801f14a6)) (q (w 0x16a40e3864904c6 0x2012018c54f0376 0x153c04081f190ce 0xb2e34d82748103) (w 0x20603d80810fcd 0xa2c0188011154d 0x25d400c86510102 0x2c340e3864904c6))) (q (q (w 0x1f1a018c1bb0b52 0x3bc18e8c91015e 0x71c32482630062 0xc62d486510376) (w 0x153c040c8fb00a5 0x6ee0f087ca815f 0x1f5c3fa83351035 0x18a42ce81bc83c3)) (q (w 0x1f5c3fa881b0506 0x1dec41987e7101a 0xd2e0b081bc863b 0x182c0f0831d1025) (w 0x2d8430a88fb003e 0x4218ec54f0062 0x21c41b28a010e42 0x1f9c4028bf10506)))))) (q (q (q (q (q (w 0xd3e47d877911be 0xc721fec9a90f4d 0xc45b08615069e 0x14dc56c40318a9e) (w 0x445f2894a863b 0x153c01888fb00a6 0x441ae8064869f 0x2be018834f015e)) (q (w 0x13b427483e91961 0xa0c43389c7108e 0x1f9c3eb88051036 0x2d8430581e111f6) (w 0x21b2057c54f015e 0x271c3e3807b01de 0x20143f3818f10ce 0x28342f081c711f6))) (q (q (w 0x2bc55986510a9e 0x16a458680310b52 0x2be2d48b0c8063 0x5d402b8d431471) (w 0x25c0dc418f8716 0x77401b802f0286 0x3b40c7823b0016 0x9e4529854f0ca2)) (q (w 0x17f426584cd0062 0xba0a1c0110766 0x77401b814d0ea6 0x19c40a18b45070a) (w 0x132c2668e3d10e6 0xecc2fe80310022 0x50c51381ce8287 0x17f401882790a9e)))) (q (q (q (w 0x153c0e741438766 0xd920c7c03104f2 0xd3e1c2814d1c7a 0x37f440d8829107d) (w 0x814107884886bb 0xcac1ae4365854a 0x25ac0d88365075a 0x63c468800b069e)) (q (w 0x2bc01882790286 0x17f430584cb099a 0x21544b741438766 0x13341d985fd0286) (w 0xfac5b241438062 0x4dc0938cb6831f 0x182401886510022 0x4de3288d62824f))) (q (q (w 0xedc2f282410199 0xd721a7c00507ae 0x16a40c781270172 0x180430580af14a6) (w 0xec41b341278656 0x1ca421e81270022 0x220c1e78027077a 0x7c5298651069e)) (q (w 0x264c30480af0a9e 0x6c41ae41278062 0x19843d6418f9966 0x2c41b6899f0fa2) (w 0xef41ff844d08b6 0x63c1c382450bbe 0x153c52985a911f6 0x25ac077832b0062))))) (q (q (q (q (w 0x44461080af06ce 0x182c30482b70ca2 0x135c30080311326 0xc413c800b024e) (w 0x1a9c00881188163 0x49c26b80b1000a 0x81c10a82130c92 0x70413c85a9041a)) (q (w 0x2c601881431326 0x49e30488830061 0x7c00881110266 0x63e01881431326) (w 0x1f5c3d380931631 0xeb414682550f8e 0x2bc30482b70ca2 0x46401180290162))) (q (q (w 0x9e40a18993031e 0x288c3fa435d8062 0xd9e71e825506cb 0x3bc05788fb1761) (w 0x286c1b3436d8f8e 0x8c1ae829106da 0x9e40c781190052 0x2bc01881431326)) (q (w 0x357414883648047 0x7041a78883004e 0x95471e86490ca2 0x18242a785a913ca) (w 0x7c05780311326 0x50c01184d70162 0x1e640e888748053 0x13c4423418f8f46)))) (q (q (q (w 0x9540c7810f0fb6 0x29cc4eb410f9c7a 0x153c52980cd0bbe 0x63e2d486490062) (w 0xd761c3814d0d31 0x23ec1a7809312f2 0x19240c7810f075a 0x16a42a780290f8e)) (q (w 0x182c30482b70382 0x2bc01889930c02 0x8c26b80b1003e 0x196440d40298286) (w 0xa3414887d70fea 0xd3c441802d004e 0x264c0e085a90c92 0x444f28651003e))) (q (q (w 0x2c401184d70052 0xc405781430c12 0x19ec09940238a9e 0x1304093402982ea) (w 0x2c6423881a805b 0x25c0dc81410656 0xb401b81dd005e 0x131426384dd1c7a)) (q (w 0x180407680af0c16 0xa41c3823b14a6 0x9e401184c11326 0xa6018854f003e) (w 0x3b60e0889f1995 0x1ec71e827b06b9 0xe0409e819c824f 0x16ac0938bc10432)))))))) (q (q (q (q (q (q (w 0x7740178839087a 0xa453c802d006e 0x2bc00f84fb01da 0x130430484c5098e) (w 0xc42d486490046 0xedc2f240298ca2 0x194402280290a0e 0x2bc0188a530a9e)) (q (w 0x16a432480230382 0x95447d80b08053 0x21c438f402d8022 0x1eac07a846c808b) (w 0x6c402287db1022 0x81c017807b0136 0xb44b583ad0656 0x1794066821b13ae))) (q (q (w 0x131c26e81c10a9e 0x180430582b7098a 0x192400f80311326 0x130430487c70b52) (w 0x4428383fb076e 0x8c0578a530052 0x1ba443c87f4805b 0x26c13982ad1076)) (q (w 0x86c4eb802f00f6 0x70447d85e5019a 0x81414887c70022 0x141c1db83fb005a) (w 0x264c32480290022 0x130426384c50c12 0x153c52985a90046 0x71a011c0af0062)))) (q (q (q (w 0x182c087402996a6 0xda43e383ad0c8e 0xa412782b705b2 0x98c01240298022) (w 0x79411882d90c92 0x2bc0118029038e 0x16a4328801f0062 0x8e2fd8646803f)) (q (w 0x16a40f2801f0b52 0x159c1214025838e 0x19c464787ca8053 0x135a016c87310ce) (w 0xda409f83cd0262 0x186c2b483ad077a 0x17842f182630bf2 0x22b43248647161a))) (q (q (w 0x7c0e385a90032 0x1ec07788f88063 0x20e4145858b09ae 0x178c4ba8c2b0bf2) (w 0x38f432886490c8e 0x71c2b480110062 0x16a45a985a9003e 0x2d4c0144045838e)) (q (w 0x71c2d48011008a 0x2a8c2b44029803e 0x2ec2057c5a9008b 0x1e82058c7c701ea) (w 0x1f1c04980b1005a 0x1f2c00087d4805b 0x1f1c049802d0fa2 0x13c432b87f48003))))) (q (q (q (q (w 0x20243cf87da805b 0xb671e802d0fd6 0x376c33686e909cd 0x5840de877b108a) (w 0x1e6c3d584070cb2 0x1e943ce87a10f32 0x157c0578567005a 0x71c5868e3d04aa)) (q (w 0x940188029003e 0x269a012c54f0b52 0x17841318569113a 0xc8c07786491c7a) (w 0x2c344aa86470bf6 0x328c46140298b52 0x44c00885a91ab6 0xc40128029008a))) (q (q (w 0x9600f85a9038e 0x384c5158bf90651 0xa6012865103b6 0xb61538651183d) (w 0x194414485c70c91 0x94153801f0b52 0x1160868b988063 0xa2a057ce3d0596)) (q (w 0x2bc03d86490b8e 0x16a42a786510102 0x326c104802d0016 0x7c018820b040e) (w 0x94153822d0052 0xa601282a719a2 0x279a018c4f50935 0x18544fe80311302)))) (q (q (q (w 0x1f72018c0250b52 0x38f43f7878d1a3e 0x1f9c68f88048103 0x171c1c187931c7a) (w 0x153c32386490bf6 0xa6014801f0b52 0x206c41480f50501 0x4401887a70fae)) (q (w 0xd0432b40af8052 0x16a43d3881b1052 0x1f1c057801100d2 0xca2014c0310052) (w 0x15a40f185a90046 0x1a6012801f0052 0x165410a80230641 0x19440f1806909a2))) (q (q (w 0xa42b480250b52 0x13144704023803e 0x1e743cf87dc80d3 0x2be71e87cd0fde) (w 0x169462084c50c7d 0x1e841a587a48163 0x1e7c3f340cd8f36 0x1f5c71e80cd100a)) (q (w 0x942a781f5015e 0x1e22057c0230052 0xa3414882a71392 0x7c2066c07b0106) (w 0x33606687e71c7a 0x1f7443387cf0101 0x2c471e80cd0fde 0x2bc0088c2f03be)))))) (q (q (q (q (w 0x15a4012854f0ca2 0x2be011801f0052 0x135c26e887114ad 0x86424180450afa) (w 0x153c37b803b0016 0x940ef80591a92 0x194400f80290ad2 0x1160dc89188077)) (q (w 0x2c66fe8e3d1095 0x51c0c285ff0709 0x2c426e8c6309ae 0xd141e88037008a) (w 0xa346a4803b0132 0x77c057865100b2 0x7c01280290ad2 0x51c1be81b8806f))) (q (q (w 0x33bc26884c50292 0x84410782a70b2a 0x77c0578651006e 0x7c0148569004a) (w 0x2b045118bc6806f 0x33bc5a282551c7a 0x8c2a782910422 0xa42b481df015e)) (q (w 0xde01b801f004a 0x308c26b85f90c8d 0x164146809907a2 0x77c2d48651006e) (w 0x7c01280290ad2 0x21cc3388890806f 0x4dc146807b0077 0x2bc71e8651054e)))) (w 0x94014856903be 0x45803e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4746623645333385315636506356760678),(1,220453289410566),(7,53174921293828390166853875138845392906),(8,14966702233),(12,1581239),(13,70427603630808318149271692),(14,1121499123901980838),(15,1094498969232007348),(17,8966122040750132093108),(18,1094497319427408040),(20,8966176088345250627764),(21,1094484123408851079),(22,1004398935513636999),(24,9187573052624391037108),(27,41210997047052626864434574621909835920),(28,133605495619799),(29,102816283623438),(32,53199119357152700186869899),(34,73450471757825081905373329),(40,66498963696978243997565074),(41,981886985563209856),(44,1071953480082833547),(45,9150621010532305518720),(50,1058470169327034536),(52,9187573050975123595463),(59,981884784526180375),(64,981890284366463040),(77,11678122127),(78,117659959230615),(81,3357685765020355543055),(84,828762948696744074),(87,8966122040750132117684),(88,12886081624),(93,515041091276016251770177159303),(95,515041091276016255618669183112),(97,213310893596689),(108,12550856879),(118,106114617516185),(132,25993897478173524536410118),(141,544759813427459538689281114246),(142,1099011914104004786),(143,15772377293),(148,6789226048229694988314),(156,9187568539678109270162),(168,4381495708741934918596408827347078),(171,69521425977625283500105928),(177,3320675157441081655311),(185,67103500542408130997485714),(187,869290946961055897),(188,1121529913314517161),(193,47189460052425859839010432891090083866),(196,534852967607865303783185719431),(197,128655343083563),(198,3408064),(209,3800425643781877055505),(213,856757880895007686586844528662),(221,9150449853955188408377),(223,222104838832168),(231,981887535050621074),(233,1058468522676854957),(240,136352328237113),(242,120958829871277),(249,136902151184556),(253,16644751449),(254,108816532174561988473061446),(267,589330491578065396123341004968),(275,32340684347767820887670790),(278,1058442681200550027),(300,1414190210337841178),(311,130845172359183),(314,1288149352678916110),(318,1071985915743019023),(319,1040455770481967273),(321,14631256091),(331,99517682008208),(332,1094477526070386822),(333,4722884429266077171738),(334,1918682085339255078928),(343,131407344877615),(345,3283912300070531317766),(346,8634112159971199967296),(352,11437247068317056942099),(356,34456525915544702910005266),(367,1117025764199833772),(372,981886983751221391),(375,15975456864322124636174),(376,9187451429043555442842),(377,70730388533078430749868174),(383,842274846687944858),(386,7302553858654304744000000899833896),(395,914333540841504929),(396,40686628233238),(397,29058318350),(398,70374851567645),(413,11806492703664504217625),(415,599232500440088165882096926854),(417,16624574905800796888285198),(418,9866182799),(420,1121522763334852776),(422,136905507029169),(429,136901614207129),(437,9150454355355390812312),(442,15503966254),(452,1071953479747092526),(461,2250764014361208225820),(474,1004420926685913241),(480,70374583246870),(483,12619077197077225750535),(485,100957333674372041076719688),(492,8523400165938068603033),(496,14362542169),(500,70374851715098),(503,9187514494831434252441),(504,7416487435122425118868),(506,12618090917005437362198),(507,1094495120471548039),(510,106115221397528),(513,73148646198845033249505318),(516,8634076146574324023435),(517,1067450430144184464),(521,1094506113641406611),(522,128657693294795),(531,1089973926376087722),(539,576511335945920571),(541,66800826302568819349110920),(545,62870636662092568835793031),(554,869295895300391056),(555,9150661521487938240640),(557,1712272),(558,4362534960),(560,27506272503542194532073478),(561,34759827421229969580310534),(573,16376479921),(579,121510397894811),(580,12550856750),(582,116010826260627),(588,931043344366741608341088698420),(591,1585337445699518551),(593,1103514964244193426),(595,1540287703248683063),(597,4722848400468722704410),(607,3506368),(612,981886983817609243),(627,792375319292005981896594251817),(641,136354006221005),(648,1558296054712647739),(668,15717659162145441464860687),(670,3431499767861029175324),(671,16711901397),(672,121510733349021),(677,120410953392282),(682,69521130654015936266649614),(690,55011732994507992415272974),(696,12415672380),(697,35738087776304),(701,131407344902371),(706,9187577554025263595719),(707,1288149352678916118),(708,8929219547604024778902),(717,792353563128780953340575490104),(720,1094492369746043058),(723,75264561364439886183399594),(724,133605629862103),(726,74961592138866218084008086),(728,15435751495),(730,75264561364439886183399599),(733,1630433370859986986),(736,67103463356140921245327382),(740,15906463915),(741,19193315345),(742,9187455941986816770182),(743,100953497265085985509793806),(745,1062978719843737770),(769,224306345377817),(771,8966135554849025515698),(776,490934144315260968),(777,112443752355270242096021554),(779,1121515066753458342),(780,1121529912375025817),(785,128105185681580),(794,100617461899411),(795,1071962826737049773),(798,1121523865061097589),(800,75263823593769874975285383),(807,3473536),(811,990858444381102136),(812,66524816007216),(813,213856219643910),(814,71939720181062681064751242),(815,216055242899462),(817,213308745809960),(818,213310893555784),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,3449143),(823,183623811121199),(824,3514655),(825,3547451),(826,837769592356388891),(828,133605830647955),(829,119857237680263),(830,136903694672053),(832,3547409),(833,8523413698179507732623),(834,3449113),(835,160950038792278780000107315206),(836,3547417),(838,3416349),(839,3547421),(840,828762948495417479),(845,2351232),(847,32038452888361113923944458),(848,220455571390504),(849,3539072),(850,3186983),(852,218258695880776),(857,7564079388915934544008),(859,1094495670428688586),(860,4722830383870988599310),(862,3547439),(864,136904634466517),(866,71937986182620551390273670),(870,43985162911758),(871,297140369993872321539377389615),(873,3547447),(874,134702188298408),(875,13355960682153648021546),(876,3416379),(879,1693419988129865753),(881,1053964373293752467),(883,8966104026351018393747),(885,193522637168717),(886,1035948325248360595),(887,3547457),(888,222656742391880),(889,3099395317538511470598),(890,105563585749051),(891,1040428282691068039),(892,11806492703664504242205),(893,224306009833544),(894,14462706768234112671750),(899,3481935),(900,3514703),(902,216198623455789070),(905,188572150399041),(906,1035949972367917177),(907,3514711),(909,216198623455789073),(910,3383643),(911,544999332760977464),(912,106114617417873),(913,3514715),(915,999917328266371207),(916,71937986182618902122774670),(918,70370489188366),(919,3514721),(920,1053945129088696492),(922,15973335193),(924,3449191),(928,3874275662226906292268),(929,117659959230487),(931,3416427),(932,8929093429219856605355),(938,8781492448434943303819),(939,2353044271366085089298874074783786),(940,3449203),(946,14161502355),(948,175926223011888),(949,70373106745400),(951,4722776358820086472733),(952,75264155666690047064072345),(953,43985431379982),(954,70373106745392),(955,576511335207616526),(956,3408000),(957,3440768),(958,67103500542408131936305166),(959,576509136654090262),(960,1842129483595890698),(968,869295894763380881),(980,1121523315976364201),(989,8486367065094702358570),(991,819750799357165583),(992,1425423),(996,544999332760969272),(1007,1117010367815032890),(1012,1932094823784398907),(1019,999919527357014173),(1021,824258249557745814),(1023,34458333921665899053891631),(1027,16376479925),(1034,1004420377198420115),(1038,26391433527322),(1039,1094495120471548102),(1040,3383583),(1041,2629919),(1042,2941231),(1043,4722659247085215490062),(1044,16644243545),(1045,157236270161942),(1046,102816283811987),(1047,116560246309013),(1048,12550815771),(1049,3449209),(1050,3088705),(1051,1094503917571219657),(1052,119311441690777),(1054,986391134678147211),(1056,2892063),(1057,842272097640358027),(1058,3383424),(1059,576527280542253112),(1061,8590655568),(1062,136905506881720),(1063,1071952929722081295),(1064,3481959),(1065,4722884455657577693222),(1067,576527279736946744),(1068,986391133134405766),(1069,106114348982425),(1072,3547423),(1073,4908912643605091443856000754811030),(1075,70374851567630),(1077,11142297321521979711530),(1080,14631010397),(1081,3506304),(1086,157236270161934),(1087,92919940562998),(1088,11142315338119512449038),(1089,1094477525801844870),(1090,11437526296992653131814),(1091,999917328803635350),(1092,91276150149420264703877134),(1093,1062978716488294539),(1094,1121523862846480534),(1095,12550594707),(1097,157233853964302),(1098,837771247731761298),(1099,16375980203),(1100,1121523864993988761),(1101,136905506832562),(1102,1040432681274704047),(1103,106115288629401),(1104,2892097),(1105,2744448),(1106,31133049948863736691679246),(1107,9664061455),(1108,4722780864069048614938),(1109,8228076619823022727334),(1110,120959232483488),(1111,8781690611216795689130),(1112,3481903),(1113,4243142982560129671197),(1114,3449175),(1115,497712046973484638866670493838),(1116,396364600662482970),(1117,2547999),(1118,1062972122304307378),(1119,4722830383871055749134),(1120,106114617548960),(1121,1040432131183337622),(1122,14832853192),(1123,1117010367546597430),(1124,1121530462063755417),(1125,1121530459983323305),(1126,1121496924475826326),(1127,869297544769192109),(1129,58337496888945382551404692),(1131,1058466322714157231),(1132,136905506963634),(1133,1094504467595583658),(1134,15827824379233628250182),(1135,3416411),(1136,136905507012824),(1138,995407130629849244),(1139,12765664862997775466522),(1140,157234122432526),(1141,396364600662237198),(1142,1040432130981970062),(1143,66196252509633430609363084),(1144,23623311433),(1145,8781492448984833335435),(1146,216198623187353614),(1147,1035930179346415643),(1148,8590114830),(1149,2031745),(1151,842274297670213779),(1152,104576326562183575138156550),(1154,8634076146023963771018),(1155,8486484158686758821927),(1156,1058470171944280203),(1157,102816753819802),(1158,16040878255),(1159,1918659564040838266886),(1160,113643749955256794804297784),(1161,13208332681418425950255),(1162,3416435),(1163,11142315338119445266446),(1165,455612715245090992391564951686),(1166,1121529913650462902),(1167,1116976274834137143),(1168,1071985919098314891),(1170,71939720181063231424790694),(1171,1802357),(1172,999919527894008008),(1173,8191340775256492564627),(1174,1117027414004408500),(1175,14765433011),(1176,10552519497144875737110),(1177,3481963),(1178,8120893520),(1181,4722848401019082522671),(1182,126456051392551),(1185,1089987120515678387),(1186,105562780344367),(1187,95667175825457),(1188,11437499272096353927190),(1190,999917328870465671),(1191,121510599164104),(1192,599233709365912283561411625098),(1194,1116998273120706712),(1195,113643749955257344492765209),(1197,121510666264714),(1198,1121530463070650568),(1199,1121515067424448672),(1202,8486326530506415587462),(1203,17833685210871661313736710),(1204,6383294111765882896523),(1205,9150454355355659141272),(1206,252231818856939545),(1208,136905573728361),(1209,1094477526070542490),(1210,130304208887976),(1212,1053939631262097546),(1213,133603213631642),(1214,8966117539351138853014),(1215,1058467972921270426),(1217,136905573990569),(1218,999917328870744214),(1220,73148793777319922036564137),(1221,576510785988304918),(1223,999919527894032538),(1224,157236001456153),(1228,8590688344),(1229,576511335945879578),(1230,576519582350270546),(1231,252231819058135054),(1232,1089973926577488042),(1233,7505387856700126030729720984199195),(1234,109413823348873),(1236,106115221397657),(1237,576509136183967766),(1238,576509136183967758),(1239,70374649970705),(1240,157234122432534),(1241,47833453641753),(1242,8590319642),(1243,1071985919098839245),(1244,102262299353139),(1245,576491542320398358),(1246,8590147606),(1247,32947176530036429013794822),(1248,391843957598208026),(1250,576517383058546710),(1251,70374851567638),(1253,1067482319538315442),(1254,1040432130579177622),(1255,100616656593031),(1256,1998941),(1257,106115221545105),(1258,576509136654090295),(1260,576493741612089370),(1261,576493191252230170),(1262,4722911466257004249113),(1263,999917878962176135),(1264,8486502191785355919560),(1265,66800678634040638034854036),(1268,157236001693722),(1269,4317051569790144544820),(1272,133605092925618),(1273,1288077326143430681),(1274,75264635318068610969821394),(1275,16376307923),(1276,1058470170803527855),(1277,136905506963666),(1278,136905507045596),(1279,11585037213481465954351),(1280,128652524871706),(1282,1558296054712582203),(1283,16712098028),(1284,74961924229805188339589286),(1285,1396163716999209010),(1287,1914086472320417806),(1288,8590688336),(1290,842273746907775115),(1291,19193348113),(1292,8781708621217057087630),(1294,193519952724033),(1295,10552240255272455733265),(1296,2351296),(1298,186368428949510),(1299,106114214764697),(1300,12953452601),(1301,118209782145162),(1303,999920078252826651),(1304,8228225255655572308142),(1305,8523395679382683443335),(1307,999917878962077719),(1309,1666466560019808338),(1310,157240565358647),(1311,999917324843294803),(1312,999917328870269063),(1313,16309256405),(1314,14832697501),(1315,8117382631936224346265),(1316,26391433527318),(1317,73148203422957272563351750),(1318,6899861494274374975636),(1319,9187550532427432255689),(1320,9187320823554715820205),(1321,133605831139541),(1324,96722736381154323641933880),(1325,183624683593798),(1326,9150404801458388541468),(1328,8117490718327281238161),(1329,224851335962630),(1330,15772475614),(1331,106114416091289),(1332,1071983720075436198),(1333,1094495669891588250),(1334,120409074057373),(1335,106114617385105),(1336,8523395679932774531207),(1338,1396214294534086678),(1339,133605830910133),(1340,102816082534539),(1342,73148203431966121018425546),(1343,1540287703315832914),(1344,8633918497494803005611),(1345,129205167038618),(1346,73148535482366097423524041),(1347,1666466566462398514),(1348,999920078253408331),(1349,8670933587779829063819),(1351,8191327264457543311495),(1353,71939646596776408078729384),(1354,8929061901822569136274),(1355,9187519002281500024982),(1356,1540294300318351379),(1357,136903762043084),(1358,842273747645841542),(1359,136903761952921),(1360,1121502421899804825),(1361,15772385453),(1362,1121523865061171353),(1364,8966117539901095518355),(1365,14765629613),(1366,5050894465311299362994449282572462),(1367,136904768413877),(1368,16711909557),(1371,9150625516330956480680),(1372,1089973926376145066),(1373,1090000867967975594),(1374,842273746773524627),(1375,15839486109),(1376,16644243548),(1378,1121523865061089449),(1381,576524531696025650),(1382,1094498968963309715),(1383,1121529913717514440),(1385,157233853972505),(1386,1067475172176052429),(1387,1121529912576647383),(1389,53199119357155448965939336),(1390,1121529913314574513),(1391,112443752355270242096283730),(1392,16376488109),(1393,136903963279560),(1394,1842129483596013582),(1395,8191340768109532520602),(1396,1117022464725639347),(1397,121510666248348),(1398,13208413748962376736809),(1400,157236001693710),(1401,106115221397649),(1403,121510599155912),(1404,106113610752145),(1405,8966117537701804040339),(1406,1288079527045980215),(1407,13208332681419164295238),(1408,1089990971155439762),(1411,1121523865060974745),(1412,1121523315305160857),(1413,1117025764199792812),(1414,16712098012),(1415,12618090910408166268950),(1416,12618090910408166268998),(1417,1094477524124123270),(1418,136903694680245),(1419,16712040629),(1420,252231819058159630),(1421,16309256373),(1422,576493741612023834),(1423,1121523315305357481),(1424,8929061902373466005673),(1426,111611974123661),(1428,9150679564477508681926),(1429,102816082509963),(1430,224854087524358),(1431,1747432393037717551),(1434,224306345467980),(1435,120409073991837),(1438,129205167055002),(1440,133603213615274),(1441,71939757254718455561928842),(1442,1094477525533565062),(1443,106114214731921),(1444,106115020071065),(1445,8929174493463661822102),(1446,133603213394067),(1447,3506241),(1448,990879889489027212),(1450,1040428282691272873),(1451,12550750355),(1452,128108541304966),(1453,157236269916174),(1454,999919527893991578),(1455,954879131560116373),(1457,1103514961828012178),(1459,8191327264457341853834),(1460,8523382168583801094294),(1461,1058470172212813997),(1462,8191340775257029165206),(1463,98416425255046),(1464,8966135548799832473746),(1465,102816619380883),(1466,8486502191235264069766),(1467,999917878961627271),(1468,1094498968963571890),(1469,1094498968963571893),(1470,101716906614955),(1471,73450582456316567458594962),(1472,1040432681274695830),(1473,67103463630901187894788247),(1474,71939609680754869359984774),(1476,1040449725651321031),(1477,842273745968119942),(1479,111829918476942290041921591),(1480,576487143736950822),(1481,11437499272096421175334),(1482,990912328102002771),(1483,1049460773398061206),(1484,55616380669045303061651592),(1485,1071983720074961031),(1486,981863892194385942),(1488,968376736504135827),(1489,1089992620221554834),(1492,13651113095330943262770),(1493,1071985919098724522),(1494,134155385659603),(1495,414381199000559638),(1496,8590319638),(1497,12483526683),(1498,106114953076896),(1499,1504328725218017294),(1500,17531121683048928624328710),(1501,106114953126063),(1502,55012618834602977764950150),(1503,8818534579561804955823),(1504,1071959527463968938),(1506,133055739748507),(1508,136355684122804),(1509,824256600088977543),(1510,8781690634858845749382),(1511,8966189605742276296870),(1512,999919527893639322),(1515,129757339148491),(1516,995415378779332754),(1517,1098981125161058475),(1518,16376479916),(1520,71937949244090909535092874),(1521,1071985919098577069),(1523,102816082665626),(1524,1089998668676251814),(1525,15772401839),(1527,1099011915781652655),(1529,4722659249834464329753),(1530,15503966383),(1531,833266548525547670),(1534,1504261105521393734),(1535,1504261105521393678),(1536,73450730043779953600913542),(1537,968374537145409671),(1538,8670987648018593210506),(1539,1058473471284658342),(1540,8929066406522781909138),(1541,70374918406161),(1542,8486321992267675230262),(1544,869297544567840928),(1546,8781708627814932406441),(1547,102814874558598),(1550,67103352950441142543122578),(1554,8966158069546815512711),(1556,8670969634721742692491),(1558,102266997989527),(1560,1121514516997619865),(1561,8120885328),(1564,136902151110825),(1565,1094477526070435974),(1568,1121523314097250473),(1569,1121523315976298665),(1570,1040455773166362759),(1571,134156257919133),(1573,9150404799260976144438),(1574,1504330924509675534),(1575,136353804386393),(1578,252231818252861462),(1579,134704335896755),(1580,14315218372491477352488),(1581,8597218688323234226386),(1582,106115221545133),(1584,157242377830447),(1587,8117342099539577962640),(1588,1071984816164249742),(1589,9187478466036227449016),(1590,102816485163155),(1592,8634098642579275219111),(1593,842269349062525062),(1594,136902150979737),(1595,106114953126033),(1596,75263159357832243644145800),(1598,136902150955161),(1600,175926223011896),(1601,73146875099735434166681735),(1602,106114617442449),(1604,13208386729564038815782),(1608,71939831077705953421156518),(1609,1612345848116207654),(1613,136905507012792),(1614,1121529913314574503),(1615,9187577528183787217046),(1623,1630361895557619754),(1626,995384038738034832),(1630,968375087236792473),(1638,136902151102633),(1640,129205167063215),(1643,224852074258438),(1644,1841985993033531402),(1646,1932092074401251350),(1653,74962034941773935120048280),(1655,70730720759141332610760839),(1667,71939609680763665520074886),(1670,71939166783244619765596315),(1671,11437499272096421175318),(1673,1076490618572988554),(1674,1004423126850265222),(1675,70373710807054),(1676,1094495120404078731),(1678,824254950418882710),(1680,102816082665619),(1681,119857236893723),(1683,136904835825849),(1685,963872585039691799),(1687,190222692999197),(1691,1094495120403939478),(1692,1094495120404390089),(1693,183623408468015),(1695,1396163716999208998),(1696,1288061932712206361),(1700,118207768879242),(1702,19193520150),(1709,8744797145060078903469),(1715,1040432681274515591),(1716,6863017558368784269427),(1717,10847144907794660253719),(1718,74962182506741865060286606),(1719,1058466322579603590),(1722,8781708649254805168267),(1723,1914089222441812010),(1725,213858971246598),(1726,98967926169768),(1729,106114684526745),(1730,4827792911429812183138106617438374),(1731,869292046606901401),(1732,106114617417881),(1733,1121529912375124149),(1734,213858702778378),(1735,6530926612800183943316),(1739,38687876996188294187540502),(1740,1558295504352665629),(1741,4362567728),(1742,8117288054694580789395),(1743,12416589889),(1744,4722884429816101527578),(1745,157233853874183),(1747,767614100285683728870908674075),(1748,2176950012070290743302),(1749,136902151151776),(1750,4362567736),(1751,1121529913650503862),(1752,13430860047556110811178),(1754,109416974248172158869528623),(1755,16376357064),(1756,222654258888719),(1757,11142099159290017587238),(1758,950361788171845811),(1761,73451025250240728497700998),(1765,13651108587333000773682),(1767,136905506619549),(1769,16712024245),(1770,65289410679054060817121425),(1771,1612380482799722566),(1772,1121523314298642585),(1773,576519582752784426),(1774,4722884455657577725994),(1777,157236270161967),(1784,193528878596176),(1789,1121515067961442473),(1790,1179729),(1791,108203104088588605979025455),(1792,16643727447),(1796,9187577548526832779416),(1798,8781492448434943303822),(1800,157236001628185),(1803,14967038042),(1804,136903694655641),(1805,58829979230222),(1807,3431499767311273361436),(1808,75263602025642968384438417),(1810,1121529912375017644),(1812,589329584920792334981152489639),(1813,6899906536868456636566),(1814,101717107900569),(1822,1572993),(1832,224306613780509),(1833,134702188167317),(1834,14631010331),(1835,69521204589670402100478086),(1838,4722848401019082498074),(1840,19647221518752543628550150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11401b84dd0161 0x1ec441803a806f 0x854394805919de 0x38f43288037041a) (w 0x15a401281df015e 0x310201bc01f0052 0x9401b85a500d2 0xde00f80290ad2)) (q (w 0x9ac18682b70e61 0x1a543a3866d195e 0x3d441383330d26 0x204c3d387d718c2) (w 0x157c2a787f5100a 0xa471e80250382 0x443e380af003e 0x1f1c0498023006e))) (q (q (w 0x17ec3984023806e 0x31c46c240298c8e 0xde0e086510ad2 0x8c01280ed0021) (w 0xec2a780528077 0x8c00c803111f6 0x19242fd89ca8063 0x7c2d480310c8e)) (q (w 0x2d144388ac08063 0x2d541d68ceb19de 0xa430a82a518e2 0x7042d4854f0c8e) (w 0xec0118019004a 0xa600f80310ad2 0x201bc2a5006d 0x642f78b0d11f6)))) (q (q (q (w 0x15a42b78029006e 0x7c2d4854f0062 0x601d8023004a 0x600085a91635) (w 0x66200fc10d01c1 0x4329402380a2 0x14ac5d1852e804b 0x17444ba85d88053)) (q (w 0x17dc15b88c28063 0xde2f7855f0ad6 0xd1c31a86910015 0x11608287d28077) (w 0x1352028ca9f1549 0x16646eb405389fa 0x266452880c80d3 0x12ec25c83c50089))) (q (q (w 0x134125869e815f 0x60a058c37b06f2 0xa141c340cd87c6 0x43e44781ce81db) (w 0x260a093cd230991 0x24c1c441318c2a 0x1e22099c65100f6 0x21cc0828671142e)) (q (w 0x28a46874137937a 0x2fa209fc6950cda 0x249c5c741418392 0x3440cb4143922a) (w 0x1f420c1c2e501b6 0x31a43e341858cea 0x194447c8d4d00f6 0xe1a0c7c8730ce2))))) (q (q (q (q (w 0x251417741978cf6 0x359a0ccc7f51c7a 0x3342ac41b986aa 0x1cac1d283a30ab6) (w 0x1a4c410868d0dd2 0x138472840cd8722 0x30020dec55b143a 0x2ed20e7c0070002)) (q (w 0x76e1c2838705a6 0xcc45978dbb0cc5 0x22c35c41dd865a 0x3fc16041e38446) (w 0x11e427b84d481ff 0x2d9c53441f18002 0x159c00083cd106e 0x152452141f58bce))) (q (q (w 0x1f942b087e28413 0x85660687d48417 0x1804250851f0a99 0x27043eb42198c8e) (w 0xe1c0a687fd0447 0x90e19582b7112a 0x114c0418a0f0d2d 0x179c5e7424f8b96)) (q (w 0x8be358822e84ab 0x9ae2a7847f1481 0x2bc413cc97b0f99 0x71c0bc8c3884f7) (w 0x58428a41799682 0x1c641428188d2 0x2e6c0f58d6c8583 0xb2e30587c883d7)))) (q (q (q (w 0x2782186c21b06fd 0x41dc84f508f2 0xd3e07a882a8697 0x134a1aec45f0a21) (w 0x1fc6bd43658b0a 0x36a203fc1a9034a 0x216c1c343678676 0xde66d58bb486db)) (q (w 0x6720a0c3bf0281 0x114437d437d80ce 0x180c4cc884b0a66 0xe26439872f0dd6) (w 0x56c4de80c90a29 0x12f21c5c8730e46 0x1dda1d1c3c509c6 0x14bc29484010a62))) (q (q (w 0x1cac6f88526874b 0x69c3b988210802 0x30421d2c3a5029a 0x8f44fc8ab9062e) (w 0x172432443178032 0x11ac07e81aa8767 0xf8e29886568357 0xa1a202c2f71185)) (q (w 0x7a438a44238436 0x814603443d83ce 0x365c3b5446b8422 0x11b61cf8e3d137a) (w 0x255223cc0190fe9 0x64123800b0216 0x126e2f38dc2848f 0x17da250c4011345)))))) (q (q (q (q (q (w 0x196c35482bf08ce 0x1774308874d0e9e 0x12c00a82570406 0x322413b8b9107be) (w 0x193c42886a30d7a 0x376c2108779122a 0x228c5fe42bf8ac2 0x20c2e785ca88cf)) (q (w 0x95612a88188963 0x130629985350cc9 0x66a262c91d1031 0x2de440c44c98a8e) (w 0xa6c5178aca8997 0x23ec39644cd8586 0x18dc0f9814d00f6 0x9400c8743075a))) (q (q (w 0x13c600c87d689a3 0x1ff415b85651632 0x641d6832b004a 0x134603d84d1070a) (w 0x81c1c085a1038d 0x134414642ff85fe 0x18dc5e0802505fe 0x68c3c442ff875a)) (q (w 0x155404b8b191896 0xadc44187430aca 0x3b41c1814d00ae 0x17ac3fe807b050a) (w 0x17941db83d281db 0x181c0058649005e 0x23aa0d1c3810cf2 0x1ff42b28b191896)))) (q (q (q (w 0x13460418788850b 0x1b4438b8c4f0979 0x1ff414284d11416 0xf4c45b80190e86) (w 0xadc441802f077e 0xcac04e81a3070a 0x2f7430a889f0032 0x29dc0e38213040e)) (q (w 0x3b4143823b075a 0x2f740e38615040e 0x33441d6832b113e 0x642f5890d14ee) (w 0x121c2fe8646805f 0x34841218382813b 0xeb400c802f0462 0x18dc44f82fe805f))) (q (q (w 0x2f6a017c3ad005e 0xa840e38b410c3a 0x2cf2017c02f054a 0x146c53240ed9516) (w 0x15ac076800b032e 0x8f40c38b57062e 0xbc3238bdd167a 0x3b615281c71822)) (q (w 0x643fe88fb026d 0xe140a686210552 0xa940e380ed05f6 0x268411e82de81db) (w 0x6407683ad0b6a 0x8c421340ed805e 0xbe00c802f01da 0x1e9c3eb893d12d9))))) (q (q (q (q (w 0x1b8c462865114d2 0xbc00c87c70656 0x37f404986cc81db 0x26941ea83eb0172) (w 0x194c2f68be9077e 0x15b404f80ed0aa2 0x1f1c3a18007075a 0xd0a05cc02f0032)) (q (w 0x1f1c45387d7127a 0x97411b80b881db 0x225c31886490472 0x71412f8bc906c2) (w 0xeb4604800703de 0xbc00c842704b6 0x22f42a840b98382 0x22e40a0896c826f))) (q (q (w 0x643eb87a709ca 0x4dc32985ed0f8e 0x18c411c802f0ffa 0x97c5e48361112e) (w 0x96c1d6832b038a 0x109c05c8381029a 0x18541b540b98032 0x4de00c889704b6)) (q (w 0xebc1d88a5112d5 0xdaa0a0c1c50032 0x643248b0d0816 0x27043ed41978382) (w 0x191415b860b0f92 0x98c0a685310706 0x22b45da832b06c2 0x1ff41d783b103b6)))) (q (q (q (w 0x68e00c80b9038a 0x21840edc7bf034d 0x18ac3b681ef9382 0x1f22109c65509c6) (w 0x8de12f86490a62 0x1ff410982b70706 0xcac0d181b3005e 0x8dc1c342138032)) (q (w 0xcac3fe8213029a 0x127c0f787328427 0x23ec15b8387029a 0x191c08e88970a62) (w 0x2e43fe82130c16 0x68c0d9802f0032 0xd8440d83610656 0x7be47d869a823b))) (q (q (w 0x640f789e903b5 0x98c1c38a07029a 0x6cc08e83ad04b6 0x2e401787fd0346) (w 0xaac65a8196823b 0xe1c0a0802f075a 0x65e05c811d026e 0xcac1c3814d0445)) (q (w 0x4dc1c182b7032e 0x643fe80b9023a 0x24742e381788173 0x18545038bdd1b5e) (w 0x3b208ec0b90032 0x61c2358385056e 0x18fc28281b507da 0x834256802f0e86))))))) (q (q (q (q (q (q (w 0x30e4156821b0422 0x2ae45da80b9038e 0x5e6310811d0032 0x1cc4122800905c5) (w 0x643108ab902f2 0x5e608e80b9005e 0x71c61c820d1195 0x38220cbc0b902f2)) (q (w 0x65e0bc819705ee 0x33e25780cf01d1 0x6d2074c3590601 0x3a40e38c39055a) (w 0xe0c1bc8187019e 0x2e40bc8197070a 0x86c38d8792819f 0x643e38ab11572))) (q (q (w 0x47400c802f0e86 0x71c61c82ad0522 0x33e05c80cf1562 0x6455c89a108a9) (w 0x1d0c47d88f881d3 0x1f1c0498019019e 0x3e43eb40cf805e 0x81415841798f4e)) (q (w 0x227c1d781b3075a 0x65e067802f0172 0x68e067802f0e69 0xef41ff84dd1359) (w 0x116c04986010c36 0x1f1c2df85df1bfa 0x51c33d812083b7 0x1794729850315aa)))) (q (q (q (w 0x23ec0a681db17ba 0x164c2eb85ec83b7 0x192432288e50bf6 0x65c0088a6703b6) (w 0xac410782110346 0x4741c1809d16ae 0xbc14b80191572 0x227c1d781b3075a)) (q (w 0x19ba04ec0cf0172 0x37f40d386970e0e 0x1f1c04e83bf0126 0xbc1d781b3029a) (w 0x27605c80cf113e 0x1f1c04e821b1039 0x227c1d68291005e 0x2760a680cf0172))) (q (q (w 0x4763c481051491 0x1c6c0cbc1050fad 0xa443e38019023a 0x6cc04e83870436) (w 0x33c44f83ad075e 0xbe3fe802f0172 0x1f5c3c980850131 0xec41a68ab8810b)) (q (w 0x640c588fb1ba6 0x238204cc21b1c7a 0x61c54d82190af6 0x18545038b0d0872) (w 0xe1c6e98ab9004a 0x38f400c88fb005e 0x62c04c821b013b 0x21ac4128dfe8133))))) (q (q (q (q (w 0x244bc40b992e2 0x11ec6e98ab916c6 0x33e1a68e3d0032 0xd340678dd305c1) (w 0x9a471e801911f6 0x2a6c00084d4819f 0x1b4c18880f90ffa 0x27ec2af85b90e96)) (q (w 0x274616889501be 0x281c21c85db12ea 0xbdc19582b7161a 0xd7c00c87d71026) (w 0x38f447d83610f4e 0x6c407a80ec823b 0x153c54983d715d6 0x18c426b84d50ca2))) (q (q (w 0x25d444b86490c66 0x169c0e38007111e 0xb841718943005e 0xd843d3811d0ada) (w 0x6447d87d706be 0xec415b809904d2 0x33c71e83ad05ee 0x1e9c07a88f4819f)) (q (w 0x476304881881db 0xba0d1c61d1031 0x2f220edce3d004a 0x36d446c41ef8bde) (w 0x1f9c3a582c31032 0x33c07a8b190636 0x643eb88130656 0xeb447d83610f4e)))) (q (q (q (w 0x223c08c420f9c7a 0x18cc5e284d513be 0x97c44b81370c92 0xbc1c183850e62) (w 0xeb447d8361041e 0x33c1348e3d0032 0x2a041c141378ca2 0x84e5e887b8841f)) (q (w 0x117c4ff8153100a 0xb0c1bf85f5029a 0x1f5c1a688190fce 0x194400c881311f6) (w 0x245436c847b0c16 0x26414882730d6a 0x9a40678137041e 0x19c46a041379c7a))) (q (q (w 0x88e63b8e3c8433 0x38f209bc093026d 0x182c05c42378762 0x158436787570656) (w 0x38a42c840b98c4e 0x1e9c07a870c8487 0x18c411189a9114e 0xa4404c8e3d0c42)) (q (w 0x1f9c0a987b908f6 0x91613480cf041e 0x11ec3108223114d 0xdfc36d88b104e6) (w 0x2e44068243048a 0x26400c87e70586 0x15b440c8291026e 0x9a4067820f069a)))))) (q (q (q (q (q (w 0x19ec72b40b99c7a 0x2f14549810f15d6 0x7943198631030e 0x97c44b856d117a) (w 0xe0c0ed83850ca6 0x38f41af8019005e 0x3d409f834e821f 0x38f42a7880503b7)) (q (w 0x76e0ed8e3c83cb 0x9440c81e50ca5 0x38f41b087a7026e 0x1b640a9837e841f) (w 0x3e41618d0f0d96 0x145c5d788048487 0x2c34329845f0a62 0x6c445342459136))) (q (q (w 0xb0c121899f0f72 0x1ff407c82451032 0x1e9c08787e7041e 0xd7c1ac8361038e) (w 0x2e41d883ad0656 0x33c04c82691c7a 0x643eb8813026e 0x2eba04cc8fb1c7a)) (q (w 0x253a05cc1430a62 0x191432383f90bbe 0x38f41ac86210c72 0x3e61f68c06819f) (w 0x3b2087c89b1031 0x76c3f340ed8126 0x55c57581871506 0x8dc1d686490c66)))) (q (q (q (w 0x264532880515c2 0x4de71e80190fae 0xeb40a1c1f31c79 0x4de71e813702af) (w 0xeb20c3c03913f9 0x206409b87a706c2 0x55a09bce3d030e 0x26471e81370bc2)) (q (w 0x2c54311863e826f 0x177c0a18a9b02af 0x55a0f9c0990bc2 0x1cbc2ab41578286) (w 0x175c10d82710d76 0x37f4324853115ee 0x137406784f90446 0x1f5c0e8809902ae))) (q (q (w 0x7cc1488e3d0032 0x14407588d2841f 0xef42518c5b18d6 0x2402f8a9b0a9a) (w 0x187c55d895b085e 0x714570825b0c92 0x7cc0c3856b041e 0x38f4532880d026e)) (q (w 0x28143f3405f8132 0x2aec07488df0802 0x1c340d4821b0d26 0x188429882230126) (w 0x26413486450c92 0x38f400c87d701ea 0x20140f982910f4e 0x17c00082690022))))) (q (q (q (q (w 0x3ae11c85a681d3 0xeb40a181e50fce 0x43d3881901d2 0x264134805f0022) (w 0x17e71e80190fae 0x2b8430a801901d5 0x2e4c10c86d081d3 0x151c3dc80e90fce)) (q (w 0x178430a86491032 0xd840a187a715c2 0x20340e883ad0656 0x17c2a7809914ca) (w 0x3a671e80190fae 0x147462d805101d9 0x13e40ab825b1576 0x192450388c50a86))) (q (q (w 0x744074829103e6 0x17c2a78a65101a 0x26471e80190fae 0xaac6fe808480a3) (w 0x6402887fd0522 0xcac459405f9c7a 0x1f5c02f8085875a 0xbc3f380190ffa)) (q (w 0x2b8430a881900a2 0x178432485470f72 0x21202fce3d0132 0x1ee402f8a6503a6) (w 0x643fe87d70a8e 0x1924028802f0fce 0x2b8430a88190bc2 0x1d6a02fce3d0132)))) (q (q (q (w 0x20142348b8f0fd2 0x192440c853100be 0x2b842f0860b0c2a 0x643fe80990fae) (w 0x38f4028802f0fce 0x41423480b880bf 0x2b72042cafd0d26 0x2143eb40b99b5e)) (q (w 0xbc3f380190ffa 0x2164028e3d00a2 0x15d439e886115f9 0x20342af859903a2) (w 0x20646d7891d1936 0x2643eb8805010a 0xbc3f380190ffa 0x17c0a18e3d00a2))) (q (q (w 0x26405c83ac810b 0x17c0a18e3d0032 0x229c57987b88173 0xbc3f38af11362) (w 0x1f5c082805f0286 0x38f400c80510ffa 0x41418a86d10ce2 0x2e440c82c30ffa)) (q (w 0x1f5c028802f0fce 0x74405cce3d0032 0x38f400c87d7101a 0x28c42d180f881d3) (w 0x38f41d6853f02ae 0x17c0a1805104d2 0x3a453280b90392 0x14647d80850132)))))))) (q (q (q (q (q (q (q (w 0xa846668dd3038d 0x38f447d80510f8e 0x76c2da87e680bf 0x1f5c02887c70bde) (w 0x226a042ce3d0032 0x1a5422f866d14ea 0x2743f3834f175e 0x185458688970a62)) (q (w 0x1e9c07a80851032 0x333400c81c70fae 0xeb41b083590656 0x1f1c02f83b111f6) (w 0x324202fce3d00a2 0x185450382b717de 0x19b440c81c90622 0x54c34a813f18aa))) (q (q (w 0xcac15087e71a82 0x31741b087a701ea 0x1f1c6668dd3038e 0x6447d87d700a2) (w 0x8c404e40859c7a 0x2efa04cc0510f8e 0x245414585f508be 0x343c58c86cb00f6)) (q (w 0x182c2f1825f0586 0x2c3432386491032 0x1f9c04287b90a8e 0xd843d380f50132) (w 0x23041508c5d0656 0x1f5c4028dd3038e 0x1f1c666801900be 0x17e71e88fb00a2)))) (q (q (q (w 0x2c52042c14311f5 0x21402f88fb019e 0x38f447d8ccd038e 0x1d2042c0510f8e) (w 0x19240c880ab085e 0xa2c133888b0baa 0x230415082350bc2 0x1f1c02f85e9010a)) (q (w 0x1a6c028ce3d00a2 0x2cf203ac9e900bf 0x14435140859242 0x1e5204ec6d30133) (w 0x2bfc23340ab8552 0x2ee435783c90d52 0x1ce42038ddb0456 0xba05cc0510ef6))) (q (q (w 0x73c40c40cf8a9e 0x1fd437a877481d3 0x69a075c0510fce 0x2cd408180fd14c6) (w 0x26644de844f0ce2 0x3b60288a1110e6 0x2cd413d808f19ad 0x21cc4cc844f0ce2)) (q (w 0x5340a987dd1422 0x3942076c05101da 0x23c0d08cd70782 0x383471540f980a2) (w 0x11e43e641378ca2 0x19c43f680f913d2 0x1f7207cc05110e6 0x23a4578814d04f2))))) (q (q (q (q (w 0x21cc33880f9034e 0x1ec407680510fda 0x18fa076c0010fda 0x26d207cc36318d2) (w 0xaa4550413f80a2 0xa9c15181c68287 0x61e32888ae82af 0x2c20c8c15b0355)) (q (w 0x2c60ff82c3065a 0x20620d5c8db1031 0x17bc17241cf88fe 0x796167881883b7) (w 0x20620f9c2d31031 0x180440c420f85aa 0x88e30288188433 0x1892115c5671031))) (q (q (w 0x220c40c42378bde 0x9162f7856c8487 0x206212ec5fb1031 0x1441d342678bf2) (w 0x9e62f782e284e3 0x157213dc5ef0915 0x1442ac428580a2 0xa5e30a8818850f)) (q (w 0x18aa155c61b1031 0x14431642ad80a2 0xb3e02886288563 0x2062169c4851031) (w 0x17f440c42d58906 0xb96028855a85c7 0xb8216cc2d91031 0xb7440c42e18bde)))) (q (q (q (w 0xb6e16d881885bb 0x15aa17fc05111f1 0x17bc49643178bde 0xd0e02889108637) (w 0x26ba1a6c0511331 0x1444dd435980a2 0xdae02889dc86bf 0x22a21bcc0511355)) (q (w 0x1444ea437f80a2 0xebe2f78a4a874f 0x21121e0ca531031 0x14442343c980a2) (w 0xf56028877a87a7 0x21ca1f5c0510ef1 0x14432743ed80a2 0x10be028899c8817))) (q (q (w 0x26f221cc05113b5 0x17bc542445580a2 0x11ae40f881888d3 0x29f223dcad71031) (w 0x2bec40c447f8bde 0x121653588188907 0xcea245cb291031 0x2aa440c433b80a2)) (q (w 0x12be5bf8818895b 0x2a5225ecb7b1031 0x14442544e58bde 0x13de028885289eb) (w 0x206227fcb4d1031 0xfdc40c450391b2 0x14160288a1087ef 0x255a283c5ef1615)))))) (q (q (q (q (q (w 0x326c40c451180a2 0x14765b888188a37 0x206228fcd191031 0x1444ec4521959e) (w 0x153669c88188a4f 0x20622aacd371031 0x14468b455794ee 0x156e028893a8ab3)) (q (w 0x20622aecb0d1031 0x373c40c4565909a 0x126602884988acf 0x2e422b5c0511bb9) (w 0x14421b456d80a2 0x15d6028876e886f 0x22fa2bdc0511315 0x1445d8457d80a2))) (q (q (w 0xfa602883e88b03 0x2ae22c2c0511639 0x1446d0458b8bde 0x16462f788628b1f) (w 0x215a2c9cc9d1031 0x17bc590459d80a2 0x100e2f784028b43 0x206202dc05100b5)) (q (w 0x27c440c45a7959a 0x16ae02889c68b53 0xcfa2d7c5ef1695 0x1b9c40c433f8bde) (w 0x16fe2f789888b6b 0x2fca2e3c6791031 0x14460545cf80a2 0xe601c88188ba3)))) (q (q (q (w 0x20622ebcc251031 0x14435c45d9968a 0x17b635b88188bbb 0x166a2facc3b1031) (w 0x1444cd459b80a2 0x17ee0288b9c8bf3 0x1baa2fecb131031 0x14417745ff80a2)) (q (w 0x18064b9881885df 0x2062301c5ef12a1 0x238440c460593f6 0x18266c588188c0f) (w 0x1be230ac5ef16c5 0x14414d461b80a2 0x3e028800e8537 0x376a30ec0511389))) (q (q (w 0x14452c461f80a2 0xc76028831c8c43 0x115a311c5ef0e91 0x14424f445780a2) (w 0x170602885c0893f 0x1dfa312c0510e59 0x17bc09c462980a2 0x4a602881288273)) (q (w 0x2062315c97b1031 0x17bc58042998532 0x104e20988188c5b 0x128a317c0511595) (w 0x17bc2c444a38bde 0xae01588188b13 0xa2213c5ef084d 0x1444d640298bde))))) (q (q (q (q (w 0x18ce71288188c63 0x63a31acb1b1031 0x144255418f80a2 0x18de02888668957) (w 0x2062098c1311031 0x1440de40018002 0x60e2f78182837b 0x78a066c0510199)) (q (w 0x9440c41e380a2 0x8261048818804b 0x39720fac1f51031 0x1441c4464d80a2) (w 0xb062f782c08713 0x2062327c97d1031 0x1441b341f183e2 0x19562f7894286cf))) (q (q (w 0x20621a5c34b1031 0x1441d2426b84d6 0xe2e028838a874b 0xafa24dc49b1031) (w 0x14423342bf80a2 0x14602884cc88cf 0x206216fc5ef05bd 0x3b440c44cd8c32)) (q (w 0x17be37a87e681db 0x23ba30cc5011ba9 0x27fc3f94661835a 0xfba33ac7ef0fba) (w 0xe1a33cc3550ee2 0x241233dc4ff18e6 0x17ac6b6467f839e 0x102c2b08d768d17)))) (q (q (q (w 0x2d440bd819a8d1b 0x1a666cc87bc82f7 0x311a0e1c1c30691 0xb0c25543498bc6) (w 0x1a6e31087c68bc7 0x11fa34ec3c90e55 0xeee1dd840f0a86 0x11fe58788b507a9)) (q (w 0x57c0d3804b11cd 0xd341ed84c10cb6 0x11fc07e8103126a 0x11fe1f687230ce2) (w 0x17b42a6842d08b1 0x1166428840a885b 0x134a2a6c14d1729 0x1a64404469f8a9e))) (q (q (w 0x1d1418286128d33 0xcc4350866b0ebe 0x20d46404305865a 0xc3a167c335059e) (w 0x1f42350c3111ad6 0x2e12351c7cb0c6e 0x1552353c0051712 0x12bc26585c701ae)) (q (w 0x171e28f8386895f 0x71a354c0890c6d 0x8d412246af98d2 0x194414682890d06) (w 0x912341c1e9038e 0x8fe0058bcd047e 0x3202358c0350291 0x228424f46b5866a))))))) (q (q (q (q (q (q (w 0xcac09446b78d6a 0x1ae608b82c08253 0x24c2251c4a313ed 0x33741f646bb80be) (w 0x12ee38984ba8d87 0x191a364c29712b9 0x4b44d4426784ce 0x14c42ae46cb832a)) (q (w 0x1a6634c87ea8d9b 0x652365c1af0d95 0x8a037c06f035e 0x6bc0b4816b148a) (w 0x1bc41c416989f6 0x464090812f02d2 0xe2037c019000a 0x4d44d4412f84f6))) (q (q (w 0x4d600c80050232 0x4d40a58969113d 0x640028119035e 0x2a0c35d413580de) (w 0x66c03184c9082a 0x96c3c887c70136 0x6bc1d582a100da 0x15602a86ca80c7)) (q (w 0x1b600281930235 0x150422d8b8307fd 0x4ac02a806d0336 0xa940088211168e) (w 0x4b41d580e5038e 0xe1c35d4055835e 0x26435e82730436 0x1f1c049805501de)))) (q (q (q (w 0x18c0e38b47054a 0x48407783ab0522 0x394096806f035e 0x640028119026a) (w 0x18e07782fe80ab 0x1400c8d871779 0x1f1c049806280db 0x15c02e8a2700da)) (q (w 0x64002811900aa 0x15e04e831280ab 0x11d202eca9b1839 0x1b0c24780cb144a) (w 0x11c04783c50c3a 0x1b7a031c2ff08aa 0xc2422e406d8c16 0x2f8c13f81c680df))) (q (q (w 0x8ac2f5823d0aae 0x27601c855c8137 0x43a065c1170531 0x6a2072c2db05aa) (w 0x1bbc4308271109e 0x2240af81a68237 0x4ae0788cd88243 0x4d625485490c95)) (q (w 0x15420b4c0f508a9 0x208c13841938002 0x183c3a04195834e 0xb9212dc2b1055a) (w 0x11dc1de427f889e 0x85e0e082168533 0xa9614b89d10699 0x27aa184c6511829))))) (q (q (q (q (w 0x122a1ffc5350a66 0x7d412a81ed098a 0x7b6115800507a2 0x7d61a685371009) (w 0x36b2012c5e70049 0x22c32d425583c2 0xe0c3f3408b8122 0x22c13b821b06e2)) (q (w 0xadc06382eb165e 0x784189830f0cb2 0x19b43eb893d1036 0x95420588b107aa) (w 0x154c222408b873e 0x74c10b40918a1e 0x145c30242178ca2 0x64c10b85690aba))) (q (q (w 0x133431942558022 0x36b212ac4dd04aa 0x19dc01941298252 0x29c052865f0402) (w 0x10ac062815d0206 0x14f40418a170b96 0x48c28487af0f0a 0xb9404c868110c2)) (q (w 0x1ff414284df09c2 0x22415940338a9e 0x26c4474810301fa 0x2cd40418ae4814b) (w 0xcc29d80a50f16 0x153c3fe828505ca 0x1a746fe809910c2 0x172c4748d2a8067)))) (q (q (q (w 0x153c3fe8a1f0106 0x27ca052c05f0066 0x1e0c3c5878500be 0x153c3fe8033014a) (w 0x29e0d98142814b 0x48e1c881530251 0xa4410d813311d1 0xfb46cd85850ce2)) (q (w 0x13020a1c39102a6 0x1144100c1211b1a 0xfb427a834d0ce2 0x19440428c0484ef) (w 0x13041ee8466810b 0x123c33244158aa6 0x1054172842f08a2 0x19c42ff81211b1a))) (q (q (w 0xf241f682770e56 0x200418b80851016 0x1ff42a780010022 0x1bf2022c7d3008a) (w 0x111c225865f08a2 0xfb417f87090202 0x27a40a68b3c810b 0xc4445d81a48857)) (q (w 0x119e298849e88b7 0x8ac2ef83c10d4d 0x26e2f3809b0356 0x194c1c18d130c91) (w 0x206c19c835f056e 0x3bc2eb87d70aba 0x1401c81110f4e 0x53424241ab8002)))))) (q (q (q (q (q (w 0x117c1f687230a2a 0xf4400081ab09b6 0x7b44098805080e 0x9dc17f41ab8072) (w 0x20143eb84dd0126 0x6cc57c41ed8f8e 0x137449a8dfd0783 0x15f223ac4fd1036)) (q (w 0x6ac3e3880d114e 0x162c1508c1702da 0x216c14881c7070e 0x6bc1d88a271692) (w 0x1fd2150c0190fae 0x5bc42c43b18552 0x122e2d485ac890b 0x123e54d840f1251))) (q (q (w 0x12a63fa85ef1b59 0x1614338826d11d1 0x1ee43f383ed01d6 0x9a44b244c98bde) (w 0x13ee06d80d5000e 0x2864287ca170f25 0x1ba441088e900f6 0xbf410381c70c36)) (q (w 0x243419183290656 0x1f1a103c0190fea 0x15a4111820709f6 0x36c06a814d0b4e) (w 0x1ee40b787e701ba 0x14e447440db82ce 0x19c415e824b03fe 0x149c2c284a901d6)))) (q (q (q (w 0x1ee43f383ed08aa 0x6406d82078bde 0x59c0b7814d0182 0xcdc029881a81b7) (w 0x153c33181cd1726 0x40402487fd0cb6 0x1e9c22a88e913d2 0x19b41ca839315a6)) (q (w 0xf54293829b0ce2 0x53406082c307da 0x5bc3f380dd01aa 0x1f5c40681670f72) (w 0x354074404981b6 0x14c03a87fc80a7 0x12406d87d7029a 0x23a404983748093))) (q (q (w 0x5bc3f383ed0ce2 0x12602481670f72 0x115425483070a4d 0x1f5a06dc5ef0fce) (w 0x11540a1810508f2 0x1ee4024854f0ffa 0x5340b781670fce 0x206c19c871e8093)) (q (w 0x37629884dd09f2 0x14c440d88290e3d 0x43c3d3881b0672 0x43406b82230c16) (w 0xb4c02485290aaa 0xbf606b810e82df 0x1240bc83e10b81 0x5e63eb816f0ffa))))) (q (q (q (q (w 0x71a03fc07f0185 0x31e40a5820d04c2 0x6b401e80bd016e 0x1504071807f0f26) (w 0x113426f807b1766 0xd3417f84550ce2 0x1f9c29883ed0a0a 0x263c0bc8105153e)) (q (w 0x1ff416980490a52 0x2f4203fc7d702de 0x127a05bc2d30092 0x2dc3dc89b11082) (w 0xb4c02485290a62 0x1ff4082881b0fce 0x2f442f740b782de 0x206c3eb87f50d6e))) (q (q (w 0x1f5c03f80b68187 0x43c0fd834c80ff 0x1242da85290a62 0x17f4169807f05b6) (w 0x1fe0248009000e 0x206a05bc04909fd 0x153c3fe814b893e 0xb4c087416f8a62)) (q (w 0xf1c20d89be82f3 0x100420c85bd0b6e 0x1c5c38480c10012 0x836205893307da) (w 0x7ec106816f0a59 0x1ff4024881302f2 0x157c05b87e70a9e 0xb4c08e83c90e56)))) (q (q (q (w 0xc7c3eb416f80fe 0xf4c1d380ef0656 0x1ff440d81fb0746 0x72408783ed0e2e) (w 0x8ac40685b10af2 0x182c205885102de 0xb4c08e82230abe 0x5be03f854f0ffa)) (q (w 0x14640ce82650ba5 0xd2420c4179846a 0x14b411585a5038e 0xfe430e8541101a) (w 0x18ec31c87b909ba 0xd7c338832b1362 0x2414b821907da 0x2dc3f382d30092))) (q (q (w 0x1f5c082820f056e 0x153c3fe816f05b6 0x36243dc420d80fe 0x1e9c0f089b10022) (w 0xfb41b5835f0ce2 0x153c3fe87d7020a 0xadc16d820d1036 0x2dc3f3807f02de)) (q (w 0x26a44e980a480ff 0xce43d38011019e 0x206c181832b03c2 0x1ff408282b706be) (w 0x4141af40b78a9e 0x1f1a067c54f0ffa 0xfe46db416f8b02 0x33c195863b0c72))))))))) (q (q (q (q (q (q (q (q (w 0x327a067c2b7016e 0x13d2106c01106aa 0xf8410cc6290882 0x1ff43d380f705fe) (w 0xa8c1a28be084c3 0x1944004868303d2 0x1c40d6818284cb 0xd343dc8dfd0a62)) (q (w 0x206c0fd81231866 0x4468e820d038e 0xb343fa87e704c2 0x33c3eb8019153a) (w 0x2dbc03f854f0ffa 0x149a067c0070012 0x643f385ef1766 0xadc0248bd10307))) (q (q (w 0x14c42e8420d81be 0x2f443c98bb30a52 0x6cc06142cd8092 0x14a430c853113c6) (w 0x1241668b5d131e 0x1c0048b6f01a2 0x1fc17082f701be 0xa1a061c7fd041a)) (q (w 0x1cac294853107c2 0x30c06f80490792 0x1bb2106c0cf0187 0x1c0048b6f16d2) (w 0x2dd2166c04901be 0x12400382d396d2 0x1c0048b6f041a 0x2db2106c0cf01be)))) (q (q (q (w 0x33c003800916de 0x1a6a17bc0df0092 0xc7e1e4808b0dd2 0x24c1a2c10505fd) (w 0xb5c3eb87c70693 0x24145f582d78ffa 0x33c02480df0012 0x81a067c2f7041a)) (q (w 0xbde5e882079766 0x1fc10682fb05c1 0x2dbc2a782d285c3 0xb4e06f80070012) (w 0x310c48a8ba91019 0x241436a83eb016e 0x2cf46908813048a 0x33c30582d305ae))) (q (q (w 0x1f5c03f82b701be 0x1c02480091716 0xc205bc049070a 0x17cc2b0881302f2) (w 0x203418b83eb122a 0x34740c186d504ca 0x12432882610022 0x2dbc06882b700fe)) (q (w 0x182c17d80070012 0x2dc17082cd041a 0x2dc17082cd0186 0x33e2b088128187) (w 0x113c1e28a5b0a09 0x19a43568b3503ae 0x57404782190cce 0x1c242c0845505fe))))) (q (q (q (q (w 0xc5406fc1f907da 0xf541af866d02f3 0x2dc3f382c30182 0x60e3fe810500fe) (w 0x2e641488adb1c59 0x66417781ad007a 0x1c3e3809f0126 0x643fa810b0012)) (q (w 0x230c466805a807b 0x664039866083f3 0x1f1c01e83bd0126 0x38c07081f908fa) (w 0x640858099040e 0x1c13081830fae 0x1fc05b80490182 0x6417b403d8186))) (q (q (w 0xf424080490182 0x14a2070c0b700fe 0xce440d8c6b0a82 0x35041af87b90656) (w 0xfb433887a701ea 0x1f1a0c1c7d70586 0x285c09f879314de 0x7c0718bb3040e)) (q (w 0xfb433880e10306 0x2dc3f380490182 0xf424080c300fe 0x7ec2338656803f) (w 0x1fd419583551036 0x30c00480190152 0x7c2a782610ffa 0x343a01ec3c90e56)))) (q (q (q (w 0x1f5c161810502f2 0x1ff41ea866d007a 0x1f9c060801f0a9e 0x204a00fc07f016e) (w 0x21c4143403d97fe 0x2a6209865280ff 0x2400381651715 0x251c45381948187)) (q (w 0xb0c22d40e18f8e 0xc8a0b2c7e70506 0x643fa82db0ae2 0x1ffc40941798216) (w 0xc0c00f8805004a 0x15fc28d41838ade 0xd5419285930a06 0xc8a0cac10b05b6))) (q (q (w 0x10da106c10b05b6 0x6b4038817b0a62 0x7c402800901c2 0x17d43f380190fea) (w 0x834716832b000e 0x191429882ca81c3 0x18da0bdc32b0c92 0x25d4131828b00f6)) (q (w 0x1ff4070845702f6 0x1f9c40d801f100a 0xd440ca80070bea 0x3861068e2d068e) (w 0x7e402d81830f8d 0x17d43f380e10002 0x65408582db000e 0x364209873481c3)))))) (q (q (q (q (q (w 0x640bc80e10bde 0xf8407b857a81c3 0x17ba0bcc7a70ffa 0x11cc24a81810152) (w 0x144c025812b0e22 0x2184347871d034e 0x15ec1bf87330e56 0x424184dd00fe)) (q (w 0x1ee443881790966 0x6400f88050182 0x122a03fc0e10f4e 0x416a811501ca) (w 0xffa054c0e105b6 0x14444d982b107be 0x1a54419881b0682 0x2644410872b050e))) (q (q (w 0x1f9c19d855d0ffa 0x1cac14385310186 0xf844c888210dd2 0x1e9c03f80a90ffa) (w 0x201400c87f501c2 0x2ebc164407f803e 0x43c17581f708be 0x92415b8c8104e2)) (q (w 0x71c69f89c10fea 0x159470c832b06c2 0x1a5433681050262 0xf844f488210dd2) (w 0x1cac366828709ba 0x1ff440289e91042 0x1fc3eb801f0182 0xa1c2988c668153)))) (q (q (q (w 0x1ee44f488210e56 0x68c18040c38aea 0x30c5a381c7041e 0x15d43dc81af01c6) (w 0x7c40280a903f6 0x30e3fe807f0fae 0x246c1d580d51b1d 0x1c06181c10f22)) (q (w 0x15d43dc81af01c6 0x7c40280a903f6 0x30e3fe807f0fae 0xab414382ed07fd) (w 0x20841ed88330e56 0x22e41bc89c10d2a 0xcac06ac10513d2 0x2a40fd881b0186))) (q (q (w 0x1fc3eb801f100a 0x78406a40c38ffa 0x352070c81b0fae 0x38406187a70672) (w 0x1ff4054881b03f6 0x1fc3eb801f100a 0xbb41f283fe8153 0x1cac15682b1050e)) (q (w 0x116c34a88211066 0x1f9a061c1a506f2 0xadc12182f506f6 0x182c1f2822307fe) (w 0x1cac15682b1050a 0x1a5441086d91066 0xb5400480070d26 0x7c402881b0152))))) (q (q (q (q (w 0x8041f2859c81ab 0x35434e8805050a 0x7c402881b0186 0xff206ac07f0fae) (w 0x35419581e10672 0x1f5c00f834d10e2 0x135206ac07f1036 0x137441480e1821a)) (q (w 0x2a416a800101aa 0x137417e84d481ab 0x35405482d50002 0x1cac366828681cb) (w 0x43e07a81a51042 0x43c3d384fd01c1 0x416a80d501ca 0x1fe03f87d70152))) (q (q (w 0xa9426e83610ac9 0xa9404e83e08153 0x35628483ad06c2 0x257c63a8141038d) (w 0x6d2070c4dd0c12 0x3843048c770152 0x2a606a82a509ba 0x31f41f080011839)) (q (w 0x233c5ab82e30152 0x18fc10881c71afa 0x182407083a90c76 0x6406a82a509ba) (w 0x1f1c49e80568153 0x17643e340578fae 0x1c2428a8d3b1caa 0xfac1f6840711be)))) (q (q (q (w 0x193c26a880508be 0x204c1e883bf0002 0x31cc5dd828881ab 0xc540e4816f0bd6) (w 0x643eb80990da6 0x12142aa80ef056e 0x38616e83d103e6 0x1e4c2f58bbb11e5)) (q (w 0x112c69d80830f8e 0x1c240708805080e 0x2c1df81f307da 0x38640982dd07a2) (w 0x26e00c82410135 0xb741e8800b01c2 0x2c121882c81c3 0x15472a845481cb))) (q (q (w 0x15607780e50012 0x39402a84850b8d 0x396242855480ab 0x201472a88710bf1) (w 0x43c51f834c821f 0x41b6813190e2 0xc520a0c05501ca 0x19ec15b87c7127a)) (q (w 0x5043d380f5070a 0x6404c86d30fae 0x50460b81308283 0x4c602a80e50002) (w 0x136c17180390c8d 0x154072813101c2 0x1e9a070c3850002 0x50600c87d702d2))))))) (q (q (q (q (q (q (w 0x50423a80d509b1 0x1fc0ba81310136 0x394070814d182e 0x10ea02ac00100aa) (w 0x6cc35985ed086a 0x9ac41c83590f26 0x136c01083f709ba 0x16b2010c001039e)) (q (w 0x14c423d86470556 0x13740e78001050e 0x2084395805507ee 0x1f5c01087a715a6) (w 0x206a010c0550032 0x14c423d864700da 0x2084419872b050e 0x4440d287a70d2a))) (q (q (w 0xfdc26e802101de 0x1400c87d702ea 0x860a68055000e 0x206c41483390185) (w 0x1e9c00c87d70152 0x6bc57c82a080db 0x1e9c07a806c8137 0x840b688050136)) (q (w 0x860a680190fae 0x43c0d78a610541 0x11d426a845f0072 0x1c9c08881f1077a) (w 0x1b602a80210002 0x3d41c282b706bd 0x2014054881b0672 0x8400c87d70f4e)))) (q (q (q (w 0x1b4c53a406d80da 0xa1c30587330446 0x1e9c40d833901ba 0x4442988af700ba) (w 0x14a44c784dd01de 0x73c1fb852f0aaa 0x154003802100da 0x8600080190fae)) (q (w 0x3c44980470349 0x1ccc37788610d12 0x1f5c3d38287123e 0x45c088853100ba) (w 0x1554294898f01de 0x137400f81cf0002 0x5fc143400f87ee 0x2084342872b024a))) (q (q (w 0x3d42e78ad30d2a 0x45c19440558666 0x12f40e3405d85b2 0x15a43e382a3054e) (w 0x10cc20780930176 0x10b449487930efa 0xefc1e883590a86 0x1c9c088883909b6)) (q (w 0x5b43dc80550f4e 0x843fa800f029a 0x1f5c1fb84dd04d6 0x40e7894d00ba) (w 0xc6433d87c6801f 0x46441c869f077e 0x3bc28f84010c02 0x394005852f131e))))) (q (q (q (q (w 0x73c000800f090a 0x17643e0400f803e 0x10bc3848871189a 0xf5c012881307da) (w 0x117c1df800f100a 0x15600084d509b2 0x204c53c8871085d 0x784045831f0f8e)) (q (w 0x157440287f500b6 0x840058055079a 0x135422f82d50072 0x156007800109b2) (w 0x204c20380910cad 0x1b2440d81e1063e 0xf3c1f687090e46 0xe402a81ab0056))) (q (q (w 0x136426a83bf08be 0x3c40287f50002 0x10fc0d340018042 0x48432d815b0716) (w 0xd3422886710982 0x206c006893507da 0x201400084dd054a 0x18ac0f6402b801e)) (q (w 0x7d43dc8c170bb2 0xac00084dd001e 0xadc41881a48003 0x7841f6835f0ce2) (w 0x1f5c00080ef0042 0x84007809c8043 0x193a000c0010196 0x4bc5ec400f8a9e)))) (q (q (q (w 0xae2a7892a8043 0x19fa02ac5eb03d5 0x22243b4405d8a9e 0x1bbc35e81a700db) (w 0x24625f80990ce2 0x296c27084df0a79 0x102c3838505143a 0xe1204dc3c90e56)) (q (w 0x94c3a040a98daa 0x36b422e845105ea 0x2ee61983d30b3a 0x32bc2db82511771) (w 0x116464440c3880e 0xf1454c81628197 0x2ecc26440d587ea 0xe346c6866281bb))) (q (q (w 0xd400540e18fce 0x6b40a2814901c6 0x149c1838454806b 0x21443ac830481cb) (w 0xf5422e8561071e 0x204c32c8d9b0816 0xccc07a8164821f 0x8a427386868223)) (q (w 0xa6c31b86e90da6 0x204c2b983c90132 0x4641c78dac8233 0xa0c0b28101100a) (w 0x163c3f341198fce 0xd43c941258506 0x363427e804300fa 0x27a40d287fd01de)))))) (q (q (q (q (q (w 0x198c021c05f034e 0xc0c195833103c2 0xe3408887a70506 0x4941cf85ef071e) (w 0xa0c021405f8fce 0x3632021c5ef0cc6 0x20143f381650d52 0x2254010822280fb)) (q (w 0x1fc104855d052e 0xa0c181804300fa 0x88a010c5ef0cc6 0x237c44a853106ba) (w 0x1fc2b3855d052e 0x1e9c1a781110d26 0x1f9c3fa85ef0042 0x8640282830606))) (q (q (w 0x10e26080890cb5 0x1a32038c071033d 0x57c334407d857e 0x4be1e2855880ff) (w 0x13d2098c9b90fad 0x19446ba414189ba 0x58e2028b808293 0x12c23284ed0de5)) (q (w 0x366414382e5083a 0x1c8c39781a7140a 0xe220b2c5370ce2 0x1c843c741698cd2) (w 0x35a4263861682df 0x5e65fb832682eb 0x113c223841f0a09 0x196a0bdc3ed0e12)))) (q (q (q (w 0xbfc22a808f02b6 0xfb433881210256 0x17fc095c3890cca 0x13bc27583c90e56) (w 0x14cc228812a82ff 0x17fc0bf834d050a 0x4ae1e4872b1c2e 0x2d6c0bfc08f1201)) (q (w 0x5fc0d3415582aa 0x2e0400e817482ff 0xd542a7819303d2 0x7609587a70022) (w 0x2d6426b848d0271 0xd54348889909fa 0x743d380110226 0x76095854f0326))) (q (q (w 0x8b4093830d0415 0x2cc0d681370516 0x5140a3803f015a 0x9ec00583b9094a) (w 0x194422f848d0bee 0x210c0ed403f8d22 0x34441782f90016 0x135c1eb83b907e2)) (q (w 0x32f434882b7007e 0x44c008854f0326 0x1174040403f876a 0x2012040c2910546) (w 0x4cc0a480ad989a 0x71c00582330102 0xefc1f687090032 0x3463628e2a8167))))) (q (q (q (q (w 0xd1c19586510166 0x166c0e484028167 0x49e1df8019157a 0x49c04081330159) (w 0xf2437480190ca2 0x225c1df83ed0e12 0x240e384170062 0xedc1dc82370166)) (q (w 0xc5c008865107ae 0x1ca2004c3470656 0x2416081e7004e 0x261a380110ca2) (w 0x8c42cd82b50bed 0xb040e382b716d6 0x4400c86511806 0x64c18b83b50226))) (q (q (w 0x1d641e486e90a9e 0x1944068402787aa 0x1fbc0b087dc8167 0x17c430680b881a3) (w 0x1f8c10587e50fd6 0xfb4338812102c2 0x372a05cc3d50eb2 0x20043f0880306e6)) (q (w 0x3140688dad0172 0x19c417f817b034e 0x2e61ea875907da 0x2e4099897503dd) (w 0x204124845f04d2 0x640088193038e 0x8d40a48b428173 0x71c04080b90062)))) (q (q (q (w 0x135c22f80270166 0xfc19583470012 0x2641ea86730eb2 0x153c0c98651062e) (w 0x44c008801d0032 0x7bc0c94009876a 0xed40e38d5b0a9e 0x24008811302c6)) (q (w 0xc6c4e84009803a 0x9c49787fa804f 0x2426e834d0a62 0x742a781930226) (w 0x5fa004c12b0f4e 0x130200ec4550402 0x111c00a83dd0cb6 0x4840ad850d088a))) (q (q (w 0x72419a8312802b 0x55c6c1828d0fde 0x14ec3d981ad148e 0x194438c866509e6) (w 0x1ac2013c4970a62 0x31cc19581ad1a92 0xe1c18887b31656 0x304162814f0fc2)) (q (w 0x1e3c013865b1af6 0x20c044808f0342 0x4ac3d3801100f6 0x26436984b30326) (w 0x9e2a7814d09ba 0x3ec37d804f0cd1 0xbfc0bd84470202 0x1c2400a8497004e)))))))) (q (q (q (q (q (q (w 0x141427a83ed0ce2 0x15cc1378314804f 0xc604c86d30586 0x22644648c690151) (w 0x1f845f3803f86b6 0x1e3c05387ef0062 0x112403d80830342 0x9c47883dd1012)) (q (w 0x44328814d002a 0x153c0c9812b0f4e 0xf2439584f50a0a 0x9e1f687090ce2) (w 0x4403d8e0d007d 0x3864357403f8ca2 0xd6c00886511132 0x20632880111c1a))) (q (q (w 0x86c401868d0795 0x166c310841f0852 0x202447883350df6 0x1e9c00886510102) (w 0x1ba425981930256 0xfb438483c90e56 0x13d426e8505092e 0x1fba040c54f0dfe)) (q (w 0x4ac3d380810782 0x249c31740818a9e 0x2043f082c30153 0x64c259878f08e2) (w 0x141424b85310a9e 0x115407d8a1709ea 0xfb433881a700f6 0xec43c940818e22)))) (q (q (q (w 0x724137828d00de 0x142c56f85630aee 0x23c41ee83e7088a 0x1d8c04084c1082a) (w 0x224334865b0e6e 0x285c08080fb00f6 0x19440138455034e 0x64c09587a70022)) (q (w 0x19c41e4872b0a9e 0x1d6439c83ed0e12 0x13d4282849707aa 0x31c23780a8804f) (w 0x11540d3808f0212 0x9c3e88121002a 0x153c0c9812b0012 0x1c2433884f50966))) (q (q (w 0x56282853107da 0x21f4415808f0211 0x243eb40278242 0x1be274834c8013) (w 0x21c40aa40818cca 0x13a433240a98f72 0x19c40908d8d04ee 0x1bc37d40b387da)) (q (w 0x23c0ad86690086 0x206c05982ff08aa 0x19c4090844f08a2 0x10e004801507da) (w 0x71a037c189182d 0x38c6368e21149a 0x23cc037800b021a 0x6b422184fd0ca2))))) (q (q (q (q (w 0x114400e406f8022 0x761f687230ce2 0x3bc22e832b0069 0xfc03782ff0522) (w 0x740a682831656 0x37f405480a70fea 0x1e9c008804309fa 0x54228844d0256)) (q (w 0x241f687230ce2 0xa72004c54f0326 0x22141c6838f03ee 0x201200ac6b50cb2) (w 0x1f1a004c54f0012 0xbbc04c403f827e 0x1cc44383bc8087 0x4ec09680b5017a))) (q (q (w 0xeac004802301ce 0x38c03881c680df 0x66c033809e80e3 0x1bc09e8b7705d2) (w 0xeac1ab80710046 0x3862011c009190a 0x1044573406789fa 0xa345be828e80df)) (q (w 0x244c283bc80e3 0x27e00484da80e7 0x2a610282110b29 0x1cac2d585ff0165) (w 0x5342e040b58792 0x2f60ad84548173 0x39e026804f0c3d 0xef2086c00907c1)))) (q (q (q (w 0x44e46b83091bf6 0x1f1a093c90b05e1 0x243fe412b8462 0x4ce0048550825b) (w 0x231209bc1711429 0x4ee2ae86070b46 0xbfa09ec3e30699 0x18c40841458432)) (q (w 0x2d3c23f88dc828f 0x4b407b81448293 0x1a4446410d821a 0x43608687a6829f) (w 0x2240d3804f025d 0x296c2288a7f08c6 0x40c43088b50e0e 0xf54205834d09ea))) (q (q (w 0x5561e2861d0132 0x359c5c0810b047d 0x46c03d832b11da 0x43400486510352) (w 0xdc55b411b83d2 0x46c07784b5139a 0xde086801108f2 0x77c0e38c6d0015)) (q (w 0x2cac122868b00aa 0xc43ef842b17ce 0x41432884e30ff2 0x27a40a68af100f6) (w 0xfac48a8037118e 0x4b41f686710132 0xde08680110012 0x2e040b18d9f0d05)))))) (q (q (q (q (w 0x11e408d80ef139a 0x26408680110012 0x51202ac3ed0ce2 0x4b401b8055032e) (w 0x71c0e9827c806f 0xbfc08686511c32 0x243a08dc10d1612 0xc541968331058a)) (q (w 0xbcc0e487d71a7e 0x43470c81c70492 0x11c03d80990da6 0x1ff417f808f08aa) (w 0x46c0868b090012 0x2f9c0e3411b8fea 0x53408d8127824e 0x65c0868b0908aa))) (q (q (w 0x154426e80090ffa 0xdc00480550022 0x5143fe4037821a 0x1ff40cb80370012) (w 0x2c201bc00900aa 0x2c668780558742 0x197c044815d0c49 0xc5419b81d70d56)) (q (w 0x26436982c31a1e 0xde42a684ba8237 0x5fe2df8ab682eb 0x2a0c0c1051291) (w 0x5544064183803e 0x64e3fe81fb0313 0x1920cac009006e 0x4341aa803b0b42)))) (q (q (q (w 0x1542b9403b862e 0x1fd409887d71416 0x1ff4086801104d2 0x26436983eb0db2) (w 0xec2d987e70012 0x242a88909032a 0x4340088037062e 0x1b0408981c68077)) (q (w 0x2eac28c8ab1153e 0xec11e8b6b13f2 0x243288551032a 0xdc18b810d0022) (w 0x4341a885a08077 0x18fc034861680ab 0x5e2034c10d06aa 0x13740a280ef029e))) (w 0xf141ea873900d2 0xc601882fe80d3 0x19c40d2814d024d 0x11387da))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429937778),(1,220453289410566),(4,1827031),(7,986407080079573106),(8,14966702233),(10,6491138632565295857248290585559056),(12,1581239),(13,70427603630808318149271692),(14,517963990362939418),(15,1794195),(16,41376643409524294995236529881651445800),(17,299484708714506952667124203904030005731473),(18,129208120172658),(19,86441553797209408300843026),(20,67103463626397585247453299),(21,986406529451647123),(22,1004398935513636999),(23,14362878139),(24,8781168128780981952534),(25,8228234247457905778832),(26,65288783368158364753338506),(27,127008559857779),(28,121510666362994),(29,129207583113331),(30,1504330924509757454),(31,1425434),(32,53199119357152700186869899),(33,35737349513230),(34,69521462717971248150528023),(36,14698111123),(40,549711876442984031727257051178),(41,1035946122198278258),(42,8228085627022210310259),(43,1035927981530742806),(44,1071953480082833547),(45,1117019166324744326),(46,8634062633022300176498),(47,8043618148894336557111),(49,513466988409577494),(50,1058470169327034536),(51,136903627546777),(52,9187482952041721815127),(54,792372901440366748789819793422),(55,67103463585864089290883211),(56,8781483443984602022030),(57,968390482211733654),(58,5838921754),(59,981884784526180375),(62,34760565381062160053256230),(63,1842022277185683462),(64,1747463182047871048),(66,30830781573450332201140234),(69,1117019163639423023),(72,7083842490719061532686),(76,432),(77,3320805790420463788060),(78,136903829151858),(79,118211594469526),(81,3357685765020355543055),(82,1004423125910388880),(83,1121502421832638609),(84,1071983718196191401),(85,9150454352606544199696),(86,1504330933032501262),(87,12618608874393092939858),(88,52178486666293327997505573863945519126),(89,4464521935190076350487),(90,544985587523215415),(91,14698373267),(92,8191340705429785370646),(93,4464571481384053907512),(94,6107086867),(95,515041091276016255618669183112),(97,7342497225312351914061631659786246),(101,517972787999858726),(102,10588845465213088276506),(103,128650578813027),(104,981890284365807643),(106,6936868841790956772222886811451407),(108,12550856879),(109,864793393505951770),(110,105565599793199),(111,3209999212542175658002),(112,460533341909480699150574215178),(114,270248417060904986),(115,58830448975883),(116,1035946121862733938),(117,105565599793200),(118,1004408280489803840),(124,75264413894063489994137742),(127,11437373171306787553299),(132,25993897478173524536410118),(134,1826968),(135,70726403662499259624120368),(136,8043618148894336540697),(137,9187451429042951356438),(140,70730204065604701056860215),(141,2454456319080673122457855635636230),(142,124258908258418),(143,15772377293),(144,19193880587),(145,100609676501021),(146,981886981066162231),(148,824194469963718682),(149,102815948431406),(150,1826902),(151,56630687907854),(152,102266796138547),(153,1827034),(154,129756936446109),(155,986391135013634187),(156,9187460449436949430387),(157,1121523315506872434),(158,66526359593016),(159,385050),(160,1777744),(161,122599909056541),(162,5906292758),(163,74961886858875548713279510),(164,4464630029828544454721),(165,193530690240599),(168,4381495708741934918596408827347078),(170,63228831531095),(171,98967926202513),(177,1040432131384664214),(178,8701453336216048560970222979399686),(180,409841311194103814),(183,8043649707083251269648),(185,67103500542408130997485714),(186,544759813427072192282922328086),(187,869290946961055897),(189,630798),(191,614090199095229364622322950259),(192,11437499287489785290790),(193,14697971846),(194,981886985562406939),(195,8523400165387843002538),(196,126451555434583),(197,128655343083563),(198,3408064),(199,128108071297046),(200,12766687287315840819219),(201,136354878636147),(203,12214525975),(204,1950164201431752718),(209,16443154546),(220,1121523313090437255),(221,9150449853955188408377),(222,15054128479049953583133),(223,222104838832168),(225,136904634196149),(231,120410953375858),(237,837768498751094899),(238,960732746783178471124440047654),(240,136352328237113),(241,463903200903553035),(242,100617462112370),(247,136355281010803),(253,16644751449),(254,108816532174561988473061446),(259,864793393506443282),(265,999919527893614620),(266,8634112154473641828406),(267,71032878409056496049840301),(273,134154512908402),(275,32340684347767820887670790),(277,129208120270962),(278,1058442681200550027),(279,14905446625006609326090),(290,15705333875),(291,5030616993865876554747850454548614),(295,56630687481873),(298,75264118777687355249541209),(300,1414190210337841178),(301,7626485627222915987498670978637868),(302,134705409581170),(304,1753240),(307,124809335431282),(314,1288149352678916110),(315,50033685094423),(316,819754100241612915),(319,23623073869),(320,12765664862997775466555),(321,14631256091),(331,16712114290),(332,986406530055766216),(333,517946396431958042),(343,131407344877615),(345,3283912300070531317766),(346,8634112159971199967296),(359,4464634540573453680695),(364,102816619585650),(365,100617327632498),(366,102816350888050),(367,1117021362864881779),(383,180238),(386,61484056204830836266088703904092446764),(395,15436898419),(396,40686628233238),(398,6107389981),(413,1441187618846318617),(415,569519521498012310903213572211),(417,13872496542212319518776),(418,5838921742),(420,5838921775),(421,1121522765482598514),(422,753752),(429,136901614207129),(434,616567892562534070508934848722),(435,792301272364126094732904570886),(442,15503966254),(446,8117274542246028517515),(452,27381162009),(453,6107512851),(461,2250764014361208225820),(466,999919527893008398),(471,67103426741923787801411699),(473,14765613227),(477,8670969634171651727475),(484,413),(489,66528238829624),(490,420),(492,8523400165938068603033),(500,6107537434),(501,416),(502,428),(503,9187514494831434252441),(516,8634076146574324023435),(517,424),(522,1747455485533708377),(529,792729752825872427),(531,842273197487636595),(539,50583642497083),(540,32438948806682),(542,999899734335611001),(554,213014),(558,4362534960),(560,27506272503542194532073478),(561,34759827421229969580310534),(564,69823657419017042332819571),(565,986407080079966322),(566,292766415130648598),(573,1121516718302879858),(579,121510397894811),(580,12550856750),(583,616565172147362512720654647496),(588,113652751966364216383176756),(589,8671010163816297185394),(591,193522167414871),(592,7505387883296789250697935456788507),(593,981901830916292723),(595,1540287703248683063),(597,481917599077490714),(598,8191345281052122964082),(599,8338914727845095194738),(600,100955858475349576912601105),(607,3506368),(608,213311497658440),(610,1121525514999611506),(613,1017933926738837618),(614,1121515066619011186),(616,100065222246415),(626,6863013045421294633075),(627,792375319292005981896594251817),(632,1581110),(634,720976),(635,517972787932479526),(641,136904365719666),(642,753744),(643,1117021362529337459),(647,19194314778),(653,136904768422002),(654,8338874179505261527154),(656,1121526064285810802),(670,3431499767861029175324),(671,16711901397),(677,120410953392282),(682,986406526230118514),(685,481918149437308975),(686,16711909490),(690,136903694680178),(691,136901546975346),(693,517972787932512298),(694,26391433527334),(697,35738087776304),(702,463901001410535438),(704,385046),(707,1288149352678916118),(708,8154447287105919041651),(711,517946946456313882),(712,4665503919203952728194609931534451),(713,1121522763401846898),(720,6863017558368448749683),(725,6107389974),(727,7785363769252576936051),(728,15435751495),(733,1630433370859986986),(736,8191340741713736687638),(740,15906463915),(741,19193315345),(742,9187455941986816770182),(750,463901001343385614),(753,4243233054552609906714),(758,990912328974811250),(759,105565599793213),(765,119856431587350),(766,842257801975742578),(767,23623065677),(769,579423041849184339849221587059),(770,136904365981810),(776,490934144315260968),(777,112443752355270242096021554),(778,1103481976277581939),(779,1121515066753458342),(781,1441187618846343197),(783,58830449360938),(785,7121285484000241344627),(789,102816619380850),(790,981904029939548275),(791,63779392602162),(792,48383880544270),(794,14765432946),(795,6107389966),(798,1121523865061097589),(800,75263823593769874975285383),(806,481918149437284378),(810,950359589014364275),(811,990858444381102136),(812,66524816007216),(813,213856219643910),(814,71939720181062681064751242),(815,216055242899462),(817,213308745809960),(818,213310893555784),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,3449143),(823,183623811121199),(824,3514655),(825,3547451),(826,777497074875311477968066723887),(828,9187478466034415288473),(830,136903694672053),(838,517973337956999210),(844,104581233963612967367802962),(848,767611684168065468537604784168),(849,981886985562406926),(850,3186983),(858,1441218405574606903),(860,7932937721842857205875),(862,3547439),(865,47834259308566),(870,16711041117),(873,3547447),(875,13355960682153648021546),(886,1035948325248360595),(888,222656742391880),(891,1040428282691068039),(893,224306009833544),(899,3481935),(900,3514703),(902,216198623455789070),(906,1035949972367917177),(907,3514711),(912,106114617417873),(913,3514715),(915,999917328266371207),(919,3514721),(920,1053945129088696492),(924,3449191),(931,3416427),(938,8781492448434943303819),(940,3449203),(946,14161502355),(960,1842129483595890698),(980,1121523315976364201),(989,8486367065094702358570),(1019,999919527357014173),(1027,16376479925),(1034,1004420377198420115),(1045,157236270161942),(1054,986391134678147211),(1064,3481959),(1072,3547423),(1077,11142297321521979711530),(1087,92919940562998),(1088,11142315338119512449038),(1102,1040432681274704047),(1109,8228076619823022727334),(1112,3481903),(1121,1040432131183337622),(1122,14832853192),(1123,1117010367546597430),(1140,157234122432526),(1144,23623311433),(1147,1035930179346415643),(1151,842274297670213779),(1155,8486484158686758821927),(1156,1058470171944280203),(1157,102816753819802),(1159,1918659564040838266886),(1161,13208332681418425950255),(1162,3416435),(1163,11142315338119445266446),(1168,1071985919098314891),(1170,71939720181063231424790694),(1172,999919527894008008),(1175,14765433011),(1177,3481963),(1182,126456051392551),(1186,105562780344367),(1198,1121530463070650568),(1203,17833685210871661313736710),(1210,130304208887976),(1215,1058467972921270426),(1218,999917328870744214),(1223,999919527894032538),(1243,1071985919098839245),(1255,100616656593031),(1264,8486502191785355919560),(1268,157236001693722),(1274,75264635318068610969821394),(1279,11585037213481465954351),(1280,128652524871706),(1284,74961924229805188339589286),(1285,1396163716999209010),(1290,842273746907775115),(1291,19193348113),(1296,2351296),(1301,118209782145162),(1305,8523395679382683443335),(1307,999917878962077719),(1309,1666466560019808338),(1310,157240565358647),(1314,14832697501),(1319,9187550532427432255689),(1326,9150404801458388541468),(1330,15772475614),(1334,120409074057373),(1335,106114617385105),(1336,8523395679932774531207),(1343,1540287703315832914),(1347,1666466566462398514),(1348,999920078253408331),(1351,8191327264457543311495),(1355,9187519002281500024982),(1356,1540294300318351379),(1357,136903762043084),(1359,136903761952921),(1361,15772385453),(1365,14765629613),(1366,5050894465311299362994449282572462),(1367,136904768413877),(1375,15839486109),(1378,1121523865061089449),(1393,136903963279560),(1396,1117022464725639347),(1398,13208413748962376736809),(1400,157236001693710),(1411,1121523865060974745),(1412,1121523315305160857),(1416,12618090910408166268998),(1419,16712040629),(1423,1121523315305357481),(1426,111611974123661),(1429,102816082509963),(1430,224854087524358),(1431,1747432393037717551),(1434,224306345467980),(1435,120409073991837),(1443,106114214731921),(1451,12550750355),(1454,999919527893991578),(1455,954879131560116373),(1465,102816619380883),(1466,8486502191235264069766),(1472,1040432681274695830),(1481,11437499272096421175334),(1483,1049460773398061206),(1488,968376736504135827),(1494,134155385659603),(1497,12483526683),(1499,1504328725218017294),(1501,106114953126063),(1509,824256600088977543),(1512,999919527893639322),(1515,129757339148491),(1516,995415378779332754),(1518,16376479916),(1525,15772401839),(1530,15503966383),(1537,968374537145409671),(1538,8670987648018593210506),(1556,8670969634721742692491),(1560,1121514516997619865),(1561,8120885328),(1570,1040455773166362759),(1579,134704335896755),(1580,14315218372491477352488),(1581,8597218688323234226386),(1582,106115221545133),(1593,842269349062525062),(1609,1612345848116207654),(1667,71939609680763665520074886),(1670,71939166783244619765596315),(1674,1004423126850265222),(1678,824254950418882710),(1683,136904835825849),(1687,190222692999197),(1693,183623408468015),(1702,19193520150),(1709,8744797145060078903469),(1716,6863017558368784269427),(1719,1058466322579603590),(1725,213858971246598),(1732,106114617417881),(1734,213858702778378),(1742,8117288054694580789395),(1745,157233853874183),(1747,767614100285683728870908674075),(1750,4362567736),(1752,13430860047556110811178),(1756,222654258888719),(1758,950361788171845811),(1769,16712024245),(1772,1121523314298642585),(1777,157236270161967),(1790,1179729),(1792,16643727447),(1798,8781492448434943303822),(1800,157236001628185),(1805,58829979230222),(1807,3431499767311273361436),(1832,224306613780509),(1840,19647221518752543628550150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x49e0e381c31021 0x240e3806903f5 0xdc09684e3024e 0x624086801100aa) (w 0x324a02ac037025a 0x18fc6b485990392 0x137440681fb06aa 0xdc1ea8739021a)) (q (w 0x4b40c481c50012 0x4406c8055006e 0x4140184055821a 0x19443fa87e70fae) (w 0xc602a80090ffa 0x2044089818f160d 0x1cfa022c10d008a 0x7f40ea80890cb6))) (q (q (w 0x1f5c2b084f715e2 0x1141e28a991026 0x4426e84e309c2 0xfb438b8671021a) (w 0xec1ea87390062 0xdc00480550ffa 0x243fe80370312 0x44c03d80f88063)) (q (w 0x434328810515e2 0x1f1a01bc3ed0ce2 0xca01dc0990332 0xc4086804594de) (w 0x1a66c4810c80ab 0x4cc034802f00a9 0x43400880310012 0xd1c0f283208063)))) (q (q (q (w 0x156018810d03d2 0x2e0206ccd5b0c91 0xcd423640f980e2 0x6ec0a18a5c8227) (w 0x3b601880ed1b5a 0x1543eb8bb300e9 0x43400487fd0022 0xc4115806480ab)) (q (w 0x230a032c10d0022 0x1bdc005824705b6 0xa8c02c88ab030e 0xc432881e9038e) (w 0x1d62f780ec80b3 0xcc008806500b2 0x15602a8133021a 0x4ec2ae8543153d))) (q (q (w 0x4cc02a8031021a 0xb424d892480ab 0x19440e081df054e 0x43400880310012) (w 0x4cc086803300aa 0x1562a386348067 0x16609980330062 0x434008854701b1)) (q (w 0xcc02c81c70266 0x1ff41a287d680cb 0xa2c06cc07b0012 0x151c324897504c6) (w 0x4cc08680110ca2 0xcc02c81c700ca 0x17942a3864280b3 0x9740548d15076e))))) (q (q (q (q (w 0x341c1ec889d0936 0xc43288351139e 0x77c0e080090266 0x2822032c10d0022) (w 0x77c01880090456 0x14b2054c10d0022 0xa3c0b5806104ce 0xc42a380d90cba)) (q (w 0x24504803300ca 0x440ef80a90266 0xce02c8651021a 0xcc1b185a50a35) (w 0xce086803100b2 0x7940d18bad0445 0x175202cc1330062 0x71c11a85e117ae))) (q (q (w 0x434008865100b2 0x8b400540598266 0x1860868011054e 0x138c408824f0f29) (w 0x1fc2032cdfd02ea 0x196032878d049e 0x35bc03080a50a8e 0x34744e780ef0216)) (q (w 0x4cc086801100b2 0x16601980090ffa 0x35bc59280e30339 0x4340cb80650a4a) (w 0x16401980090ffa 0x1922030c133014a 0x1c291851d0b8a 0x1ff40cb806100ca)))) (q (q (q (w 0x2a8c02c80330012 0x4cc01880a50a8e 0x43410b801080c3 0x16403a40658266) (w 0xc40e3805500eb 0xcc02c80650266 0x6b40b38d9c80ab 0x8b400580750a8e)) (q (w 0x18402a82a7005a 0xb6099810d0022 0x140454f85df0a41 0x156018810d0aca) (w 0x4cc016810d06aa 0x1941ad805480b3 0xb402c8133021a 0x138c0a3402d8066))) (q (q (w 0xcc4064055828a 0x18600481fa80b3 0x1f9c24881230a79 0x29fc478844f0fea) (w 0x18440d84f5069a 0x1cbc38b87fd0a12 0x164004813307da 0x23c42278e1e80c3)) (q (w 0x50c27a834d015e 0x1f343e588c70fb6 0x15438b872f020a 0x1ff4284803107da) (w 0x18401980090266 0x3bc2c9832680ab 0x1ff4284805900c6 0xc408683550012)))))) (q (q (q (q (q (w 0x16602a80330266 0x954057845f0c09 0x15a43fe8031021a 0x2402c83ed0e2e) (w 0xb602a8033005a 0x2f2c00588150c55 0xc400482d9107a 0xce099810d0022)) (q (w 0x243fe8e010289 0xcc00487fd032e 0x134417f4055805a 0x43401b801080b3) (w 0x51201bc0090ffa 0x1ff402c803709ba 0x15401680090066 0x25c68685fc806f))) (q (q (w 0x8c43aa8e0d0546 0x43400880310ca2 0x2c240e340598266 0x1374018810d099a) (w 0x243fe8059028a 0x65c02a802d006e 0xb400480330ffa 0x16626e813a806f)) (q (w 0x18601680330fad 0x18408282550289 0xdc3fe8031021a 0x15401680330012) (w 0x4340228010805b 0x1a4017802d0266 0xb4004810d0022 0x7a40b180f88013)))) (q (q (q (w 0x1eb418e87d08023 0x10fc289402d8f96 0x1ec00840318a0a 0x19c422a81a701de) (w 0x23c4059401187da 0x1cbc2ff87eb0f96 0x363420a403387da 0x4843ed881704ee)) (q (w 0x12c201bc3ed0ce2 0xb3c0ec404589ba 0x1aac2cf860d071a 0x197c3a286fb165e) (w 0xa5400b86690cb6 0x101c1c5865a802f 0x19c409087d50cca 0x14cc47880b507da))) (q (q (w 0x1cbc2ff8031006e 0x19c40d3808f08aa 0x943fe403787da 0x36e43634025820a) (w 0x15617580c7058e 0x2faa008c5eb0021 0x58409f40618012 0x443e340658f8e)) (q (w 0x13b413b4011827e 0x1f5c2d58069816a 0x206c40287e70022 0x2453240758506) (w 0x21843848044812f 0x2404c83ed09ea 0x29603087c6808b 0xa4c05d8d7b18b1))))) (q (q (q (q (w 0x4fc0488103052a 0x2a62718093028a 0xa62059c0090ca5 0x240b5852900de) (w 0x36626785ae816b 0x5fa022c4530089 0x5c48b40e38bd6 0x5ec0ae81591026)) (q (w 0x442c088f10122 0x26435e856f0126 0x206c3f383c90e56 0x25c12280e30f8e) (w 0x35ec09f86a0802f 0x4040fb86630d4a 0x11b45c9838f071a 0x78409886590d6a))) (q (q (w 0x19b41e486e90fae 0x206c3f3856f07aa 0x186a00bc7f5002e 0x1ba40a9839101ca) (w 0x245fa40e38792 0x23a429880cc81cb 0x7c3dc8bb302e6 0x2a076c0090126)) (q (w 0x73c2a384ad0812 0x28cc07680f98012 0x1ff2085c009039e 0x3943e3810b0152) (w 0x5c04b80750ade 0x1f1a054c7e71036 0x414089410b81ca 0x44e2aa87fc821b)))) (q (q (q (w 0x5341e880f901b5 0x11b4077855509b6 0x1f5c0048335039e 0x1ff408687d681b7) (w 0x5c03a87e701b6 0x5e04b80a91036 0x1d600480b908a9 0x1b200bc0170fe9)) (q (w 0x1c52054c1a71cc2 0x58401b40b98d72 0x9fa01bc3ed0e46 0x6fc33586f11ca2) (w 0x2afc3d640db872e 0x43622f84a081f3 0x2e2091c283027d 0xcec08440b98012))) (q (q (w 0x4fc054815d02b2 0x2e43e385810126 0x1ba41818715001a 0x1af41f686710792) (w 0x2e600484b30132 0x73450b815d01c1 0x11b45c98015071e 0x1f5c0f081310d6a)) (q (w 0x20340c980b90116 0xfb433883c90dd2 0x206c00b83d50cda 0xa4421140158fce) (w 0x184c1b88db08173 0xe3c33587510ec6 0x3861ea8759071a 0x49e11082570b71))))))) (q (q (q (q (q (q (w 0x38410181f70195 0x32e2b08dad08ba 0x240a6852b01a1 0x5600a87f481c3) (w 0x151c5e8810d01c1 0x53406881530f62 0x1d1c1ea87590fba 0x84a068c009031a)) (q (w 0xc9a070c009039e 0x784086c009087a 0xcac19e80a90f8e 0xf6c29e849d07a6) (w 0x40c294845f0972 0x14c421280ef0342 0x138c619849f0b82 0x54c28480e10ffa))) (q (q (w 0x19c41e4872b0dd2 0x26435e83ed0e2e 0xa0c0a687e71036 0x44a054c009002a) (w 0xc2070c0ef020a 0xc61f687230a6e 0xadc22e80b90871 0x43421e8c030656)) (q (w 0x69c03d80090e2a 0x115407783ed0ce2 0x206c00b813f0f8e 0x195a05cc0a90fce) (w 0x52c08685310656 0x1f1c1e4872b09c6 0x1ff422a80ef027e 0x2e6054881b0172)))) (q (q (q (w 0x115440280690fad 0x1ff44f487d680d3 0x206c05c8068821b 0x16a034c0a90fce) (w 0x4d4039405b8012 0x24a40b9840f0b8a 0x26140298569118a 0x73c2578555001e)) (q (w 0x54034810d0012 0x11541f6867101de 0x3e05480170172 0x1fd200ac0cd034d) (w 0x2804402400f801e 0x7200bc0970506 0x4200ec8050506 0x7600e87d70506))) (q (q (w 0x36404a8a2b09a9 0x9146b480710b2e 0x242f58beb03d2 0x1c1c532803c80a7) (w 0x24c3f38de30d2e 0x14c3e388050012 0x24c318403d8cfa 0x3943e384dd0506)) (q (w 0x12dc337403d807a 0x19c46a6870909ea 0xf41ba87fd07da 0x2a8c08c403d8012) (w 0x17bc1d081c7148a 0x163c2b980671612 0x1f9c3eb81110f4e 0x2400784690506))))) (q (q (q (q (w 0x3c00b801d007a 0x18da029c01d0282 0x1f440c882810146 0xfb439187170ce2) (w 0x19c14189e880cf 0x137c1f686710fce 0x14c3fe84f509c2 0x5c007801d007a)) (q (w 0x1ff43668436802f 0x201400ec7e7013a 0x14e0478da2807b 0x5e00780170079) (w 0x9a033c11501d1 0x22419f80c102d2 0x18dc33880ef0026 0x2425983ed0b56))) (q (q (w 0x19435c87e70606 0x2c42013c0170fce 0x1bec59a880d0786 0x12c00980fd0cd2) (w 0x16ac31b83e90a66 0x1f9c0b084370502 0x1ff41f687170e46 0x5e4028017004e)) (q (w 0x201400b801d001d 0xe3c2738020802f 0x4942b9829b071a 0xf2437487d700be) (w 0x58400783d50cda 0xf400b87e7100a 0x6dc00d4017801e 0x1c3405a806b0522)))) (q (q (q (w 0x160c27280ef1456 0x37f400f818b0166 0x1f1c0498679089a 0x168c4628ae317ea) (w 0x35a200dc009001e 0x139426186171a4e 0xe9424080b30b06 0x24c2d188c50036)) (q (w 0x25c00b8bf50f8e 0x1ee200dc009001e 0x14c42a38bb3002a 0x865558ae2803b) (w 0x9e00484f91559 0x9c4628021038d 0x9143d4801b155e 0x3c00b8bf5012e))) (q (q (w 0x30a401a401b8012 0x37400e8355153e 0x384407789450f4e 0x1f1c049858100da) (w 0xf2437483bb00c2 0x26435e83ed0ce2 0x5c004800f0ffa 0x8600d80110fce)) (q (w 0x37642a3841115c5 0x9845d980290c06 0x44004814d003e 0x5c007801b0042) (w 0x8623d813a8037 0x1f1c049801d0c8d 0xd6007829701ca 0xf6004816b00dd)))))) (q (q (q (q (q (w 0x5c3f3801b0069 0x1ed447b80148037 0x14c459a834c802b 0x12e59a8154806b) (w 0x5202fca89025d 0xdf200ac5310a8e 0xd4c2d0406582d6 0x2d7c03281b680d3)) (q (w 0x151c3db406588ee 0x17dc30585610c8e 0xcac6d683730c5e 0x3bc5ba859108be) (w 0x19c417f81a711d2 0x1ae41ea875907da 0x102035c00900c2 0x1e4c0c181c70522))) (q (q (w 0x1b62a380eb036e 0x55c02080650811 0x243c98183038e 0x30c4035807b00da) (w 0x1bb40e1806103b6 0x6c3f3880d008a 0x3c03486b9002e 0x1e9c07983668083)) (q (w 0x160404882950526 0x1f1c1f78093027e 0x3c1e486e90082 0x12a020c01b0fce) (w 0xbfc0d38103165a 0x1961f6867102f6 0x12c0be844f0135 0x1c5c1e28a99040e)))) (q (q (q (w 0x23c044866907da 0x1c5c1e28a9900ca 0x1ff4406806587da 0x5c28487e70082) (w 0x1842b440418036 0x10400781cf0c0a 0x14aa034c0170036 0x2edc0a68401003a)) (q (w 0xfb43848671034e 0xd542b3406b8012 0x3dc09487a70bde 0x3c40680630342) (w 0x1a43fe87e700d6 0x5c020801b0a12 0xc641df846a80c7 0x100407781170b9a))) (q (q (w 0x73c2978555131e 0x100469d40698012 0x136c2a283bf0bda 0x5ac0c18a2b0c82) (w 0x69c34b870701da 0x19c1a58069029a 0x243f38093039e 0xa5c00a864680cf)) (q (w 0x5401a805e802b 0x40c596800902f6 0x1ff409f8581029a 0x1f1c04987e700ce) (w 0x10400d800f00c6 0x11ec4fa4015802e 0x6e00481cf052e 0x158406581270609))))) (q (q (q (q (w 0x118c22781bc806b 0x1b0c04480d50cd2 0x27a402984e11532 0x5541e2810515e2) (w 0xf2439587e30f96 0x1061f687170ce2 0x604505815901bd 0x19c4161810513d2)) (q (w 0x17e1ea866d07da 0xd92031c53f0779 0x13e424740678012 0x17dc305845f00ce) (w 0x242af82450be6 0x1ee401e800a80cf 0x293c4628ae3003e 0x19c07185eb188a))) (q (q (w 0xf61ea87590586 0x56400e8a890109 0x4fc049814d02ba 0x12cc2b7803d0f8e) (w 0x543f387d70012 0x1f9a00ec00f002e 0x743fe87d700be 0x117c51d401d802a)) (q (w 0xf600489e112ba 0x2c05883cf146d 0xf54336801f0ae6 0x18c00480990ce6) (w 0x17a448489b71536 0x7e2d9800f04d2 0x35ec49e81dd1725 0x1af41ea866d027e)))) (q (q (q (w 0xfb433880530132 0x204c01a810e80c7 0x18c3e3801f101a 0xf543ac87390c4e) (w 0x3c18b818d0e8e 0x5400b87d70fce 0x1943e9401f803a 0x7c3fe804100be)) (q (w 0x5400b8509003a 0x740108016803b 0x16403a401f801e 0x7c3fe87d7020a) (w 0x3c00e8015002e 0x20ac0b78586802f 0x17ec6a680a10f8e 0xaca00fc3ed0ce2))) (q (q (w 0x51402980bd0bfe 0x11c39586710fc2 0x11541e483ed003e 0x2743fe810505fe) (w 0x1062c08374806b 0x2d1c01140478012 0x1dc3c782910362 0x24c6f1888104ea)) (q (w 0x204c0228bf50f8e 0xfb433880250032 0xe400480990d7a 0xcc3f04023808e) (w 0xd400c80470046 0x1ff408280468047 0x4fc1ba40238046 0x2400c8023030a)))))))) (q (q (q (q (q (q (q (w 0x2eec173839c8047 0x363414580310dc2 0x1f1c10d824d0bd6 0x378c14d858f00f6) (w 0xe7c0b086370242 0x7c40283ed0ce2 0x29c3cd401f8046 0x1f1c334878b0712)) (q (w 0x4842c080bd0b96 0x4e2012c3ed0ce2 0x1354538815101a6 0x137454b8361163e) (w 0x3d413b87fd0f36 0x14c01280ef020a 0xfb4338801f0fc2 0x202011c0090046))) (q (q (w 0xcc05e865b0982 0x23c42ff80530242 0x8c00f87eb0fc2 0xf241f6872b0ce2) (w 0x1c843e3401f8032 0xb431b813f09a2 0x643e581850fa2 0x94c14f401f803e)) (q (w 0x156c48b88810396 0x1c0c35f8085081a 0x5ec5968d7b02ba 0x1af40858093027e) (w 0xe7c1618099008a 0x3ec08285090ade 0x231454440238202 0x241df83cd1a76)))) (q (q (q (w 0x1ff401187e6804b 0x2aa011c01f020a 0x17ac0e4828d0236 0x23c0ac87c7062a) (w 0x1604336807b0106 0xb0c1ea82ff08aa 0x29bc3cd40318ade 0xa340e483130672)) (q (w 0x1f1c3c585eb0552 0x1604336807b0106 0xc43f583d505fe 0x39401f40318046) (w 0xc400f8555029a 0x11c07781050ffa 0xce27180748063 0x8e00480230081))) (q (q (w 0x7c08280210ff9 0x24c17f80230062 0x13c40048bf50f8e 0x23a42ed80f8803f) (w 0x643e980930d1a 0x24f46d34021844a 0x89401082c30bc6 0xf5433683ed0ce2)) (q (w 0x7c40980990d7a 0x199c37240218032 0x21c06382bd073a 0x27fc3268259011a) (w 0x1a8c346817d0b56 0x1f4c01687d1030a 0x2643398225073e 0x369a011c01f0032))))) (q (q (q (q (w 0xb0c2f189ff120e 0x1af433980210046 0x641ea80990cda 0x864098225003e) (w 0x151c55f85bb0a55 0x5345d980238012 0x204c11284f113d2 0x1f1c01084af0ffa)) (q (w 0xfac3a383ed0ce2 0xb600f80190ad2 0x16ac25580550c99 0x640c287d10d46) (w 0xb43e380211026 0x126410189668063 0x94c1ce817d0d32 0x15b4372876108be))) (q (q (w 0x21c6dc8503023a 0xadc15c830b060e 0x19340d380fb0202 0x1c8c14184550956) (w 0xf241f687670ce2 0x7c2b4839f0062 0x1f1c0108813044a 0x124c2384021805a)) (q (w 0xda2016c5f70be6 0x31740bb862f0a06 0x182c62b81c50382 0x191c29584310bca) (w 0x151c55f837708be 0x645d9802317a2 0x7c1f587470ad2 0x8e1418009029a)))) (q (q (q (w 0x1c3c01685611019 0xb0c14d82290006 0x1d6400c8509095e 0x1ed2018c7fd07aa) (w 0x20043d1831d1b12 0xe740b2802c806b 0x1b843ae870f0c26 0x17cc6c6800305ea)) (q (w 0xa6c2b0824d0452 0xf543ac858f0586 0x3ec1f6867113d2 0x2012001c4550202) (w 0xc01c855d006e 0x40407a8031006a 0x27a422a87fd01f6 0x13c41f686710046))) (q (q (w 0x7c2b48019073e 0x15aa00fc0211026 0x18400f40218802 0x1e9c27e84d88047) (w 0x1c0c2068d3b077e 0x40407a817b165a 0xfb438480ef0342 0x206a018c00902ba)) (q (w 0x8740ff890f065e 0x7442ee857d1726 0x1cdc388802d0ac6 0x5640d08b2d0062) (w 0x14243ac85b302ba 0x160408287fd0202 0xf5433682c3003e 0x1f1c09f80230f8e)))))) (q (q (q (q (q (w 0x8c3e381230046 0x5340708580803f 0x1f1c00f8123027e 0x12a00fc4f10046) (w 0x7c3f340238f02 0x92c333822e803f 0x6842ee857d009a 0x1812016c0fb0202)) (q (w 0x1362018c5031b7a 0x2426940358012 0xfe00484d4806f 0x2d72020c00912fd) (w 0x245cb40458012 0x12e0048b74808f 0x2f42026c00918b5 0x2454740558012))) (q (q (w 0x17e004872680b3 0x1902030c0090c05 0x2401440638012 0x19600483ae8053) (w 0x1fda028c00900a1 0x16c448940098012 0x1a615487c680cf 0x1f1a035c5e90f8d)) (q (w 0x8ec3e3406d847a 0x1c659587c680df 0xfba039cc050f8d 0x9a4398407584d2) (w 0x20631187c680f7 0x15a041cc730f8d 0x9a401d405784d2 0x9e13480268077)))) (q (q (q (w 0x132007c01f001d 0x13631f863b150e 0x6e2ae801b0071 0x13201cc01f0fe9) (w 0x41c32d404d89fa 0x1e9c02687fd01fe 0x7740f1832b0666 0x24f40988b93062a)) (q (w 0xc0c01c880d0fce 0x1d6404c86d30d7a 0x19c406404d87aa 0x13142af801b0ffa) (w 0xf5439c8303009a 0x18f200dc00f014a 0x117c2bb862f0b32 0x3bc01a803f077e))) (q (q (w 0x1ce404c86d3062a 0x25c00d404d87aa 0x7c00e87dc8037 0xad4068800280cf) (w 0x6c00f87f10fe6 0xe033801f003a 0xa033c0cf1019 0x182c02840038216)) (q (w 0x19d43d885470c8e 0xb0c11285e302a6 0x19cc00f87dd0fe6 0xe00d80030132) (w 0xe001801f0039 0x6c1818dd30061 0x7c00b40038006 0x6c2b4801f0fea))))) (q (q (q (q (w 0xe6a001c00f0006 0xc3c12982950576 0x2643698dad08ba 0x87c149886a801f) (w 0x6e5ec855c802f 0xe2001c0030fad 0xe00f8003002a 0x394200ac5a3004d)) (q (w 0xdbc001401d8cd6 0x534034850e803f 0x20416f8385075a 0x2f72013c0030256) (w 0xe0c5ab80318c2a 0x9e0018027084e 0x29b42a3892f0a0d 0xe5c30840398006))) (q (q (w 0x1ad41cc861f0842 0x204c0338aed0d1a 0x1f5c406881b0f72 0x102c42883c90dd2) (w 0xe610d80390fea 0x151c02a85c915d1 0xc0b6800914da 0x2184013803880a3)) (q (w 0xc09580a50132 0xe6427480da8073 0x1ad457688f1027a 0x206c3dc81e100ce) (w 0x1cac37487d7101a 0x1fd420588510792 0x9c01c8003166e 0x9e052809910c2)))) (q (q (q (w 0xa201cc3870005 0xc05b880d0042 0xa616880028043 0xa02ac2390005) (w 0x5c4001406980da 0x2061c0800280db 0xa042c3830005 0x4ac0014087870a)) (q (w 0x1be03780028113 0xa046c2dd0005 0x1d94001408f91fe 0x2565ab80028123) (w 0xa038c0710005 0x2cdc001407380e6 0x28648580028137 0xa051ca150005))) (q (q (w 0x2dcc00140a79742 0x1ee03d80028153 0xa055c4890005 0x109c00140b18c56) (w 0xbe0178002816b 0xa041c0830005 0x24001402b8056 0x600080028013)) (q (w 0xa05bc01f0185 0x7c0164003826e 0x3e00f800e805b 0xeca00fc0a51025) (w 0x1622004c0090a8e 0x53422a864901de 0x2c5c0158279010e 0x1ff451e80208057))))))) (q (q (q (q (q (q (w 0x187c2ed84010056 0x1f5c40680670d1a 0x29410d809910c2 0x17da00fc01f004e) (w 0x3ec06380c9042a 0x13f402f803c8043 0x27a407a87fd0f4e 0x11543eb80670016)) (q (w 0xf543ac809910c2 0xe4024806d029a 0x7e0528027003e 0x9e265808100b9) (w 0x1f5c0828033028d 0x9c015c7fd0a12 0x2942b4801f00de 0x9c14b8bdc804f))) (q (q (w 0x9e00f80a50112 0x18142ae84870071 0x2942b480010056 0x7e0558027003e) (w 0x231c27184a71021 0x141a013c7fd015e 0x21c04480830052 0x7c038831700e6)) (q (w 0xa400380308053 0xc5c03980870112 0xa601c801f00e2 0x23c43fe8461004d) (w 0x409085ff00a6 0xa400f88050fae 0xf24395809910c2 0x9e40d83ed0e2e)))) (q (q (q (w 0x1f5c00089e90ff9 0x203436b88048053 0x24cc10d80691026 0x1ca015c01f0816) (w 0x212019c06b1242 0xac05a80950062 0x7c01383170066 0xc6000802e8057)) (q (w 0xac04c88610051 0x1f5a013c027029a 0x19c40980b700a6 0x294402815b02be) (w 0x102c499809910c2 0x19c05b88128053 0x8400988050242 0x29401481a5034e))) (q (q (w 0x102c499809910c2 0x6a009c3d50eb2 0x140c302808d013a 0x9c05285690026) (w 0x138c0a44013803e 0x4e05580128037 0xe2004c0090135 0x42c009401f8436)) (q (w 0x9e2e180b28027 0x195406b80070095 0x1e043802f04f2 0x141a013c02703dd) (w 0x9c014c1ef04be 0xae04587ba804f 0xb617f802d034d 0xb2013c0270071))))) (q (q (q (q (w 0x1f5c25f86710126 0x16cc0038013101a 0x4041cb8226805f 0x15c6d682950042) (w 0x5c182800f08ba 0x2454458885100fa 0x204c0c6840b09ee 0x24f43fa802f00ce)) (q (w 0x1c00987d7101a 0xb2003c0270c4e 0x132007c3ed0ce2 0xcac08287fd1536) (w 0x19b40e8830f062a 0x9ca00bc01307aa 0x86c1d682910126 0x22c400380390142))) (q (q (w 0xaa010c0130816 0x15b2013c01304da 0x7440108027003e 0x203400985b3001e) (w 0x5c15b8086801f 0x3c58b85df101a 0x201a007c7d7000e 0x5e0e2807b05f6)) (q (w 0x1e0038013001e 0x1c0a6813f0025 0x3e0498012800f 0x4c1df80250159) (w 0x13f413b8076803f 0x5401f804509ba 0xe404380290caa 0x69c3fe814d002e)))) (q (q (q (w 0xbfc43080ef020a 0x3c12280130132 0x1c04b87d7000e 0x3e028809a800f) (w 0x11c0c18ac50005 0x152c54d83bd00c6 0x1fc1c44017823e 0x3cc0a68017100a)) (q (w 0xbfc09f80ef01e2 0x25c03a80930f4e 0x2fa00bc013000e 0x1641f983fb00be) (w 0x152c02083bd00f2 0x160028019001e 0x57c33483890211 0x15401c400f818a))) (q (q (w 0x340078805000a 0xec02d8291029a 0x1fd417f8043027e 0x1c00c83030126) (w 0x25c00b84b30026 0x69c0278022800b 0x1ff44068bb702f6 0xfb433887090126)) (q (w 0x1600280970026 0x192007caab00c5 0x27a00bc0370946 0x45404880a70b1a) (w 0x231400781828043 0x374c0e380030a7e 0x29145558a9a801f 0x34bc1df87b9002e)))))) (q (q (q (q (w 0x204c3858725015a 0x97c01c4017900a 0x69c522814d0c92 0x5c70d88610f72) (w 0x8400a800f100a 0x1ea46e981c71026 0x91400980b3055e 0x23c051800a801f)) (q (w 0x9840a681b906aa 0xabc3d4800f0022 0x1412280070166 0x1ee2005c0130126) (w 0x96c004833d003a 0x27c26e862d069a 0x1d9c384801f006a 0x10c14a82930792))) (q (q (w 0x4fc0a682ff01de 0x4c1f6872f11e2 0x21fc00140098ade 0x20141958061064e) (w 0x1ff40fd801b0176 0x1fd4181856f0012 0xbfc077881b0032 0x4c09f814d0152)) (q (w 0xcf427483428007 0x3432d86630cca 0xc033805b01ce 0xa4c14a80c511e2) (w 0xbfc09f872f0ece 0xfb41e4804302f6 0x1fd4409800b1036 0x4c00380190126)))) (q (w 0x5340584003800a 0x4c0498003034e 0x60018000800b 0x1ff2001c0030061) (w 0x1f5c00980010692 0x451080048003 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h16 h31 h39 h48 h55 h56 h59 h61 h79 h94 h95 h97 h112 h120 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4127,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z982 18),Z1852,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u15 Z308 15),Z1167,Z2103,Z3399⟩,⟨(R u15 Z529 15),(R Z1337 u94 94),Z2269,Z3661⟩,⟨(R Z694 u16 16),Z1490,Z2626,Z3886⟩⟩,⟨⟨(R u65 Z118 65),Z1032,(R u34 Z1911 34),(R u126 Z3004 126)⟩,⟨Z353,Z1210,(R u98 Z2148 98),Z3491⟩,⟨(R Z564 u79 79),(R (R Z1389 u95 95) u123 123),Z2311,Z3738⟩,⟨(R u15 Z735 15),Z1617,(R (R Z2673 u50 50) u56 56),Z3930⟩⟩,⟨⟨(R Z191 u66 66),Z1069,(R u39 Z1965 39),(R u126 Z3220 126)⟩,⟨Z406,Z1247,Z2197,Z3546⟩,⟨Z612,Z1413,Z2362,Z3794⟩,⟨(R u82 Z906 82),(R u39 Z1751 39),Z2729,Z4018⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1114 82),Z2065,Z3321⟩,⟨Z455,(R Z1283 u81 81),(R u48 Z2228 48),Z3598⟩,⟨(R u15 Z634 15),Z1439,Z2499,Z3848⟩,⟨Z951,(R u34 Z1803 34),(R u126 Z2788 126),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),(R u39 Z1867 39),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z315 15) 39),(R Z1177 u95 95),(R Z2114 u97 97),Z3439⟩,⟨Z536,Z1349,Z2276,Z3686⟩,⟨Z702,(R (R Z1498 u94 94) u125 125),Z2633,Z3901⟩⟩,⟨⟨(R u65 Z128 65),Z1043,(R u34 Z1922 34),(R Z3093 u59 59)⟩,⟨(R Z378 u16 16),Z1216,(R u98 Z2157 98),Z3498⟩,⟨Z592,(R (R Z1393 u95 95) u123 123),(R Z2325 u125 125),Z3756⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1649,Z2693,Z3937⟩⟩,⟨⟨(R u1 Z206 1),Z1076,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨(R u1 Z421 1),(R Z1260 u17 17),Z2205,Z3572⟩,⟨Z616,Z1424,(R u126 Z2374 126),Z3806⟩,⟨Z917,(R u39 Z1765 39),Z2736,Z4032⟩⟩,⟨⟨Z276,Z1129,Z2076,Z3327⟩,⟨(R Z507 u66 66),(R u18 Z1290 18),(R u48 Z2235 48),Z3614⟩,⟨Z652,Z1444,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3860⟩,⟨Z961,(R u34 Z1814 34),(R u127 Z2847 127),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),Z1887,(R (R Z2990 u50 50) u62 62)⟩,⟨(R u39 Z319 39),Z1182,(R u34 Z2122 34),Z3460⟩,⟨Z547,(R (R Z1364 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨Z712,Z1503,(R Z2642 u123 123),Z3913⟩⟩,⟨⟨Z141,Z1051,(R u98 Z1937 98),Z3112⟩,⟨Z395,(R Z1231 u120 120),(R u98 Z2163 98),Z3524⟩,⟨Z597,Z1399,Z2329,Z3763⟩,⟨Z817,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2699 u114 114) u120 120),Z3946⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1083 18),(R u48 (R u39 Z2016 39) 48),(R u127 Z3260 127)⟩,⟨(R u65 Z440 65),Z1267,Z2214,Z3578⟩,⟨(R u15 Z620 15),Z1428,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3817⟩,⟨Z935,Z1792,(R Z2747 u125 125),Z4040⟩⟩,⟨⟨Z287,(R (R Z1151 u31 31) u55 55),(R Z2086 u33 33),Z3337⟩,⟨(R u15 Z513 15),(R u18 Z1302 18),(R u48 Z2242 48),Z3620⟩,⟨Z664,Z1452,Z2610,Z3868⟩,⟨(R Z966 u81 81),(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4162 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,(R (R Z1901 u97 97) u103 103),Z2995⟩,⟨(R (R Z348 u79 79) u103 103),Z1190,(R u34 Z2131 34),Z3465⟩,⟨(R Z559 u79 79),Z1370,Z2304,Z3725⟩,⟨(R Z720 u94 94),Z1514,Z2647,Z3923⟩⟩,⟨⟨Z177,Z1058,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z402,Z1236,(R (R Z2191 u47 47) u59 59),Z3540⟩,⟨Z604,Z1404,(R u48 Z2342 48),Z3787⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),(R (R Z3957 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1094 18),(R (R (R Z2058 u103 103) u112 112) u120 120),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z447 65),Z1274,(R Z2221 u123 123),Z3591⟩,⟨(R u15 Z630 15),Z1433,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3837⟩,⟨(R Z941 u17 17),Z1799,(R Z2752 u125 125),Z4047⟩⟩,⟨⟨(R Z298 u66 66),Z1156,Z2093,Z3353⟩,⟨Z522,(R u82 Z1322 82),Z2257,Z3639⟩,⟨(R Z668 u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),Z2946,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4128,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z983 18),(R u39 Z1854 39),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1168,Z2106,Z3424⟩,⟨(R u15 Z530 15),Z1341,(R Z2270 u112 112),Z3670⟩,⟨(R Z695 u16 16),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2627,Z3895⟩⟩,⟨⟨(R u65 Z125 65),Z1037,(R u34 Z1912 34),Z3007⟩,⟨Z363,Z1211,(R u98 Z2151 98),Z3493⟩,⟨Z565,(R (R Z1390 u95 95) u123 123),Z2313,Z3739⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R Z1629 u16 16) u31 31),Z2681,Z3934⟩⟩,⟨⟨Z194,(R Z1070 u81 81),(R u39 Z1971 39),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u1 Z411 1),Z1248,Z2200,Z3553⟩,⟨Z613,Z1418,(R u126 Z2363 126),Z3799⟩,⟨(R u82 Z907 82),Z1754,Z2730,Z4024⟩⟩,⟨⟨Z244,(R u82 Z1115 82),Z2067,Z3323⟩,⟨Z486,(R Z1285 u81 81),(R u48 Z2229 48),Z3602⟩,⟨Z643,Z1440,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3849⟩,⟨Z952,(R u34 Z1810 34),(R u126 Z2799 126),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4153,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1000 82),(R u39 Z1868 39),Z2965⟩,⟨(R u39 Z316 39),(R Z1179 u95 95),(R Z2115 u97 97),Z3445⟩,⟨Z541,Z1355,Z2281,Z3688⟩,⟨Z704,(R (R Z1499 u95 95) u125 125),Z2636,Z3902⟩⟩,⟨⟨(R u65 Z129 65),(R Z1044 u17 17),(R u34 Z1923 34),(R Z3094 u59 59)⟩,⟨Z381,Z1222,(R u98 Z2158 98),Z3500⟩,⟨Z593,Z1394,(R Z2326 u125 125),Z3758⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1653 u94 94) u95 95),(R (R Z2694 u114 114) u120 120),Z3938⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1077 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨(R u1 Z424 1),Z1262,Z2207,Z3574⟩,⟨Z617,Z1425,(R u126 Z2375 126),Z3809⟩,⟨Z922,(R Z1770 u33 33),Z2739,Z4034⟩⟩,⟨⟨Z277,Z1130,Z2077,Z3328⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),(R u48 Z2236 48),Z3616⟩,⟨Z653,Z1445,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3861⟩,⟨Z962,(R u98 Z1826 98),(R u127 Z2850 127),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4158 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),Z1898,(R (R Z2991 u50 50) u62 62)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1184,(R u34 Z2125 34),Z3462⟩,⟨Z548,(R (R Z1366 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨Z715,Z1506,(R Z2644 u123 123),(R (R Z3914 u56 56) u120 120)⟩⟩,⟨⟨(R Z165 u2 2),Z1052,(R u98 Z1938 98),Z3113⟩,⟨Z396,(R Z1232 u120 120),Z2170,Z3536⟩,⟨Z598,Z1400,(R u48 Z2330 48),Z3764⟩,⟨Z820,(R (R Z1657 u95 95) u128 128),Z2700,Z3951⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1087 18),(R u48 (R u39 Z2020 39) 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z441 65),Z1268,(R Z2217 u123 123),Z3579⟩,⟨(R u15 Z621 15),Z1429,(R u48 Z2446 48),Z3823⟩,⟨Z936,(R (R Z1793 u97 97) u103 103),(R Z2748 u125 125),Z4044⟩⟩,⟨⟨Z288,(R (R Z1153 u31 31) u55 55),(R Z2088 u33 33),Z3339⟩,⟨(R u15 Z517 15),(R u18 Z1305 18),Z2247,Z3632⟩,⟨(R Z665 u79 79),Z1453,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R Z967 u81 81),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4163 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z1905,(R u126 Z2997 126)⟩,⟨(R (R Z350 u79 79) u103 103),Z1196,(R u34 Z2132 34),Z3467⟩,⟨(R Z560 u79 79),Z1375,Z2306,Z3726⟩,⟨(R Z721 u94 94),(R Z1525 u62 62),Z2655,Z3924⟩⟩,⟨⟨Z184,Z1063,(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z403,Z1239,(R (R Z2193 u47 47) u59 59),Z3542⟩,⟨Z605,Z1406,(R u48 Z2344 48),Z3789⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3958⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1103 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3317⟩,⟨(R u65 Z449 65),Z1277,(R Z2222 u123 123),Z3594⟩,⟨(R u15 Z631 15),Z1436,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3840⟩,⟨Z948,(R u34 Z1800 34),Z2753,Z4048⟩⟩,⟨⟨Z300,Z1158,Z2096,Z3375⟩,⟨(R u15 Z524 15),(R u82 Z1323 82),Z2258,Z3641⟩,⟨(R Z670 u79 79),(R (R Z1470 u31 31) u61 61),Z2621,Z3883⟩,⟨(R u18 Z973 18),(R u98 Z1840 98),Z2947,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4129 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),(R u39 Z1855 39),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u39 Z310 39),Z1171,Z2109,Z3434⟩,⟨(R u15 Z531 15),Z1343,(R Z2271 u112 112),Z3680⟩,⟨Z698,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2630,Z3896⟩⟩,⟨⟨(R u65 Z126 65),Z1038,(R u34 Z1916 34),(R Z3015 u114 114)⟩,⟨(R Z375 u16 16),Z1213,(R u98 Z2152 98),Z3495⟩,⟨(R Z588 u16 16),(R Z1391 u123 123),Z2317,Z3741⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1630 u16 16) u31 31),Z2682,Z3935⟩⟩,⟨⟨(R u1 Z201 1),(R Z1072 u81 81),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨(R u1 Z417 1),Z1251,Z2201,Z3559⟩,⟨Z614,Z1421,Z2364,Z3800⟩,⟨(R u82 Z910 82),(R u39 Z1763 39),Z2732,Z4029⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1121 82),Z2070,Z3324⟩,⟨Z497,(R Z1286 u81 81),(R u48 Z2230 48),Z3603⟩,⟨Z650,Z1441,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3854⟩,⟨Z953,(R u34 Z1811 34),(R (R Z2802 u114 114) u120 120),Z4060⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4154 u56 56) u120 120),Z88,Z88⟩,(R u82 Z1007 82),(R Z1877 u33 33),Z2968⟩,⟨(R u15 Z317 15),(R Z1180 u95 95),Z2117,Z3452⟩,⟨Z542,(R Z1362 u31 31),Z2285,Z3697⟩,⟨Z706,Z1501,Z2639,Z3903⟩⟩,⟨⟨(R u65 Z130 65),(R Z1046 u17 17),(R u98 Z1932 98),(R Z3096 u59 59)⟩,⟨Z384,Z1225,(R u98 Z2160 98),Z3505⟩,⟨Z594,Z1395,(R Z2327 u125 125),Z3760⟩,⟨Z814,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2695 u114 114) u120 120),Z3944⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1081 18),Z2011,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨(R u65 Z434 65),Z1264,Z2209,Z3575⟩,⟨Z618,Z1426,(R Z2377 u112 112),Z3810⟩,⟨Z926,Z1780,Z2742,Z4035⟩⟩,⟨⟨Z281,Z1132,Z2080,Z3333⟩,⟨(R Z510 u66 66),(R u18 Z1297 18),(R u48 Z2240 48),Z3618⟩,⟨Z654,Z1446,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3864⟩,⟨Z963,(R u98 Z1827 98),(R (R Z2855 u103 103) u120 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),(R (R Z1899 u97 97) u103 103),(R u126 Z2992 126)⟩,⟨Z329,Z1187,(R u34 Z2126 34),Z3463⟩,⟨Z554,(R (R Z1367 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3719⟩,⟨(R Z718 u94 94),Z1508,(R Z2645 u123 123),Z3916⟩⟩,⟨⟨Z172,Z1053,(R u98 Z1942 98),Z3117⟩,⟨Z400,(R Z1233 u120 120),Z2174,Z3538⟩,⟨Z599,Z1401,(R u48 Z2331 48),Z3773⟩,⟨(R (R Z825 u79 79) u112 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2719,Z3955⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1088 18),(R u48 Z2026 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u65 Z443 65),Z1271,(R Z2219 u123 123),Z3581⟩,⟨(R u15 Z622 15),Z1430,(R u48 (R Z2456 u47 47) 48),Z3830⟩,⟨Z937,(R (R Z1794 u97 97) u103 103),(R Z2750 u125 125),Z4045⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1154 u31 31) u55 55),(R Z2089 u33 33),Z3341⟩,⟨(R u15 Z518 15),(R u18 Z1306 18),Z2252,Z3633⟩,⟨(R Z666 u79 79),Z1455,(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z970,(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),(R (R Z4075 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,(R u34 Z1906 34),(R u126 Z2998 126)⟩,⟨(R (R Z351 u79 79) u103 103),(R Z1205 u56 56),(R u34 Z2134 34),Z3488⟩,⟨(R Z561 u79 79),Z1381,Z2307,Z3733⟩,⟨(R Z722 u94 94),(R Z1526 u62 62),Z2656,Z3925⟩⟩,⟨⟨Z185,Z1064,(R u98 Z1950 98),(R Z3121 u123 123)⟩,⟨Z404,Z1242,(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨Z607,Z1407,(R Z2354 u62 62),Z3792⟩,⟨(R u18 Z894 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3959⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1108 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3318⟩,⟨(R u65 Z450 65),Z1280,Z2223,Z3595⟩,⟨(R u15 Z632 15),Z1437,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3842⟩,⟨Z949,(R u34 Z1801 34),(R (R (R Z2779 u50 50) u56 56) u62 62),Z4050⟩⟩,⟨⟨(R u15 Z302 15),Z1159,Z2097,Z3395⟩,⟨(R u15 Z525 15),(R u82 Z1329 82),Z2259,Z3644⟩,⟨Z671,(R (R Z1471 u31 31) u61 61),Z2623,Z3884⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),Z2948,(R (R Z4120 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),(R u39 Z1866 39),(R Z2962 u123 123)⟩,⟨(R u15 Z314 15),(R Z1176 u95 95),(R Z2112 u97 97),Z3437⟩,⟨Z532,Z1344,(R Z2275 u112 112),Z3684⟩,⟨Z701,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2632,Z3900⟩⟩,⟨⟨(R u65 Z127 65),Z1039,(R u34 Z1918 34),Z3071⟩,⟨(R Z377 u16 16),Z1214,(R u98 Z2154 98),Z3496⟩,⟨(R Z590 u16 16),(R (R Z1392 u95 95) u123 123),(R Z2323 u125 125),Z3745⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1631 u16 16) u31 31),Z2683,(R (R Z3936 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1074 u81 81),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨(R u1 Z420 1),(R Z1259 u17 17),Z2203,Z3560⟩,⟨Z615,Z1423,(R u126 Z2365 126),Z3803⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1764 39),Z2733,(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨Z275,(R Z1126 u94 94),Z2074,Z3325⟩,⟨Z498,Z1288,Z2233,Z3613⟩,⟨Z651,Z1443,Z2525,Z3858⟩,⟨Z960,(R u34 Z1813 34),(R u127 Z2843 127),(R (R Z4061 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4155,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1008 82),Z1886,Z2969⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1181 u95 95),(R u34 Z2119 34),Z3458⟩,⟨Z546,(R (R Z1363 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3703⟩,⟨Z710,Z1502,(R Z2641 u123 123),Z3908⟩⟩,⟨⟨Z139,(R Z1048 u17 17),(R u98 Z1936 98),Z3111⟩,⟨Z393,(R Z1230 u120 120),(R u98 Z2161 98),Z3521⟩,⟨Z595,Z1398,(R Z2328 u125 125),Z3762⟩,⟨Z815,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2696 u114 114) u120 120),Z3945⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1082 18),(R u48 (R u39 Z2013 39) 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z437 65),Z1265,Z2211,Z3577⟩,⟨(R u15 Z619 15),Z1427,(R u127 Z2420 127),Z3813⟩,⟨Z934,Z1781,Z2745,Z4039⟩⟩,⟨⟨Z282,Z1135,Z2083,Z3335⟩,⟨Z512,(R u18 Z1299 18),(R u48 Z2241 48),Z3619⟩,⟨Z663,Z1447,Z2594,Z3866⟩,⟨(R Z964 u81 81),(R u98 Z1828 98),Z2912,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),(R (R Z1900 u97 97) u103 103),Z2994⟩,⟨Z332,Z1188,(R u34 Z2128 34),Z3464⟩,⟨Z558,Z1369,Z2303,Z3722⟩,⟨Z719,Z1512,(R Z2646 u123 123),Z3918⟩⟩,⟨⟨Z175,Z1057,(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z401,Z1235,Z2179,Z3539⟩,⟨Z603,Z1403,(R u48 Z2333 48),Z3774⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3956⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1089 18),(R u48 Z2029 48),(R u63 Z3271 63)⟩,⟨(R u65 Z446 65),Z1273,(R Z2220 u123 123),Z3582⟩,⟨Z628,Z1432,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3835⟩,⟨(R Z940 u17 17),(R (R Z1795 u97 97) u103 103),(R Z2751 u125 125),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1155 u31 31) u55 55),Z2091,Z3352⟩,⟨(R u15 Z519 15),(R u82 Z1316 82),Z2253,Z3635⟩,⟨(R Z667 u79 79),Z1464,(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1027,(R u34 Z1910 34),(R u126 Z3003 126)⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1208 u56 56),(R u98 Z2145 98),Z3489⟩,⟨(R Z563 u79 79),(R Z1388 u95 95),Z2309,Z3735⟩,⟨(R Z723 u94 94),Z1606,(R (R Z2670 u50 50) u56 56),Z3929⟩⟩,⟨⟨(R Z190 u66 66),Z1065,(R u39 Z1962 39),(R (R Z3122 u123 123) u128 128)⟩,⟨Z405,Z1245,(R (R Z2196 u47 47) u59 59),Z3545⟩,⟨Z610,Z1412,(R u126 Z2361 126),Z3793⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1746,Z2727,Z4017⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1109 82),Z2064,Z3319⟩,⟨(R u65 Z452 65),(R Z1282 u81 81),(R u48 Z2224 48),Z3596⟩,⟨(R u15 Z633 15),Z1438,Z2488,Z3847⟩,⟨Z950,(R u34 Z1802 34),(R u126 Z2787 126),Z4054⟩⟩,⟨⟨(R u15 Z305 15),Z1162,Z2102,Z3397⟩,⟨Z528,(R u82 Z1334 82),Z2265,Z3651⟩,⟨Z690,(R (R Z1473 u31 31) u61 61),Z2624,Z3885⟩,⟨(R u18 Z981 18),Z1850,Z2958,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
