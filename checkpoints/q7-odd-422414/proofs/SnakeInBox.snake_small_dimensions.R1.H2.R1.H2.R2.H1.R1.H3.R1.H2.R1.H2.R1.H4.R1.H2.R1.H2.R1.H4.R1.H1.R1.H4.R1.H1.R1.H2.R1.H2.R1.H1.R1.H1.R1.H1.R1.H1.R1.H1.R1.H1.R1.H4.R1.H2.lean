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
private def s2568226 : Store4 := (node (node (node (node (node (lf 90119) (lf 130853629149326) (lf 1679533) (lf 90119)) (node (lf 25840603750407) (lf 106115288719541) (lf 3293511) (lf 25840603750407)) (node (lf 6789122479188201341064) (lf 127007083520135) (lf 11677319198) (lf 6789122479188201341064)) (node (lf 1482921) (lf 118211661586583) (lf 14630469699) (lf 1482921))) (node (node (lf 4764917767) (lf 63225878437907) (lf 16712097973) (lf 4764917767)) (node (lf 5570224147) (lf 9150418326558640242840) (lf 3309929) (lf 5570224147)) (node (lf 50029859659787) (lf 120410282221707) (lf 12483584058) (lf 50029859659787)) (node (lf 127005875364007) (lf 50033349713947) (lf 133056611369066) (lf 127005875364007))) (node (node (lf 900812294115631238) (lf 3825639475) (lf 3326211) (lf 900812294115631238)) (node (lf 954862087250813074) (lf 102816283967642) (lf 126453501706256) (lf 954862087250813074)) (node (lf 1946378253) (lf 573454) (lf 102266258800686) (lf 1946378253)) (node (lf 58827831861259) (lf 63229100089443) (lf 58827831861259) (lf 58827831861259))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 3162411) (lf 86321394720907)) (node (lf 100615582834835) (lf 1581216) (lf 128653061865496) (lf 100615582834835)) (node (lf 106113677861009) (lf 120410953375891) (lf 136351656640566) (lf 106113677861009)) (node (lf 368683) (lf 130857387475110) (lf 368683) (lf 368683)))) (node (node (node (lf 1335431) (lf 532527) (lf 16040911023) (lf 1335431)) (node (lf 96216999387275) (lf 106115288719513) (lf 3342667) (lf 96216999387275)) (node (lf 828750302635278472) (lf 14027399367) (lf 548894) (lf 828750302635278472)) (node (lf 30239724199943) (lf 118211594469526) (lf 119861129461846) (lf 30239724199943))) (node (node (lf 10134610055) (lf 100617462112403) (lf 2039989) (lf 10134610055)) (node (lf 10403094675) (lf 33539064487979) (lf 3187075) (lf 10403094675)) (node (lf 120407060603027) (lf 1679437) (lf 14362632278) (lf 120407060603027)) (node (lf 8486322021408760414342) (lf 122060489244874) (lf 8486322021408760414342) (lf 8486322021408760414342))) (node (node (lf 2885804043) (lf 1482931) (lf 3277079) (lf 2885804043)) (node (lf 17044108140551) (lf 35738222026781) (lf 85772107743256) (lf 17044108140551)) (node (lf 87971467575444) (lf 1728595) (lf 119858445107246) (lf 87971467575444)) (node (lf 102816082665643) (lf 128658297348258) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 3162419) (lf 112710479126669)) (node (lf 118209782161559) (lf 811075) (lf 10469269532) (lf 118209782161559)) (node (lf 352291) (lf 1089988771796639890) (lf 126456320278586) (lf 352291)) (node (lf 1417387) (lf 1925227) (lf 1417387) (lf 1417387)))) (node (node (node (lf 89070240874630) (lf 532497) (lf 7718322226) (lf 89070240874630)) (node (lf 88520417992841) (lf 136901614297241) (lf 3178841) (lf 88520417992841)) (node (lf 17044376608779) (lf 1663051) (lf 15704342558) (lf 17044376608779)) (node (lf 10847144912192639614982) (lf 712729) (lf 136353804124246) (lf 10847144912192639614982))) (node (node (lf 13355901063) (lf 102816619585683) (lf 1958111) (lf 13355901063)) (node (lf 12013723795) (lf 32989308665898) (lf 9663922192) (lf 12013723795)) (node (lf 120409073868947) (lf 1679563) (lf 15436374118) (lf 120409073868947)) (node (lf 101166412513416) (lf 999919527894007962) (lf 101166412513416) (lf 101166412513416))) (node (node (lf 10403029131) (lf 31339772796951) (lf 3195173) (lf 10403029131)) (node (lf 30238650327059) (lf 11658617006051033448476) (lf 95667712540696) (lf 30238650327059)) (node (lf 17044242358287) (lf 63228026183699) (lf 136351119769646) (lf 17044242358287)) (node (lf 102816082649227) (lf 6913024071) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 1140973579) (lf 66524279136309) (lf 3350935) (lf 1140973579)) (node (lf 963870386017198226) (lf 1745101) (lf 117658213859356) (lf 963870386017198226)) (node (lf 1400995) (lf 1745045) (lf 12885450816) (lf 1400995)) (node (lf 3154468879) (lf 7181254698) (lf 3154468879) (lf 3154468879)))) (node (node (node (lf 1543626759) (lf 63225878454323) (lf 16309313715) (lf 1543626759)) (node (lf 936836693155233928) (lf 136902151184553) (lf 3318163) (lf 936836693155233928)) (node (lf 32437539397643) (lf 6107521035) (lf 11678277678) (lf 32437539397643)) (node (lf 100616656707719) (lf 1794139) (lf 136354072559706) (lf 100616656707719))) (node (node (lf 84122371432583) (lf 6863008549520194945170) (lf 3195139) (lf 84122371432583)) (node (lf 14161436819) (lf 102816351084699) (lf 102264245534736) (lf 14161436819)) (node (lf 981886983818403986) (lf 1679501) (lf 16241680498) (lf 981886983818403986)) (node (lf 58827831877675) (lf 191321063653404) (lf 58827831877675) (lf 58827831877675))) (node (node (lf 13624270987) (lf 30239925518358) (lf 3326245) (lf 13624270987)) (node (lf 47830836371463) (lf 4362567736) (lf 10201096216) (lf 47830836371463)) (node (lf 17044175241230) (lf 120410953392339) (lf 119858981978166) (lf 17044175241230)) (node (lf 6862972516324592599178) (lf 131407143297191) (lf 6862972516324592599178) (lf 6862972516324592599178))) (node (node (lf 2080514063) (lf 35737953542169) (lf 3293509) (lf 2080514063)) (node (lf 84122774184073) (lf 6912794631) (lf 133051376877596) (lf 84122774184073)) (node (lf 160532187676706) (lf 5839052823) (lf 128655746220096) (lf 160532187676706)) (node (lf 131403384971407) (lf 15772246187) (lf 131403384971407) (lf 131403384971407))))) (node (node (node (node (lf 9518817198302440800262) (lf 130853629116558) (lf 15705145516) (lf 9518817198302440800262)) (node (lf 2080497671) (lf 101717107974297) (lf 3342663) (lf 2080497671)) (node (lf 720660063086346376) (lf 127008023044231) (lf 12214255646) (lf 720660063086346376)) (node (lf 1482925) (lf 122609976533143) (lf 15435874371) (lf 1482925))) (node (node (lf 10134560903) (lf 92487031301390908245950482) (lf 1990869) (lf 10134560903)) (node (lf 3422773267) (lf 9150449853405433495704) (lf 3342697) (lf 3422773267)) (node (lf 50031738740763) (lf 129207314768011) (lf 12885426211) (lf 50031738740763)) (node (lf 127005338427527) (lf 50033282596890) (lf 136355146301546) (lf 127005338427527))) (node (node (lf 900812294652502150) (lf 4094074931) (lf 3350935) (lf 900812294652502150)) (node (lf 954862087519248530) (lf 102816283967642) (lf 128652524994576) (lf 954862087519248530)) (node (lf 86322065875085) (lf 4966629390) (lf 105564793733166) (lf 86322065875085)) (node (lf 90067113590792198824411146) (lf 13060772241828601151522) (lf 90067113590792198824411146) (lf 90067113590792198824411146))) (node (node (lf 95117487743115) (lf 828762948696850582) (lf 3195179) (lf 95117487743115)) (node (lf 118207768879251) (lf 581699) (lf 133051108442136) (lf 118207768879251)) (node (lf 105563922071704) (lf 133605092909203) (lf 105565599039546) (lf 105563922071704)) (node (lf 4094009387) (lf 1071983720075411622) (lf 4094009387) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 385041) (lf 131407344877742) (lf 1204363)) (node (lf 96216999387271) (lf 136902151184567) (lf 3162451) (lf 96216999387271)) (node (lf 828750302635262088) (lf 13490512009) (lf 14362001438) (lf 828750302635262088)) (node (lf 56628540203047) (lf 122060220711062) (lf 126458199326806) (lf 56628540203047))) (node (node (lf 11208351879) (lf 133602945179827) (lf 136355683926196) (lf 11208351879)) (node (lf 12013707411) (lf 33539064487963) (lf 3219847) (lf 12013707411)) (node (lf 102814874558603) (lf 630859) (lf 14630469667) (lf 102814874558603)) (node (lf 12416524455) (lf 122060489244826) (lf 12416524455) (lf 12416524455))) (node (node (lf 5033287691) (lf 1515701) (lf 3293463) (lf 5033287691)) (node (lf 30238650343447) (lf 33539064504349) (lf 10200793112) (lf 30238650343447)) (node (lf 87971467575436) (lf 63228026216531) (lf 126455514972206) (lf 87971467575436)) (node (lf 129204361732267) (lf 133056343859362) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 918828892453707914) (lf 100617260679318) (lf 3309875) (lf 918828892453707914)) (node (lf 118209782145171) (lf 21743894594) (lf 95667980976156) (lf 118209782145171)) (node (lf 417827) (lf 1089990970819895442) (lf 128655343566906) (lf 417827)) (node (lf 1417357) (lf 58830516477995) (lf 1417357) (lf 1417357)))) (node (node (node (lf 1105927) (lf 1466419) (lf 7718191154) (lf 1105927)) (node (lf 720655664502898824) (lf 106115288703129) (lf 3211609) (lf 720655664502898824)) (node (lf 32437673631771) (lf 6107537483) (lf 16241279006) (lf 32437673631771)) (node (lf 100617059377319) (lf 8120885273) (lf 126458467762266) (lf 100617059377319))) (node (node (lf 13356032135) (lf 133603213631667) (lf 1949918) (lf 13356032135)) (node (lf 14161207443) (lf 32989308665882) (lf 9663963152) (lf 14161207443)) (node (lf 120409073868939) (lf 13758980237) (lf 15704342563) (lf 120409073868939)) (node (lf 1400875) (lf 745549) (lf 1400875) (lf 1400875))) (node (node (lf 11476770955) (lf 30790016974886) (lf 3227941) (lf 11476770955)) (node (lf 47830836371475) (lf 11658630518499183001628) (lf 100065759117336) (lf 47830836371475)) (node (lf 2080587798) (lf 12470404365078690807826) (lf 102266795671606) (lf 2080587798)) (node (lf 129205167055019) (lf 6913024039) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 17043571204103) (lf 35737953558553) (lf 3178821) (lf 17043571204103)) (node (lf 963870386017198214) (lf 14228750536) (lf 119857237147676) (lf 963870386017198214)) (node (lf 1466531) (lf 1761367) (lf 117660629778496) (lf 1466531)) (node (lf 3154436111) (lf 58830449360938) (lf 3154436111) (lf 3154436111)))) (node (node (node (lf 2617368583) (lf 32439284424723) (lf 16309182643) (lf 2617368583)) (node (lf 1204243) (lf 136902151184537) (lf 3162467) (lf 1204243)) (node (lf 32437673615379) (lf 7181262859) (lf 12214255651) (lf 32437673615379)) (node (lf 127005875314855) (lf 6107586635) (lf 128658296356966) (lf 127005875314855))) (node (node (lf 92918464454791) (lf 8929043885775664726162) (lf 3227907) (lf 92918464454791)) (node (lf 86321931657363) (lf 12550815914) (lf 105562780467216) (lf 86321931657363)) (node (lf 981886983818403978) (lf 5033746447) (lf 16643981347) (lf 981886983818403978)) (node (lf 32438747488267) (lf 14967070935) (lf 32438747488267) (lf 32438747488267))) (node (node (lf 11476885643) (lf 101717107957927) (lf 3162407) (lf 11476885643)) (node (lf 47832447049751) (lf 12953518240) (lf 117657945423896) (lf 47832447049751)) (node (lf 88521223381137) (lf 133605092925651) (lf 126456051843126) (lf 88521223381137)) (node (lf 8633859947400709554314) (lf 130857387704518) (lf 8633859947400709554314) (lf 8633859947400709554314))) (node (node (lf 3154255887) (lf 66524816023605) (lf 3342661) (lf 3154255887)) (node (lf 101715094462613) (lf 12027736550504384708614) (lf 136349911810076) (lf 101715094462613)) (node (lf 1384611) (lf 47834259308566) (lf 133053792796736) (lf 1384611)) (node (lf 96218677297294) (lf 1071985919098699946) (lf 96218677297294) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 1071952929991475342) (lf 16040943847) (lf 1138823)) (node (lf 3154239495) (lf 136901614297269) (lf 3162443) (lf 3154239495)) (node (lf 828750302635278484) (lf 126458200129735) (lf 12482723870) (lf 828750302635278484)) (node (lf 98967590600866) (lf 122060220809414) (lf 16241279043) (lf 98967590600866))) (node (node (lf 11208302727) (lf 92487031319405306755432466) (lf 1990837) (lf 11208302727)) (node (lf 5570256915) (lf 9150449853405299277976) (lf 3285391) (lf 5570256915)) (node (lf 85232590957988797898440714) (lf 119860459298954) (lf 12886237248) (lf 85232590957988797898440714)) (node (lf 6715398561535624495238) (lf 122610245066907) (lf 136355683172466) (lf 6715398561535624495238))) (node (node (lf 1138699) (lf 12416622771) (lf 3211529) (lf 1138699)) (node (lf 1237015) (lf 35738222026805) (lf 133050571571216) (lf 1237015)) (node (lf 720662262378037388) (lf 14027423888) (lf 11677491246) (lf 720662262378037388)) (node (lf 90068884478223274941366282) (lf 13060808270625620115490) (lf 90068884478223274941366282) (lf 90068884478223274941366282))) (node (node (lf 95118293049483) (lf 101167352135846) (lf 3244331) (lf 95118293049483)) (node (lf 100615582834823) (lf 614467) (lf 136349643374616) (lf 100615582834823)) (node (lf 105563922071696) (lf 133605361344659) (lf 117660227125306) (lf 105563922071696)) (node (lf 499757) (lf 991335) (lf 499757) (lf 499757)))) (node (node (node (lf 1335435) (lf 4362444817) (lf 1990771) (lf 1335435)) (node (lf 79174434898054) (lf 101717107875993) (lf 3277139) (lf 79174434898054)) (node (lf 1269787) (lf 14027399305) (lf 14630469662) (lf 1269787)) (node (lf 56628540137479) (lf 999917328870719638) (lf 128657222615126) (lf 56628540137479))) (node (node (lf 13355835527) (lf 102816485367955) (lf 2039929) (lf 13355835527)) (node (lf 14161191059) (lf 33539064422427) (lf 83572547584016) (lf 14161191059)) (node (lf 120407060603019) (lf 630797) (lf 14631067738) (lf 120407060603019)) (node (lf 11342766217) (lf 122060489179290) (lf 11342766217) (lf 11342766217))) (node (node (lf 2885902347) (lf 1482901) (lf 3244315) (lf 2885902347)) (node (lf 47830836387863) (lf 33539064438813) (lf 10200834072) (lf 47830836387863)) (node (lf 86321998758028) (lf 50033618214931) (lf 128654538260526) (lf 86321998758028)) (node (lf 102815948431499) (lf 133056612294818) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 1171471) (lf 1515577) (lf 3211577) (lf 1171471)) (node (lf 118209782145159) (lf 1679561) (lf 100066027552796) (lf 118209782145159)) (node (lf 811043) (lf 1745107) (lf 133053390143546) (lf 811043)) (node (lf 1433647) (lf 7181451338) (lf 1433647) (lf 1433647)))) (node (node (node (lf 1543577607) (lf 32439284441139) (lf 63228495937586) (lf 1543577607)) (node (lf 936828446616682632) (lf 136902151184565) (lf 3244381) (lf 936828446616682632)) (node (lf 50029859676187) (lf 7181279307) (lf 16643981342) (lf 50029859676187)) (node (lf 96218610196615) (lf 991257) (lf 128657491050586) (lf 96218610196615))) (node (node (lf 7305658333200028598407) (lf 133602945163411) (lf 3162371) (lf 7305658333200028598407)) (node (lf 12013756563) (lf 32989308600346) (lf 10939924496) (lf 12013756563)) (node (lf 837755303000948874) (lf 1712333) (lf 15704809578) (lf 837755303000948874)) (node (lf 32438747504683) (lf 745501) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 10403045515) (lf 30790016974870) (lf 3260709) (lf 10403045515)) (node (lf 47832446984211) (lf 1581121) (lf 102264782405656) (lf 47832446984211)) (node (lf 2080587790) (lf 12470512451469747699730) (lf 105565330604086) (lf 2080587790)) (node (lf 129204361715851) (lf 56631426072614) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 1140973575) (lf 66524816023607) (lf 3195205) (lf 1140973575)) (node (lf 963870385950048390) (lf 1630279) (lf 126454307012636) (lf 963870385950048390)) (node (lf 1859747) (lf 5839151175) (lf 119859653066816) (lf 1859747)) (node (lf 25841409253391) (lf 16040943787) (lf 25841409253391) (lf 25841409253391)))) (node (node (node (lf 4764852231) (lf 63225878470707) (lf 133605831098546) (lf 4764852231)) (node (lf 1812127763) (lf 136901614182553) (lf 3309923) (lf 1812127763)) (node (lf 50029859659795) (lf 99740291233316286277107722) (lf 12215148598) (lf 50029859659795)) (node (lf 127004935774343) (lf 6107586587) (lf 133056342933606) (lf 127004935774343))) (node (node (lf 92919001325703) (lf 8929061900174174208146) (lf 3260675) (lf 92919001325703)) (node (lf 99516339658901) (lf 12550815898) (lf 117657408552976) (lf 99516339658901)) (node (lf 981886983751221386) (lf 606278) (lf 16644333688) (lf 981886983751221386)) (node (lf 58827831894059) (lf 14967062742) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 13624369291) (lf 101717107957911) (lf 3211559) (lf 13624369291)) (node (lf 84023517438318590189256710) (lf 1581240) (lf 119856968712216) (lf 84023517438318590189256710)) (node (lf 106113677893785) (lf 118211795902611) (lf 128655075131446) (lf 106113677893785)) (node (lf 8633913990596238000266) (lf 130857387704486) (lf 8633913990596238000266) (lf 8633913990596238000266))) (node (node (lf 2080497675) (lf 66524816023577) (lf 3162439) (lf 2080497675)) (node (lf 101715631349911) (lf 127008023060679) (lf 286750) (lf 101715631349911)) (node (lf 1417379) (lf 122609976631495) (lf 136352327729216) (lf 1417379)) (node (lf 130853629149350) (lf 1925325) (lf 130853629149350) (lf 130853629149350))))) (node (node (node (node (lf 1204359) (lf 385069) (lf 16040943791) (lf 1204359)) (node (lf 3154370575) (lf 106115288719529) (lf 3244363) (lf 3154370575)) (node (lf 828746454143238280) (lf 126457260597382) (lf 12885426206) (lf 828746454143238280)) (node (lf 1368103) (lf 122060220809366) (lf 16643981379) (lf 1368103))) (node (node (lf 13355786375) (lf 102816619602099) (lf 2040021) (lf 13355786375)) (node (lf 5570453523) (lf 1531963) (lf 3252619) (lf 5570453523)) (node (lf 102814874558611) (lf 128656552321162) (lf 14362001443) (lf 102814874558611)) (node (lf 8486285992611741450374) (lf 122610245001371) (lf 8486285992611741450374) (lf 8486285992611741450374))) (node (node (lf 1812062219) (lf 12148170901) (lf 3211543) (lf 1812062219)) (node (lf 17044108140563) (lf 35738222026797) (lf 136349106503696) (lf 17044108140563)) (node (lf 720662262378037388) (lf 14027391120) (lf 117659421818926) (lf 720662262378037388)) (node (lf 90068884532266470469812234) (lf 133606435250403) (lf 90068884532266470469812234) (lf 90068884532266470469812234))) (node (node (lf 95118293082253) (lf 101167352135830) (lf 3309867) (lf 95118293082253)) (node (lf 118207768879239) (lf 680003) (lf 10469228572) (lf 118207768879239)) (node (lf 319523) (lf 981902380739747986) (lf 119859250413626) (lf 319523)) (node (lf 11611234445) (lf 24160174182) (lf 11611234445) (lf 11611234445)))) (node (node (node (lf 1335443) (lf 532525) (lf 7718322258) (lf 1335443)) (node (lf 9346788458504) (lf 136901614297257) (lf 3342675) (lf 9346788458504)) (node (lf 17044376608787) (lf 114362699792520) (lf 15435874334) (lf 17044376608787)) (node (lf 10847144907794593103878) (lf 991319) (lf 133055269191766) (lf 10847144907794593103878))) (node (node (lf 11208417415) (lf 133603213615283) (lf 2039992) (lf 11208417415)) (node (lf 10403111059) (lf 32439015923739) (lf 85771570872336) (lf 10403111059)) (node (lf 120409073885339) (lf 14027432139) (lf 15435874339) (lf 120409073885339)) (node (lf 12416524425) (lf 120410617757850) (lf 12416524425) (lf 12416524425))) (node (node (lf 5033385995) (lf 1499191) (lf 3178789) (lf 5033385995)) (node (lf 47832447000599) (lf 35738221977629) (lf 10939990040) (lf 47832447000599)) (node (lf 87971467526284) (lf 63227757748243) (lf 133052584837166) (lf 87971467526284)) (node (lf 129205167038635) (lf 1892455) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 17043571204107) (lf 35737953558581) (lf 3277117) (lf 17043571204107)) (node (lf 819738705199775878) (lf 1745097) (lf 102265050841116) (lf 819738705199775878)) (node (lf 1368227) (lf 14295916693) (lf 136351925076026) (lf 1368227)) (node (lf 3154468903) (lf 7181451306) (lf 3154468903) (lf 3154468903)))) (node (node (node (lf 2617319431) (lf 63225610018867) (lf 16309313747) (lf 2617319431)) (node (lf 936836693155233932) (lf 106115288604825) (lf 3342685) (lf 936836693155233932)) (node (lf 32437539397651) (lf 7181393995) (lf 11677319203) (lf 32437539397651)) (node (lf 127005338443943) (lf 189124053745688) (lf 133055537627226) (lf 127005338443943))) (node (node (lf 145137145552902) (lf 133603213598867) (lf 3187075) (lf 145137145552902)) (node (lf 14161240211) (lf 32438948806682) (lf 100065222246416) (lf 14161240211)) (node (lf 981870491076804746) (lf 14027432077) (lf 16241279011) (lf 981870491076804746)) (node (lf 58827026571307) (lf 630813) (lf 58827026571307) (lf 58827026571307))) (node (node (lf 11476787339) (lf 30790016876566) (lf 3309861) (lf 11476787339)) (node (lf 30238650327047) (lf 4362575929) (lf 105563317338136) (lf 30238650327047)) (node (lf 2080555022) (lf 12470512453668770955282) (lf 117659958689846) (lf 2080555022)) (node (lf 129205167022219) (lf 127008828350631) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 25840603766799) (lf 66524279136281) (lf 3227973) (lf 25840603766799)) (node (lf 1253401) (lf 6912925767) (lf 128653330300956) (lf 1253401)) (node (lf 434221) (lf 5839151127) (lf 126456722931776) (lf 434221)) (node (lf 25841342136334) (lf 15772442795) (lf 25841342136334) (lf 25841342136334)))) (node (node (node (lf 2617434119) (lf 63225610002451) (lf 2040051) (lf 2617434119)) (node (lf 3422740499) (lf 9150449853405433594008) (lf 3342691) (lf 3422740499)) (node (lf 32437673615371) (lf 129207314784459) (lf 12482723875) (lf 32437673615371)) (node (lf 100617059360903) (lf 6107521051) (lf 136354877866086) (lf 100617059360903))) (node (node (lf 92919001391241) (lf 1482805) (lf 3293443) (lf 92919001391241)) (node (lf 117108525703317) (lf 12550750362) (lf 119856431841296) (lf 117108525703317)) (node (lf 1286173) (lf 606222) (lf 100067235512366) (lf 1286173)) (node (lf 58827026554891) (lf 1859683) (lf 58827026554891) (lf 58827026554891))) (node (node (lf 13624500363) (lf 101717107859607) (lf 3309863) (lf 13624500363)) (node (lf 84023517546404981246148614) (lf 12953518240) (lf 126454038577176) (lf 84023517546404981246148614)) (node (lf 106113677893777) (lf 133605361377491) (lf 133053121708086) (lf 106113677893777)) (node (lf 1417261) (lf 127008761233574) (lf 1417261) (lf 1417261))) (node (node (lf 3154239499) (lf 11511308765289750364184) (lf 3211591) (lf 3154239499)) (node (lf 101715094462601) (lf 118210990497927) (lf 1335326) (lf 101715094462601)) (node (lf 1417385) (lf 122609976631447) (lf 14362001475) (lf 1417385)) (node (lf 1071952929991475342) (lf 1925293) (lf 1071952929991475342) (lf 1071952929991475342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf942d3c39509bd 0x16ae09181528b53 0x16b62cc85150ade 0x167a2d7c0af0579) (w 0x43415e45a78b4e 0x16ce1e383da8b63 0x16d62c981230ad1 0x5e423c849908ad)) (q (w 0x6ac13345b785d6 0x16ee13682668b73 0x5522dec35f0751 0x74c10245bf8246) (w 0x170e0d982be8b83 0x1716072819f04d1 0x13ca2e3c2330575 0x9aa2e4c2d90592))) (q (q (w 0xe2a2e5c3d5030e 0xe3c2b745cd81ce 0x8dc00845cf8aca 0x12a423445d182e6) (w 0x11a60bc8223089e 0xe2a2e9c27504a5 0x16c40aa45d58612 0x175e06581568b63)) (q (w 0xf722ecc2450471 0xa4c0c245db8342 0x177e29480108bbb 0x159c094812d0021) (w 0x14b400845e18a42 0x4bc093812b0a5b 0x149400845e18bc2 0x148629080108a4b)))) (q (q (q (w 0x4e22eec2970bb9 0x3d209cc13b0016 0x1474008413b815e 0x155c13a85908a3b) (w 0x68413545e38ae6 0x179e1c785148bcb 0x17a62ab838f0ac1 0x5e423684ab08a1)) (q (w 0x11b6148826688a3 0xbaa294c5290309 0x5cc15d45eb88e6 0x11622eec5dd02e2) (w 0x812221c1790886 0x96c008845980aa 0x72415f82bb016a 0x17be09982be8bdb))) (q (q (w 0x17c615e805b0575 0x17ce0b7817304d5 0xf822fac1d303f9 0x8122fbc1a10812) (w 0xb2427a45f98342 0xf942be45fb8ad2 0x9fe228827e8bfb 0x10c40e88459057d)) (q (w 0x116628c801088a3 0x144228cc5f30021 0x91c06145f38782 0x18060e882008bff) (w 0x69a301c35d070d 0x44c27a41a782de 0x99a302c5690a1e 0x1542303c0e10462))))) (q (q (q (q (w 0xa7a304c547071e 0xa8214fc2a30302 0x164a151c17f0306 0xaf2305c5590316) (w 0x12a421a460d848a 0x5e4001844f0c1f 0x6de0db81bf0c23 0xf520dfc1bd03ed)) (q (w 0x10d40014613830e 0x9d42724435886e 0x62c1ea443784e6 0xf2e0ba83ca8c2b) (w 0x185e02d805d07f5 0xfea30cc3d304a5 0xeaa02cc05700b2 0x874159461b8262))) (q (q (w 0x187e0de83f08c3b 0x122e23984a90915 0x15f2242c4a90909 0xd7c1d8462184ee) (w 0x189605783868c47 0xa92313c21304d5 0xf042bc462982fe 0x133c008462b8aee)) (q (w 0xc3078472899f 0x101c1e4447385d6 0x86c308460f8812 0x1940a2462d842a) (w 0x5ee0bd801080cb 0xb0a317c23304d5 0x8cc15e46318466 0x18d61af83868c67)))) (q (q (q (w 0x107231bc0cd02a5 0x8a413346398466 0xc4c18c84728453 0xea402e83268c77) (w 0x106c215463d8756 0xabc20a463f8492 0xc2c021464187e6 0xb7a321c1af004e)) (q (w 0x44c0a9464582ba 0x192604381548c8f 0x51a325c42305e5 0x1e40ab464d80c2) (w 0x19461fb82ba8c9f 0xbaa329c28d04d1 0x75c2e8447b88f6 0xe1401883868cab))) (q (q (w 0x196609182b68caf 0x108c32dc3fd05e5 0x197e14884d08cbb 0x99a330c0db02a5) (w 0x66c1ee46638166 0x197e32f853e8ccb 0xbaa23bc47705d5 0x122c175447988f2)) (q (w 0x199e06d82548917 0x552334c2f70679 0xbd41a0466b80f2 0x55c336c0c50716) (w 0x99c01782648cdf 0x17fe05585fe8ce3 0x8f21e4c1750791 0x5bc0d2423d82e6)))))) (q (q (q (q (q (w 0xf360ba83cc834b 0x76211dc1730475 0x5c40ee41d982e2 0x76e0b881da83bb) (w 0x8e20d4c16f0351 0x5cc2ec423982e6 0x188e1dd86228bb3 0x712307c1750c1d)) (q (w 0xb8c17d41c582d2 0xc76172831c85f7 0x8920e3c169038d 0x5ac111422582d6) (w 0xd5e17383568447 0xd521a9c2e706a5 0x5a40e1435585ce 0x6460b381908387))) (q (q (w 0xf120c7c167031d 0x5b41e143c582da 0x180e07186028787 0x9fa234c16b08d1) (w 0x5a40db427f8a76 0x18ee172863a836f 0xa2f6c17d0bd9 0x1104001443f887e)) (q (w 0x10e621c80028883 0xa21dc43b0005 0x113c0bc4003887a 0x113e2298178887b) (w 0x5e2229c45502f1 0x11d4175417988ae 0x1156254849a85d7 0x116a22bc4a908f9)))) (q (q (q (w 0x12a4230445b8952 0x118e255846288c3 0xbaa21cc4ab0871 0x129c21d42eb8956) (w 0x113e253844e8877 0xa23ac4a708ed 0x12942294003894a 0x112e24c844a88a7)) (q (w 0x10fa23bc4990901 0x126423c443f8932 0x1106238844088f3 0x420b7c16f0021) (w 0x5c4008417582ea 0x5ce0b9801082e3 0x420bec17d0021 0x14c4008447189fe))) (q (q (w 0x120629c801088fb 0x4224cc53d0021 0x12d4008449b8a6a 0x2600481848023) (w 0x612006c00d0309 0xba41e2400f801e 0xf0e17483c2830b 0x19a21e2c36d0c7d)) (q (w 0x9742ec44a5862e 0x9601281a6894f 0x12a6006800902e5 0x76a255c2c905b1) (w 0x2dc15e44b580b6 0x14c621f846a89ff 0x11021b6c36d0839 0x14d60ab80d901a6))))) (q (q (q (q (w 0x116229cc441091d 0x14f6006800f0012 0x16ea31fc079067d 0x9b416e45bb8426) (w 0x19d61a483aa8ce7 0x54c2804677821a 0x19ee015816e8cf3 0x18ea33ec4790941)) (q (w 0x2bc22c467f81a6 0x1162340c3870cae 0xea41d580af00ba 0xd64341c3870cae) (w 0x1a1e08683ac8d0b 0xea232fc6610cbd 0x84c15e46898622 0x1a3614486448d17))) (q (q (w 0xd52347c06d067d 0x7417d43558916 0x1a4619f833d0917 0xc5c1e1839b081d) (w 0x11e423f849d0d22 0xecc2a283e505d6 0x1a4e2a8838f0aa2 0xfb434883d10679)) (q (w 0xe3c32e854d062e 0x194e0cd86528d2b 0xcfc19e847f0915 0x2cc1b5448b85d6) (w 0x110234bc38b070a 0x92415e46998106 0x1a7617e83da8d37 0x15342d9c4050b65)))) (q (q (q (w 0x152c24582fd062e 0x11fc1c7869507ca 0x18241d9854505d6 0x1a4e2a886930a9e) (w 0xcf234ac0e90715 0x64220469f8656 0x1a861a0833d0096 0x125623a84950771)) (q (w 0x104420780a706a5 0xeac1918680814f 0x1162340c3bb0752 0xea41d68361025a) (w 0x12c18e46a38776 0x1732352c341067a 0xc8c179845905fa 0xbea18fc3bb063e))) (q (q (w 0x121c18e86a50002 0xbac23a848b08fe 0xbd42e686a28003 0x41db869f09d6) (w 0xfa43408361063e 0xe5426883730a8a 0x15241dd854b0d0a 0xc7606286788003)) (q (w 0x88420a83eb056d 0x14042a081530d42 0xbd418184590266 0xd84086831d0716) (w 0xc441d483ad0692 0x145c2a2847b0916 0xc762a583bb06e6 0x118c0bc82190385))))))) (q (q (q (q (q (q (w 0x11dc02481e10826 0x1a441f8834908fe 0xca4195863d067e 0x145c000854d063a) (w 0x18242a883bb06e6 0x1542000c6930a92 0xcac1f6431d87ca 0x618e8000863f)) (q (w 0xc761dd835f0d05 0x182418e80010a9d 0x128a000c6930a92 0x1a2419e431d8886) (w 0x118e1dd838505ea 0xaf223ac4050865 0xc0c1c5412f825e 0x1f41db847288ef))) (q (q (w 0x4ac15f447f82aa 0xeb405b8368890f 0xbdc1ed854a8917 0xc7c34f83bf05ea) (w 0xc9400583668947 0x182605c84fe8a83 0x19e617782fd0d2d 0xeb2340c3110759)) (q (w 0x2c05b8683864e 0x712344c63d06d2 0x17aa0e2c44f08ca 0xcac227c6a5090a) (w 0x104a232c66905ee 0x19f41f342218442 0x19f614582dc890b 0x1a4e1d6831107d9)))) (q (q (q (w 0x9ac13482450479 0xd3c069837a8d4f 0x11961f484648d53 0xea223bc0ed08ed) (w 0xa7429e448b8916 0xe44268842f0852 0xeec2a386ab87fe 0x1abe00084750d5b)) (q (w 0xe141a483d1081d 0x1ac6188833d05ea 0xe2c17a869f089d 0xeb40868153018a) (w 0x151423285470d62 0x10ba232c54907d2 0x1ab423246b18536 0x1abc2a580010a92))) (q (q (w 0x11962a485010a9e 0xd84356c1290755 0xeec351832108b2 0x43431b865e88b3) (w 0xd243348311075e 0x103a32fc42f081e 0x54c06283870692 0x151c1dd8693021a)) (q (w 0x152c1e080010cbe 0x14f420086888cbf 0x10bc125829d084e 0xe4426880010a92) (w 0x128c24244d18a8e 0x15142a384d10862 0x153400083cf085a 0x97c0d244a388ca))))) (q (q (q (q (w 0xe2c1ef802f0356 0x87c086847e834b 0x116429f83ad09d6 0xcf4179826b0622) (w 0xc0c17e83d90702 0x104c10981a505ea 0x20c1a4842f0866 0xeec342866f08c6)) (q (w 0xf3428b85450946 0x153c2a4850108ca 0x14042a7865f0002 0x6962a484650a9a) (w 0x97e15f80b50475 0xc4424544598576 0x20c220848888c7 0x1aa41a086a500fa))) (q (q (w 0xa44217446585ee 0x122611382bc88ff 0x196a251c6ab0001 0x10bc0d583e105fa) (w 0x109c1ff84290a7a 0x42518547080a 0x10a4147853c8947 0x10ba268c3ff085e)) (q (w 0x186420844eb851e 0x83c16c81790486 0x10bc13682990a86 0x1514268853f08f2) (w 0xffc214853d0a2e 0x153c0d280010766 0x1212251c4a30a96 0xecc1e7842d0a8a)))) (q (q (q (w 0x152c1e083ec890b 0x153418b854f090a 0x69600081a50946 0x54a242c3650839) (w 0x107c0d244a38196 0x7a40ec40018002 0x56c0338144834b 0x134621382f2828b)) (q (w 0x145e0aa81110a69 0x55229ac20f0885 0x36c0ab453d821a 0x15160af82de8a7f) (w 0x15261b180eb070d 0x1ab22a5c1c107e5 0xa74217454d86ca 0x1be03784348c33))) (q (q (w 0x100a13dc27b0885 0x174415e465b85e2 0x19be06582548cbf 0x5ba342c299085d) (w 0xafa059c02f0166 0x9f42b0468983a2 0x1a960e982c28d47 0x1562355c3c707f5)) (q (w 0x47c22046ad862e 0x9e416c46af8236 0x22c10146b3858a 0x1ade0e982be8d6b) (w 0x1ae61d680b70751 0xc9235dc19707b9 0x1af61fd83258662 0x53a35fc2370579)))))) (q (q (q (q (q (w 0x7f2360c14b0152 0x2d415d46c3832e 0x4540aa46c5857e 0x1b26124823a8d8f) (w 0x5ca19ac33505e5 0x92411c46cb8162 0xd841c346cd883a 0x1b461af841c8d9f)) (q (w 0x1b4e1af82490839 0xd7c36982390839 0x1b4e0d082688473 0x1b560b8816f0409) (w 0x99a0d2c1a507f5 0x69c0c081ab047a 0x82c25c46d78d4e 0x1b6e10e82528db3))) (q (q (w 0xf8a174c2e90c21 0x189a36ec02b005a 0xcc41fd4627830e 0x1ec04384b08dbf) (w 0x1b8617b834080f7 0x141a371c08702ad 0x10fc23346e5810e 0x2424046e78386)) (q (w 0x2429046e9801a 0x5bc0fe46eb801a 0x1bb6006800902e2 0x1bbe004800d08e1) (w 0x8040fe80550cf5 0x1bae00786ea8cf7 0x1bb2378c6c50cf5 0x1bc415f46ed801e)))) (q (q (q (w 0x1bba379c1c90de3 0x3c29246ef801e 0x9aa37ac009001a 0xf8a37bc19f01ca) (w 0xf1c1ee46f9878e 0x1bf60d581fc8df7 0xbc437fc1e90805 0x1c0e0e482be8e03)) (q (w 0xf841ef84050799 0x1c16203843287bf 0x9aa383c2450575 0xe5426e470982de) (w 0x1024219470b8b32 0x1c3e1da84ee8e1b 0xcfa388c3170679 0xd8c1c34713862e))) (q (q (w 0x1c5e0cf826a8e2b 0xafa38cc4070d79 0xf042ad41cd839a 0x26419b806a8e37) (w 0x74c38c406b8126 0x170620385c0866f 0x1bf238cc1d307f5 0x195c077471d83a6)) (q (w 0x68c101471f870e 0x65435a46dd8dba 0x7440b886ef0e43 0x2240b747238392) (w 0x1c8c10081fd0116 0xa401782028e47 0x1b2c393c4310e4b 0xd1a394c26904ca))))) (q (q (q (q (w 0x7f21a2c34505da 0x7721a3c43103d2 0x1bf4395c20300ae 0x4d2396c1ab02fe) (w 0xc5c286472f80ba 0x1cce0de83ee8e63 0x11c239ac3bb070d 0x15062a083650646)) (q (w 0xb7439bc2090a0d 0x1bbc0d581970a02 0x150420e824907fe 0xbbc17e830107ba) (w 0xf1c20283f90dbe 0x10141fc86df0c96 0x25403d4541878e 0x754029850103ee))) (q (q (w 0x15041fd81b300b2 0xf740c3830b0612 0x14e1e384050cba 0x2b408383930995) (w 0x69411b841d0166 0x109437781ab032e 0xf1c20283fb03d2 0xf74285805308e2)) (q (w 0x197417e83010616 0xf1c20285150a82 0x1452029c5b3083e 0xf52059c38f085e) (w 0xe4c26941a58782 0xe4427243018ac2 0xe5426d4501871e 0x16ce1ca84ca8a83)))) (q (q (q (w 0x8f2325c3910ae5 0x92420d865d8172 0x14042a085908e73 0x17e620485f88a03) (w 0x138239dc0eb08e1 0x15c0fe473d8722 0x994058823c80af 0xe3c285473f84d2)) (q (w 0x15e02b82028e83 0x1d0e14c82950ddd 0x14023a2c22d0579 0x65c3764747885e) (w 0x74436547498792 0x15023a5c2bd057e 0x3c2544541871e 0x1b0e20486c28953))) (q (q (w 0xba238bc0ed0e2d 0xb9c1aa42e982da 0x1b9e0b486e686ab 0x3ca3a6c029070d) (w 0xb82078c0f1000e 0xa8c16e40f382be 0x1d460cf86a68e9f 0x7723a9c28105b9)) (q (w 0x7f402b875583d2 0x1d66183838a8eaf 0x169218ec31d07cd 0x1b523adc59d07ca) (w 0x3c24c475d801e 0xe8a3afc009001a 0xc5c1f94761862e 0x1d9605781368ec7)))))))) (q (q (q (q (q (q (q (w 0x99a25ac4b50579 0x57c273476781d2 0x1dae0f482ba8ed3 0x24006800f02e9) (w 0x1dbe11384a88edb 0x11ba3b8c00f02dd 0x101c378477388a6 0xd7c32b477583a6)) (q (w 0x44408784408eef 0x1dee06484408ef3 0xbc0cc876f04cd 0x1cee38b873a8efb) (w 0xf8232dc65b0855 0x1dfe1e4860f0606 0x132a3c0c40707f5 0x82c258478381d2))) (q (q (w 0xec618883b08f0b 0x14423c3c0eb04cd 0x1e26289805380a6 0x188a3c5c21d04a9) (w 0x133a02fc05b00be 0x188e004800d001e 0xebe1d7810d056d 0xebc3c6c3490825)) (q (w 0x126a1d7c31107d6 0x1e3e007800d0012 0x1e46146819304d1 0x1b123c9c0790b7d) (w 0x240b847958392 0x44c2794797801e 0x1e6e0aa85bf0f33 0x1e623cec3c10b25)))) (q (q (q (w 0x32c26d47998246 0x774100479f81b6 0x13ba3d0c0050056 0x3342ab47a3822a) (w 0x11f23cfc79f09a6 0x1e96006800f0012 0x1ba23d3c18b0db5 0xc441f846e9801e)) (q (w 0x18d61dd86348f53 0xbdc3d5c0870685 0x1ebe06d82568f5b 0x5c23d8c1cf0b8d) (w 0x1b6a3d9c0e301ce 0x96c0fe47b587a6 0x2c41c3425b8576 0x18a60c186288f6f))) (q (q (w 0x80a3dcc1a1068d 0x1dc0aa47bb832a 0x22c2e847bd8246 0xfea3dfc0570406) (w 0x103439f47c18646 0x1f1600f818e8f87 0x177a3e3c2710885 0x49c2ef47c98646)) (q (w 0x1f3605786a48f97 0x63a3e7c12306a5 0x8023e8c43d08b6 0x1f5602c87d383aa) (w 0x10d2300c0890c01 0xf1c35d47d7823e 0x1f6e29484070fb3 0x54a3eec11309e1))))) (q (q (q (q (w 0xaca128c2b304a2 0x1f7e28585890246 0x1f8620e836d06cd 0x80a3f1c18704b1) (w 0x57417047e580da 0x1fa639586c28fcf 0x10d23f5c0d70869 0x1fb608d811f0106)) (q (w 0x56c3f7c2110979 0x178c16c47f18ae6 0x1fd61f2858a8fe7 0x1b0433d87f78812) (w 0x1b060f481eb0296 0x1f661f287d90b15 0x6b40a5813b0211 0x1cb43ab83390f42))) (q (q (w 0x1b0429487d90806 0x1fdc212841f0b22 0x4ee3f8841f0b22 0x13c4164841f0fe5) (w 0x14a2360c5730aca 0x4ec36047a187fe 0x1b0620f85008277 0x1b023ecc2ab04a9)) (q (w 0x10a4294413b8276 0x1e2c00f87d08d83 0xb14163821d0ba6 0x63406b82588fe3) (w 0x1b0c21e858b086a 0x47c15881b303c2 0xb64159826f0236 0x163c10e85270afe)))) (q (q (q (w 0xd1c06b87e2831b 0xd2429482e90756 0x1044209842903c2 0x43408d811f0562) (w 0xacc0c685e304de 0x142c2b987df05b2 0x15942ab858f043a 0x16fc0368200831b)) (q (w 0xba609182b70366 0x16442f187b50fe1 0x87420885730a4e 0x162a3dac5570b1e) (w 0x1f7e1e084330812 0xeac1fc81290cf5 0x101c17485890752 0x1a3a1fcc7df0b1a))) (q (q (w 0x7a42c68201075e 0x14a21d7c41107fe 0xba42c483af0c32 0x1ed421483f90862) (w 0x7b420884130692 0x15942ab858f043a 0x63609d850b031a 0x142c174c1130565)) (q (w 0xb242ab858f043a 0x4ec0c684f10ae6 0x4ec2c7418d8aca 0x4ee2ab8565043a) (w 0x136c3cf827304a9 0x142c2b98557031a 0xc4431f413b8276 0xebe166843c831b)))))) (q (q (q (q (q (w 0xfe609d87e70a01 0x17aa347c24b05b9 0x35c1db815500de 0x58425e815301a2) (w 0x155c293857f0542 0xa5c280406f8226 0xfe4278868f00de 0x4ec16e82e10aca)) (q (w 0x1e7c3c5406f8a16 0x107c136829b0b1e 0x15942ab850b05ba 0x1be09d806f07f3) (w 0x1f5a09dc0d702ad 0x1ed621e868f8236 0x18b23ebc0d10fd5 0x1f8e0da81bb0312))) (q (q (w 0x151a3f5c1bd0561 0x15cc03787f18412 0x1fde1e184108fe7 0x1bea03fc07f0c59) (w 0x13c1f846fb880a 0x1fee0a8850a8ff3 0x7dc3fd867304ad 0x1ffe0de87fd856a)) (q (w 0x16240ce83650f91 0xc4429483a307ba 0x6cc15786ab07fe 0x109420e83490ffa) (w 0x16341e384050426 0xd961f2858b0ffe 0xd961b2867304a5 0x1274355c1850e65)))) (q (q (q (w 0x16343fc8733887e 0x86c3f186fb056a 0x162c20685270afe 0xac210dc189030e) (w 0xf941b2821b03de 0xd9633986da8437 0x142a3e4c49d0fed 0x6243e4843f0236)) (q (w 0x1fac15881bb06ca 0x86c2c7821d0c3a 0x1594293857f07ca 0x1fcc03785470aae) (w 0x2142a3421b8b22 0x15fc0fb820700fe 0x151c2ab85650a4e 0xffc1e4407f80de))) (q (q (w 0x1f8e188833e810b 0x107c1b2c3650b1d 0x86a3fec5570316 0xefc20847ff883e) (w 0x9643fd87e307f6 0x6cc3f5858d0566 0x10140f7821d0562 0x8743f5858d0562)) (q (w 0x1ff42c587ff0b1e 0x1bc2a385570aca 0x7da10dc7f30436 0x16423fdc2b70ff6) (w 0x1ffe20f87fd87ca 0x1fec0dd87d70a15 0x1fee12c8271087a 0x15940c587ff06c9))))) (q (q (q (q (w 0x1fcc03785470aae 0x1ffe1ca80dc86cb 0x159410d82a900fd 0x1fc3fd825280ff) (w 0x155c293857f03ca 0x164410d806f0a8e 0x1154355407f8aca 0x1bec2c681e5087a)) (q (w 0x61c2c58527042a 0x2743994215881a 0x1fe4293857f04aa 0xb3432284f088ab) (w 0x11bc08b82d28d57 0x1aac21e8453086a 0x9b413b827109b6 0x16343fc845505a7))) (q (q (w 0x149c2bf82b70df6 0x7bc206858b05aa 0x7be0c48187042a 0x112c21f811f0ffd) (w 0x149c2bf809d0f92 0x1fda10ac21d056e 0x136c35587c7093e 0x8543ec826d04ee)) (q (w 0x87415b852707d2 0xe543e780dc842b 0xc24784490826 0x15fc3c5809d0882) (w 0x1fe4169821d0a4e 0x15fc15b82150b1a 0x163c10e82d50a4e 0x856050841281bb)))) (q (q (q (w 0x10fc10a81590a15 0x6ec15681f50f92 0x163c10e80dd037a 0x164403f818903de) (w 0x155c2b285270afe 0x86c3f9806f0a8e 0x58416d406f86ca 0x1fcc1fc806e80ff)) (q (w 0x3763cf850a80df 0x6ee142828f0a51 0x7be1758493072d 0x99402b87250d95) (w 0x1ca20fac1a10da6 0xf0420a421580ae 0xab63fa85908437 0x92c294828d0a01))) (q (q (w 0xab40d081fd0396 0x3842ef42d380de 0xbae0d0875685b7 0x151c16982ad00de) (w 0xab40fa806e85a7 0x6ea169c54705a6 0x1b020ddc06f07fe 0x80c10081930396)) (q (w 0x64c21487a086cb 0xd9421980590e52 0xd9420f83ca86cb 0x1f6a1b2c1bb00de) (w 0x1cfa1fcc42107fe 0xd940d083f90852 0xfba0ddc06f0376 0xf0416c84110552))))))) (q (q (q (q (q (q (w 0x1594136841f0b1e 0x1bc175858d0b16 0x151c16981bb085e 0x8242b941bb8ae6) (w 0x2f40a441bb8376 0xbae20387f085a7 0x8242a384090559 0xd96136842e855b)) (q (w 0x14d423d43f985b2 0x1f7c1fc82c5063e 0x1594293857f0b1e 0xbac2c68431083e) (w 0x1fc42b981bb055a 0x21c2df41bb8ae6 0xbae11a8484855b 0x1cfa1fcc3170c3d))) (q (q (w 0x14c411244218326 0x11260cf8214844b 0x1c22225c1d1090d 0x1dbc0078009001a) (w 0x11560f3814c88a7 0x49621d844d0249 0x55a21dc0870a7d 0x7a415f444d818a)) (q (w 0x1216101800088df 0x7ce036818703e6 0x8960b580a30449 0xb4222ac455057d) (w 0xbdc30a42d18ee6 0x124e137843c890f 0x492298c32905e5 0x55a092c07d0106)))) (q (q (q (w 0x185628380010dca 0x55c30fc3790681 0x1b060e482008d57 0x134a384c0870a05) (w 0x135a351c4370d46 0x132a21bc4370c42 0x33e1b9879f019e 0x80a310c0cd0dc5)) (q (w 0x343cb47298326 0xfc14e81068e67 0x1dce1da84f68e7f 0x99c146828308a5) (w 0x60c0f4825e88a7 0x12d625a82ba84bf 0xe3c2b0843b0a29 0x1e8613a82d88f2f))) (q (q (w 0x14f23e3c2090001 0x5bc13247c9810e 0x1f6e004800d0f9f 0x1f7e15e846f0951) (w 0x30a3f9c38f0af9 0x17fa054c0a906e2 0xedc23d437186e2 0x1fde3e385728feb)) (q (w 0x14343fcc3b509cd 0x140c3d085148ff7 0x16641da84fa8fff 0x114e3b784529003) (w 0x55203bc07702ad 0x201604388038226 0x1aaa403c0db0c29 0x20260008505010e))))) (q (q (q (q (w 0x13ea405c2110961 0x1c3c2b3480d9006 0x2046043879a901f 0xeec3fd4813901e) (w 0xaec3b58732902b 0x205c12f84a8902f 0x1f2e09587ca902f 0x12a240cc0670295)) (q (w 0x1c09e481b8492 0x48c2a9481d800a 0x51e0348146903f 0x1f3a3edc4a90fb5) (w 0x200c27647cf82e6 0x37e22380de9043 0x8ae141822b0ecd 0xf7213fc24104fd))) (q (q (w 0xf72223c4310356 0x10c435e48238862 0x209617b83d48d7b 0x92413c1bd0ec5) (w 0xbd41ed4025835a 0x121c1f581f69053 0x62c28386e50f5a 0x121e389857487d7)) (q (w 0xfac2b983bb0dca 0xfae2bb85790a86 0x1eb621887e307f5 0x1eb41e5841f0bf9) (w 0x1f8e0fb81b30aee 0x15542bb818b0dca 0x1f1c2aa854307d6 0x141c403857287d7)))) (q (q (q (w 0x15e2403c3bb0aaa 0x201c2ba482b8e26 0x1f1c2a186e51056 0x20ae1ff86f4900f) (w 0x1f1c40386190852 0x110424182fa900f 0xdcc30a80d101ae 0x148c1cc8319077a)) (q (w 0x15ca17dc5070ae2 0x15d41dd8319871e 0xf3c19f834105f6 0x15542be85430dca) (w 0x15c632a86de85f7 0xfac3e3880705f5 0x15cc1dd857485f7 0x1b9419f86e1062e))) (q (q (w 0x15e42bb87c70a86 0x1b9437043eb8f8e 0x158a32ac5770a86 0xa0c25481cf0cb2) (w 0x9ac1348213051a 0x1eb40d981f7030e 0x3a428386e50aea 0xf2c32a85730776)) (q (w 0x1f1c1f5854305f6 0x19563d88562839f 0x1f1c0e7841f0fe5 0x9a40c387e28dbf) (w 0x150a3d8c57301d2 0xeec2ba8507055a 0xa3437a86550ae6 0x15cc11585430f62)))))) (q (q (q (q (q (w 0x150c0e786e50dbe 0x73e1f587c705f6 0xbea115c1bd0cb1 0xc642be43eb88fe) (w 0x1c4a18cc7c707d6 0xeec2ba85430dca 0x1f1c2bc83190f8e 0x10541a4838887d7)) (q (w 0x6cc3d683bf07ae 0x9a4109818703ee 0x19562bd80e90ece 0x195414682831055) (w 0xbec2a183190dca 0x19563e383eb039e 0x3a432984251055 0x73c17d86550632))) (q (q (w 0x8aa0e7c7c707d6 0x62c0df42fb843a 0x157c2ce85a1010e 0x73a18cc56d0a26) (w 0x1b8428743eb85ba 0xb7c0b0807b0d56 0x15743d3859a8cab 0x6dc1f946598ad6)) (q (w 0x87c10b8021062e 0x694129825705c6 0x154a010c3c10316 0x861e08021104e) (w 0x15a428782fb0ab5 0x8618c86590042 0x196606d83bb00dd 0x1b6c12b85670a0a)))) (q (q (q (w 0xe3c03746df8316 0x1b7c2ac85610776 0x164c32c878a8dbf 0x1b7c2b4850f0ab6) (w 0xa4c40b80210632 0xfac136829b052e 0x1052010c001039e 0xab428843198742)) (q (w 0x10ec28843a18ad6 0xe842ca83bb00de 0xbec27743a18aba 0x73c3f387f9076a) (w 0x61c36d42fb8002 0x417d83a08cb3 0xe861da84ec85f7 0xbee0e782fb0fce))) (q (q (w 0x159c1dd880900dd 0x1b6c0c383dc8dbf 0x10c436f82dd04da 0xbec0e78021079a) (w 0x21c3f388208043 0x73c01085530a06 0x1c4c3b940218002 0xeec3a042fb80f6)) (q (w 0xb7236fc50d0a2a 0xaf412f87418bba 0x4340aa86de84bf 0xbec03d86b104be) (w 0x73c170815d02c2 0x13e2010c0210002 0x144a12fc7e7076a 0x165c1dd858f0876))))) (q (q (q (q (w 0x842af800104be 0x1ef42614021839e 0x1c4a12fc56b0a22 0x13da12fc25f00f6) (w 0xbee2b58511100a 0x10ee2b388110a19 0x10ec1dd879700dd 0x166c1f285a28dbf)) (q (w 0x15a41f2856e8f2f 0x143c1f285148f4f 0x97e12f86de8f5b 0x97a36fc2e1039d) (w 0x1b7c0ae8161083e 0x860e780010042 0x43410581550961 0xfac2ee807b08de))) (q (q (w 0x8400082e102c2 0x5841704021839e 0x11be00787da84bf 0xb7236fc8090ac9) (w 0x73c01087b18512 0x1ef604385048043 0xed4387879b09cd 0x97c0e7443b8876)) (q (w 0xfec0c680108e1f 0x1ccc004800f001a 0xffc21886ef0eda 0xfac14982970042) (w 0x1af2008c70f039e 0xb72010c76d0e66 0x3840b7418d852e 0x73e13382650ce2)))) (q (q (q (w 0x10ea1f5c7dd0ac9 0x17c409b443b80f6 0xab42654565857a 0x19222f8c4dd09aa) (w 0x4428043eb87d6 0x1452387c1ed0ce3 0x132c14587db872a 0x1f8e39982ba8fbb)) (q (w 0x1f243ef47f98952 0x15ba3efc2870502 0x20262cc88078246 0xab4408c3950add) (w 0xeec3ef870b0be2 0x7b4008828b0e1e 0x443ee428b85ba 0xa2e16e828b03da))) (q (q (w 0x15cc2bc83bb090d 0x135c37a839107fe 0x15f2243c1ed0022 0x4426b828f072a) (w 0x92c24345f183da 0x121e14586e50be2 0x16fc0fb85c30ac5 0xeec1348575030e)) (q (w 0x5542b980c5021a 0x135c243862102ae 0x4414585070dca 0x204426a428b83da) (w 0x14041dd870a890f 0x17c61c884de8b87 0xe32310c0290c5d 0xe2a1ecc26907b2))))))))) (q (q (q (q (q (q (q (q (w 0x3b40ba46438c86 0x243b846f581d6 0x19b4371470f801a 0xa2c33e8501010e) (w 0xe1a3b8c0f705aa 0xaec12e87dd878a 0x1dc433e87da8fbf 0x1f6e08a85668ee3)) (q (w 0x384114481189de 0x4141b785fe8453 0x205e0748767070e 0x9a401980b90dad) (w 0x3a43b3838b070e 0x3cc10584ac9043 0x1322256c7710d1a 0x135426584ad100a))) (q (q (w 0x1ce41ec48058ee2 0x10cc14480e90ece 0x7dc0a882b687b3 0xbec1098187037a) (w 0x1b8c062826704d2 0x7b423a83d90dbe 0xa2c4028289095a 0x19541f542fb85aa)) (q (w 0xbec4028289095a 0xd7c03f843a87b3 0xf6414480e9070e 0x201425682d50516) (w 0x191c2d584f287d7 0x201414488208877 0xa2c0f683eb05f6 0x1a4a17dc3d905aa)))) (q (q (q (w 0x205c28543d98782 0xa243c28161071e 0xb54145867d0a2a 0xbee25682fb100a) (w 0x188c0f487c9057d 0xb741408289050e 0x132a17dc2fb0ee2 0xbee3b882fb0f62)) (q (w 0x10a1f5c73d0b19 0x10e0498097061a 0x1dda054c24d0151 0x93c067424d8776) (w 0x73609581cc819f 0x1ca2186c4090bb5 0x10c422444ad8862 0x16be05885ae8893))) (q (q (w 0x8520fac40903e9 0x183c3a442158862 0x16062c084948bb7 0x1a0a316c16b0c59) (w 0xda61d5836905e2 0x195625f83b5095d 0xe1a341c1e90e65 0x143a32ec2670cba)) (q (w 0x82c26146df85ee 0x101c2fa4749837a 0x1dde11881728ee3 0x802402c40907b9) (w 0x60421048178396 0xbee17d80008303 0x108616e82890a01 0x1d4c14386830fbd))))) (q (q (q (q (w 0x7f23efc42105ba 0xa1c16e472b8e56 0xa243ee87669043 0x10841f285a701d2) (w 0x20ae08686928fbb 0xbd420a862707a9 0xf561c3838b0692 0x16ac0a9882b0e15)) (q (w 0x14541ea80c501d2 0x16942d1856f0782 0x1c143ef87dd0b3e 0x169a313c2fb0842) (w 0x97416e47b18f62 0x1f761af86d1070e 0x57c26380790a29 0xc5c1da84fb067e))) (q (q (w 0x1c141f285a30b32 0xf2431387b10fba 0xb8417d84210e0a 0x108438682fa8843) (w 0x189e057874a8843 0x1f4a3a5c1c90e65 0x2e435347b18112 0x7442e346a784d6)) (q (w 0x1f761f285768fa7 0xed42c947df8842 0x1f1c3ef482b89ea 0xaf411881708fbf) (w 0x3a416d4231857e 0x143c2d5859285b7 0x56c080482d8ad2 0xe1c0dd41018176)))) (q (q (q (w 0x2bc05b882f871e 0x2bc16d84ce9063 0x14d416282b2899f 0x17ac23d8435013e) (w 0x16fc09180190766 0x15a42878593105a 0x1141f2852f0b06 0xbd4340833c905b)) (q (w 0xf942d380e90716 0x1f74416838f0376 0x56c40c48338842 0x20ce3448832906b) (w 0x1f0620381d50f81 0x20aa419c8330fbd 0x4ac099882b87ca 0x1fd413d82d8906f))) (q (q (w 0x4b410784f50bf6 0xf942c1852f105a 0x20cc41b84210fba 0x8440a284c084f7) (w 0xa0c1da87a509ea 0xd840c987870b26 0x20bc35380ad0172 0x169c0dd80e90a92)) (q (w 0xf942bb847d071e 0x9ec3ef84210462 0xe542678518815b 0x49c4154145871e) (w 0x2b413d81450262 0x2b4418814488fb 0x2b6210827b08fa 0x15420a2c3c107dd)))))) (q (q (q (q (q (w 0x2b4210857d0412 0x11f6118868904f7 0x252267c67f0cd1 0xe2c18385d50616) (w 0x31400c84cf0376 0x18428a85ad0b7e 0x13ec10884c70112 0x15f429d8599076a)) (q (w 0x11f42b7827b0842 0x191a267c0ad0b3e 0xbd41c58515018a 0xc44334833d0376) (w 0x14662b784fb075a 0x17ee17b869f0929 0xd7c2d183d90b49 0x6ec1d683ab0646))) (q (q (w 0xe6428c813f0bf6 0x167c2108587099e 0xd521ecc0ad08fa 0x641bd44cf8142) (w 0x1b84334839b0c76 0x26c29d859905ee 0x167c2c883d90932 0x90429a4519815a)) (q (w 0x44c3fa82d90566 0xe642fd85150592 0x161c29d85910a32 0x15bc2cf84210afa) (w 0x18ea23ec0ad08fa 0xd0419e85198106 0x166434b82f50a2a 0x15241c3836106ba)))) (q (q (q (w 0x126404d847d01d6 0xd76056853b07b2 0x16621ecc4070f61 0x4cc400447d876a) (w 0x17ee1ae80ad0256 0x16b406c80d308e5 0x14ec2cc83b30a2a 0x9fa33fc0450b0e)) (q (w 0xb2415982d9041e 0x4b428a84fb0c6e 0x15bc08685910cfe 0x168c1e083d484ff) (w 0x15bc2d580c50b4a 0xf543c086d687ab 0x167c1e585ab018a 0x15bc02d805d0016))) (q (q (w 0x10842be85fb04fe 0xd742cc8515049e 0x56c321405d815a 0xf1404b809504ce) (w 0x16b406283870baa 0x64c3af840105e6 0xc5c31f84c703f6 0x168c212842304f6)) (q (w 0x9fc02d805500a2 0x93c210857d0bf6 0xd741da84fb0a2a 0x176056859900ba) (w 0x154404bc4070401 0x16c02a805d0412 0x2b4210857d06ba 0xacc06285ba80bb))))) (q (q (q (q (w 0x145413dc15305b2 0x15f42b784fb0592 0x174096827f8842 0xd7408680ad0bf6) (w 0x49c098880080bb 0xd74056805d0932 0xd2c162822287ab 0x1241d182b5056e)) (q (w 0x11ec23584410096 0x16b42df80d908f2 0x14ec2c883b30a2a 0x15bc04d810d0b0e) (w 0x15f412783870b32 0x126405b80af0842 0x2b41ea835d00ba 0x88c094827e8447))) (q (q (w 0x2b402e849907aa 0x1d6202ec35d021a 0x1052056c36b05de 0x15e2094c16b02da) (w 0x88e2bb857b034a 0x8c2056c0ad070d 0x2e4331427f8d12 0xc2e185810686bb)) (q (w 0x2d605a80b70839 0x11ca1eac3c10ec5 0x744161434f869e 0x15461b1841c88d7) (w 0xea22ddc62904d1 0x3ac36745d58642 0x186e1b0861a8bf7 0x3722eac5d50c79)))) (q (q (q (w 0x10dc2aa40cf819e 0xb4014838a81bb 0x18de03c85d6886f 0x5c231ec18b03ed) (w 0x129a321c08b046a 0xa443b344a78162 0x173617f85cc8cc7 0x155233fc7050001)) (q (w 0x1a5e37285770c7a 0x1b3e11781c90951 0x197a36bc7b70e3d 0x1b3c15e465f8896) (w 0x68c35a46cf857e 0xc0c0d183e28d6b 0x5c415d47598812 0x112c32f85d1024e))) (q (q (w 0x7360e6800c8897 0x5c232fc0cb0dc5 0x175c26a478183a2 0x20c06884408f0f) (w 0x17423d2c47b00fa 0x1cc428847b180ae 0x1ede38680008e63 0x9ac38b80eb02e1)) (q (w 0x1f76100800081d7 0x33e3cf80cf0a05 0x1e7e265866709a5 0x1bb20d4c02b0351) (w 0x1e8a14cc299052a 0x11623d1c1530b56 0x1d2a3efc2dd052a 0xb7434287df052a))))))) (q (q (q (q (q (q (w 0x1f7e04383408e97 0x17ea400c0c70881 0x29423945fb8776 0xa5c14986e89057) (w 0x20c614186e8905b 0xa92419c1bd056d 0x4c41de48378c1a 0x1b404384849073)) (q (w 0xd2c1d144858862 0x20f61e085a29077 0x1d7600680090eb9 0x37241fc70708b1) (w 0x87412c40dd8d46 0x210603681568d47 0x54a421c34b06f5 0x21041014845821a))) (q (q (w 0x10ec3d18566908f 0xa3c0c982148877 0x1e8e0e58732842b 0xdea424c4310405) (w 0x212e1d181590676 0x1ba426c1150945 0x54a346c1bb0d1a 0xa5c322484f818a)) (q (w 0x24c0a1810290a3 0x5540a9806d018a 0x1f2c01c850b021a 0x1a360ad81438d1a) (w 0x1b4285844d0205 0x5ec04487f0889b 0x113405d88510ae6 0x1fc2226c15b007e)))) (q (q (q (w 0x21442b9844d0116 0x1a340ad8148889b 0xbcc18480348d1b 0x24c030806902f6) (w 0xfc0ad80fb0356 0x6c2034c0bb017e 0x1a408480f5005e 0x2ec226803f02b6)) (q (w 0x56c22680990d1a 0x20642944069807e 0x50c034868d017a 0x33c0ab406982b6) (w 0xb7403685dd0a16 0x109429481971092 0x1bc204870d0de6 0x84c3a784b48133))) (q (q (w 0x155c26d82770cde 0x2fe285806f0b22 0x2fc0b0820b0979 0xb8420f80990a8e) (w 0x177c35a84bc8133 0x106415e88390422 0x1c340e881971046 0x72421285290812)) (q (w 0x1bc205fc2090002 0x2fe05f87f10812 0x1ba07ac1f304ad 0x26604c8573017e) (w 0xdb405b83a506cd 0x2fe11782bd083a 0x26423a841f0ce1 0xffc36185288287))))) (q (q (q (q (w 0x11d405f814303a6 0x2660378099078e 0x7f205fc6850ff9 0x1fda0a1c2010352) (w 0xbbc26841a985ba 0x2e411d422f85e2 0xbc60f4883e8173 0x1b8a1b3c29b0ff9)) (q (w 0x2642c58367019e 0x1fc42b981a90a8e 0x55c043854686cf 0xbc42ee436d819e) (w 0x15cc0d4836706da 0x6a6285806f0fe2 0x9d42bf83b703dd 0x13c42b9855704e6))) (q (q (w 0xbc403487ee85e3 0x15cc2ab827309b6 0xb44121825285e3 0x149c09f82d903ca) (w 0x1f43eb4367854e 0x15fc293850b02aa 0x95c10982bd021a 0x794167843d04a6)) (q (w 0xd9c278852705b2 0x1bc2ab857305e2 0xaec0e4874085e3 0x94c12b8213019e) (w 0xbc40d4855700de 0x6a2178c2f10ce6 0xbc40c3806f0ee2 0x58403c84bc86cf)))) (q (q (q (w 0x54c067815505c2 0x162a1b6c10d0a16 0xdb404c86cf017e 0x1cca04cc06f0352) (w 0x724124865b0d0a 0xdb415e82bf0132 0x2661b3806f0352 0x163c1e088050b15)) (q (w 0xfba05fc3e9079a 0x2fc03784590366 0x10a417881870352 0x110c3fa40bf883e) (w 0x178c16c820f059e 0x2642b9857f0a4e 0x33c12a40bf817e 0xb6410782d10486))) (q (q (w 0x13c403484db04e6 0xa9c2ab8527017e 0x1fbc04c857300de 0x1ba034c0990ae6) (w 0x101c17881870bea 0x1a60d480690b1a 0x1d82037c31707e1 0x15642ae80998696)) (q (w 0x7dc3a486d8817f 0xbc62e485748353 0x12400c81b90c21 0x6e60a98155056a) (w 0xeaa1b3c3c70d79 0x1721b6c3a90e5e 0x196a226c4310812 0x9d42b1424b8496)))))) (q (q (q (q (q (w 0xbc42b344bd8ade 0x134610e82b685e3 0x10c416e81c904b5 0x13c61ab837a84b7) (w 0x10fc15982c502f1 0x34406b807d0c5a 0x10f2293c15302aa 0x5443eb82b3058a)) (q (w 0x95434784928a8f 0x124e316854702a6 0x149c0bb81e50371 0xeaa0bbc15301a2) (w 0x16aa2a3c1310c12 0x74c04b45578196 0xb6e07282da812f 0x15fe08380910209))) (q (q (w 0x10ba2c8c4070e31 0x7b4205425d84ba 0x172617b88428817 0x10a2efc38307c5) (w 0xbea021c00500c6 0x2084254406384b6 0x1f8a031c063044e 0xbec143828104b6)) (q (w 0x1bb2031c06305ba 0x89e41087530862 0x121c2e185bf0995 0xa24100806d072a) (w 0x10c411382dd03d2 0x3cc406422780c6 0xc5c31f425b80da 0x145412d84c70b86)))) (q (q (q (w 0xffc0f485a30402 0xa24031856f0862 0x1d7a031c22705ba 0x89c03188210ea6) (w 0x1b02031c2fb0cfa 0x1b404380010812 0x6ac3068732844f 0x55c3f6815284b7)) (q (w 0x1bb40c9872a8503 0xa2612e8268850f 0x1162015c02b0c41 0xa2413242fb8306) (w 0x6660cc828f04cb 0x186a144c3bb0b79 0xa0c11445bd8776 0x178e20486b48453))) (q (q (w 0x10a2fac4090d75 0x5a40e2404382fe 0x1826173882a838b 0x172173c2e7069d) (w 0x21c000434f885a 0x11ae099846a8c23 0xb3c023801b0449 0x14fc33087af0cce)) (q (w 0x18c210401b85b2 0x21c40b800080c7 0x34010442180da 0x186e3cc87da8043) (w 0x18a310c1930001 0x1e6c40740638cfa 0x199e1dd87fb0c7f 0x16619b8059012d))))) (q (q (q (q (w 0x156204bc3ff0041 0xafa338c4dd0196 0x19ce21886bd0c2e 0xe2401680330405) (w 0x10c4378403381ce 0x1440a7467d83a2 0x15c2028c13d0272 0x1a7417941398862)) (q (w 0x4e621184310272 0xbcc20d82fd0711 0x158432f85148ae3 0x1c44270468d872a) (w 0x112c27d469d89ba 0x41ca8599076a 0xf6c17a869d0d1a 0x4e411983bb0862))) (q (q (w 0x10c43794139883e 0x17d409c84a90022 0x115209cc1390022 0x1b1c0aa84ed021a) (w 0xeec32f8559044e 0x14f415f42278466 0x14f40a641e783ce 0x1b1c26441e783ce)) (q (w 0x89c26e808703ce 0x12a411b84230182 0x10c418183e3033a 0x4e43ac80110002) (w 0x107c28a419d8776 0x140c0f3c25304ee 0xf8c0c3819d0996 0x4e43ac83030022)))) (q (q (q (w 0x4e621882130466 0x67620e837d07b5 0x1d8209cc4310272 0x10c40ce42278246) (w 0x67409c8738833b 0xf74130857084ef 0x9a222ac4310802 0x12a4223819b0bbe)) (q (w 0x674211843108aa 0x4346869c888f 0x76417a83670bea 0x5fc0cb83db0022) (w 0x10042b841d98862 0x107c41181d90952 0x2c400584230776 0x4e413b84470d9a))) (q (q (w 0x72c0a14139833a 0x30a0cec4310042 0x10720ecc3710aa2 0x4f211bc363046e) (w 0xdfc20e405580aa 0x2d402a413d84c2 0x1c005808c80ab 0x304055855084ef)) (q (w 0x906120822486c7 0x11ba1b3c25904ae 0x9aa152c063054a 0x12a400682a505b6) (w 0x82414542a58e1e 0xa2c14380008517 0x1e42143c17f0862 0x1412145c01101d2)))))))) (q (q (q (q (q (q (q (w 0x1b8c286851107f2 0x1434389851086e3 0x159c389856a87b7 0x58c049807a87f3) (w 0xd8c40e814d0cce 0x4400081a7004a 0x4e421184310402 0xa940f5868300c6)) (q (w 0xdcc1dd8287083e 0xd8c0a68666804b 0x107c15281eb0846 0x1540368373050e) (w 0x8442ba40938776 0x52c0ad85bf097e 0x18fc03183bb07b6 0x1541ed83f90126))) (q (q (w 0xdcc15281eb00da 0x1561dd8287083e 0x80401280110b75 0x1a0c031843100aa) (w 0xdcc143841f054a 0x1d5c1b88000804b 0x10c401280c5027a 0x155c27240258776)) (q (w 0x16a42b085150b32 0x26c36640558f4e 0x12f42a9409386aa 0x5de0918176827b) (w 0xecc2df87a50b55 0x164c2c1852f0ab6 0xecc04941a787ca 0x69c2cc82270692)))) (q (q (q (w 0x1e5c3d3840d0f5a 0x9420f813906e6 0xa5c04b40258776 0x24c1dd80548127) (w 0xeec09c802505ba 0x25e1f285988127 0x83c24942878b26 0x14ec2c3857d054b)) (q (w 0x20c03e81a70ac2 0x1eb43d382870b7e 0xd8e1f2855a86ab 0x4e41dd809306a9) (w 0x403684ac8127 0x169a1aac2ad0b7e 0xd542cc437187ca 0xa2c1b885150ade))) (q (q (w 0x24c1dd83ff0042 0x8620f80250272 0x592012c67b0585 0xf401a81030116) (w 0x940e8817b032a 0x8dc211843103b2 0x106c1be837f0042 0x1bc28840258022)) (q (w 0xd403681550a1a 0x65401e810d0366 0x9422582bd0576 0x4402c837d06fe) (w 0x106c21883bb0042 0x944288564804b 0x106c01082370776 0x8dc1dd8564804b))))) (q (q (q (q (w 0x17f42bb403d8042 0x168a081c2090127 0x54c2d486710ec2 0x166081800100b2) (w 0x1640b2c5b30a29 0x131a02cc2bd021a 0x6563d685a90cd6 0x16417081d982be)) (q (w 0x9401e82bd021a 0x841dd81390862 0x9620d8349083e 0x106c01285b90c5d) (w 0xcd2012c02106fe 0xcc3d8403d8612 0x107401084310022 0x16621887be8067))) (q (q (w 0xbb420181d70ce5 0x6520ebc005060e 0xcc04a82bf021a 0x107c09c8423007a) (w 0xce41fe81db0042 0xbfc01682f30406 0x108c21881d70ba2 0x8420e83bb0272)) (q (w 0x4340ec87648067 0x6561d08558807b 0xc3c1a280f304aa 0xafc0ed83fd05e6) (w 0x841dd8423007a 0xb84062826d0272 0x39c392841f053e 0x18e420e82130862)))) (q (q (q (w 0xf601983890042 0x8dc01e82550a39 0x8431c841d0426 0xcc1c480c504da) (w 0x114400880ee807b 0xcc1c4803d000a 0x5fc11b81ab035e 0xce01080250c72)) (q (w 0x19f420e85d10041 0x84012801101ce 0xbc01981b0807b 0x18e401e80ef0046) (w 0xf60108237004a 0x75c2e8802d0f75 0xeec21881d782fe 0xe2409c8021083a))) (q (q (w 0x94a0ecc025007a 0x76e26f84d30316 0x79a14fc3950ac1 0xa7c337850f0316) (w 0x416e80dd03b6 0x107410981d901bb 0x4e420f80210c72 0x80a019c0250066)) (q (w 0x4e40eb41d9805a 0xe2401980110862 0x84012841d007a 0xa8406e40258776) (w 0x188a019c2130466 0xcc3b5875f072a 0x8cc0a140338022 0xcc3fc876b0392)))))) (q (q (q (q (q (w 0x4e4010841f004a 0x1dac20c80218862 0x672012c0210eda 0x1e1c2a94033878e) (w 0x3f41c4403d8b7e 0xb7417982a105fa 0x100420b84230792 0x18c170841f07fe)) (q (w 0x1fea06ec0210eda 0xc3c07c814d02ae 0x5d433d8089068a 0xe2403680c501c6) (w 0xbcc10083d70346 0x7ac1a384170846 0x4421884010d06 0x843b683c90776))) (q (q (w 0x841dd80110066 0x3e632f80008067 0x21c07c803d09b9 0xab42a9403d8002) (w 0xf6000803d0ab2 0x15bc2cc85570ac1 0x5dc26a40f9872a 0x137426984cd09b2)) (q (w 0x3e607c84e109ae 0x107c0b28085078e 0x37401980210eda 0x14a019c3bb004a) (w 0x14e2868505104e 0xf240fa80010dc6 0x3141dd83bf07fe 0x107c314841904ce)))) (q (q (q (w 0x4e63dc801081fb 0x2120a1c80b0a0d 0x37401980fd0272 0x96010876d004a) (w 0x1bd4135864303f9 0x8421881930e52 0x10c43904033804a 0x10c41fb81fc810b)) (q (w 0x38c08040dd8042 0xfdc10040fd8c7e 0x1eb402a80fd00da 0x2140bd83bb0862) (w 0x3740d5841f035a 0xf640198021078e 0x158a019c775004a 0x8442ba84bb0f26))) (q (q (w 0x131c1f284c080ab 0xf1c1fb82bb00aa 0x841dd841f0832 0x40a019c0330286) (w 0x401083c7083e 0x106413540338066 0x8401983c90336 0xe0c1f04055804a)) (q (w 0x94218819b00aa 0x15601080330792 0x14c1dd81ed007a 0xcc01083c9077e) (w 0x175c26b40538776 0x15841ca84d281bb 0x10bc07c816481fb 0x10c402980010e5a))))) (q (q (q (q (w 0x15401980250776 0x165418f858080a7 0x18fc09f83f90b7e 0xecc2db40f98fca) (w 0x14143ff82c7058a 0x3e428484fd0a1a 0x158c3f285be81f3 0x10bc07c85070aea)) (q (w 0x14c008872d032e 0x941df83bb0862 0x15401080330792 0x1c9c20b838880a7) (w 0x15c101808d0606 0xcc1e481970862 0x2052046c021004a 0x80c036844b0b62))) (q (q (w 0x14c21885e300b2 0x9401983c9032e 0x1552019c08d0042 0x4104850701ba) (w 0x14e02a80330022 0x402982090dc9 0x106425a40338066 0xf242ed87e880a7)) (q (w 0x9202ac17f0862 0xca02cc033031a 0xfdc37e408d85ba 0x840128431011a) (w 0xeec4098814811b 0x16a4403867081bb 0x1eb403d86e302aa 0xeec06e82e102be)))) (q (q (q (w 0x841e3841f00b2 0x23401980630002 0x23420c8650811b 0x55440a408d8042) (w 0x434036877f0896 0x10642ed82bd0406 0x940bf843100a6 0x592029c021011a)) (q (w 0x154031841f007a 0x841dd808d00a6 0x109402c8033004a 0x9602881488043) (w 0xfea019c0210865 0x84c2f2403d8d06 0x10341df83cb082a 0x8a42e287ce80a3))) (q (q (w 0x36c28740538506 0x18c03440558ab6 0x5d420e40598376 0xe1c1d586cb015e) (w 0xa241af86570646 0xb94227408d8042 0x3e619e80dd8656 0xac402681e10389)) (q (w 0x93402c41018566 0xe4c2854103871e 0x1e6440841498996 0x1b404387dc82ef) (w 0xbd43ef418d8862 0x137413985748327 0x67640f85588337 0x15f20d1c48502ad))))))) (q (q (q (q (q (q (w 0x15f4164806304f6 0x13ec2b7811300c6 0x1641dd847c835b 0x44c0d685610cc2) (w 0x1c520d6c4fb0ade 0x1e4422941bb8042 0x8d405785e4838b 0x841ad8386815f)) (q (w 0x15ac1e0856883af 0x79e38d855c83b7 0x1a42f386610bd1 0x8a62ec82bf021a) (w 0x71a135c4050df1 0xd7c3a641c788ce 0x48c1d1429f8776 0x1c3a842a18696))) (q (q (w 0x1f8405b86328563 0x1592161c2330c72 0x6cc15b42ff89fe 0x5b43b185328613) (w 0x8402e430f82d2 0x16fc2cc43238b4a 0xac14f85150ade 0xae2d2806d0646)) (q (w 0x3b4317875503f5 0xca14fc005033e 0xac14f4323889a 0xfba015c40d0646) (w 0x1ed214fc16902da 0x82c2a743238d66 0x1b8c2a74335898a 0x18c2af84e30196)))) (q (q (q (w 0xcd6289833504be 0x53216fc82d05bd 0xecc23d414d80c2 0xd56340833e868b) (w 0xd6e0a980a10745 0xcd42bd82090a9d 0xd6e08e835a866b 0xcd21b8c53d0755)) (q (w 0x1f640a9437d8e0a 0x211415f437f8196 0x31419a81d10707 0x3141c143a18a26) (w 0xcd431384808707 0x1ea41d643a38742 0x3140a9810d078f 0x144c1c181b30b42))) (q (q (w 0x4741d984728707 0xe0c2c285370b2e 0x4c0a98157008e 0xe0e28980c50746) (w 0xc9c199832f0129 0xbc01485c0812b 0x120436587cc8053 0xcd41d083830052)) (q (w 0x131432785128053 0x144a017c3350c02 0x9b414d84e306fe 0x149c289432f85ba) (w 0x14dc197857b058e 0x213c289432f8b0a 0x31c234433388da 0xccc271851302a6))))) (q (q (q (q (w 0x157c031857b058e 0xad41098243065e 0x212a197c75b056e 0xcba199c34d01a6) (w 0x1b42af82030342 0x10c419a81550cc2 0x1f4239432f8ada 0x27c1d985bf0032)) (q (w 0xeec0a982b70b2e 0x14dc2b6832f0b1e 0x1bc2cb432f8b0a 0x7142af434d8776) (w 0x163c06680db09c6 0x16840a980c5069a 0x6cc19781d30392 0x1bf437440cd866a))) (q (q (w 0xcbe21883350e0e 0x336066818d02a9 0x120405d80c50afd 0x22619a808b0112) (w 0xcd4100806d02ae 0x20c152434d8862 0x15ec2c285370ada 0x334023815b05be)) (q (w 0x43412c8213057a 0x10c419a8203030e 0xa96066884102ae 0x2f416fc64d00a5) (w 0xa942af87290dd2 0x43421883351082 0xb7a05ec15b019a 0x1ca413386e9048e)))) (q (q (q (w 0x99e0ad8431066a 0x74c152c7130b41 0xeec2cb85bf0ada 0x99c2af80db0b1e) (w 0x2f406281510112 0x3340868335069a 0x15b43ba82a48113 0x163c1dd85970b7e)) (q (w 0x2f60a8833501b6 0x1e444184267819a 0xcd406282670abe 0x20c2133c4c50112) (w 0x43416942a5851a 0x1ba40d5884685a7 0x56c044826705a6 0x13140668431066a))) (q (q (w 0x96c06d81a28113 0x434152832f0abe 0xeec2c781130ada 0x68e06681150b2e) (w 0x8960c3822504b1 0x6c04181b104de 0x181c2af80db02ae 0x1614042803f0902)) (q (w 0x10c419a86010222 0x4542cb83bb0b1e 0x44c2b6825f0af6 0x894101401b819a) (w 0x36c0ab806d0106 0x1ba411f80530abe 0x18042c781a30036 0x4442cb856d0776)))))) (q (q (q (q (q (w 0x22427c81150226 0x10c419a8585098a 0x61c1b3401b819a 0x1b402380730406) (w 0x2f419a858502ae 0xba01fc0cd0862 0x71422487cf018a 0xfc2af82a50c0e)) (q (w 0x6c2188335054e 0x1e430f864e805f 0x48c2cb83bb0b1e 0x6c066802f0ada) (w 0x10a41ca85a48037 0x2122017c01b09c6 0x157c0d585d700da 0xfe19a806305ba))) (q (q (w 0x3d2039c39509c5 0x157c06585d704e6 0x15ec03985a5042a 0x138c2188335007e) (w 0x6e01786e90036 0xeec2c781510c3d 0x1bcc2b681230b2e 0x33419a84310036)) (q (w 0xcec0c283f2805f 0x127c24784f105ee 0x20c2d081b30d5e 0xbc0ab8421031a) (w 0x163c08d85850a6e 0x15b409185970776 0xcd4218801b0de6 0x9142f2401b819a)))) (q (q (q (w 0x6e00d8512805f 0x1f4041835b0881 0x168423d83170e26 0x144c1d985850a6e) (w 0x1ce00d837c807f 0x6cc0fd403f807e 0x226400847a810b 0x144c041815303de)) (q (w 0xc4418d83ad021a 0xbd419e83410d3e 0x165c00d85850a6e 0xc7a05ec42d007e) (w 0x144a066c69f07a2 0x161429b85eb0502 0x6c014856d018a 0x3342c780bd0716))) (q (q (w 0xcd421984090b3a 0x19a2014c01b0b42 0x109c014837308c6 0xcd421984090b3a) (w 0xa601f85970036 0xa419a870d0eb5 0xd3a00dc0730036 0xb62014c19f0342)) (q (w 0x7f201fc1530fb2 0x1ce0e981a10812 0x17e403681570a0d 0x2f62f280c500c6) (w 0x3ac066c0630c95 0x149407084d70342 0x18c2f280bd03aa 0xc413583de817b))))) (q (q (w 0xc60d085e5017a 0x7f4122828d0f45 0x68406684d703ea 0x18c2a180310812) (w 0x3360d086fa817b 0x15d415b83190685 0xefc2fb873505ea 0x1b435384a90cca)) (q (w 0x129c12281b30396 0x2f40fa81fd0406 0xc410980cd0036 0x10240d080730ac6) (w 0x18c0630a86 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14966702233),(13,1982578),(16,16309280983),(18,8043618173639522943122),(20,999899734335611001),(21,614091710363202377692476727416),(23,8523229028602338467990),(24,1058472918306521134),(25,16309403863),(30,8781708649256550039720),(31,2398342472750273388566),(33,6383294109016499798155),(40,8375646064413279936594),(41,824258249356419210),(42,1035927976699158551),(43,130853629116555),(44,14362820694),(46,1117019166324744326),(47,1094495120404078731),(49,1581239),(50,6383294111765882896523),(52,14362787926),(53,51989713904173907562283144),(55,7181393962),(59,25840603807761),(61,9664061455),(63,106115221364881),(66,96218408665131),(68,188186834501919665512186462214),(70,133606435152087),(73,136354878455872),(74,8633990536944549970056),(75,136354072420442),(76,517972787127312410),(83,1522279902547230806),(84,10470252693),(86,599232500440088165882096926854),(87,8966158051953823932563),(89,12348743710),(90,133605830647955),(92,1089987120515678387),(95,70730204047590304023756826),(103,117659959230487),(110,58280156684358),(111,118477903405421912725274630),(117,64986515114354248252702858),(120,117659959230615),(121,12953297041),(124,7114276934),(126,136351656902710),(128,3910979992043150262318),(129,1094495118457626745),(146,1825580289944514910987658006249487),(148,7718191139),(151,120409074057373),(156,1040454121751421081),(157,30238650253319),(158,9150449853955188408377),(161,12886081566),(162,63229100089386),(163,7563885732483294199953),(164,117657945710622),(166,707149813825806475),(178,16644243486),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,981886983817388059),(188,222104838832162),(189,92918531571846),(190,95117554827398),(192,8929061902373466005673),(198,122606955257871),(199,1324114368627269638),(200,1324114369164140550),(201,13355048991),(202,119858982518838),(204,136901479964807),(205,8043645190834743615543),(206,8043618185727237677083),(210,517972787932479526),(211,8486484158688839295007),(212,8633913975194752696334),(214,9150589465541892571167),(219,32341200879122082116550662),(220,2170381253811978649784652321210386),(221,133605092409491),(223,481917598876090382),(225,10994520702001000833034),(226,6899906538517992513686),(227,14905446625006609326090),(230,842272097640358027),(231,828762948696744074),(235,133605092925590),(236,1071966124466552967),(237,8634112156672665083962),(238,1053944578930204810),(243,8634112154473641828406),(247,540479239385268248),(249,15972229135),(250,127005942538415),(269,517972787932577842),(272,63227422007315),(273,73148646198845033249505318),(275,481935193411117087),(276,74961296855836555155423378),(277,3948013091778883608607),(279,2040021),(280,842273745968119942),(283,1094498968694907027),(284,73450582456316567458594962),(285,1089971177462849682),(286,1089973376486105234),(288,282270278373169389826809610246),(293,1117025764199833772),(294,133605361377415),(296,2213875032562933686298),(302,136901480046743),(303,12953264273),(306,136901547188390),(315,9866182799),(317,6751801097942783483930),(319,842273747377537158),(323,136354878668890),(324,133605361377482),(325,1004420926685913241),(332,9187550511533959536812),(335,876579),(336,4243161012353009934367),(337,1116994424628682904),(342,50031738871839),(344,8929061901823173116039),(353,8966135553199758074039),(360,2250764014361208176668),(365,824242854582894678),(371,34759827421229967030173702),(372,270248416590946333),(373,1094498968963309715),(376,8043645209530870743096),(381,1089973926376087722),(383,981900729794314396),(384,1116992773347270710),(388,94012204007450),(389,7416487435122425118868),(390,127008761110703),(391,15704219683),(398,540488033867497506),(399,7181451341),(401,1338799983879396653349953811456006),(402,14631395466),(409,409875396927111187),(411,8670987648018593210506),(418,27381162050),(419,122607291965606),(423,1035949972367917177),(425,1522266157846519826),(426,122060488785934),(427,1522279352254488594),(429,50032745373715),(430,116010826260627),(433,126456051998774),(434,2039865),(436,599233709365912283561411625098),(438,8191340772506639499410),(440,999919527892606990),(471,14314948153214964613149),(472,999919527893614667),(481,194620672491619),(482,16644726963),(483,999919524135133226),(484,15705358563),(485,16242229475),(486,16242262243),(490,517972787932651562),(492,129204361502859),(501,128657222991978),(517,131407344877615),(538,14351864145614343323654),(539,122060220260487),(540,14499438098204019736582),(541,981886983817388054),(542,213308745809954),(543,14942159955973048975366),(544,15089733908562725388294),(545,224853617901602),(551,477431043625369666),(553,6899906536868456636566),(555,3187015),(556,1089973926376145066),(557,3186983),(560,3186987),(562,2332739578841431260237134932754463),(565,986391134678147211),(567,828762948831117480),(568,80273610948638),(569,2804202355472164012038),(570,15772475614),(571,1040453574143172743),(572,27179712578),(573,27381039170),(575,16711606425),(579,136351925338170),(580,102816619602074),(581,8929224051203585507530),(585,10967449467943342299195156325103386630),(586,49483124064284),(588,1116972981198831736),(589,1053922586415644778),(593,30238650351641),(594,58830785044567),(596,98968060395688),(597,35738087784477),(598,1004403333962997902),(602,1053945129088696492),(615,513457642090889239),(616,517946396431958042),(629,16711606441),(640,16644751512),(651,123615875086320927760424974),(652,3357645210080969375759),(656,837749804301860922),(658,864771402066083904),(660,963869287847886934),(662,981864992377716826),(664,14228717645),(666,224854490382370),(668,12507189738243388162054),(671,47832447049742),(672,14362542201),(674,106115221397649),(675,122060489056403),(676,1094496769671618707),(677,481939041164943371),(678,1094496769939841171),(690,981887535050621074),(704,119852807847964),(712,1058470170803527855),(723,136354878128230),(725,50031738740758),(726,1117012566838542358),(727,12550594707),(730,8486484160886587252763),(734,120410953179283),(735,50031738740750),(737,136354408366170),(738,828762948495417479),(739,133603213631658),(740,517970588104056854),(741,6752310054181652938822),(742,999917328266371207),(743,136353804664890),(744,1094477525801844870),(745,544971292731129894),(746,1053964373293940875),(747,30238650343438),(750,869297544836251801),(752,707150362641645626),(753,127005338247303),(754,1040432131183337622),(755,16643711006),(756,136353804632118),(757,26038861890),(758,71937986182620551390273670),(759,120409073991819),(760,126454038577239),(761,1053905541636317214),(763,127006882062511),(765,120410953146515),(767,116560246309013),(769,999917329071677587),(770,1035930179346415643),(772,3062501808500975419398),(773,8486484158686758821927),(774,102816753819802),(775,16040878255),(776,11677196303),(777,91816133935174),(778,105564793733142),(779,1071985919098314891),(780,16711491737),(781,8043618171432042995739),(782,517946946456313882),(784,100616656707630),(785,810742502202212376),(786,999917328870367379),(788,1116998273120706712),(789,8634112159971199967296),(790,19949452987168099114500102),(792,1094477526070542490),(793,133603213631642),(794,133605361377430),(795,30238650343441),(796,1094498968359362743),(797,409868800058605574),(798,463901001343385614),(799,981886983817388046),(800,34760565358550211042435099),(802,106115221397657),(803,32437673631766),(804,3154370586),(807,2080555025),(809,1040432130579177622),(810,119857237590032),(811,122060220809351),(812,752164363649351735),(813,1117025764199792812),(814,599230082330050387363522576534),(815,30239724134425),(816,47832447049754),(817,1121514516997619865),(820,6912925770),(821,2080587793),(822,122060219277326),(823,252231819058208793),(824,8043600154838469697559),(826,122060488786003),(827,122060488204315),(828,8929264585249767743689),(829,1071952929991385234),(831,15772401710),(832,122060488785995),(833,12080996520),(834,16711688361),(835,122060489179163),(836,102816082509963),(837,12550619187),(839,117570471193471488694116358),(840,179227241136202),(841,999919524135133282),(842,999917328065290393),(843,8486367065094702358570),(844,123615100178952993743429642),(845,12550840474),(847,630854),(848,15089751940554494763026),(849,517946396431925270),(850,1058448728716075162),(851,8929174493463661822102),(852,517961790601289747),(853,5838725134),(854,981884781506158646),(855,123615100291544634567647238),(856,16711688345),(857,35738087759897),(859,129205167055002),(860,122060489179283),(863,133603213394067),(864,1071959527396843662),(866,12550750355),(868,133053122240658),(869,98416425255046),(870,8966135548799832473746),(872,1094498968963571890),(873,1040432681274695830),(874,8781438389294415822982),(875,8191322758107861770392),(877,517946396499173414),(878,1071983720075223175),(879,126449676247070),(880,6912925710),(881,3154370582),(882,105557411618831),(883,163425616307353245215308726278),(885,837768498281513018),(886,1071955679106138280),(887,98967590600734),(888,130854434496682),(889,130854434496685),(891,824256600088977543),(893,133606435250342),(895,15705145515),(896,15705219243),(897,102816082665626),(898,15772401839),(900,100059182391311),(901,136354072821850),(902,15503966383),(903,98967590600871),(904,7181393990),(905,7181393934),(907,968374537145409671),(910,8781708627814932406441),(911,8191322758107861549202),(913,71937986160098153260523550),(916,1071957328373555342),(917,8781704123664878108838),(919,914332989407846546),(920,128657490796574),(921,98967590625448),(923,12885286942),(924,14161494195),(925,64986515114354246910296094),(926,128653061865559),(927,9187239741167089385617),(928,106115422847129),(929,1121502422503882782),(930,102816485163155),(931,14362804376),(933,9187568525932603293871),(935,1116998822675194008),(940,1040455773166362759),(942,8781460923237484789902),(944,58829979664410),(947,968375087236792473),(948,869283248499572764),(949,12550815917),(950,124806650757288),(951,842273747646120104),(953,128653330301019),(954,15772115119),(955,842273747645841542),(956,123615100178952994481725446),(957,1012654900665982928595003260938),(958,6899911046515666509959),(960,842269349062525062),(961,968374535332282392),(962,9664061470),(964,127001244287006),(965,517946396499173398),(966,14160912434),(967,1053941280395296874),(970,102816082665619),(971,136355147202666),(974,8486484121854260568154),(975,6715299437806151417880),(976,66524816048183),(979,136354878406714),(981,40686628233247),(982,16644882462),(983,391843957598109727),(985,968367938397724810),(987,15503966254),(988,1040454121751437485),(990,102258474082319),(992,1058470171944280203),(993,6863017558368784269427),(994,1324114368627269655),(995,1425473),(996,10402258975),(999,828762946549137542),(1000,30829527068746484480753670),(1001,1094477526070583435),(1002,1071985919098478731),(1003,117570471175457090184601610),(1007,4698005535),(1011,12953297049),(1013,481918149437308975),(1017,136352327458880),(1018,27380957213),(1020,102816418201768),(1021,14631010334),(1025,32437673631758),(1026,127008761045158),(1028,9150566947541339070491),(1031,119859250954298),(1037,12013895848),(1041,127008761438374),(1042,56631426211878),(1044,130857387704391),(1047,8191300230214388465785),(1049,481917599077490714),(1050,779209057533894801),(1051,74960485208106159719006360),(1052,1004420377198420115),(1053,517963990765748250),(1054,9150638968851158327395),(1055,1089973926577488042),(1059,1071952929721933846),(1060,122607291908238),(1062,409857804741091353),(1064,106114214764697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568226,get4 s2568226 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568226 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7740be80e10c51 0xf34186407380c6 0x2f603180310a86 0x15c292802d0bed) (w 0x18c2a184090342 0x10240d0820304ee 0x1ca016c0630a86 0x1a0a039c063106e)) (q (w 0x2bc0fa8073050a 0x8d42f280e10062 0x7f402b80bd0a4a 0xb42f184090342) (w 0x15f2018c0630a86 0x135c018828f0726 0x179407580e10ae6 0x15c2f18525046a))) (q (q (w 0x2f401681f503fa 0x18c2a181a10812 0xc61888640805b 0x1ce03c866d0c9d) (w 0x17aa057c0a30829 0x107c00d40cd8766 0x3ae368801a81c3 0x87426886770825)) (q (w 0x434036815881eb 0x1452088c063019e 0x1a408881158726 0x1bcc16e829900c6) (w 0x4440ac84ca8223 0xcc03180cf021a 0x19bc180411180da 0x84c3cf829902fb)))) (q (q (q (w 0xb74136803300d2 0x84c3cf811500c6 0x1a41368111057a 0x18c16e86f30532) (w 0x10943fc41118066 0x44410141158356 0x44616e86f3022a 0x5f408ac1490a29)) (q (w 0x7e415d82130f3e 0xbb4182414980d2 0x2d40bd80350806 0x1e7a01ac4250ff2) (w 0x12da05ac06902fa 0x18c05a417b80f2 0xd415e8213022a 0x1774031826d01e2))) (q (q (w 0x1fe40d781ab083e 0x7ec0e882dd084a 0x1fe420f81ab0292 0x1dd416e826d0bba) (w 0x18c204860f084a 0xaec20f8228806b 0x18c01a81c90f2a 0x1774088403585ba)) (q (w 0xd616e80350de6 0x1d2c41f81d30495 0x2d601a806305ba 0xd405a81c905f5) (w 0x7a417d403580c6 0x107c3a740b580c6 0x18c1c7806881e3 0x131c06d80768223))))) (q (q (q (q (w 0xa6c08885610a2a 0xd4031800100d2 0x3c416e82e102c2 0x1fe201ac063016a) (w 0xd403bc4290d0a 0x3c61f2850e816b 0xd43a080b50a01 0x2d620e801a806b)) (q (w 0x1892088c4250035 0xd415e856505fe 0x86415941158862 0x6ec00d41498596) (w 0x20c3bc87f482fb 0x10c43608452830b 0x16416180688347 0x6c608e8332835f))) (q (q (w 0x40610e826f0201 0x8f20ddc35f0035 0x103421541dd881a 0x8562e8801a83f3) (w 0x8ea112c40d0799 0x10341b54229881a 0x8f620d801a8477 0x6a119c2330035)) (q (w 0x10341e54235846a 0x99e31c801a84b7 0x122a135c40d0cf1 0x152400d4277881a) (w 0xa662a6801a8503 0x6a11cc2390035 0x93400d429b8d7e 0xa962e3801a849b)))) (q (q (q (w 0x6a169c40d0cb5 0x17c00d42df8d9a 0xbb631a801a80bf 0x197217fc40d08b1) (w 0x10340c04301881a 0x88e20682228303 0x1a9a175c2eb0035 0x10340564305881a)) (q (w 0xc663e9801a815b 0x6a144c2890035 0x10341b4432f8c62 0xcd620686c88667) (w 0xbea19dc6330035 0x23400d42fb881a 0x86010801a811b 0x6a081c1030035))) (q (q (w 0xcc00d4237846e 0xae015801a8067 0x6a158c40d0561 0x103405c41d783ae) (w 0xb0e161801a8173 0x6a05ec40d0179 0x103412543438df6 0x6e0d7801a8497)) (q (w 0x15e20d4c07b0351 0x15d428385630456 0xa6c3c082be835f 0xa6e0dd83aa8457) (w 0xd36037879d07dd 0x14d21afc21d1065 0xeec1c243678d66 0x9543e2825286d3)))))) (q (q (q (q (q (w 0xa4c14b800c86d7 0x3ac05882ec852f 0x72c11242398472 0x1bb421881fd1046) (w 0xe408441cb8342 0x42621881ca8073 0x7f40e982251045 0x3b415841cb8862)) (q (w 0x3bc07f864483fb 0xa5a07fc063000a 0x57407f810b00ca 0x196031800501de) (w 0x3bc03280fb0c89 0x92032c063000a 0x4ac0ae864501f6 0x140778065025a))) (q (q (w 0xb2c1d7406580c6 0x46408b87eb086a 0x3ee0c4835f043a 0xdec052853906ad) (w 0x54c023808305ee 0xbfc07040a582ae 0xb7414a87430392 0x99207fc50500c6)) (q (w 0x42e0c182850efa 0x4ae17282e30679 0x1cca0c4c2c905d1 0x552085c10b0332) (w 0x1dea090c07d0242 0x1a620ccc12b018e 0x6640a98157023a 0x148c26b83450242)))) (q (q (q (w 0xef2142c12b0a0e 0xd6417942958042 0xeb435c8134852f 0x11c436a86108597) (w 0x11c12042e380da 0x198429f82590f5e 0x10c438e42418256 0x83c1da82d085cb)) (q (w 0xba6202803285a3 0x59c0b688250a5d 0xd7e089866a86af 0xeec1bec38f00b1) (w 0x13ec1af84c686ff 0xd7e1bf856f0a2a 0x23c21c8445006d 0xcb404e811f01b2))) (q (q (w 0x125403c866b0c9e 0x139c27784e9095e 0xeec02c80f70732 0x12cc23940378256) (w 0x19ac06c80d300fa 0x4ac08986471006 0x11ec03c8516813b 0x4ac04e84b90a3e)) (q (w 0x18c1068506813b 0x87410c85030886 0x11fc28140d989fa 0x5400b80d904b2) (w 0x4640a08441011e 0x13f428280e1022e 0x78c15b40158256 0x13f406c84430566))))) (q (q (q (q (w 0x141407080150292 0x11041738220802b 0x11ec00a807100ea 0x27428284fd0962) (w 0x1640708037076e 0x56095835f0776 0x5e164811304f5 0xad40d9818d1005)) (q (w 0x33201bc2c90226 0x4843eb80718256 0x15403483bb0b26 0x4ac297855b0a1e) (w 0x198408686b680eb 0x63c17b869e811f 0x10fc220845f08f6 0x54c0ab811f0106))) (q (q (w 0x8c204ec12b0dc6 0x3360058007024e 0x6da06cc0e3070d 0x4ac00141178256) (w 0x466095843e8007 0x1252093c12b0881 0x4ac23c41418256 0x83609585ea836f)) (q (w 0x10d2118c12b08f5 0x4ac21c427b8256 0xcb609586a0856b 0x113a1afc12b08c9) (w 0x4ac357437f8256 0xe4e09586e68707 0x1f5a1d0c12b0ef1 0x4ac31643a38256)))) (q (q (q (w 0xf2e095868e875f 0x145a1e6c12b0fe9 0x4ac09243d78256 0x6e609581b8824b) (w 0x7ba1edc12b0925 0x4ac1a241ef8256 0xc8e0958322868b 0x612044c12b0111)) (q (w 0x4ac07d41858256 0x29609580a481f7 0x162095c22b0001 0x84140422b854e) (w 0xa0609f861a8043 0x20ba005c00b00c9 0x102436e406580c6 0xf861dd829a87bf))) (q (q (w 0x7d21f7c69f0281 0x8e20fac0110522 0xc5c1f643f7846e 0xfee34f823087f3) (w 0x3541bc83fd865a 0xbdc354812481ab 0xefc2e544058b92 0x81211ac2eb046a)) (q (w 0x1f040ea83bf0c26 0x101c036823505c6 0x81618d854a83ab 0x53a11ac27b0879) (w 0x19641a3406780ce 0x594000874301fe 0x57c0ae826d0f0a 0xed427382e105ba))))))) (q (q (q (q (q (q (w 0xa5428380630a06 0xf4c20840ff8a1a 0x85c137825306d6 0x3360668722829f) (w 0x864159839d0825 0x140c0668505058a 0x116c29a823f029e 0x139c1d980710462)) (q (w 0x427e850d076a 0xa5421881430412 0x3361dd80ff05aa 0x1b4a07fc4310fa9) (w 0xe8c038402f805e 0xb5629a8230829f 0xd12171c4890399 0x31c28d82eb824e))) (q (q (w 0x484371865f0192 0x20c08e8126818f 0xd140cc815702a6 0xbaa1a3c1210a36) (w 0xa1408e85450966 0x175c13981530106 0x4841a380cb0c6e 0x12fa139c26d01ee)) (q (w 0x193c0cd828581e6 0x3dc13986710ab2 0x156416e819a84e7 0xbaa0cdc26d01ee) (w 0x54c04184e9023a 0xd1c06585d7109a 0x66e139819b0242 0x9ce03681870405)))) (q (q (q (w 0x406585d704ae 0x2063c0c7068e 0x1b8c0ab825704e6 0x66c06386710ab2) (w 0x159a063c0f70862 0x7940cf827f0646 0x15d429582d9108e 0x11ba0cdc10d00c6)) (q (w 0x4640bc81df0852 0x9b403687290a56 0x66c13e859904f2 0x54c0ab807d0106) (w 0x403185750862 0xeec06680c70dc6 0x13cc171856682f3 0x26c087811b02de))) (q (q (w 0x54c086819f02f2 0x40ab806d0e52 0x33406384310dc6 0x9f42cc82650776) (w 0x4041819b04da 0x10c4371815702a6 0x33406380630aea 0xcac19f41798776)) (q (w 0x9ce027833e8337 0x544064852b0112 0x5e41dd81510336 0x10a434140c9819a) (w 0x425685c3031a 0x3240aa864900da 0xeec06680c701ee 0x20c08e827a818f))))) (q (q (q (q (w 0x4840cc815702a6 0x5ac0b684108193 0xd1410680c901ef 0xeec14a80c70766) (w 0xecc0f740c7819a 0xdcc23f842d09ba 0x76a0b6c0c70776 0x8041ec81770612)) (q (w 0x104048815b0346 0xbbc1b78105020e 0xd7420a823b0f9e 0x1062e284310692) (w 0x91c3e781cd03b9 0xbbc18580ab0bfe 0x84c0208389060e 0xeec14a87670b8a))) (q (q (w 0x10614580e90022 0x7e2048c5ed08a5 0x2ae141830705de 0x10c4055819f03b1) (w 0x1bcc00440ab8022 0x3a400884310562 0x261dd82950516 0x158a048c4310121)) (q (w 0x103a082c5750246 0x86a0bcc12303b6 0x164c2b385950556 0x55408282d902f2) (w 0x5e4341818c82f3 0x5e603182950692 0x5e401e80ff0649 0x2ac1c480090122)))) (q (q (q (w 0x96c020826d0506 0x3341dd82950862 0xa2c074801102da 0x17943dc84a88013) (w 0x44074802f0516 0xf9426f40098012 0xe6c028403d89ca 0x211c34880c507ba)) (q (w 0x6841e7807108ae 0xa542188373007a 0x241dd84dd019a 0x135c3e380c702da) (w 0x2606380630012 0x54c01ec3a30419 0x10609083b3099a 0xcf419f801d05d5))) (q (q (w 0x10400ec11d073e 0x134c26e84cd0242 0x76090801c8083 0x15d40c3827504ad) (w 0xedc27987e70406 0x10c4248820d072e 0x56c3d980388123 0x13cc344878104da)) (q (w 0x43c2b382bf04aa 0x9ec1e5809b043e 0x20c0a884bf0122 0x44036807900fa) (w 0x33406380090082 0xeec0868373052a 0x8c402781268073 0x66c19f80d701a2)))))) (q (q (q (q (q (w 0x33400e803902ae 0x8740f982588073 0x16540a28690809f 0x1bc43ba832b0366) (w 0x10400884310462 0xa5406680c70012 0x1061dd848306e6 0x1042b3821d0825)) (q (w 0xeec14a837306a6 0x123c066815301a2 0x1f4093827b00e2 0x54c0aa80d701a2) (w 0x37a01cc0cd0072 0xd442094041856a 0x5540418041013e 0x1564090801d02a6))) (q (q (w 0x33406380090072 0x261b983bb052a 0x241dd80f70529 0xe6090803c8013) (w 0x10605d8067001d 0x10da033c3210759 0x241c340798012 0x2ae05b823a8123)) (q (w 0x15a063c0090719 0x1a52066c4090342 0x7ec00040df8012 0x3fe004843281ef) (w 0xe1c17980b7028d 0x2407180bb0c06 0x38c005849a816f 0x2e00483870cae)))) (q (q (q (w 0xb3405dc3a30879 0x134430e81490092 0x43e32388030226 0x43c27b878d0015) (w 0x1574299856b043a 0x41a087c51100c6 0x7e41c580270526 0x1c043d9849b0152)) (q (w 0xaf408a805b0262 0x2410984330576 0x9e3f3810f0d62 0x16c3d9878d070d) (w 0x2a600482bb057a 0xf1419a85af070d 0x9c03180a90012 0xe2013c6b1021e))) (q (q (w 0x4d2054c5ab0766 0xa6c2ea800b01c6 0x2a42ca81bb05da 0x1444031855d0a66) (w 0x2e2b580270012 0x38c24d805f0bdd 0xbb4013800b01ce 0xe40a9400b804e)) (q (w 0x38e1d9801d004f 0x2c2ca81078a66 0x2e28880630aba 0x144400586610b19) (w 0x100a087c0630aba 0x5740a581eb0672 0x43c086811309ee 0x2c01a856b0a22))))) (q (q (q (q (w 0x43e09382308017 0x3bc00280230129 0xd8419e82f50716 0x4341d683ab0622) (w 0x18dc0a9806d0986 0x157428880cb0bae 0x2c27083eb00c6 0x25604183828047)) (q (w 0x2c01183bb07d5 0x1c406485108047 0x13842ca8533068a 0xf9a005c0230016) (w 0x128439e840f0782 0xd2c1d981b707fe 0x38426d854109ba 0x632011c0090a02))) (q (q (w 0x504200819b0dfe 0x34c1bc832c8193 0xf5c0c2815281df 0xffc06483cd01de) (w 0x133401183990996 0x80a011c00909b6 0x403687470356 0x2421886e302ae)) (q (w 0x456172842e8193 0x13ac26580cf0191 0x140421480230c46 0x72400040238012) (w 0x33e00483bc8193 0x10c410486f30001 0x10a429480630ae6 0xe44034805909d6)))) (q (q (q (w 0x8e00485010046 0x208ec0a50b3d 0x10c442341358d6e 0x1640d081ca828f) (w 0x51a0b6c00900d2 0x14418641798342 0x440bc80c506ee 0x1d140b740518046)) (q (w 0x20141ef81970e1e 0x23c3818689044a 0x36c218804f0b9e 0x17a4330810d0a7e) (w 0x44004816d00a2 0x440b685e70046 0xbc08440518046 0x440bc80c50ca6))) (q (q (w 0x46422f402f8046 0xdc41a84ec811f 0x55c011855302f6 0x8d201bc153021a) (w 0x964137816b043e 0x21240c380370f5e 0x10c4214875d03be 0x20c0a9804700da)) (q (w 0x1864004806902ae 0x27412c40378046 0x158c04ec21d0236 0x54c01b85230aaa) (w 0x1d7201bc00900d2 0xdc084c69b0e06 0x54c0ab810d00da 0xde01186190862)))))))) (q (q (q (q (q (q (q (w 0x36c069851b07f9 0x24034803706f2 0x8c028802f0022 0xde2188108805f) (w 0x402084c1f50045 0x5ae3c5810185ae 0xfa40b587750a09 0x5ae011801103da)) (q (w 0x1414214876b0ddd 0x61c12c8213043a 0x18640b5822507ba 0x42428185070862) (w 0x354017802300a2 0x13f402881090a06 0xbe004802f0a16 0xad403e811f02b1))) (q (q (w 0x87412c818f08ba 0x16416d81c480a3 0x2403480230012 0x16441d386b681ab) (w 0x56606d86a28213 0x8c00881090b9d 0x2401783bd04b6 0xbdc34f835e8213)) (q (w 0xd5c1c7859f02d7 0xbc084822b02db 0x241de839907d2 0x154027853e8213) (w 0x12a2027c4310ab6 0x14c0e7818107fe 0x372029c0230522 0x15a402ac66905ee)))) (q (q (q (w 0x13c1ab816a81bb 0x374004802f00b2 0x14c02c839907d2 0x241de87c10212) (w 0x8c008802f04b6 0x1a9408a84a880a7 0xffc2c883a70852 0x241de810900a6)) (q (w 0xbc12d80230022 0xe6436f80f880a7 0xfa40048059019e 0x2ca06ec02f00a6) (w 0x1a94285881b05ca 0xffc2c880cf074e 0x44004805301ba 0x14e017825b0046))) (q (q (w 0x1a4287804f0ad1 0x1b401b404f8012 0xde0a98157021a 0x11ac0628261028d) (w 0x16401180d5038a 0x16428586f30012 0xb9a059c0090862 0xbdc041837b0d3e)) (q (w 0x54c023838f0a76 0x11fc2cf404782ae 0x3bc1fd40d58046 0x14ec077c37901bb) (w 0x11fc023c38f008e 0xbc011838f01aa 0x4400483bd0166 0x7cc0d240d58046))))) (q (q (q (q (w 0x143c28886df0dc2 0x2cc06a80f98862 0x240118011077a 0x43a059c02f00a6) (w 0x1aa418d86e10106 0xbdc334816b0d3e 0x3e4084c35701ab 0xbc02780cf0732)) (q (w 0x24059806900a6 0x167c30c8036809f 0xe3c084802300ea 0xe6402780230022) (w 0x1a402980cf01f2 0xbe01780090166 0xde0b4816703ed 0xbc011825f0029))) (q (q (w 0x13e38783dc802b 0x52029c7e70045 0x13a00ac053006a 0x54067404f8862) (w 0x2fa00ac02f0012 0x54070402f8cc2 0x2ce00a811080eb 0x1452027c76d009d)) (q (w 0x2402c838f035a 0xd0c39540bf80ea 0x54218817f032e 0x8a07cc0230022) (w 0x43e059804f0272 0x1642f4853f0285 0x52a08ac06d0012 0x10c40ad80410cf6)))) (q (q (q (w 0x80408a86830046 0x44218868303d6 0x2cc027810f0046 0x10607c8075017e) (w 0x13e1c7853b0239 0x2402c838f0b3d 0x5c1f740b38082 0xe642e7838f0afa)) (q (w 0x24059805905ee 0x2402c85e7019e 0x2ce06d85e8802f 0x1641cc8015009e) (w 0x5c0208009019e 0x1d400480590bce 0x99c1d2832e802f 0x10600a817502e2))) (q (q (w 0x1bdc02088390675 0x54004823308d6 0x4606780230022 0x20c2f481f30481) (w 0xa9c00a843102ae 0x5c008800900d2 0x4400480690166 0x179c0344015802e)) (q (w 0x5c00880150012 0xd405f401180ea 0x26008800900a6 0x55403681a10405) (w 0xecc01c85528023 0x4840a78560802b 0xc5c1ad827a802f 0x8e090855d041a)))))) (q (q (q (q (q (w 0x4201cc30500c9 0x400e80118812 0x1062b3851f0412 0x2029c0090e09) (w 0x440004065855a 0x1d609180118c92 0x16407481a10071 0x8241c7870b0002)) (q (w 0x10403a80090b32 0x95410b82d08073 0x154c09e801505b2 0x12405d40418a3e) (w 0x16fc2d582c7058a 0x158410e82b3056e 0x92059c1230a76 0x9ac05b823b06de))) (q (q (w 0x96004815b070e 0xcf409482210c75 0xe2c1c382f50692 0xe3c04180c500b2) (w 0x2405985bf0b56 0x92020c0390082 0xbc402c84bf018a 0xe3c108870b04aa)) (q (w 0x16642ac821d04ea 0x9601c80410ace 0x148c00880a90aa9 0xe62b181050aea) (w 0x2423a4025804a 0x147c00e80108083 0x334296407580ea 0x16400084770042)))) (q (q (q (w 0x242cc838f0412 0x90c168407580ea 0x147c00a82d904aa 0x5a054c13d0aa6) (w 0x89c08340178a76 0xe1c18783490046 0x5c1c7805905d2 0x3142df80830766)) (q (w 0x1d405480090b56 0xbd434f4017804a 0x314164838b0b02 0xe3c01f82d900b2) (w 0x156400482750ace 0x9403a80170b32 0x2403940178072 0x9602980008047))) (q (q (w 0x83c03e808307b5 0x20c028403982ae 0x1b8c09484ed0236 0xd24323815302ae) (w 0x241c58369018a 0xeac033829680a3 0xc12033c009025a 0x23c0c840738702)) (q (w 0x8740c44075803e 0x23e2b7856109f6 0x104112830d0f8d 0xbf403384988153) (w 0x1d641c3838b06c2 0xe406280db00b2 0x15bc2b087c7011e 0x19e00482250a76))))) (q (q (q (q (w 0x23e1e682cf0a69 0x52c1d68061064d 0x5040ad85e10652 0x12e43ac808f09de) (w 0x8443d085cf0002 0x147c2a98209090e 0x18600482250732 0x1004006823f05a9)) (q (w 0x7fc09482f3032e 0xea402d834906b2 0xc4403682cb075a 0xbf419e83410d3e) (w 0x10241e7805105ea 0x20a434f40518012 0x2de09f814080b7 0x102402d839900a2))) (q (q (w 0xe3c10480590002 0x1840208225002e 0x10400b80a900ce 0x46c03a81be80a3) (w 0x4437286e3023e 0x148c1e7824f017a 0x191c03e83a28023 0x1860a0820d1006)) (q (w 0x1b94033c4090001 0x1554030819b00b6 0x89400b83990022 0x1442bc85630a46) (w 0x1c343e340118082 0x94425540518012 0x1c3202dc1130592 0x5d407540758012)))) (q (q (q (w 0x6ec14c85d502e6 0x1d400040bd8012 0x3361768058817f 0x162067c0c505d9) (w 0x443f983710376 0x14401686e5002e 0x2540a940e98012 0x344093409582ae)) (q (w 0x18204ac09501ae 0xe6411c83bf063e 0x15542bc85630a46 0x15f400b801106fa) (w 0x4602880e90082 0x165200bc29b00b1 0x89c17840618ee6 0xac41ae80ac81d3))) (q (q (w 0x3a413686490002 0x5dc1c3834900c2 0x24407843b018a 0x3a60fe834e80c3) (w 0x3e616784430799 0xc2083c0090d0d 0x443d340318692 0x314158805c821f)) (q (w 0x8242d685610002 0x2407441158012 0x41be836301d3 0x45600881150412) (w 0x10f2059c0b30b31 0x1b4042411b8796 0x7c08d815509a2 0xb14163818702ce))))))) (q (q (q (q (q (q (w 0x9d43d085d3007e 0x87410480010166 0x7e0878115049e 0x2ce00481fd00b9) (w 0xe8c1e5807d02a9 0x35c16c82c5087a 0x158401c8101041e 0x5ac00080590166)) (q (w 0x15bc2cf853b0412 0xf94080c39907d2 0x4560088569003e 0x476074816d00b1) (w 0x83c06b82c50fa1 0x87401c87a10ba6 0x4e61f2852f0ab6 0xfa41048001023a))) (q (q (w 0x45400f81010732 0x3a43e341018022 0x3a4000411586fa 0x2cc023805881d3) (w 0x4542cf82090002 0x3e40a040478022 0x154c18f87a1041e 0x147c2b7856b03b6)) (q (w 0xee404a84968167 0xf0402d8205063e 0x14ec2cf85a30ac2 0x11c10480b30272) (w 0x7c1cc80110202 0x4341d68104803f 0x4404940478012 0x11a00fc01f0167)))) (q (q (q (w 0x43408283ab0062 0x72018c0090ac6 0x46a023c5670a3e 0xfc0f282c501ae) (w 0x48c29582750f42 0x75c2e68530807f 0x1c2c02c82db041a 0x1400983cb071e)) (q (w 0xfc0ce852b069e 0x11c00481230b32 0x19a2002c01f0022 0x41c14d80590622) (w 0xfe004810d0b3e 0x43401f83e106f9 0x16008801f000a 0x31401fc0db0199))) (q (q (w 0x3360cf8202808f 0x824000802b080e 0xae004805d00f2 0xcf409383130461) (w 0x166429d82f700fa 0x54c2df801901a6 0x16642cf802b00b2 0x1f410783da8057)) (q (w 0x54c2df80d701f3 0x14ec2cc802b0ac2 0x43c002801f0022 0x15643b0855c8057) (w 0x2401482028203 0x84c04282b6820f 0x241a780290e2e 0x1924000815500da))))) (q (q (q (q (w 0x14087802b0022 0x420381068053 0x2160aa806d0c92 0x69c015802906f9) (w 0xa6087802b0022 0x752015c0cf02a5 0x417b8407019a 0x314042859f0412)) (q (w 0x2160a9815500da 0x49c11883150cd1 0x14ec2cf85a300fa 0x2d42ea8172819b) (w 0x2402e40b58012 0x214066810300bb 0x16406981550032 0x7c00881530056))) (q (q (w 0x1582008c029000a 0xdf2015c0c5007e 0x7c014802b05da 0x140088153018a) (w 0x460048370800b 0x49200fc08b0001 0xa612a81570146 0xf72002c0050165)) (q (w 0x102438281a1044a 0x66c1dc402b8012 0xe404a8151092e 0x67408f81230a56) (w 0x14642df40398502 0x4ea01fc1b10542 0x82433f40858106 0x48413d408b8012)))) (q (q (q (w 0xc5c03882f906b6 0x147c2b4856b0e22 0x2b404d82ea812b 0x31400c807d061e) (w 0x25400485ab0b7e 0x22c04a806503fa 0xfc04a406580a2 0x1641a581290116)) (q (w 0x18201fc05100ca 0x42402c4061816e 0xf0418f806100cb 0xfc2c9808b0b2a) (w 0x384002403f80a2 0x7ba01fc03f00c3 0xecc33081530196 0x147c2b38553003a))) (q (q (w 0x26c31d408b885a 0xd2411d833d0252 0x109c1c5838705ea 0x16fc00c80c5000a) (w 0x55204dc0090b56 0x156404280f90072 0x4a431d40398a56 0x1641a5883b01a6)) (q (w 0x16fc091809b0032 0x1404580390b56 0xe600280e1007e 0x382015c02b0001) (w 0xf8a01fc0050152 0x2bc093407380e6 0x55c0a980830c12 0x76c18f82310332)))))) (q (q (q (q (q (w 0x135402287c10ad6 0x17ec0fe847f0a42 0x4032851f04b6 0xe6400285690412) (w 0x196096814c808b 0x58a041c28f0301 0x1acc18e406580ca 0x14bc107847f09be)) (q (w 0xaac209408b885a 0xc041a4826d05b2 0x55c0aa80c5070e 0x194021409b8012) (w 0xd2420783c10986 0x24029800d0baa 0x5c40b781fa801b 0x1b421380c1001a))) (q (q (w 0x10a40ee86630136 0x11404580230bf6 0x20c0fe8039007e 0x17c2006c7c7000a) (w 0x1641ab80d508fe 0xe41cc8005001a 0x93405a400d807e 0x360068060807f)) (q (w 0x6ec04683c9007d 0xbdc06e80a4807f 0x54a021c3570ad2 0x49c1e640298052) (w 0x214354807d080a 0xbdc06d853f0cc2 0x11628f85690aa6 0x59c06d809d0cc1)))) (q (q (q (w 0xf44053406582b2 0x50429a869f091e 0x9b416c84ab058a 0x156c1b98399085e) (w 0xa2041c5530a36 0xb6426a808f0196 0x1bac217826d053a 0x10a428f839907fe)) (q (w 0xe842514029800a 0xc7c118814103de 0x214014856b03b6 0xdcc1cc842d0a3e) (w 0xe400680510106 0x66c0a04029800a 0x21402d839901f2 0x59c1b286da80b7))) (q (q (w 0xe4041802900b6 0xa60028051001a 0x1942ad851b01a9 0x1440148059008a) (w 0xa600680390732 0x2401cc6e30f6d 0xab4142863e808b 0x8c3868001010e)) (q (w 0x542b340518012 0x11402880158a3e 0x36c022405180c6 0x1eda028c05100b2) (w 0x18c028819d0c92 0x64c00040518012 0x5ea02dc70d0716 0x15640ca85bf01e6))))) (q (q (q (q (w 0x1a043d540658aa6 0xe2c041c00905ea 0x1d40008649021a 0x14406d8059018a) (w 0x97c26a40518012 0x24028803880eb 0x146004805a8073 0x31402880ef00b1)) (q (w 0x11401c80630a36 0xe3c07085608073 0xf1a022c23900b2 0x81c1d740518012) (w 0x3842f4405b8102 0xabc39c841301d6 0x4341d580510692 0x6e2045c00900c6))) (q (q (w 0x104404f82190552 0xe42ad81e7028a 0x1140a980630a36 0xe400583c90116) (w 0x116031806500c6 0x104c07087e70545 0xeb4198840305ba 0x1441d582af0692)) (q (w 0x43401c80630c0a 0x19d420a40658012 0x22e004821d0782 0x142046c1230149) (w 0x36c046405182d2 0x18c045823900b2 0xf24032810d00a2 0xf0407040518072)))) (q (q (q (w 0xf942c08599063e 0x44c09180510b6a 0x52421e40518072 0xf0426f87e709ea) (w 0x5a40e0827b0822 0x187410e84d103c6 0x19602c80630472 0x137c1da87e709e9)) (q (w 0xf04208408b8b26 0x89c04b408d843a 0x5f407082df0692 0x32c032808b011a) (w 0x16406280d101ae 0x114028866102a6 0x2c01c83c900c6 0x1e34008404580a6))) (q (q (w 0x410e86e302a2 0x1140008649008a 0x19c4136807e8023 0x82c12c86db097e) (w 0x403181230c16 0x44324821d0072 0x1b8a008c0450002 0x1ac44044047808e)) (q (w 0x6d4129811b04e2 0x35c338863d055e 0xe430585b502a2 0x146091852b00c6) (w 0x1440ab805b04b1 0x18c091811f0c16 0x4402386490072 0xd52008c0450002))))))))) (q (q (q (q (q (q (q (w 0x4086819d0e12 0x18c00086490012 0x162008c011008a 0x159a022c0db01fe) (w 0x15ac0ed80950d26 0x43400480390022 0x159c0218016808f 0x24086851f003a)) (q (w 0x5e0088039008e 0x147c03e831f0079 0x5c0a981550ad6 0xe40ed80630aa6) (w 0x8e400a403d8022 0x54c3308059007a 0x18c1e48553002e 0x45a00ac0110072))) (q (q (w 0x964040821f042e 0x32c03a401782ae 0x18c2a9820b0972 0x78408c81c68073) (w 0x35c0a8863d009a 0x4401c403d81a2 0x18c02285528073 0xe400084070022)) (q (w 0x9cc0aa4039802a 0x1ef433f404380fa 0x4400a803902ae 0xd8406c40118012) (w 0x17cc20840158012 0xe6282850f043a 0x11603884570d21 0x3c2023c50d0e62)))) (q (q (q (w 0x13600883e90f12 0x13602680e10a29 0xa2405e80150e5d 0x59408180590536) (w 0x1460048515071e 0x142026c0110099 0x1432029c01101c2 0x6f4029801100de)) (q (w 0x14e00885050016 0x2400a878d06d9 0xdd41e18414802b 0x1540db837f093a) (w 0xedc286801500b2 0x440ae84e7076a 0x57c3c2401587d2 0xbd43c6838480ab))) (q (q (w 0x15427383b706fe 0x1e1202ac009043a 0x402a83b50ed2 0x132c1c880590e0a) (w 0x44282821d002a 0x56170800907d2 0x139c3db80fb0351 0x13f4170816102ba)) (q (w 0x5400580390a0a 0x3d202ac0090022 0x11c3868001037a 0xf3c02a84cb0722) (w 0x2c00885050072 0x13400ac009002a 0x8e40ae87fa809b 0x18c1c7805902ca))))) (q (q (q (q (w 0x1341e4801505c2 0x14a02ac0110a2a 0x1543868001009a 0x540708009002a) (w 0xd241d883f2802b 0xe2a026c009082a 0x2432b40538012 0x16e004871e80ab)) (q (w 0xd3a032c0090755 0x24056406f8012 0x1f600486d680eb 0x151a03fc0090665) (w 0x2413b40818012 0x2600480f48117 0x204ac4070001 0x67c000409783a6))) (q (q (w 0x2760e880008137 0x2051c1a10001 0xcdc00040a58d12 0x2a637b8000814f) (w 0x2056c7170001 0x1e54000405780ae 0x2ce39d8000815f 0x12d205ac1ed0c29)) (q (w 0xc6400040b783da 0x3063c08000817b 0x2066c30d0001 0x54281400183fa) (w 0x1eb2008c01100c6 0x141200ac011000a 0xd9412940cf8052 0x158c2bb821d0316)))) (q (q (q (w 0x9407082090022 0x158a069c041002a 0xe2067c011019e 0x2342bc403981a6) (w 0xa406980110aee 0x2fc06780110072 0x23617a80528073 0x8740de8009035d)) (q (w 0xe400885630af2 0x2601c820901a6 0x144023403981c2 0x4400280d30bce) (w 0xe40048015079e 0x4400287368013 0xe60c387c2802b 0x442aa80290a05))) (q (q (w 0x18428140298012 0x502004c0090022 0xe64324819b0226 0x11c0828648808f) (w 0x14c02c40478022 0x1f7c35580c505ea 0x443728507016a 0x141c372804680a3)) (q (w 0x82401280cf0022 0x38400a4047804a 0x135a00ac025008e 0x55400c808908fe) (w 0x14291803102a6 0x18ac18f80430022 0x442838579005a 0x1600a802900a2)))))) (q (q (q (q (q (w 0x179c06680e900b1 0xd9c118402d8a2a 0x143c2f9831f03de 0xdcc216851109fa) (w 0x24436580b28063 0x19c051807300ae 0x4112802d0062 0x44002800d019e)) (q (w 0x692000c0150052 0x143c36f82910072 0xe44214802b0996 0xb4288800100b2) (w 0x8940088005001a 0x141048029002a 0x400880608003 0xbd4388850c800b))) (q (q (w 0x5943c180df05da 0xe3c02c8515072a 0x400485110a2a 0x40708005002a) (w 0x16188808a8003 0xd2004c2a70001 0xb72006c0010066 0x4600080c90496)) (q (w 0x4415d86c50669 0x92416940118002 0x13200ac001025e 0xa600083c10d16) (w 0x167c27a808f0f41 0xd2409480290ab6 0x6cc0a2402980ca 0x10c10780ba8057)))) (q (q (q (w 0x156c287852f02a6 0x434169823f0056 0x24c0d980150052 0x32401280110f2e) (w 0xcd415d40118002 0x4400082bf0262 0x5603b80008023 0xa600080110192)) (q (w 0x5600082fb0029 0x52016c2bf0001 0x200ac0110052 0x25c0004029845a) (w 0xce10a80008063 0x201cc1330001 0xae400040478262 0x14615d8000809b))) (q (q (w 0x202bc2c10001 0x240e14059857a 0x19e119800080c3 0x2039c0c90001) (w 0x17740004077813a 0x22e36280008113 0xe4a047c0a50001 0x29c00040938012)) (q (w 0x2763068000812f 0x2051c76f0001 0x2bc00040a5854a 0x2be17f8000814f) (w 0x2059c0b70001 0x16f400040818102 0x2de0978000816b 0x205dc2370001))))) (q (q (q (q (w 0xd400040c98586 0x2f605e8000806b 0x2060c0c10001 0x1ddc00040cd8256) (w 0x34e0858000819f 0xf2000c1350001 0x1ecc39f40098012 0xec061806b02c6)) (q (w 0x10a419a8733016e 0x1541ac801f00e6 0xee03b80b502e2 0x5ac2c680230986) (w 0xe6429985110b36 0x8e00a8011004a 0x130401d800507e1 0x5401585770422))) (q (q (w 0x4411780230366 0x2840f38414800b 0x24a00ac0d1013e 0x10a4057402383c2) (w 0xee02480928057 0x1600880050055 0x46075804d07c1 0x17a42f380db009d)) (q (w 0xfa015c0690732 0xaa01ec3c907ee 0x14012803d01c2 0x33c0238058800b) (w 0xf042d3402b8182 0x84c0518415051a 0x2b4076834904d2 0x1dc039807f00ca)))) (q (q (q (w 0xf602e809b000e 0x140201fc24b04c5 0x134056803f01ca 0x26c0398797007a) (w 0x2a4280403d80ba 0x17401e80670022 0x4600280250792 0x1b400f81550285)) (q (w 0xb4086801f81ee 0x44031805d0136 0x18841324011800a 0x34c015403d851e) (w 0x14008807300ee 0x7a015c0510023 0x43401c80cf0136 0xac0088063005a))) (q (q (w 0x20f42cf4005800a 0x7e03784988023 0x1cc060802905a5 0x23c12d809700b2) (w 0x1c19a4029800a 0x1e01680590052 0x141a013c3b3004d 0x15542ba852301c6)) (q (w 0xe3c02a801a8053 0xf240668059047a 0x1e00380050062 0x14542b080e30b31) (w 0xb400280070a76 0xc41a68796800f 0x25a00dc0050366 0x142015c0950c2e))))))) (q (q (q (q (q (q (w 0x6c01fc08b066a 0xe8c03886708037 0x57c025885102f6 0x1ccc17083f1026e) (w 0xa7c0d9807300ee 0x11e086815502a6 0x11c028823d0121 0x1c0868153018a)) (q (w 0xf2405d800b0222 0x6c0028035004a 0x9c2cc404781e2 0x11c013c5150ac2) (w 0x434002800b053e 0x832005c025000e 0xfc402583a3062a 0x83c01d4047853e))) (q (q (w 0xee00c80d1008e 0x4041c783b3099d 0x54c0aa803b0ab2 0xa63cb802901e2) (w 0x2c014853b004d 0x1c08680250036 0xe840a04007800a 0x2141e0831f0462)) (q (w 0x156429585930b2a 0x6e187801c8017 0x103a005c0250016 0xc1e0848d06a6) (w 0x14ac2c985950086 0x10b40f74003802a 0xd1a00ac3b306e6 0x6400180150196)))) (q (q (q (w 0xdcc005815302aa 0x4242c94003804a 0xd2c094801c8017 0xc034802f0016) (w 0x182001c0e1004a 0x1184389804903c2 0x1434070807107aa 0x94001850f0a22)) (q (w 0x2aa001c005000e 0x2003c091084e 0x294002825b0056 0x8a000c0030062) (w 0xc5c1ea804306b6 0x112009c05d0026 0x4e0098317071e 0xa1c009801107f1))) (q (q (w 0x143c2f983f88023 0x143cb82870022 0x7a008c0010006 0x3240568021017a) (w 0x41e4801100ce 0x1a000c003000a 0x1cc0168153018a 0x14442ca878f0036)) (q (w 0x1e2148025007a 0x4603980d30181 0x9740a9810d00ad 0x1e407b4013818a) (w 0x4400980750136 0x3e053800e8023 0x143c2f9873107d9 0x3c01280070022))))) (q (q (q (q (w 0xcb2003c03d0852 0xbdc2e482310362 0x166c2ca858d0766 0x2c2c4400f8a66) (w 0x3c1e083f88017 0x6c04c4011804a 0x3c00580110b16 0x142a005c025000e)) (q (w 0x143c288850d094a 0x1401280070016 0x407080030002 0x8a412282dc8003) (w 0x605f80008007 0x8a405c80b10121 0xb4a002c059006a 0x82434b400783d2))) (q (q (w 0x55c00481548017 0x141c1f486e50013 0x142aa85770a46 0x14c034400f8002) (w 0x51400b80c501b6 0x3c2bc822305ea 0x141c2bb85550316 0x41048001000a)) (q (w 0x2601b8008800b 0x14007c09d05b9 0x40f8800a8023 0x41f480090022) (w 0x2410485768013 0x4439b80110002 0x8242aa40098002 0x40028009001e)))) (q (q (q (w 0x60c12480b28013 0x1400080090017 0x4343248000800b 0x142007c0050013) (w 0xe0fb81b30006 0x18f400181b30115 0xffc37740038316 0xe5428a84290d0a)) (q (w 0xc03d825f0996 0x1cdc000800f0a1e 0x140a001c001001e 0xc00280010f92) (w 0x5140d9803e8007 0x14004850f0a22 0x21c00040038006 0x16405c8090800b))) (q (q (w 0x554034810d0016 0x40ab80c501b6 0x8240004005800a 0x1c34286828013) (w 0x24283800b015e 0x1eaa002c0050002 0x14c17a80830d5a 0x155408680350002)) (q (w 0x55c1048649018a 0x14281855d0002 0x10400080050e12 0x6c26e40038006) (w 0x1f7c062808c800b 0x2e00080078dc6 0x3e37286ab0ae5 0xc00080630412)))))) (q (q (q (w 0x18c39b400b8016 0xe00580010006 0x18c003c007001d 0x2005c0010412) (w 0x155428380cb0dc6 0xc070400f89ae 0x3e004800e8023 0x3c005801102c9)) (q (w 0x14411e807c8017 0x3401a806307ea 0x16a007c00b0006 0xd403180810376) (w 0x1392009c0030016 0x192200ac5150cbe 0x541ca84cb000a 0x4008801301fa))) (q (q (w 0x16007800b00c6 0x1cdc00480070001 0xcc02840078002 0xb2004c00302e2) (w 0xd4001803900be 0xc0c063400b800e 0x6ec005800901ce 0xd400180050102)) (q (w 0xb840034009800e 0x57410586548017 0x97c00080090016 0xb72004c007000a) (w 0x1400383ff0112 0x3400080090816 0x70006 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h39 h48 h55 h56 h59 h61 h79 h94 h95 h97 h112 h120 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u46 := (R (R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u44 := (R (R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64) u176 176)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u46 Z2329 46)
  have u122 := (R (R u126 (R (R (R Z3226 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3227 u94 94) u110 110) u125 125) 126) u128 128)
  have u114 := (R u118 (R u98 (R u82 Z2586 82) 98) 118)
  have u54 := (R u118 Z2753 118)
  have u52 := (R (R (R u56 (R (R (R Z2880 u40 40) u54 54) u55 55) 56) u64 64) u184 184)
  have u24 := (R (R (R u56 (R (R (R Z2883 u40 40) u54 54) u55 55) 56) u64 64) u184 184)
  have u58 := (R u122 Z2965 122)
  have u20 := (R u52 (R u24 (R u18 Z983 18) 24) 52)
  have u88 := (R u24 Z1182 24)
  have u36 := (R u52 (R u44 (R u34 Z1813 34) 44) 52)
  have u50 := (R u52 (R u34 (R u18 Z2557 18) 34) 52)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2568226 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1179 u88 88) u95 95),(R u126 (R u118 Z2799 118) 126),(R u1 Z8 1)⟩,⟨Z317,Z1421,Z3649,Z317⟩,⟨Z612,Z1782,(R Z3963 u79 79),Z612⟩,⟨(R u82 Z907 82),Z2211,Z4083,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z103 1),Z1254,(R u122 Z2995 122),(R u1 Z103 1)⟩,⟨(R u1 Z421 1),Z1444,Z3799,(R u1 Z421 1)⟩,⟨Z633,Z1887,Z3986,Z633⟩,⟨Z961,Z2294,Z4159,Z961⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1290 18),Z3327,(R Z190 u66 66)⟩,⟨(R Z509 u66 66),(R (R Z1498 u94 94) u125 125),Z3912,(R Z509 u66 66)⟩,⟨(R u46 Z680 46),(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),Z4018,(R u46 Z680 46)⟩,⟨Z1043,Z2499,Z1043,Z1043⟩⟩,⟨⟨Z275,Z1381,Z3517,Z275⟩,⟨Z541,(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),Z3935,Z541⟩,⟨Z820,Z2103,Z4048,Z820⟩,⟨(R u24 (R u18 Z1077 18) 24),(R (R Z2645 u116 116) u123 123),(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 (R u24 Z1191 24) 56),(R u127 Z2850 127),(R u65 Z26 65)⟩,⟨Z329,Z1426,Z3670,Z329⟩,⟨(R Z616 u108 108),(R u98 Z1826 98),(R Z3967 u79 79),(R Z616 u108 108)⟩,⟨Z934,(R (R Z2220 u108 108) u123 123),Z4114,Z934⟩⟩,⟨⟨(R u65 Z125 65),Z1264,(R u126 (R u122 Z3004 122) 126),(R u65 Z125 65)⟩,⟨(R u65 Z437 65),Z1452,Z3866,(R u65 Z437 65)⟩,⟨Z651,Z1905,Z3996,Z651⟩,⟨Z967,(R (R Z2323 u110 110) u125 125),Z967,Z967⟩⟩,⟨⟨(R u1 Z206 1),(R u122 (R u82 Z1323 82) 122),Z3427,(R u1 Z206 1)⟩,⟨Z517,Z1503,Z3918,Z517⟩,⟨(R (R Z720 u94 94) u110 110),Z2064,Z4024,(R (R Z720 u94 94) u110 110)⟩,⟨Z1051,(R (R Z2537 u97 97) u114 114),Z1051,Z1051⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),Z3553,Z288⟩,⟨Z548,(R u34 (R u1 Z1669 1) 34),Z3941,Z548⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2114 u97 97),Z4059,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u118 (R u82 Z1109 82) 118),Z2700,(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u56 (R u24 Z1202 24) 56),(R (R (R (R Z2934 u58 58) u59 59) u61 61) u185 185),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z384,Z1430,Z3725,Z384⟩,⟨Z620,Z1852,(R Z3976 u79 79),Z620⟩,⟨(R Z941 u20 20),(R u48 (R u44 Z2230 44) 48),Z4122,(R Z941 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1273,(R u127 Z3260 127),(R u65 Z129 65)⟩,⟨(R u65 Z446 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z3897 u79 79),(R u65 Z446 65)⟩,⟨Z663,(R u118 (R u98 Z1937 98) 118),Z4006,Z663⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z2328 u125 125),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z225 65),Z1344,Z3489,(R u65 Z225 65)⟩,⟨Z524,(R Z1525 u62 62),Z3922,Z524⟩,⟨Z735,Z2083,Z4032,Z735⟩,⟨Z1063,(R u52 Z2597 52),Z1063,Z1063⟩⟩,⟨⟨(R u39 Z304 39),Z1398,Z3613,(R u39 Z304 39)⟩,⟨(R Z561 u79 79),(R u98 Z1739 98),Z3950,(R Z561 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u122 (R u98 Z2163 98) 122),Z4065,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u24 Z1132 24),(R (R (R (R Z2724 u54 54) u55 55) u61 61) u181 181),(R u24 Z1132 24),(R u24 Z1132 24)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1242,(R u122 Z2947 122),(R u1 Z99 1)⟩,⟨(R Z404 u88 88),Z1438,Z3756,(R Z404 u88 88)⟩,⟨Z626,(R u39 Z1867 39),Z3982,Z626⟩,⟨Z951,Z2276,Z4131,Z951⟩⟩,⟨⟨Z172,Z1282,Z3319,Z172⟩,⟨(R u65 Z452 65),Z1490,Z3902,(R u65 Z452 65)⟩,⟨(R Z667 u79 79),(R u118 (R u98 Z1950 98) 118),Z4012,(R Z667 u79 79)⟩,⟨Z1032,(R (R u46 (R Z2354 u42 42) 46) u62 62),Z1032,Z1032⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z3496,(R u65 Z233 65)⟩,⟨Z530,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3926,Z530⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z2091,Z4040,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1070,Z2639,Z1070,Z1070⟩⟩,⟨⟨(R u39 Z309 39),Z1406,Z3639,(R u39 Z309 39)⟩,⟨Z593,(R u39 Z1765 39),Z3958,Z593⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u50 50),(R u44 Z2179 44),Z4074,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u50 50)⟩,⟨Z1171,(R u118 Z2736 118),Z1171,Z1171⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u88 88) u95 95),(R (R u118 (R Z2802 u114 114) 118) u120 120),(R (R u1 Z18 1) u2 2)⟩,⟨(R u39 Z318 39),Z1423,Z3651,(R u39 Z318 39)⟩,⟨(R Z613 u108 108),Z1792,(R Z3964 u79 79),(R Z613 u108 108)⟩,⟨(R u82 Z910 82),Z2214,Z4091,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1259,(R u126 (R u122 Z2997 122) 126),(R u65 Z116 65)⟩,⟨(R u1 Z423 1),Z1445,Z3800,(R u1 Z423 1)⟩,⟨Z634,Z1898,Z3987,Z634⟩,⟨Z962,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4160,Z962⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1293 18),Z3328,(R Z191 u66 66)⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),Z3913,(R Z510 u66 66)⟩,⟨Z702,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z4019,Z702⟩,⟨Z1044,(R Z2511 u50 50),Z1044,Z1044⟩⟩,⟨⟨Z276,(R Z1388 u95 95),Z3519,Z276⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),Z3937,Z542⟩,⟨(R (R Z826 u79 79) u112 112),Z2106,Z4050,(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1081 18),(R Z2646 u123 123),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 (R u24 Z1192 24) 56),(R (R Z2855 u103 103) u120 120),(R u65 Z28 65)⟩,⟨Z332,Z1427,Z3697,Z332⟩,⟨(R Z617 u108 108),(R u98 Z1829 98),(R Z3970 u79 79),(R Z617 u108 108)⟩,⟨Z935,(R (R Z2221 u108 108) u123 123),Z4118,Z935⟩⟩,⟨⟨(R u65 Z126 65),Z1265,(R u122 (R Z3015 u114 114) 122),(R u65 Z126 65)⟩,⟨(R u65 Z440 65),Z1453,Z3868,(R u65 Z440 65)⟩,⟨Z652,(R u46 (R u34 Z1910 34) 46),Z3997,Z652⟩,⟨(R u82 Z998 82),(R (R Z2325 u110 110) u125 125),(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u122 (R u82 Z1329 82) 122),Z3428,(R u1 Z207 1)⟩,⟨Z518,Z1506,(R Z3919 u79 79),Z518⟩,⟨(R (R Z721 u94 94) u110 110),Z2076,Z4028,(R (R Z721 u94 94) u110 110)⟩,⟨Z1053,(R (R Z2538 u97 97) u114 114),Z1053,Z1053⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1393 u95 95) u123 123),Z3560,(R Z298 u66 66)⟩,⟨Z554,(R (R (R (R u34 (R Z1729 u2 2) 34) u36 36) u42 42) u50 50),Z3943,Z554⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2115 u97 97),Z4060,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u118 (R u82 Z1121 82) 118),Z2719,(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R (R (R (R Z2935 u58 58) u59 59) u61 61) u185 185),Z88⟩,⟨(R Z400 u88 88),Z1432,Z3726,(R Z400 u88 88)⟩,⟨Z621,(R u39 Z1854 39),(R Z3978 u79 79),Z621⟩,⟨Z948,(R u44 Z2233 44),Z4127,Z948⟩⟩,⟨⟨(R u65 Z130 65),Z1274,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z130 65)⟩,⟨(R u65 Z447 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z3898,(R u65 Z447 65)⟩,⟨Z664,(R u98 Z1938 98),Z4007,Z664⟩,⟨Z1023,(R u48 (R u46 Z2331 46) 48),Z1023,Z1023⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z3491,(R u65 Z226 65)⟩,⟨Z525,(R Z1526 u62 62),Z3923,Z525⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R Z2086 u42 42),Z4034,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1064,(R u52 Z2598 52),Z1064,Z1064⟩⟩,⟨⟨Z305,Z1400,Z3632,Z305⟩,⟨(R Z563 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3951,(R Z563 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2170,Z4068,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u24 Z1135 24),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u24 Z1135 24),(R u24 Z1135 24)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1247,(R u122 Z2948 122),(R u1 Z100 1)⟩,⟨Z406,Z1439,Z3765,Z406⟩,⟨Z630,(R u39 Z1868 39),Z3983,Z630⟩,⟨Z952,(R u46 Z2281 46),Z4153,Z952⟩⟩,⟨⟨Z173,Z1285,Z3321,Z173⟩,⟨Z486,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3903,Z486⟩,⟨(R Z668 u79 79),(R u39 Z1971 39),Z4013,(R Z668 u79 79)⟩,⟨Z1037,(R u127 Z2420 127),Z1037,Z1037⟩⟩,⟨⟨(R u65 Z237 65),Z1369,Z3498,(R u65 Z237 65)⟩,⟨Z531,(R (R (R Z1653 u88 88) u94 94) u95 95),Z3929,Z531⟩,⟨Z814,Z2093,Z4044,Z814⟩,⟨Z1072,(R (R Z2641 u116 116) u123 123),Z1072,Z1072⟩⟩,⟨⟨(R u39 Z310 39),Z1407,Z3641,(R u39 Z310 39)⟩,⟨Z594,(R Z1770 u36 36),Z3959,Z594⟩,⟨(R u82 Z901 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4076,(R u82 Z901 82)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z2752 u125 125),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1181 u95 95),(R u127 Z2843 127),(R u65 Z24 65)⟩,⟨(R u39 Z319 39),Z1424,Z3661,(R u39 Z319 39)⟩,⟨(R Z614 u108 108),(R (R Z1793 u97 97) u103 103),(R Z3965 u79 79),(R Z614 u108 108)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2217 u108 108) u123 123),Z4097,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z117 65),Z1260,(R u126 (R u122 Z2998 122) 126),(R u65 Z117 65)⟩,⟨(R u1 Z424 1),Z1446,Z3823,(R u1 Z424 1)⟩,⟨Z643,(R (R Z1900 u97 97) u103 103),Z3988,Z643⟩,⟨Z964,Z2315,Z4165,Z964⟩⟩,⟨⟨Z194,(R u82 Z1316 82),Z3352,Z194⟩,⟨Z512,Z1501,Z3915,Z512⟩,⟨(R Z718 u94 94),(R (R (R Z2061 u103 103) u112 112) u120 120),Z4020,(R Z718 u94 94)⟩,⟨Z1046,(R Z2512 u50 50),Z1046,Z1046⟩⟩,⟨⟨Z281,(R (R Z1389 u95 95) u123 123),Z3521,Z281⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z3938,Z546⟩,⟨(R (R Z827 u79 79) u112 112),Z2109,Z4054,(R (R Z827 u79 79) u112 112)⟩,⟨(R u24 (R u18 Z1087 18) 24),(R u56 (R u52 Z2652 52) 56),(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u24 Z1196 24),Z2912,(R u65 Z29 65)⟩,⟨(R (R Z348 u79 79) u103 103),Z1428,Z3703,(R (R Z348 u79 79) u103 103)⟩,⟨Z618,(R u98 Z1838 98),(R Z3971 u79 79),Z618⟩,⟨Z937,(R Z2222 u123 123),Z4119,Z937⟩⟩,⟨⟨(R u65 Z127 65),Z1267,Z3071,(R u65 Z127 65)⟩,⟨(R u65 Z441 65),Z1455,Z3895,(R u65 Z441 65)⟩,⟨Z653,(R u46 (R u34 Z1923 34) 46),Z3998,Z653⟩,⟨(R u82 Z999 82),(R (R Z2326 u110 110) u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u122 (R u82 Z1334 82) 122),Z3445,(R u1 Z211 1)⟩,⟨Z519,Z1508,Z3920,Z519⟩,⟨(R (R Z722 u94 94) u110 110),Z2077,Z4029,(R (R Z722 u94 94) u110 110)⟩,⟨Z1057,(R (R Z2539 u97 97) u114 114),Z1057,Z1057⟩⟩,⟨⟨Z300,Z1394,Z3582,Z300⟩,⟨Z558,(R u98 Z1735 98),Z3944,Z558⟩,⟨(R u18 (R u1 Z840 1) 18),(R u122 (R u98 Z2151 98) 122),Z4062,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,(R (R (R (R Z2721 u54 54) u55 55) u61 61) u181 181),Z1129,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1236,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u1 Z90 1)⟩,⟨(R Z402 u88 88),Z1433,Z3745,(R Z402 u88 88)⟩,⟨Z622,(R u39 Z1855 39),(R Z3979 u79 79),Z622⟩,⟨Z949,(R u48 (R u44 Z2242 44) 48),Z4128,Z949⟩⟩,⟨⟨Z139,Z1277,Z3317,Z139⟩,⟨(R u65 Z449 65),(R (R (R Z1471 u31 31) u61 61) u157 157),Z3899,(R u65 Z449 65)⟩,⟨(R Z665 u79 79),(R u118 (R u98 Z1943 98) 118),Z4008,(R Z665 u79 79)⟩,⟨Z1025,(R u48 (R u46 Z2333 46) 48),Z1025,Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z3493,(R u65 Z231 65)⟩,⟨Z528,Z1606,Z3924,Z528⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R Z2088 u42 42),Z4035,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1065,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1065,Z1065⟩⟩,⟨⟨(R u39 Z307 39),Z1401,Z3633,(R u39 Z307 39)⟩,⟨(R Z564 u79 79),Z1746,Z3955,(R Z564 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u44 Z2172 44),Z4069,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1141,(R u118 Z2730 118),Z1141,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1248,(R (R Z2964 u123 123) u125 125),(R u1 Z101 1)⟩,⟨(R u1 Z417 1),Z1440,Z3773,(R u1 Z417 1)⟩,⟨Z631,Z1877,Z3984,Z631⟩,⟨Z953,(R u46 Z2283 46),Z4155,Z953⟩⟩,⟨⟨Z175,Z1286,Z3323,Z175⟩,⟨Z497,(R (R (R Z1496 u94 94) u95 95) u125 125),Z3907,Z497⟩,⟨(R Z670 u79 79),(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z4014,(R Z670 u79 79)⟩,⟨Z1038,(R (R (R Z2430 u79 79) u103 103) u112 112),Z1038,Z1038⟩⟩,⟨⟨(R u65 Z238 65),Z1370,Z3500,(R u65 Z238 65)⟩,⟨Z534,(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),Z3930,Z534⟩,⟨Z815,Z2094,Z4045,Z815⟩,⟨Z1074,(R (R Z2642 u116 116) u123 123),Z1074,Z1074⟩⟩,⟨⟨(R u39 Z315 39),Z1413,Z3642,(R u39 Z315 39)⟩,⟨Z597,Z1780,(R Z3961 u79 79),Z597⟩,⟨(R u82 Z902 82),Z2207,Z4077,(R u82 Z902 82)⟩,⟨(R (R Z1177 u88 88) u95 95),(R u126 (R u118 Z2787 118) 126),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 (R u24 Z1186 24) 56),(R u127 Z2847 127),(R u65 Z25 65)⟩,⟨(R u39 Z320 39),Z1425,Z3665,(R u39 Z320 39)⟩,⟨(R Z615 u108 108),(R (R Z1795 u97 97) u103 103),(R Z3966 u79 79),(R Z615 u108 108)⟩,⟨Z917,(R (R Z2219 u108 108) u123 123),Z4099,Z917⟩⟩,⟨⟨(R u65 Z118 65),Z1262,(R u126 (R u122 Z3003 122) 126),(R u65 Z118 65)⟩,⟨(R u1 Z426 1),Z1447,Z3854,(R u1 Z426 1)⟩,⟨Z650,(R (R Z1901 u97 97) u103 103),Z3995,Z650⟩,⟨Z966,Z2317,Z966,Z966⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1322 82),Z3424,(R u1 Z205 1)⟩,⟨Z513,Z1502,Z3916,Z513⟩,⟨(R Z719 u110 110),(R (R (R Z2062 u103 103) u112 112) u120 120),Z4023,(R Z719 u110 110)⟩,⟨Z1048,Z2525,Z1048,Z1048⟩⟩,⟨⟨Z287,(R (R Z1390 u95 95) u123 123),Z3524,Z287⟩,⟨Z547,(R u34 (R u1 Z1668 1) 34),(R Z3940 u79 79),Z547⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2112 u97 97),Z4055,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1108 82),(R u52 (R (R (R Z2671 u20 20) u36 36) u50 50) 52),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 (R u24 Z1197 24) 56),(R (R (R (R Z2933 u58 58) u59 59) u61 61) u185 185),(R u65 Z31 65)⟩,⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z1429,Z3706,(R (R (R Z375 u16 16) u40 40) u136 136)⟩,⟨Z619,(R (R Z1850 u108 108) u116 116),(R Z3975 u79 79),Z619⟩,⟨(R Z940 u20 20),(R u48 (R u44 Z2229 44) 48),Z4121,(R Z940 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1268,(R (R (R (R Z3122 u108 108) u116 116) u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R u65 Z443 65),Z1464,Z3896,(R u65 Z443 65)⟩,⟨Z654,(R u98 Z1932 98),Z4005,Z654⟩,⟨(R u82 Z1010 82),(R (R Z2327 u110 110) u125 125),(R u82 Z1010 82),(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1341,Z3488,(R u1 Z212 1)⟩,⟨Z522,Z1512,Z3921,Z522⟩,⟨(R (R Z723 u94 94) u110 110),Z2080,Z4031,(R (R Z723 u94 94) u110 110)⟩,⟨Z1058,Z2594,Z1058,Z1058⟩⟩,⟨⟨Z302,Z1395,Z3602,Z302⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),Z3945,(R Z559 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2152 98),Z4063,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u24 Z1130 24),(R (R (R (R Z2722 u54 54) u55 55) u61 61) u181 181),(R u24 Z1130 24),(R u24 Z1130 24)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1239,(R u122 Z2946 122),(R u1 Z91 1)⟩,⟨(R Z403 u88 88),Z1437,Z3749,(R Z403 u88 88)⟩,⟨Z624,(R u39 Z1866 39),Z3981,Z624⟩,⟨Z950,(R u44 (R (R Z2247 u36 36) u42 42) 44),Z4130,Z950⟩⟩,⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),Z1280,Z3318,(R (R (R Z165 u2 2) u20 20) u36 36)⟩,⟨(R u65 Z450 65),(R (R (R Z1473 u31 31) u61 61) u157 157),Z3901,(R u65 Z450 65)⟩,⟨(R Z666 u79 79),(R u98 Z1944 98),Z4011,(R Z666 u79 79)⟩,⟨Z1027,(R u48 (R u46 Z2344 46) 48),Z1027,Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z3495,(R u65 Z232 65)⟩,⟨Z529,(R u24 Z1617 24),Z3925,Z529⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R Z2089 u42 42),Z4039,(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1069,Z2636,Z1069,Z1069⟩⟩,⟨⟨Z308,Z1404,Z3635,Z308⟩,⟨Z565,(R u39 Z1763 39),Z3956,Z565⟩,⟨(R u18 Z894 18),(R u44 Z2174 44),Z4073,(R u18 Z894 18)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u118 Z2733 118),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1251,(R u126 (R u122 Z2992 122) 126),(R u1 Z102 1)⟩,⟨(R u1 Z420 1),Z1443,Z3774,(R u1 Z420 1)⟩,⟨Z632,Z1886,Z3985,Z632⟩,⟨Z960,(R u46 Z2285 46),Z4156,Z960⟩⟩,⟨⟨Z184,Z1288,Z3325,Z184⟩,⟨Z498,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3908,Z498⟩,⟨Z671,(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),Z4017,Z671⟩,⟨Z1039,Z2488,Z1039,Z1039⟩⟩,⟨⟨(R u65 Z239 65),Z1375,Z3505,(R u65 Z239 65)⟩,⟨Z536,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3934,Z536⟩,⟨Z817,Z2102,Z4047,Z817⟩,⟨Z1076,(R (R Z2644 u116 116) u123 123),Z1076,Z1076⟩⟩,⟨⟨(R u39 Z316 39),(R Z1418 u20 20),Z3644,(R u39 Z316 39)⟩,⟨Z599,Z1781,(R Z3962 u79 79),Z599⟩,⟨(R u82 Z906 82),Z2209,Z4081,(R u82 Z906 82)⟩,⟨(R Z1178 u88 88),(R u126 (R u118 Z2788 118) 126),(R Z1178 u88 88),(R Z1178 u88 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
